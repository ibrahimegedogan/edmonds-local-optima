"""Master verification script for all 7 Lean 4 libraries (196 modules, 1,800 theorems).

Usage:
    python verify_all.py --static-only   # Fast scan: inventory + zero forbidden tokens (no Lean needed)
    python verify_all.py                 # Full build + #check/#print axioms + LeanChecker kernel replay
    python verify_all.py --no-replay     # Build + #check/#print axioms without LeanChecker replay

Prerequisites for full verification:
    1. Lean 4 toolchain pinned in lean/lean-toolchain (leanprover/lean4:v4.37.0-rc1).
    2. Prebuilt Mathlib cache fetched once into lean/.lake/packages:
           cd lean && lake exe cache get
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

try:
    import tomllib
except ImportError:
    import tomli as tomllib

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|implemented_by|native_decide|"
    r"dbg_trace|lcProof|partial|opaque|extern|run_tac|run_cmd|trustCompiler)\b"
)
DIAGNOSTIC = re.compile(r"\b(?:warning|error)(?:\([^)]*\))?:", re.IGNORECASE)
AXIOM_LINE = re.compile(
    r"^'([\w.']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",
    re.MULTILINE,
)

# Exact dependency order across all 5 Lake projects (7 Lean libraries)
PROJECTS = [
    {
        "name": "Pillar 1 & 2 (Matching + Frontiers)",
        "dir": ROOT / "lean",
        "libraries": [
            ("Matching", ROOT / "lean", "Verify.lean", 271),
            ("Frontiers", ROOT / "lean" / "Frontiers", "VerifyFrontiers.lean", 149),
        ],
    },
    {
        "name": "Pillar 3 (Blossom + Section7)",
        "dir": ROOT / "nonbipartite" / "lean",
        "libraries": [
            ("Blossom", ROOT / "nonbipartite" / "lean", "VerifyBlossom.lean", 127),
            ("Section7", ROOT / "nonbipartite" / "lean" / "Section7" / "src", "VerifySection7.lean", 80),
        ],
    },
    {
        "name": "Pillar 4 (TopEnd)",
        "dir": ROOT / "top_end" / "lean",
        "libraries": [
            ("TopEnd", ROOT / "top_end" / "lean", "VerifyTopEnd.lean", 200),
        ],
    },
    {
        "name": "Pillar 5 (TopEndGeneral — Edmonds PM Polytope & c=2)",
        "dir": ROOT / "top_end_general" / "lean",
        "libraries": [
            ("TopEndGeneral", ROOT / "top_end_general" / "lean", "VerifyTopEndGeneral.lean", 486),
        ],
    },
    {
        "name": "Pillar 6 (TopEndC3 — Fixed-c General Graphs & Bricks)",
        "dir": ROOT / "top_end_c3" / "lean",
        "libraries": [
            ("TopEndC3", ROOT / "top_end_c3" / "lean", "VerifyTopEndC3.lean", 487),
        ],
    },
]


def load_roots(project_dir: Path, lib_name: str) -> list[str]:
    cfg = tomllib.loads((project_dir / "lakefile.toml").read_text(encoding="utf8"))
    for lib in cfg["lean_lib"]:
        if lib["name"] == lib_name:
            return list(lib["roots"])
    raise SystemExit(f"Library {lib_name} not found in {project_dir / 'lakefile.toml'}")


def static_check() -> tuple[int, int]:
    total_files = 0
    total_theorems = 0
    thm_pat = re.compile(r"^(?:@\[.*?\]\s+)?(?:theorem|lemma)\s+")

    for proj in PROJECTS:
        for lib_name, src_dir, verify_name, expected_thms in proj["libraries"]:
            roots = load_roots(proj["dir"], lib_name)
            actual_files = sorted(p.name for p in src_dir.glob("*.lean"))
            expected_files = sorted(f"{m}.lean" for m in roots)
            if actual_files != expected_files:
                raise SystemExit(
                    f"[{lib_name}] File mismatch:\n"
                    f"  extra:   {sorted(set(actual_files) - set(expected_files))}\n"
                    f"  missing: {sorted(set(expected_files) - set(actual_files))}"
                )
            lib_thms = 0
            for fname in actual_files:
                p = src_dir / fname
                lines = p.read_text(encoding="utf8").splitlines()
                for line_no, line in enumerate(lines, 1):
                    if bad := FORBIDDEN.search(line):
                        raise SystemExit(f"Forbidden token '{bad[0]}' in {p}:{line_no}")
                    if fname != verify_name and thm_pat.match(line):
                        lib_thms += 1
            if lib_thms != expected_thms:
                raise SystemExit(
                    f"[{lib_name}] Expected {expected_thms} theorems, found {lib_thms}"
                )
            total_files += len(actual_files)
            total_theorems += lib_thms
            print(f"  OK  {lib_name:14s}: {len(actual_files):2d} files, {lib_thms:3d} theorems, 0 forbidden tokens")

    return total_files, total_theorems


def run_cmd(cmd: list[str], cwd: Path, source: str | None = None) -> str:
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["GIT_OPTIONAL_LOCKS"] = "0"
    proc = subprocess.run(
        cmd,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        input=source.encode("utf8") if source is not None else None,
    )
    out = proc.stdout.decode("utf8", errors="replace").replace("\r\n", "\n")
    if proc.returncode != 0 or DIAGNOSTIC.search(out):
        print(out, flush=True)
        raise SystemExit(f"Command failed or emitted diagnostic in {cwd}: {' '.join(cmd)}")
    return out


def verify_axioms(lib_name: str, out: str) -> int:
    records = AXIOM_LINE.findall(out)
    if not records:
        raise SystemExit(f"[{lib_name}] No '#print axioms' output found.")
    for name, raw in records:
        used = {tok.strip() for tok in raw.split(",") if tok.strip()}
        unapproved = used - ALLOWED_AXIOMS
        if unapproved:
            raise SystemExit(f"[{lib_name}] Unapproved axiom(s) {unapproved} in {name}")
    return len(records)


def replay_modules(project_dir: Path, modules: list[str]) -> None:
    names = ", ".join(f"`{m}" for m in modules)
    source = (
        "import LeanChecker\n"
        "#eval do\n"
        f"  for name in [{names}] do\n"
        "    replayFromImports name\n"
        '    IO.println s!"replayed {name}"\n'
    )
    out = run_cmd(["lake", "env", "lean", "--stdin"], project_dir, source=source)
    expected = [f"replayed {m}" for m in modules]
    if out.splitlines() != expected:
        raise SystemExit(f"Incomplete LeanChecker replay in {project_dir}:\n{out}")


def main() -> None:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true", help="only check inventory and forbidden tokens")
    parser.add_argument("--no-replay", action="store_true", help="skip LeanChecker.replayFromImports")
    args = parser.parse_args()

    print("=== Static Inventory & Forbidden Token Audit ===")
    total_files, total_theorems = static_check()
    print(f"Static audit passed: {total_files} Lean files, {total_theorems} theorems, 0 forbidden tokens.\n")
    if args.static_only:
        return

    mathlib_dir = ROOT / "lean" / ".lake" / "packages" / "mathlib"
    if not mathlib_dir.exists():
        raise SystemExit(
            "Mathlib cache not found at lean/.lake/packages/mathlib.\n"
            "Fetch it once before running full verification:\n"
            "    cd lean && lake exe cache get"
        )

    total_axiom_checks = 0
    total_replayed = 0

    for proj in PROJECTS:
        pdir = proj["dir"]
        print(f"=== Building {proj['name']} ({pdir.relative_to(ROOT).as_posix()}) ===", flush=True)
        run_cmd(["lake", "build"], pdir)
        all_mods: list[str] = []
        for lib_name, src_dir, verify_name, _ in proj["libraries"]:
            rel_verify = (src_dir / verify_name).relative_to(pdir).as_posix()
            out = run_cmd(["lake", "env", "lean", rel_verify], pdir)
            n_ax = verify_axioms(lib_name, out)
            total_axiom_checks += n_ax
            mods = load_roots(pdir, lib_name)
            all_mods.extend(mods)
            print(f"  Axioms OK  {lib_name:14s}: {n_ax} declarations checked (<= propext, Classical.choice, Quot.sound)", flush=True)
        if not args.no_replay:
            replay_modules(pdir, all_mods)
            total_replayed += len(all_mods)
            print(f"  Replay OK  {proj['name']}: {len(all_mods)}/{len(all_mods)} modules replayed", flush=True)

    print("\n=== ALL CHECKS PASSED ===")
    print(f"Lean files: {total_files} | Theorems: {total_theorems} | Axiom checks: {total_axiom_checks}")
    if not args.no_replay:
        print(f"LeanChecker kernel replay: {total_replayed}/{total_replayed} modules PASS")


if __name__ == "__main__":
    main()
