"""Build the Blossom library and check every authored declaration with Lean 4."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parent
VERIFY = ROOT / "VerifyBlossom.lean"
MODULES = {
    "SimpleRoutes": "Simple paths, reversal and splitting",
    "BlossomMatching": "Matchings, hole exchanges and separation",
    "NoLeak": "Even prefixes, simple paths and exact costs",
    "MinorContacts": "Connected branch sets and the six-set obstruction",
    "PlanarContact": "Marked vertices and the contact recurrence",
    "PathCore": "Short odd paths, radius and exterior contacts",
    "Completion": "Component partition and exact completion tables",
    "Bags": "Table scopes, running intersection and bag size",
    "SmallBudgets": "Budgets one to three and localization at a pivot",
    "RepairCost": "Minimum perfect matching weight",
    "Contraction": "Connectedness, contraction and the torso decomposition",
    "WalkLimits": "Lower bounds for false walk decisions",
    "WalkExamples": "Certified ten- and sixteen-vertex examples",
    "Extendable": "One-extendability, order minimality and the eight-vertex graph",
    "Family": "Extendability counterexamples for every positive parameter",
}
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|implemented_by|native_decide|"
    r"partial|extern|opaque|run_tac|run_cmd|trustCompiler)\b")
DECL = re.compile(r"^(theorem|lemma|abbrev|def|structure|inductive)\s+([\w.']+)(?=\s|$)")
RECORD = re.compile(
    r"^'([\w.']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",
    re.MULTILINE)


def inventory():
    cfg = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf8"))
    roots = [*MODULES, VERIFY.stem]
    libs = [lib for lib in cfg["lean_lib"] if lib["name"] == "Blossom"]
    if libs != [{"name": "Blossom", "roots": roots}]:
        raise SystemExit("Check the Lake library and its module list.")
    sources = {f.relative_to(ROOT).as_posix() for f in ROOT.rglob("*.lean")
               if ".lake" not in f.relative_to(ROOT).parts
               and "Section7" not in f.relative_to(ROOT).parts and f != VERIFY}
    diff = sources ^ {mod + ".lean" for mod in MODULES}
    if diff:
        raise SystemExit(f"Missing or unexpected sources {sorted(diff)}")
    items = []
    for mod in MODULES:
        lines = (ROOT / (mod + ".lean")).read_text(encoding="utf8").splitlines()
        stack = []
        for num, line in enumerate(lines, 1):
            if bad := FORBIDDEN.search(line):
                raise SystemExit(f"Forbidden token {bad[0]} at {mod}:{num}")
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end "):
                if not stack or stack.pop() != line.split()[1]:
                    raise SystemExit(f"Mismatched namespace at {mod}:{num}")
            elif match := DECL.match(line):
                kind, local = match.groups()
                items.append((mod, num, kind, ".".join([*stack, local])))
            elif re.search(r"\b(?:theorem|lemma|def|abbrev|structure|inductive|instance|example)\b", line):
                raise SystemExit(f"Unindexed declaration at {mod}:{num}")
        if stack:
            raise SystemExit(f"Unclosed namespace in {mod}")
    if len({x[3] for x in items}) != len(items) or {x[0] for x in items} != set(MODULES):
        raise SystemExit("Duplicate declaration or empty module.")
    return items


def queries(items):
    lines = ["module", *("import " + mod for mod in MODULES), "", "set_option pp.universes false"]
    for mod, title in MODULES.items():
        lines.extend(["", "/- " + title + " -/"])
        lines.extend("#check " + name for m, _, _, name in items if m == mod)
    lines.extend(["", "/- Transitive dependencies -/"])
    lines.extend("#print axioms " + name for _, _, _, name in items)
    return "\n".join(lines) + "\n"


def run(*command, source=None):
    print("Running", *command, flush=True)
    proc = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          input=source.encode("utf8") if source is not None else None)
    out = proc.stdout.decode("utf8").replace("\r\n", "\n")
    if proc.returncode or re.search(r"\b(?:warning|error)(?:\([^)]*\))?:", out, re.I):
        raise SystemExit(out)
    return out


def dependencies(items, output):
    expected = [name for _, _, _, name in items]
    checked = re.findall(r"^(Blossom\.[\w.']+)(?=\s)", output, re.M)
    if checked != expected:
        raise SystemExit(f"Unexpected #check order or inventory {set(expected) ^ set(checked)}")
    deps = {}
    for name, record in RECORD.findall(output):
        used = {tok.strip() for tok in record.split(",") if tok.strip()}
        if name in deps or used - ALLOWED:
            raise SystemExit(f"Duplicate or unapproved dependencies for {name} {used}")
        deps[name] = used
    if list(deps) != expected:
        raise SystemExit(f"Unexpected #print axioms order or inventory {set(expected) ^ set(deps)}")
    return deps


def index(items, deps, proofs):
    lines = ["# Blossom declaration index", "",
             f"Lean checked **{proofs} theorems** and **{len(items)-proofs} other declarations**. "
             "The final column lists transitive primitive dependencies.", "",
             "[Guide](README.md) · [Queries](VerifyBlossom.lean) · [Audit](audit.py) · "
             "[Lean output](verification.log)", ""]
    for mod, title in MODULES.items():
        lines.extend(["## " + title, "", "| Declaration | Kind | Source | Dependencies |",
                      "|---|---|---|---|"])
        for m, num, kind, name in items:
            if mod == m:
                link = f"[{m}.lean L{num}]({m}.lean#L{num})"
                used = ", ".join(sorted(deps[name])) or "None"
                lines.append(f"| `{name}` | {kind} | {link} | {used} |")
        lines.append("")
    return "\n".join(lines)


def replay():
    # Use LeanChecker's own entry point for the known roots. The command-line
    # prefix search otherwise walks the whole Mathlib cache once per module.
    modules = [*MODULES, VERIFY.stem]
    names = ", ".join("`" + mod for mod in modules)
    source = f"""import LeanChecker
#eval do
  for name in [{names}] do
    replayFromImports name
    IO.println s!"replayed {{name}}"
"""
    output = run("lake", "env", "lean", "--stdin", source=source)
    if output.splitlines() != ["replayed " + mod for mod in modules]:
        raise SystemExit("Incomplete kernel replay.\n" + output)
    (ROOT / "replay.log").write_text(output, encoding="utf8")
    print(f"Kernel replay passed for {len(modules)} modules.")


def protected_files():
    hashes = (ROOT / "protected.sha256").read_text(encoding="utf8").splitlines()
    files = set()
    for line in hashes:
        digest, name = line.split("  ", 1)
        if name in files or hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Repeated or changed protected file {name}")
        files.add(name)
    if len(files) != 36:
        raise SystemExit("Incomplete protected file inventory.")
    print(f"Verified all {len(files)} original SHA-256 hashes.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="regenerate only the Lean queries")
    parser.add_argument("--protected", action="store_true",
                        help="also compare the original project and report with protected.sha256")
    parser.add_argument("--replay", action="store_true",
                        help="also replay each compiled module through the Lean kernel")
    args = parser.parse_args()
    items = inventory()
    generated = queries(items)
    if args.generate:
        VERIFY.write_text(generated, encoding="utf8")
        print(f"Generated {len(items)} query pairs.")
        return
    if not VERIFY.exists() or VERIFY.read_text(encoding="utf8") != generated:
        raise SystemExit("Missing or stale verification module. Review sources and run with --generate.")
    if FORBIDDEN.search(generated):
        raise SystemExit("Forbidden token in verification module.")
    print(f"Sources checked: {len(MODULES)+1}. Forbidden tokens: 0.", flush=True)
    run("lake", "build", "Blossom")
    output = run("lake", "env", "lean", VERIFY.name)
    deps = dependencies(items, output)
    if args.replay:
        replay()
    if args.protected:
        protected_files()
    proofs = sum(kind in {"theorem", "lemma"} for _, _, kind, _ in items)
    (ROOT / "verification.log").write_text(output, encoding="utf8")
    (ROOT / "INDEX.md").write_text(index(items, deps, proofs), encoding="utf8")
    print(f"Compiler warnings/errors: 0. Theorems: {proofs}. Other declarations: {len(items)-proofs}.")
    print(f"Confirmed {len(items)} #check and {len(deps)} #print axioms results.")
    print("Union of dependencies:", ", ".join(sorted(set().union(*deps.values()))))
    print("Unapproved dependencies: 0")


if __name__ == "__main__":
    main()
