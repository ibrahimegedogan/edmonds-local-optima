"""Audit the Frontiers library from the prepared Lean project, with Python 3.10+."""
import argparse
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "Frontiers"
VERIFY = SRC / "VerifyFrontiers.lean"
GROUPS = {
    "WallCounts": "Search layers and slack",
    "WallClosure": "Weighted groups and the square criterion",
    "WallGraph": "Exact surplus, forced ends, outcomes and residues",
    "ClosedPart": "Localization and costs on induced graphs",
    "RepairLabels": "Repair labels",
    "SCCTransfer": "Crossings and additive costs",
    "GuardRouting": "Guarded graph, uniform bounds, decoding and completion",
    "Cloning": "Cyclic cloning and occurrence bounds",
    "GuardClass": "Elimination order, excluded bicliques and connectedness",
    "Guard4": "Prescribed and unrestricted reductions",
    "SparseBounds": "Local completion, four-cycle bound and high girth",
}
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
BAN = re.compile(r"\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|partial|sorryAx)\b")
DECL = re.compile(r"^(theorem|lemma|def|abbrev|inductive|structure)\s+([\w.']+)(?=\s|$)")
DEPS = re.compile(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$", re.M)


def inventory(generate):
    files = {SRC / (m + ".lean") for m in GROUPS}
    if not generate or VERIFY.exists():
        files.add(VERIFY)
    diff = set(SRC.parent.rglob("*.lean")) ^ files
    if diff:
        raise SystemExit(f"Missing or unexpected Frontiers sources: {diff}")
    items = []
    for path in sorted(files):
        stack = []
        for line_no, line in enumerate(path.read_text(encoding="utf8").splitlines(), 1):
            if token := BAN.search(line):
                raise SystemExit(f"Forbidden {token[0]} at {path.name}:{line_no}")
            if path == VERIFY:
                continue
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end "):
                if not stack or stack.pop() != line.split()[1]:
                    raise SystemExit(f"Namespace mismatch at {path.name}:{line_no}")
            elif match := DECL.match(line):
                kind, name = match.groups()
                items.append((path.stem, line_no, kind, ".".join(stack + [name])))
            elif re.search(r"\b(?:theorem|lemma)\b", line):
                raise SystemExit(f"Unindexed statement at {path.name}:{line_no}")
        if stack:
            raise SystemExit(f"Unclosed namespace in {path.name}")
    if len(set(i[3] for i in items)) != len(items) or {i[0] for i in items} != set(GROUPS):
        raise SystemExit("Duplicate declaration or empty module")
    return sorted(items, key=lambda i: (list(GROUPS).index(i[0]), i[1]))


def verifier(items):
    lines = ["module", *("import " + m for m in GROUPS), "", "set_option pp.universes false"]
    for mod, title in GROUPS.items():
        lines.extend(["", "/- " + title + " -/"])
        lines.extend("#check " + name for m, _, _, name in items if m == mod)
    lines.extend(["", "/- Transitive dependencies -/"])
    lines.extend("#print axioms " + name for _, _, _, name in items)
    return "\n".join(lines) + "\n"


def run(*args):
    print("Running", *args, flush=True)
    proc = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = proc.stdout.decode("utf8").replace("\r\n", "\n")
    if proc.returncode or re.search(r"\b(?:warning|error):", out, re.I):
        raise SystemExit(out)
    return out


def dependencies(items, out):
    expected = [name for _, _, _, name in items]
    checked = re.findall(r"^(Matching\.[\w.']+)(?=\s)", out, re.M)
    if checked != expected:
        raise SystemExit(f"Unexpected #check output. Missing or extra: {set(checked) ^ set(expected)}")
    deps = {}
    for name, raw in DEPS.findall(out):
        used = {a.strip() for a in raw.split(",") if a.strip()}
        if name in deps or used - ALLOW:
            raise SystemExit(f"Repeated or unapproved dependency record for {name}: {used}")
        deps[name] = used
    if list(deps) != expected:
        raise SystemExit(f"Unexpected dependency output. Missing or extra: {set(deps) ^ set(expected)}")
    return deps


def write_index(items, deps, count):
    lines = ["# Frontiers declaration index", "",
             f"The audit checked **{count} theorems** and **{len(items)-count} other declarations**. "
             "Each entry links to its source and lists its transitive primitive dependencies.", "",
             "[Proof guide](README_FRONTIERS.md) · [Lean checks](Frontiers/VerifyFrontiers.lean) "
             "· [Audit](audit_frontiers.py)", ""]
    for mod, title in GROUPS.items():
        lines.extend(["## " + title, "", "| Declaration | Kind | Source | Dependencies |",
                      "|---|---|---|---|"])
        for m, num, kind, name in items:
            if m == mod:
                link = f"[{mod}.lean L{num}](Frontiers/{mod}.lean#L{num})"
                uses = ", ".join(sorted(deps[name])) or "None"
                lines.append(f"| `{name}` | {kind} | {link} | {uses} |")
        lines.append("")
    (ROOT / "INDEX_FRONTIERS.md").write_text("\n".join(lines), encoding="utf8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="regenerate the Lean queries only")
    args = parser.parse_args()
    items = inventory(args.generate)
    text = verifier(items)
    if args.generate:
        VERIFY.write_text(text, encoding="utf8")
        print(f"Generated {len(items)} pairs of Lean queries.")
        return
    if VERIFY.read_text(encoding="utf8") != text:
        raise SystemExit("Stale VerifyFrontiers.lean. Review sources, then run with --generate.")
    print(f"Frontiers sources: {len(GROUPS)+1}. Forbidden tokens: 0.")
    run("lake", "build", "Frontiers")
    out = run("lake", "env", "lean", str(VERIFY.relative_to(ROOT)))
    deps = dependencies(items, out)
    count = sum(kind in {"theorem", "lemma"} for _, _, kind, _ in items)
    write_index(items, deps, count)
    print(f"Compiler warnings/errors: 0. Theorems: {count}. Other declarations: {len(items)-count}.")
    print(f"Confirmed {len(items)} #check and {len(deps)} #print axioms results.")
    print("Union of dependencies:", ", ".join(sorted(set().union(*deps.values()))))
    print("Unapproved dependencies: 0")


if __name__ == "__main__":
    main()
