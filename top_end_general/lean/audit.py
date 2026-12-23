"""Verify the authored TopEndGeneral sources, their public queries and kernel dependencies."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import os
try:
    import tomllib
except ImportError:
    import tomli as tomllib

os.environ['PYTHONDONTWRITEBYTECODE']='1'
os.environ['GIT_OPTIONAL_LOCKS']='0'
pin=Path.home()/'.elan'/'toolchains'/'leanprover--lean4---v4.37.0-rc1'/'bin'
if pin.exists():os.environ['PATH']=str(pin)+os.pathsep+os.environ['PATH']

ROOT = Path(__file__).resolve().parent
VERIFY = ROOT / "VerifyTopEndGeneral.lean"
MODULES = {
    "TwinsDeficiency": "Twin reduction and the exact budget test",
    'GallaiEdmonds': 'Exposable vertices and decomposition',
    'DeficientBound': 'Strict neighborhood surplus and deficient component bounds',
    'Witnesses': 'Concrete examples with matching and Hall certificates',
    'Barriers': 'Deletion classes and saturation of barriers',
    'PolytopeDual': 'Rational linear programming and dual matching certificates',
    'SliceBound': 'Nested zero crossings and slice estimates',
    'TightChain': 'Tight cuts, perfect matching splicing and state transitions',
    'PocketsGlobal': 'Forbidden completion and global reduction over allowed components',
    'AssignmentCount': 'High rows and columns via Hall obstructions',
    'Completion': 'Independent dummy completion and preservation of overlap',
    'Ports': 'Allowed degree and split interface bounds',
    'ChainDP': 'Induction across a prescribed chain',
    'MatchingLP': 'Rational perfect matching primal and dual',
    'Laminar': 'Uncrossing and laminar optimal duals',
    'FractionalSupport': 'Tutte counting for support graphs of fractional matchings',
    'Contraction': 'Odd tight shore projection',
    'ShoreWeights': 'Optimal interior completions at a contracted shore',
    'Edmonds': 'Perfect matching integrality and score certificates',
    'ColumnCounts': 'Parity, tightness and selected contacts of odd columns',
    'RowProjection': 'Realization of marked assignments and high row and column sets',
    'PortBounds': 'Sharp bounds for deletion classes and separator rows',
    'ExceptionalRows': 'Single crossings and exceptional row blocks',
    'HoleCharges': 'Exceptional hole potentials and positive cut exclusions',
    'SharpSlice': 'Sharp split-free elementary slice theorem',
    'SplitContraction': 'Projection and lifting at a tight split',
    'LayoutExistence': 'Bounded nested layouts and exact terminal search',
    'DeficientColumns': 'Column usage and the global nine-vertex bound',
    'DeficientAssignments': 'Extending injections of separator rows to maximum matchings',
    'DeficientSearch': 'Unconditional bounded search in the deficient region',
    'OrdinaryRegion': 'Ordinary allowed components and contraction of their exterior',
    'Exterior': 'Localization by the exposable block of the exterior',
    'PocketCompatibility': 'Factor-critical pockets and connectivity of deletable contact pairs',
    'PortCliques': 'Simultaneous completion of pocket ports without new perfect matchings',
    'Hub': 'Perfect matchings, scores and localization at the completed component',
    'PocketPatterns': 'Pocket pattern projection and its two exposed vertices',
    'Projection': 'Two-hole projection and disjoint port assignments',
    'Rewards': 'Compulsory pocket rewards and the exact allocation test',
    'LiftPatterns': 'Lifting the chain solution through disjoint pocket patterns',
    'BoundedDecision': 'Bounded deficient search and ordinary chain equivalence at distance two',
    'MarkerBlocks': 'Disjoint row blocks and the exceptional marker classification',
    'MarkerMap': 'Projection of perfect matchings and pair deletions to simultaneous markers',
    'MarkerLift': 'Perfect matching lifting and tight cut transport for the simultaneous quotient',
    'Certificates': 'Attained laminar optima and finite search certificates',
}
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|implemented_by|native_decide|"
    r"partial|opaque|extern|run_tac|run_cmd|trustCompiler)\b")
DECL = re.compile(r"^(theorem|lemma|def|abbrev|structure|inductive)\s+([\w.']+)(?=\s|$)")
OTHER = re.compile(r"\b(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|example)\b")
RECORD = re.compile(
    r"^'([\w.']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",
    re.MULTILINE)
DIAGNOSTIC = re.compile(r"\b(?:warning|error)(?:\([^)]*\))?:", re.IGNORECASE)


def scan(path):
    lines = path.read_text(encoding="utf8").splitlines()
    for number, line in enumerate(lines, 1):
        if bad := FORBIDDEN.search(line):
            raise SystemExit(f"Forbidden token {bad[0]} in {path.name} at line {number}")
    return lines


def inventory():
    cfg = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf8"))
    expected = [*MODULES, VERIFY.stem]
    libs = [lib for lib in cfg["lean_lib"] if lib["name"] == "TopEndGeneral"]
    if libs != [{"name": "TopEndGeneral", "roots": expected}] or cfg["defaultTargets"] != ["TopEndGeneral"]:
        raise SystemExit("Review the TopEndGeneral library roots and default build target.")
    sources = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*.lean")
               if ".lake" not in p.relative_to(ROOT).parts and p != VERIFY}
    diff = sources ^ {mod + ".lean" for mod in MODULES}
    if diff:
        raise SystemExit(f"Missing or unexpected sources {sorted(diff)}")
    items = []
    for mod in MODULES:
        stack = []
        for number, line in enumerate(scan(ROOT / (mod + ".lean")), 1):
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end "):
                if not stack or stack.pop() != line.split()[1]:
                    raise SystemExit(f"Mismatched namespace at {mod}:{number}")
            elif match := DECL.match(line):
                kind, name = match.groups()
                items.append((mod, number, kind, ".".join([*stack, name])))
            elif OTHER.search(line):
                raise SystemExit(f"Unindexed declaration at {mod}:{number} {line}")
        if stack:
            raise SystemExit(f"Unclosed namespace in {mod}")
    if len(set(x[3] for x in items)) != len(items) or set(x[0] for x in items) != set(MODULES):
        raise SystemExit("Duplicate declaration or empty module.")
    return items


def queries(items):
    lines = ["module", *("import " + m for m in MODULES), "", "set_option pp.universes false"]
    for mod, title in MODULES.items():
        lines.extend(["", "/- " + title + " -/"])
        lines.extend("#check " + name for m, _, _, name in items if m == mod)
    lines.extend(["", "/- Transitive dependencies -/"])
    lines.extend("#print axioms " + name for _, _, _, name in items)
    return "\n".join(lines) + "\n"


def run(*command, source=None):
    print("Running", *command, flush=True)
    proc = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          input=source.encode("utf8") if source else None)
    output = proc.stdout.decode("utf8").replace("\r\n", "\n")
    print(output, end="" if output.endswith("\n") else "\n", flush=True)
    if proc.returncode or DIAGNOSTIC.search(output):
        raise SystemExit(f"Failed command or compiler diagnostic in {' '.join(command)}")
    return output


def dependencies(items, output):
    expected = [name for _, _, _, name in items]
    checked = re.findall(r"^((?:General|TopEnd)\.[\w.']+)(?=\s)", output, re.MULTILINE)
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
    lines = ["# TopEndGeneral declaration index", "",
             f"Lean checked **{proofs} theorems** and **{len(items)-proofs} other declarations** "
             f"in {len(MODULES)} source modules. The final column lists transitive primitive "
             "dependencies. The query module adds no declarations.", "",
             "[Report guide](README.md) · [Queries](VerifyTopEndGeneral.lean) · [Lean output](verification.log) "
             "· [Audit](audit.log) · [Kernel replay](replay.log)", ""]
    for mod, title in MODULES.items():
        group = [entry for entry in items if entry[0] == mod]
        lines.extend([f"## {title}", "", f"[{mod}.lean]({mod}.lean) · {len(group)} declarations", "",
                      "| Declaration | Kind | Source | Dependencies |", "|---|---|---|---|"])
        for _, num, kind, name in group:
            used = ", ".join(sorted(deps[name])) or "None"
            lines.append(f"| `{name}` | {kind} | [L{num}]({mod}.lean#L{num}) | {used} |")
        lines.append("")
    return "\n".join(lines)


def replay():
    # Call LeanChecker directly on exact module names, avoiding prefix discovery.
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
        raise SystemExit("Incomplete kernel replay.")
    (ROOT / "replay.log").write_text(output, encoding="utf8")
    print(f"Kernel replay passed for {len(modules)} modules.", flush=True)


def protected_files():
    import protect
    protect.check()


def main():
    sys.stdout.reconfigure(encoding="utf8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="write the query module only")
    parser.add_argument("--protected", action="store_true", help="verify the protected SHA-256 inventory")
    parser.add_argument("--replay", action="store_true", help="replay all authored modules in the kernel")
    args = parser.parse_args()
    if args.protected:
        protected_files()
    items = inventory()
    expected = queries(items)
    if args.generate:
        VERIFY.write_text(expected, encoding="utf8")
        print(f"Generated {len(items)} query pairs.")
        return
    if not VERIFY.exists() or VERIFY.read_text(encoding="utf8") != expected:
        raise SystemExit("Missing or stale query module. Review the sources and run with --generate.")
    scan(VERIFY)
    print(f"Authored Lean sources: {len(MODULES)+1}. Forbidden whole tokens: 0.", flush=True)
    run("lake", "build")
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
    print(f"Previous and new theorems: 827 + {proofs} = {827+proofs}")
    print("PASS")


if __name__ == "__main__":
    main()
