"""Verify the authored TopEndC3 sources, their public queries and kernel dependencies."""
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
VERIFY = ROOT / "VerifyTopEndC3.lean"
MODULES = {'Radius': 'Radius, witness and twin reduction', 'DualMass': 'Arbitrary score and cut charges', 'Interfaces': 'Exposed neighbors and split interfaces', 'Embedding': 'Change of vertex type', 'Cone': 'Universal apex and odd columns', 'Prices': 'Integral assignment prices and missing pairs', 'Deficient': 'Universal rows and real deficient order', 'RowPrices': 'Counting distinct projected contacts', 'Arms': 'Layered arms and the selected pairs'}
MODULES['FiniteChecks'] = 'Finite matching and price certificates'
MODULES['LevelExamples'] = 'Sharp deletion classes at score two'
MODULES['EightPorts'] = 'An allowed component and an eight-port pocket'
MODULES['SixNeighbors'] = 'Six exposed allowed neighbors in the eight-vertex example'
MODULES['LargeColumn'] = 'Large columns in split-free elementary graphs'
MODULES['DualTree'] = 'Inclusion tree and rational path metric'
MODULES['LowPoints'] = 'High classes, deep edges and centroids'
MODULES['Trimming'] = 'End trimming and shallow cut count'
MODULES['Guards'] = 'Nested chains and two surrounding tight interfaces'
MODULES['Restoration'] = 'Recursive lifting of splits and original allowed boundary bounds'
MODULES['CrossingSets'] = 'Exact crossing sets, splicing and conditional overlap vectors'
MODULES['VectorBounds'] = 'State bound, spanning tree codes and reward dominance'
MODULES['VectorDP'] = 'Exact vector recurrence and elementary chain test'
MODULES['Localization'] = 'Simultaneous active component and exterior cut bounds'
MODULES['LocalPatterns'] = 'Projection and obligatory rewards with general local caps'
MODULES['SpecialPockets'] = 'Special pocket count and residual component containment'
MODULES['Cutwidth'] = 'Refinement of the chain to single vertex steps'
MODULES['JointGroups'] = 'Joint residual matching tests and unique owners'
MODULES['BranchMetric'] = 'Cut coordinates of an omitted branch'
MODULES['BranchBill'] = 'Dual cost of removing a branch at a low point'
MODULES['Portion'] = 'Disjoint branches and the clipped cost identity'
MODULES['ClippedCount'] = 'Clipped matching inequality in Equation 5'
MODULES['Rims'] = 'Maximal disjoint removals and the four boundary directions'
MODULES['Intervals'] = 'Label bound for an interval of deep shores'
MODULES['DeepSpan'] = 'Deep mass between the two extremes of a routed edge'
MODULES['Windows'] = 'Bounding mass on both sides of a deep shore'
MODULES['GeneralChain'] = 'Unconditional chain, allowed cutwidth and elementary test'
MODULES['SimultaneousCaps'] = 'Independent component optima and the bounded paid remainder'
MODULES['FullProjection'] = 'Projection allowing paid edges in other components'
MODULES['Cells'] = 'Partition by exclusive pocket membership'
MODULES['FixedEdges'] = 'Bounded fixed edges and untouched ordinary contacts'
MODULES['GroupRewards'] = 'Obligatory reward assignment and injectivity'
MODULES['GroupLifting'] = 'Joint group realization and local soundness'
MODULES['ZoneGroups'] = 'Free matchings on entire residual pocket groups'
MODULES['CellCompleteness'] = 'Realizing all mandatory rewards from a witness'
MODULES['BoundedSearch'] = 'Simultaneous global decision on a graph of capped deficiency'
MODULES['GlobalDecision'] = 'Strict drop and budget equivalences for all finite simple graphs'
MODULES['StripGraph'] = 'The strip and its ordered positive and negative vertices'
MODULES['StripBrick'] = 'Connectivity and two-deletion matchings in the strip'
MODULES['StripMatchings'] = 'Explicit near and attaining perfect matchings'
MODULES['StripDual'] = 'Unit gap masses and feasibility of the rational strip dual'
MODULES['StripValue'] = 'Exact score two by duality and attainment'
MODULES['StripWindows'] = 'Tight cut constraints on consecutive windows'
MODULES['StripOptimal'] = 'No nontrivial tight cut and exclusion of score one'
MODULES['ShortChanges'] = 'Strict drop at radius three and short matching replacements'
MODULES['ThreeChanges'] = 'Two displaced pairs and injectivity of partners'
MODULES['BicliqueGraph'] = 'Padded matrix, ordinary edges and two extra edges'
MODULES['OrdinaryGrid'] = 'Padding equivalence, ordinary completion and connectivity'
MODULES['ReductionBrick'] = 'Balanced deletions and bicriticality of the enlarged graph'
MODULES['FreeEnds'] = 'Free sides and exclusion of both added matching edges'
MODULES['PartnerSets'] = 'Unrestricted witnesses force the padded missing rectangle'
MODULES['MiddlePair'] = 'Forced middle edge and prescribed bipartite matchings'
MODULES['RectangleMatching'] = 'A square gives a resistant matching without fixing opponents'
MODULES['BrickReduction'] = 'Balanced Biclique equivalence on bricks for both decisions'
MODULES['BarrierFamily'] = 'Odd component families obtained from an incompatible pair'
MODULES['DenseFamily'] = 'Minimal balanced families and realization of every contact'
MODULES['ShoreFamily'] = 'A one-sided barrier when a connected cut has no usable edge'
MODULES['BarrierCrash'] = 'Bicriticality and three-connectivity exclude the restored barrier'
MODULES['TightShores'] = 'Connectivity and shrinking nontrivial tight shores'
MODULES['TightEnds'] = 'Finding a crossing with connected residual shores'
MODULES['StarShore'] = 'Restoring two deleted endpoints or a deleted star'
MODULES['BrickCuts'] = 'Nontrivial tight cuts are impossible in a three-connected bicritical graph'
MODULES['BrickDual'] = 'Vertex potential bounds and the deficit inequality in Equation 7'
MODULES['GoodRun'] = 'Rational mass and slack charges and fourteen consecutive indices'
MODULES['RunLayers'] = 'Selected two-vertex layers and absence of a separating mass'
MODULES['LayerMetric'] = 'Integer bounds from the rational cut distances'
MODULES['BrickGeometry'] = 'Thirteen regular layers from an unrestricted score-two witness'
MODULES['LayerEdges'] = 'A low seed and the forced three neighbors'
MODULES['ForcedLinks'] = 'Propagation across five layers and the two length-three jumps'
MODULES['Subdivision'] = 'Explicit disjoint paths and the order 8430 ceiling'
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|implemented_by|native_decide|"
    r"dbg_trace|lcProof|partial|opaque|extern|run_tac|run_cmd|trustCompiler)\b")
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
    libs = [lib for lib in cfg["lean_lib"] if lib["name"] == "TopEndC3"]
    if libs != [{"name": "TopEndC3", "roots": expected}] or cfg["defaultTargets"] != ["TopEndC3"]:
        raise SystemExit("Review the TopEndC3 library roots and default build target.")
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
    checked = re.findall(r"^((?:C3)\.[\w.']+)(?=\s)", output, re.MULTILINE)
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
    lines = ["# TopEndC3 declaration index", "",
             f"Lean checked **{proofs} theorems** and **{len(items)-proofs} other declarations** "
             f"in {len(MODULES)} source modules. The final column lists transitive primitive "
             "dependencies. The query module adds no declarations.", "",
             "[Report guide](README.md) · [Queries](VerifyTopEndC3.lean) · [Lean output](verification.log) "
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
    print(f"Previous and new theorems: 1313 + {proofs} = {1313+proofs}")
    print("PASS")


if __name__ == "__main__":
    main()
