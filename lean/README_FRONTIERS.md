# Frontiers proof guide

The [declaration index](INDEX_FRONTIERS.md) links each result to its Lean source and lists its primitive dependencies. All names below are relative to `Matching`. The statements formalize the combinatorial results of the [report](../frontiers/report.md) and [sparse addendum](../frontiers/sparse_addendum.md). Complexity classifications and running times remain in the manuscripts.

## Main results

| Manuscript | Lean entry points | Conclusion |
|---|---|---|
| Report §2, (1) | [Wall.layers and fronts](Frontiers/WallCounts.lean#L36), `rowBound`, `colBound` | The two intervals and both free-end degree bounds hold whenever at least one row is free. |
| Report §2, (2) | [Wall.Data.closure](Frontiers/WallClosure.lean#L161) | Every size-`s` set with small image is exactly the group union selected by a square, and conversely. |
| Report §2, Theorem 1 | [forced](Frontiers/WallGraph.lean#L143), [hardness and dichotomy](Frontiers/WallGraph.lean#L410), [everyResidue](Frontiers/WallGraph.lean#L448) | Exact surplus, a perfect matching, connectedness, forced ends and size, the two values of `worst` and `beta`, and the prescribed deficit and residue. |
| Report §4 | [Ports.feasible](Frontiers/ClosedPart.lean#L225), `noCross`, [sameCosts and alternative](Frontiers/ClosedPart.lean#L301) | Directed reachability from the free column, restriction and extension preserving all costs, and the undirected radius alternative. |
| Report §4 | [Repair.characterization and uniqueRow](Frontiers/RepairLabels.lean#L74) | Labels characterize cost above the budget. A balanced matching with only column `y` free has exactly one free row. |
| Addendum §2.1 | [Ranking.transfer](Frontiers/SCCTransfer.lean#L335) and [Ranking.attainable](Frontiers/SCCTransfer.lean#L444) in `Ports` | Every matching decomposes along one component path. Independent internal choices attain exactly the possible global costs. |
| Addendum §3 | [cloneSat](Frontiers/Cloning.lean#L95), [Order.noK33 and elimination](Frontiers/GuardClass.lean#L18), [uniform](Frontiers/GuardRouting.lean#L214), [prescribed](Frontiers/Guard4.lean#L83), [baseCosts, costFive and reduction](Frontiers/Guard4.lean#L149) | Cyclic cloning, the forward degree bound, both base bounds, and the unrestricted SAT equivalence. Cost five forces the tip and `y`. |
| Report §3.1 and addendum §§4.1, 5 | [LocalCompletion](Frontiers/SparseBounds.lean#L49), [C4FreeUpper](Frontiers/SparseBounds.lean#L101), [HighGirthUnique](Frontiers/SparseBounds.lean#L171), [missingEven and noShortPath](Frontiers/SparseBounds.lean#L296) | The local window determines survival. The density bound gives `worst ≤ 4`. Short paths are unique under the cycle bound, with an exact even-edge test. |

## Conventions and hypotheses

- The report uses positive budgets. The wall writes `s = r + 1` with `s > 0`, and the construction writes `k = d + 3` with `d` a natural number. On YES instances `beta + 1 = n` avoids truncated subtraction.
- The positive-budget hypothesis in the label equivalence is necessary. At zero, a matched row must have label 0 and its column must have label 1, contradicting equality. Soundness holds for any budget.
- The perfect matching indexes both shores. An edge from row `i` to column `j` is an arc from `i` to `j`. The diagonal is the given perfect matching. Feasibility uses the entire reachable set from `j`. Cost preservation works on any successor-closed set containing both ends. [Defect.inducedCost](Frontiers/ClosedPart.lean#L209) identifies each internal cost with `ell` on the induced graph.
- `Guard.Formula` has a nonempty occurrence set and no empty clause. `Three` limits clause size to three. `graph 0` is the base and `guard4 = graph 1` includes the tail. The elimination certificate bounds all neighbors of equal or higher rank, so any tie order works. This gives the requested forward-edge formulation of the arboricity bound.
- High girth quantifies over Mathlib simple cycles. The even edges are numbered from one. For a single edge there is no even edge to omit, while absence of a short path always gives cost above the budget.

## Reproduce the checks

Use the project's pinned Lean and Mathlib **v4.37.0-rc1** and Python 3.10 or later. Run these commands from this directory with the prepared cache.

```sh
lake build
python -B audit.py
python -B audit_frontiers.py
```

The authored sources of the `Frontiers` Lake library live in [Frontiers/](Frontiers/). Lake stores build artifacts in the project-level `.lake/build` directory.

The [Frontiers audit](audit_frontiers.py) inventories the nested sources, scans the forbidden tokens, checks the generated [verification module](Frontiers/VerifyFrontiers.lean), builds the library, and validates both Lean outputs for every indexed declaration. It rejects diagnostics and dependencies outside `propext`, `Classical.choice`, and `Quot.sound`. After changing the declarations, run `python -B audit_frontiers.py --generate`, review the queries, then rerun the audit.

