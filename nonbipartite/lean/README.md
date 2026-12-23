# Simple augmentation in general graphs

This Lean 4 library accompanies the [nonbipartite report](../report.md). The two central results are [`samePaths`](NoLeak.lean#L123), which preserves every simple augmenting path on restriction, and [`contactBound`](PlanarContact.lean#L73), which bounds the number of marked internal vertices using a forbidden minor.

The [audit](audit.log) checks **127 theorems and 82 other declarations** in the `Blossom` namespace. The [declaration index](INDEX.md) links each to its source and lists its transitive primitive dependencies. [VerifyBlossom.lean](VerifyBlossom.lean) contains the queries and [verification.log](verification.log) contains their complete Lean output.

## Reading the proofs

A matching is a symmetric relation on adjacent vertices with at most one mate per vertex. `PM G S M` means its support is exactly $S$. A `Near G M x y` has distinct free ends and covers every other vertex. A [path](SimpleRoutes.lean#L17) stores only its ordered interior list $p$. Its full vertex list has no repetitions and its edge length is $|p|+1$. `Steps` checks the matched edges. [`alternating`](NoLeak.lean#L30) proves that the other edges are unmatched when the matching is valid and the last end is free. The cost [`ell`](NoLeak.lean#L130) is the least budget allowing a simple augmentation and is infinite when none exists.

### Separation and no leak

For a pivot $y$, the set $D$ consists of vertices $x$ for which a near-perfect matching exposing $x,y$ exists. The core is $D\cup A\cup\{y\}$ and $C$ is its complement. The finite exchange proof in [`keepEdge`](BlossomMatching.lean#L116) maximizes agreement with a target matching while retaining one edge. It gives [separation](BlossomMatching.lean#L146) and [a perfect matching on $C$](BlossomMatching.lean#L160).

[`evenPrefixes`](NoLeak.lean#L55) moves the exposed vertex along a simple alternating prefix. [`noLeak`](NoLeak.lean#L71) then places every vertex of an augmentation in the core. [Restriction](NoLeak.lean#L151) and [extension by any perfect matching on $C$](NoLeak.lean#L156) preserve cost. [`attainable`](NoLeak.lean#L175) equates the two sets of attainable costs for each feasible pair, including infinite cost. The operation `inside G S` keeps the ambient vertex type and isolates vertices outside $S$. Coverage is always imposed on the stated support.

### Planar contact and completion

[`Minor33`](MinorContacts.lean#L25) is a six-branch-set model of a $K_{3,3}$ minor. [`branchConnected`](Contraction.lean#L15) proves that the cut definition of a branch agrees with connectedness of the induced graph in Mathlib. [Three disjoint interiors](MinorContacts.lean#L85) give the forbidden minor with the two endpoints and one connected exterior set on the opposite side. Consequently [the union of at most two interiors](MinorContacts.lean#L99) meets every marked path. Splitting at one such meeting gives the shorter path for the induction. The recurrence counts unordered endpoint pairs.

$$
F(0)=F(1)=0,\qquad
F(d)=2(d-1)+\binom{2d}{2}F(d-1)\quad(d\ge 2).
$$

[`apexContact`](PlanarContact.lean#L98) covers a single new apex. [`exteriorBound`](PathCore.lean#L48) uses an entire exterior component directly and gives $|T_K|\le 2+F(d)$, allowing both prescribed ends. This bound concerns the union of short odd paths. An arbitrary radius ball can have unboundedly many contacts.

| Report | Lean entry points | What is checked |
|---|---|---|
| §2.1–2.2 | [Walk lower bounds](WalkLimits.lean#L109), [switch lower bound](WalkLimits.lean#L140), [ten vertices](WalkExamples.lean#L124), [sixteen vertices](WalkExamples.lean#L209) | A false walk decision requires budget at least four and order at least ten. A decision changed by a switch on $C$ requires five and sixteen. Both bounds are attained. The examples use a proved finite enumerator and kernel reduction. |
| §3 | [Minimum weight](RepairCost.lean#L154), [small budgets](SmallBudgets.lean#L42), [conflict test](SmallBudgets.lean#L72), [deletion test](SmallBudgets.lean#L102) | New edges are counted as unordered pairs. Every finite budget agrees with the perfect matching weight test. A minimizing perfect matching exists when any does. |
| §5 | [Pivot alternative](SmallBudgets.lean#L141) | At positive budget a far feasible endpoint gives a witness, or the core lies in the ambient radius-$2k$ ball and the decision localizes. |
| §6.2 | [Radius](PathCore.lean#L28), [short-path equivalence](PathCore.lean#L68) | Provided a qualifying odd path exists, the short-path core has radius at most $d$ from $x$. Preservation of short augmentations also covers the empty path family. |
| §6.3 | [Projection](Completion.lean#L79), [assembly](Completion.lean#L115), [bounded tables](Completion.lean#L216) | A single terminal label prevents duplicate use. Selected terminals must be matched outside the core. The decision equivalence uses the actual connected components of the complement. |
| §6.3 | [Running intersection](Bags.lean#L53), [contracted radius](Contraction.lean#L86), [prescribed reduction](Contraction.lean#L136) | Replacing each component node by its whole boundary gives a bag for each table and preserves a tree decomposition. Only original edges enter the path and matching tests. |
| §8 | [Upper bound](Extendable.lean#L16), [small orders](Extendable.lean#L43), [eight vertices](Extendable.lean#L90), [all positive parameters](Family.lean#L198) | The connected eight-vertex graph has every edge extendible and maximum cost three. Smaller eligible orders obey the proposed bound for $r=1$. For every $r>0$ an $r$-extendable graph on $4r+4$ vertices has a cost-three witness exceeding the proposed ceiling. |

## Scope of the formalization

The contact hypothesis is exclusion of a $K_{3,3}$ minor in the ambient graph. The topological implication from planarity is external. With $d=2k-1$, the bag theorem takes an incidence tree decomposition of bag size at most $3(d+1)+1$ as input and produces one with bag size at most $(2+F(d))(3(d+1)+1)$. The planar radius-to-treewidth theorem, planar drawings, model checking, running times and complexity classifications remain in the report. The remote-edge construction in §2.3 and the grid and replacement lower bound in §7 are also outside this library.

## Reproduce the checks

Use Lean and Mathlib **v4.37.0-rc1** and Python **3.11 or later**. Run from this directory. The separate [Lake project](lakefile.toml) shares the pinned package directory at `../../lean/.lake/packages` with the original project and stores its own compiled files under `.lake/build`. The [manifest](lake-manifest.json) pins Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. For a fresh checkout, prepare the [sibling cache](../../lean/README.md) first.

```sh
python -B audit.py --protected --replay
```

This builds the library, rejects compiler diagnostics, checks the source inventory, scans for forbidden tokens and verifies the exact ordered output of every `#check` and `#print axioms` query. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. In this standalone export, use the root `verify_all.py` (or `python -B audit.py --replay` without `--protected`) to build and replay the library. After changing the declarations, regenerate the query module with `python -B audit.py --generate`, review it and rerun the audit.

The optional `--replay` flag loads each compiled module with its imports and rechecks its new declarations through the Lean kernel. It uses the pinned toolchain's `replayFromImports` routine from LeanChecker on the exact module list, including the generated verification module. The [replay log](replay.log) records each successful module. This is a second check by the same kernel.

The original [Matching](../../lean/audit.py) and [Frontiers](../../lean/audit_frontiers.py) audits run separately from `../../lean`. They cover 271 and 149 theorems respectively. Neither original verification module imports this library.
