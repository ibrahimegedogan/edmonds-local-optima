# Section 7 · Split grids and matching mimicking networks

The combined theorem [`Blossom.Grid.sectionSeven`](src/ArmChoices.lean#L163) formalizes the construction and replacement bound in [§7 of the report](../../report.md#7-what-an-ordinary-ball-can-hide) for all positive integers $m,k$. The [index](INDEX.md) links every new declaration to its source. The [audit](audit.log), [full Lean output](verification.log) and [kernel replay](replay.log) record the checks.

## What Lean proves

The construction has $2m$ rows and $m$ columns, with an input and an output at each grid point. The [grid order](src/ArmChoices.lean#L148) is $4m^2$. The surrounding graph has a perfect matching. Its split grid $K$ is precisely $C$ minus the closed radius-$2k$ ball at $y$. It forms one component of the complement of the ball, and its boundary consists of the $2m$ distinct terminal tips.

For **every** subset $U$ of those tips, there is a matching covering exactly $K$ and $U$ if and only if $|U\cap L|=|U\cap R|$. Any finite simple graph $H$ preserving that behavior for the same labels satisfies

$$
m\le 4(\operatorname{tw}(H)+1).
$$

This is the integer form of $\operatorname{tw}(H)\ge m/4-1$. The statement allows arbitrary internal vertices and edges, including edges between terminals. It imposes no planarity hypothesis on the replacement.

## Reading the modules

1. [SplitGrid](src/SplitGrid.lean) uses zero-based `Fin` indices. The two Boolean values distinguish input from output and left from right. [`wire`](src/SplitGrid.lean#L38) specifies the internal pair, rightward and downward arcs, and the two terminal attachments. Adjacency takes the symmetric closure. The matching support excludes all unused terminals. [Shore counting](src/SplitGrid.lean#L121) proves necessity.
2. [GridRoutes](src/GridRoutes.lean) sorts both selections. Route $j$ bends in column $m-1-j$ with zero-based numbering. [Disjointness](src/GridRoutes.lean#L36) and [consecutive levels](src/GridRoutes.lean#L76) give a [matching](src/GridRoutes.lean#L165) using every route and pairing the unused cells internally. [`gridSignature`](src/Mimicking.lean#L46) restates the result for one subset $U$.
3. [GridEmbedding](src/GridEmbedding.lean) adds $x,a,z,y$, the arms and the joins between paired arms. It proves [perfect matchability](src/GridEmbedding.lean#L121) and computes [the Gallai–Edmonds sets](src/GridEmbedding.lean#L138) using the earlier definitions. [GridBall](src/GridBall.lean) proves [exact tip distances](src/GridBall.lean#L66), [the exterior equality](src/GridBall.lean#L78), [the boundary count](src/GridBall.lean#L162), [component membership](src/GridBall.lean#L182) and [a triangle for $m\ge2$](src/GridBall.lean#L206). [`exteriorSignature`](src/Mimicking.lean#L52) tests the matching relation in this ambient graph. The embedding here is the graph construction and the equality with the Gallai–Edmonds exterior. The topological planar drawing remains in the manuscript.
4. [ArmChoices](src/ArmChoices.lean#L104) constructs a matching of the arms leaving the tips of any union of consecutive pairs available. [Every even request size](src/ArmChoices.lean#L128) up to $m$ is attainable on each side. The matching on the arms extends across $C$ using the grid exactly for equal counts.
5. [WeightedCentroid](src/WeightedCentroid.lean#L57) minimizes the sum of distances from a tree node to the bags assigned to the terminals. Assignments can repeat, giving the weights. Each branch has at most half the total weight. [Running intersection](src/WeightedCentroid.lean#L84) transfers this separator to the graph. Whole groups outside the separator provide opposite label selections.
6. [MatchingLinks](src/MatchingLinks.lean) overlays a matching for no terminals with one for a balanced selection. [Switching one component](src/MatchingLinks.lean#L34) forces equal counts there. The degree sum and connectedness allow at most two selected terminals per component. Thus [distinct left terminals](src/MatchingLinks.lean#L107) need [distinct vertices of the separator](src/MatchingLinks.lean#L132). The proof first bounds [every decomposition](src/MatchingLinks.lean#L157), then takes the [least width](src/MatchingLinks.lean#L187) using the existing `Blossom.TreeBags` convention.
7. [Mimicking](src/Mimicking.lean#L61) uses an injection of the $2m$ labels into the replacement. Every vertex outside the image is internal. [`mimickingBound`](src/Mimicking.lean#L66) transfers exact agreement with the grid to the general separator theorem.

## Reproduction

The earlier libraries cover 271 Matching, 149 Frontiers and 127 Blossom theorems. The [separate §7 run](audit.log) checks 80 more theorems and 33 supporting declarations, bringing the combined theorem count to **627**.

Use the [parent project's Lean and Mathlib pins](../lean-toolchain) and Python 3.11 or later. From `nonbipartite/lean/`, run

```sh
python -B audit.py --protected --replay
python -B Section7/audit_section7.py
```

The authored sources and the [query module](src/VerifySection7.lean) live in [src/](src/) and build directly as the `Section7` library target in [../lakefile.toml](../lakefile.toml). Use the repository root `verify_all.py` to build and replay this extension alongside `Blossom`.

The root `verify_all.py` compiles the `Section7` modules together with `Blossom`, checks every signature and transitive axiom report, and replays all compiled declarations with LeanChecker. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

The [Matching](../../../lean/audit.py) and [Frontiers](../../../lean/audit_frontiers.py) regression audits run from `matching_threshold/lean/` with `python -B audit.py` and `python -B audit_frontiers.py`.
