# Attempts to disprove the matching results

[Main proof](../matching_note.md) · [Literature and dating](audit.md)

**Result.** No mathematical counterexample found. One proposed way to construct a witness failed. It was a mistake in my new test. The revised proof specifies a successful choice explicitly. The calculations below test finite instances. The arguments in the note establish the general claims.

## A failed test worth keeping

Use h = 2, p = 1, k = 3, s = 2 with only A(1,1) = 1. In the padded block B there are three low indices. The last is the all-ones padding index. We need q = 2.

| Choice on both sides | Missing ordinary edges between the selected sets | Cost to repair |
| --- | --- | ---: |
| First two low indices, {1,2} | Only (1,1). For example (1,2) remains available. | 3 |
| Planted index plus the padding, {1,3} | All four are missing. | 4 |

The original draft asked for a q-square of ones to obtain the larger cost. I initially implemented the stronger and false assertion that a consecutive prefix always works after moving the planted square to the beginning of A. The script now takes the p planted indices and the s − 1 added indices on each side. This choice is guaranteed. It need not be unique. The earlier failure did not produce a graph with the wrong decision answer.

## Proof checks

| Attempted failure | Reason it fails or correction needed |
| --- | --- |
| A disconnected collection of exchanges achieves an improvement that no short path witnesses. | In the symmetric difference at least one component has positive gain. A matching difference has only alternating paths and cycles. A positive component is an augmenting path and uses at most the full insertion budget. |
| A free private column breaks the count d per attached path. | Starting at that column, walk away from the root. On entering a private row by an unmatched edge, any matched edge must continue outward. The final row has no outward edge, giving a free endpoint after at most d insertions. |
| A projected free root might have its free row in the middle of the path. | This is possible. If the hole is at row i, rows 0 through i − 1 force consecutive pairs toward the hole. Walking backward adds i ≤ d insertions to the projected augmentation. Only the constructed lift puts all free rows at tips. |
| Every way of adding d edges per path would work for the lift. | False. Take original edges uA, vA, vB and matching {vA}. This is 1-maximal. Pairing every private column internally leaves the original cost-two improvement u–A–v–B in place. The lift in the proof shifts the pairs at free roots. |
| The planar proof silently requires that 4 divides the vertex count. | In a cubic graph each closed neighborhood has size four. The packing size cannot reach ⌈v/4⌉ when 4 does not divide v. The threshold uses ⌊3v/4⌋. The triangular prism on six vertices checks this case. |
| A solution may leave two or more holes, invalidating a one-pair search. | For successive shortest augmentations, the difference after both contains at least two disjoint augmentations of the first matching. Therefore the second cost cannot be smaller. In the constructed graph a direct, stronger bound gives cost at most k − 1 when there are two or more free rows. |
| A matched edge in the forbidden rectangle would give a repeated vertex in the five-edge path. | Such an edge gives a three-edge path instead. The edge between the two free vertices is checked separately. |
| A row set mixing ordinary and prefix vertices spoils the surplus. | With only low ordinary rows its size is at most ds + 1 + t and it sees at least ds + m − t columns. The difference is s. A high row misses at most y. Missing y excludes all q members of P. For the extension claim, after deleting a pairs the remaining neighborhood has size at least min(n − a, cardinality of the set + r − a). |
| Counting reachable rows from a single starting point misses other free rows. | Start with the full free set F. A failed round yields the disjoint union of F and the mates of the neighbor columns. Its size grows by at least the size of F plus s − 1. For d = 0 the prefix is empty and the only special row is x. |
| An ordinary target column may have too few useful incoming edges. | A reached ordinary row has at least m − t = t + s + 1 ordinary neighbors. If all are occupied, at most s mates are special and at most t ordinary mates miss the target. The strict extra one matters. Any repeated vertices in an alternating directed walk can be removed. |
| A shortcut across prefix layers still permits an obstruction. | Once every special row except one is matched to a prefix column, reaching index i forces index at least i + 1 next round until the last layer. If the last layer is reached early, the remaining cost is at most four. This forces x free and Cᵢ matched to Xᵢ in every deficient k-maximal matching. Page 5 proves the count. |
| A path leaves the prefix, returns, and exits cheaply elsewhere. | Take its last exit. In the selected witness, reaching any exit requires at least d forward steps before that edge. The suffix from the last exit is a valid reduced augmentation. Conversely a reduced path can be prefixed by d steps. |
| The size bound is constant or includes α = 1/k. | The threshold n − 1 depends on the instance. The extension claim is for each fixed 0 < α < 1/k. A surplus of at least ⌊n/k⌋ already forces all k-maximal matchings to be maximum. |

## Direct tests of the private-path reduction

[paths.py](paths.py) evaluates β on the original small bipartite graph by comparing each matching with **every** matching one larger. It tests the transformed graph using a separate formulation. For every simple odd path of length at most 2k − 1, require an endpoint to be matched or an even-position edge to be absent from the matching. Under the matching constraints these clauses forbid exactly the augmenting paths. Test the predicted minimum and one less. A negative upper bound is rejected directly.

| Family | Checks of the predicted minimum | Result |
| --- | ---: | --- |
| Every labeled bipartite graph with 1–3 vertices on each side, 682 graphs, j = 1,2,3 and d = 1,2,3 | 6,138 | All passed |
| Incidence graphs of every labeled simple graph on 1–5 vertices, 1,099 inputs, k = 1,2,3 | 3,297 | All passed |
| K₄, the triangular prism, the cube and K₃,₃, each with k = 1,2,3,4 | 16 | All passed |

This is **9,451 threshold checks**, with overlap between families. K₃,₃ checks the incidence identity outside the planar class. The four packing numbers were 1, 1, 2 and 1.

## Adversarial tests of the balanced construction

[counterexamples.py](counterexamples.py) constructs its own adjacency matrix and treats every entry of the original h-square and every matched edge as a Boolean choice. It allows arbitrary exposed vertices. Reachability clauses propagate along every available forward edge and back along matched edges. A reachable column cannot be free within the tested budget. One-way implications suffice because actual reachability is the least closed assignment. Extra reachability can only add restrictions.

The grid uses h = 1 through 4, every 1 ≤ p ≤ h, k = 3 through 6 and s = 2,3. It also includes (h,p,k,s) equal to (5,3,4,2), (5,4,5,2), (3,2,8,2), (2,2,5,5), (6,2,3,2). The 85 settings refer to families of matrices, with no random sampling in the SAT model. ℓ is the cheapest augmentation in new edges.

| Proposed counterexample | Settings | Outcome |
| --- | ---: | --- |
| No p-square of ones, but some nonperfect matching has ℓ > k | 85 | None |
| Some nonperfect matching has ℓ > k + 1 | 85 | None |
| At least two free rows and ℓ > k − 1 | 85 | None |
| A free ordinary row or a free column other than y, with ℓ > k | 85 | None |
| A free prefix column and ℓ > d when d > 0 | 64 | None |
| A nonperfect matching with ℓ > k violates the prescribed endpoints or prefix pairing | 85 | None |
| Positive control, some matrix permits ℓ > k | 85 | Found in all |
| Positive control, some matrix without the square permits ℓ > k − 1 | 85 | Found in all |

**489 counterexample queries and 170 positive controls.** CaDiCaL 1.9.5 and Glucose 4.2 agreed. They use the same clauses, so these are not independent mathematical proofs. Each positive model was checked by minimum-cost assignment. Old edges cost zero and new ones cost one. Adding n − 1 − |M| dummy rows and columns on each side, with no dummy-to-dummy edges, forces exactly |M| + 1 real edges. This avoids the search recurrence entirely. No machine-checkable unsatisfiability proofs are claimed.

The [primary log](symbolic_runs.csv) and [repeat log](sat_runs.csv) agree on the first five tests and the two controls. The [layer log](layers.csv) gives the final stronger test. The repeat uses only permutations of vertices with identical neighborhoods. The main run can also relabel rows and columns of the unknown matrix independently. All queries are invariant under these permutations. To see that simultaneous sorting of mates is safe, assign unmatched vertices the opposite index n, use indices 0 to n − 1 for real vertices, and minimize the sum of squared index differences of matched pairs and unmatched-to-dummy pairs. Any inverted adjacent mates in an allowed group can be exchanged to strictly reduce that sum. Two small settings were also rerun without sorting.

The witness test separately evaluates two costs for each h = 1 through 8, all p, k in {3,4,5,6,9,14}, and s in {2,3,8,16}. Both the full ordinary input availability and the case with just the planted p-square removed are checked before further deletions. **All 1,728 costs passed** after the indexing fix. These finite checks should not be added to the earlier enumeration as if they were disjoint inputs.

## Checks of the b-coloring corollary

[check_coloring.py](check_coloring.py) constructs every labeled bipartite graph G on n by n vertices for 1 ≤ n ≤ 4 and forms H by complementation. It enumerates the possible partitions into color classes up to permutation of colors, checks properness, and tests whether each color has a vertex adjacent to all other colors. It does not use a matching characterization for that part. It separately runs the exposed-set deletion test from page 2 using permutations for the remaining perfect matching. Both the exact and at-least thresholds agreed for every graph in the perfect-matching class.

| n | Graphs with perfect matching | Thresholds 1 through n tested | Graphs with χ<sub>b</sub>(H) > χ(H) |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 0 |
| 2 | 7 | 14 | 0 |
| 3 | 247 | 741 | 72 |
| 4 | 37,823 | 151,292 | 22,944 |
| **Total** | **38,078** | **152,048** | **23,016** |

Thus 15,062 graphs in these labeled families gave equality. The graph pool overlaps the earlier small-graph checks. These counts concern thresholds on those graphs.

The second check covers all 530 binary h-square matrices for 1 ≤ h ≤ 3, including the two extreme matrices of each size. It computes the largest all-ones square order w directly. It verifies a perfect matching before and after the attachment, then tests β₁(F) = 2h − w and β₂(H₁) = 4h − w by the explicit-path SAT method. Both identities passed for every matrix. In the notation of page 7, the coloring instance is the complement of H₁. The tests establish finite consistency, while page 5 proves preservation of the parameter for arbitrary h.

## Checks without the perfect matching hypothesis

The tests here concern the extension to all co-bipartite graphs on pages 7–8. They count settings separately from individual graph instances and overlap the perfect-matching tests above.

**Exposed sets of unequal size.** [check_deficiency.py](check_deficiency.py) enumerated proper color partitions in the complement of every labeled bipartite graph with each part of size 1 through 4. For each class it checked the definition of a b-vertex directly. Independently it computed the maximum matching size ν and ran the exposed-set test for all residual sizes m from 0 to ν, corresponding to a = ν − m. All 256,295 positive gap thresholds agreed across 74,954 graphs, including 36,876 without a perfect matching. Of the total, 26,472 had strict inequality and 48,482 had equality. Cases with ν = 0 have no positive feasible threshold.

**One extra color.** The second half of that script tests the reduction on page 7 for every h-square matrix with h ≤ 3 and every 1 ≤ p ≤ h. Direct enumeration decides the source biclique question. The target test enumerates all augmenting-path obstructions of lengths one and three and checks the predicted minimum and one below it, without prescribing exposed vertices. All 1,570 matrix-and-target pairs passed.

**Independent check using b-vertices.** The [direct coloring program](equality/verify_partitions.py) constructs H from the matrix and tries all singleton sets, testing whether the remaining vertices can be partitioned into valid color pairs. All [263,714 cases through h = 4](equality/partitions.csv) agreed, including the preceding 1,570. The checker also detected false positives for each of two deliberately damaged constructions. The [equality audit](equality/README.md) gives the independent proof, control examples and commands for reproducing both this test and the [older gadget checks](equality/check_precedents.py).

| h | p | Gap one | Gap zero |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 |
| 2 | 1 | 15 | 1 |
| 2 | 2 | 1 | 15 |
| 3 | 1 | 511 | 1 |
| 3 | 2 | 178 | 334 |
| 3 | 3 | 1 | 511 |
| **Total** | | **707** | **863** |

**Independent coloring formulation.** [check_color_obstructions.py](check_color_obstructions.py) allows SAT solvers to choose the entire matrix and a coloring with more colors than the larger clique. Each color is a singleton or a pair. A representative sees every other color meeting its own clique, so the remaining constraints check the opposite singleton colors directly. There are no alternating path clauses in this model.

For each (h,p) the program tries to find a strict coloring when the matrix has no p-square, then a strict coloring with a singleton row other than x on any matrix. Both queries were unsatisfiable. The positive control plants a p-square and checks a returned coloring vertex by vertex. The unrestricted search completed all ten settings through h = 4. An attempt to extend that run to h = 5 was stopped for runtime. The ordered variant completed all 21 settings through h = 6. It sorts mates only among identical universal rows and within each of Q and D. The exchange argument above justifies this restriction. CaDiCaL and Glucose agreed in both runs. The two runs overlap and both solvers share the same encoding.

## Reproduction

Run from this directory with assertions enabled. The run used Python 3.10.11, NumPy 1.24.2, SciPy 1.15.3 and python-sat 1.9.dev27. The first command checks saved results using the standard library. Subsequent solver runs overwrite their own logs. The fixed-source repeat can take several minutes.

~~~powershell
python -B check_logs.py
python -B paths.py
python -B check_coloring.py
python -B check_deficiency.py
python -B check_color_obstructions.py
python -B check_color_obstructions.py --ordered
python -B counterexamples.py
python -B counterexamples.py --fixed-source
python -B counterexamples.py --layers
python -B check_logs.py
~~~

The [initial](literature.py), [follow-up](followup.py), [additional terms](adjacent.py) and [zbMATH](additional_indexes.py) scripts document the live bibliographic queries. Rerunning them replaces the dated search data and may change the counts.
