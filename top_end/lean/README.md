# TopEnd in Lean 4

This directory accompanies [The top of the matching and independence hierarchies](../report.md).
The [declaration index](INDEX.md) gives fully qualified names, source lines, and dependencies.
[VerifyTopEnd.lean](VerifyTopEnd.lean) imports all 19 proof modules. It contains 286 pairs of queries and adds no declarations.

| Result | Lean statement |
|---|---|
| Exact strict-drop test | [Overlap.lean](Overlap.lean) · `TopEnd.strictDrop` |
| Forced pairs for bipartite graphs of arbitrary deficiency | [BipartiteFPT.lean](BipartiteFPT.lean) · `TopBip.forcedBound` |
| General matching at co-budget one | [GeneralTop.lean](GeneralTop.lean) · `TopEnd.generalOne` |
| Exact repair cost for two same-parity chords | [ChordPairs.lean](ChordPairs.lean) · `TopEnd.Line.chordCost` |
| Unbounded flexible family at co-budget two | [FlexibleFamily.lean](FlexibleFamily.lean) · `TopEnd.Line.fanEnumeration`, `TopEnd.Line.fanOverlap`, `TopEnd.Line.fanR` |
| Independent-set candidate list preserving every nonmaximum local optimum size | [Candidates.lean](Candidates.lean) · `TopIS.candidates` |
| Reduction from the complement of Clique | [ComplementClique.lean](ComplementClique.lean) · `TopIS.Reduction.complementClique` |
| Bounded unions certifying a short Hall violation | [BipartiteIS.lean](BipartiteIS.lean) · `TopIS.hallCertificates` |

## Verification

Use the pinned Lean 4.37.0-rc1 toolchain, the packages in `../../lean/.lake/packages`, and Python 3.11 or later.
From this directory, run the full audit in a UTF-8 shell.

```sh
python -B audit.py --protected --replay > audit.log 2>&1
```

After intentionally changing the declarations, regenerate the queries with
`python -B audit.py --generate` before the next audit. The normal audit rejects a stale query file.

- [audit.py](audit.py) compares the authored files outside `.lake` with [the Lake roots](lakefile.toml), checks the namespace and declaration inventory, and scans whole tokens in every source, including the verification module.
- It runs `lake build` and `lake env lean VerifyTopEnd.lean`, rejects warnings and errors, and checks both result sequences against the inventory. Each declaration's transitive dependencies must be contained in `{propext, Classical.choice, Quot.sound}`.
- `--replay` calls LeanChecker's `replayFromImports` on each of the 20 authored modules. In this standalone export, run `python -B audit.py --replay` (or the repository root `verify_all.py`).
- The [audit transcript](audit.log), [Lean query output](verification.log), and [replay record](replay.log) document the run. Counts follow the Blossom convention. Each explicit top-level theorem or lemma counts once. Definitions, abbreviations, structures, and inductive types count separately. Generated constructors, projections, recursors, proof-local facts, imports, and queries add no entries.

| Checked here | Count |
|---|---:|
| Theorems | 200 |
| Other declarations | 86 |
| Total declarations | 286 |
| Authored modules replayed | 20 |
| Forbidden tokens, warnings, errors, unapproved dependencies | 0 each |
| Protected files verified | 173 of 173 |

The audit uses the Blossom allowlist rule. All three permitted axioms occur together in 259 declarations.
The union therefore equals the allowed set. A requirement to omit at least one of the three would fail, including on unchanged modules.

The preceding libraries cover Matching (271), Frontiers (149), Blossom (127), and Section7 (80).
Their 627 theorems plus these 200 give **827 theorems**. The prior runs used byte-identical copies.
The current audit checks those protected inputs without rerunning or counting imported theorems again.

## Reading the formalization

The tables use names relative to the namespace indicated in each section.
The proofs concern finite combinatorial statements. The report supplies the algorithm implementations, running-time analysis, literature inputs, and interpretations in complexity classes. The tables identify where a report argument uses those additional steps.

### §1 · Conventions and the replacement rule

| Report item | File and declarations |
|---|---|
| General graphs, unordered edges, matching size, maximum matching | [Pairs.lean](Pairs.lean), `TopEnd` · `Edges`, `verts`, `Match`, `Match.count`, `matchings`, `nu`, `MaxM`, `maximum` |
| General local optimality, minimum size, attainment | [Overlap.lean](Overlap.lean), `TopEnd` · `Local`, `localIff`, `MaxM.localAt`, `beta`, `attain`, `betaLe` |
| Bipartite walks, flips, replacement and removal | [Defs.lean](../../lean/Defs.lean), imported `Matching` · `Walk`, `Aug`, `flip_spec`, `replacement_iff`, `removal_iff`, `local_iff` |
| Independent sets, larger feasible replacements, optimum and size decision | [IndependentSets.lean](IndependentSets.lean), `TopIS` · `Indep`, `Stable`, `maxPair`, `alpha`, `has`, `gamma`, `gammaIff` |

`TopEnd.ell` uses the natural number `nu G + 1` as the sentinel when no augmentation exists.
At a maximum matching, `MaxM.localAt` applies at every radius. The imported bipartite `Matching.ell` takes values in the extended naturals and uses infinity.
The classification table draws on §§2–5 and on external results, including the fixed-radius and unrestricted-input hardness results. Those citations and the padding argument are outside the Lean inventory.

### §2 · Common matching facts

Namespace `TopEnd`. An augmentation is represented by its new edge set. Minimal gain replaces an explicit traversal order.

| Report argument | File and declarations |
|---|---|
| Extract an improving component, characterize its old edges, endpoints and connectedness, flip it | [Alternation.lean](Alternation.lean) · `Aug`, `extract`, `more`, `Aug.balance`, `Aug.both`, `Aug.closed`, `Aug.newEdges`, `Aug.ends`, `Aug.connected`, `Aug.flip` |
| Charge disjoint improvements and force deficiency at most one when `2c − 1 ≤ n` | [Alternation.lean](Alternation.lean) · `chargeAux` and [Overlap.lean](Overlap.lean) · `shortest`, `charge`, `charging`, `forcedSize` |
| Two shortest flips, lifting, strict drop and the forced-regime minimum | [Overlap.lean](Overlap.lean) · `Step`, `stepExists`, `twoStep`, `liftDrop`, `R`, `Riff`, `Rle`, `strictDrop`. Combine `strictDrop` with `forcedSize`, `attain`, `betaLe` and `MaxM.localAt` for the minimum. |
| Prescribed-size overlap and equation (1) | [Overlap.lean](Overlap.lean) · `best`, `bestLe`, `bestGe`, `overlapSum`, `overlap`, `test` and [GeneralTop.lean](GeneralTop.lean) · `maximumOverlap` |
| Allowed and forced edges, isolated allowed components, exposed vertices | [Pairs.lean](Pairs.lean) · `Allowed`, `Forced`, `degreeOne`, `forcedIff` and [GeneralTop.lean](GeneralTop.lean) · `active`, `fixed`, `meetsCore`, `freeNeighbor`. The swap in `freeNeighbor` constructs a maximum matching using the incident edge. |
| Permute twins, bound the number used and keep representatives | [Relabel.lean](Relabel.lean) · `relabel`, `relCard`, `relV`, `Match.move`, `relBest`, `Independent`, `useBound`, `Simple`, `twins`, `Keep`, `pack` |
| Preserve the matching number and every attainable size and repair cost with `n+2` representatives | [TwinKernel.lean](TwinKernel.lean) · `trim`, `trimmed`, `stays`, `relCost`, `kernelNu`, `kernelCost`, `twinKernel` |

The kernel statements take an independent outside set and a representative condition as hypotheses. The cover-size calculation, the two-path sharpness example, the deletion tests and the dummy-vertex implementation of weighted matching are arguments in the report.

### §3 · Bipartite matching

Namespace `TopBip` uses [the imported bipartite definitions](../../lean/Defs.lean). Here `k = t − 1` and indices begin at zero.

| Report argument | File and declarations |
|---|---|
| §3.1 Obtain the ordered shortest chain and its distinct levels | [Peeling.lean](Peeling.lean) · `Chain`, `orderWalk`, `fromCost`, `Chain.level` |
| No forward shortcut, unique degree-one row in a suffix, predecessor reconstruction | [Levels.lean](Levels.lean) · `downward` and [Peeling.lean](Peeling.lean) · `Live`, `Leaf`, `peel`, `outside`, `reconstruct` |
| Surviving free vertices, initial leaf groups, one-pair star case | [Peeling.lean](Peeling.lean) · `survives`, `initialTwins`, `singleStar` |
| §3.2 Level inequalities, endpoints and matched returns | [Levels.lean](Levels.lean) · `lev`, `colLev`, `cap`, `atMost`, `freeRow`, `freeCol`, `matched`, `rise`, `downward` |
| Equation (2), closed cuts, forced diagonals | [Levels.lean](Levels.lean) · `cross`, `filtered`, `accounting`, `equation` and [BipartiteFPT.lean](BipartiteFPT.lean) · `layer`, `closedCut`, `forcedLevel` |
| At most `3(n−t)+2` nonforced pairs, or at least `n−3(n−t)−2` forced pairs | [BipartiteFPT.lean](BipartiteFPT.lean) · `Forced`, `flexible`, `forcedBound` |
| Enumeration on the active part, representative restriction, completion cost | [GeneralTop.lean](GeneralTop.lean), `TopEnd` · `meetsCore`, `freeNeighbor`, `addPoint`, `additivity` and [TwinKernel.lean](TwinKernel.lean) · `coreUse`, `coreRepresentatives` |

For a matched column the Lean level uses the clipped row level minus one. At a positive cap all matched edges rise by one. The `+1` on the left of `equation` counts the path crossing included in the layer on the right. The report gives the search loops, BFS verification, time estimates, and the small warnings involving the eight-cycle and disjoint edges.

### §4 · General matching

**§4.1.** [GeneralTop.lean](GeneralTop.lean) defines `TopEnd.forb`. Theorems `TopEnd.forbLt` and `TopEnd.avoid` give the upper bound and the zero-overlap criterion.
`TopEnd.generalOne` proves `R G = nu G ↔ nu (forb G) = nu G − 1` for positive matching number.
The report derives the Hamiltonian description for perfect matchings and counts the polynomial matching calls.

**§§4.1–4.3.** All entries below have namespace `TopEnd.Line`. Pair indices are **zero-based**. Report pair number `r+1` has endpoints `2*r` and `2*r+1`.
The interior matching on `2*t` vertices is `graph (2*t) odd`. It consists of the edges from `2*r+1` to `2*r+2` for `r < t−1`.
The diagonal perfect matching is `graph (2*t) even`.

| Report item | File and declarations |
|---|---|
| Vertex set, ordered endpoints, matching and perfect coverage | [Intervals.lean](Intervals.lean) · `graph`, `graphMem`, `pairMem`, `graphBound`, `bound`, `span`, `graphSub`, `graphMatch`, `graphMax`, `incident`, `clash` |
| Path edges, diagonal and interior matching sizes | [Intervals.lean](Intervals.lean) · `line`, `even`, `odd`, `diagonal`, `oddCard` and [ChordPairs.lean](ChordPairs.lean) · `pathBase`, `pathSum` |
| Even gaps, rigidity without long edges and disjoint shifts | [PathGaps.lean](PathGaps.lean) · `hole`, `consecutive`, `runPairs`, `gapParity`, `rigid`, `disjointShifts`. Theorems `lineMaximum` and `lineLower` specialize the overlap bounds to natural vertices. |
| §4.1 Four vertices, two neighbors per vertex, forbidden middle edge, cost and R both 2 | [ChordPairs.lean](ChordPairs.lean) · `leaflessFour` |
| §4.2 A forward jump shortens the repair, a lone same-parity chord leaves cost unchanged | [ChordPairs.lean](ChordPairs.lean) · `bridge`, `forwardJump`, `singleChord` |
| The two chords occur together, and only in the alternating order | [ChordPairs.lean](ChordPairs.lean) · `chords`, `ordered`, `chordBase`, `chordOrder` |
| Unique matching of the remaining runs and complete enumeration | [ChordPairs.lean](ChordPairs.lean) · `uniqueRuns`, `splice`, `spliceMax`, `chordEnumeration` |
| Retained intervals, exact saving, exact cost and the supergraph bound | [ChordPairs.lean](ChordPairs.lean) · `spliceOverlap`, `saving`, `chordSaving`, `chordCost`, `repairMono`, `chordObstruction` |
| Eight vertices, no forward jump, cost 4 with 02 and 37, cost 3 after adding 14 | [ChordPairs.lean](ChordPairs.lean) · `multi`, `multiPM`, `multiMax`, `multiBound`, `multiEight` |
| §4.3 Path plus the two final vertices, five-cycle, matching number and witness | [FlexibleFamily.lean](FlexibleFamily.lean) · `wires`, `fan`, `adj5`, `cycle`, `baseline`, `old`, `witness`, `witnessSize` |
| Construct and exhaust all perfect matchings and count them | [FlexibleFamily.lean](FlexibleFamily.lean) · `choice`, `tile`, `tiling`, `firstJump`, `afterJump`, `fanEnumeration`, `fanCount` |
| Every edge allowed, no forced edges, exactly one common witness edge | [FlexibleFamily.lean](FlexibleFamily.lean) · `allAllowed`, `witnessAllowed`, `noForced`, `fanOverlap`, `fanOverlapLe` |
| Exact witness cost and maximum cost one below maximum size | [FlexibleFamily.lean](FlexibleFamily.lean) · `fanCost`, `fanR` |

For `i < j < t` and `k < l < t`, `chordSaving` gives the maximum overlap as
`(k−i)+(l−j)` when `i ≤ k < j ≤ l`, and zero otherwise. The shift from one-based indices preserves the inequalities and differences.
`chordCost` subtracts that quantity from `t`. In the eight-vertex example `multiPM` uses 02, 14, 37 and 56. The mates of 0 and 7 exclude at least two old edges in every perfect matching.

For `fan t`, the extra vertices are `2*t` and `2*t+1`. A perfect matching is either diagonal or determined by its first missing diagonal at even vertex `s`.
The case `s+4 = 2*t` uses the chord to the last vertex. Earlier jumps use `s,s+4`.
For `t ≥ 3` there are exactly `t` perfect matchings. Every one retains one witness edge and
`ell (fan t) (witness t) = R (fan t) = t = nu (fan t) − 1`.
The plane drawing and the arguments about minimum example orders are in the report.

**§4.4.** The general parameter `p` uses [GeneralTop.lean](GeneralTop.lean) · `TopEnd.active`, `TopEnd.fixed`, `TopEnd.meetsCore`, `TopEnd.additivity`, and
[TwinKernel.lean](TwinKernel.lean) · `TopEnd.coreUse`, `TopEnd.coreRepresentatives`.
[Overlap.lean](Overlap.lean) · `TopEnd.test` is the overlap condition behind the conflict formulation. The report gives the Boolean encoding, the six-vertex residual example and the open higher-budget questions.

### §5 · Independent sets in bipartite graphs

Namespace `TopIS` unless otherwise marked. A pair of finite sets represents the two shores of the independent set.

| Report item | File and declarations |
|---|---|
| §5 Shore bound, orientation, maximum size, radius and minimum local size | [IndependentSets.lean](IndependentSets.lean) · `rev`, `Indep.turn`, `turn`, `alphaTurn`, `shore`, `maxPair`, `Stable`, `gammaIff` |
| §5.1 One-sided short improvements and the two Hall tests | [IndependentSets.lean](IndependentSets.lean) · `nb`, `Hall`, `stableHall`, `hallSide`, `hallIff` |
| Completion on the opposite shore and the size formula | [IndependentSets.lean](IndependentSets.lean) · `rest`, `complete`, `Indep.contained`, `completeSize`, `isRest` |
| Long side, score supermodularity and equation (3) | [IndependentSets.lean](IndependentSets.lean) · `score`, `nbMono`, `nbUnion`, `supermod` and [Candidates.lean](Candidates.lean) · `longSide`, `subScore`, `eqThree` |
| Unique least score maximizer and preservation of stability and size | [Candidates.lean](Candidates.lean) · `Least`, `leastExists`, `compressed` |
| Bounded block family, both orientations, preservation of every attainable nonmaximum optimum size | [Candidates.lean](Candidates.lean) · `Blocks`, `blockPool`, `Listed`, `onSide`, `candidates` |
| §5.2 Clique input, padding and parameter, graph and shore sizes | [CliqueGraph.lean](CliqueGraph.lean), `TopIS.Reduction` · `Clique`, `co`, `formula`, `pad`, `v`, `a`, `big`, `Left`, `Right`, `left`, `right`, `label`, `graph`, `sizes` |
| Independence number, unique possible small optimum and lost edge vertices | [CliqueGraph.lean](CliqueGraph.lean), `TopIS.Reduction` · `privateOnly`, `independence`, `sole`, `lost`, `lostCount` |
| Extract a clique from a violation, build the converse omission and prove the complementary sign | [ComplementClique.lean](ComplementClique.lean), `TopIS.Reduction` · `tally`, `makeOmission`, `hallClique`, `emptyStable`, `complementClique` |
| §5.3 Restrict a violation to the deficient region and compute its deficiency | [BipartiteIS.lean](BipartiteIS.lean) · `closure`, `inU`, `reachedRow`, `reachedCol`, `restrictCount`, `restrictIff`, `deficiency` |
| Boundary cost, lost columns and equation (4) | [Pieces.lean](Pieces.lean) · `System`, `bd`, `cost`, `boundarySub` and [BipartiteIS.lean](BipartiteIS.lean) · `systemOf`, `loss`, `boundaryIff` |
| Unique largest minimizer, strictly increasing branch cost and seed coverage | [Pieces.lean](Pieces.lean) · `Largest`, `largest`, `strictBranch`, `Piece`, `pieceSpec`, `insideBest`, `growInside` |
| At most q pieces with bounded boundary union, equivalent to short Hall failure for positive deficiency | [Pieces.lean](Pieces.lean) · `boundaryUnion`, `unionIff` and [BipartiteIS.lean](BipartiteIS.lean) · `hallCertificates` |

**Sharper candidate bound.** Under `alpha = r+c` and `c ≤ r`, `blockPool` uses a fixed pool of at most `2*c` vertices per shore.
It takes the subsets of the required size from that pool. This gives **at most `2^(2c)` blocks per orientation**, written `2^(2*c)` in Lean.
By `leastExists` each block contributes at most one candidate. The report's two-case construction can use more blocks.

The report invokes König's and Hall's theorems for computation, describes the closure cuts, estimates the number of records and converts equality patterns to multicolored Clique.
The formal membership argument ends at the bounded-union certificate. The reduction in the other direction proves the threshold equivalence with **absence** of a clique.
The complexity-class conclusions, explicit algorithms and unrestricted-input hardness citations remain in the report.

### §§6–7 · Interpretation, reproduction and scope

The separation in §6 uses `TopBip.flexible`, `TopEnd.generalOne`, `TopEnd.Line.fanR` and `TopEnd.Line.noForced`.
For independent sets the corresponding results are `TopIS.candidates`, `TopIS.hallCertificates` and `TopIS.Reduction.complementClique`.

The Python enumeration and SAT experiments in [§7](../report.md#7-reproduction-and-scope-of-the-checks) have their own [consistency log](../check_logs.log).
They supply no hypotheses or proof steps to Lean. The audit above checks the Lean sources and the protected bytes independently of those experiments.
