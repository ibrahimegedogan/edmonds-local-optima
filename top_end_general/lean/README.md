# General graphs at distance two

This Lean 4 companion to the [research report](../report.md) proves the finite decision equivalence for general graphs at distance two. The main result is [`General.betaViaBounded`](BoundedDecision.lean). The running time of the [Python implementation](../poly.py) and the report's word-RAM analysis remain outside the formalization.

## Decision theorem

Let `G` be a finite simple edge set on an ambient finite vertex set `X`, including any isolated vertices. Let `n = TopEnd.nu G ≥ 2`. For any natural budget `b` and any `K` satisfying `Capped G X K 1`, put `H = TopEnd.trim G X K`. Existence of a suitable `K` follows from `capExists`.

`betaViaBounded` proves that `TopEnd.beta G (n - 2) ≤ b` holds exactly when at least one of the following holds.

* `n = 2`.
* `n ≤ b`.
* `n - 1 ≤ b`, `K.card - 2*n ≤ 64`, and `BoundedRegions H K` holds.

The four alternatives in `BoundedRegions` are an empty trial, a singleton trial on an allowed edge, `DeficientTest`, and `OrdinaryTest` on one allowed component of the even remainder. The deficient test enumerates sets of allowed edges in a region of at most 4,632 vertices. It uses the entire reduced graph for the co-occurrence and forbidden completion tests. The ordinary test uses the component's contracted exterior, two local holes, a forbidden matching test outside the covered interior, and a pocket pattern and reward test with terminal chain states. Its correctness needs no assumption about a supplied layout, a feasible dual, a row count, or the existence of a pocket completion.

The earlier [`betaViaRegions`](PocketsGlobal.lean) is an intermediate result. [`boundedRegionsIff`](BoundedDecision.lean) proves equivalence with the bounded test under the deficiency cutoff. A successful ordinary test lifts to a global witness. The reverse implication of the decision theorem only needs some global witness, so the lift need not recover the original trial or certify that it belongs to the same branch.

## Main results

| Result | Lean statement |
|---|---|
| Edmonds integrality for rational objectives on simple graphs | [`edmondsIntegral`](Edmonds.lean) |
| Attained optimum and reduced laminar dual for score at most one | [`optimalLaminar`](Certificates.lean) |
| Split-free bicritical case of order at most eight | [`bicriticalEight`](Edmonds.lean) |
| Split-free elementary case of order at most ten, hence twelve | [`sharpSlice`, `sliceTwelve`](SharpSlice.lean) |
| Existence of a nested layout and exact weighted terminal test | [`layoutExists`, `boundedTerminal`](LayoutExistence.lean) |
| Deficient region cutoff from a successful witness | [`deficientBounded`](DeficientSearch.lean) |
| Projection to and lifting from the pocket table | [`pocketForward`, `pocketBackward`](LiftPatterns.lean) |
| Global bounded decision equivalence | [`betaViaBounded`](BoundedDecision.lean) |

## Source guide

Names below are in `General` unless qualified. [INDEX.md](INDEX.md) links directly to each declaration and lists its individual dependencies. The graph vocabulary comes from the six imported `TopEnd` modules. In particular `TopEnd.Edges V` is a finite set of finite sets, and `TopEnd.Match` checks inclusion, two-element edges and uniqueness at every endpoint. All additional graph definitions use this representation. The ambient label type need not be finite.

### §2. Scores, twins and deficiency

[TwinsDeficiency.lean](TwinsDeficiency.lean) uses `TopEnd.overlapSum`, `TopEnd.test`, `TopEnd.strictDrop` and `TopEnd.forcedSize`. The declarations `zeroRadius`, `radiusScore`, `betaTwo`, `betaTwoDecision` and `pairScore` give the exact budget and co-occurrence criteria. The radius statement for drops uses `n ≥ 3`. For `n = 2` the budget proof uses the empty matching.

`quota`, `Capped`, `capExists`, `removedIndependent`, `repOf`, `unchangedClasses` and `survivingCap` address simultaneous removal, including the possibility that a retained class loses neighbors. The relabeling proof in `packLocal` supports `capNu`, `capCost` and `capSpectrum`. The construction deals with class-specific quotas and uses the imported relabeling and trimming results. The older `TopEnd.twinKernel` uses a different uniform quota.

`shortestSpur`, `tipBound`, `exposedSupport`, `maxSupport` and `supportOf` produce a set of the deficiency size whose neighborhoods lie in a common support of size at most `2*h+2`. The small matching-number branch uses a maximum matching directly. `typeCount`, `capacity`, `deficiency`, `deficiency64` and `cappedDeficiency` give the general estimate, the bound 64 and the relaxed cutoff 96. These are upper bounds. No equality example for 64 is claimed.

### §3. Decomposition and exposure

[GallaiEdmonds.lean](GallaiEdmonds.lean) defines `inside`, `PM`, `HasPM`, `FC`, `Dset`, `Bset`, `Cset` and components via `Block`. The proof uses exchanges. `exchangeTwo`, `deleteBoundary` and `stripRows` describe the effect of deleting separator vertices. `blockSingle`, `gallaiFC`, `gallaiC` and `fcInternal` prove the internal matching facts. `oddHole`, `deletedLower`, `tutteUpper`, `blocksAtB`, `gallaiCount` and `tutteBerge` prove the deficiency formula with natural subtraction. `strictSurplus`, `rowHall`, `rowAvoid` and `rowForce` prove the separator assignment results using Mathlib's finite Hall theorem.

`FreeAt` records the edges retained while exposing a vertex. `walkStep`, `walkBack`, `walkSwap` and `reachBoundary` implement alternating exchanges. `earGrowth` performs the two-direction ear induction, counting both orientations through the two truncated differences in its conclusion. `farSlots` also handles unexposable vertices, so the proof works directly in the general graph. `exposureBound`, `nearMax` and `exposureLemma` give the bound `2*(h+1)` on the number of low-overlap exits.

### §4. Barriers and assignment counts

[Barriers.lean](Barriers.lean) defines the allowed graph on an ambient set, elementarity, incompatibility and barriers. `dropMate`, `bMate`, `rowBarrier`, `barrierPair`, `dIff`, `allowedRow`, `allowedClosed`, `onComponent` and `incompatibleTrans` prove the deletion-class characterization and transitivity within an allowed component. `barrierSaturate` proves that adding edges inside a barrier preserves every perfect matching in both directions. `elementaryColumns` gives the factor-critical columns and the exact equality of their number with the row count.

[AssignmentCount.lean](AssignmentCount.lean) numbers the rows and columns by a diagonal assignment. The proof uses Hall obstructions in place of walk potentials. `twoForced` and `obstruction` find a set of rows with a single outside neighbor when two marked edges cannot coexist. `safeCone`, `noReturn` and `markedSeparation` analyze reachability avoiding the marked diagonal index. `assignmentCount` proves the high-set count, the high endpoints of each mark, and the absence of low-to-low edges, assuming strict surplus, the diagonal and a mark on that diagonal. `noMarks` covers the unmarked case on a nonempty index type.

`portParity` gives the count of holes and internal pairs, the alternatives one and three for the odd counts, and uniqueness of a three. [ColumnCounts.lean](ColumnCounts.lean) derives the sum identity, proves the tightness of every column, and applies the count in `elementaryPorts`. In particular the number of holes in a row class plus its number of internal selected pairs is at most one.

[RowProjection.lean](RowProjection.lean) proves strict surplus for a proper nonempty row subset by rooting the deletion class at an omitted row. It chooses a diagonal assignment through a specified contact. `realizeContacts` combines disjoint factor-critical completions so that each selected contact available on that assignment is realized. [PortBounds.lean](PortBounds.lean) applies `assignmentCount` in `projectedHigh`. `contactBound` bounds the sum of the number of selected contacts and the number of marked columns. `fivePorts` gives the sharp bound of five rows. When no hole or internal pair uses a row, `fullRows` bounds the width by three and identifies one column receiving every selected contact. `separatorRows` allows up to `d` unscored contacts and yields `b ≤ d + 5` for a class of size `b+d`. The direct application to real separator rows is in §9 below.

[Ports.lean](Ports.lean) proves `elementaryAllowed` and `elementaryContact`. Every edge from a row to a vertex outside its deletion class is allowed. `degreeFour` uses a direct deduction from §3. After deleting the first hole, the selected matching has one remaining hole. Each allowed neighbor of the deleted hole is exposable, and **every** matching exposing it extends by the corresponding edge. Hence the exposure bound with overlap one applies, including when the deletion leaves several components.

### §5. Rational linear programming and matching certificates

[PolytopeDual.lean](PolytopeDual.lean) proves `scalarFM`, `fmProjection`, `rationalFarkas`, `weakDuality` and `rationalDuality`. The primal has unrestricted rational variables and constraints `b + A x ≥ 0`. Feasibility and a finite upper bound suffice for attained primal and dual optima. The proof eliminates variables over finite systems, records nonnegative combinations and selects a binding upper bound for the objective variable.

`verticesSum`, `shoreCount` and `oddBoundary` give the finite incidence and parity identities. For the matching-specific `Dual` inequalities, `totalLoad`, `slackIdentity`, `cutCharge`, `heavyTight` and `optimumCross` prove (1) and its two tightness consequences. `loadTriangle`, `deleteMetric`, `dualEdge` and `twoNeighbors` prove (2) and the neighboring-edge inequality. The deletion proof adds a temporary edge, so the deleted vertices need not be adjacent.

[MatchingLP.lean](MatchingLP.lean) instantiates rational duality with the matching constraints. [Laminar.lean](Laminar.lean) minimizes the spread of an optimum, uncrosses its positive support and absorbs singleton shores or complements into vertex potentials. [FractionalSupport.lean](FractionalSupport.lean) gives a supported perfect matching by Tutte counting. `strictFacePM` proves that it is optimal when all nontrivial odd cuts are slack. [Contraction.lean](Contraction.lean) aggregates all preimages of a projected edge into `pushMass` and proves feasibility on either shore.

[ShoreWeights.lean](ShoreWeights.lean) and [Edmonds.lean](Edmonds.lean) close the integrality step by strong induction on the order. On a nontrivial tight cut the proof first restricts to the positive support of the chosen optimum. An indicator objective ensures that every supported crossing admits an interior completion. On the second shore a marker edge pays the negative of the best interior value. On the first shore a marker edge receives the best attainable crossing weight plus the opposite interior value. `shoreComparison` compares the two projected objectives term by term, and `coupleShores` selects actual attaining preimages and splices the matchings. This construction works for negative rational weights and uses simple graphs throughout.

`IntegralPM` is the objective formulation. For every feasible rational vector and every rational objective there is a perfect matching of at least that value. `edmondsIntegral` assumes simplicity, containment of endpoints, even order and a root in the vertex set. It does not require a pre-existing perfect matching. `laminarScore` supplies the reduced dual at value at most one. [`optimalLaminar`](Certificates.lean) also exhibits a perfect matching attaining its value and compares it to all feasible duals and perfect matchings.

### §6. Slice estimates and markers

The slice hypotheses include two distinct holes, a perfect matching after deleting those holes, score at most one and absence of a split. A split is a nontrivial tight odd shore with no selected crossing. [SliceBound.lean](SliceBound.lean) proves the ordinary potential and nested zero-cut estimates. [`bicriticalEight`](Edmonds.lean) discharges the integrality hypothesis in the bicritical case. It rules out every split-free such instance of order greater than eight.

[ExceptionalRows.lean](ExceptionalRows.lean) proves the interior-copy argument at a unique crossing. For nonsingleton classes a column with one port is a singleton. `exhaustedRows` gives order at most ten when a hole or internal pair uses the class. Above order ten, `exceptionalRows` forces two or three rows, all linked to the one three-port column. All other columns are singleton holes.

[MarkerBlocks.lean](MarkerBlocks.lean) proves disjointness of the resulting blocks and `markerCases`. The possibilities are the bicritical case, one three-row block, or one or two two-row blocks. [MarkerMap.lean](MarkerMap.lean) labels each collapsed block by its row set. `markerProjection` projects matchings including the deletions needed for `markerBicritical`. [MarkerLift.lean](MarkerLift.lean) proves that every quotient perfect matching lifts with exactly the prescribed projection and that a tight cut pulls back to a tight cut. The quotient merges parallel images. The proof of the sharp bound counts selected edges in the original graph, so it keeps their multiplicities.

[HoleCharges.lean](HoleCharges.lean) and [SharpSlice.lean](SharpSlice.lean) give a direct proof on the original reduced dual. A hole whose doubled potential is below minus one supplies two incident neighbors with distinct selected links. `noSingleAllowed` excludes a unique allowed selected crossing at a cut crossed once by a perfect matching using that link. The proof copies the selected interior on the shore without holes. [`markerSingleExcluded`](Certificates.lean) specializes this argument to positive dual cuts and links surviving marker contraction. `sharedLink` handles coincident links, `twoForks` averages four distinct link charges, and `gateDiscount` gives strict savings on a zero-crossing shore of size three. `chargeLimit` uses the equality case of the chain bound to exclude order twelve. The proof of `sharpSlice` applies `markerThreeCharge` to odd crossing counts at a shared link, `markerTwoCharge` to even counts and the averaged distinct links, and `markerBounds` to the resulting size inequality. It uses the dual of the original graph throughout. The marker contraction theorems above supply a separate verification of the quotient construction.

### §7. Tight cuts and transitions

[TightChain.lean](TightChain.lean) proves the pair conflict characterization in `tightIff` and the exact residual query in `extendPM` and `coQuery`. `interiorVerts` and `splice` prove the matching surgery at a tight cut. `transfer` proves the characterization of a realizable signal outside the old shore. `stepIff` and `propagate` prove both directions of the rejection and update rules. `finalEmpty` and `retainBest` give the terminal marking and dominance of a larger reward for the same marks. `interfaceBound` counts the crossing edges from two endpoint bounds. [Ports.lean](Ports.lean) gives a direct argument for both endpoints of the interface. By `witnessInterior` and `replaceInterior` one can replace the interior of a perfect matching at an allowed crossing by any matching exposing its incident vertex. Applying the exposure estimate on the shore proves `interfaceFour`. The complementary argument and the two endpoint sets give `splitSixteen`.

[ChainDP.lean](ChainDP.lean) defines `Link`, `Layout` and the lower-threshold recurrence `Table`. The predecessor list is in reverse order. `layoutPM`, `stateStep`, `tableIff` and `terminalIff` prove the induction from the empty prefix and exact acceptance for all layouts satisfying the link constraints. The proof treats the set of selectable edges and the graph used for score queries separately. `markBound` and `stateBound` bound the number of marked subsets by 65536. `growBasis` and `cutBasis` choose fewer than the order many edges that determine every rooted shore. `codes`, `codeCount`, `decodeUnique` and `splitCode` show that every oriented feasible split has a unique reconstruction from a subset of at most 16 basis edges. This is a counting and completeness proof for these codes.

[SplitContraction.lean](SplitContraction.lean) retains every internal edge and only allowed crossing edges. `foldPM`, `foldElementary`, `foldScore` and `liftTight` give the projection, connectivity, score and tight-cut facts. [LayoutExistence.lean](LayoutExistence.lean) proves `fullSpan` by strong induction on order, reverses the second chain by taking complements, and constructs the `Layout` required by `terminalIff`. The stronger accompanying predicate `Narrow` records differences of at most ten vertices, at most four distinct endpoints on each side and at most sixteen crossing edges. The existing `Link` limit stays at twelve. `boundedTerminal` is a two-way test with a selectable subgraph and a natural reward threshold. [`tableLength`](Certificates.lean) bounds the length of an accepted list by the terminal shore size.

### §8. Exterior, pockets and rewards

[PocketsGlobal.lean](PocketsGlobal.lean) supplies the unrestricted regional decomposition. `maxQuery` relates co-occurrence to a residual matching number. `trialFrom`, `trialTo`, `localize` and `betaViaRegions` give the initial decision equivalences. [`trialExact`](BoundedDecision.lean) recovers a full witness whose selected allowed edges are exactly the specified trial.

[Completion.lean](Completion.lean) treats independent dummy vertices as a disjoint set in the same ambient type. `completionPM`, `completionScore` and `dummyEquivalence` prove the corresponding equivalences when such a set is supplied. The final decision theorem instead handles deficiency directly, allowing even a finite ambient label type with no spare vertices.

[OrdinaryRegion.lean](OrdinaryRegion.lean) restricts maximum matchings to an ordinary allowed component `J`, proves its elementarity and contracts it to a root `x ∈ J`. `exteriorNu` proves that the contraction has the matching number of the graph outside `J`. [Exterior.lean](Exterior.lean) uses the connected exposable block `D` containing the root. With `Y = D.erase x` and `U = J ∪ Y`, `chooseExterior` gives a perfect matching on `Y`, access from the component after any single deletion there, and the matching bound on the exterior. The bound counts every edge other than an internal edge of `U`, including contacts across the cut.

[`exteriorFull`](Hub.lean) shows that each maximum matching perfectly covers `U` internally. [`localTwo` and `exteriorCounts`](BoundedDecision.lean) show that with at least two selected allowed edges in `J` the internal matching on `U` leaves exactly two vertices. The number of crossings is at most two. On the real graph the exterior has exactly the deficiency plus that many uncovered vertices. [`perfectExteriorCounts`](Certificates.lean) proves the equality of crossings and exterior holes directly when the whole graph has a perfect matching. It only needs two selected scored edges in `J`, so it applies with the report's dummy contacts left unscored. The decision test guesses the two vertices `Z` left by the interior. `tailFits` checks whether a forbidden matching avoiding `U` minus `Z` can supply the rest, allowing both exterior edges and contacts at the two guessed vertices.

[PocketCompatibility.lean](PocketCompatibility.lean) restricts accessibility to each connected pocket `Q`. `pocketFC` proves factor-criticality after adjoining a common root. `pocketNeighbors` proves that its neighbors are connected by deletable pairs and that each neighbor has a partner. `exteriorPocket` derives both statements for any pocket in the chosen exterior. `neighborCut` finds a deletable pair across any two nonempty sides covering the contacts. `neighborBridge` applies this to contacts from two sets of ports. Its proof splits the root into two vertices. In the absence of a perfect matching both roots and all pocket vertices would be exposable in a connected graph with two simultaneous holes, contradicting `blockSingle`. This gives the connectivity conclusion directly without constructing an ear sequence.

[PortCliques.lean](PortCliques.lean) uses deletion-class transitivity and barrier saturation at each step of `removePockets`. [Hub.lean](Hub.lean) proves equality of the perfect matchings before and after completion, elementarity, the single-class property `coveredPorts` and `addedPairForbidden`.

[PocketPatterns.lean](PocketPatterns.lean) defines a port pattern by a forbidden matching that touches the pocket and covers the required pocket vertices and ports. [Projection.lean](Projection.lean) pairs contacts within each clique and uses the impossibility of projecting to a perfect matching to prove that exactly two vertices are exposed. The unpaired ports in each pocket count its internal holes. [`encodeSpecial`](Certificates.lean) records all these choices with at most two pocket–vertex incidences, including the case of two holes in a single pocket.

[Rewards.lean](Rewards.lean) proves that a successful projection has at most five ports per pocket and at most one selected pair there. `SeparateClasses` checks the uniqueness of obligatory pockets in each deletion class. After fixing the unpaired ports, the same menu test works for ordinary and special pockets. A pocket that cannot use the empty extra pattern must supply a pair. This encodes forced choices through the reward constraint. `allocationReward` proves necessity and `rewardAllocation` assigns realizations in the reverse direction, giving priority to obligatory pockets. Reaching the target implies equality of the reward and target.

[LiftPatterns.lean](LiftPatterns.lean) combines those patterns with the terminal recurrence. `liftAllocation` merges disjoint free pocket matchings with the actual component edges. [BoundedDecision.lean](BoundedDecision.lean) uses this construction in `ordinaryBackward`, trims a maximum forbidden exterior matching to the required cardinality, and closes the global score test. `ordinaryForward` supplies the search data from a trial.

### §9. Deficient search

[DeficientBound.lean](DeficientBound.lean) proves `singleHole` and `threeHoles` under the local overlap assumption. [DeficientColumns.lean](DeficientColumns.lean) derives the assumptions directly from a global witness. `dPortSlack` counts holes and contacts, and `exposedColumn` extends an arbitrary internal near-perfect matching to a maximum matching. Thus `globalColumnNine` bounds every exposable component by nine vertices.

[DeficientAssignments.lean](DeficientAssignments.lean) extends row injections to maximum matchings and realizes marked contacts. [DeficientSearch.lean](DeficientSearch.lean) indexes assignments by columns, with unused indices acting as dummy rows. `globalSeparator` proves `b ≤ d + 5` directly for real separator rows and deficiency `d`. `deficientBounded` applies the earlier conservative numerical estimate of 4,632 vertices. This is the cutoff used in `DeficientTest` with the reduced deficiency bound of 64. All trial queries still concern the full reduced graph.

### §11. Finite examples

[Witnesses.lean](Witnesses.lean) uses small Boolean checks with proofs of their meaning. `nineSize`, `nineFC` and `nineScore` verify the nine-vertex equality case. `portMax`, `portGood`, `portContacts` and `portForbidden` verify the matching number, a successful witness and all ten forbidden contacts from the five rows to the pocket. The checks use kernel reduction. The complete component and port classification, residual-tie example and higher-slack examples are not included.

## Runtime and trust boundary

The formal result is an equivalence between finite combinatorial predicates. It includes bounds on the deficient search, port and special-pocket choices, slice sizes, boundary states, split codes and chain length. The existential definitions are mathematical specifications. For example, `TopEnd.nu` is a finite maximum and `Table` specifies a recurrence. There is no Lean cost model, verified cubic matching routine, verified implementation of the split-code traversal, or proof of agreement with [poly.py](../poly.py). The report's word-RAM accounting and its separate bipartite and planar discussions are outside the theorem.

## Inventory

The 44 authored source modules contain 486 explicit theorems and 171 other named declarations, giving 657 declarations. Relative to the 17 source modules at the start of this continuation, the 27 additions contribute 194 theorems and 55 other declarations. The historical theorem count convention used by the audit gives 827 + 486 = 1,313. The generated query module adds no declarations and brings the replay inventory to 45 modules.

## Reproduction

Run in this directory with the pinned Lean 4 release candidate and the existing cache.

```powershell
python -B audit.py --protected --replay
```

The lakefile uses `packagesDir = "../../lean/.lake/packages"`. The small project descriptors in `cached/` expose already compiled package libraries from that cache. The six read-only roots under `../../top_end/lean` build into this project's own `.lake`. No package fetch or update is needed. The audit uses Python 3.11 or newer, or Python 3.10 with `tomli`.

In this standalone export, run `python -B audit.py --replay` (without `--protected`) or use the repository root `verify_all.py` to build and replay all libraries end-to-end.

[audit.py](audit.py) inventories the source roots, checks forbidden whole tokens, compares the generated queries with [VerifyTopEndGeneral.lean](VerifyTopEndGeneral.lean), builds, runs the queries and verifies each dependency set against the three permitted primitives. It invokes LeanChecker's `replayFromImports` for each authored module and the query module. Counts refer to explicit named declarations in the source files. Lean-generated auxiliary constants are included in module replay.

After source changes, regenerate the queries with `python -B audit.py --generate` and rerun the full command. The resulting evidence is in [audit.log](audit.log), [verification.log](verification.log), [replay.log](replay.log) and [INDEX.md](INDEX.md). The project checks its own declarations and imports the earlier libraries. The historical total of 827 is the supplied baseline.
