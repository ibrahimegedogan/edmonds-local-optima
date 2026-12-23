# Frontiers declaration index

The audit checked **149 theorems** and **83 other declarations**. Each entry links to its source and lists its transitive primitive dependencies.

[Proof guide](README_FRONTIERS.md) · [Lean checks](Frontiers/VerifyFrontiers.lean) · [Audit](audit_frontiers.py)

## Search layers and slack

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Matching.Wall.reserve` | theorem | [WallCounts.lean L13](Frontiers/WallCounts.lean#L13) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.layers` | theorem | [WallCounts.lean L36](Frontiers/WallCounts.lean#L36) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.fronts` | theorem | [WallCounts.lean L45](Frontiers/WallCounts.lean#L45) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.rowBound` | theorem | [WallCounts.lean L57](Frontiers/WallCounts.lean#L57) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.colBound` | theorem | [WallCounts.lean L70](Frontiers/WallCounts.lean#L70) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.deficit` | theorem | [WallCounts.lean L86](Frontiers/WallCounts.lean#L86) | Classical.choice, Quot.sound, propext |

## Weighted groups and the square criterion

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Matching.Wall.Data` | structure | [WallClosure.lean L10](Frontiers/WallClosure.lean#L10) | None |
| `Matching.Wall.Data.b` | def | [WallClosure.lean L20](Frontiers/WallClosure.lean#L20) | None |
| `Matching.Wall.Data.w` | def | [WallClosure.lean L21](Frontiers/WallClosure.lean#L21) | None |
| `Matching.Wall.Data.s` | def | [WallClosure.lean L22](Frontiers/WallClosure.lean#L22) | None |
| `Matching.Wall.Data.t` | def | [WallClosure.lean L23](Frontiers/WallClosure.lean#L23) | None |
| `Matching.Wall.Data.z` | def | [WallClosure.lean L24](Frontiers/WallClosure.lean#L24) | None |
| `Matching.Wall.Data.widths` | theorem | [WallClosure.lean L26](Frontiers/WallClosure.lean#L26) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.wide` | theorem | [WallClosure.lean L35](Frontiers/WallClosure.lean#L35) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.U` | abbrev | [WallClosure.lean L50](Frontiers/WallClosure.lean#L50) | None |
| `Matching.Wall.Data.Z` | abbrev | [WallClosure.lean L51](Frontiers/WallClosure.lean#L51) | None |
| `Matching.Wall.Data.Base` | abbrev | [WallClosure.lean L52](Frontiers/WallClosure.lean#L52) | None |
| `Matching.Wall.Data.V` | abbrev | [WallClosure.lean L53](Frontiers/WallClosure.lean#L53) | None |
| `Matching.Wall.Data.D` | def | [WallClosure.lean L54](Frontiers/WallClosure.lean#L54) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.H` | def | [WallClosure.lean L55](Frontiers/WallClosure.lean#L55) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.baseSize` | theorem | [WallClosure.lean L57](Frontiers/WallClosure.lean#L57) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.size` | theorem | [WallClosure.lean L59](Frontiers/WallClosure.lean#L59) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.dSize` | theorem | [WallClosure.lean L64](Frontiers/WallClosure.lean#L64) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.hSize` | theorem | [WallClosure.lean L65](Frontiers/WallClosure.lean#L65) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.apart` | theorem | [WallClosure.lean L66](Frontiers/WallClosure.lean#L66) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.F` | def | [WallClosure.lean L70](Frontiers/WallClosure.lean#L70) | Classical.choice, propext |
| `Matching.Wall.Data.diag` | theorem | [WallClosure.lean L78](Frontiers/WallClosure.lean#L78) | Classical.choice, propext |
| `Matching.Wall.Data.toD` | theorem | [WallClosure.lean L80](Frontiers/WallClosure.lean#L80) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.fromH` | theorem | [WallClosure.lean L83](Frontiers/WallClosure.lean#L83) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.group` | def | [WallClosure.lean L87](Frontiers/WallClosure.lean#L87) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.groupSize` | theorem | [WallClosure.lean L90](Frontiers/WallClosure.lean#L90) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.selection` | def | [WallClosure.lean L94](Frontiers/WallClosure.lean#L94) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.selectionSize` | theorem | [WallClosure.lean L95](Frontiers/WallClosure.lean#L95) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.shut` | theorem | [WallClosure.lean L102](Frontiers/WallClosure.lean#L102) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.digits` | theorem | [WallClosure.lean L112](Frontiers/WallClosure.lean#L112) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.imageGroups` | theorem | [WallClosure.lean L125](Frontiers/WallClosure.lean#L125) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.closure` | theorem | [WallClosure.lean L161](Frontiers/WallClosure.lean#L161) | Classical.choice, Quot.sound, propext |

## Exact surplus, forced ends, outcomes and residues

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Matching.Wall.Data.O` | abbrev | [WallGraph.lean L15](Frontiers/WallGraph.lean#L15) | None |
| `Matching.Wall.Data.L` | abbrev | [WallGraph.lean L16](Frontiers/WallGraph.lean#L16) | None |
| `Matching.Wall.Data.R` | abbrev | [WallGraph.lean L17](Frontiers/WallGraph.lean#L17) | None |
| `Matching.Wall.Data.E` | abbrev | [WallGraph.lean L18](Frontiers/WallGraph.lean#L18) | Quot.sound, propext |
| `Matching.Wall.Data.graph` | def | [WallGraph.lean L19](Frontiers/WallGraph.lean#L19) | Classical.choice, propext |
| `Matching.Wall.Data.order` | theorem | [WallGraph.lean L28](Frontiers/WallGraph.lean#L28) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.pack` | def | [WallGraph.lean L34](Frontiers/WallGraph.lean#L34) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.packCard` | theorem | [WallGraph.lean L37](Frontiers/WallGraph.lean#L37) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.core` | def | [WallGraph.lean L40](Frontiers/WallGraph.lean#L40) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.capacity` | theorem | [WallGraph.lean L42](Frontiers/WallGraph.lean#L42) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.packed` | theorem | [WallGraph.lean L53](Frontiers/WallGraph.lean#L53) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.surplus` | theorem | [WallGraph.lean L65](Frontiers/WallGraph.lean#L65) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.perfect` | theorem | [WallGraph.lean L118](Frontiers/WallGraph.lean#L118) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.connected` | theorem | [WallGraph.lean L119](Frontiers/WallGraph.lean#L119) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.exactDegree` | theorem | [WallGraph.lean L123](Frontiers/WallGraph.lean#L123) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.tight` | theorem | [WallGraph.lean L135](Frontiers/WallGraph.lean#L135) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.forced` | theorem | [WallGraph.lean L143](Frontiers/WallGraph.lean#L143) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.extract` | theorem | [WallGraph.lean L217](Frontiers/WallGraph.lean#L217) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.route` | def | [WallGraph.lean L237](Frontiers/WallGraph.lean#L237) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.routed` | theorem | [WallGraph.lean L243](Frontiers/WallGraph.lean#L243) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.liftValid` | theorem | [WallGraph.lean L337](Frontiers/WallGraph.lean#L337) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.height` | def | [WallGraph.lean L353](Frontiers/WallGraph.lean#L353) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.late` | theorem | [WallGraph.lean L358](Frontiers/WallGraph.lean#L358) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.liftCost` | theorem | [WallGraph.lean L389](Frontiers/WallGraph.lean#L389) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.hardness` | theorem | [WallGraph.lean L410](Frontiers/WallGraph.lean#L410) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.dichotomy` | theorem | [WallGraph.lean L419](Frontiers/WallGraph.lean#L419) | Classical.choice, Quot.sound, propext |
| `Matching.Wall.Data.everyResidue` | theorem | [WallGraph.lean L448](Frontiers/WallGraph.lean#L448) | Classical.choice, Quot.sound, propext |

## Localization and costs on induced graphs

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Matching.Ball` | inductive | [ClosedPart.lean L10](Frontiers/ClosedPart.lean#L10) | None |
| `Matching.Ball.mono` | theorem | [ClosedPart.lean L15](Frontiers/ClosedPart.lean#L15) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Diagonal` | def | [ClosedPart.lean L31](Frontiers/ClosedPart.lean#L31) | None |
| `Matching.Ports.Closed` | def | [ClosedPart.lean L32](Frontiers/ClosedPart.lean#L32) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Arc` | inductive | [ClosedPart.lean L33](Frontiers/ClosedPart.lean#L33) | None |
| `Matching.Ports.region` | def | [ClosedPart.lean L36](Frontiers/ClosedPart.lean#L36) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.inside` | theorem | [ClosedPart.lean L37](Frontiers/ClosedPart.lean#L37) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.closed` | theorem | [ClosedPart.lean L38](Frontiers/ClosedPart.lean#L38) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Defect` | structure | [ClosedPart.lean L41](Frontiers/ClosedPart.lean#L41) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Defect.rowAt` | theorem | [ClosedPart.lean L46](Frontiers/ClosedPart.lean#L46) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Defect.colAt` | theorem | [ClosedPart.lean L48](Frontiers/ClosedPart.lean#L48) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.mates` | theorem | [ClosedPart.lean L51](Frontiers/ClosedPart.lean#L51) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.noCross` | theorem | [ClosedPart.lean L60](Frontiers/ClosedPart.lean#L60) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.restrict` | def | [ClosedPart.lean L76](Frontiers/ClosedPart.lean#L76) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.restricted` | theorem | [ClosedPart.lean L77](Frontiers/ClosedPart.lean#L77) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.pieces` | theorem | [ClosedPart.lean L79](Frontiers/ClosedPart.lean#L79) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.trip` | def | [ClosedPart.lean L104](Frontiers/ClosedPart.lean#L104) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.cost` | def | [ClosedPart.lean L106](Frontiers/ClosedPart.lean#L106) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.upper` | theorem | [ClosedPart.lean L109](Frontiers/ClosedPart.lean#L109) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.lower` | theorem | [ClosedPart.lean L114](Frontiers/ClosedPart.lean#L114) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.subTrip` | theorem | [ClosedPart.lean L120](Frontiers/ClosedPart.lean#L120) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.preserve` | theorem | [ClosedPart.lean L126](Frontiers/ClosedPart.lean#L126) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Defect.exposed` | theorem | [ClosedPart.lean L142](Frontiers/ClosedPart.lean#L142) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Defect.globalCost` | theorem | [ClosedPart.lean L148](Frontiers/ClosedPart.lean#L148) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.induced` | def | [ClosedPart.lean L163](Frontiers/ClosedPart.lean#L163) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.internal` | def | [ClosedPart.lean L164](Frontiers/ClosedPart.lean#L164) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.internalMem` | theorem | [ClosedPart.lean L168](Frontiers/ClosedPart.lean#L168) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Defect.internalTrip` | theorem | [ClosedPart.lean L172](Frontiers/ClosedPart.lean#L172) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Defect.inducedBlock` | theorem | [ClosedPart.lean L184](Frontiers/ClosedPart.lean#L184) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Defect.inducedCost` | theorem | [ClosedPart.lean L209](Frontiers/ClosedPart.lean#L209) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.feasible` | theorem | [ClosedPart.lean L225](Frontiers/ClosedPart.lean#L225) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.localization` | theorem | [ClosedPart.lean L264](Frontiers/ClosedPart.lean#L264) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.fill` | theorem | [ClosedPart.lean L271](Frontiers/ClosedPart.lean#L271) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.extend` | theorem | [ClosedPart.lean L295](Frontiers/ClosedPart.lean#L295) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.sameCosts` | theorem | [ClosedPart.lean L301](Frontiers/ClosedPart.lean#L301) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.distance` | theorem | [ClosedPart.lean L313](Frontiers/ClosedPart.lean#L313) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.alternative` | theorem | [ClosedPart.lean L322](Frontiers/ClosedPart.lean#L322) | Classical.choice, Quot.sound, propext |

## Repair labels

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Matching.Repair.Labels` | structure | [RepairLabels.lean L11](Frontiers/RepairLabels.lean#L11) | Classical.choice, Quot.sound, propext |
| `Matching.Repair.Labels.sound` | theorem | [RepairLabels.lean L21](Frontiers/RepairLabels.lean#L21) | Classical.choice, Quot.sound, propext |
| `Matching.Repair.capped` | theorem | [RepairLabels.lean L37](Frontiers/RepairLabels.lean#L37) | Classical.choice, Quot.sound, propext |
| `Matching.Repair.dist` | def | [RepairLabels.lean L40](Frontiers/RepairLabels.lean#L40) | Classical.choice, Quot.sound, propext |
| `Matching.Repair.complete` | theorem | [RepairLabels.lean L42](Frontiers/RepairLabels.lean#L42) | Classical.choice, Quot.sound, propext |
| `Matching.Repair.characterization` | theorem | [RepairLabels.lean L74](Frontiers/RepairLabels.lean#L74) | Classical.choice, Quot.sound, propext |
| `Matching.Repair.uniqueRow` | theorem | [RepairLabels.lean L79](Frontiers/RepairLabels.lean#L79) | Classical.choice, Quot.sound, propext |

## Crossings and additive costs

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Matching.Ports.concatTrip` | theorem | [SCCTransfer.lean L13](Frontiers/SCCTransfer.lean#L13) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.crossUpper` | theorem | [SCCTransfer.lean L26](Frontiers/SCCTransfer.lean#L26) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.splitTrip` | theorem | [SCCTransfer.lean L44](Frontiers/SCCTransfer.lean#L44) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.cutCost` | theorem | [SCCTransfer.lean L70](Frontiers/SCCTransfer.lean#L70) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.lowCost` | theorem | [SCCTransfer.lean L81](Frontiers/SCCTransfer.lean#L81) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.crossing` | theorem | [SCCTransfer.lean L97](Frontiers/SCCTransfer.lean#L97) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.crossPieces` | theorem | [SCCTransfer.lean L122](Frontiers/SCCTransfer.lean#L122) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Ranking` | structure | [SCCTransfer.lean L179](Frontiers/SCCTransfer.lean#L179) | None |
| `Matching.Ports.hasRanking` | theorem | [SCCTransfer.lean L185](Frontiers/SCCTransfer.lean#L185) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Ranking.Suffix` | def | [SCCTransfer.lean L229](Frontiers/SCCTransfer.lean#L229) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Ranking.Class` | def | [SCCTransfer.lean L230](Frontiers/SCCTransfer.lean#L230) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Ranking.Chain` | inductive | [SCCTransfer.lean L234](Frontiers/SCCTransfer.lean#L234) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Ranking.stationary` | theorem | [SCCTransfer.lean L252](Frontiers/SCCTransfer.lean#L252) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Ranking.internalFeasible` | theorem | [SCCTransfer.lean L263](Frontiers/SCCTransfer.lean#L263) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Ranking.decompose` | theorem | [SCCTransfer.lean L273](Frontiers/SCCTransfer.lean#L273) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Ranking.transfer` | theorem | [SCCTransfer.lean L335](Frontiers/SCCTransfer.lean#L335) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Ranking.Route` | inductive | [SCCTransfer.lean L342](Frontiers/SCCTransfer.lean#L342) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Ranking.route` | theorem | [SCCTransfer.lean L351](Frontiers/SCCTransfer.lean#L351) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Ranking.pad` | theorem | [SCCTransfer.lean L358](Frontiers/SCCTransfer.lean#L358) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Ranking.joinAcross` | theorem | [SCCTransfer.lean L380](Frontiers/SCCTransfer.lean#L380) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Ranking.realize` | theorem | [SCCTransfer.lean L431](Frontiers/SCCTransfer.lean#L431) | Classical.choice, Quot.sound, propext |
| `Matching.Ports.Ranking.attainable` | theorem | [SCCTransfer.lean L444](Frontiers/SCCTransfer.lean#L444) | Classical.choice, Quot.sound, propext |

## Guarded graph, uniform bounds, decoding and completion

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Matching.Guard.Formula` | structure | [GuardRouting.lean L13](Frontiers/GuardRouting.lean#L13) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Sat` | def | [GuardRouting.lean L29](Frontiers/GuardRouting.lean#L29) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Three` | def | [GuardRouting.lean L30](Frontiers/GuardRouting.lean#L30) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Distinct` | def | [GuardRouting.lean L31](Frontiers/GuardRouting.lean#L31) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.conflicts` | def | [GuardRouting.lean L32](Frontiers/GuardRouting.lean#L32) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Bounded` | def | [GuardRouting.lean L33](Frontiers/GuardRouting.lean#L33) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.fillersL` | def | [GuardRouting.lean L35](Frontiers/GuardRouting.lean#L35) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.fillersR` | def | [GuardRouting.lean L36](Frontiers/GuardRouting.lean#L36) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.D` | inductive | [GuardRouting.lean L37](Frontiers/GuardRouting.lean#L37) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Z` | inductive | [GuardRouting.lean L42](Frontiers/GuardRouting.lean#L42) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Key` | abbrev | [GuardRouting.lean L49](Frontiers/GuardRouting.lean#L49) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.L` | inductive | [GuardRouting.lean L50](Frontiers/GuardRouting.lean#L50) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.R` | inductive | [GuardRouting.lean L57](Frontiers/GuardRouting.lean#L57) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.E` | abbrev | [GuardRouting.lean L65](Frontiers/GuardRouting.lean#L65) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.direct` | def | [GuardRouting.lean L67](Frontiers/GuardRouting.lean#L67) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.graph` | def | [GuardRouting.lean L72](Frontiers/GuardRouting.lean#L72) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.balance` | theorem | [GuardRouting.lean L89](Frontiers/GuardRouting.lean#L89) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Near` | structure | [GuardRouting.lean L101](Frontiers/GuardRouting.lean#L101) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.holes` | theorem | [GuardRouting.lean L107](Frontiers/GuardRouting.lean#L107) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Near.size` | theorem | [GuardRouting.lean L117](Frontiers/GuardRouting.lean#L117) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Near.rowMate` | theorem | [GuardRouting.lean L123](Frontiers/GuardRouting.lean#L123) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Near.colMate` | theorem | [GuardRouting.lean L126](Frontiers/GuardRouting.lean#L126) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.See` | def | [GuardRouting.lean L129](Frontiers/GuardRouting.lean#L129) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.hit` | theorem | [GuardRouting.lean L133](Frontiers/GuardRouting.lean#L133) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.routes` | theorem | [GuardRouting.lean L137](Frontiers/GuardRouting.lean#L137) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.mainRoutes` | theorem | [GuardRouting.lean L152](Frontiers/GuardRouting.lean#L152) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.gRoutes` | theorem | [GuardRouting.lean L156](Frontiers/GuardRouting.lean#L156) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.viaMain` | theorem | [GuardRouting.lean L160](Frontiers/GuardRouting.lean#L160) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.go` | theorem | [GuardRouting.lean L180](Frontiers/GuardRouting.lean#L180) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.xRoute` | theorem | [GuardRouting.lean L183](Frontiers/GuardRouting.lean#L183) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.shortTail` | theorem | [GuardRouting.lean L204](Frontiers/GuardRouting.lean#L204) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.uniform` | theorem | [GuardRouting.lean L214](Frontiers/GuardRouting.lean#L214) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.prescribedBound` | theorem | [GuardRouting.lean L271](Frontiers/GuardRouting.lean#L271) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.guard4` | def | [GuardRouting.lean L276](Frontiers/GuardRouting.lean#L276) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.tipRoute` | theorem | [GuardRouting.lean L277](Frontiers/GuardRouting.lean#L277) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.endpoints` | theorem | [GuardRouting.lean L290](Frontiers/GuardRouting.lean#L290) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.decode` | theorem | [GuardRouting.lean L299](Frontiers/GuardRouting.lean#L299) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.sound` | theorem | [GuardRouting.lean L346](Frontiers/GuardRouting.lean#L346) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Choice` | structure | [GuardRouting.lean L352](Frontiers/GuardRouting.lean#L352) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Mark` | inductive | [GuardRouting.lean L358](Frontiers/GuardRouting.lean#L358) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.middle` | def | [GuardRouting.lean L367](Frontiers/GuardRouting.lean#L367) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.marked` | theorem | [GuardRouting.lean L371](Frontiers/GuardRouting.lean#L371) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Source` | def | [GuardRouting.lean L391](Frontiers/GuardRouting.lean#L391) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Keep` | structure | [GuardRouting.lean L393](Frontiers/GuardRouting.lean#L393) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.initial` | theorem | [GuardRouting.lean L401](Frontiers/GuardRouting.lean#L401) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.complete` | theorem | [GuardRouting.lean L447](Frontiers/GuardRouting.lean#L447) | Classical.choice, Quot.sound, propext |

## Cyclic cloning and occurrence bounds

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Matching.Guard.Formula.rotate` | def | [Cloning.lean L12](Frontiers/Cloning.lean#L12) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.rotInj` | theorem | [Cloning.lean L15](Frontiers/Cloning.lean#L15) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.around` | theorem | [Cloning.lean L21](Frontiers/Cloning.lean#L21) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Fiber` | abbrev | [Cloning.lean L38](Frontiers/Cloning.lean#L38) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.numbering` | def | [Cloning.lean L39](Frontiers/Cloning.lean#L39) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.turn` | def | [Cloning.lean L40](Frontiers/Cloning.lean#L40) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.next` | def | [Cloning.lean L41](Frontiers/Cloning.lean#L41) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.nextVar` | theorem | [Cloning.lean L43](Frontiers/Cloning.lean#L43) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.nextAt` | theorem | [Cloning.lean L45](Frontiers/Cloning.lean#L45) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.nextInj` | theorem | [Cloning.lean L48](Frontiers/Cloning.lean#L48) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.propagate` | theorem | [Cloning.lean L58](Frontiers/Cloning.lean#L58) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Link` | abbrev | [Cloning.lean L71](Frontiers/Cloning.lean#L71) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.clone` | abbrev | [Cloning.lean L72](Frontiers/Cloning.lean#L72) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.cloneSat` | theorem | [Cloning.lean L95](Frontiers/Cloning.lean#L95) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.cloneDistinct` | theorem | [Cloning.lean L124](Frontiers/Cloning.lean#L124) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.cloneThree` | theorem | [Cloning.lean L128](Frontiers/Cloning.lean#L128) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.cloneBounded` | theorem | [Cloning.lean L143](Frontiers/Cloning.lean#L143) | Classical.choice, Quot.sound, propext |

## Elimination order, excluded bicliques and connectedness

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Matching.Guard.Order` | structure | [GuardClass.lean L12](Frontiers/GuardClass.lean#L12) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Order.noK33` | theorem | [GuardClass.lean L18](Frontiers/GuardClass.lean#L18) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.rankL` | def | [GuardClass.lean L33](Frontiers/GuardClass.lean#L33) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.rankR` | def | [GuardClass.lean L44](Frontiers/GuardClass.lean#L44) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.elimination` | def | [GuardClass.lean L54](Frontiers/GuardClass.lean#L54) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.connected` | theorem | [GuardClass.lean L167](Frontiers/GuardClass.lean#L167) | Classical.choice, Quot.sound, propext |

## Prescribed and unrestricted reductions

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Matching.Guard.Formula.firstReach` | theorem | [Guard4.lean L12](Frontiers/Guard4.lean#L12) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.early` | theorem | [Guard4.lean L26](Frontiers/Guard4.lean#L26) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.Choice.Good` | def | [Guard4.lean L42](Frontiers/Guard4.lean#L42) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.slow` | theorem | [Guard4.lean L44](Frontiers/Guard4.lean#L44) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.choices` | theorem | [Guard4.lean L75](Frontiers/Guard4.lean#L75) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.prescribed` | theorem | [Guard4.lean L83](Frontiers/Guard4.lean#L83) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.hardness` | theorem | [Guard4.lean L95](Frontiers/Guard4.lean#L95) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.exactWorst` | theorem | [Guard4.lean L108](Frontiers/Guard4.lean#L108) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.perfect` | theorem | [Guard4.lean L125](Frontiers/Guard4.lean#L125) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.baseCosts` | theorem | [Guard4.lean L149](Frontiers/Guard4.lean#L149) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.costFive` | theorem | [Guard4.lean L155](Frontiers/Guard4.lean#L155) | Classical.choice, Quot.sound, propext |
| `Matching.Guard.Formula.reduction` | theorem | [Guard4.lean L162](Frontiers/Guard4.lean#L162) | Classical.choice, Quot.sound, propext |

## Local completion, four-cycle bound and high girth

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Matching.Sparse.radius` | theorem | [SparseBounds.lean L13](Frontiers/SparseBounds.lean#L13) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.window` | def | [SparseBounds.lean L24](Frontiers/SparseBounds.lean#L24) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.sameReach` | theorem | [SparseBounds.lean L27](Frontiers/SparseBounds.lean#L27) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.completion` | theorem | [SparseBounds.lean L39](Frontiers/SparseBounds.lean#L39) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.LocalCompletion` | theorem | [SparseBounds.lean L49](Frontiers/SparseBounds.lean#L49) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.overlap` | theorem | [SparseBounds.lean L55](Frontiers/SparseBounds.lean#L55) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.expansion` | theorem | [SparseBounds.lean L73](Frontiers/SparseBounds.lean#L73) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.dense` | theorem | [SparseBounds.lean L88](Frontiers/SparseBounds.lean#L88) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.C4FreeUpper` | theorem | [SparseBounds.lean L101](Frontiers/SparseBounds.lean#L101) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.underlying` | def | [SparseBounds.lean L160](Frontiers/SparseBounds.lean#L160) | Classical.choice, propext |
| `Matching.Sparse.HighGirth` | def | [SparseBounds.lean L168](Frontiers/SparseBounds.lean#L168) | Classical.choice, propext |
| `Matching.Sparse.HighGirthUnique` | theorem | [SparseBounds.lean L171](Frontiers/SparseBounds.lean#L171) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.reverseEdge` | def | [SparseBounds.lean L179](Frontiers/SparseBounds.lean#L179) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.EvenMatched` | def | [SparseBounds.lean L184](Frontiers/SparseBounds.lean#L184) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.twoMore` | theorem | [SparseBounds.lean L187](Frontiers/SparseBounds.lean#L187) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.supportBound` | theorem | [SparseBounds.lean L203](Frontiers/SparseBounds.lean#L203) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.toPath` | theorem | [SparseBounds.lean L209](Frontiers/SparseBounds.lean#L209) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.fromPath` | theorem | [SparseBounds.lean L257](Frontiers/SparseBounds.lean#L257) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.pathCriterion` | theorem | [SparseBounds.lean L280](Frontiers/SparseBounds.lean#L280) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.missingEven` | theorem | [SparseBounds.lean L296](Frontiers/SparseBounds.lean#L296) | Classical.choice, Quot.sound, propext |
| `Matching.Sparse.noShortPath` | theorem | [SparseBounds.lean L310](Frontiers/SparseBounds.lean#L310) | Classical.choice, Quot.sound, propext |
