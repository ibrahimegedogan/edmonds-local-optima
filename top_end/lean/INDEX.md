# TopEnd declaration index

Lean checked **200 theorems** and **86 other declarations** in 19 source modules. The final column lists transitive primitive dependencies. The query module adds no declarations.

[Report guide](README.md) · [Queries](VerifyTopEnd.lean) · [Lean output](verification.log) · [Audit](audit.log) · [Kernel replay](replay.log)

## Matching primitives and forced edges

[Pairs.lean](Pairs.lean) · 25 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopEnd.Edges` | abbrev | [L17](Pairs.lean#L17) | Quot.sound, propext |
| `TopEnd.verts` | def | [L20](Pairs.lean#L20) | Classical.choice, Quot.sound, propext |
| `TopEnd.memV` | theorem | [L22](Pairs.lean#L22) | Classical.choice, Quot.sound, propext |
| `TopEnd.vmono` | theorem | [L24](Pairs.lean#L24) | Classical.choice, Quot.sound, propext |
| `TopEnd.Match` | structure | [L29](Pairs.lean#L29) | Classical.choice, Quot.sound, propext |
| `TopEnd.blank` | theorem | [L34](Pairs.lean#L34) | Classical.choice, Quot.sound, propext |
| `TopEnd.Match.part` | theorem | [L36](Pairs.lean#L36) | Classical.choice, Quot.sound, propext |
| `TopEnd.Match.mono` | theorem | [L39](Pairs.lean#L39) | Classical.choice, Quot.sound, propext |
| `TopEnd.Match.count` | theorem | [L42](Pairs.lean#L42) | Classical.choice, Quot.sound, propext |
| `TopEnd.Match.merge` | theorem | [L50](Pairs.lean#L50) | Classical.choice, Quot.sound, propext |
| `TopEnd.Match.separate` | theorem | [L60](Pairs.lean#L60) | Classical.choice, Quot.sound, propext |
| `TopEnd.hit` | def | [L68](Pairs.lean#L68) | Classical.choice, Quot.sound, propext |
| `TopEnd.hitSub` | theorem | [L70](Pairs.lean#L70) | Classical.choice, Quot.sound, propext |
| `TopEnd.hitMono` | theorem | [L72](Pairs.lean#L72) | Classical.choice, Quot.sound, propext |
| `TopEnd.hitSelf` | theorem | [L77](Pairs.lean#L77) | Classical.choice, Quot.sound, propext |
| `TopEnd.matchings` | def | [L81](Pairs.lean#L81) | Classical.choice, Quot.sound, propext |
| `TopEnd.memM` | theorem | [L83](Pairs.lean#L83) | Classical.choice, Quot.sound, propext |
| `TopEnd.nu` | def | [L86](Pairs.lean#L86) | Classical.choice, Quot.sound, propext |
| `TopEnd.Match.le` | theorem | [L88](Pairs.lean#L88) | Classical.choice, Quot.sound, propext |
| `TopEnd.MaxM` | structure | [L90](Pairs.lean#L90) | Classical.choice, Quot.sound, propext |
| `TopEnd.maximum` | theorem | [L93](Pairs.lean#L93) | Classical.choice, Quot.sound, propext |
| `TopEnd.Allowed` | def | [L97](Pairs.lean#L97) | Classical.choice, Quot.sound, propext |
| `TopEnd.Forced` | def | [L98](Pairs.lean#L98) | Classical.choice, Quot.sound, propext |
| `TopEnd.degreeOne` | def | [L100](Pairs.lean#L100) | Classical.choice, Quot.sound, propext |
| `TopEnd.forcedIff` | theorem | [L103](Pairs.lean#L103) | Classical.choice, Quot.sound, propext |

## Augmentations, flips and charging

[Alternation.lean](Alternation.lean) · 11 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopEnd.Aug` | structure | [L12](Alternation.lean#L12) | Classical.choice, Quot.sound, propext |
| `TopEnd.extract` | theorem | [L17](Alternation.lean#L17) | Classical.choice, Quot.sound, propext |
| `TopEnd.Aug.balance` | theorem | [L28](Alternation.lean#L28) | Classical.choice, Quot.sound, propext |
| `TopEnd.Aug.both` | theorem | [L36](Alternation.lean#L36) | Classical.choice, Quot.sound, propext |
| `TopEnd.Aug.closed` | theorem | [L53](Alternation.lean#L53) | Classical.choice, Quot.sound, propext |
| `TopEnd.Aug.newEdges` | theorem | [L62](Alternation.lean#L62) | Classical.choice, Quot.sound, propext |
| `TopEnd.Aug.ends` | theorem | [L68](Alternation.lean#L68) | Classical.choice, Quot.sound, propext |
| `TopEnd.Aug.connected` | theorem | [L80](Alternation.lean#L80) | Classical.choice, Quot.sound, propext |
| `TopEnd.Aug.flip` | theorem | [L96](Alternation.lean#L96) | Classical.choice, Quot.sound, propext |
| `TopEnd.more` | theorem | [L119](Alternation.lean#L119) | Classical.choice, Quot.sound, propext |
| `TopEnd.chargeAux` | theorem | [L123](Alternation.lean#L123) | Classical.choice, Quot.sound, propext |

## Local optimality, overlap and lifting

[Overlap.lean](Overlap.lean) · 26 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopEnd.ell` | def | [L10](Overlap.lean#L10) | Classical.choice, Quot.sound, propext |
| `TopEnd.Aug.bound` | theorem | [L13](Overlap.lean#L13) | Classical.choice, Quot.sound, propext |
| `TopEnd.shortest` | theorem | [L18](Overlap.lean#L18) | Classical.choice, Quot.sound, propext |
| `TopEnd.charge` | theorem | [L26](Overlap.lean#L26) | Classical.choice, Quot.sound, propext |
| `TopEnd.charging` | theorem | [L30](Overlap.lean#L30) | Classical.choice, Quot.sound, propext |
| `TopEnd.Local` | def | [L35](Overlap.lean#L35) | Classical.choice, Quot.sound, propext |
| `TopEnd.localIff` | theorem | [L38](Overlap.lean#L38) | Classical.choice, Quot.sound, propext |
| `TopEnd.MaxM.localAt` | theorem | [L43](Overlap.lean#L43) | Classical.choice, Quot.sound, propext |
| `TopEnd.forcedSize` | theorem | [L50](Overlap.lean#L50) | Classical.choice, Quot.sound, propext |
| `TopEnd.best` | def | [L57](Overlap.lean#L57) | Classical.choice, Quot.sound, propext |
| `TopEnd.bestLe` | theorem | [L60](Overlap.lean#L60) | Classical.choice, Quot.sound, propext |
| `TopEnd.bestGe` | theorem | [L64](Overlap.lean#L64) | Classical.choice, Quot.sound, propext |
| `TopEnd.Step` | structure | [L68](Overlap.lean#L68) | Classical.choice, Quot.sound, propext |
| `TopEnd.stepExists` | theorem | [L72](Overlap.lean#L72) | Classical.choice, Quot.sound, propext |
| `TopEnd.overlapSum` | theorem | [L77](Overlap.lean#L77) | Classical.choice, Quot.sound, propext |
| `TopEnd.overlap` | theorem | [L92](Overlap.lean#L92) | Classical.choice, Quot.sound, propext |
| `TopEnd.test` | theorem | [L97](Overlap.lean#L97) | Classical.choice, Quot.sound, propext |
| `TopEnd.twoStep` | theorem | [L103](Overlap.lean#L103) | Classical.choice, Quot.sound, propext |
| `TopEnd.R` | def | [L113](Overlap.lean#L113) | Classical.choice, Quot.sound, propext |
| `TopEnd.Riff` | theorem | [L116](Overlap.lean#L116) | Classical.choice, Quot.sound, propext |
| `TopEnd.Rle` | theorem | [L120](Overlap.lean#L120) | Classical.choice, Quot.sound, propext |
| `TopEnd.beta` | def | [L126](Overlap.lean#L126) | Classical.choice, Quot.sound, propext |
| `TopEnd.attain` | theorem | [L130](Overlap.lean#L130) | Classical.choice, Quot.sound, propext |
| `TopEnd.betaLe` | theorem | [L134](Overlap.lean#L134) | Classical.choice, Quot.sound, propext |
| `TopEnd.liftDrop` | theorem | [L138](Overlap.lean#L138) | Classical.choice, Quot.sound, propext |
| `TopEnd.strictDrop` | theorem | [L150](Overlap.lean#L150) | Classical.choice, Quot.sound, propext |

## Forbidden edges and the active part

[GeneralTop.lean](GeneralTop.lean) · 11 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopEnd.forb` | def | [L10](GeneralTop.lean#L10) | Classical.choice, Quot.sound, propext |
| `TopEnd.forbLt` | theorem | [L12](GeneralTop.lean#L12) | Classical.choice, Quot.sound, propext |
| `TopEnd.avoid` | theorem | [L20](GeneralTop.lean#L20) | Classical.choice, Quot.sound, propext |
| `TopEnd.generalOne` | theorem | [L36](GeneralTop.lean#L36) | Classical.choice, Quot.sound, propext |
| `TopEnd.active` | def | [L52](GeneralTop.lean#L52) | Classical.choice, Quot.sound, propext |
| `TopEnd.fixed` | def | [L53](GeneralTop.lean#L53) | Classical.choice, Quot.sound, propext |
| `TopEnd.maximumOverlap` | theorem | [L55](GeneralTop.lean#L55) | Classical.choice, Quot.sound, propext |
| `TopEnd.addPoint` | theorem | [L63](GeneralTop.lean#L63) | Classical.choice, Quot.sound, propext |
| `TopEnd.additivity` | theorem | [L76](GeneralTop.lean#L76) | Classical.choice, Quot.sound, propext |
| `TopEnd.meetsCore` | theorem | [L86](GeneralTop.lean#L86) | Classical.choice, Quot.sound, propext |
| `TopEnd.freeNeighbor` | theorem | [L106](GeneralTop.lean#L106) | Classical.choice, Quot.sound, propext |

## Permutations and twin representatives

[Relabel.lean](Relabel.lean) · 13 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopEnd.relabel` | def | [L13](Relabel.lean#L13) | Classical.choice, Quot.sound, propext |
| `TopEnd.relCard` | theorem | [L15](Relabel.lean#L15) | Classical.choice, Quot.sound, propext |
| `TopEnd.relV` | theorem | [L18](Relabel.lean#L18) | Classical.choice, Quot.sound, propext |
| `TopEnd.Match.move` | theorem | [L29](Relabel.lean#L29) | Classical.choice, Quot.sound, propext |
| `TopEnd.relInv` | theorem | [L42](Relabel.lean#L42) | Classical.choice, Quot.sound, propext |
| `TopEnd.relBest` | theorem | [L48](Relabel.lean#L48) | Classical.choice, Quot.sound, propext |
| `TopEnd.Independent` | def | [L69](Relabel.lean#L69) | Classical.choice, Quot.sound, propext |
| `TopEnd.useBound` | theorem | [L71](Relabel.lean#L71) | Classical.choice, Quot.sound, propext |
| `TopEnd.adj` | def | [L79](Relabel.lean#L79) | Classical.choice, Quot.sound, propext |
| `TopEnd.Simple` | def | [L80](Relabel.lean#L80) | Classical.choice, Quot.sound, propext |
| `TopEnd.twins` | theorem | [L82](Relabel.lean#L82) | Classical.choice, Quot.sound, propext |
| `TopEnd.Keep` | structure | [L100](Relabel.lean#L100) | Classical.choice, Quot.sound, propext |
| `TopEnd.pack` | theorem | [L104](Relabel.lean#L104) | Classical.choice, Quot.sound, propext |

## Preservation of size, cost and overlap

[TwinKernel.lean](TwinKernel.lean) · 9 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopEnd.trim` | def | [L12](TwinKernel.lean#L12) | Classical.choice, Quot.sound, propext |
| `TopEnd.trimmed` | theorem | [L14](TwinKernel.lean#L14) | Classical.choice, Quot.sound, propext |
| `TopEnd.stays` | theorem | [L18](TwinKernel.lean#L18) | Classical.choice, Quot.sound, propext |
| `TopEnd.relCost` | theorem | [L24](TwinKernel.lean#L24) | Classical.choice, Quot.sound, propext |
| `TopEnd.kernelNu` | theorem | [L36](TwinKernel.lean#L36) | Classical.choice, Quot.sound, propext |
| `TopEnd.kernelCost` | theorem | [L47](TwinKernel.lean#L47) | Classical.choice, Quot.sound, propext |
| `TopEnd.twinKernel` | theorem | [L84](TwinKernel.lean#L84) | Classical.choice, Quot.sound, propext |
| `TopEnd.coreUse` | theorem | [L95](TwinKernel.lean#L95) | Classical.choice, Quot.sound, propext |
| `TopEnd.coreRepresentatives` | theorem | [L130](TwinKernel.lean#L130) | Classical.choice, Quot.sound, propext |

## Bipartite levels and cut accounting

[Levels.lean](Levels.lean) · 13 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopBip.lev` | def | [L10](Levels.lean#L10) | Classical.choice, Quot.sound, propext |
| `TopBip.colLev` | def | [L13](Levels.lean#L13) | Classical.choice, Quot.sound, propext |
| `TopBip.cap` | theorem | [L16](Levels.lean#L16) | Classical.choice, Quot.sound, propext |
| `TopBip.atMost` | theorem | [L20](Levels.lean#L20) | Classical.choice, Quot.sound, propext |
| `TopBip.freeRow` | theorem | [L28](Levels.lean#L28) | Classical.choice, Quot.sound, propext |
| `TopBip.freeCol` | theorem | [L31](Levels.lean#L31) | Classical.choice, Quot.sound, propext |
| `TopBip.matched` | theorem | [L34](Levels.lean#L34) | Classical.choice, Quot.sound, propext |
| `TopBip.rise` | theorem | [L39](Levels.lean#L39) | Classical.choice, Quot.sound, propext |
| `TopBip.downward` | theorem | [L49](Levels.lean#L49) | Classical.choice, Quot.sound, propext |
| `TopBip.cross` | def | [L64](Levels.lean#L64) | Quot.sound, propext |
| `TopBip.filtered` | theorem | [L67](Levels.lean#L67) | Classical.choice, Quot.sound, propext |
| `TopBip.accounting` | theorem | [L97](Levels.lean#L97) | Classical.choice, Quot.sound, propext |
| `TopBip.equation` | theorem | [L116](Levels.lean#L116) | Classical.choice, Quot.sound, propext |

## Forced levels and the flexible part

[BipartiteFPT.lean](BipartiteFPT.lean) · 6 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopBip.Forced` | def | [L13](BipartiteFPT.lean#L13) | Classical.choice, Quot.sound, propext |
| `TopBip.layer` | def | [L16](BipartiteFPT.lean#L16) | Classical.choice, Quot.sound, propext |
| `TopBip.closedCut` | theorem | [L19](BipartiteFPT.lean#L19) | Classical.choice, Quot.sound, propext |
| `TopBip.forcedLevel` | theorem | [L37](BipartiteFPT.lean#L37) | Classical.choice, Quot.sound, propext |
| `TopBip.flexible` | theorem | [L60](BipartiteFPT.lean#L60) | Classical.choice, Quot.sound, propext |
| `TopBip.forcedBound` | theorem | [L112](BipartiteFPT.lean#L112) | Classical.choice, Quot.sound, propext |

## Shortest chains and reconstruction

[Peeling.lean](Peeling.lean) · 12 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopBip.Chain` | structure | [L10](Peeling.lean#L10) | Classical.choice, Quot.sound, propext |
| `TopBip.orderWalk` | theorem | [L16](Peeling.lean#L16) | Classical.choice, Quot.sound, propext |
| `TopBip.Chain.level` | theorem | [L40](Peeling.lean#L40) | Classical.choice, Quot.sound, propext |
| `TopBip.Live` | def | [L66](Peeling.lean#L66) | None |
| `TopBip.Leaf` | def | [L68](Peeling.lean#L68) | None |
| `TopBip.peel` | theorem | [L71](Peeling.lean#L71) | Classical.choice, Quot.sound, propext |
| `TopBip.outside` | def | [L94](Peeling.lean#L94) | Classical.choice, Quot.sound, propext |
| `TopBip.reconstruct` | theorem | [L96](Peeling.lean#L96) | Classical.choice, Quot.sound, propext |
| `TopBip.survives` | theorem | [L111](Peeling.lean#L111) | Classical.choice, Quot.sound, propext |
| `TopBip.initialTwins` | theorem | [L137](Peeling.lean#L137) | Classical.choice, Quot.sound, propext |
| `TopBip.singleStar` | theorem | [L160](Peeling.lean#L160) | Classical.choice, Quot.sound, propext |
| `TopBip.fromCost` | theorem | [L173](Peeling.lean#L173) | Classical.choice, Quot.sound, propext |

## Path graphs and perfect matchings

[Intervals.lean](Intervals.lean) · 16 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopEnd.Line.graph` | def | [L11](Intervals.lean#L11) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.graphMem` | theorem | [L15](Intervals.lean#L15) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.pairMem` | theorem | [L24](Intervals.lean#L24) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.graphBound` | theorem | [L35](Intervals.lean#L35) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.bound` | theorem | [L42](Intervals.lean#L42) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.span` | theorem | [L46](Intervals.lean#L46) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.graphSub` | theorem | [L50](Intervals.lean#L50) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.graphMatch` | theorem | [L56](Intervals.lean#L56) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.graphMax` | theorem | [L71](Intervals.lean#L71) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.incident` | theorem | [L86](Intervals.lean#L86) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.clash` | theorem | [L92](Intervals.lean#L92) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.line` | def | [L106](Intervals.lean#L106) | None |
| `TopEnd.Line.odd` | def | [L107](Intervals.lean#L107) | None |
| `TopEnd.Line.even` | def | [L108](Intervals.lean#L108) | None |
| `TopEnd.Line.diagonal` | theorem | [L110](Intervals.lean#L110) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.oddCard` | theorem | [L116](Intervals.lean#L116) | Classical.choice, Quot.sound, propext |

## Parity of runs and overlap on natural vertices

[PathGaps.lean](PathGaps.lean) · 8 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopEnd.Line.hole` | def | [L11](PathGaps.lean#L11) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.consecutive` | theorem | [L14](PathGaps.lean#L14) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.runPairs` | theorem | [L20](PathGaps.lean#L20) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.gapParity` | theorem | [L39](PathGaps.lean#L39) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.rigid` | theorem | [L53](PathGaps.lean#L53) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.disjointShifts` | theorem | [L65](PathGaps.lean#L65) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.lineMaximum` | theorem | [L74](PathGaps.lean#L74) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.lineLower` | theorem | [L82](PathGaps.lean#L82) | Classical.choice, Quot.sound, propext |

## Chord savings and concrete witnesses

[ChordPairs.lean](ChordPairs.lean) · 25 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopEnd.Line.chords` | def | [L13](ChordPairs.lean#L13) | None |
| `TopEnd.Line.ordered` | def | [L16](ChordPairs.lean#L16) | None |
| `TopEnd.Line.saving` | def | [L18](ChordPairs.lean#L18) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.pathBase` | theorem | [L21](ChordPairs.lean#L21) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.pathSum` | theorem | [L27](ChordPairs.lean#L27) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.uniqueRuns` | theorem | [L38](ChordPairs.lean#L38) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.chordBase` | theorem | [L73](ChordPairs.lean#L73) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.chordOrder` | theorem | [L80](ChordPairs.lean#L80) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.splice` | def | [L136](ChordPairs.lean#L136) | None |
| `TopEnd.Line.spliceMax` | theorem | [L142](ChordPairs.lean#L142) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.chordEnumeration` | theorem | [L167](ChordPairs.lean#L167) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.spliceOverlap` | theorem | [L195](ChordPairs.lean#L195) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.chordSaving` | theorem | [L229](ChordPairs.lean#L229) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.chordCost` | theorem | [L246](ChordPairs.lean#L246) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.repairMono` | theorem | [L255](ChordPairs.lean#L255) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.chordObstruction` | theorem | [L261](ChordPairs.lean#L261) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.singleChord` | theorem | [L272](ChordPairs.lean#L272) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.bridge` | def | [L290](ChordPairs.lean#L290) | None |
| `TopEnd.Line.forwardJump` | theorem | [L294](ChordPairs.lean#L294) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.leaflessFour` | theorem | [L326](ChordPairs.lean#L326) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.multi` | def | [L369](ChordPairs.lean#L369) | None |
| `TopEnd.Line.multiPM` | def | [L371](ChordPairs.lean#L371) | None |
| `TopEnd.Line.multiMax` | theorem | [L374](ChordPairs.lean#L374) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.multiBound` | theorem | [L393](ChordPairs.lean#L393) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.multiEight` | theorem | [L423](ChordPairs.lean#L423) | Classical.choice, Quot.sound, propext |

## Enumeration of the flexible family

[FlexibleFamily.lean](FlexibleFamily.lean) · 22 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopEnd.Line.wires` | def | [L13](FlexibleFamily.lean#L13) | None |
| `TopEnd.Line.fan` | def | [L19](FlexibleFamily.lean#L19) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.old` | def | [L20](FlexibleFamily.lean#L20) | None |
| `TopEnd.Line.witness` | def | [L21](FlexibleFamily.lean#L21) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.choice` | def | [L23](FlexibleFamily.lean#L23) | None |
| `TopEnd.Line.tile` | def | [L25](FlexibleFamily.lean#L25) | None |
| `TopEnd.Line.baseline` | theorem | [L33](FlexibleFamily.lean#L33) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.witnessSize` | theorem | [L37](FlexibleFamily.lean#L37) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.tiling` | theorem | [L59](FlexibleFamily.lean#L59) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.allAllowed` | theorem | [L91](FlexibleFamily.lean#L91) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.noForced` | theorem | [L108](FlexibleFamily.lean#L108) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.adj5` | def | [L118](FlexibleFamily.lean#L118) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.cycle` | theorem | [L120](FlexibleFamily.lean#L120) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.firstJump` | theorem | [L132](FlexibleFamily.lean#L132) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.afterJump` | theorem | [L153](FlexibleFamily.lean#L153) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.fanEnumeration` | theorem | [L194](FlexibleFamily.lean#L194) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.fanOverlap` | theorem | [L227](FlexibleFamily.lean#L227) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.witnessAllowed` | theorem | [L256](FlexibleFamily.lean#L256) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.fanCost` | theorem | [L260](FlexibleFamily.lean#L260) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.fanR` | theorem | [L270](FlexibleFamily.lean#L270) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.fanOverlapLe` | theorem | [L286](FlexibleFamily.lean#L286) | Classical.choice, Quot.sound, propext |
| `TopEnd.Line.fanCount` | theorem | [L291](FlexibleFamily.lean#L291) | Classical.choice, Quot.sound, propext |

## Bipartite independence and Hall tests

[IndependentSets.lean](IndependentSets.lean) · 30 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopIS.nb` | def | [L11](IndependentSets.lean#L11) | Classical.choice, Quot.sound, propext |
| `TopIS.nbSub` | theorem | [L13](IndependentSets.lean#L13) | Classical.choice, Quot.sound, propext |
| `TopIS.nbMono` | theorem | [L15](IndependentSets.lean#L15) | Classical.choice, Quot.sound, propext |
| `TopIS.nbUnion` | theorem | [L20](IndependentSets.lean#L20) | Classical.choice, Quot.sound, propext |
| `TopIS.score` | def | [L26](IndependentSets.lean#L26) | Classical.choice, Quot.sound, propext |
| `TopIS.supermod` | theorem | [L29](IndependentSets.lean#L29) | Classical.choice, Quot.sound, propext |
| `TopIS.rev` | def | [L40](IndependentSets.lean#L40) | None |
| `TopIS.Indep` | structure | [L42](IndependentSets.lean#L42) | Classical.choice, Quot.sound, propext |
| `TopIS.Indep.turn` | theorem | [L48](IndependentSets.lean#L48) | Classical.choice, Quot.sound, propext |
| `TopIS.Stable` | def | [L51](IndependentSets.lean#L51) | Classical.choice, Quot.sound, propext |
| `TopIS.turn` | theorem | [L55](IndependentSets.lean#L55) | Classical.choice, Quot.sound, propext |
| `TopIS.family` | def | [L58](IndependentSets.lean#L58) | Classical.choice, Quot.sound, propext |
| `TopIS.memFamily` | theorem | [L61](IndependentSets.lean#L61) | Classical.choice, Quot.sound, propext |
| `TopIS.alpha` | def | [L65](IndependentSets.lean#L65) | Classical.choice, Quot.sound, propext |
| `TopIS.Indep.le` | theorem | [L68](IndependentSets.lean#L68) | Classical.choice, Quot.sound, propext |
| `TopIS.maxPair` | theorem | [L71](IndependentSets.lean#L71) | Classical.choice, Quot.sound, propext |
| `TopIS.alphaTurn` | theorem | [L78](IndependentSets.lean#L78) | Classical.choice, Quot.sound, propext |
| `TopIS.shore` | theorem | [L86](IndependentSets.lean#L86) | Classical.choice, Quot.sound, propext |
| `TopIS.has` | theorem | [L90](IndependentSets.lean#L90) | Classical.choice, Quot.sound, propext |
| `TopIS.gamma` | def | [L95](IndependentSets.lean#L95) | Classical.choice, Quot.sound, propext |
| `TopIS.gammaIff` | theorem | [L97](IndependentSets.lean#L97) | Classical.choice, Quot.sound, propext |
| `TopIS.Hall` | def | [L104](IndependentSets.lean#L104) | Classical.choice, Quot.sound, propext |
| `TopIS.stableHall` | theorem | [L107](IndependentSets.lean#L107) | Classical.choice, Quot.sound, propext |
| `TopIS.hallSide` | theorem | [L124](IndependentSets.lean#L124) | Classical.choice, Quot.sound, propext |
| `TopIS.hallIff` | theorem | [L131](IndependentSets.lean#L131) | Classical.choice, Quot.sound, propext |
| `TopIS.rest` | def | [L144](IndependentSets.lean#L144) | Classical.choice, Quot.sound, propext |
| `TopIS.complete` | theorem | [L146](IndependentSets.lean#L146) | Classical.choice, Quot.sound, propext |
| `TopIS.Indep.contained` | theorem | [L152](IndependentSets.lean#L152) | Classical.choice, Quot.sound, propext |
| `TopIS.completeSize` | theorem | [L159](IndependentSets.lean#L159) | Classical.choice, Quot.sound, propext |
| `TopIS.isRest` | theorem | [L166](IndependentSets.lean#L166) | Classical.choice, Quot.sound, propext |

## Compression and candidate pools

[Candidates.lean](Candidates.lean) · 11 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopIS.longSide` | theorem | [L10](Candidates.lean#L10) | Classical.choice, Quot.sound, propext |
| `TopIS.subScore` | theorem | [L24](Candidates.lean#L24) | Classical.choice, Quot.sound, propext |
| `TopIS.eqThree` | theorem | [L47](Candidates.lean#L47) | Classical.choice, Quot.sound, propext |
| `TopIS.Least` | def | [L63](Candidates.lean#L63) | Classical.choice, Quot.sound, propext |
| `TopIS.leastExists` | theorem | [L67](Candidates.lean#L67) | Classical.choice, Quot.sound, propext |
| `TopIS.compressed` | theorem | [L86](Candidates.lean#L86) | Classical.choice, Quot.sound, propext |
| `TopIS.Blocks` | def | [L108](Candidates.lean#L108) | Classical.choice, Quot.sound, propext |
| `TopIS.blockPool` | theorem | [L112](Candidates.lean#L112) | Classical.choice, Quot.sound, propext |
| `TopIS.Listed` | def | [L127](Candidates.lean#L127) | Classical.choice, Quot.sound, propext |
| `TopIS.onSide` | theorem | [L131](Candidates.lean#L131) | Classical.choice, Quot.sound, propext |
| `TopIS.candidates` | theorem | [L143](Candidates.lean#L143) | Classical.choice, Quot.sound, propext |

## Submodular boundaries and bounded unions

[Pieces.lean](Pieces.lean) · 13 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopIS.System` | structure | [L10](Pieces.lean#L10) | Quot.sound, propext |
| `TopIS.bd` | def | [L16](Pieces.lean#L16) | Classical.choice, Quot.sound, propext |
| `TopIS.cost` | def | [L19](Pieces.lean#L19) | Classical.choice, Quot.sound, propext |
| `TopIS.boundarySub` | theorem | [L21](Pieces.lean#L21) | Classical.choice, Quot.sound, propext |
| `TopIS.Largest` | structure | [L47](Pieces.lean#L47) | Classical.choice, Quot.sound, propext |
| `TopIS.largest` | theorem | [L53](Pieces.lean#L53) | Classical.choice, Quot.sound, propext |
| `TopIS.strictBranch` | theorem | [L74](Pieces.lean#L74) | Classical.choice, Quot.sound, propext |
| `TopIS.Piece` | inductive | [L81](Pieces.lean#L81) | Classical.choice, Quot.sound, propext |
| `TopIS.pieceSpec` | theorem | [L86](Pieces.lean#L86) | Classical.choice, Quot.sound, propext |
| `TopIS.insideBest` | theorem | [L91](Pieces.lean#L91) | Classical.choice, Quot.sound, propext |
| `TopIS.growInside` | theorem | [L98](Pieces.lean#L98) | Classical.choice, Quot.sound, propext |
| `TopIS.boundaryUnion` | theorem | [L117](Pieces.lean#L117) | Classical.choice, Quot.sound, propext |
| `TopIS.unionIff` | theorem | [L125](Pieces.lean#L125) | Classical.choice, Quot.sound, propext |

## Deficient regions and Hall certificates

[BipartiteIS.lean](BipartiteIS.lean) · 11 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopIS.closure` | def | [L12](BipartiteIS.lean#L12) | Classical.choice, Quot.sound, propext |
| `TopIS.systemOf` | def | [L14](BipartiteIS.lean#L14) | Classical.choice, Quot.sound, propext |
| `TopIS.inU` | theorem | [L19](BipartiteIS.lean#L19) | Classical.choice, Quot.sound, propext |
| `TopIS.reachedRow` | theorem | [L22](BipartiteIS.lean#L22) | Classical.choice, Quot.sound, propext |
| `TopIS.reachedCol` | theorem | [L26](BipartiteIS.lean#L26) | Classical.choice, Quot.sound, propext |
| `TopIS.restrictCount` | theorem | [L33](BipartiteIS.lean#L33) | Classical.choice, Quot.sound, propext |
| `TopIS.restrictIff` | theorem | [L51](BipartiteIS.lean#L51) | Classical.choice, Quot.sound, propext |
| `TopIS.deficiency` | theorem | [L68](BipartiteIS.lean#L68) | Classical.choice, Quot.sound, propext |
| `TopIS.loss` | theorem | [L92](BipartiteIS.lean#L92) | Classical.choice, Quot.sound, propext |
| `TopIS.boundaryIff` | theorem | [L131](BipartiteIS.lean#L131) | Classical.choice, Quot.sound, propext |
| `TopIS.hallCertificates` | theorem | [L145](BipartiteIS.lean#L145) | Classical.choice, Quot.sound, propext |

## Construction of the reduction

[CliqueGraph.lean](CliqueGraph.lean) · 19 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopIS.Reduction.Left` | abbrev | [L13](CliqueGraph.lean#L13) | Quot.sound, propext |
| `TopIS.Reduction.Right` | abbrev | [L14](CliqueGraph.lean#L14) | Quot.sound, propext |
| `TopIS.Reduction.co` | def | [L15](CliqueGraph.lean#L15) | None |
| `TopIS.Reduction.pad` | def | [L16](CliqueGraph.lean#L16) | Quot.sound, propext |
| `TopIS.Reduction.v` | def | [L17](CliqueGraph.lean#L17) | Quot.sound, propext |
| `TopIS.Reduction.a` | def | [L18](CliqueGraph.lean#L18) | Quot.sound, propext |
| `TopIS.Reduction.left` | def | [L19](CliqueGraph.lean#L19) | Classical.choice, Quot.sound, propext |
| `TopIS.Reduction.right` | def | [L21](CliqueGraph.lean#L21) | Classical.choice, Quot.sound, propext |
| `TopIS.Reduction.label` | def | [L24](CliqueGraph.lean#L24) | Quot.sound, propext |
| `TopIS.Reduction.graph` | def | [L25](CliqueGraph.lean#L25) | Classical.choice, Quot.sound, propext |
| `TopIS.Reduction.Clique` | def | [L31](CliqueGraph.lean#L31) | Classical.choice, Quot.sound, propext |
| `TopIS.Reduction.formula` | theorem | [L34](CliqueGraph.lean#L34) | propext |
| `TopIS.Reduction.big` | theorem | [L36](CliqueGraph.lean#L36) | Classical.choice, Quot.sound, propext |
| `TopIS.Reduction.sizes` | theorem | [L38](CliqueGraph.lean#L38) | Classical.choice, Quot.sound, propext |
| `TopIS.Reduction.privateOnly` | theorem | [L48](CliqueGraph.lean#L48) | Classical.choice, Quot.sound, propext |
| `TopIS.Reduction.independence` | theorem | [L63](CliqueGraph.lean#L63) | Classical.choice, Quot.sound, propext |
| `TopIS.Reduction.sole` | theorem | [L76](CliqueGraph.lean#L76) | Classical.choice, Quot.sound, propext |
| `TopIS.Reduction.lost` | def | [L106](CliqueGraph.lean#L106) | Classical.choice, Quot.sound, propext |
| `TopIS.Reduction.lostCount` | theorem | [L109](CliqueGraph.lean#L109) | Classical.choice, Quot.sound, propext |

## Equivalence with the complement of Clique

[ComplementClique.lean](ComplementClique.lean) · 5 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `TopIS.Reduction.tally` | theorem | [L11](ComplementClique.lean#L11) | Classical.choice, Quot.sound, propext |
| `TopIS.Reduction.makeOmission` | theorem | [L41](ComplementClique.lean#L41) | Classical.choice, Quot.sound, propext |
| `TopIS.Reduction.hallClique` | theorem | [L53](ComplementClique.lean#L53) | Classical.choice, Quot.sound, propext |
| `TopIS.Reduction.emptyStable` | theorem | [L74](ComplementClique.lean#L74) | Classical.choice, Quot.sound, propext |
| `TopIS.Reduction.complementClique` | theorem | [L79](ComplementClique.lean#L79) | Classical.choice, Quot.sound, propext |
