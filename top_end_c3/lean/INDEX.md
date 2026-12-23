# TopEndC3 declaration index

Lean checked **487 theorems** and **180 other declarations** in 79 source modules. The final column lists transitive primitive dependencies. The query module adds no declarations.

[Report guide](README.md) · [Queries](VerifyTopEndC3.lean) · [Lean output](verification.log) · [Audit](audit.log) · [Kernel replay](replay.log)

## Radius, witness and twin reduction

[Radius.lean](Radius.lean) · 13 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.Witness` | def | [L10](Radius.lean#L10) | Classical.choice, Quot.sound, propext |
| `C3.Score` | def | [L13](Radius.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.dropIff` | theorem | [L16](Radius.lean#L16) | Classical.choice, Quot.sound, propext |
| `C3.radiusIff` | theorem | [L22](Radius.lean#L22) | Classical.choice, Quot.sound, propext |
| `C3.dichotomy` | theorem | [L27](Radius.lean#L27) | Classical.choice, Quot.sound, propext |
| `C3.budgetIff` | theorem | [L34](Radius.lean#L34) | Classical.choice, Quot.sound, propext |
| `C3.capInside` | theorem | [L41](Radius.lean#L41) | Classical.choice, Quot.sound, propext |
| `C3.capLocal` | theorem | [L47](Radius.lean#L47) | Classical.choice, Quot.sound, propext |
| `C3.capBeta` | theorem | [L67](Radius.lean#L67) | Classical.choice, Quot.sound, propext |
| `C3.kernelSize` | def | [L73](Radius.lean#L73) | propext |
| `C3.smallKernel` | theorem | [L75](Radius.lean#L75) | Classical.choice, Quot.sound, propext |
| `C3.cappedBound` | theorem | [L97](Radius.lean#L97) | Classical.choice, Quot.sound, propext |
| `C3.cappedDrop` | theorem | [L102](Radius.lean#L102) | Classical.choice, Quot.sound, propext |

## Arbitrary score and cut charges

[DualMass.lean](DualMass.lean) · 6 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.weightCount` | theorem | [L12](DualMass.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.optimalLaminar` | theorem | [L17](DualMass.lean#L17) | Classical.choice, Quot.sound, propext |
| `C3.massTight` | theorem | [L38](DualMass.lean#L38) | Classical.choice, Quot.sound, propext |
| `C3.tripleLimit` | theorem | [L51](DualMass.lean#L51) | Classical.choice, Quot.sound, propext |
| `C3.exclusiveTriple` | theorem | [L63](DualMass.lean#L63) | Classical.choice, Quot.sound, propext |
| `C3.unitTriple` | theorem | [L82](DualMass.lean#L82) | Classical.choice, Quot.sound, propext |

## Exposed neighbors and split interfaces

[Interfaces.lean](Interfaces.lean) · 4 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.exposedDegree` | theorem | [L11](Interfaces.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.interfaceSize` | theorem | [L30](Interfaces.lean#L30) | Classical.choice, Quot.sound, propext |
| `C3.interfaceProduct` | theorem | [L57](Interfaces.lean#L57) | Classical.choice, Quot.sound, propext |
| `C3.splitWidth` | theorem | [L72](Interfaces.lean#L72) | Classical.choice, Quot.sound, propext |

## Change of vertex type

[Embedding.lean](Embedding.lean) · 9 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.rename` | def | [L12](Embedding.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.edgeEmbedding` | theorem | [L14](Embedding.lean#L14) | Classical.choice, Quot.sound, propext |
| `C3.renameVerts` | theorem | [L20](Embedding.lean#L20) | Classical.choice, Quot.sound, propext |
| `C3.renameSimple` | theorem | [L26](Embedding.lean#L26) | Classical.choice, Quot.sound, propext |
| `C3.renameMatch` | theorem | [L31](Embedding.lean#L31) | Classical.choice, Quot.sound, propext |
| `C3.renamePM` | theorem | [L42](Embedding.lean#L42) | Classical.choice, Quot.sound, propext |
| `C3.unrenamePM` | theorem | [L46](Embedding.lean#L46) | Classical.choice, Quot.sound, propext |
| `C3.renameFC` | theorem | [L69](Embedding.lean#L69) | Classical.choice, Quot.sound, propext |
| `C3.intersectionSize` | theorem | [L82](Embedding.lean#L82) | Classical.choice, Quot.sound, propext |

## Universal apex and odd columns

[Cone.lean](Cone.lean) · 8 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.NearScore` | def | [L13](Cone.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.apexUpper` | theorem | [L16](Cone.lean#L16) | Classical.choice, Quot.sound, propext |
| `C3.apexCharge` | theorem | [L74](Cone.lean#L74) | Classical.choice, Quot.sound, propext |
| `C3.coneWithLabel` | theorem | [L122](Cone.lean#L122) | Classical.choice, Quot.sound, propext |
| `C3.coneInjective` | theorem | [L178](Cone.lean#L178) | Classical.choice, Quot.sound, propext |
| `C3.coneTheorem` | theorem | [L212](Cone.lean#L212) | Classical.choice, Quot.sound, propext |
| `C3.globalColumn` | theorem | [L218](Cone.lean#L218) | Classical.choice, Quot.sound, propext |
| `C3.columnFifteen` | theorem | [L234](Cone.lean#L234) | Classical.choice, Quot.sound, propext |

## Integral assignment prices and missing pairs

[Prices.lean](Prices.lean) · 8 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.cost` | def | [L10](Prices.lean#L10) | Classical.choice, Quot.sound, propext |
| `C3.Priced` | def | [L12](Prices.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.priceNonneg` | theorem | [L15](Prices.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.priceMin` | theorem | [L19](Prices.lean#L19) | Classical.choice, Quot.sound, propext |
| `C3.tightAssignment` | theorem | [L33](Prices.lean#L33) | Classical.choice, Quot.sound, propext |
| `C3.pairPrice` | theorem | [L65](Prices.lean#L65) | Classical.choice, Quot.sound, propext |
| `C3.Cheap` | def | [L108](Prices.lean#L108) | Classical.choice, Quot.sound, propext |
| `C3.coverage` | theorem | [L112](Prices.lean#L112) | Classical.choice, Quot.sound, propext |

## Universal rows and real deficient order

[Deficient.lean](Deficient.lean) · 5 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.filteredWitness` | theorem | [L13](Deficient.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.deficientRows` | theorem | [L18](Deficient.lean#L18) | Classical.choice, Quot.sound, propext |
| `C3.deficientRowsWeak` | theorem | [L106](Deficient.lean#L106) | Classical.choice, Quot.sound, propext |
| `C3.regionLimit` | def | [L111](Deficient.lean#L111) | None |
| `C3.regionBound` | theorem | [L113](Deficient.lean#L113) | Classical.choice, Quot.sound, propext |

## Counting distinct projected contacts

[RowPrices.lean](RowPrices.lean) · 8 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.markRow` | theorem | [L13](RowPrices.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.countedContacts` | theorem | [L20](RowPrices.lean#L20) | Classical.choice, Quot.sound, propext |
| `C3.project` | theorem | [L39](RowPrices.lean#L39) | Classical.choice, Quot.sound, propext |
| `C3.missingOffRows` | theorem | [L75](RowPrices.lean#L75) | Classical.choice, Quot.sound, propext |
| `C3.ordinaryMarks` | theorem | [L98](RowPrices.lean#L98) | Classical.choice, Quot.sound, propext |
| `C3.portBound` | theorem | [L145](RowPrices.lean#L145) | Classical.choice, Quot.sound, propext |
| `C3.rowBound` | theorem | [L155](RowPrices.lean#L155) | Classical.choice, Quot.sound, propext |
| `C3.holeRowBound` | theorem | [L159](RowPrices.lean#L159) | Classical.choice, Quot.sound, propext |

## Layered arms and the selected pairs

[Arms.lean](Arms.lean) · 35 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.Numbering` | def | [L10](Arms.lean#L10) | None |
| `C3.arm` | def | [L12](Arms.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.fan` | def | [L13](Arms.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.link` | def | [L14](Arms.lean#L14) | None |
| `C3.arms` | def | [L18](Arms.lean#L18) | Classical.choice, Quot.sound, propext |
| `C3.selected` | def | [L21](Arms.lean#L21) | Classical.choice, Quot.sound, propext |
| `C3.allSelected` | def | [L24](Arms.lean#L24) | Classical.choice, Quot.sound, propext |
| `C3.armMem` | theorem | [L27](Arms.lean#L27) | Classical.choice, Quot.sound, propext |
| `C3.armTag` | theorem | [L31](Arms.lean#L31) | Classical.choice, Quot.sound, propext |
| `C3.fanMem` | theorem | [L40](Arms.lean#L40) | Classical.choice, Quot.sound, propext |
| `C3.fanIn` | theorem | [L42](Arms.lean#L42) | Classical.choice, Quot.sound, propext |
| `C3.armCount` | theorem | [L46](Arms.lean#L46) | Classical.choice, Quot.sound, propext |
| `C3.armApart` | theorem | [L51](Arms.lean#L51) | Classical.choice, Quot.sound, propext |
| `C3.fanCount` | theorem | [L57](Arms.lean#L57) | Classical.choice, Quot.sound, propext |
| `C3.armsSimple` | theorem | [L61](Arms.lean#L61) | Classical.choice, Quot.sound, propext |
| `C3.armsSupport` | theorem | [L64](Arms.lean#L64) | Classical.choice, Quot.sound, propext |
| `C3.armEdge` | theorem | [L69](Arms.lean#L69) | Classical.choice, Quot.sound, propext |
| `C3.armNext` | theorem | [L79](Arms.lean#L79) | Classical.choice, Quot.sound, propext |
| `C3.armSucc` | theorem | [L84](Arms.lean#L84) | Classical.choice, Quot.sound, propext |
| `C3.selectedPM` | theorem | [L90](Arms.lean#L90) | Classical.choice, Quot.sound, propext |
| `C3.armFC` | theorem | [L110](Arms.lean#L110) | Classical.choice, Quot.sound, propext |
| `C3.selectedCount` | theorem | [L142](Arms.lean#L142) | Classical.choice, Quot.sound, propext |
| `C3.chosenMatch` | theorem | [L152](Arms.lean#L152) | Classical.choice, Quot.sound, propext |
| `C3.freeArm` | theorem | [L169](Arms.lean#L169) | Classical.choice, Quot.sound, propext |
| `C3.fanBound` | theorem | [L200](Arms.lean#L200) | Classical.choice, Quot.sound, propext |
| `C3.fanExtend` | theorem | [L213](Arms.lean#L213) | Classical.choice, Quot.sound, propext |
| `C3.fanFC` | theorem | [L268](Arms.lean#L268) | Classical.choice, Quot.sound, propext |
| `C3.fanAttain` | theorem | [L279](Arms.lean#L279) | Classical.choice, Quot.sound, propext |
| `C3.FanLabel` | def | [L289](Arms.lean#L289) | None |
| `C3.armLabel` | def | [L291](Arms.lean#L291) | None |
| `C3.coneSharp` | theorem | [L293](Arms.lean#L293) | Classical.choice, Quot.sound, propext |
| `C3.fcConnected` | theorem | [L310](Arms.lean#L310) | Classical.choice, Quot.sound, propext |
| `C3.fcRegion` | theorem | [L328](Arms.lean#L328) | Classical.choice, Quot.sound, propext |
| `C3.threeArms` | theorem | [L337](Arms.lean#L337) | Classical.choice, Quot.sound, propext |
| `C3.fifteenSharp` | theorem | [L362](Arms.lean#L362) | Classical.choice, Quot.sound, propext |

## Finite matching and price certificates

[FiniteChecks.lean](FiniteChecks.lean) · 10 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.readPerfect` | theorem | [L11](FiniteChecks.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.readHoles` | theorem | [L15](FiniteChecks.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.allowedInPM` | theorem | [L20](FiniteChecks.lean#L20) | Classical.choice, Quot.sound, propext |
| `C3.rankedConnected` | theorem | [L23](FiniteChecks.lean#L23) | Classical.choice, Quot.sound, propext |
| `C3.checkedElementary` | theorem | [L35](FiniteChecks.lean#L35) | Classical.choice, Quot.sound, propext |
| `C3.halfRows` | theorem | [L48](FiniteChecks.lean#L48) | Classical.choice, Quot.sound, propext |
| `C3.independentRows` | theorem | [L61](FiniteChecks.lean#L61) | Classical.choice, Quot.sound, propext |
| `C3.readPrice` | theorem | [L83](FiniteChecks.lean#L83) | Classical.choice, Quot.sound, propext |
| `C3.scoreWitness` | theorem | [L95](FiniteChecks.lean#L95) | Classical.choice, Quot.sound, propext |
| `C3.attained` | theorem | [L100](FiniteChecks.lean#L100) | Classical.choice, Quot.sound, propext |

## Sharp deletion classes at score two

[LevelExamples.lean](LevelExamples.lean) · 19 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.cycleRank` | def | [L13](LevelExamples.lean#L13) | None |
| `C3.eightG` | def | [L15](LevelExamples.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.eightW` | def | [L16](LevelExamples.lean#L16) | Classical.choice, Quot.sound, propext |
| `C3.eightA` | def | [L17](LevelExamples.lean#L17) | Classical.choice, Quot.sound, propext |
| `C3.eightB` | def | [L18](LevelExamples.lean#L18) | Classical.choice, Quot.sound, propext |
| `C3.eightBest` | def | [L19](LevelExamples.lean#L19) | Classical.choice, Quot.sound, propext |
| `C3.eightPrice` | def | [L20](LevelExamples.lean#L20) | Classical.choice, propext |
| `C3.eightElementary` | theorem | [L22](LevelExamples.lean#L22) | Classical.choice, Quot.sound, propext |
| `C3.eightRows` | theorem | [L26](LevelExamples.lean#L26) | Classical.choice, Quot.sound, propext |
| `C3.eightSharp` | theorem | [L29](LevelExamples.lean#L29) | Classical.choice, Quot.sound, propext |
| `C3.fiveG` | def | [L39](LevelExamples.lean#L39) | Classical.choice, Quot.sound, propext |
| `C3.fiveW` | def | [L40](LevelExamples.lean#L40) | Classical.choice, Quot.sound, propext |
| `C3.fiveA` | def | [L41](LevelExamples.lean#L41) | Classical.choice, Quot.sound, propext |
| `C3.fiveB` | def | [L42](LevelExamples.lean#L42) | Classical.choice, Quot.sound, propext |
| `C3.fiveBest` | def | [L43](LevelExamples.lean#L43) | Classical.choice, Quot.sound, propext |
| `C3.fivePrice` | def | [L44](LevelExamples.lean#L44) | Classical.choice, propext |
| `C3.fiveElementary` | theorem | [L46](LevelExamples.lean#L46) | Classical.choice, Quot.sound, propext |
| `C3.fiveRows` | theorem | [L50](LevelExamples.lean#L50) | Classical.choice, Quot.sound, propext |
| `C3.fiveSharp` | theorem | [L53](LevelExamples.lean#L53) | Classical.choice, Quot.sound, propext |

## An allowed component and an eight-port pocket

[EightPorts.lean](EightPorts.lean) · 12 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.pairExterior` | theorem | [L13](EightPorts.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.confirmPair` | theorem | [L41](EightPorts.lean#L41) | Classical.choice, Quot.sound, propext |
| `C3.confirmPorts` | theorem | [L46](EightPorts.lean#L46) | Classical.choice, Quot.sound, propext |
| `C3.noExit` | theorem | [L54](EightPorts.lean#L54) | Classical.choice, Quot.sound, propext |
| `C3.pairQ` | def | [L72](EightPorts.lean#L72) | Quot.sound, propext |
| `C3.eightLinks` | def | [L73](EightPorts.lean#L73) | Classical.choice, Quot.sound, propext |
| `C3.pocketG` | def | [L74](EightPorts.lean#L74) | Classical.choice, Quot.sound, propext |
| `C3.pocketW` | def | [L75](EightPorts.lean#L75) | Classical.choice, Quot.sound, propext |
| `C3.pocketBest` | def | [L76](EightPorts.lean#L76) | Classical.choice, Quot.sound, propext |
| `C3.linkPrice` | def | [L77](EightPorts.lean#L77) | None |
| `C3.pocketPerfect` | theorem | [L79](EightPorts.lean#L79) | Classical.choice, Quot.sound, propext |
| `C3.eightPocket` | theorem | [L81](EightPorts.lean#L81) | Classical.choice, Quot.sound, propext |

## Six exposed allowed neighbors in the eight-vertex example

[SixNeighbors.lean](SixNeighbors.lean) · 10 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.nonadjacentHoles` | theorem | [L10](SixNeighbors.lean#L10) | Classical.choice, Quot.sound, propext |
| `C3.certifyDegree` | theorem | [L22](SixNeighbors.lean#L22) | Classical.choice, Quot.sound, propext |
| `C3.minusPair` | def | [L31](SixNeighbors.lean#L31) | Classical.choice, Quot.sound, propext |
| `C3.sixW` | def | [L32](SixNeighbors.lean#L32) | Classical.choice, Quot.sound, propext |
| `C3.sixBest` | def | [L33](SixNeighbors.lean#L33) | Classical.choice, Quot.sound, propext |
| `C3.sixPMs` | def | [L34](SixNeighbors.lean#L34) | Classical.choice, Quot.sound, propext |
| `C3.checkSix` | theorem | [L38](SixNeighbors.lean#L38) | Classical.choice, Quot.sound, propext |
| `C3.noPair` | theorem | [L45](SixNeighbors.lean#L45) | Classical.choice, Quot.sound, propext |
| `C3.degreeCheck` | theorem | [L49](SixNeighbors.lean#L49) | Classical.choice, Quot.sound, propext |
| `C3.sixSharp` | theorem | [L58](SixNeighbors.lean#L58) | Classical.choice, Quot.sound, propext |

## Large columns in split-free elementary graphs

[LargeColumn.lean](LargeColumn.lean) · 8 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.B₀` | def | [L13](LargeColumn.lean#L13) | None |
| `C3.width` | def | [L14](LargeColumn.lean#L14) | None |
| `C3.D₀` | def | [L15](LargeColumn.lean#L15) | propext |
| `C3.widthsAtTwo` | theorem | [L17](LargeColumn.lean#L17) | propext |
| `C3.copyContact` | theorem | [L19](LargeColumn.lean#L19) | Classical.choice, Quot.sound, propext |
| `C3.smallColumn` | theorem | [L43](LargeColumn.lean#L43) | Classical.choice, Quot.sound, propext |
| `C3.outsideBound` | theorem | [L79](LargeColumn.lean#L79) | Classical.choice, Quot.sound, propext |
| `C3.largeColumn` | theorem | [L124](LargeColumn.lean#L124) | Classical.choice, Quot.sound, propext |

## Inclusion tree and rational path metric

[DualTree.lean](DualTree.lean) · 22 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.nodesOf` | def | [L14](DualTree.lean#L14) | Classical.choice, Quot.sound, propext |
| `C3.Parent` | def | [L15](DualTree.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.nodePoint` | def | [L18](DualTree.lean#L18) | Classical.choice, Quot.sound, propext |
| `C3.label` | def | [L19](DualTree.lean#L19) | Classical.choice, Quot.sound, propext |
| `C3.along` | def | [L21](DualTree.lean#L21) | Classical.choice, Quot.sound, propext |
| `C3.dz` | def | [L24](DualTree.lean#L24) | Classical.choice, Quot.sound, propext |
| `C3.adjusted` | def | [L25](DualTree.lean#L25) | Classical.choice, Quot.sound, propext |
| `C3.IsLow` | def | [L27](DualTree.lean#L27) | Classical.choice, Quot.sound, propext |
| `C3.Routes` | def | [L29](DualTree.lean#L29) | Classical.choice, Quot.sound, propext |
| `C3.comparableAt` | theorem | [L32](DualTree.lean#L32) | Classical.choice, Quot.sound, propext |
| `C3.parentUnique` | theorem | [L44](DualTree.lean#L44) | Classical.choice, Quot.sound, propext |
| `C3.labelNode` | theorem | [L59](DualTree.lean#L59) | Classical.choice, Quot.sound, propext |
| `C3.parentPoint` | theorem | [L72](DualTree.lean#L72) | Classical.choice, Quot.sound, propext |
| `C3.dzSelf` | theorem | [L81](DualTree.lean#L81) | Classical.choice, Quot.sound, propext |
| `C3.dzSym` | theorem | [L82](DualTree.lean#L82) | Classical.choice, Quot.sound, propext |
| `C3.dzTriangle` | theorem | [L83](DualTree.lean#L83) | Classical.choice, Quot.sound, propext |
| `C3.dzLabel` | theorem | [L88](DualTree.lean#L88) | Classical.choice, Quot.sound, propext |
| `C3.alongLength` | theorem | [L96](DualTree.lean#L96) | Classical.choice, Quot.sound, propext |
| `C3.crossRoutes` | theorem | [L103](DualTree.lean#L103) | Classical.choice, Quot.sound, propext |
| `C3.adjustedDeletion` | theorem | [L120](DualTree.lean#L120) | Classical.choice, Quot.sound, propext |
| `C3.adjustedEdge` | theorem | [L129](DualTree.lean#L129) | Classical.choice, Quot.sound, propext |
| `C3.edgeSpan` | theorem | [L136](DualTree.lean#L136) | Classical.choice, Quot.sound, propext |

## High classes, deep edges and centroids

[LowPoints.lean](LowPoints.lean) · 11 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.Avoids` | def | [L12](LowPoints.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.HighBranch` | def | [L15](LowPoints.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.highBranch` | theorem | [L19](LowPoints.lean#L19) | Classical.choice, Quot.sound, propext |
| `C3.avoidsSide` | theorem | [L37](LowPoints.lean#L37) | Classical.choice, Quot.sound, propext |
| `C3.deepLow` | theorem | [L45](LowPoints.lean#L45) | Classical.choice, Quot.sound, propext |
| `C3.midpointLow` | theorem | [L56](LowPoints.lean#L56) | Classical.choice, Quot.sound, propext |
| `C3.avoidsCongr` | theorem | [L61](LowPoints.lean#L61) | Classical.choice, Quot.sound, propext |
| `C3.avoidedNode` | theorem | [L70](LowPoints.lean#L70) | Classical.choice, Quot.sound, propext |
| `C3.CoreNode` | def | [L105](LowPoints.lean#L105) | Classical.choice, Quot.sound, propext |
| `C3.coreLow` | theorem | [L108](LowPoints.lean#L108) | Classical.choice, Quot.sound, propext |
| `C3.centroidLow` | theorem | [L121](LowPoints.lean#L121) | Classical.choice, Quot.sound, propext |

## End trimming and shallow cut count

[Trimming.lean](Trimming.lean) · 7 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.TrimEnd` | def | [L12](Trimming.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.lowCongr` | theorem | [L17](Trimming.lean#L17) | Classical.choice, Quot.sound, propext |
| `C3.trimEnd` | theorem | [L24](Trimming.lean#L24) | Classical.choice, Quot.sound, propext |
| `C3.keptLower` | theorem | [L70](Trimming.lean#L70) | Classical.choice, Quot.sound, propext |
| `C3.closedMass` | theorem | [L78](Trimming.lean#L78) | Classical.choice, Quot.sound, propext |
| `C3.deepCuts` | def | [L85](Trimming.lean#L85) | Classical.choice, Quot.sound, propext |
| `C3.shallowCount` | theorem | [L88](Trimming.lean#L88) | Classical.choice, Quot.sound, propext |

## Nested chains and two surrounding tight interfaces

[Guards.lean](Guards.lean) · 16 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.Chain` | def | [L10](Guards.lean#L10) | Classical.choice, Quot.sound, propext |
| `C3.jump` | theorem | [L15](Guards.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.concat` | theorem | [L18](Guards.lean#L18) | Classical.choice, Quot.sound, propext |
| `C3.chainMap` | theorem | [L21](Guards.lean#L21) | Classical.choice, Quot.sound, propext |
| `C3.Shore` | def | [L29](Guards.lean#L29) | Classical.choice, Quot.sound, propext |
| `C3.Fence` | def | [L32](Guards.lean#L32) | Classical.choice, Quot.sound, propext |
| `C3.Guarded` | def | [L35](Guards.lean#L35) | Classical.choice, Quot.sound, propext |
| `C3.BoundedShore` | def | [L39](Guards.lean#L39) | Classical.choice, Quot.sound, propext |
| `C3.splitGuard` | theorem | [L42](Guards.lean#L42) | Classical.choice, Quot.sound, propext |
| `C3.plainGuard` | theorem | [L54](Guards.lean#L54) | Classical.choice, Quot.sound, propext |
| `C3.allowedData` | theorem | [L59](Guards.lean#L59) | Classical.choice, Quot.sound, propext |
| `C3.reverseFence` | theorem | [L66](Guards.lean#L66) | Classical.choice, Quot.sound, propext |
| `C3.reverseGuard` | theorem | [L73](Guards.lean#L73) | Classical.choice, Quot.sound, propext |
| `C3.reverseChain` | theorem | [L90](Guards.lean#L90) | Classical.choice, Quot.sound, propext |
| `C3.fenceWidth` | theorem | [L98](Guards.lean#L98) | Classical.choice, Quot.sound, propext |
| `C3.guardWidth` | theorem | [L112](Guards.lean#L112) | Classical.choice, Quot.sound, propext |

## Recursive lifting of splits and original allowed boundary bounds

[Restoration.lean](Restoration.lean) · 9 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.foldBound` | theorem | [L10](Restoration.lean#L10) | Classical.choice, Quot.sound, propext |
| `C3.liftFence` | theorem | [L31](Restoration.lean#L31) | Classical.choice, Quot.sound, propext |
| `C3.liftGuard` | theorem | [L43](Restoration.lean#L43) | Classical.choice, Quot.sound, propext |
| `C3.liftChain` | theorem | [L71](Restoration.lean#L71) | Classical.choice, Quot.sound, propext |
| `C3.SplitFreeCase` | def | [L79](Restoration.lean#L79) | Classical.choice, Quot.sound, propext |
| `C3.restore` | theorem | [L84](Restoration.lean#L84) | Classical.choice, Quot.sound, propext |
| `C3.restoreWidth` | theorem | [L123](Restoration.lean#L123) | Classical.choice, Quot.sound, propext |
| `C3.splitFreeOne` | theorem | [L130](Restoration.lean#L130) | Classical.choice, Quot.sound, propext |
| `C3.chainAtOne` | theorem | [L137](Restoration.lean#L137) | Classical.choice, Quot.sound, propext |

## Exact crossing sets, splicing and conditional overlap vectors

[CrossingSets.lean](CrossingSets.lean) · 18 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.indices` | def | [L10](CrossingSets.lean#L10) | Classical.choice, Quot.sound, propext |
| `C3.conditional` | def | [L11](CrossingSets.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.vector` | def | [L13](CrossingSets.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.indexMem` | theorem | [L16](CrossingSets.lean#L16) | Classical.choice, Quot.sound, propext |
| `C3.indexBound` | theorem | [L19](CrossingSets.lean#L19) | Classical.choice, Quot.sound, propext |
| `C3.insideExact` | theorem | [L27](CrossingSets.lean#L27) | Classical.choice, Quot.sound, propext |
| `C3.exchange` | def | [L45](CrossingSets.lean#L45) | Classical.choice, Quot.sound, propext |
| `C3.exactSplice` | theorem | [L47](CrossingSets.lean#L47) | Classical.choice, Quot.sound, propext |
| `C3.exchangeOut` | theorem | [L58](CrossingSets.lean#L58) | Classical.choice, Quot.sound, propext |
| `C3.exchangeIn` | theorem | [L61](CrossingSets.lean#L61) | Classical.choice, Quot.sound, propext |
| `C3.exchangeOuter` | theorem | [L64](CrossingSets.lean#L64) | Classical.choice, Quot.sound, propext |
| `C3.checkIndex` | theorem | [L73](CrossingSets.lean#L73) | Classical.choice, Quot.sound, propext |
| `C3.vecLe` | theorem | [L104](CrossingSets.lean#L104) | Classical.choice, Quot.sound, propext |
| `C3.leVec` | theorem | [L107](CrossingSets.lean#L107) | Classical.choice, Quot.sound, propext |
| `C3.conditionalBest` | theorem | [L111](CrossingSets.lean#L111) | Classical.choice, Quot.sound, propext |
| `C3.scoreVector` | theorem | [L118](CrossingSets.lean#L118) | Classical.choice, Quot.sound, propext |
| `C3.vecMono` | theorem | [L121](CrossingSets.lean#L121) | Classical.choice, Quot.sound, propext |
| `C3.vectorStep` | theorem | [L151](CrossingSets.lean#L151) | Classical.choice, Quot.sound, propext |

## State bound, spanning tree codes and reward dominance

[VectorBounds.lean](VectorBounds.lean) · 10 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.states` | def | [L10](VectorBounds.lean#L10) | Classical.choice, Quot.sound, propext |
| `C3.vecOffIndex` | theorem | [L13](VectorBounds.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.stateCount` | theorem | [L21](VectorBounds.lean#L21) | Classical.choice, Quot.sound, propext |
| `C3.shoreCodes` | def | [L42](VectorBounds.lean#L42) | Classical.choice, Quot.sound, propext |
| `C3.codeSize` | theorem | [L44](VectorBounds.lean#L44) | Classical.choice, Quot.sound, propext |
| `C3.fullBoundary` | theorem | [L48](VectorBounds.lean#L48) | Classical.choice, Quot.sound, propext |
| `C3.emptyBoundary` | theorem | [L54](VectorBounds.lean#L54) | Classical.choice, Quot.sound, propext |
| `C3.basisConnected` | theorem | [L58](VectorBounds.lean#L58) | Classical.choice, Quot.sound, propext |
| `C3.spanningCode` | theorem | [L73](VectorBounds.lean#L73) | Classical.choice, Quot.sound, propext |
| `C3.dominate` | theorem | [L87](VectorBounds.lean#L87) | Classical.choice, Quot.sound, propext |

## Exact vector recurrence and elementary chain test

[VectorDP.lean](VectorDP.lean) · 14 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.advance` | def | [L12](VectorDP.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.advanceExact` | theorem | [L15](VectorDP.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.Next` | def | [L45](VectorDP.lean#L45) | Classical.choice, Quot.sound, propext |
| `C3.Prefix` | def | [L49](VectorDP.lean#L49) | Classical.choice, Quot.sound, propext |
| `C3.DP` | def | [L55](VectorDP.lean#L55) | Classical.choice, Quot.sound, propext |
| `C3.prefixPM` | theorem | [L62](VectorDP.lean#L62) | Classical.choice, Quot.sound, propext |
| `C3.prefixStep` | theorem | [L77](VectorDP.lean#L77) | Classical.choice, Quot.sound, propext |
| `C3.vectorEmpty` | theorem | [L87](VectorDP.lean#L87) | Classical.choice, Quot.sound, propext |
| `C3.dpExact` | theorem | [L92](VectorDP.lean#L92) | Classical.choice, Quot.sound, propext |
| `C3.chainPrefix` | theorem | [L115](VectorDP.lean#L115) | Classical.choice, Quot.sound, propext |
| `C3.ChainTest` | def | [L151](VectorDP.lean#L151) | Classical.choice, Quot.sound, propext |
| `C3.chainSound` | theorem | [L154](VectorDP.lean#L154) | Classical.choice, Quot.sound, propext |
| `C3.chainComplete` | theorem | [L160](VectorDP.lean#L160) | Classical.choice, Quot.sound, propext |
| `C3.elementaryTest` | theorem | [L166](VectorDP.lean#L166) | Classical.choice, Quot.sound, propext |

## Simultaneous active component and exterior cut bounds

[Localization.lean](Localization.lean) · 5 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.cutBalance` | theorem | [L12](Localization.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.active` | def | [L52](Localization.lean#L52) | Classical.choice, Quot.sound, propext |
| `C3.activeCount` | theorem | [L55](Localization.lean#L55) | Classical.choice, Quot.sound, propext |
| `C3.ordinaryBalance` | theorem | [L84](Localization.lean#L84) | Classical.choice, Quot.sound, propext |
| `C3.activePorts` | theorem | [L123](Localization.lean#L123) | Classical.choice, Quot.sound, propext |

## Projection and obligatory rewards with general local caps

[LocalPatterns.lean](LocalPatterns.lean) · 10 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.LocalSelection` | def | [L13](LocalPatterns.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.localPocketEdge` | theorem | [L18](LocalPatterns.lean#L18) | Classical.choice, Quot.sound, propext |
| `C3.localPortPattern` | theorem | [L35](LocalPatterns.lean#L35) | Classical.choice, Quot.sound, propext |
| `C3.localPortDisjoint` | theorem | [L65](LocalPatterns.lean#L65) | Classical.choice, Quot.sound, propext |
| `C3.localPortCover` | theorem | [L79](LocalPatterns.lean#L79) | Classical.choice, Quot.sound, propext |
| `C3.projectLocal` | theorem | [L113](LocalPatterns.lean#L113) | Classical.choice, Quot.sound, propext |
| `C3.pricedAllocation` | theorem | [L215](LocalPatterns.lean#L215) | Classical.choice, Quot.sound, propext |
| `C3.PricedTest` | def | [L271](LocalPatterns.lean#L271) | Classical.choice, Quot.sound, propext |
| `C3.pricedForward` | theorem | [L277](LocalPatterns.lean#L277) | Classical.choice, Quot.sound, propext |
| `C3.pricedBackward` | theorem | [L291](LocalPatterns.lean#L291) | Classical.choice, Quot.sound, propext |

## Special pocket count and residual component containment

[SpecialPockets.lean](SpecialPockets.lean) · 11 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.supportedPocket` | theorem | [L12](SpecialPockets.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.connectedIn` | theorem | [L26](SpecialPockets.lean#L26) | Classical.choice, Quot.sound, propext |
| `C3.hitPockets` | def | [L33](SpecialPockets.lean#L33) | Classical.choice, Quot.sound, propext |
| `C3.occupied` | def | [L34](SpecialPockets.lean#L34) | Classical.choice, Quot.sound, propext |
| `C3.specialPockets` | def | [L36](SpecialPockets.lean#L36) | Classical.choice, Quot.sound, propext |
| `C3.hitCount` | theorem | [L39](SpecialPockets.lean#L39) | Classical.choice, Quot.sound, propext |
| `C3.occupiedBound` | theorem | [L50](SpecialPockets.lean#L50) | Classical.choice, Quot.sound, propext |
| `C3.specialBound` | theorem | [L66](SpecialPockets.lean#L66) | Classical.choice, Quot.sound, propext |
| `C3.jointBoundarySize` | theorem | [L80](SpecialPockets.lean#L80) | Classical.choice, Quot.sound, propext |
| `C3.residualPocket` | theorem | [L87](SpecialPockets.lean#L87) | Classical.choice, Quot.sound, propext |
| `C3.isolatedOwner` | theorem | [L103](SpecialPockets.lean#L103) | Classical.choice, Quot.sound, propext |

## Refinement of the chain to single vertex steps

[Cutwidth.lean](Cutwidth.lean) · 5 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.HasCutwidth` | def | [L10](Cutwidth.lean#L10) | Classical.choice, Quot.sound, propext |
| `C3.intervalBound` | theorem | [L13](Cutwidth.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.unitSteps` | theorem | [L35](Cutwidth.lean#L35) | Classical.choice, Quot.sound, propext |
| `C3.chainCutwidth` | theorem | [L49](Cutwidth.lean#L49) | Classical.choice, Quot.sound, propext |
| `C3.allowedCutwidth` | theorem | [L61](Cutwidth.lean#L61) | Classical.choice, Quot.sound, propext |

## Joint residual matching tests and unique owners

[JointGroups.lean](JointGroups.lean) · 5 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.touchInternal` | theorem | [L13](JointGroups.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.outsideMate` | theorem | [L19](JointGroups.lean#L19) | Classical.choice, Quot.sound, propext |
| `C3.jointPair` | theorem | [L26](JointGroups.lean#L26) | Classical.choice, Quot.sound, propext |
| `C3.jointEmpty` | theorem | [L51](JointGroups.lean#L51) | Classical.choice, Quot.sound, propext |
| `C3.pocketIsolation` | theorem | [L58](JointGroups.lean#L58) | Classical.choice, Quot.sound, propext |

## Cut coordinates of an omitted branch

[BranchMetric.lean](BranchMetric.lean) · 8 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.Internal` | def | [L12](BranchMetric.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.branchCuts` | def | [L13](BranchMetric.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.AtRim` | def | [L15](BranchMetric.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.rimIn` | theorem | [L19](BranchMetric.lean#L19) | Classical.choice, Quot.sound, propext |
| `C3.rimOut` | theorem | [L37](BranchMetric.lean#L37) | Classical.choice, Quot.sound, propext |
| `C3.cropLoad` | theorem | [L63](BranchMetric.lean#L63) | Classical.choice, Quot.sound, propext |
| `C3.loadInternal` | theorem | [L86](BranchMetric.lean#L86) | Classical.choice, Quot.sound, propext |
| `C3.loadExternal` | theorem | [L97](BranchMetric.lean#L97) | Classical.choice, Quot.sound, propext |

## Dual cost of removing a branch at a low point

[BranchBill.lean](BranchBill.lean) · 7 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.net` | def | [L12](BranchBill.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.toll` | def | [L15](BranchBill.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.netGe` | theorem | [L18](BranchBill.lean#L18) | Classical.choice, Quot.sound, propext |
| `C3.endpointBill` | theorem | [L21](BranchBill.lean#L21) | Classical.choice, Quot.sound, propext |
| `C3.branchBill` | theorem | [L33](BranchBill.lean#L33) | Classical.choice, Quot.sound, propext |
| `C3.oddToll` | theorem | [L73](BranchBill.lean#L73) | Classical.choice, Quot.sound, propext |
| `C3.branchLower` | theorem | [L79](BranchBill.lean#L79) | Classical.choice, Quot.sound, propext |

## Disjoint branches and the clipped cost identity

[Portion.lean](Portion.lean) · 8 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.branchUnion` | def | [L14](Portion.lean#L14) | Classical.choice, Quot.sound, propext |
| `C3.removed` | def | [L15](Portion.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.saving` | def | [L16](Portion.lean#L16) | Classical.choice, Quot.sound, propext |
| `C3.branchDisjoint` | theorem | [L18](Portion.lean#L18) | Classical.choice, Quot.sound, propext |
| `C3.singleRemoval` | theorem | [L38](Portion.lean#L38) | Classical.choice, Quot.sound, propext |
| `C3.insideSeparated` | theorem | [L51](Portion.lean#L51) | Classical.choice, Quot.sound, propext |
| `C3.removeBound` | theorem | [L58](Portion.lean#L58) | Classical.choice, Quot.sound, propext |
| `C3.clipIdentity` | theorem | [L89](Portion.lean#L89) | Classical.choice, Quot.sound, propext |

## Clipped matching inequality in Equation 5

[ClippedCount.lean](ClippedCount.lean) · 3 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.netCount` | theorem | [L14](ClippedCount.lean#L14) | Classical.choice, Quot.sound, propext |
| `C3.savedMass` | theorem | [L21](ClippedCount.lean#L21) | Classical.choice, Quot.sound, propext |
| `C3.clippedCount` | theorem | [L65](ClippedCount.lean#L65) | Classical.choice, Quot.sound, propext |

## Maximal disjoint removals and the four boundary directions

[Rims.lean](Rims.lean) · 11 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.Side` | def | [L14](Rims.lean#L14) | Classical.choice, Quot.sound, propext |
| `C3.Rim` | def | [L16](Rims.lean#L16) | Classical.choice, Quot.sound, propext |
| `C3.outermost` | def | [L20](Rims.lean#L20) | Classical.choice, Quot.sound, propext |
| `C3.maximalCover` | theorem | [L22](Rims.lean#L22) | Classical.choice, Quot.sound, propext |
| `C3.maximalVertices` | theorem | [L29](Rims.lean#L29) | Classical.choice, Quot.sound, propext |
| `C3.sideCompare` | theorem | [L36](Rims.lean#L36) | Classical.choice, Quot.sound, propext |
| `C3.maximalApart` | theorem | [L48](Rims.lean#L48) | Classical.choice, Quot.sound, propext |
| `C3.trimRim` | theorem | [L61](Rims.lean#L61) | Classical.choice, Quot.sound, propext |
| `C3.rimCross` | theorem | [L71](Rims.lean#L71) | Classical.choice, Quot.sound, propext |
| `C3.crossingCount` | theorem | [L78](Rims.lean#L78) | Classical.choice, Quot.sound, propext |
| `C3.fourBounds` | theorem | [L83](Rims.lean#L83) | Classical.choice, Quot.sound, propext |

## Label bound for an interval of deep shores

[Intervals.lean](Intervals.lean) · 6 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.Landscape` | def | [L15](Intervals.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.between` | def | [L22](Intervals.lean#L22) | Classical.choice, Quot.sound, propext |
| `C3.deepInfo` | theorem | [L24](Intervals.lean#L24) | Classical.choice, Quot.sound, propext |
| `C3.orderedDeep` | theorem | [L40](Intervals.lean#L40) | Classical.choice, Quot.sound, propext |
| `C3.labelEstimate` | theorem | [L48](Intervals.lean#L48) | Classical.choice, Quot.sound, propext |
| `C3.intervalBounded` | theorem | [L69](Intervals.lean#L69) | Classical.choice, Quot.sound, propext |

## Deep mass between the two extremes of a routed edge

[DeepSpan.lean](DeepSpan.lean) · 1 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.deepSpan` | theorem | [L11](DeepSpan.lean#L11) | Classical.choice, Quot.sound, propext |

## Bounding mass on both sides of a deep shore

[Windows.lean](Windows.lean) · 3 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.leftWindow` | theorem | [L11](Windows.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.rightWindow` | theorem | [L50](Windows.lean#L50) | Classical.choice, Quot.sound, propext |
| `C3.massWindow` | theorem | [L89](Windows.lean#L89) | Classical.choice, Quot.sound, propext |

## Unconditional chain, allowed cutwidth and elementary test

[GeneralChain.lean](GeneralChain.lean) · 7 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.deepGuard` | theorem | [L13](GeneralChain.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.deepChain` | theorem | [L43](GeneralChain.lean#L43) | Classical.choice, Quot.sound, propext |
| `C3.positiveSupport` | theorem | [L59](GeneralChain.lean#L59) | Classical.choice, Quot.sound, propext |
| `C3.splitFreeGeneral` | theorem | [L80](GeneralChain.lean#L80) | Classical.choice, Quot.sound, propext |
| `C3.boundedChain` | theorem | [L96](GeneralChain.lean#L96) | Classical.choice, Quot.sound, propext |
| `C3.cutwidthGeneral` | theorem | [L101](GeneralChain.lean#L101) | Classical.choice, Quot.sound, propext |
| `C3.elementaryTestGeneral` | theorem | [L106](GeneralChain.lean#L106) | Classical.choice, Quot.sound, propext |

## Independent component optima and the bounded paid remainder

[SimultaneousCaps.lean](SimultaneousCaps.lean) · 10 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.ordinary` | def | [L13](SimultaneousCaps.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.componentCap` | def | [L14](SimultaneousCaps.lean#L14) | Classical.choice, Quot.sound, propext |
| `C3.attainOverlap` | theorem | [L16](SimultaneousCaps.lean#L16) | Classical.choice, Quot.sound, propext |
| `C3.ordinaryApart` | theorem | [L23](SimultaneousCaps.lean#L23) | Classical.choice, Quot.sound, propext |
| `C3.coattain` | theorem | [L27](SimultaneousCaps.lean#L27) | Classical.choice, Quot.sound, propext |
| `C3.totalCaps` | theorem | [L59](SimultaneousCaps.lean#L59) | Classical.choice, Quot.sound, propext |
| `C3.capScore` | theorem | [L83](SimultaneousCaps.lean#L83) | Classical.choice, Quot.sound, propext |
| `C3.capPositive` | theorem | [L90](SimultaneousCaps.lean#L90) | Classical.choice, Quot.sound, propext |
| `C3.fixedPaid` | def | [L98](SimultaneousCaps.lean#L98) | Classical.choice, Quot.sound, propext |
| `C3.paidCount` | theorem | [L101](SimultaneousCaps.lean#L101) | Classical.choice, Quot.sound, propext |

## Projection allowing paid edges in other components

[FullProjection.lean](FullProjection.lean) · 8 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.FullPattern` | def | [L13](FullProjection.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.fullPair` | theorem | [L16](FullProjection.lean#L16) | Classical.choice, Quot.sound, propext |
| `C3.FullSelection` | def | [L29](FullProjection.lean#L29) | Classical.choice, Quot.sound, propext |
| `C3.fullPocketEdge` | theorem | [L33](FullProjection.lean#L33) | Classical.choice, Quot.sound, propext |
| `C3.fullPortPattern` | theorem | [L48](FullProjection.lean#L48) | Classical.choice, Quot.sound, propext |
| `C3.fullPortDisjoint` | theorem | [L78](FullProjection.lean#L78) | Classical.choice, Quot.sound, propext |
| `C3.fullPortCover` | theorem | [L92](FullProjection.lean#L92) | Classical.choice, Quot.sound, propext |
| `C3.projectFull` | theorem | [L126](FullProjection.lean#L126) | Classical.choice, Quot.sound, propext |

## Partition by exclusive pocket membership

[Cells.lean](Cells.lean) · 16 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.Tracks` | def | [L12](Cells.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.tracksPM` | theorem | [L15](Cells.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.twoEndpoints` | theorem | [L22](Cells.lean#L22) | Classical.choice, Quot.sound, propext |
| `C3.trackOutside` | theorem | [L26](Cells.lean#L26) | Classical.choice, Quot.sound, propext |
| `C3.cell` | def | [L34](Cells.lean#L34) | Classical.choice, Quot.sound, propext |
| `C3.cellApart` | theorem | [L37](Cells.lean#L37) | Classical.choice, Quot.sound, propext |
| `C3.cellTracks` | theorem | [L41](Cells.lean#L41) | Classical.choice, Quot.sound, propext |
| `C3.tailTracks` | theorem | [L48](Cells.lean#L48) | Classical.choice, Quot.sound, propext |
| `C3.foot` | def | [L56](Cells.lean#L56) | Classical.choice, Quot.sound, propext |
| `C3.loss` | def | [L58](Cells.lean#L58) | Classical.choice, Quot.sound, propext |
| `C3.lossPM` | theorem | [L60](Cells.lean#L60) | Classical.choice, Quot.sound, propext |
| `C3.normalTrack` | theorem | [L63](Cells.lean#L63) | Classical.choice, Quot.sound, propext |
| `C3.clearPockets` | def | [L82](Cells.lean#L82) | Classical.choice, Quot.sound, propext |
| `C3.clearProperties` | theorem | [L85](Cells.lean#L85) | Classical.choice, Quot.sound, propext |
| `C3.footEdge` | theorem | [L95](Cells.lean#L95) | Classical.choice, Quot.sound, propext |
| `C3.matchHits` | theorem | [L113](Cells.lean#L113) | Classical.choice, Quot.sound, propext |

## Bounded fixed edges and untouched ordinary contacts

[FixedEdges.lean](FixedEdges.lean) · 9 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.activeFoot` | def | [L12](FixedEdges.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.locked` | def | [L15](FixedEdges.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.lockSub` | theorem | [L18](FixedEdges.lean#L18) | Classical.choice, Quot.sound, propext |
| `C3.footAvoid` | theorem | [L25](FixedEdges.lean#L25) | Classical.choice, Quot.sound, propext |
| `C3.lockAvoid` | theorem | [L34](FixedEdges.lean#L34) | Classical.choice, Quot.sound, propext |
| `C3.restTracks` | theorem | [L44](FixedEdges.lean#L44) | Classical.choice, Quot.sound, propext |
| `C3.normalContact` | theorem | [L50](FixedEdges.lean#L50) | Classical.choice, Quot.sound, propext |
| `C3.fullActive` | theorem | [L75](FixedEdges.lean#L75) | Classical.choice, Quot.sound, propext |
| `C3.footSize` | theorem | [L99](FixedEdges.lean#L99) | Classical.choice, Quot.sound, propext |

## Obligatory reward assignment and injectivity

[GroupRewards.lean](GroupRewards.lean) · 10 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.groupMenu` | def | [L12](GroupRewards.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.obligatory` | def | [L16](GroupRewards.lean#L16) | Classical.choice, Quot.sound, propext |
| `C3.groupPrize` | def | [L19](GroupRewards.lean#L19) | Classical.choice, Quot.sound, propext |
| `C3.available` | def | [L22](GroupRewards.lean#L22) | Classical.choice, Quot.sound, propext |
| `C3.CellTest` | def | [L25](GroupRewards.lean#L25) | Classical.choice, Quot.sound, propext |
| `C3.availableSub` | theorem | [L31](GroupRewards.lean#L31) | Classical.choice, Quot.sound, propext |
| `C3.menuInside` | theorem | [L42](GroupRewards.lean#L42) | Classical.choice, Quot.sound, propext |
| `C3.availablePart` | theorem | [L46](GroupRewards.lean#L46) | Classical.choice, Quot.sound, propext |
| `C3.replaced` | def | [L60](GroupRewards.lean#L60) | Classical.choice, Quot.sound, propext |
| `C3.groupAllocation` | theorem | [L63](GroupRewards.lean#L63) | Classical.choice, Quot.sound, propext |

## Joint group realization and local soundness

[GroupLifting.lean](GroupLifting.lean) · 2 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.mergeGroups` | theorem | [L12](GroupLifting.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.cellSound` | theorem | [L65](GroupLifting.lean#L65) | Classical.choice, Quot.sound, propext |

## Free matchings on entire residual pocket groups

[ZoneGroups.lean](ZoneGroups.lean) · 9 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.rest` | def | [L12](ZoneGroups.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.zone` | def | [L13](ZoneGroups.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.coreZone` | theorem | [L16](ZoneGroups.lean#L16) | Classical.choice, Quot.sound, propext |
| `C3.footSub` | theorem | [L21](ZoneGroups.lean#L21) | Classical.choice, Quot.sound, propext |
| `C3.zoneSub` | theorem | [L28](ZoneGroups.lean#L28) | Classical.choice, Quot.sound, propext |
| `C3.zoneTracks` | theorem | [L31](ZoneGroups.lean#L31) | Classical.choice, Quot.sound, propext |
| `C3.zoneEdge` | theorem | [L34](ZoneGroups.lean#L34) | Classical.choice, Quot.sound, propext |
| `C3.remainingPaid` | theorem | [L42](ZoneGroups.lean#L42) | Classical.choice, Quot.sound, propext |
| `C3.zoneGroup` | theorem | [L48](ZoneGroups.lean#L48) | Classical.choice, Quot.sound, propext |

## Realizing all mandatory rewards from a witness

[CellCompleteness.lean](CellCompleteness.lean) · 1 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.cellComplete` | theorem | [L12](CellCompleteness.lean#L12) | Classical.choice, Quot.sound, propext |

## Simultaneous global decision on a graph of capped deficiency

[BoundedSearch.lean](BoundedSearch.lean) · 7 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.fixedLimit` | def | [L12](BoundedSearch.lean#L12) | None |
| `C3.rooted` | def | [L14](BoundedSearch.lean#L14) | Classical.choice, Quot.sound, propext |
| `C3.rootedExterior` | theorem | [L17](BoundedSearch.lean#L17) | Classical.choice, Quot.sound, propext |
| `C3.footprints` | def | [L24](BoundedSearch.lean#L24) | Classical.choice, Quot.sound, propext |
| `C3.BoundedSearch` | def | [L27](BoundedSearch.lean#L27) | Classical.choice, Quot.sound, propext |
| `C3.searchSound` | theorem | [L38](BoundedSearch.lean#L38) | Classical.choice, Quot.sound, propext |
| `C3.searchComplete` | theorem | [L66](BoundedSearch.lean#L66) | Classical.choice, Quot.sound, propext |

## Strict drop and budget equivalences for all finite simple graphs

[GlobalDecision.lean](GlobalDecision.lean) · 7 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.deficitLimit` | def | [L10](GlobalDecision.lean#L10) | propext |
| `C3.cappedSearch` | theorem | [L12](GlobalDecision.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.smallCap` | theorem | [L24](GlobalDecision.lean#L24) | Classical.choice, Quot.sound, propext |
| `C3.budgetTest` | def | [L43](GlobalDecision.lean#L43) | Classical.choice, Quot.sound, propext |
| `C3.decideBudget` | theorem | [L52](GlobalDecision.lean#L52) | Classical.choice, Quot.sound, propext |
| `C3.dropTest` | def | [L75](GlobalDecision.lean#L75) | Classical.choice, Quot.sound, propext |
| `C3.betaViaBoundedGeneral` | theorem | [L78](GlobalDecision.lean#L78) | Classical.choice, Quot.sound, propext |

## The strip and its ordered positive and negative vertices

[StripGraph.lean](StripGraph.lean) · 29 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.ThreeConnected` | def | [L10](StripGraph.lean#L10) | Classical.choice, Quot.sound, propext |
| `C3.Brick` | def | [L13](StripGraph.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.Rail` | def | [L16](StripGraph.lean#L16) | None |
| `C3.posV` | def | [L17](StripGraph.lean#L17) | None |
| `C3.negV` | def | [L18](StripGraph.lean#L18) | None |
| `C3.posInj` | theorem | [L20](StripGraph.lean#L20) | None |
| `C3.negInj` | theorem | [L21](StripGraph.lean#L21) | None |
| `C3.posEq` | theorem | [L24](StripGraph.lean#L24) | None |
| `C3.negEq` | theorem | [L26](StripGraph.lean#L26) | None |
| `C3.posNeg` | theorem | [L28](StripGraph.lean#L28) | None |
| `C3.negPos` | theorem | [L30](StripGraph.lean#L30) | None |
| `C3.bands` | def | [L32](StripGraph.lean#L32) | Classical.choice, Quot.sound, propext |
| `C3.stripX` | def | [L33](StripGraph.lean#L33) | Classical.choice, Quot.sound, propext |
| `C3.location` | def | [L34](StripGraph.lean#L34) | None |
| `C3.twiceY` | def | [L35](StripGraph.lean#L35) | None |
| `C3.stripLink` | def | [L37](StripGraph.lean#L37) | None |
| `C3.permitted` | def | [L40](StripGraph.lean#L40) | Classical.choice, Quot.sound, propext |
| `C3.strip` | def | [L42](StripGraph.lean#L42) | Classical.choice, Quot.sound, propext |
| `C3.bandCases` | theorem | [L46](StripGraph.lean#L46) | Classical.choice, Quot.sound, propext |
| `C3.negBand` | theorem | [L50](StripGraph.lean#L50) | Classical.choice, Quot.sound, propext |
| `C3.posBand` | theorem | [L52](StripGraph.lean#L52) | Classical.choice, Quot.sound, propext |
| `C3.bandCard` | theorem | [L54](StripGraph.lean#L54) | Classical.choice, Quot.sound, propext |
| `C3.stripOrder` | theorem | [L64](StripGraph.lean#L64) | Classical.choice, Quot.sound, propext |
| `C3.stripSimple` | theorem | [L65](StripGraph.lean#L65) | Classical.choice, Quot.sound, propext |
| `C3.stripSupport` | theorem | [L67](StripGraph.lean#L67) | Classical.choice, Quot.sound, propext |
| `C3.stripAdj` | theorem | [L72](StripGraph.lean#L72) | Classical.choice, Quot.sound, propext |
| `C3.bandNP` | theorem | [L79](StripGraph.lean#L79) | Classical.choice, Quot.sound, propext |
| `C3.bandPP` | theorem | [L85](StripGraph.lean#L85) | Classical.choice, Quot.sound, propext |
| `C3.bandNeighbors` | theorem | [L91](StripGraph.lean#L91) | Classical.choice, Quot.sound, propext |

## Connectivity and two-deletion matchings in the strip

[StripBrick.lean](StripBrick.lean) · 9 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.tripleSurvivor` | theorem | [L11](StripBrick.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.stripThree` | theorem | [L20](StripBrick.lean#L20) | Classical.choice, Quot.sound, propext |
| `C3.railPairs` | def | [L51](StripBrick.lean#L51) | Classical.choice, Quot.sound, propext |
| `C3.railMatching` | theorem | [L54](StripBrick.lean#L54) | Classical.choice, Quot.sound, propext |
| `C3.bypass` | def | [L78](StripBrick.lean#L78) | None |
| `C3.stripDeletePos` | theorem | [L80](StripBrick.lean#L80) | Classical.choice, Quot.sound, propext |
| `C3.substituteDeletion` | theorem | [L112](StripBrick.lean#L112) | Classical.choice, Quot.sound, propext |
| `C3.stripBicritical` | theorem | [L129](StripBrick.lean#L129) | Classical.choice, Quot.sound, propext |
| `C3.stripBrick` | theorem | [L148](StripBrick.lean#L148) | Classical.choice, Quot.sound, propext |

## Explicit near and attaining perfect matchings

[StripMatchings.lean](StripMatchings.lean) · 6 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.stripW` | def | [L11](StripMatchings.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.stripNear` | theorem | [L15](StripMatchings.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.frontShift` | def | [L46](StripMatchings.lean#L46) | Classical.choice, Quot.sound, propext |
| `C3.stripF` | def | [L47](StripMatchings.lean#L47) | Classical.choice, Quot.sound, propext |
| `C3.stripFull` | theorem | [L50](StripMatchings.lean#L50) | Classical.choice, Quot.sound, propext |
| `C3.stripAttains` | theorem | [L92](StripMatchings.lean#L92) | Classical.choice, Quot.sound, propext |

## Unit gap masses and feasibility of the rational strip dual

[StripDual.lean](StripDual.lean) · 9 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.gap` | def | [L11](StripDual.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.gaps` | def | [L12](StripDual.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.stripPot` | def | [L13](StripDual.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.gapCard` | theorem | [L15](StripDual.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.gapInj` | theorem | [L25](StripDual.lean#L25) | Classical.choice, Quot.sound, propext |
| `C3.gapLocation` | theorem | [L31](StripDual.lean#L31) | Classical.choice, Quot.sound, propext |
| `C3.stripLoad` | theorem | [L39](StripDual.lean#L39) | Classical.choice, Quot.sound, propext |
| `C3.selectedWeight` | theorem | [L54](StripDual.lean#L54) | Classical.choice, Quot.sound, propext |
| `C3.stripDual` | theorem | [L76](StripDual.lean#L76) | Classical.choice, Quot.sound, propext |

## Exact score two by duality and attainment

[StripValue.lean](StripValue.lean) · 2 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.stripValue` | theorem | [L10](StripValue.lean#L10) | Classical.choice, Quot.sound, propext |
| `C3.stripScore` | theorem | [L36](StripValue.lean#L36) | Classical.choice, Quot.sound, propext |

## Tight cut constraints on consecutive windows

[StripWindows.lean](StripWindows.lean) · 7 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.extendPairs` | theorem | [L11](StripWindows.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.stepPM` | theorem | [L48](StripWindows.lean#L48) | Classical.choice, Quot.sound, propext |
| `C3.bridgePM` | theorem | [L59](StripWindows.lean#L59) | Classical.choice, Quot.sound, propext |
| `C3.sameSide` | theorem | [L78](StripWindows.lean#L78) | Classical.choice, Quot.sound, propext |
| `C3.agrees` | def | [L92](StripWindows.lean#L92) | Classical.choice, Quot.sound, propext |
| `C3.majorityWindow` | theorem | [L94](StripWindows.lean#L94) | Classical.choice, Quot.sound, propext |
| `C3.bridgeSide` | theorem | [L112](StripWindows.lean#L112) | Classical.choice, Quot.sound, propext |

## No nontrivial tight cut and exclusion of score one

[StripOptimal.lean](StripOptimal.lean) · 5 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.sparseTriple` | def | [L11](StripOptimal.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.sparseSide` | theorem | [L15](StripOptimal.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.sparseBound` | theorem | [L28](StripOptimal.lean#L28) | Classical.choice, Quot.sound, propext |
| `C3.stripNoSplit` | theorem | [L50](StripOptimal.lean#L50) | Classical.choice, Quot.sound, propext |
| `C3.stripNoOne` | theorem | [L75](StripOptimal.lean#L75) | Classical.choice, Quot.sound, propext |

## Strict drop at radius three and short matching replacements

[ShortChanges.lean](ShortChanges.lean) · 7 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.Resistant` | def | [L10](ShortChanges.lean#L10) | Classical.choice, Quot.sound, propext |
| `C3.perfectNumber` | theorem | [L13](ShortChanges.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.dropThree` | theorem | [L21](ShortChanges.lean#L21) | Classical.choice, Quot.sound, propext |
| `C3.noPatch` | theorem | [L51](ShortChanges.lean#L51) | Classical.choice, Quot.sound, propext |
| `C3.edgeDist` | theorem | [L74](ShortChanges.lean#L74) | Classical.choice, Quot.sound, propext |
| `C3.noFirst` | theorem | [L77](ShortChanges.lean#L77) | Classical.choice, Quot.sound, propext |
| `C3.noSecond` | theorem | [L84](ShortChanges.lean#L84) | Classical.choice, Quot.sound, propext |

## Two displaced pairs and injectivity of partners

[ThreeChanges.lean](ThreeChanges.lean) · 7 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.pairDistinct` | theorem | [L10](ThreeChanges.lean#L10) | Classical.choice, Quot.sound, propext |
| `C3.patchThree` | theorem | [L15](ThreeChanges.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.pmReverse` | theorem | [L43](ThreeChanges.lean#L43) | Classical.choice, Quot.sound, propext |
| `C3.mateExists` | theorem | [L46](ThreeChanges.lean#L46) | Classical.choice, Quot.sound, propext |
| `C3.mateSym` | theorem | [L54](ThreeChanges.lean#L54) | Classical.choice, Quot.sound, propext |
| `C3.mateEq` | theorem | [L56](ThreeChanges.lean#L56) | Classical.choice, Quot.sound, propext |
| `C3.mateMany` | theorem | [L61](ThreeChanges.lean#L61) | Classical.choice, Quot.sound, propext |

## Padded matrix, ordinary edges and two extra edges

[BicliqueGraph.lean](BicliqueGraph.lean) · 30 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.dim` | def | [L11](BicliqueGraph.lean#L11) | None |
| `C3.ord` | def | [L12](BicliqueGraph.lean#L12) | None |
| `C3.redN` | def | [L13](BicliqueGraph.lean#L13) | None |
| `C3.lows` | def | [L14](BicliqueGraph.lean#L14) | Classical.choice, Quot.sound, propext |
| `C3.highs` | def | [L15](BicliqueGraph.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.chosen` | def | [L16](BicliqueGraph.lean#L16) | Classical.choice, Quot.sound, propext |
| `C3.redX` | def | [L17](BicliqueGraph.lean#L17) | Classical.choice, Quot.sound, propext |
| `C3.entry` | def | [L19](BicliqueGraph.lean#L19) | None |
| `C3.HasAllOnesSquare` | def | [L22](BicliqueGraph.lean#L22) | Classical.choice, Quot.sound, propext |
| `C3.rectangle` | def | [L26](BicliqueGraph.lean#L26) | Classical.choice, Quot.sound, propext |
| `C3.linkRC` | def | [L30](BicliqueGraph.lean#L30) | Classical.choice, Quot.sound, propext |
| `C3.bonus` | def | [L34](BicliqueGraph.lean#L34) | Classical.choice, Quot.sound, propext |
| `C3.redEdge` | def | [L35](BicliqueGraph.lean#L35) | Classical.choice, Quot.sound, propext |
| `C3.brickReduction` | def | [L38](BicliqueGraph.lean#L38) | Classical.choice, Quot.sound, propext |
| `C3.redSimple` | theorem | [L41](BicliqueGraph.lean#L41) | Classical.choice, Quot.sound, propext |
| `C3.redSupport` | theorem | [L44](BicliqueGraph.lean#L44) | Classical.choice, Quot.sound, propext |
| `C3.redCases` | theorem | [L49](BicliqueGraph.lean#L49) | Classical.choice, Quot.sound, propext |
| `C3.rowMem` | theorem | [L54](BicliqueGraph.lean#L54) | Classical.choice, Quot.sound, propext |
| `C3.colMem` | theorem | [L56](BicliqueGraph.lean#L56) | Classical.choice, Quot.sound, propext |
| `C3.redOrder` | theorem | [L58](BicliqueGraph.lean#L58) | Classical.choice, Quot.sound, propext |
| `C3.chosenHigh` | theorem | [L67](BicliqueGraph.lean#L67) | Classical.choice, Quot.sound, propext |
| `C3.chosenSize` | theorem | [L72](BicliqueGraph.lean#L72) | Classical.choice, Quot.sound, propext |
| `C3.highSize` | theorem | [L76](BicliqueGraph.lean#L76) | Classical.choice, Quot.sound, propext |
| `C3.highRange` | theorem | [L81](BicliqueGraph.lean#L81) | Classical.choice, Quot.sound, propext |
| `C3.redCross` | theorem | [L84](BicliqueGraph.lean#L84) | Classical.choice, Quot.sound, propext |
| `C3.crossOnly` | theorem | [L94](BicliqueGraph.lean#L94) | Classical.choice, Quot.sound, propext |
| `C3.highRow` | theorem | [L107](BicliqueGraph.lean#L107) | Classical.choice, Quot.sound, propext |
| `C3.highCol` | theorem | [L111](BicliqueGraph.lean#L111) | Classical.choice, Quot.sound, propext |
| `C3.allRows` | theorem | [L115](BicliqueGraph.lean#L115) | Classical.choice, Quot.sound, propext |
| `C3.allCols` | theorem | [L121](BicliqueGraph.lean#L121) | Classical.choice, Quot.sound, propext |

## Padding equivalence, ordinary completion and connectivity

[OrdinaryGrid.lean](OrdinaryGrid.lean) · 6 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.paddedSquare` | theorem | [L11](OrdinaryGrid.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.grid` | def | [L45](OrdinaryGrid.lean#L45) | Classical.choice, Quot.sound, propext |
| `C3.gridDelete` | theorem | [L47](OrdinaryGrid.lean#L47) | Classical.choice, Quot.sound, propext |
| `C3.ordinaryFill` | theorem | [L57](OrdinaryGrid.lean#L57) | Classical.choice, Quot.sound, propext |
| `C3.chooseSurvivor` | theorem | [L102](OrdinaryGrid.lean#L102) | Classical.choice, Quot.sound, propext |
| `C3.redThree` | theorem | [L110](OrdinaryGrid.lean#L110) | Classical.choice, Quot.sound, propext |

## Balanced deletions and bicriticality of the enlarged graph

[ReductionBrick.lean](ReductionBrick.lean) · 10 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.gridAdd` | theorem | [L11](ReductionBrick.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.availableChosen` | theorem | [L18](ReductionBrick.lean#L18) | Classical.choice, Quot.sound, propext |
| `C3.removeExtra` | theorem | [L26](ReductionBrick.lean#L26) | Classical.choice, Quot.sound, propext |
| `C3.balancedFill` | theorem | [L31](ReductionBrick.lean#L31) | Classical.choice, Quot.sound, propext |
| `C3.bonusIndex` | theorem | [L75](ReductionBrick.lean#L75) | Classical.choice, Quot.sound, propext |
| `C3.redBonus` | theorem | [L78](ReductionBrick.lean#L78) | Classical.choice, Quot.sound, propext |
| `C3.gridTwo` | theorem | [L90](ReductionBrick.lean#L90) | Classical.choice, Quot.sound, propext |
| `C3.redBicritical` | theorem | [L101](ReductionBrick.lean#L101) | Classical.choice, Quot.sound, propext |
| `C3.reductionBrick` | theorem | [L136](ReductionBrick.lean#L136) | Classical.choice, Quot.sound, propext |
| `C3.redNumber` | theorem | [L141](ReductionBrick.lean#L141) | Classical.choice, Quot.sound, propext |

## Free sides and exclusion of both added matching edges

[FreeEnds.lean](FreeEnds.lean) · 8 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.rowSide` | def | [L11](FreeEnds.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.colSide` | def | [L12](FreeEnds.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.sideBalance` | theorem | [L14](FreeEnds.lean#L14) | Classical.choice, Quot.sound, propext |
| `C3.rowBonusUsed` | theorem | [L40](FreeEnds.lean#L40) | Classical.choice, Quot.sound, propext |
| `C3.colBonusUsed` | theorem | [L51](FreeEnds.lean#L51) | Classical.choice, Quot.sound, propext |
| `C3.excludeSame` | theorem | [L62](FreeEnds.lean#L62) | Classical.choice, Quot.sound, propext |
| `C3.orientHoles` | theorem | [L86](FreeEnds.lean#L86) | Classical.choice, Quot.sound, propext |
| `C3.excludeBonuses` | theorem | [L96](FreeEnds.lean#L96) | Classical.choice, Quot.sound, propext |

## Unrestricted witnesses force the padded missing rectangle

[PartnerSets.lean](PartnerSets.lean) · 6 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.pool` | def | [L11](PartnerSets.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.poolSize` | theorem | [L13](PartnerSets.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.poolRow` | theorem | [L23](PartnerSets.lean#L23) | Classical.choice, Quot.sound, propext |
| `C3.poolCol` | theorem | [L30](PartnerSets.lean#L30) | Classical.choice, Quot.sound, propext |
| `C3.partnerSets` | theorem | [L37](PartnerSets.lean#L37) | Classical.choice, Quot.sound, propext |
| `C3.missingRectangle` | theorem | [L99](PartnerSets.lean#L99) | Classical.choice, Quot.sound, propext |

## Forced middle edge and prescribed bipartite matchings

[MiddlePair.lean](MiddlePair.lean) · 3 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.forcedMiddle` | theorem | [L11](MiddlePair.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.crossFill` | theorem | [L55](MiddlePair.lean#L55) | Classical.choice, Quot.sound, propext |
| `C3.gridJoin` | theorem | [L83](MiddlePair.lean#L83) | Classical.choice, Quot.sound, propext |

## A square gives a resistant matching without fixing opponents

[RectangleMatching.lean](RectangleMatching.lean) · 3 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.squareMatching` | theorem | [L11](RectangleMatching.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.specialMates` | theorem | [L55](RectangleMatching.lean#L55) | Classical.choice, Quot.sound, propext |
| `C3.squareDrop` | theorem | [L84](RectangleMatching.lean#L84) | Classical.choice, Quot.sound, propext |

## Balanced Biclique equivalence on bricks for both decisions

[BrickReduction.lean](BrickReduction.lean) · 3 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.strictDrop` | def | [L11](BrickReduction.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.brickRadiusThree` | theorem | [L13](BrickReduction.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.brickReductionIff` | theorem | [L23](BrickReduction.lean#L23) | Classical.choice, Quot.sound, propext |

## Odd component families obtained from an incompatible pair

[BarrierFamily.lean](BarrierFamily.lean) · 7 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.BarrierFamily` | def | [L12](BarrierFamily.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.oddBudget` | theorem | [L16](BarrierFamily.lean#L16) | Classical.choice, Quot.sound, propext |
| `C3.fullFromNumber` | theorem | [L22](BarrierFamily.lean#L22) | Classical.choice, Quot.sound, propext |
| `C3.blockChange` | theorem | [L27](BarrierFamily.lean#L27) | Classical.choice, Quot.sound, propext |
| `C3.oddClosed` | theorem | [L33](BarrierFamily.lean#L33) | Classical.choice, Quot.sound, propext |
| `C3.familyRest` | theorem | [L36](BarrierFamily.lean#L36) | Classical.choice, Quot.sound, propext |
| `C3.seedFamily` | theorem | [L88](BarrierFamily.lean#L88) | Classical.choice, Quot.sound, propext |

## Minimal balanced families and realization of every contact

[DenseFamily.lean](DenseFamily.lean) · 6 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.DenseFamily` | def | [L11](DenseFamily.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.fewerRows` | theorem | [L14](DenseFamily.lean#L14) | Classical.choice, Quot.sound, propext |
| `C3.familyDense` | theorem | [L25](DenseFamily.lean#L25) | Classical.choice, Quot.sound, propext |
| `C3.denseAssign` | theorem | [L48](DenseFamily.lean#L48) | Classical.choice, Quot.sound, propext |
| `C3.denseSet` | theorem | [L81](DenseFamily.lean#L81) | Classical.choice, Quot.sound, propext |
| `C3.denseContact` | theorem | [L87](DenseFamily.lean#L87) | Classical.choice, Quot.sound, propext |

## A one-sided barrier when a connected cut has no usable edge

[ShoreFamily.lean](ShoreFamily.lean) · 8 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.leavesSet` | theorem | [L11](ShoreFamily.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.tracksOther` | theorem | [L19](ShoreFamily.lean#L19) | Classical.choice, Quot.sound, propext |
| `C3.contactParity` | theorem | [L23](ShoreFamily.lean#L23) | Classical.choice, Quot.sound, propext |
| `C3.hitFromShore` | theorem | [L40](ShoreFamily.lean#L40) | Classical.choice, Quot.sound, propext |
| `C3.touchParity` | theorem | [L50](ShoreFamily.lean#L50) | Classical.choice, Quot.sound, propext |
| `C3.parityClash` | theorem | [L56](ShoreFamily.lean#L56) | Classical.choice, Quot.sound, propext |
| `C3.unsplitRows` | theorem | [L66](ShoreFamily.lean#L66) | Classical.choice, Quot.sound, propext |
| `C3.shoreFamily` | theorem | [L92](ShoreFamily.lean#L92) | Classical.choice, Quot.sound, propext |

## Bicriticality and three-connectivity exclude the restored barrier

[BarrierCrash.lean](BarrierCrash.lean) · 4 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.brickOdd` | theorem | [L11](BarrierCrash.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.blockRestrict` | theorem | [L23](BarrierCrash.lean#L23) | Classical.choice, Quot.sound, propext |
| `C3.barrierCrash` | theorem | [L30](BarrierCrash.lean#L30) | Classical.choice, Quot.sound, propext |
| `C3.noRowStar` | theorem | [L41](BarrierCrash.lean#L41) | Classical.choice, Quot.sound, propext |

## Connectivity and shrinking nontrivial tight shores

[TightShores.lean](TightShores.lean) · 6 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.fullConnect` | theorem | [L12](TightShores.lean#L12) | Classical.choice, Quot.sound, propext |
| `C3.tightSwap` | theorem | [L15](TightShores.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.brickPair` | theorem | [L19](TightShores.lean#L19) | Classical.choice, Quot.sound, propext |
| `C3.tightTrack` | theorem | [L24](TightShores.lean#L24) | Classical.choice, Quot.sound, propext |
| `C3.tightConnected` | theorem | [L36](TightShores.lean#L36) | Classical.choice, Quot.sound, propext |
| `C3.smallTight` | theorem | [L68](TightShores.lean#L68) | Classical.choice, Quot.sound, propext |

## Finding a crossing with connected residual shores

[TightEnds.lean](TightEnds.lean) · 3 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.leafEnd` | theorem | [L11](TightEnds.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.properTight` | def | [L62](TightEnds.lean#L62) | Classical.choice, Quot.sound, propext |
| `C3.goodEnds` | theorem | [L65](TightEnds.lean#L65) | Classical.choice, Quot.sound, propext |

## Restoring two deleted endpoints or a deleted star

[StarShore.lean](StarShore.lean) · 7 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.eraseBarrier` | theorem | [L11](StarShore.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.uniqueEnds` | theorem | [L30](StarShore.lean#L30) | Classical.choice, Quot.sound, propext |
| `C3.cutStar` | def | [L63](StarShore.lean#L63) | Classical.choice, Quot.sound, propext |
| `C3.starKeep` | theorem | [L66](StarShore.lean#L66) | Classical.choice, Quot.sound, propext |
| `C3.starAt` | theorem | [L69](StarShore.lean#L69) | Classical.choice, Quot.sound, propext |
| `C3.starConnected` | theorem | [L72](StarShore.lean#L72) | Classical.choice, Quot.sound, propext |
| `C3.starOther` | theorem | [L78](StarShore.lean#L78) | Classical.choice, Quot.sound, propext |

## Nontrivial tight cuts are impossible in a three-connected bicritical graph

[BrickCuts.lean](BrickCuts.lean) · 3 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.starBad` | theorem | [L11](BrickCuts.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.brickNoTight` | theorem | [L80](BrickCuts.lean#L80) | Classical.choice, Quot.sound, propext |
| `C3.brickNoSplit` | theorem | [L93](BrickCuts.lean#L93) | Classical.choice, Quot.sound, propext |

## Vertex potential bounds and the deficit inequality in Equation 7

[BrickDual.lean](BrickDual.lean) · 6 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.avoidTwo` | theorem | [L11](BrickDual.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.brickLower` | theorem | [L17](BrickDual.lean#L17) | Classical.choice, Quot.sound, propext |
| `C3.brickBounds` | theorem | [L29](BrickDual.lean#L29) | Classical.choice, Quot.sound, propext |
| `C3.heavyShore` | def | [L65](BrickDual.lean#L65) | Classical.choice, Quot.sound, propext |
| `C3.costly` | def | [L68](BrickDual.lean#L68) | Classical.choice, Quot.sound, propext |
| `C3.deficitSum` | theorem | [L71](BrickDual.lean#L71) | Classical.choice, Quot.sound, propext |

## Rational mass and slack charges and fourteen consecutive indices

[GoodRun.lean](GoodRun.lean) · 7 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.slot` | def | [L11](GoodRun.lean#L11) | Quot.sound, propext |
| `C3.slotSize` | theorem | [L13](GoodRun.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.slotNested` | theorem | [L24](GoodRun.lean#L24) | Classical.choice, Quot.sound, propext |
| `C3.goodCount` | theorem | [L42](GoodRun.lean#L42) | Classical.choice, Quot.sound, propext |
| `C3.affected` | def | [L83](GoodRun.lean#L83) | Classical.choice, Quot.sound, propext |
| `C3.firstAffected` | theorem | [L87](GoodRun.lean#L87) | Classical.choice, Quot.sound, propext |
| `C3.fourteen` | theorem | [L110](GoodRun.lean#L110) | Classical.choice, Quot.sound, propext |

## Selected two-vertex layers and absence of a separating mass

[RunLayers.lean](RunLayers.lean) · 6 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.units` | def | [L11](RunLayers.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.RunCuts` | def | [L13](RunLayers.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.extractRun` | theorem | [L18](RunLayers.lean#L18) | Classical.choice, Quot.sound, propext |
| `C3.layerSelected` | theorem | [L45](RunLayers.lean#L45) | Classical.choice, Quot.sound, propext |
| `C3.layerConstant` | theorem | [L65](RunLayers.lean#L65) | Classical.choice, Quot.sound, propext |
| `C3.flatLoad` | theorem | [L96](RunLayers.lean#L96) | Classical.choice, Quot.sound, propext |

## Integer bounds from the rational cut distances

[LayerMetric.lean](LayerMetric.lean) · 5 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.level` | def | [L13](LayerMetric.lean#L13) | Classical.choice, Quot.sound, propext |
| `C3.levelAt` | theorem | [L15](LayerMetric.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.levelEdge` | theorem | [L35](LayerMetric.lean#L35) | Classical.choice, Quot.sound, propext |
| `C3.Regular` | def | [L79](LayerMetric.lean#L79) | Classical.choice, Quot.sound, propext |
| `C3.Geometry` | def | [L86](LayerMetric.lean#L86) | Classical.choice, Quot.sound, propext |

## Thirteen regular layers from an unrestricted score-two witness

[BrickGeometry.lean](BrickGeometry.lean) · 2 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.layerCosts` | theorem | [L11](BrickGeometry.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.brickGeometry` | theorem | [L26](BrickGeometry.lean#L26) | Classical.choice, Quot.sound, propext |

## A low seed and the forced three neighbors

[LayerEdges.lean](LayerEdges.lean) · 7 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.geoLayer` | theorem | [L11](LayerEdges.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.highAt` | theorem | [L14](LayerEdges.lean#L14) | Classical.choice, Quot.sound, propext |
| `C3.lowAt` | theorem | [L18](LayerEdges.lean#L18) | Classical.choice, Quot.sound, propext |
| `C3.geoCost` | theorem | [L22](LayerEdges.lean#L22) | Classical.choice, Quot.sound, propext |
| `C3.gapBypass` | theorem | [L32](LayerEdges.lean#L32) | Classical.choice, Quot.sound, propext |
| `C3.seedLow` | theorem | [L57](LayerEdges.lean#L57) | Classical.choice, Quot.sound, propext |
| `C3.lowContacts` | theorem | [L85](LayerEdges.lean#L85) | Classical.choice, Quot.sound, propext |

## Propagation across five layers and the two length-three jumps

[ForcedLinks.lean](ForcedLinks.lean) · 2 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.propagateLow` | theorem | [L11](ForcedLinks.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.forceSpan` | theorem | [L46](ForcedLinks.lean#L46) | Classical.choice, Quot.sound, propext |

## Explicit disjoint paths and the order 8430 ceiling

[Subdivision.lean](Subdivision.lean) · 7 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `C3.shortPath` | def | [L11](Subdivision.lean#L11) | Classical.choice, Quot.sound, propext |
| `C3.K33Subdivision` | def | [L15](Subdivision.lean#L15) | Classical.choice, Quot.sound, propext |
| `C3.interiorHigh` | def | [L23](Subdivision.lean#L23) | None |
| `C3.centralPaths` | theorem | [L28](Subdivision.lean#L28) | Classical.choice, Quot.sound, propext |
| `C3.geometrySubdivision` | theorem | [L57](Subdivision.lean#L57) | Classical.choice, Quot.sound, propext |
| `C3.brickSubdivision` | theorem | [L94](Subdivision.lean#L94) | Classical.choice, Quot.sound, propext |
| `C3.subdivisionFreeCeiling` | theorem | [L107](Subdivision.lean#L107) | Classical.choice, Quot.sound, propext |
