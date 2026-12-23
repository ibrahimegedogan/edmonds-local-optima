# Section 7 declaration index

[Proof guide](README.md) · [Lean queries](src/VerifySection7.lean) · [Audit](audit.log) · [Lean output](verification.log)

## Split vertices, terminals and the necessary count

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.Grid.Site` | inductive | [SplitGrid L14](src/SplitGrid.lean#L14) | None |
| `Blossom.Grid.tip` | def | [SplitGrid L23](src/SplitGrid.lean#L23) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.K` | def | [SplitGrid L26](src/SplitGrid.lean#L26) | None |
| `Blossom.Grid.pins` | def | [SplitGrid L28](src/SplitGrid.lean#L28) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.target` | def | [SplitGrid L30](src/SplitGrid.lean#L30) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.out` | def | [SplitGrid L33](src/SplitGrid.lean#L33) | None |
| `Blossom.Grid.wire` | def | [SplitGrid L38](src/SplitGrid.lean#L38) | Classical.choice, propext |
| `Blossom.Grid.polar` | theorem | [SplitGrid L45](src/SplitGrid.lean#L45) | Classical.choice, propext |
| `Blossom.Grid.network` | def | [SplitGrid L48](src/SplitGrid.lean#L48) | Classical.choice, propext |
| `Blossom.Grid.targetCell` | theorem | [SplitGrid L55](src/SplitGrid.lean#L55) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.targetArm` | theorem | [SplitGrid L58](src/SplitGrid.lean#L58) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.pinCard` | theorem | [SplitGrid L62](src/SplitGrid.lean#L62) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.pinDisjoint` | theorem | [SplitGrid L66](src/SplitGrid.lean#L66) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.orient` | theorem | [SplitGrid L75](src/SplitGrid.lean#L75) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.shoreCount` | theorem | [SplitGrid L101](src/SplitGrid.lean#L101) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.necessary` | theorem | [SplitGrid L121](src/SplitGrid.lean#L121) | Classical.choice, Quot.sound, propext |

## Disjoint routes and a matching for every balanced choice

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.Grid.Routing` | structure | [GridRoutes L12](src/GridRoutes.lean#L12) | None |
| `Blossom.Grid.lane` | def | [GridRoutes L19](src/GridRoutes.lean#L19) | None |
| `Blossom.Grid.track` | def | [GridRoutes L24](src/GridRoutes.lean#L24) | None |
| `Blossom.Grid.level` | def | [GridRoutes L30](src/GridRoutes.lean#L30) | None |
| `Blossom.Grid.separate` | theorem | [GridRoutes L36](src/GridRoutes.lean#L36) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.uniqueLevel` | theorem | [GridRoutes L55](src/GridRoutes.lean#L55) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.neighbor` | theorem | [GridRoutes L76](src/GridRoutes.lean#L76) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.atLevel` | theorem | [GridRoutes L103](src/GridRoutes.lean#L103) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.forward` | theorem | [GridRoutes L119](src/GridRoutes.lean#L119) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.backward` | theorem | [GridRoutes L131](src/GridRoutes.lean#L131) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.flow` | def | [GridRoutes L143](src/GridRoutes.lean#L143) | None |
| `Blossom.Grid.flowRight` | theorem | [GridRoutes L147](src/GridRoutes.lean#L147) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.flowLeft` | theorem | [GridRoutes L156](src/GridRoutes.lean#L156) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.routed` | theorem | [GridRoutes L165](src/GridRoutes.lean#L165) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.signature` | theorem | [GridRoutes L215](src/GridRoutes.lean#L215) | Classical.choice, Quot.sound, propext |

## The ambient graph, perfect matching and Gallai–Edmonds sets

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.Grid.Frame` | inductive | [GridEmbedding L15](src/GridEmbedding.lean#L15) | propext |
| `Blossom.Grid.frameNe` | theorem | [GridEmbedding L22](src/GridEmbedding.lean#L22) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.ambient` | def | [GridEmbedding L25](src/GridEmbedding.lean#L25) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.frameEdge` | theorem | [GridEmbedding L31](src/GridEmbedding.lean#L31) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.mono` | theorem | [GridEmbedding L33](src/GridEmbedding.lean#L33) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.pmMap` | theorem | [GridEmbedding L35](src/GridEmbedding.lean#L35) | None |
| `Blossom.Grid.noFrame` | theorem | [GridEmbedding L39](src/GridEmbedding.lean#L39) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.embeddedSignature` | theorem | [GridEmbedding L52](src/GridEmbedding.lean#L52) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.arms` | def | [GridEmbedding L61](src/GridEmbedding.lean#L61) | None |
| `Blossom.Grid.armsPM` | theorem | [GridEmbedding L63](src/GridEmbedding.lean#L63) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.tailPM` | theorem | [GridEmbedding L87](src/GridEmbedding.lean#L87) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.nearBase` | theorem | [GridEmbedding L96](src/GridEmbedding.lean#L96) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.ambientPM` | theorem | [GridEmbedding L121](src/GridEmbedding.lean#L121) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.baseAdj` | theorem | [GridEmbedding L127](src/GridEmbedding.lean#L127) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.Dbase` | theorem | [GridEmbedding L138](src/GridEmbedding.lean#L138) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.Abase` | theorem | [GridEmbedding L156](src/GridEmbedding.lean#L156) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.Cbase` | theorem | [GridEmbedding L165](src/GridEmbedding.lean#L165) | Classical.choice, Quot.sound, propext |

## Distances, connectedness and the exact boundary

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.Grid.depth` | def | [GridBall L13](src/GridBall.lean#L13) | None |
| `Blossom.Grid.wireDepth` | theorem | [GridBall L18](src/GridBall.lean#L18) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.frameDepth` | theorem | [GridBall L22](src/GridBall.lean#L22) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.edgeDepth` | theorem | [GridBall L26](src/GridBall.lean#L26) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.depthBound` | theorem | [GridBall L33](src/GridBall.lean#L33) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.armPath` | theorem | [GridBall L50](src/GridBall.lean#L50) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.ball` | def | [GridBall L58](src/GridBall.lean#L58) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.armInside` | theorem | [GridBall L60](src/GridBall.lean#L60) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.terminalDistance` | theorem | [GridBall L66](src/GridBall.lean#L66) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.exterior` | theorem | [GridBall L78](src/GridBall.lean#L78) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.gridBranch` | theorem | [GridBall L91](src/GridBall.lean#L91) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.touches` | theorem | [GridBall L126](src/GridBall.lean#L126) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.boundary` | theorem | [GridBall L136](src/GridBall.lean#L136) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.boundarySize` | theorem | [GridBall L162](src/GridBall.lean#L162) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.closedGrid` | theorem | [GridBall L169](src/GridBall.lean#L169) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.actualComponent` | theorem | [GridBall L182](src/GridBall.lean#L182) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.triangle` | theorem | [GridBall L206](src/GridBall.lean#L206) | Classical.choice, Quot.sound, propext |

## Weighted tree centroid and terminal separation

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.Separator.side` | def | [WeightedCentroid L12](src/WeightedCentroid.lean#L12) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.away` | theorem | [WeightedCentroid L14](src/WeightedCentroid.lean#L14) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.crossing` | theorem | [WeightedCentroid L17](src/WeightedCentroid.lean#L17) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.directions` | def | [WeightedCentroid L26](src/WeightedCentroid.lean#L26) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.sameDirection` | theorem | [WeightedCentroid L28](src/WeightedCentroid.lean#L28) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.hasDirection` | theorem | [WeightedCentroid L35](src/WeightedCentroid.lean#L35) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.shorter` | theorem | [WeightedCentroid L45](src/WeightedCentroid.lean#L45) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.centroid` | theorem | [WeightedCentroid L57](src/WeightedCentroid.lean#L57) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.bagSeparator` | theorem | [WeightedCentroid L84](src/WeightedCentroid.lean#L84) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.grouping` | theorem | [WeightedCentroid L116](src/WeightedCentroid.lean#L116) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.splitLabels` | theorem | [WeightedCentroid L145](src/WeightedCentroid.lean#L145) | Classical.choice, Quot.sound, propext |

## Matching components, separator capacity and treewidth

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.Separator.accepts` | def | [MatchingLinks L16](src/MatchingLinks.lean#L16) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.Balanced` | structure | [MatchingLinks L19](src/MatchingLinks.lean#L19) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.overlay` | def | [MatchingLinks L24](src/MatchingLinks.lean#L24) | None |
| `Blossom.Separator.baseMatching` | theorem | [MatchingLinks L29](src/MatchingLinks.lean#L29) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.localBalance` | theorem | [MatchingLinks L34](src/MatchingLinks.lean#L34) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.leaves` | theorem | [MatchingLinks L50](src/MatchingLinks.lean#L50) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.mate` | def | [MatchingLinks L63](src/MatchingLinks.lean#L63) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.paired` | theorem | [MatchingLinks L65](src/MatchingLinks.lean#L65) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.componentEnds` | theorem | [MatchingLinks L72](src/MatchingLinks.lean#L72) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.linked` | theorem | [MatchingLinks L107](src/MatchingLinks.lean#L107) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.capacity` | theorem | [MatchingLinks L132](src/MatchingLinks.lean#L132) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.widthBound` | theorem | [MatchingLinks L157](src/MatchingLinks.lean#L157) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.treewidth` | def | [MatchingLinks L187](src/MatchingLinks.lean#L187) | Classical.choice, Quot.sound, propext |
| `Blossom.Separator.treewidthBound` | theorem | [MatchingLinks L191](src/MatchingLinks.lean#L191) | Classical.choice, Quot.sound, propext |

## The terminal relation and all exact replacements

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.Grid.subsetTest` | theorem | [Mimicking L15](src/Mimicking.lean#L15) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.decode` | theorem | [Mimicking L21](src/Mimicking.lean#L21) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.balancedPins` | theorem | [Mimicking L33](src/Mimicking.lean#L33) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.gridSignature` | theorem | [Mimicking L46](src/Mimicking.lean#L46) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.exteriorSignature` | theorem | [Mimicking L52](src/Mimicking.lean#L52) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.Mimics` | def | [Mimicking L61](src/Mimicking.lean#L61) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.mimickingBound` | theorem | [Mimicking L66](src/Mimicking.lean#L66) | Classical.choice, Quot.sound, propext |

## Accessible requests, grid order and the combined result

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.Grid.Paired` | def | [ArmChoices L13](src/ArmChoices.lean#L13) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.available` | def | [ArmChoices L17](src/ArmChoices.lean#L17) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.sends` | def | [ArmChoices L20](src/ArmChoices.lean#L20) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.send` | def | [ArmChoices L24](src/ArmChoices.lean#L24) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.sendSpec` | theorem | [ArmChoices L28](src/ArmChoices.lean#L28) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.sent` | theorem | [ArmChoices L35](src/ArmChoices.lean#L35) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.received` | theorem | [ArmChoices L48](src/ArmChoices.lean#L48) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.selection` | def | [ArmChoices L62](src/ArmChoices.lean#L62) | Quot.sound, propext |
| `Blossom.Grid.armChoice` | def | [ArmChoices L64](src/ArmChoices.lean#L64) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.reserve` | def | [ArmChoices L67](src/ArmChoices.lean#L67) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.reserved` | theorem | [ArmChoices L69](src/ArmChoices.lean#L69) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.armChoices` | theorem | [ArmChoices L74](src/ArmChoices.lean#L74) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.accessible` | theorem | [ArmChoices L104](src/ArmChoices.lean#L104) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.prefixPairs` | theorem | [ArmChoices L128](src/ArmChoices.lean#L128) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.splitOrder` | theorem | [ArmChoices L148](src/ArmChoices.lean#L148) | Classical.choice, Quot.sound, propext |
| `Blossom.Grid.sectionSeven` | theorem | [ArmChoices L163](src/ArmChoices.lean#L163) | Classical.choice, Quot.sound, propext |
