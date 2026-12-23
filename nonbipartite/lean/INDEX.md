# Blossom declaration index

Lean checked **127 theorems** and **82 other declarations**. The final column lists transitive primitive dependencies.

[Guide](README.md) · [Queries](VerifyBlossom.lean) · [Audit](audit.py) · [Lean output](verification.log)

## Simple paths, reversal and splitting

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.Path` | structure | [SimpleRoutes.lean L17](SimpleRoutes.lean#L17) | None |
| `Blossom.Path.ends` | theorem | [SimpleRoutes.lean L21](SimpleRoutes.lean#L21) | Classical.choice, Quot.sound, propext |
| `Blossom.Path.turn` | theorem | [SimpleRoutes.lean L26](SimpleRoutes.lean#L26) | Classical.choice, Quot.sound, propext |
| `Blossom.Path.cut` | theorem | [SimpleRoutes.lean L34](SimpleRoutes.lean#L34) | Classical.choice, Quot.sound, propext |
| `Blossom.Path.first` | theorem | [SimpleRoutes.lean L44](SimpleRoutes.lean#L44) | propext |
| `Blossom.Path.last` | theorem | [SimpleRoutes.lean L50](SimpleRoutes.lean#L50) | Classical.choice, Quot.sound, propext |

## Matchings, hole exchanges and separation

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.Reln` | abbrev | [BlossomMatching.lean L10](BlossomMatching.lean#L10) | None |
| `Blossom.Valid` | structure | [BlossomMatching.lean L11](BlossomMatching.lean#L11) | None |
| `Blossom.supp` | def | [BlossomMatching.lean L16](BlossomMatching.lean#L16) | None |
| `Blossom.PM` | structure | [BlossomMatching.lean L17](BlossomMatching.lean#L17) | None |
| `Blossom.except` | def | [BlossomMatching.lean L20](BlossomMatching.lean#L20) | None |
| `Blossom.Near` | structure | [BlossomMatching.lean L21](BlossomMatching.lean#L21) | None |
| `Blossom.D` | def | [BlossomMatching.lean L25](BlossomMatching.lean#L25) | None |
| `Blossom.A` | def | [BlossomMatching.lean L26](BlossomMatching.lean#L26) | None |
| `Blossom.core` | def | [BlossomMatching.lean L28](BlossomMatching.lean#L28) | None |
| `Blossom.C` | def | [BlossomMatching.lean L29](BlossomMatching.lean#L29) | None |
| `Blossom.PM.ends` | theorem | [BlossomMatching.lean L33](BlossomMatching.lean#L33) | None |
| `Blossom.Near.free` | theorem | [BlossomMatching.lean L36](BlossomMatching.lean#L36) | None |
| `Blossom.Near.exposed` | theorem | [BlossomMatching.lean L39](BlossomMatching.lean#L39) | None |
| `Blossom.nextCore` | theorem | [BlossomMatching.lean L41](BlossomMatching.lean#L41) | Classical.choice, Quot.sound, propext |
| `Blossom.restrict` | def | [BlossomMatching.lean L48](BlossomMatching.lean#L48) | None |
| `Blossom.join` | def | [BlossomMatching.lean L49](BlossomMatching.lean#L49) | None |
| `Blossom.Valid.restrictTo` | theorem | [BlossomMatching.lean L51](BlossomMatching.lean#L51) | None |
| `Blossom.PM.piece` | theorem | [BlossomMatching.lean L55](BlossomMatching.lean#L55) | None |
| `Blossom.PM.combine` | theorem | [BlossomMatching.lean L64](BlossomMatching.lean#L64) | Classical.choice, Quot.sound, propext |
| `Blossom.slide` | def | [BlossomMatching.lean L78](BlossomMatching.lean#L78) | None |
| `Blossom.Near.move` | theorem | [BlossomMatching.lean L81](BlossomMatching.lean#L81) | Classical.choice, Quot.sound, propext |
| `Blossom.keepEdge` | theorem | [BlossomMatching.lean L116](BlossomMatching.lean#L116) | Classical.choice, Quot.sound, propext |
| `Blossom.separation` | theorem | [BlossomMatching.lean L146](BlossomMatching.lean#L146) | Classical.choice, Quot.sound, propext |
| `Blossom.coreClosed` | theorem | [BlossomMatching.lean L155](BlossomMatching.lean#L155) | Classical.choice, Quot.sound, propext |
| `Blossom.outsidePM` | theorem | [BlossomMatching.lean L160](BlossomMatching.lean#L160) | Classical.choice, Quot.sound, propext |

## Even prefixes, simple paths and exact costs

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.Steps` | inductive | [NoLeak.lean L14](NoLeak.lean#L14) | None |
| `Blossom.Aug` | def | [NoLeak.lean L19](NoLeak.lean#L19) | None |
| `Blossom.Alternates` | inductive | [NoLeak.lean L22](NoLeak.lean#L22) | None |
| `Blossom.Path.tail` | theorem | [NoLeak.lean L26](NoLeak.lean#L26) | propext |
| `Blossom.alternating` | theorem | [NoLeak.lean L30](NoLeak.lean#L30) | Classical.choice, Quot.sound, propext |
| `Blossom.Steps.map` | theorem | [NoLeak.lean L38](NoLeak.lean#L38) | Classical.choice, Quot.sound, propext |
| `Blossom.Layers` | inductive | [NoLeak.lean L49](NoLeak.lean#L49) | None |
| `Blossom.evenPrefixes` | theorem | [NoLeak.lean L55](NoLeak.lean#L55) | Classical.choice, Quot.sound, propext |
| `Blossom.noLeak` | theorem | [NoLeak.lean L71](NoLeak.lean#L71) | Classical.choice, Quot.sound, propext |
| `Blossom.inside` | def | [NoLeak.lean L91](NoLeak.lean#L91) | None |
| `Blossom.chainInside` | theorem | [NoLeak.lean L96](NoLeak.lean#L96) | Classical.choice, Quot.sound, propext |
| `Blossom.pathInside` | theorem | [NoLeak.lean L106](NoLeak.lean#L106) | Classical.choice, Quot.sound, propext |
| `Blossom.liftPath` | theorem | [NoLeak.lean L118](NoLeak.lean#L118) | Classical.choice, Quot.sound, propext |
| `Blossom.samePaths` | theorem | [NoLeak.lean L123](NoLeak.lean#L123) | Classical.choice, Quot.sound, propext |
| `Blossom.Short` | def | [NoLeak.lean L127](NoLeak.lean#L127) | None |
| `Blossom.ell` | def | [NoLeak.lean L130](NoLeak.lean#L130) | Classical.choice, Quot.sound, propext |
| `Blossom.ell_le` | theorem | [NoLeak.lean L133](NoLeak.lean#L133) | Classical.choice, Quot.sound, propext |
| `Blossom.equalCosts` | theorem | [NoLeak.lean L144](NoLeak.lean#L144) | Classical.choice, Quot.sound, propext |
| `Blossom.restriction` | theorem | [NoLeak.lean L151](NoLeak.lean#L151) | Classical.choice, Quot.sound, propext |
| `Blossom.extension` | theorem | [NoLeak.lean L156](NoLeak.lean#L156) | Classical.choice, Quot.sound, propext |
| `Blossom.attainable` | theorem | [NoLeak.lean L175](NoLeak.lean#L175) | Classical.choice, Quot.sound, propext |

## Connected branch sets and the six-set obstruction

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.Branch` | def | [MinorContacts.lean L12](MinorContacts.lean#L12) | None |
| `Blossom.Touch` | def | [MinorContacts.lean L16](MinorContacts.lean#L16) | None |
| `Blossom.Triple` | def | [MinorContacts.lean L18](MinorContacts.lean#L18) | Classical.choice, Quot.sound, propext |
| `Blossom.Across` | def | [MinorContacts.lean L21](MinorContacts.lean#L21) | Classical.choice, Quot.sound, propext |
| `Blossom.Minor33` | def | [MinorContacts.lean L25](MinorContacts.lean#L25) | Classical.choice, Quot.sound, propext |
| `Blossom.singleBranch` | theorem | [MinorContacts.lean L31](MinorContacts.lean#L31) | Quot.sound, propext |
| `Blossom.interior` | def | [MinorContacts.lean L35](MinorContacts.lean#L35) | None |
| `Blossom.chainConst` | theorem | [MinorContacts.lean L37](MinorContacts.lean#L37) | Quot.sound, propext |
| `Blossom.interiorBranch` | theorem | [MinorContacts.lean L50](MinorContacts.lean#L50) | Classical.choice, Quot.sound, propext |
| `Blossom.Route` | structure | [MinorContacts.lean L61](MinorContacts.lean#L61) | None |
| `Blossom.Marked` | def | [MinorContacts.lean L68](MinorContacts.lean#L68) | None |
| `Blossom.Attached` | def | [MinorContacts.lean L71](MinorContacts.lean#L71) | None |
| `Blossom.branches` | theorem | [MinorContacts.lean L73](MinorContacts.lean#L73) | Classical.choice, Quot.sound, propext |
| `Blossom.threePaths` | theorem | [MinorContacts.lean L85](MinorContacts.lean#L85) | Classical.choice, Quot.sound, propext |
| `Blossom.blocker` | theorem | [MinorContacts.lean L99](MinorContacts.lean#L99) | Classical.choice, Quot.sound, propext |
| `Blossom.Route.turn` | theorem | [MinorContacts.lean L121](MinorContacts.lean#L121) | Classical.choice, Quot.sound, propext |
| `Blossom.Route.split` | theorem | [MinorContacts.lean L124](MinorContacts.lean#L124) | Classical.choice, Quot.sound, propext |

## Marked vertices and the contact recurrence

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.F` | def | [PlanarContact.lean L11](PlanarContact.lean#L11) | None |
| `Blossom.F_one` | theorem | [PlanarContact.lean L15](PlanarContact.lean#L15) | Classical.choice, Quot.sound, propext |
| `Blossom.contacts` | def | [PlanarContact.lean L19](PlanarContact.lean#L19) | Classical.choice, Quot.sound, propext |
| `Blossom.contact` | theorem | [PlanarContact.lean L22](PlanarContact.lean#L22) | Classical.choice, Quot.sound, propext |
| `Blossom.turnContact` | theorem | [PlanarContact.lean L25](PlanarContact.lean#L25) | Classical.choice, Quot.sound, propext |
| `Blossom.pairContacts` | def | [PlanarContact.lean L30](PlanarContact.lean#L30) | Classical.choice, Quot.sound, propext |
| `Blossom.pairBound` | theorem | [PlanarContact.lean L33](PlanarContact.lean#L33) | Classical.choice, Quot.sound, propext |
| `Blossom.reduceContact` | theorem | [PlanarContact.lean L48](PlanarContact.lean#L48) | Classical.choice, Quot.sound, propext |
| `Blossom.contactBound` | theorem | [PlanarContact.lean L73](PlanarContact.lean#L73) | Classical.choice, Quot.sound, propext |
| `Blossom.apexContact` | theorem | [PlanarContact.lean L98](PlanarContact.lean#L98) | Classical.choice, Quot.sound, propext |

## Short odd paths, radius and exterior contacts

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.shortCore` | def | [PathCore.lean L14](PathCore.lean#L14) | None |
| `Blossom.ports` | def | [PathCore.lean L17](PathCore.lean#L17) | None |
| `Blossom.wholeRoute` | theorem | [PathCore.lean L20](PathCore.lean#L20) | None |
| `Blossom.Within` | def | [PathCore.lean L25](PathCore.lean#L25) | None |
| `Blossom.shortRadius` | theorem | [PathCore.lean L28](PathCore.lean#L28) | Classical.choice, Quot.sound, propext |
| `Blossom.exteriorBound` | theorem | [PathCore.lean L48](PathCore.lean#L48) | Classical.choice, Quot.sound, propext |
| `Blossom.Steps.even` | theorem | [PathCore.lean L63](PathCore.lean#L63) | Classical.choice, Quot.sound, propext |
| `Blossom.shortPaths` | theorem | [PathCore.lean L68](PathCore.lean#L68) | Classical.choice, Quot.sound, propext |
| `Blossom.shortTest` | theorem | [PathCore.lean L78](PathCore.lean#L78) | Classical.choice, Quot.sound, propext |

## Component partition and exact completion tables

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.Partition` | structure | [Completion.lean L13](Completion.lean#L13) | None |
| `Blossom.piece` | def | [Completion.lean L18](Completion.lean#L18) | None |
| `Blossom.Table` | def | [Completion.lean L21](Completion.lean#L21) | None |
| `Blossom.Allocation` | structure | [Completion.lean L26](Completion.lean#L26) | None |
| `Blossom.slot` | def | [Completion.lean L34](Completion.lean#L34) | None |
| `Blossom.block` | def | [Completion.lean L35](Completion.lean#L35) | None |
| `Blossom.outside` | theorem | [Completion.lean L38](Completion.lean#L38) | None |
| `Blossom.internalBlock` | theorem | [Completion.lean L44](Completion.lean#L44) | Classical.choice, Quot.sound, propext |
| `Blossom.externalBlock` | theorem | [Completion.lean L48](Completion.lean#L48) | Classical.choice, Quot.sound, propext |
| `Blossom.Feasible` | def | [Completion.lean L65](Completion.lean#L65) | None |
| `Blossom.assign` | def | [Completion.lean L69](Completion.lean#L69) | Classical.choice, Quot.sound, propext |
| `Blossom.assignment` | theorem | [Completion.lean L73](Completion.lean#L73) | Classical.choice, Quot.sound, propext |
| `Blossom.project` | theorem | [Completion.lean L79](Completion.lean#L79) | Classical.choice, Quot.sound, propext |
| `Blossom.assemble` | theorem | [Completion.lean L115](Completion.lean#L115) | Classical.choice, Quot.sound, propext |
| `Blossom.prescribed` | theorem | [Completion.lean L150](Completion.lean#L150) | Classical.choice, Quot.sound, propext |
| `Blossom.flat` | def | [Completion.lean L165](Completion.lean#L165) | None |
| `Blossom.classOfVertex` | def | [Completion.lean L168](Completion.lean#L168) | None |
| `Blossom.Index` | abbrev | [Completion.lean L171](Completion.lean#L171) | None |
| `Blossom.components` | def | [Completion.lean L174](Completion.lean#L174) | Classical.choice, Quot.sound, propext |
| `Blossom.componentBranch` | theorem | [Completion.lean L187](Completion.lean#L187) | Classical.choice, Quot.sound, propext |
| `Blossom.boundedTables` | theorem | [Completion.lean L216](Completion.lean#L216) | Classical.choice, Quot.sound, propext |

## Table scopes, running intersection and bag size

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.IncidenceBags` | structure | [Bags.lean L15](Bags.lean#L15) | Quot.sound, propext |
| `Blossom.TableBags` | structure | [Bags.lean L24](Bags.lean#L24) | Classical.choice, Quot.sound, propext |
| `Blossom.replaceNode` | def | [Bags.lean L34](Bags.lean#L34) | Classical.choice, Quot.sound, propext |
| `Blossom.expandBags` | def | [Bags.lean L38](Bags.lean#L38) | Classical.choice, Quot.sound, propext |
| `Blossom.inExpansion` | theorem | [Bags.lean L41](Bags.lean#L41) | Classical.choice, Quot.sound, propext |
| `Blossom.runningIntersection` | theorem | [Bags.lean L53](Bags.lean#L53) | Classical.choice, Quot.sound, propext |
| `Blossom.replaceBags` | theorem | [Bags.lean L70](Bags.lean#L70) | Classical.choice, Quot.sound, propext |
| `Blossom.pathCoreBags` | theorem | [Bags.lean L91](Bags.lean#L91) | Classical.choice, Quot.sound, propext |

## Budgets one to three and localization at a pivot

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.two` | def | [SmallBudgets.lean L12](SmallBudgets.lean#L12) | None |
| `Blossom.conflict` | def | [SmallBudgets.lean L16](SmallBudgets.lean#L16) | None |
| `Blossom.direct` | theorem | [SmallBudgets.lean L19](SmallBudgets.lean#L19) | propext |
| `Blossom.twoSteps` | theorem | [SmallBudgets.lean L22](SmallBudgets.lean#L22) | propext |
| `Blossom.threeSteps` | theorem | [SmallBudgets.lean L29](SmallBudgets.lean#L29) | propext |
| `Blossom.oneTest` | theorem | [SmallBudgets.lean L42](SmallBudgets.lean#L42) | Classical.choice, Quot.sound, propext |
| `Blossom.twoTest` | theorem | [SmallBudgets.lean L53](SmallBudgets.lean#L53) | Classical.choice, Quot.sound, propext |
| `Blossom.rectangle` | theorem | [SmallBudgets.lean L72](SmallBudgets.lean#L72) | Classical.choice, Quot.sound, propext |
| `Blossom.prune` | def | [SmallBudgets.lean L97](SmallBudgets.lean#L97) | None |
| `Blossom.deletion` | theorem | [SmallBudgets.lean L102](SmallBudgets.lean#L102) | Classical.choice, Quot.sound, propext |
| `Blossom.Within.step` | theorem | [SmallBudgets.lean L114](SmallBudgets.lean#L114) | Classical.choice, Quot.sound, propext |
| `Blossom.far` | theorem | [SmallBudgets.lean L132](SmallBudgets.lean#L132) | Classical.choice, Quot.sound, propext |
| `Blossom.pivot` | theorem | [SmallBudgets.lean L141](SmallBudgets.lean#L141) | Classical.choice, Quot.sound, propext |

## Minimum perfect matching weight

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.fresh` | def | [RepairCost.lean L14](RepairCost.lean#L14) | Classical.choice, Quot.sound, propext |
| `Blossom.freshEdge` | theorem | [RepairCost.lean L18](RepairCost.lean#L18) | Classical.choice, Quot.sound, propext |
| `Blossom.slidePrice` | theorem | [RepairCost.lean L21](RepairCost.lean#L21) | Classical.choice, Quot.sound, propext |
| `Blossom.closePair` | theorem | [RepairCost.lean L33](RepairCost.lean#L33) | Classical.choice, Quot.sound, propext |
| `Blossom.flipBound` | theorem | [RepairCost.lean L61](RepairCost.lean#L61) | Classical.choice, Quot.sound, propext |
| `Blossom.commonAvoid` | theorem | [RepairCost.lean L82](RepairCost.lean#L82) | None |
| `Blossom.freshSmaller` | theorem | [RepairCost.lean L91](RepairCost.lean#L91) | Classical.choice, Quot.sound, propext |
| `Blossom.follow` | theorem | [RepairCost.lean L106](RepairCost.lean#L106) | Classical.choice, Quot.sound, propext |
| `Blossom.costIdentity` | theorem | [RepairCost.lean L143](RepairCost.lean#L143) | Classical.choice, Quot.sound, propext |
| `Blossom.minimumCost` | theorem | [RepairCost.lean L154](RepairCost.lean#L154) | Classical.choice, Quot.sound, propext |

## Connectedness, contraction and the torso decomposition

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.branchConnected` | theorem | [Contraction.lean L15](Contraction.lean#L15) | Classical.choice, Quot.sound, propext |
| `Blossom.TreeBags` | structure | [Contraction.lean L39](Contraction.lean#L39) | Classical.choice, Quot.sound, propext |
| `Blossom.active` | def | [Contraction.lean L48](Contraction.lean#L48) | None |
| `Blossom.link` | def | [Contraction.lean L53](Contraction.lean#L53) | None |
| `Blossom.incidence` | def | [Contraction.lean L59](Contraction.lean#L59) | None |
| `Blossom.leftRadius` | theorem | [Contraction.lean L74](Contraction.lean#L74) | Classical.choice, Quot.sound, propext |
| `Blossom.incidenceRadius` | theorem | [Contraction.lean L86](Contraction.lean#L86) | Classical.choice, Quot.sound, propext |
| `Blossom.incidenceBags` | theorem | [Contraction.lean L105](Contraction.lean#L105) | Classical.choice, Quot.sound, propext |
| `Blossom.torso` | def | [Contraction.lean L116](Contraction.lean#L116) | None |
| `Blossom.torsoBags` | theorem | [Contraction.lean L126](Contraction.lean#L126) | Classical.choice, Quot.sound, propext |
| `Blossom.prescribedReduction` | theorem | [Contraction.lean L136](Contraction.lean#L136) | Classical.choice, Quot.sound, propext |

## Lower bounds for false walk decisions

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.WalkAug` | structure | [WalkLimits.lean L12](WalkLimits.lean#L12) | None |
| `Blossom.WalkShort` | def | [WalkLimits.lean L17](WalkLimits.lean#L17) | None |
| `Blossom.Short.walk` | theorem | [WalkLimits.lean L20](WalkLimits.lean#L20) | Classical.choice, Quot.sound, propext |
| `Blossom.shortWalkSimple` | theorem | [WalkLimits.lean L24](WalkLimits.lean#L24) | Classical.choice, Quot.sound, propext |
| `Blossom.walkThroughThree` | theorem | [WalkLimits.lean L41](WalkLimits.lean#L41) | Classical.choice, Quot.sound, propext |
| `Blossom.walkFourCore` | theorem | [WalkLimits.lean L49](WalkLimits.lean#L49) | Classical.choice, Quot.sound, propext |
| `Blossom.walkTransfer` | theorem | [WalkLimits.lean L78](WalkLimits.lean#L78) | Classical.choice, Quot.sound, propext |
| `Blossom.longCore` | theorem | [WalkLimits.lean L95](WalkLimits.lean#L95) | Classical.choice, Quot.sound, propext |
| `Blossom.walkErrorLower` | theorem | [WalkLimits.lean L109](WalkLimits.lean#L109) | Classical.choice, Quot.sound, propext |
| `Blossom.changedPair` | theorem | [WalkLimits.lean L117](WalkLimits.lean#L117) | Classical.choice, Quot.sound, propext |
| `Blossom.switchLower` | theorem | [WalkLimits.lean L140](WalkLimits.lean#L140) | Classical.choice, Quot.sound, propext |

## Certified ten- and sixteen-vertex examples

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.Examples.pairs` | def | [WalkExamples.lean L10](WalkExamples.lean#L10) | None |
| `Blossom.Examples.matching` | theorem | [WalkExamples.lean L12](WalkExamples.lean#L12) | Quot.sound, propext |
| `Blossom.Examples.walks` | def | [WalkExamples.lean L26](WalkExamples.lean#L26) | None |
| `Blossom.Examples.enumerate` | theorem | [WalkExamples.lean L38](WalkExamples.lean#L38) | Classical.choice, Quot.sound, propext |
| `Blossom.Examples.edge10` | def | [WalkExamples.lean L82](WalkExamples.lean#L82) | propext |
| `Blossom.Examples.ten` | def | [WalkExamples.lean L86](WalkExamples.lean#L86) | Classical.choice, Quot.sound, propext |
| `Blossom.Examples.stem` | def | [WalkExamples.lean L91](WalkExamples.lean#L91) | propext |
| `Blossom.Examples.stemNear` | theorem | [WalkExamples.lean L93](WalkExamples.lean#L93) | Classical.choice, Quot.sound, propext |
| `Blossom.Examples.tenWalks` | theorem | [WalkExamples.lean L97](WalkExamples.lean#L97) | propext |
| `Blossom.Examples.certify` | theorem | [WalkExamples.lean L99](WalkExamples.lean#L99) | Classical.choice, Quot.sound, propext |
| `Blossom.Examples.firstError` | theorem | [WalkExamples.lean L124](WalkExamples.lean#L124) | Classical.choice, Quot.sound, propext |
| `Blossom.Examples.edge16` | def | [WalkExamples.lean L132](WalkExamples.lean#L132) | propext |
| `Blossom.Examples.sixteen` | def | [WalkExamples.lean L137](WalkExamples.lean#L137) | Classical.choice, Quot.sound, propext |
| `Blossom.Examples.cycleA` | def | [WalkExamples.lean L142](WalkExamples.lean#L142) | propext |
| `Blossom.Examples.cycleB` | def | [WalkExamples.lean L145](WalkExamples.lean#L145) | propext |
| `Blossom.Examples.nearA` | theorem | [WalkExamples.lean L148](WalkExamples.lean#L148) | Classical.choice, Quot.sound, propext |
| `Blossom.Examples.nearB` | theorem | [WalkExamples.lean L152](WalkExamples.lean#L152) | Classical.choice, Quot.sound, propext |
| `Blossom.Examples.cycleWalks` | theorem | [WalkExamples.lean L156](WalkExamples.lean#L156) | propext |
| `Blossom.Examples.exposable` | theorem | [WalkExamples.lean L159](WalkExamples.lean#L159) | Classical.choice, Quot.sound, propext |
| `Blossom.Examples.coreBound` | theorem | [WalkExamples.lean L190](WalkExamples.lean#L190) | Classical.choice, Quot.sound, propext |
| `Blossom.Examples.sameCore` | theorem | [WalkExamples.lean L200](WalkExamples.lean#L200) | Classical.choice, Quot.sound, propext |
| `Blossom.Examples.switchExample` | theorem | [WalkExamples.lean L209](WalkExamples.lean#L209) | Classical.choice, Quot.sound, propext |

## One-extendability, order minimality and the eight-vertex graph

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.EveryEdge` | def | [Extendable.lean L11](Extendable.lean#L11) | None |
| `Blossom.edgeBound` | theorem | [Extendable.lean L16](Extendable.lean#L16) | Classical.choice, Quot.sound, propext |
| `Blossom.smallerOrders` | theorem | [Extendable.lean L43](Extendable.lean#L43) | Classical.choice, Quot.sound, propext |
| `Blossom.Examples.first` | def | [Extendable.lean L50](Extendable.lean#L50) | propext |
| `Blossom.Examples.second` | def | [Extendable.lean L51](Extendable.lean#L51) | propext |
| `Blossom.Examples.third` | def | [Extendable.lean L52](Extendable.lean#L52) | propext |
| `Blossom.Examples.holes` | def | [Extendable.lean L53](Extendable.lean#L53) | propext |
| `Blossom.Examples.edge8` | def | [Extendable.lean L55](Extendable.lean#L55) | propext |
| `Blossom.Examples.eight` | def | [Extendable.lean L57](Extendable.lean#L57) | propext |
| `Blossom.Examples.pmEight` | theorem | [Extendable.lean L62](Extendable.lean#L62) | propext |
| `Blossom.Examples.extendEight` | theorem | [Extendable.lean L70](Extendable.lean#L70) | propext |
| `Blossom.Examples.eightConnected` | theorem | [Extendable.lean L78](Extendable.lean#L78) | Classical.choice, Quot.sound, propext |
| `Blossom.Examples.counterexample` | theorem | [Extendable.lean L90](Extendable.lean#L90) | Classical.choice, Quot.sound, propext |

## Extendability counterexamples for every positive parameter

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `Blossom.SizeMatching` | def | [Family.lean L13](Family.lean#L13) | Classical.choice, Quot.sound, propext |
| `Blossom.Extendable` | def | [Family.lean L16](Family.lean#L16) | Classical.choice, Quot.sound, propext |
| `Blossom.ofSubgraph` | theorem | [Family.lean L20](Family.lean#L20) | None |
| `Blossom.pairSets` | theorem | [Family.lean L28](Family.lean#L28) | Classical.choice, Quot.sound, propext |
| `Blossom.family` | def | [Family.lean L36](Family.lean#L36) | Classical.choice, Quot.sound, propext |
| `Blossom.independent` | theorem | [Family.lean L42](Family.lean#L42) | Classical.choice, Quot.sound, propext |
| `Blossom.freeCount` | theorem | [Family.lean L45](Family.lean#L45) | Classical.choice, Quot.sound, propext |
| `Blossom.fill` | theorem | [Family.lean L68](Family.lean#L68) | Classical.choice, Quot.sound, propext |
| `Blossom.allExtend` | theorem | [Family.lean L108](Family.lean#L108) | Classical.choice, Quot.sound, propext |
| `Blossom.familyExtendable` | theorem | [Family.lean L126](Family.lean#L126) | Classical.choice, Quot.sound, propext |
| `Blossom.familyWitness` | theorem | [Family.lean L146](Family.lean#L146) | Classical.choice, Quot.sound, propext |
| `Blossom.allParameters` | theorem | [Family.lean L198](Family.lean#L198) | Classical.choice, Quot.sound, propext |
