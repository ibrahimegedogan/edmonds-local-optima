# TopEndGeneral declaration index

Lean checked **486 theorems** and **171 other declarations** in 44 source modules. The final column lists transitive primitive dependencies. The query module adds no declarations.

[Report guide](README.md) · [Queries](VerifyTopEndGeneral.lean) · [Lean output](verification.log) · [Audit](audit.log) · [Kernel replay](replay.log)

## Twin reduction and the exact budget test

[TwinsDeficiency.lean](TwinsDeficiency.lean) · 46 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.good` | def | [L12](TwinsDeficiency.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.zeroRadius` | theorem | [L14](TwinsDeficiency.lean#L14) | Classical.choice, Quot.sound, propext |
| `General.radiusScore` | theorem | [L18](TwinsDeficiency.lean#L18) | Classical.choice, Quot.sound, propext |
| `General.betaTwo` | theorem | [L26](TwinsDeficiency.lean#L26) | Classical.choice, Quot.sound, propext |
| `General.betaTwoDecision` | theorem | [L37](TwinsDeficiency.lean#L37) | Classical.choice, Quot.sound, propext |
| `General.pairScore` | theorem | [L45](TwinsDeficiency.lean#L45) | Classical.choice, Quot.sound, propext |
| `General.nb` | def | [L59](TwinsDeficiency.lean#L59) | Classical.choice, Quot.sound, propext |
| `General.fiber` | def | [L60](TwinsDeficiency.lean#L60) | Classical.choice, Quot.sound, propext |
| `General.adjSym` | theorem | [L62](TwinsDeficiency.lean#L62) | Classical.choice, Quot.sound, propext |
| `General.memNb` | theorem | [L65](TwinsDeficiency.lean#L65) | Classical.choice, Quot.sound, propext |
| `General.memFiber` | theorem | [L69](TwinsDeficiency.lean#L69) | Classical.choice, Quot.sound, propext |
| `General.neighborClass` | theorem | [L71](TwinsDeficiency.lean#L71) | Classical.choice, Quot.sound, propext |
| `General.pairEq` | theorem | [L79](TwinsDeficiency.lean#L79) | Classical.choice, Quot.sound, propext |
| `General.independentIff` | theorem | [L85](TwinsDeficiency.lean#L85) | Classical.choice, Quot.sound, propext |
| `General.fiberIndep` | theorem | [L97](TwinsDeficiency.lean#L97) | Classical.choice, Quot.sound, propext |
| `General.fiberUse` | theorem | [L104](TwinsDeficiency.lean#L104) | Classical.choice, Quot.sound, propext |
| `General.quota` | def | [L128](TwinsDeficiency.lean#L128) | Quot.sound, propext |
| `General.Capped` | def | [L131](TwinsDeficiency.lean#L131) | Classical.choice, Quot.sound, propext |
| `General.capExists` | theorem | [L134](TwinsDeficiency.lean#L134) | Classical.choice, Quot.sound, propext |
| `General.removedQuota` | theorem | [L154](TwinsDeficiency.lean#L154) | Classical.choice, Quot.sound, propext |
| `General.removedIndependent` | theorem | [L165](TwinsDeficiency.lean#L165) | Classical.choice, Quot.sound, propext |
| `General.repOf` | theorem | [L174](TwinsDeficiency.lean#L174) | Classical.choice, Quot.sound, propext |
| `General.capAdj` | theorem | [L182](TwinsDeficiency.lean#L182) | Classical.choice, Quot.sound, propext |
| `General.reducedNb` | theorem | [L190](TwinsDeficiency.lean#L190) | Classical.choice, Quot.sound, propext |
| `General.unchangedClasses` | theorem | [L201](TwinsDeficiency.lean#L201) | Classical.choice, Quot.sound, propext |
| `General.survivingCap` | theorem | [L218](TwinsDeficiency.lean#L218) | Classical.choice, Quot.sound, propext |
| `General.Fits` | def | [L243](TwinsDeficiency.lean#L243) | Classical.choice, Quot.sound, propext |
| `General.fitExtra` | theorem | [L246](TwinsDeficiency.lean#L246) | Classical.choice, Quot.sound, propext |
| `General.packLocal` | theorem | [L257](TwinsDeficiency.lean#L257) | Classical.choice, Quot.sound, propext |
| `General.capNu` | theorem | [L317](TwinsDeficiency.lean#L317) | Classical.choice, Quot.sound, propext |
| `General.capCost` | theorem | [L326](TwinsDeficiency.lean#L326) | Classical.choice, Quot.sound, propext |
| `General.capSpectrum` | theorem | [L356](TwinsDeficiency.lean#L356) | Classical.choice, Quot.sound, propext |
| `General.singleEdge` | theorem | [L369](TwinsDeficiency.lean#L369) | Classical.choice, Quot.sound, propext |
| `General.exposedNo` | theorem | [L375](TwinsDeficiency.lean#L375) | Classical.choice, Quot.sound, propext |
| `General.shortestSpur` | theorem | [L390](TwinsDeficiency.lean#L390) | Classical.choice, Quot.sound, propext |
| `General.tips` | def | [L446](TwinsDeficiency.lean#L446) | Classical.choice, Quot.sound, propext |
| `General.tipBound` | theorem | [L448](TwinsDeficiency.lean#L448) | Classical.choice, Quot.sound, propext |
| `General.exposedSupport` | theorem | [L477](TwinsDeficiency.lean#L477) | Classical.choice, Quot.sound, propext |
| `General.maxSupport` | theorem | [L513](TwinsDeficiency.lean#L513) | Classical.choice, Quot.sound, propext |
| `General.Limited` | def | [L525](TwinsDeficiency.lean#L525) | Classical.choice, Quot.sound, propext |
| `General.typeCount` | theorem | [L528](TwinsDeficiency.lean#L528) | Classical.choice, Quot.sound, propext |
| `General.capacity` | theorem | [L537](TwinsDeficiency.lean#L537) | Classical.choice, Quot.sound, propext |
| `General.supportOf` | theorem | [L554](TwinsDeficiency.lean#L554) | Classical.choice, Quot.sound, propext |
| `General.deficiency` | theorem | [L563](TwinsDeficiency.lean#L563) | Classical.choice, Quot.sound, propext |
| `General.deficiency64` | theorem | [L576](TwinsDeficiency.lean#L576) | Classical.choice, Quot.sound, propext |
| `General.cappedDeficiency` | theorem | [L584](TwinsDeficiency.lean#L584) | Classical.choice, Quot.sound, propext |

## Exposable vertices and decomposition

[GallaiEdmonds.lean](GallaiEdmonds.lean) · 72 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.inside` | def | [L12](GallaiEdmonds.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.PM` | def | [L13](GallaiEdmonds.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.HasPM` | def | [L14](GallaiEdmonds.lean#L14) | Classical.choice, Quot.sound, propext |
| `General.FC` | def | [L15](GallaiEdmonds.lean#L15) | Classical.choice, Quot.sound, propext |
| `General.Ex` | def | [L16](GallaiEdmonds.lean#L16) | Classical.choice, Quot.sound, propext |
| `General.Dset` | def | [L17](GallaiEdmonds.lean#L17) | Classical.choice, Quot.sound, propext |
| `General.around` | def | [L18](GallaiEdmonds.lean#L18) | Classical.choice, Quot.sound, propext |
| `General.Bset` | def | [L19](GallaiEdmonds.lean#L19) | Classical.choice, Quot.sound, propext |
| `General.Cset` | def | [L20](GallaiEdmonds.lean#L20) | Classical.choice, Quot.sound, propext |
| `General.insideIff` | theorem | [L22](GallaiEdmonds.lean#L22) | Classical.choice, Quot.sound, propext |
| `General.adjInside` | theorem | [L30](GallaiEdmonds.lean#L30) | Classical.choice, Quot.sound, propext |
| `General.joinVerts` | theorem | [L34](GallaiEdmonds.lean#L34) | Classical.choice, Quot.sound, propext |
| `General.eraseVertex` | theorem | [L39](GallaiEdmonds.lean#L39) | Classical.choice, Quot.sound, propext |
| `General.plusEdge` | theorem | [L45](GallaiEdmonds.lean#L45) | Classical.choice, Quot.sound, propext |
| `General.exFree` | theorem | [L54](GallaiEdmonds.lean#L54) | Classical.choice, Quot.sound, propext |
| `General.shiftHole` | theorem | [L62](GallaiEdmonds.lean#L62) | Classical.choice, Quot.sound, propext |
| `General.pmMax` | theorem | [L75](GallaiEdmonds.lean#L75) | Classical.choice, Quot.sound, propext |
| `General.fcInternal` | theorem | [L84](GallaiEdmonds.lean#L84) | Classical.choice, Quot.sound, propext |
| `General.exchangeTwo` | theorem | [L109](GallaiEdmonds.lean#L109) | Classical.choice, Quot.sound, propext |
| `General.eraseMatch` | theorem | [L163](GallaiEdmonds.lean#L163) | Classical.choice, Quot.sound, propext |
| `General.essential` | theorem | [L173](GallaiEdmonds.lean#L173) | Classical.choice, Quot.sound, propext |
| `General.exposeBack` | theorem | [L189](GallaiEdmonds.lean#L189) | Classical.choice, Quot.sound, propext |
| `General.deleteBoundary` | theorem | [L200](GallaiEdmonds.lean#L200) | Classical.choice, Quot.sound, propext |
| `General.stripRows` | theorem | [L240](GallaiEdmonds.lean#L240) | Classical.choice, Quot.sound, propext |
| `General.Closed` | def | [L268](GallaiEdmonds.lean#L268) | Classical.choice, Quot.sound, propext |
| `General.Connected` | def | [L271](GallaiEdmonds.lean#L271) | Classical.choice, Quot.sound, propext |
| `General.Block` | def | [L274](GallaiEdmonds.lean#L274) | Classical.choice, Quot.sound, propext |
| `General.blocks` | def | [L276](GallaiEdmonds.lean#L276) | Classical.choice, Quot.sound, propext |
| `General.memBlocks` | theorem | [L278](GallaiEdmonds.lean#L278) | Classical.choice, Quot.sound, propext |
| `General.blockExists` | theorem | [L281](GallaiEdmonds.lean#L281) | Classical.choice, Quot.sound, propext |
| `General.blockEqual` | theorem | [L304](GallaiEdmonds.lean#L304) | Classical.choice, Quot.sound, propext |
| `General.blockUnion` | theorem | [L311](GallaiEdmonds.lean#L311) | Classical.choice, Quot.sound, propext |
| `General.restrictClosed` | theorem | [L316](GallaiEdmonds.lean#L316) | Classical.choice, Quot.sound, propext |
| `General.blockSingle` | theorem | [L338](GallaiEdmonds.lean#L338) | Classical.choice, Quot.sound, propext |
| `General.closedD` | theorem | [L359](GallaiEdmonds.lean#L359) | Classical.choice, Quot.sound, propext |
| `General.closedTrans` | theorem | [L366](GallaiEdmonds.lean#L366) | Classical.choice, Quot.sound, propext |
| `General.closedRest` | theorem | [L369](GallaiEdmonds.lean#L369) | Classical.choice, Quot.sound, propext |
| `General.gallaiFC` | theorem | [L374](GallaiEdmonds.lean#L374) | Classical.choice, Quot.sound, propext |
| `General.gallaiC` | theorem | [L386](GallaiEdmonds.lean#L386) | Classical.choice, Quot.sound, propext |
| `General.oddBlocks` | def | [L399](GallaiEdmonds.lean#L399) | Classical.choice, Quot.sound, propext |
| `General.fcParity` | theorem | [L401](GallaiEdmonds.lean#L401) | Classical.choice, Quot.sound, propext |
| `General.meetsOdd` | theorem | [L407](GallaiEdmonds.lean#L407) | Classical.choice, Quot.sound, propext |
| `General.oddHole` | theorem | [L418](GallaiEdmonds.lean#L418) | Classical.choice, Quot.sound, propext |
| `General.deletedLower` | theorem | [L435](GallaiEdmonds.lean#L435) | Classical.choice, Quot.sound, propext |
| `General.tutteUpper` | theorem | [L462](GallaiEdmonds.lean#L462) | Classical.choice, Quot.sound, propext |
| `General.blocksAtB` | theorem | [L471](GallaiEdmonds.lean#L471) | Classical.choice, Quot.sound, propext |
| `General.Bsub` | theorem | [L478](GallaiEdmonds.lean#L478) | Classical.choice, Quot.sound, propext |
| `General.gallaiCount` | theorem | [L481](GallaiEdmonds.lean#L481) | Classical.choice, Quot.sound, propext |
| `General.tutteBerge` | theorem | [L509](GallaiEdmonds.lean#L509) | Classical.choice, Quot.sound, propext |
| `General.touches` | def | [L524](GallaiEdmonds.lean#L524) | Classical.choice, Quot.sound, propext |
| `General.exposedErase` | theorem | [L527](GallaiEdmonds.lean#L527) | Classical.choice, Quot.sound, propext |
| `General.strictSurplus` | theorem | [L537](GallaiEdmonds.lean#L537) | Classical.choice, Quot.sound, propext |
| `General.Assignment` | def | [L579](GallaiEdmonds.lean#L579) | Classical.choice, Quot.sound, propext |
| `General.rowHall` | theorem | [L582](GallaiEdmonds.lean#L582) | Classical.choice, Quot.sound, propext |
| `General.rowAvoid` | theorem | [L609](GallaiEdmonds.lean#L609) | Classical.choice, Quot.sound, propext |
| `General.rowForce` | theorem | [L628](GallaiEdmonds.lean#L628) | Classical.choice, Quot.sound, propext |
| `General.FreeAt` | def | [L658](GallaiEdmonds.lean#L658) | Classical.choice, Quot.sound, propext |
| `General.freeMono` | theorem | [L661](GallaiEdmonds.lean#L661) | Classical.choice, Quot.sound, propext |
| `General.freeEx` | theorem | [L665](GallaiEdmonds.lean#L665) | Classical.choice, Quot.sound, propext |
| `General.matePair` | theorem | [L669](GallaiEdmonds.lean#L669) | Classical.choice, Quot.sound, propext |
| `General.walkStep` | theorem | [L677](GallaiEdmonds.lean#L677) | Classical.choice, Quot.sound, propext |
| `General.walkBack` | theorem | [L686](GallaiEdmonds.lean#L686) | Classical.choice, Quot.sound, propext |
| `General.walkSwap` | theorem | [L696](GallaiEdmonds.lean#L696) | Classical.choice, Quot.sound, propext |
| `General.reachBoundary` | theorem | [L701](GallaiEdmonds.lean#L701) | Classical.choice, Quot.sound, propext |
| `General.Ready` | def | [L730](GallaiEdmonds.lean#L730) | Classical.choice, Quot.sound, propext |
| `General.Distant` | def | [L733](GallaiEdmonds.lean#L733) | Classical.choice, Quot.sound, propext |
| `General.pairCharge` | theorem | [L736](GallaiEdmonds.lean#L736) | Classical.choice, Quot.sound, propext |
| `General.earGrowth` | theorem | [L760](GallaiEdmonds.lean#L760) | Classical.choice, Quot.sound, propext |
| `General.farSlots` | theorem | [L826](GallaiEdmonds.lean#L826) | Classical.choice, Quot.sound, propext |
| `General.exposureBound` | theorem | [L880](GallaiEdmonds.lean#L880) | Classical.choice, Quot.sound, propext |
| `General.nearMax` | theorem | [L892](GallaiEdmonds.lean#L892) | Classical.choice, Quot.sound, propext |
| `General.exposureLemma` | theorem | [L902](GallaiEdmonds.lean#L902) | Classical.choice, Quot.sound, propext |

## Strict neighborhood surplus and deficient component bounds

[DeficientBound.lean](DeficientBound.lean) · 16 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.nbrs` | def | [L11](DeficientBound.lean#L11) | Classical.choice, Quot.sound, propext |
| `General.inNbrs` | theorem | [L13](DeficientBound.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.nbrsMono` | theorem | [L16](DeficientBound.lean#L16) | Classical.choice, Quot.sound, propext |
| `General.matesCount` | theorem | [L22](DeficientBound.lean#L22) | Classical.choice, Quot.sound, propext |
| `General.fcSurplus` | theorem | [L38](DeficientBound.lean#L38) | Classical.choice, Quot.sound, propext |
| `General.Low` | def | [L59](DeficientBound.lean#L59) | Classical.choice, Quot.sound, propext |
| `General.singleHole` | theorem | [L62](DeficientBound.lean#L62) | Classical.choice, Quot.sound, propext |
| `General.fcDeleteTwo` | theorem | [L70](DeficientBound.lean#L70) | Classical.choice, Quot.sound, propext |
| `General.restorePair` | theorem | [L88](DeficientBound.lean#L88) | Classical.choice, Quot.sound, propext |
| `General.residualD` | theorem | [L112](DeficientBound.lean#L112) | Classical.choice, Quot.sound, propext |
| `General.countBlocks` | theorem | [L133](DeficientBound.lean#L133) | Classical.choice, Quot.sound, propext |
| `General.residualTight` | theorem | [L144](DeficientBound.lean#L144) | Classical.choice, Quot.sound, propext |
| `General.tightCover` | theorem | [L178](DeficientBound.lean#L178) | Classical.choice, Quot.sound, propext |
| `General.threeIndependent` | theorem | [L213](DeficientBound.lean#L213) | Classical.choice, Quot.sound, propext |
| `General.threeHoles` | theorem | [L235](DeficientBound.lean#L235) | Classical.choice, Quot.sound, propext |
| `General.deficientRegionSize` | theorem | [L250](DeficientBound.lean#L250) | Classical.choice, Quot.sound, propext |

## Concrete examples with matching and Hall certificates

[Witnesses.lean](Witnesses.lean) · 32 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.weakHall` | theorem | [L11](Witnesses.lean#L11) | Classical.choice, Quot.sound, propext |
| `General.checkM` | def | [L32](Witnesses.lean#L32) | Classical.choice, Quot.sound, propext |
| `General.readM` | theorem | [L36](Witnesses.lean#L36) | Classical.choice, Quot.sound, propext |
| `General.checkHall` | def | [L41](Witnesses.lean#L41) | Classical.choice, Quot.sound, propext |
| `General.readHall` | theorem | [L44](Witnesses.lean#L44) | Classical.choice, Quot.sound, propext |
| `General.checkPairs` | def | [L50](Witnesses.lean#L50) | Classical.choice, Quot.sound, propext |
| `General.readPairs` | theorem | [L54](Witnesses.lean#L54) | Classical.choice, Quot.sound, propext |
| `General.nine` | def | [L69](Witnesses.lean#L69) | Classical.choice, Quot.sound, propext |
| `General.nineW` | def | [L72](Witnesses.lean#L72) | Classical.choice, Quot.sound, propext |
| `General.nineTests` | def | [L74](Witnesses.lean#L74) | Classical.choice, Quot.sound, propext |
| `General.nodes` | def | [L77](Witnesses.lean#L77) | Classical.choice, Quot.sound, propext |
| `General.nodesEq` | theorem | [L79](Witnesses.lean#L79) | Classical.choice, Quot.sound, propext |
| `General.pmMiss` | theorem | [L83](Witnesses.lean#L83) | Classical.choice, Quot.sound, propext |
| `General.overlapLE` | def | [L89](Witnesses.lean#L89) | Classical.choice, Quot.sound, propext |
| `General.overlapIntro` | theorem | [L91](Witnesses.lean#L91) | Classical.choice, Quot.sound, propext |
| `General.lowBridge` | theorem | [L96](Witnesses.lean#L96) | Classical.choice, Quot.sound, propext |
| `General.lowTest` | theorem | [L102](Witnesses.lean#L102) | Classical.choice, Quot.sound, propext |
| `General.nineScore` | theorem | [L115](Witnesses.lean#L115) | Classical.choice, Quot.sound, propext |
| `General.nineSize` | theorem | [L121](Witnesses.lean#L121) | Classical.choice, Quot.sound, propext |
| `General.ninePM` | def | [L126](Witnesses.lean#L126) | Classical.choice, Quot.sound, propext |
| `General.readFC` | theorem | [L137](Witnesses.lean#L137) | Classical.choice, Quot.sound, propext |
| `General.nineFC` | theorem | [L147](Witnesses.lean#L147) | Classical.choice, Quot.sound, propext |
| `General.ports` | def | [L150](Witnesses.lean#L150) | Classical.choice, Quot.sound, propext |
| `General.portW` | def | [L157](Witnesses.lean#L157) | Classical.choice, Quot.sound, propext |
| `General.portTests` | def | [L158](Witnesses.lean#L158) | Classical.choice, Quot.sound, propext |
| `General.portPairs` | theorem | [L162](Witnesses.lean#L162) | Classical.choice, Quot.sound, propext |
| `General.maxOn` | theorem | [L168](Witnesses.lean#L168) | Classical.choice, Quot.sound, propext |
| `General.portsPM` | def | [L189](Witnesses.lean#L189) | Classical.choice, Quot.sound, propext |
| `General.portMax` | theorem | [L191](Witnesses.lean#L191) | Classical.choice, Quot.sound, propext |
| `General.portGood` | theorem | [L196](Witnesses.lean#L196) | Classical.choice, Quot.sound, propext |
| `General.portContacts` | theorem | [L202](Witnesses.lean#L202) | Classical.choice, Quot.sound, propext |
| `General.portForbidden` | theorem | [L205](Witnesses.lean#L205) | Classical.choice, Quot.sound, propext |

## Deletion classes and saturation of barriers

[Barriers.lean](Barriers.lean) · 19 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.Hgraph` | def | [L11](Barriers.lean#L11) | Classical.choice, Quot.sound, propext |
| `General.Elementary` | def | [L13](Barriers.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.incompatible` | def | [L16](Barriers.lean#L16) | Classical.choice, Quot.sound, propext |
| `General.rows` | def | [L19](Barriers.lean#L19) | Classical.choice, Quot.sound, propext |
| `General.Barrier` | def | [L21](Barriers.lean#L21) | Classical.choice, Quot.sound, propext |
| `General.insideDel` | theorem | [L24](Barriers.lean#L24) | Classical.choice, Quot.sound, propext |
| `General.maxPM` | theorem | [L29](Barriers.lean#L29) | Classical.choice, Quot.sound, propext |
| `General.pmEssential` | theorem | [L35](Barriers.lean#L35) | Classical.choice, Quot.sound, propext |
| `General.dropMate` | theorem | [L40](Barriers.lean#L40) | Classical.choice, Quot.sound, propext |
| `General.bMate` | theorem | [L50](Barriers.lean#L50) | Classical.choice, Quot.sound, propext |
| `General.rowBarrier` | theorem | [L55](Barriers.lean#L55) | Classical.choice, Quot.sound, propext |
| `General.barrierPair` | theorem | [L64](Barriers.lean#L64) | Classical.choice, Quot.sound, propext |
| `General.dIff` | theorem | [L87](Barriers.lean#L87) | Classical.choice, Quot.sound, propext |
| `General.allowedRow` | theorem | [L107](Barriers.lean#L107) | Classical.choice, Quot.sound, propext |
| `General.allowedClosed` | theorem | [L129](Barriers.lean#L129) | Classical.choice, Quot.sound, propext |
| `General.onComponent` | theorem | [L143](Barriers.lean#L143) | Classical.choice, Quot.sound, propext |
| `General.incompatibleTrans` | theorem | [L161](Barriers.lean#L161) | Classical.choice, Quot.sound, propext |
| `General.barrierSaturate` | theorem | [L169](Barriers.lean#L169) | Classical.choice, Quot.sound, propext |
| `General.elementaryColumns` | theorem | [L201](Barriers.lean#L201) | Classical.choice, Quot.sound, propext |

## Rational linear programming and dual matching certificates

[PolytopeDual.lean](PolytopeDual.lean) · 37 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.scalarFM` | theorem | [L19](PolytopeDual.lean#L19) | Classical.choice, Quot.sound, propext |
| `General.lin` | def | [L57](PolytopeDual.lean#L57) | Classical.choice, Quot.sound, propext |
| `General.eliminate` | def | [L59](PolytopeDual.lean#L59) | Classical.choice, Quot.sound, propext |
| `General.linEliminate` | theorem | [L62](PolytopeDual.lean#L62) | Classical.choice, Quot.sound, propext |
| `General.linStep` | theorem | [L66](PolytopeDual.lean#L66) | Classical.choice, Quot.sound, propext |
| `General.linSum` | theorem | [L72](PolytopeDual.lean#L72) | Classical.choice, Quot.sound, propext |
| `General.fmProjection` | theorem | [L80](PolytopeDual.lean#L80) | Classical.choice, Quot.sound, propext |
| `General.rationalFarkas` | theorem | [L140](PolytopeDual.lean#L140) | Classical.choice, Quot.sound, propext |
| `General.feasible` | def | [L152](PolytopeDual.lean#L152) | Classical.choice, Quot.sound, propext |
| `General.valLP` | def | [L155](PolytopeDual.lean#L155) | Classical.choice, Quot.sound, propext |
| `General.weakDuality` | theorem | [L157](PolytopeDual.lean#L157) | Classical.choice, Quot.sound, propext |
| `General.extendRow` | def | [L167](PolytopeDual.lean#L167) | None |
| `General.tailRow` | def | [L168](PolytopeDual.lean#L168) | None |
| `General.linExtend` | theorem | [L170](PolytopeDual.lean#L170) | Classical.choice, Quot.sound, propext |
| `General.linDiv` | theorem | [L176](PolytopeDual.lean#L176) | Classical.choice, Quot.sound, propext |
| `General.rationalDuality` | theorem | [L182](PolytopeDual.lean#L182) | Classical.choice, Quot.sound, propext |
| `General.crosses` | def | [L229](PolytopeDual.lean#L229) | Classical.choice, Quot.sound, propext |
| `General.boundary` | def | [L230](PolytopeDual.lean#L230) | Classical.choice, Quot.sound, propext |
| `General.pairCross` | theorem | [L232](PolytopeDual.lean#L232) | Classical.choice, Quot.sound, propext |
| `General.verticesSum` | theorem | [L245](PolytopeDual.lean#L245) | Classical.choice, Quot.sound, propext |
| `General.shoreCount` | theorem | [L251](PolytopeDual.lean#L251) | Classical.choice, Quot.sound, propext |
| `General.oddBoundary` | theorem | [L270](PolytopeDual.lean#L270) | Classical.choice, Quot.sound, propext |
| `General.Tight` | def | [L276](PolytopeDual.lean#L276) | Classical.choice, Quot.sound, propext |
| `General.Split` | def | [L279](PolytopeDual.lean#L279) | Classical.choice, Quot.sound, propext |
| `General.loadCut` | def | [L283](PolytopeDual.lean#L283) | Classical.choice, Quot.sound, propext |
| `General.slack` | def | [L286](PolytopeDual.lean#L286) | Classical.choice, Quot.sound, propext |
| `General.tau` | def | [L289](PolytopeDual.lean#L289) | Classical.choice, Quot.sound, propext |
| `General.Dual` | def | [L292](PolytopeDual.lean#L292) | Classical.choice, Quot.sound, propext |
| `General.totalLoad` | theorem | [L299](PolytopeDual.lean#L299) | Classical.choice, Quot.sound, propext |
| `General.slackIdentity` | theorem | [L308](PolytopeDual.lean#L308) | Classical.choice, Quot.sound, propext |
| `General.cutCharge` | theorem | [L315](PolytopeDual.lean#L315) | Classical.choice, Quot.sound, propext |
| `General.heavyTight` | theorem | [L329](PolytopeDual.lean#L329) | Classical.choice, Quot.sound, propext |
| `General.optimumCross` | theorem | [L342](PolytopeDual.lean#L342) | Classical.choice, Quot.sound, propext |
| `General.loadTriangle` | theorem | [L354](PolytopeDual.lean#L354) | Classical.choice, Quot.sound, propext |
| `General.deleteMetric` | theorem | [L366](PolytopeDual.lean#L366) | Classical.choice, Quot.sound, propext |
| `General.dualEdge` | theorem | [L393](PolytopeDual.lean#L393) | Classical.choice, Quot.sound, propext |
| `General.twoNeighbors` | theorem | [L399](PolytopeDual.lean#L399) | Classical.choice, Quot.sound, propext |

## Nested zero crossings and slice estimates

[SliceBound.lean](SliceBound.lean) · 15 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.Laminar` | def | [L11](SliceBound.lean#L11) | Classical.choice, Quot.sound, propext |
| `General.Reduced` | def | [L14](SliceBound.lean#L14) | Classical.choice, Quot.sound, propext |
| `General.zeroCuts` | def | [L17](SliceBound.lean#L17) | Classical.choice, Quot.sound, propext |
| `General.Bicritical` | def | [L19](SliceBound.lean#L19) | Classical.choice, Quot.sound, propext |
| `General.splitSeparates` | theorem | [L24](SliceBound.lean#L24) | Classical.choice, Quot.sound, propext |
| `General.zeroChain` | theorem | [L35](SliceBound.lean#L35) | Classical.choice, Quot.sound, propext |
| `General.chainLength` | theorem | [L42](SliceBound.lean#L42) | Classical.choice, Quot.sound, propext |
| `General.noSplitLoad` | theorem | [L70](SliceBound.lean#L70) | Classical.choice, Quot.sound, propext |
| `General.selectedCost` | theorem | [L89](SliceBound.lean#L89) | Classical.choice, Quot.sound, propext |
| `General.ordinarySlice` | theorem | [L109](SliceBound.lean#L109) | Classical.choice, Quot.sound, propext |
| `General.bicriticalPotential` | theorem | [L128](SliceBound.lean#L128) | Classical.choice, Quot.sound, propext |
| `General.bicriticalSlice` | theorem | [L144](SliceBound.lean#L144) | Classical.choice, Quot.sound, propext |
| `General.markerThreeCharge` | theorem | [L154](SliceBound.lean#L154) | Classical.choice, Quot.sound, propext |
| `General.markerTwoCharge` | theorem | [L162](SliceBound.lean#L162) | Classical.choice, Quot.sound, propext |
| `General.markerBounds` | theorem | [L172](SliceBound.lean#L172) | Classical.choice, Quot.sound, propext |

## Tight cuts, perfect matching splicing and state transitions

[TightChain.lean](TightChain.lean) · 22 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.Co` | def | [L11](TightChain.lean#L11) | Classical.choice, Quot.sound, propext |
| `General.ScoreOne` | def | [L13](TightChain.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.tightIff` | theorem | [L16](TightChain.lean#L16) | Classical.choice, Quot.sound, propext |
| `General.complementVerts` | theorem | [L33](TightChain.lean#L33) | Classical.choice, Quot.sound, propext |
| `General.extendPM` | theorem | [L43](TightChain.lean#L43) | Classical.choice, Quot.sound, propext |
| `General.coQuery` | theorem | [L53](TightChain.lean#L53) | Classical.choice, Quot.sound, propext |
| `General.crossOrInside` | theorem | [L59](TightChain.lean#L59) | Classical.choice, Quot.sound, propext |
| `General.crossesOutside` | theorem | [L67](TightChain.lean#L67) | Classical.choice, Quot.sound, propext |
| `General.interiorVerts` | theorem | [L73](TightChain.lean#L73) | Classical.choice, Quot.sound, propext |
| `General.splice` | theorem | [L92](TightChain.lean#L92) | Classical.choice, Quot.sound, propext |
| `General.marks` | def | [L104](TightChain.lean#L104) | Classical.choice, Quot.sound, propext |
| `General.signals` | def | [L107](TightChain.lean#L107) | Classical.choice, Quot.sound, propext |
| `General.transfer` | theorem | [L110](TightChain.lean#L110) | Classical.choice, Quot.sound, propext |
| `General.coSym` | theorem | [L125](TightChain.lean#L125) | Classical.choice, Quot.sound, propext |
| `General.Accept` | def | [L129](TightChain.lean#L129) | Classical.choice, Quot.sound, propext |
| `General.stepIff` | theorem | [L132](TightChain.lean#L132) | Classical.choice, Quot.sound, propext |
| `General.unionMark` | theorem | [L149](TightChain.lean#L149) | Classical.choice, Quot.sound, propext |
| `General.propagate` | theorem | [L154](TightChain.lean#L154) | Classical.choice, Quot.sound, propext |
| `General.finalEmpty` | theorem | [L164](TightChain.lean#L164) | Classical.choice, Quot.sound, propext |
| `General.gain` | def | [L171](TightChain.lean#L171) | Quot.sound, propext |
| `General.retainBest` | theorem | [L173](TightChain.lean#L173) | Classical.choice, Quot.sound, propext |
| `General.interfaceBound` | theorem | [L192](TightChain.lean#L192) | Classical.choice, Quot.sound, propext |

## Forbidden completion and global reduction over allowed components

[PocketsGlobal.lean](PocketsGlobal.lean) · 20 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.available` | def | [L11](PocketsGlobal.lean#L11) | Classical.choice, Quot.sound, propext |
| `General.availableIff` | theorem | [L13](PocketsGlobal.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.disjointEdges` | theorem | [L24](PocketsGlobal.lean#L24) | Classical.choice, Quot.sound, propext |
| `General.Extendible` | def | [L31](PocketsGlobal.lean#L31) | Classical.choice, Quot.sound, propext |
| `General.maxQuery` | theorem | [L34](PocketsGlobal.lean#L34) | Classical.choice, Quot.sound, propext |
| `General.supported` | def | [L53](PocketsGlobal.lean#L53) | Classical.choice, Quot.sound, propext |
| `General.Trial` | def | [L55](PocketsGlobal.lean#L55) | Classical.choice, Quot.sound, propext |
| `General.trialFrom` | theorem | [L60](PocketsGlobal.lean#L60) | Classical.choice, Quot.sound, propext |
| `General.trialTo` | theorem | [L83](PocketsGlobal.lean#L83) | Classical.choice, Quot.sound, propext |
| `General.trials` | theorem | [L98](PocketsGlobal.lean#L98) | Classical.choice, Quot.sound, propext |
| `General.capGood` | theorem | [L101](PocketsGlobal.lean#L101) | Classical.choice, Quot.sound, propext |
| `General.supportedMax` | theorem | [L120](PocketsGlobal.lean#L120) | Classical.choice, Quot.sound, propext |
| `General.closedEdge` | theorem | [L123](PocketsGlobal.lean#L123) | Classical.choice, Quot.sound, propext |
| `General.canJoin` | theorem | [L132](PocketsGlobal.lean#L132) | Classical.choice, Quot.sound, propext |
| `General.productMax` | theorem | [L150](PocketsGlobal.lean#L150) | Classical.choice, Quot.sound, propext |
| `General.trialLocal` | theorem | [L162](PocketsGlobal.lean#L162) | Classical.choice, Quot.sound, propext |
| `General.deficientClosed` | theorem | [L179](PocketsGlobal.lean#L179) | Classical.choice, Quot.sound, propext |
| `General.Regions` | def | [L194](PocketsGlobal.lean#L194) | Classical.choice, Quot.sound, propext |
| `General.localize` | theorem | [L199](PocketsGlobal.lean#L199) | Classical.choice, Quot.sound, propext |
| `General.betaViaRegions` | theorem | [L226](PocketsGlobal.lean#L226) | Classical.choice, Quot.sound, propext |

## High rows and columns via Hall obstructions

[AssignmentCount.lean](AssignmentCount.lean) · 20 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.columns` | def | [L13](AssignmentCount.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.surplus` | def | [L16](AssignmentCount.lean#L16) | Classical.choice, Quot.sound, propext |
| `General.marksRare` | def | [L19](AssignmentCount.lean#L19) | None |
| `General.colMem` | theorem | [L23](AssignmentCount.lean#L23) | Classical.choice, Quot.sound, propext |
| `General.twoForced` | theorem | [L25](AssignmentCount.lean#L25) | Classical.choice, Quot.sound, propext |
| `General.obstruction` | theorem | [L70](AssignmentCount.lean#L70) | Classical.choice, Quot.sound, propext |
| `General.Safe` | def | [L100](AssignmentCount.lean#L100) | Classical.choice, Quot.sound, propext |
| `General.cone` | def | [L103](AssignmentCount.lean#L103) | Classical.choice, Quot.sound, propext |
| `General.coneMem` | theorem | [L106](AssignmentCount.lean#L106) | Classical.choice, Quot.sound, propext |
| `General.safeCone` | theorem | [L109](AssignmentCount.lean#L109) | Classical.choice, Quot.sound, propext |
| `General.coneStart` | theorem | [L121](AssignmentCount.lean#L121) | Classical.choice, Quot.sound, propext |
| `General.noClosed` | theorem | [L126](AssignmentCount.lean#L126) | Classical.choice, Quot.sound, propext |
| `General.noReturn` | theorem | [L134](AssignmentCount.lean#L134) | Classical.choice, Quot.sound, propext |
| `General.markedSeparation` | theorem | [L145](AssignmentCount.lean#L145) | Classical.choice, Quot.sound, propext |
| `General.High` | def | [L207](AssignmentCount.lean#L207) | Classical.choice, Quot.sound, propext |
| `General.assignmentCount` | theorem | [L211](AssignmentCount.lean#L211) | Classical.choice, Quot.sound, propext |
| `General.noMarks` | theorem | [L240](AssignmentCount.lean#L240) | Classical.choice, Quot.sound, propext |
| `General.portParity` | theorem | [L243](AssignmentCount.lean#L243) | Classical.choice, Quot.sound, propext |
| `General.fiveRows` | theorem | [L268](AssignmentCount.lean#L268) | Classical.choice, Quot.sound, propext |
| `General.deficientRows` | theorem | [L272](AssignmentCount.lean#L272) | Classical.choice, Quot.sound, propext |

## Independent dummy completion and preservation of overlap

[Completion.lean](Completion.lean) · 11 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.contacts` | def | [L11](Completion.lean#L11) | Classical.choice, Quot.sound, propext |
| `General.completed` | def | [L13](Completion.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.contactMem` | theorem | [L15](Completion.lean#L15) | Classical.choice, Quot.sound, propext |
| `General.pairOff` | theorem | [L24](Completion.lean#L24) | Classical.choice, Quot.sound, propext |
| `General.countDummy` | theorem | [L51](Completion.lean#L51) | Classical.choice, Quot.sound, propext |
| `General.dummyRestrict` | theorem | [L68](Completion.lean#L68) | Classical.choice, Quot.sound, propext |
| `General.dummyExtend` | theorem | [L88](Completion.lean#L88) | Classical.choice, Quot.sound, propext |
| `General.completionPM` | theorem | [L119](Completion.lean#L119) | Classical.choice, Quot.sound, propext |
| `General.completionScore` | theorem | [L133](Completion.lean#L133) | Classical.choice, Quot.sound, propext |
| `General.CompletedWitness` | def | [L145](Completion.lean#L145) | Classical.choice, Quot.sound, propext |
| `General.dummyEquivalence` | theorem | [L149](Completion.lean#L149) | Classical.choice, Quot.sound, propext |

## Allowed degree and split interface bounds

[Ports.lean](Ports.lean) · 11 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.pmInsert` | theorem | [L11](Ports.lean#L11) | Classical.choice, Quot.sound, propext |
| `General.elementaryAllowed` | theorem | [L17](Ports.lean#L17) | Classical.choice, Quot.sound, propext |
| `General.elementaryContact` | theorem | [L29](Ports.lean#L29) | Classical.choice, Quot.sound, propext |
| `General.scoreIff` | theorem | [L41](Ports.lean#L41) | Classical.choice, Quot.sound, propext |
| `General.degreeFour` | theorem | [L49](Ports.lean#L49) | Classical.choice, Quot.sound, propext |
| `General.endsOn` | def | [L68](Ports.lean#L68) | Classical.choice, Quot.sound, propext |
| `General.witnessInterior` | theorem | [L70](Ports.lean#L70) | Classical.choice, Quot.sound, propext |
| `General.replaceInterior` | theorem | [L89](Ports.lean#L89) | Classical.choice, Quot.sound, propext |
| `General.interfaceFour` | theorem | [L99](Ports.lean#L99) | Classical.choice, Quot.sound, propext |
| `General.complementBoundary` | theorem | [L126](Ports.lean#L126) | Classical.choice, Quot.sound, propext |
| `General.splitSixteen` | theorem | [L139](Ports.lean#L139) | Classical.choice, Quot.sound, propext |

## Induction across a prescribed chain

[ChainDP.lean](ChainDP.lean) · 17 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.Link` | def | [L14](ChainDP.lean#L14) | Classical.choice, Quot.sound, propext |
| `General.Layout` | def | [L18](ChainDP.lean#L18) | Classical.choice, Quot.sound, propext |
| `General.Table` | def | [L24](ChainDP.lean#L24) | Classical.choice, Quot.sound, propext |
| `General.layoutPM` | theorem | [L31](ChainDP.lean#L31) | Classical.choice, Quot.sound, propext |
| `General.localOutside` | theorem | [L47](ChainDP.lean#L47) | Classical.choice, Quot.sound, propext |
| `General.stateStep` | theorem | [L52](ChainDP.lean#L52) | Classical.choice, Quot.sound, propext |
| `General.tableIff` | theorem | [L73](ChainDP.lean#L73) | Classical.choice, Quot.sound, propext |
| `General.terminalIff` | theorem | [L93](ChainDP.lean#L93) | Classical.choice, Quot.sound, propext |
| `General.markBound` | theorem | [L104](ChainDP.lean#L104) | Classical.choice, Quot.sound, propext |
| `General.stateBound` | theorem | [L110](ChainDP.lean#L110) | Classical.choice, Quot.sound, propext |
| `General.Determines` | def | [L116](ChainDP.lean#L116) | Classical.choice, Quot.sound, propext |
| `General.growBasis` | theorem | [L120](ChainDP.lean#L120) | Classical.choice, Quot.sound, propext |
| `General.cutBasis` | theorem | [L161](ChainDP.lean#L161) | Classical.choice, Quot.sound, propext |
| `General.codes` | def | [L169](ChainDP.lean#L169) | Classical.choice, Quot.sound, propext |
| `General.codeCount` | theorem | [L171](ChainDP.lean#L171) | Classical.choice, Quot.sound, propext |
| `General.decodeUnique` | theorem | [L175](ChainDP.lean#L175) | Classical.choice, Quot.sound, propext |
| `General.splitCode` | theorem | [L180](ChainDP.lean#L180) | Classical.choice, Quot.sound, propext |

## Rational perfect matching primal and dual

[MatchingLP.lean](MatchingLP.lean) · 14 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.PMRow` | abbrev | [L13](MatchingLP.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.rhsPM` | def | [L16](MatchingLP.lean#L16) | Classical.choice, Quot.sound, propext |
| `General.colPM` | def | [L22](MatchingLP.lean#L22) | Classical.choice, Quot.sound, propext |
| `General.Fractional` | def | [L28](MatchingLP.lean#L28) | Classical.choice, Quot.sound, propext |
| `General.pmFeasible` | theorem | [L33](MatchingLP.lean#L33) | Classical.choice, Quot.sound, propext |
| `General.pmVec` | def | [L73](MatchingLP.lean#L73) | Classical.choice, Quot.sound, propext |
| `General.vecPM` | theorem | [L75](MatchingLP.lean#L75) | Classical.choice, Quot.sound, propext |
| `General.liftFin` | def | [L95](MatchingLP.lean#L95) | Classical.choice, Quot.sound, propext |
| `General.liftSum` | theorem | [L98](MatchingLP.lean#L98) | Classical.choice, Quot.sound, propext |
| `General.pmY` | def | [L105](MatchingLP.lean#L105) | Classical.choice, Quot.sound, propext |
| `General.pmZ` | def | [L108](MatchingLP.lean#L108) | Classical.choice, Quot.sound, propext |
| `General.matchingObjective` | theorem | [L111](MatchingLP.lean#L111) | Classical.choice, Quot.sound, propext |
| `General.matchingColumn` | theorem | [L120](MatchingLP.lean#L120) | Classical.choice, Quot.sound, propext |
| `General.matchingDuality` | theorem | [L155](MatchingLP.lean#L155) | Classical.choice, Quot.sound, propext |

## Uncrossing and laminar optimal duals

[Laminar.lean](Laminar.lean) · 27 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.spread` | def | [L14](Laminar.lean#L14) | Classical.choice, Quot.sound, propext |
| `General.ZRow` | abbrev | [L16](Laminar.lean#L16) | Classical.choice, Quot.sound, propext |
| `General.zCol` | def | [L18](Laminar.lean#L18) | Classical.choice, Quot.sound, propext |
| `General.zRhs` | def | [L24](Laminar.lean#L24) | Classical.choice, Quot.sound, propext |
| `General.zFeasible` | theorem | [L30](Laminar.lean#L30) | Classical.choice, Quot.sound, propext |
| `General.costZ` | def | [L60](Laminar.lean#L60) | Classical.choice, Quot.sound, propext |
| `General.minSpread` | theorem | [L62](Laminar.lean#L62) | Classical.choice, Quot.sound, propext |
| `General.oddFamily` | def | [L87](Laminar.lean#L87) | Classical.choice, Quot.sound, propext |
| `General.oddMem` | theorem | [L90](Laminar.lean#L90) | Classical.choice, Quot.sound, propext |
| `General.mu` | def | [L93](Laminar.lean#L93) | Classical.choice, Quot.sound, propext |
| `General.uncrossIndicators` | theorem | [L95](Laminar.lean#L95) | Classical.choice, Quot.sound, propext |
| `General.spreadEq` | theorem | [L105](Laminar.lean#L105) | Classical.choice, Quot.sound, propext |
| `General.uncross` | theorem | [L109](Laminar.lean#L109) | Classical.choice, Quot.sound, propext |
| `General.shiftMass` | def | [L154](Laminar.lean#L154) | Classical.choice, Quot.sound, propext |
| `General.shiftLin` | theorem | [L160](Laminar.lean#L160) | Classical.choice, Quot.sound, propext |
| `General.loadAsSum` | theorem | [L167](Laminar.lean#L167) | Classical.choice, Quot.sound, propext |
| `General.swapDual` | theorem | [L170](Laminar.lean#L170) | Classical.choice, Quot.sound, propext |
| `General.laminarSupport` | theorem | [L201](Laminar.lean#L201) | Classical.choice, Quot.sound, propext |
| `General.lower` | def | [L233](Laminar.lean#L233) | Classical.choice, Quot.sound, propext |
| `General.lowerSum` | theorem | [L235](Laminar.lean#L235) | Classical.choice, Quot.sound, propext |
| `General.singletonCross` | theorem | [L239](Laminar.lean#L239) | Classical.choice, Quot.sound, propext |
| `General.absorb` | theorem | [L245](Laminar.lean#L245) | Classical.choice, Quot.sound, propext |
| `General.stripSmall` | theorem | [L262](Laminar.lean#L262) | Classical.choice, Quot.sound, propext |
| `General.reducedDual` | theorem | [L298](Laminar.lean#L298) | Classical.choice, Quot.sound, propext |
| `General.IntegralPM` | def | [L308](Laminar.lean#L308) | Classical.choice, Quot.sound, propext |
| `General.dualScore` | theorem | [L312](Laminar.lean#L312) | Classical.choice, Quot.sound, propext |
| `General.bicriticalViaIntegrality` | theorem | [L323](Laminar.lean#L323) | Classical.choice, Quot.sound, propext |

## Tutte counting for support graphs of fractional matchings

[FractionalSupport.lean](FractionalSupport.lean) · 17 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.mass` | def | [L13](FractionalSupport.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.supportG` | def | [L14](FractionalSupport.lean#L14) | Classical.choice, Quot.sound, propext |
| `General.Fraction` | def | [L16](FractionalSupport.lean#L16) | Classical.choice, Quot.sound, propext |
| `General.fullFraction` | theorem | [L21](FractionalSupport.lean#L21) | Classical.choice, Quot.sound, propext |
| `General.massSum` | theorem | [L34](FractionalSupport.lean#L34) | Classical.choice, Quot.sound, propext |
| `General.vertexMass` | theorem | [L37](FractionalSupport.lean#L37) | Classical.choice, Quot.sound, propext |
| `General.oddEndpoint` | theorem | [L42](FractionalSupport.lean#L42) | Classical.choice, Quot.sound, propext |
| `General.edgeBill` | theorem | [L55](FractionalSupport.lean#L55) | Classical.choice, Quot.sound, propext |
| `General.fractionalTutte` | theorem | [L85](FractionalSupport.lean#L85) | Classical.choice, Quot.sound, propext |
| `General.fractionalSupport` | theorem | [L102](FractionalSupport.lean#L102) | Classical.choice, Quot.sound, propext |
| `General.optimalFace` | theorem | [L115](FractionalSupport.lean#L115) | Classical.choice, Quot.sound, propext |
| `General.fracEdgeLe` | theorem | [L137](FractionalSupport.lean#L137) | Classical.choice, Quot.sound, propext |
| `General.optFraction` | theorem | [L146](FractionalSupport.lean#L146) | Classical.choice, Quot.sound, propext |
| `General.massSingle` | theorem | [L166](FractionalSupport.lean#L166) | Classical.choice, Quot.sound, propext |
| `General.pmVecValue` | theorem | [L172](FractionalSupport.lean#L172) | Classical.choice, Quot.sound, propext |
| `General.activeRows` | theorem | [L178](FractionalSupport.lean#L178) | Classical.choice, Quot.sound, propext |
| `General.strictFacePM` | theorem | [L199](FractionalSupport.lean#L199) | Classical.choice, Quot.sound, propext |

## Odd tight shore projection

[Contraction.lean](Contraction.lean) · 12 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.project` | def | [L13](Contraction.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.touching` | def | [L16](Contraction.lean#L16) | Classical.choice, Quot.sound, propext |
| `General.contract` | def | [L18](Contraction.lean#L18) | Classical.choice, Quot.sound, propext |
| `General.pushMass` | def | [L20](Contraction.lean#L20) | Classical.choice, Quot.sound, propext |
| `General.projectValue` | theorem | [L23](Contraction.lean#L23) | Classical.choice, Quot.sound, propext |
| `General.projSub` | theorem | [L36](Contraction.lean#L36) | Classical.choice, Quot.sound, propext |
| `General.incidentCross` | theorem | [L42](Contraction.lean#L42) | Classical.choice, Quot.sound, propext |
| `General.contractSimple` | theorem | [L48](Contraction.lean#L48) | Classical.choice, Quot.sound, propext |
| `General.contractAll` | theorem | [L58](Contraction.lean#L58) | Classical.choice, Quot.sound, propext |
| `General.projectMass` | theorem | [L65](Contraction.lean#L65) | Classical.choice, Quot.sound, propext |
| `General.vertexCut` | theorem | [L89](Contraction.lean#L89) | Classical.choice, Quot.sound, propext |
| `General.contractFeasible` | theorem | [L95](Contraction.lean#L95) | Classical.choice, Quot.sound, propext |

## Optimal interior completions at a contracted shore

[ShoreWeights.lean](ShoreWeights.lean) · 14 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.crossingProject` | theorem | [L12](ShoreWeights.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.touchingCross` | theorem | [L16](ShoreWeights.lean#L16) | Classical.choice, Quot.sound, propext |
| `General.projectDelete` | theorem | [L23](ShoreWeights.lean#L23) | Classical.choice, Quot.sound, propext |
| `General.unproject` | theorem | [L28](ShoreWeights.lean#L28) | Classical.choice, Quot.sound, propext |
| `General.positiveEdge` | theorem | [L44](ShoreWeights.lean#L44) | Classical.choice, Quot.sound, propext |
| `General.supportedInterior` | theorem | [L51](ShoreWeights.lean#L51) | Classical.choice, Quot.sound, propext |
| `General.shoreWeight` | def | [L67](ShoreWeights.lean#L67) | Classical.choice, Quot.sound, propext |
| `General.shorePM` | theorem | [L70](ShoreWeights.lean#L70) | Classical.choice, Quot.sound, propext |
| `General.bestValue` | def | [L91](ShoreWeights.lean#L91) | Classical.choice, Quot.sound, propext |
| `General.bestAttain` | theorem | [L94](ShoreWeights.lean#L94) | Classical.choice, Quot.sound, propext |
| `General.bestUpper` | theorem | [L99](ShoreWeights.lean#L99) | Classical.choice, Quot.sound, propext |
| `General.completions` | def | [L104](ShoreWeights.lean#L104) | Classical.choice, Quot.sound, propext |
| `General.memCompletions` | theorem | [L106](ShoreWeights.lean#L106) | Classical.choice, Quot.sound, propext |
| `General.interiorValue` | def | [L109](ShoreWeights.lean#L109) | Classical.choice, Quot.sound, propext |

## Perfect matching integrality and score certificates

[Edmonds.lean](Edmonds.lean) · 10 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.recombine` | theorem | [L12](Edmonds.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.preimagesAt` | def | [L37](Edmonds.lean#L37) | Classical.choice, Quot.sound, propext |
| `General.leftBonus` | def | [L40](Edmonds.lean#L40) | Classical.choice, Quot.sound, propext |
| `General.shoreComparison` | theorem | [L43](Edmonds.lean#L43) | Classical.choice, Quot.sound, propext |
| `General.coupleShores` | theorem | [L78](Edmonds.lean#L78) | Classical.choice, Quot.sound, propext |
| `General.trimFraction` | theorem | [L107](Edmonds.lean#L107) | Classical.choice, Quot.sound, propext |
| `General.edmondsIntegral` | theorem | [L122](Edmonds.lean#L122) | Classical.choice, Quot.sound, propext |
| `General.integralOfPM` | theorem | [L153](Edmonds.lean#L153) | Classical.choice, Quot.sound, propext |
| `General.laminarScore` | theorem | [L158](Edmonds.lean#L158) | Classical.choice, Quot.sound, propext |
| `General.bicriticalEight` | theorem | [L163](Edmonds.lean#L163) | Classical.choice, Quot.sound, propext |

## Parity, tightness and selected contacts of odd columns

[ColumnCounts.lean](ColumnCounts.lean) · 10 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.portsIn` | def | [L13](ColumnCounts.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.portIdentity` | theorem | [L15](ColumnCounts.lean#L15) | Classical.choice, Quot.sound, propext |
| `General.crossPairIn` | theorem | [L24](ColumnCounts.lean#L24) | Classical.choice, Quot.sound, propext |
| `General.columnExit` | theorem | [L32](ColumnCounts.lean#L32) | Classical.choice, Quot.sound, propext |
| `General.columnSum` | theorem | [L40](ColumnCounts.lean#L40) | Classical.choice, Quot.sound, propext |
| `General.columnPartition` | theorem | [L65](ColumnCounts.lean#L65) | Classical.choice, Quot.sound, propext |
| `General.portSum` | theorem | [L77](ColumnCounts.lean#L77) | Classical.choice, Quot.sound, propext |
| `General.oddPort` | theorem | [L88](ColumnCounts.lean#L88) | Classical.choice, Quot.sound, propext |
| `General.columnTight` | theorem | [L94](ColumnCounts.lean#L94) | Classical.choice, Quot.sound, propext |
| `General.elementaryPorts` | theorem | [L108](ColumnCounts.lean#L108) | Classical.choice, Quot.sound, propext |

## Realization of marked assignments and high row and column sets

[RowProjection.lean](RowProjection.lean) · 7 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.sameRows` | theorem | [L12](RowProjection.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.strictRows` | theorem | [L24](RowProjection.lean#L24) | Classical.choice, Quot.sound, propext |
| `General.Contact` | def | [L36](RowProjection.lean#L36) | Classical.choice, Quot.sound, propext |
| `General.diagonalAt` | theorem | [L38](RowProjection.lean#L38) | Classical.choice, Quot.sound, propext |
| `General.mergePieces` | theorem | [L69](RowProjection.lean#L69) | Classical.choice, Quot.sound, propext |
| `General.fullImage` | theorem | [L83](RowProjection.lean#L83) | Classical.choice, Quot.sound, propext |
| `General.realizeContacts` | theorem | [L88](RowProjection.lean#L88) | Classical.choice, Quot.sound, propext |

## Sharp bounds for deletion classes and separator rows

[PortBounds.lean](PortBounds.lean) · 7 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.markedCols` | def | [L12](PortBounds.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.projectedHigh` | theorem | [L14](PortBounds.lean#L14) | Classical.choice, Quot.sound, propext |
| `General.contactBound` | theorem | [L68](PortBounds.lean#L68) | Classical.choice, Quot.sound, propext |
| `General.missingColumns` | theorem | [L102](PortBounds.lean#L102) | Classical.choice, Quot.sound, propext |
| `General.separatorRows` | theorem | [L123](PortBounds.lean#L123) | Classical.choice, Quot.sound, propext |
| `General.fivePorts` | theorem | [L175](PortBounds.lean#L175) | Classical.choice, Quot.sound, propext |
| `General.fullRows` | theorem | [L180](PortBounds.lean#L180) | Classical.choice, Quot.sound, propext |

## Single crossings and exceptional row blocks

[ExceptionalRows.lean](ExceptionalRows.lean) · 6 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.soleInterior` | theorem | [L13](ExceptionalRows.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.copySole` | theorem | [L22](ExceptionalRows.lean#L22) | Classical.choice, Quot.sound, propext |
| `General.singletonColumn` | theorem | [L46](ExceptionalRows.lean#L46) | Classical.choice, Quot.sound, propext |
| `General.exhaustedRows` | theorem | [L80](ExceptionalRows.lean#L80) | Classical.choice, Quot.sound, propext |
| `General.RowBlock` | def | [L101](ExceptionalRows.lean#L101) | Classical.choice, Quot.sound, propext |
| `General.exceptionalRows` | theorem | [L108](ExceptionalRows.lean#L108) | Classical.choice, Quot.sound, propext |

## Exceptional hole potentials and positive cut exclusions

[HoleCharges.lean](HoleCharges.lean) · 8 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.differentNeighbor` | theorem | [L12](HoleCharges.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.anotherMate` | theorem | [L24](HoleCharges.lean#L24) | Classical.choice, Quot.sound, propext |
| `General.deletableOutside` | theorem | [L42](HoleCharges.lean#L42) | Classical.choice, Quot.sound, propext |
| `General.optimumSingle` | theorem | [L47](HoleCharges.lean#L47) | Classical.choice, Quot.sound, propext |
| `General.noSingleAllowed` | theorem | [L58](HoleCharges.lean#L58) | Classical.choice, Quot.sound, propext |
| `General.Arm` | structure | [L84](HoleCharges.lean#L84) | Classical.choice, Quot.sound, propext |
| `General.Fork` | def | [L94](HoleCharges.lean#L94) | Classical.choice, Quot.sound, propext |
| `General.negativeFork` | theorem | [L98](HoleCharges.lean#L98) | Classical.choice, Quot.sound, propext |

## Sharp split-free elementary slice theorem

[SharpSlice.lean](SharpSlice.lean) · 14 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.SliceData` | structure | [L13](SharpSlice.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.chargeLimit` | theorem | [L26](SharpSlice.lean#L26) | Classical.choice, Quot.sound, propext |
| `General.muBounds` | theorem | [L110](SharpSlice.lean#L110) | Classical.choice, Quot.sound, propext |
| `General.muLoad` | theorem | [L113](SharpSlice.lean#L113) | Classical.choice, Quot.sound, propext |
| `General.armBound` | theorem | [L116](SharpSlice.lean#L116) | Classical.choice, Quot.sound, propext |
| `General.armPays` | theorem | [L125](SharpSlice.lean#L125) | Classical.choice, Quot.sound, propext |
| `General.noFee` | theorem | [L141](SharpSlice.lean#L141) | Classical.choice, Quot.sound, propext |
| `General.sharedLink` | theorem | [L146](SharpSlice.lean#L146) | Classical.choice, Quot.sound, propext |
| `General.twoArmBill` | theorem | [L205](SharpSlice.lean#L205) | Classical.choice, Quot.sound, propext |
| `General.gateDiscount` | theorem | [L213](SharpSlice.lean#L213) | Classical.choice, Quot.sound, propext |
| `General.twoForks` | theorem | [L234](SharpSlice.lean#L234) | Classical.choice, Quot.sound, propext |
| `General.oneFork` | theorem | [L299](SharpSlice.lean#L299) | Classical.choice, Quot.sound, propext |
| `General.sharpSlice` | theorem | [L312](SharpSlice.lean#L312) | Classical.choice, Quot.sound, propext |
| `General.sliceTwelve` | theorem | [L329](SharpSlice.lean#L329) | Classical.choice, Quot.sound, propext |

## Projection and lifting at a tight split

[SplitContraction.lean](SplitContraction.lean) · 12 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.localGraph` | def | [L11](SplitContraction.lean#L11) | Classical.choice, Quot.sound, propext |
| `General.foldGraph` | def | [L12](SplitContraction.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.localSub` | theorem | [L14](SplitContraction.lean#L14) | Classical.choice, Quot.sound, propext |
| `General.localSimple` | theorem | [L17](SplitContraction.lean#L17) | Classical.choice, Quot.sound, propext |
| `General.foldInside` | theorem | [L20](SplitContraction.lean#L20) | Classical.choice, Quot.sound, propext |
| `General.allowedPM` | theorem | [L27](SplitContraction.lean#L27) | Classical.choice, Quot.sound, propext |
| `General.foldPM` | theorem | [L30](SplitContraction.lean#L30) | Classical.choice, Quot.sound, propext |
| `General.foldContains` | theorem | [L47](SplitContraction.lean#L47) | Classical.choice, Quot.sound, propext |
| `General.foldAllowed` | theorem | [L55](SplitContraction.lean#L55) | Classical.choice, Quot.sound, propext |
| `General.foldElementary` | theorem | [L74](SplitContraction.lean#L74) | Classical.choice, Quot.sound, propext |
| `General.foldScore` | theorem | [L99](SplitContraction.lean#L99) | Classical.choice, Quot.sound, propext |
| `General.liftTight` | theorem | [L118](SplitContraction.lean#L118) | Classical.choice, Quot.sound, propext |

## Bounded nested layouts and exact terminal search

[LayoutExistence.lean](LayoutExistence.lean) · 12 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.otherShore` | theorem | [L12](LayoutExistence.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.Span` | inductive | [L26](LayoutExistence.lean#L26) | Classical.choice, Quot.sound, propext |
| `General.spanSub` | theorem | [L31](LayoutExistence.lean#L31) | Classical.choice, Quot.sound, propext |
| `General.reverseSpan` | theorem | [L36](LayoutExistence.lean#L36) | Classical.choice, Quot.sound, propext |
| `General.liftSplit` | theorem | [L44](LayoutExistence.lean#L44) | Classical.choice, Quot.sound, propext |
| `General.liftSpan` | theorem | [L63](LayoutExistence.lean#L63) | Classical.choice, Quot.sound, propext |
| `General.fullSpan` | theorem | [L75](LayoutExistence.lean#L75) | Classical.choice, Quot.sound, propext |
| `General.Narrow` | def | [L113](LayoutExistence.lean#L113) | Classical.choice, Quot.sound, propext |
| `General.closedInside` | theorem | [L119](LayoutExistence.lean#L119) | Classical.choice, Quot.sound, propext |
| `General.spanLayout` | theorem | [L134](LayoutExistence.lean#L134) | Classical.choice, Quot.sound, propext |
| `General.layoutExists` | theorem | [L178](LayoutExistence.lean#L178) | Classical.choice, Quot.sound, propext |
| `General.boundedTerminal` | theorem | [L200](LayoutExistence.lean#L200) | Classical.choice, Quot.sound, propext |

## Column usage and the global nine-vertex bound

[DeficientColumns.lean](DeficientColumns.lean) · 9 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.allInside` | theorem | [L10](DeficientColumns.lean#L10) | Classical.choice, Quot.sound, propext |
| `General.matchHoles` | theorem | [L13](DeficientColumns.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.dCross` | theorem | [L16](DeficientColumns.lean#L16) | Classical.choice, Quot.sound, propext |
| `General.dCrossBound` | theorem | [L24](DeficientColumns.lean#L24) | Classical.choice, Quot.sound, propext |
| `General.dPorts` | theorem | [L35](DeficientColumns.lean#L35) | Classical.choice, Quot.sound, propext |
| `General.dOdd` | theorem | [L44](DeficientColumns.lean#L44) | Classical.choice, Quot.sound, propext |
| `General.dPortSlack` | theorem | [L51](DeficientColumns.lean#L51) | Classical.choice, Quot.sound, propext |
| `General.exposedColumn` | theorem | [L68](DeficientColumns.lean#L68) | Classical.choice, Quot.sound, propext |
| `General.globalColumnNine` | theorem | [L102](DeficientColumns.lean#L102) | Classical.choice, Quot.sound, propext |

## Extending injections of separator rows to maximum matchings

[DeficientAssignments.lean](DeficientAssignments.lean) · 3 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.subColumns` | theorem | [L12](DeficientAssignments.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.assignedMax` | theorem | [L29](DeficientAssignments.lean#L29) | Classical.choice, Quot.sound, propext |
| `General.realizeRows` | theorem | [L77](DeficientAssignments.lean#L77) | Classical.choice, Quot.sound, propext |

## Unconditional bounded search in the deficient region

[DeficientSearch.lean](DeficientSearch.lean) · 3 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.deficientHigh` | theorem | [L10](DeficientSearch.lean#L10) | Classical.choice, Quot.sound, propext |
| `General.globalSeparator` | theorem | [L85](DeficientSearch.lean#L85) | Classical.choice, Quot.sound, propext |
| `General.deficientBounded` | theorem | [L138](DeficientSearch.lean#L138) | Classical.choice, Quot.sound, propext |

## Ordinary allowed components and contraction of their exterior

[OrdinaryRegion.lean](OrdinaryRegion.lean) · 10 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.insideVerts` | theorem | [L12](OrdinaryRegion.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.insidePart` | theorem | [L15](OrdinaryRegion.lean#L15) | Classical.choice, Quot.sound, propext |
| `General.closedMax` | theorem | [L18](OrdinaryRegion.lean#L18) | Classical.choice, Quot.sound, propext |
| `General.ordinaryClosed` | theorem | [L27](OrdinaryRegion.lean#L27) | Classical.choice, Quot.sound, propext |
| `General.ordinaryPM` | theorem | [L30](OrdinaryRegion.lean#L30) | Classical.choice, Quot.sound, propext |
| `General.ordinaryElementary` | theorem | [L43](OrdinaryRegion.lean#L43) | Classical.choice, Quot.sound, propext |
| `General.factorMax` | theorem | [L54](OrdinaryRegion.lean#L54) | Classical.choice, Quot.sound, propext |
| `General.contractInternal` | theorem | [L71](OrdinaryRegion.lean#L71) | Classical.choice, Quot.sound, propext |
| `General.spokes` | theorem | [L89](OrdinaryRegion.lean#L89) | Classical.choice, Quot.sound, propext |
| `General.exteriorNu` | theorem | [L109](OrdinaryRegion.lean#L109) | Classical.choice, Quot.sound, propext |

## Localization by the exposable block of the exterior

[Exterior.lean](Exterior.lean) · 8 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.Accessible` | def | [L12](Exterior.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.Exterior` | structure | [L15](Exterior.lean#L15) | Classical.choice, Quot.sound, propext |
| `General.restrictInner` | theorem | [L21](Exterior.lean#L21) | Classical.choice, Quot.sound, propext |
| `General.accessibleRoot` | theorem | [L27](Exterior.lean#L27) | Classical.choice, Quot.sound, propext |
| `General.tailEstimate` | theorem | [L51](Exterior.lean#L51) | Classical.choice, Quot.sound, propext |
| `General.exteriorBarrier` | theorem | [L82](Exterior.lean#L82) | Classical.choice, Quot.sound, propext |
| `General.rootBlock` | def | [L108](Exterior.lean#L108) | Classical.choice, Quot.sound, propext |
| `General.chooseExterior` | theorem | [L112](Exterior.lean#L112) | Classical.choice, Quot.sound, propext |

## Factor-critical pockets and connectivity of deletable contact pairs

[PocketCompatibility.lean](PocketCompatibility.lean) · 14 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.peelPM` | theorem | [L13](PocketCompatibility.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.pmEven` | theorem | [L19](PocketCompatibility.lean#L19) | Classical.choice, Quot.sound, propext |
| `General.pmClosed` | theorem | [L22](PocketCompatibility.lean#L22) | Classical.choice, Quot.sound, propext |
| `General.pocketReach` | theorem | [L27](PocketCompatibility.lean#L27) | Classical.choice, Quot.sound, propext |
| `General.innerAdj` | theorem | [L47](PocketCompatibility.lean#L47) | Classical.choice, Quot.sound, propext |
| `General.splitRootPM` | theorem | [L50](PocketCompatibility.lean#L50) | Classical.choice, Quot.sound, propext |
| `General.pocketSide` | def | [L103](PocketCompatibility.lean#L103) | Classical.choice, Quot.sound, propext |
| `General.neighborCut` | theorem | [L106](PocketCompatibility.lean#L106) | Classical.choice, Quot.sound, propext |
| `General.neighborBridge` | theorem | [L168](PocketCompatibility.lean#L168) | Classical.choice, Quot.sound, propext |
| `General.compatiblePairs` | def | [L181](PocketCompatibility.lean#L181) | Classical.choice, Quot.sound, propext |
| `General.pocketNeighbors` | theorem | [L184](PocketCompatibility.lean#L184) | Classical.choice, Quot.sound, propext |
| `General.rootedPocket` | def | [L211](PocketCompatibility.lean#L211) | Classical.choice, Quot.sound, propext |
| `General.pocketFC` | theorem | [L214](PocketCompatibility.lean#L214) | Classical.choice, Quot.sound, propext |
| `General.exteriorPocket` | theorem | [L232](PocketCompatibility.lean#L232) | Classical.choice, Quot.sound, propext |

## Simultaneous completion of pocket ports without new perfect matchings

[PortCliques.lean](PortCliques.lean) · 10 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.portSet` | def | [L12](PortCliques.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.clique` | def | [L13](PortCliques.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.augment` | def | [L14](PortCliques.lean#L14) | Classical.choice, Quot.sound, propext |
| `General.filled` | def | [L16](PortCliques.lean#L16) | Classical.choice, Quot.sound, propext |
| `General.joinPM` | theorem | [L18](PortCliques.lean#L18) | Classical.choice, Quot.sound, propext |
| `General.liftAllowed` | theorem | [L21](PortCliques.lean#L21) | Classical.choice, Quot.sound, propext |
| `General.pocketCrossPM` | theorem | [L36](PortCliques.lean#L36) | Classical.choice, Quot.sound, propext |
| `General.onePortClass` | theorem | [L53](PortCliques.lean#L53) | Classical.choice, Quot.sound, propext |
| `General.portSaturation` | theorem | [L84](PortCliques.lean#L84) | Classical.choice, Quot.sound, propext |
| `General.removePockets` | theorem | [L100](PortCliques.lean#L100) | Classical.choice, Quot.sound, propext |

## Perfect matchings, scores and localization at the completed component

[Hub.lean](Hub.lean) · 10 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.extendSaturated` | theorem | [L12](Hub.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.exteriorFull` | theorem | [L25](Hub.lean#L25) | Classical.choice, Quot.sound, propext |
| `General.hubClosed` | theorem | [L32](Hub.lean#L32) | Classical.choice, Quot.sound, propext |
| `General.fillSub` | theorem | [L40](Hub.lean#L40) | Classical.choice, Quot.sound, propext |
| `General.filledPM` | theorem | [L43](Hub.lean#L43) | Classical.choice, Quot.sound, propext |
| `General.filledElementary` | theorem | [L54](Hub.lean#L54) | Classical.choice, Quot.sound, propext |
| `General.filledSimple` | theorem | [L64](Hub.lean#L64) | Classical.choice, Quot.sound, propext |
| `General.portClique` | theorem | [L71](Hub.lean#L71) | Classical.choice, Quot.sound, propext |
| `General.coveredPorts` | theorem | [L77](Hub.lean#L77) | Classical.choice, Quot.sound, propext |
| `General.addedPairForbidden` | theorem | [L111](Hub.lean#L111) | Classical.choice, Quot.sound, propext |

## Pocket pattern projection and its two exposed vertices

[PocketPatterns.lean](PocketPatterns.lean) · 11 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.hub` | abbrev | [L12](PocketPatterns.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.Pattern` | def | [L14](PocketPatterns.lean#L14) | Classical.choice, Quot.sound, propext |
| `General.RealInside` | def | [L17](PocketPatterns.lean#L17) | Classical.choice, Quot.sound, propext |
| `General.evenPairs` | theorem | [L22](PocketPatterns.lean#L22) | Classical.choice, Quot.sound, propext |
| `General.patternPair` | theorem | [L37](PocketPatterns.lean#L37) | Classical.choice, Quot.sound, propext |
| `General.usedPorts` | def | [L50](PocketPatterns.lean#L50) | Classical.choice, Quot.sound, propext |
| `General.touchSubset` | theorem | [L52](PocketPatterns.lean#L52) | Classical.choice, Quot.sound, propext |
| `General.pocketEdge` | theorem | [L54](PocketPatterns.lean#L54) | Classical.choice, Quot.sound, propext |
| `General.portPattern` | theorem | [L71](PocketPatterns.lean#L71) | Classical.choice, Quot.sound, propext |
| `General.portDisjoint` | theorem | [L101](PocketPatterns.lean#L101) | Classical.choice, Quot.sound, propext |
| `General.portCover` | theorem | [L115](PocketPatterns.lean#L115) | Classical.choice, Quot.sound, propext |

## Two-hole projection and disjoint port assignments

[Projection.lean](Projection.lean) · 7 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.mergeOn` | theorem | [L13](Projection.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.cliqueSub` | theorem | [L30](Projection.lean#L30) | Classical.choice, Quot.sound, propext |
| `General.notPerfect` | theorem | [L35](Projection.lean#L35) | Classical.choice, Quot.sound, propext |
| `General.exposed` | def | [L44](Projection.lean#L44) | Classical.choice, Quot.sound, propext |
| `General.Special` | structure | [L47](Projection.lean#L47) | Classical.choice, Quot.sound, propext |
| `General.Allocation` | structure | [L53](Projection.lean#L53) | Classical.choice, Quot.sound, propext |
| `General.projectPatterns` | theorem | [L60](Projection.lean#L60) | Classical.choice, Quot.sound, propext |

## Compulsory pocket rewards and the exact allocation test

[Rewards.lean](Rewards.lean) · 12 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.menu` | def | [L13](Rewards.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.must` | def | [L16](Rewards.lean#L16) | Classical.choice, Quot.sound, propext |
| `General.eligible` | def | [L19](Rewards.lean#L19) | Classical.choice, Quot.sound, propext |
| `General.prize` | def | [L22](Rewards.lean#L22) | Classical.choice, Quot.sound, propext |
| `General.reward` | def | [L25](Rewards.lean#L25) | Classical.choice, Quot.sound, propext |
| `General.SeparateClasses` | def | [L27](Rewards.lean#L27) | Classical.choice, Quot.sound, propext |
| `General.rewardCount` | theorem | [L31](Rewards.lean#L31) | Classical.choice, Quot.sound, propext |
| `General.eligibleSub` | theorem | [L35](Rewards.lean#L35) | Classical.choice, Quot.sound, propext |
| `General.oneClassPair` | theorem | [L42](Rewards.lean#L42) | Classical.choice, Quot.sound, propext |
| `General.portPairUnique` | theorem | [L49](Rewards.lean#L49) | Classical.choice, Quot.sound, propext |
| `General.allocationReward` | theorem | [L59](Rewards.lean#L59) | Classical.choice, Quot.sound, propext |
| `General.rewardAllocation` | theorem | [L118](Rewards.lean#L118) | Classical.choice, Quot.sound, propext |

## Lifting the chain solution through disjoint pocket patterns

[LiftPatterns.lean](LiftPatterns.lean) · 5 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.specialDisjoint` | theorem | [L13](LiftPatterns.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.liftAllocation` | theorem | [L25](LiftPatterns.lean#L25) | Classical.choice, Quot.sound, propext |
| `General.pocketTable` | def | [L89](LiftPatterns.lean#L89) | Classical.choice, Quot.sound, propext |
| `General.pocketForward` | theorem | [L95](LiftPatterns.lean#L95) | Classical.choice, Quot.sound, propext |
| `General.pocketBackward` | theorem | [L107](LiftPatterns.lean#L107) | Classical.choice, Quot.sound, propext |

## Bounded deficient search and ordinary chain equivalence at distance two

[BoundedDecision.lean](BoundedDecision.lean) · 11 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.trialExact` | theorem | [L12](BoundedDecision.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.localTwo` | theorem | [L33](BoundedDecision.lean#L33) | Classical.choice, Quot.sound, propext |
| `General.exteriorCounts` | theorem | [L64](BoundedDecision.lean#L64) | Classical.choice, Quot.sound, propext |
| `General.tailFits` | def | [L84](BoundedDecision.lean#L84) | Classical.choice, Quot.sound, propext |
| `General.OrdinaryTest` | def | [L87](BoundedDecision.lean#L87) | Classical.choice, Quot.sound, propext |
| `General.ordinaryForward` | theorem | [L92](BoundedDecision.lean#L92) | Classical.choice, Quot.sound, propext |
| `General.ordinaryBackward` | theorem | [L139](BoundedDecision.lean#L139) | Classical.choice, Quot.sound, propext |
| `General.DeficientTest` | def | [L178](BoundedDecision.lean#L178) | Classical.choice, Quot.sound, propext |
| `General.BoundedRegions` | def | [L182](BoundedDecision.lean#L182) | Classical.choice, Quot.sound, propext |
| `General.boundedRegionsIff` | theorem | [L186](BoundedDecision.lean#L186) | Classical.choice, Quot.sound, propext |
| `General.betaViaBounded` | theorem | [L204](BoundedDecision.lean#L204) | Classical.choice, Quot.sound, propext |

## Disjoint row blocks and the exceptional marker classification

[MarkerBlocks.lean](MarkerBlocks.lean) · 9 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.satellites` | def | [L12](MarkerBlocks.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.bunch` | def | [L15](MarkerBlocks.lean#L15) | Classical.choice, Quot.sound, propext |
| `General.BlockForm` | def | [L17](MarkerBlocks.lean#L17) | Classical.choice, Quot.sound, propext |
| `General.blockSatellites` | theorem | [L23](MarkerBlocks.lean#L23) | Classical.choice, Quot.sound, propext |
| `General.blockFormOfLarge` | theorem | [L60](MarkerBlocks.lean#L60) | Classical.choice, Quot.sound, propext |
| `General.manyRows` | def | [L68](MarkerBlocks.lean#L68) | Classical.choice, Quot.sound, propext |
| `General.manyMem` | theorem | [L70](MarkerBlocks.lean#L70) | Classical.choice, Quot.sound, propext |
| `General.bunchEqual` | theorem | [L73](MarkerBlocks.lean#L73) | Classical.choice, Quot.sound, propext |
| `General.markerCases` | theorem | [L90](MarkerBlocks.lean#L90) | Classical.choice, Quot.sound, propext |

## Projection of perfect matchings and pair deletions to simultaneous markers

[MarkerMap.lean](MarkerMap.lean) · 13 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.markerAt` | def | [L10](MarkerMap.lean#L10) | Classical.choice, Quot.sound, propext |
| `General.markerVerts` | def | [L13](MarkerMap.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.fiberAt` | def | [L14](MarkerMap.lean#L14) | Classical.choice, Quot.sound, propext |
| `General.projected` | def | [L16](MarkerMap.lean#L16) | Classical.choice, Quot.sound, propext |
| `General.markerOn` | theorem | [L19](MarkerMap.lean#L19) | Classical.choice, Quot.sound, propext |
| `General.fiberData` | theorem | [L25](MarkerMap.lean#L25) | Classical.choice, Quot.sound, propext |
| `General.rowMarker` | theorem | [L68](MarkerMap.lean#L68) | Classical.choice, Quot.sound, propext |
| `General.rowNotSatellite` | theorem | [L79](MarkerMap.lean#L79) | Classical.choice, Quot.sound, propext |
| `General.markerBoundary` | theorem | [L87](MarkerMap.lean#L87) | Classical.choice, Quot.sound, propext |
| `General.markerCross` | theorem | [L136](MarkerMap.lean#L136) | Classical.choice, Quot.sound, propext |
| `General.markerProjection` | theorem | [L148](MarkerMap.lean#L148) | Classical.choice, Quot.sound, propext |
| `General.projectPerfect` | theorem | [L189](MarkerMap.lean#L189) | Classical.choice, Quot.sound, propext |
| `General.markerBicritical` | theorem | [L194](MarkerMap.lean#L194) | Classical.choice, Quot.sound, propext |

## Perfect matching lifting and tight cut transport for the simultaneous quotient

[MarkerLift.lean](MarkerLift.lean) · 6 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.pullShore` | def | [L12](MarkerLift.lean#L12) | Classical.choice, Quot.sound, propext |
| `General.projectedCross` | theorem | [L15](MarkerLift.lean#L15) | Classical.choice, Quot.sound, propext |
| `General.markerAllowed` | theorem | [L46](MarkerLift.lean#L46) | Classical.choice, Quot.sound, propext |
| `General.markerPiece` | theorem | [L56](MarkerLift.lean#L56) | Classical.choice, Quot.sound, propext |
| `General.liftMarkers` | theorem | [L82](MarkerLift.lean#L82) | Classical.choice, Quot.sound, propext |
| `General.liftMarkerCut` | theorem | [L110](MarkerLift.lean#L110) | Classical.choice, Quot.sound, propext |

## Attained laminar optima and finite search certificates

[Certificates.lean](Certificates.lean) · 8 declarations

| Declaration | Kind | Source | Dependencies |
|---|---|---|---|
| `General.pmWeakDual` | theorem | [L13](Certificates.lean#L13) | Classical.choice, Quot.sound, propext |
| `General.optimalLaminar` | theorem | [L26](Certificates.lean#L26) | Classical.choice, Quot.sound, propext |
| `General.layoutLength` | theorem | [L45](Certificates.lean#L45) | Classical.choice, Quot.sound, propext |
| `General.tableLength` | theorem | [L53](Certificates.lean#L53) | Classical.choice, Quot.sound, propext |
| `General.markedPorts` | def | [L58](Certificates.lean#L58) | Classical.choice, Quot.sound, propext |
| `General.encodeSpecial` | theorem | [L61](Certificates.lean#L61) | Classical.choice, Quot.sound, propext |
| `General.markerSingleExcluded` | theorem | [L83](Certificates.lean#L83) | Classical.choice, Quot.sound, propext |
| `General.perfectExteriorCounts` | theorem | [L95](Certificates.lean#L95) | Classical.choice, Quot.sound, propext |
