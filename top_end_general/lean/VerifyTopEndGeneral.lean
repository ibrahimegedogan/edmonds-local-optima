module
import TwinsDeficiency
import GallaiEdmonds
import DeficientBound
import Witnesses
import Barriers
import PolytopeDual
import SliceBound
import TightChain
import PocketsGlobal
import AssignmentCount
import Completion
import Ports
import ChainDP
import MatchingLP
import Laminar
import FractionalSupport
import Contraction
import ShoreWeights
import Edmonds
import ColumnCounts
import RowProjection
import PortBounds
import ExceptionalRows
import HoleCharges
import SharpSlice
import SplitContraction
import LayoutExistence
import DeficientColumns
import DeficientAssignments
import DeficientSearch
import OrdinaryRegion
import Exterior
import PocketCompatibility
import PortCliques
import Hub
import PocketPatterns
import Projection
import Rewards
import LiftPatterns
import BoundedDecision
import MarkerBlocks
import MarkerMap
import MarkerLift
import Certificates

set_option pp.universes false

/- Twin reduction and the exact budget test -/
#check General.good
#check General.zeroRadius
#check General.radiusScore
#check General.betaTwo
#check General.betaTwoDecision
#check General.pairScore
#check General.nb
#check General.fiber
#check General.adjSym
#check General.memNb
#check General.memFiber
#check General.neighborClass
#check General.pairEq
#check General.independentIff
#check General.fiberIndep
#check General.fiberUse
#check General.quota
#check General.Capped
#check General.capExists
#check General.removedQuota
#check General.removedIndependent
#check General.repOf
#check General.capAdj
#check General.reducedNb
#check General.unchangedClasses
#check General.survivingCap
#check General.Fits
#check General.fitExtra
#check General.packLocal
#check General.capNu
#check General.capCost
#check General.capSpectrum
#check General.singleEdge
#check General.exposedNo
#check General.shortestSpur
#check General.tips
#check General.tipBound
#check General.exposedSupport
#check General.maxSupport
#check General.Limited
#check General.typeCount
#check General.capacity
#check General.supportOf
#check General.deficiency
#check General.deficiency64
#check General.cappedDeficiency

/- Exposable vertices and decomposition -/
#check General.inside
#check General.PM
#check General.HasPM
#check General.FC
#check General.Ex
#check General.Dset
#check General.around
#check General.Bset
#check General.Cset
#check General.insideIff
#check General.adjInside
#check General.joinVerts
#check General.eraseVertex
#check General.plusEdge
#check General.exFree
#check General.shiftHole
#check General.pmMax
#check General.fcInternal
#check General.exchangeTwo
#check General.eraseMatch
#check General.essential
#check General.exposeBack
#check General.deleteBoundary
#check General.stripRows
#check General.Closed
#check General.Connected
#check General.Block
#check General.blocks
#check General.memBlocks
#check General.blockExists
#check General.blockEqual
#check General.blockUnion
#check General.restrictClosed
#check General.blockSingle
#check General.closedD
#check General.closedTrans
#check General.closedRest
#check General.gallaiFC
#check General.gallaiC
#check General.oddBlocks
#check General.fcParity
#check General.meetsOdd
#check General.oddHole
#check General.deletedLower
#check General.tutteUpper
#check General.blocksAtB
#check General.Bsub
#check General.gallaiCount
#check General.tutteBerge
#check General.touches
#check General.exposedErase
#check General.strictSurplus
#check General.Assignment
#check General.rowHall
#check General.rowAvoid
#check General.rowForce
#check General.FreeAt
#check General.freeMono
#check General.freeEx
#check General.matePair
#check General.walkStep
#check General.walkBack
#check General.walkSwap
#check General.reachBoundary
#check General.Ready
#check General.Distant
#check General.pairCharge
#check General.earGrowth
#check General.farSlots
#check General.exposureBound
#check General.nearMax
#check General.exposureLemma

/- Strict neighborhood surplus and deficient component bounds -/
#check General.nbrs
#check General.inNbrs
#check General.nbrsMono
#check General.matesCount
#check General.fcSurplus
#check General.Low
#check General.singleHole
#check General.fcDeleteTwo
#check General.restorePair
#check General.residualD
#check General.countBlocks
#check General.residualTight
#check General.tightCover
#check General.threeIndependent
#check General.threeHoles
#check General.deficientRegionSize

/- Concrete examples with matching and Hall certificates -/
#check General.weakHall
#check General.checkM
#check General.readM
#check General.checkHall
#check General.readHall
#check General.checkPairs
#check General.readPairs
#check General.nine
#check General.nineW
#check General.nineTests
#check General.nodes
#check General.nodesEq
#check General.pmMiss
#check General.overlapLE
#check General.overlapIntro
#check General.lowBridge
#check General.lowTest
#check General.nineScore
#check General.nineSize
#check General.ninePM
#check General.readFC
#check General.nineFC
#check General.ports
#check General.portW
#check General.portTests
#check General.portPairs
#check General.maxOn
#check General.portsPM
#check General.portMax
#check General.portGood
#check General.portContacts
#check General.portForbidden

/- Deletion classes and saturation of barriers -/
#check General.Hgraph
#check General.Elementary
#check General.incompatible
#check General.rows
#check General.Barrier
#check General.insideDel
#check General.maxPM
#check General.pmEssential
#check General.dropMate
#check General.bMate
#check General.rowBarrier
#check General.barrierPair
#check General.dIff
#check General.allowedRow
#check General.allowedClosed
#check General.onComponent
#check General.incompatibleTrans
#check General.barrierSaturate
#check General.elementaryColumns

/- Rational linear programming and dual matching certificates -/
#check General.scalarFM
#check General.lin
#check General.eliminate
#check General.linEliminate
#check General.linStep
#check General.linSum
#check General.fmProjection
#check General.rationalFarkas
#check General.feasible
#check General.valLP
#check General.weakDuality
#check General.extendRow
#check General.tailRow
#check General.linExtend
#check General.linDiv
#check General.rationalDuality
#check General.crosses
#check General.boundary
#check General.pairCross
#check General.verticesSum
#check General.shoreCount
#check General.oddBoundary
#check General.Tight
#check General.Split
#check General.loadCut
#check General.slack
#check General.tau
#check General.Dual
#check General.totalLoad
#check General.slackIdentity
#check General.cutCharge
#check General.heavyTight
#check General.optimumCross
#check General.loadTriangle
#check General.deleteMetric
#check General.dualEdge
#check General.twoNeighbors

/- Nested zero crossings and slice estimates -/
#check General.Laminar
#check General.Reduced
#check General.zeroCuts
#check General.Bicritical
#check General.splitSeparates
#check General.zeroChain
#check General.chainLength
#check General.noSplitLoad
#check General.selectedCost
#check General.ordinarySlice
#check General.bicriticalPotential
#check General.bicriticalSlice
#check General.markerThreeCharge
#check General.markerTwoCharge
#check General.markerBounds

/- Tight cuts, perfect matching splicing and state transitions -/
#check General.Co
#check General.ScoreOne
#check General.tightIff
#check General.complementVerts
#check General.extendPM
#check General.coQuery
#check General.crossOrInside
#check General.crossesOutside
#check General.interiorVerts
#check General.splice
#check General.marks
#check General.signals
#check General.transfer
#check General.coSym
#check General.Accept
#check General.stepIff
#check General.unionMark
#check General.propagate
#check General.finalEmpty
#check General.gain
#check General.retainBest
#check General.interfaceBound

/- Forbidden completion and global reduction over allowed components -/
#check General.available
#check General.availableIff
#check General.disjointEdges
#check General.Extendible
#check General.maxQuery
#check General.supported
#check General.Trial
#check General.trialFrom
#check General.trialTo
#check General.trials
#check General.capGood
#check General.supportedMax
#check General.closedEdge
#check General.canJoin
#check General.productMax
#check General.trialLocal
#check General.deficientClosed
#check General.Regions
#check General.localize
#check General.betaViaRegions

/- High rows and columns via Hall obstructions -/
#check General.columns
#check General.surplus
#check General.marksRare
#check General.colMem
#check General.twoForced
#check General.obstruction
#check General.Safe
#check General.cone
#check General.coneMem
#check General.safeCone
#check General.coneStart
#check General.noClosed
#check General.noReturn
#check General.markedSeparation
#check General.High
#check General.assignmentCount
#check General.noMarks
#check General.portParity
#check General.fiveRows
#check General.deficientRows

/- Independent dummy completion and preservation of overlap -/
#check General.contacts
#check General.completed
#check General.contactMem
#check General.pairOff
#check General.countDummy
#check General.dummyRestrict
#check General.dummyExtend
#check General.completionPM
#check General.completionScore
#check General.CompletedWitness
#check General.dummyEquivalence

/- Allowed degree and split interface bounds -/
#check General.pmInsert
#check General.elementaryAllowed
#check General.elementaryContact
#check General.scoreIff
#check General.degreeFour
#check General.endsOn
#check General.witnessInterior
#check General.replaceInterior
#check General.interfaceFour
#check General.complementBoundary
#check General.splitSixteen

/- Induction across a prescribed chain -/
#check General.Link
#check General.Layout
#check General.Table
#check General.layoutPM
#check General.localOutside
#check General.stateStep
#check General.tableIff
#check General.terminalIff
#check General.markBound
#check General.stateBound
#check General.Determines
#check General.growBasis
#check General.cutBasis
#check General.codes
#check General.codeCount
#check General.decodeUnique
#check General.splitCode

/- Rational perfect matching primal and dual -/
#check General.PMRow
#check General.rhsPM
#check General.colPM
#check General.Fractional
#check General.pmFeasible
#check General.pmVec
#check General.vecPM
#check General.liftFin
#check General.liftSum
#check General.pmY
#check General.pmZ
#check General.matchingObjective
#check General.matchingColumn
#check General.matchingDuality

/- Uncrossing and laminar optimal duals -/
#check General.spread
#check General.ZRow
#check General.zCol
#check General.zRhs
#check General.zFeasible
#check General.costZ
#check General.minSpread
#check General.oddFamily
#check General.oddMem
#check General.mu
#check General.uncrossIndicators
#check General.spreadEq
#check General.uncross
#check General.shiftMass
#check General.shiftLin
#check General.loadAsSum
#check General.swapDual
#check General.laminarSupport
#check General.lower
#check General.lowerSum
#check General.singletonCross
#check General.absorb
#check General.stripSmall
#check General.reducedDual
#check General.IntegralPM
#check General.dualScore
#check General.bicriticalViaIntegrality

/- Tutte counting for support graphs of fractional matchings -/
#check General.mass
#check General.supportG
#check General.Fraction
#check General.fullFraction
#check General.massSum
#check General.vertexMass
#check General.oddEndpoint
#check General.edgeBill
#check General.fractionalTutte
#check General.fractionalSupport
#check General.optimalFace
#check General.fracEdgeLe
#check General.optFraction
#check General.massSingle
#check General.pmVecValue
#check General.activeRows
#check General.strictFacePM

/- Odd tight shore projection -/
#check General.project
#check General.touching
#check General.contract
#check General.pushMass
#check General.projectValue
#check General.projSub
#check General.incidentCross
#check General.contractSimple
#check General.contractAll
#check General.projectMass
#check General.vertexCut
#check General.contractFeasible

/- Optimal interior completions at a contracted shore -/
#check General.crossingProject
#check General.touchingCross
#check General.projectDelete
#check General.unproject
#check General.positiveEdge
#check General.supportedInterior
#check General.shoreWeight
#check General.shorePM
#check General.bestValue
#check General.bestAttain
#check General.bestUpper
#check General.completions
#check General.memCompletions
#check General.interiorValue

/- Perfect matching integrality and score certificates -/
#check General.recombine
#check General.preimagesAt
#check General.leftBonus
#check General.shoreComparison
#check General.coupleShores
#check General.trimFraction
#check General.edmondsIntegral
#check General.integralOfPM
#check General.laminarScore
#check General.bicriticalEight

/- Parity, tightness and selected contacts of odd columns -/
#check General.portsIn
#check General.portIdentity
#check General.crossPairIn
#check General.columnExit
#check General.columnSum
#check General.columnPartition
#check General.portSum
#check General.oddPort
#check General.columnTight
#check General.elementaryPorts

/- Realization of marked assignments and high row and column sets -/
#check General.sameRows
#check General.strictRows
#check General.Contact
#check General.diagonalAt
#check General.mergePieces
#check General.fullImage
#check General.realizeContacts

/- Sharp bounds for deletion classes and separator rows -/
#check General.markedCols
#check General.projectedHigh
#check General.contactBound
#check General.missingColumns
#check General.separatorRows
#check General.fivePorts
#check General.fullRows

/- Single crossings and exceptional row blocks -/
#check General.soleInterior
#check General.copySole
#check General.singletonColumn
#check General.exhaustedRows
#check General.RowBlock
#check General.exceptionalRows

/- Exceptional hole potentials and positive cut exclusions -/
#check General.differentNeighbor
#check General.anotherMate
#check General.deletableOutside
#check General.optimumSingle
#check General.noSingleAllowed
#check General.Arm
#check General.Fork
#check General.negativeFork

/- Sharp split-free elementary slice theorem -/
#check General.SliceData
#check General.chargeLimit
#check General.muBounds
#check General.muLoad
#check General.armBound
#check General.armPays
#check General.noFee
#check General.sharedLink
#check General.twoArmBill
#check General.gateDiscount
#check General.twoForks
#check General.oneFork
#check General.sharpSlice
#check General.sliceTwelve

/- Projection and lifting at a tight split -/
#check General.localGraph
#check General.foldGraph
#check General.localSub
#check General.localSimple
#check General.foldInside
#check General.allowedPM
#check General.foldPM
#check General.foldContains
#check General.foldAllowed
#check General.foldElementary
#check General.foldScore
#check General.liftTight

/- Bounded nested layouts and exact terminal search -/
#check General.otherShore
#check General.Span
#check General.spanSub
#check General.reverseSpan
#check General.liftSplit
#check General.liftSpan
#check General.fullSpan
#check General.Narrow
#check General.closedInside
#check General.spanLayout
#check General.layoutExists
#check General.boundedTerminal

/- Column usage and the global nine-vertex bound -/
#check General.allInside
#check General.matchHoles
#check General.dCross
#check General.dCrossBound
#check General.dPorts
#check General.dOdd
#check General.dPortSlack
#check General.exposedColumn
#check General.globalColumnNine

/- Extending injections of separator rows to maximum matchings -/
#check General.subColumns
#check General.assignedMax
#check General.realizeRows

/- Unconditional bounded search in the deficient region -/
#check General.deficientHigh
#check General.globalSeparator
#check General.deficientBounded

/- Ordinary allowed components and contraction of their exterior -/
#check General.insideVerts
#check General.insidePart
#check General.closedMax
#check General.ordinaryClosed
#check General.ordinaryPM
#check General.ordinaryElementary
#check General.factorMax
#check General.contractInternal
#check General.spokes
#check General.exteriorNu

/- Localization by the exposable block of the exterior -/
#check General.Accessible
#check General.Exterior
#check General.restrictInner
#check General.accessibleRoot
#check General.tailEstimate
#check General.exteriorBarrier
#check General.rootBlock
#check General.chooseExterior

/- Factor-critical pockets and connectivity of deletable contact pairs -/
#check General.peelPM
#check General.pmEven
#check General.pmClosed
#check General.pocketReach
#check General.innerAdj
#check General.splitRootPM
#check General.pocketSide
#check General.neighborCut
#check General.neighborBridge
#check General.compatiblePairs
#check General.pocketNeighbors
#check General.rootedPocket
#check General.pocketFC
#check General.exteriorPocket

/- Simultaneous completion of pocket ports without new perfect matchings -/
#check General.portSet
#check General.clique
#check General.augment
#check General.filled
#check General.joinPM
#check General.liftAllowed
#check General.pocketCrossPM
#check General.onePortClass
#check General.portSaturation
#check General.removePockets

/- Perfect matchings, scores and localization at the completed component -/
#check General.extendSaturated
#check General.exteriorFull
#check General.hubClosed
#check General.fillSub
#check General.filledPM
#check General.filledElementary
#check General.filledSimple
#check General.portClique
#check General.coveredPorts
#check General.addedPairForbidden

/- Pocket pattern projection and its two exposed vertices -/
#check General.hub
#check General.Pattern
#check General.RealInside
#check General.evenPairs
#check General.patternPair
#check General.usedPorts
#check General.touchSubset
#check General.pocketEdge
#check General.portPattern
#check General.portDisjoint
#check General.portCover

/- Two-hole projection and disjoint port assignments -/
#check General.mergeOn
#check General.cliqueSub
#check General.notPerfect
#check General.exposed
#check General.Special
#check General.Allocation
#check General.projectPatterns

/- Compulsory pocket rewards and the exact allocation test -/
#check General.menu
#check General.must
#check General.eligible
#check General.prize
#check General.reward
#check General.SeparateClasses
#check General.rewardCount
#check General.eligibleSub
#check General.oneClassPair
#check General.portPairUnique
#check General.allocationReward
#check General.rewardAllocation

/- Lifting the chain solution through disjoint pocket patterns -/
#check General.specialDisjoint
#check General.liftAllocation
#check General.pocketTable
#check General.pocketForward
#check General.pocketBackward

/- Bounded deficient search and ordinary chain equivalence at distance two -/
#check General.trialExact
#check General.localTwo
#check General.exteriorCounts
#check General.tailFits
#check General.OrdinaryTest
#check General.ordinaryForward
#check General.ordinaryBackward
#check General.DeficientTest
#check General.BoundedRegions
#check General.boundedRegionsIff
#check General.betaViaBounded

/- Disjoint row blocks and the exceptional marker classification -/
#check General.satellites
#check General.bunch
#check General.BlockForm
#check General.blockSatellites
#check General.blockFormOfLarge
#check General.manyRows
#check General.manyMem
#check General.bunchEqual
#check General.markerCases

/- Projection of perfect matchings and pair deletions to simultaneous markers -/
#check General.markerAt
#check General.markerVerts
#check General.fiberAt
#check General.projected
#check General.markerOn
#check General.fiberData
#check General.rowMarker
#check General.rowNotSatellite
#check General.markerBoundary
#check General.markerCross
#check General.markerProjection
#check General.projectPerfect
#check General.markerBicritical

/- Perfect matching lifting and tight cut transport for the simultaneous quotient -/
#check General.pullShore
#check General.projectedCross
#check General.markerAllowed
#check General.markerPiece
#check General.liftMarkers
#check General.liftMarkerCut

/- Attained laminar optima and finite search certificates -/
#check General.pmWeakDual
#check General.optimalLaminar
#check General.layoutLength
#check General.tableLength
#check General.markedPorts
#check General.encodeSpecial
#check General.markerSingleExcluded
#check General.perfectExteriorCounts

/- Transitive dependencies -/
#print axioms General.good
#print axioms General.zeroRadius
#print axioms General.radiusScore
#print axioms General.betaTwo
#print axioms General.betaTwoDecision
#print axioms General.pairScore
#print axioms General.nb
#print axioms General.fiber
#print axioms General.adjSym
#print axioms General.memNb
#print axioms General.memFiber
#print axioms General.neighborClass
#print axioms General.pairEq
#print axioms General.independentIff
#print axioms General.fiberIndep
#print axioms General.fiberUse
#print axioms General.quota
#print axioms General.Capped
#print axioms General.capExists
#print axioms General.removedQuota
#print axioms General.removedIndependent
#print axioms General.repOf
#print axioms General.capAdj
#print axioms General.reducedNb
#print axioms General.unchangedClasses
#print axioms General.survivingCap
#print axioms General.Fits
#print axioms General.fitExtra
#print axioms General.packLocal
#print axioms General.capNu
#print axioms General.capCost
#print axioms General.capSpectrum
#print axioms General.singleEdge
#print axioms General.exposedNo
#print axioms General.shortestSpur
#print axioms General.tips
#print axioms General.tipBound
#print axioms General.exposedSupport
#print axioms General.maxSupport
#print axioms General.Limited
#print axioms General.typeCount
#print axioms General.capacity
#print axioms General.supportOf
#print axioms General.deficiency
#print axioms General.deficiency64
#print axioms General.cappedDeficiency
#print axioms General.inside
#print axioms General.PM
#print axioms General.HasPM
#print axioms General.FC
#print axioms General.Ex
#print axioms General.Dset
#print axioms General.around
#print axioms General.Bset
#print axioms General.Cset
#print axioms General.insideIff
#print axioms General.adjInside
#print axioms General.joinVerts
#print axioms General.eraseVertex
#print axioms General.plusEdge
#print axioms General.exFree
#print axioms General.shiftHole
#print axioms General.pmMax
#print axioms General.fcInternal
#print axioms General.exchangeTwo
#print axioms General.eraseMatch
#print axioms General.essential
#print axioms General.exposeBack
#print axioms General.deleteBoundary
#print axioms General.stripRows
#print axioms General.Closed
#print axioms General.Connected
#print axioms General.Block
#print axioms General.blocks
#print axioms General.memBlocks
#print axioms General.blockExists
#print axioms General.blockEqual
#print axioms General.blockUnion
#print axioms General.restrictClosed
#print axioms General.blockSingle
#print axioms General.closedD
#print axioms General.closedTrans
#print axioms General.closedRest
#print axioms General.gallaiFC
#print axioms General.gallaiC
#print axioms General.oddBlocks
#print axioms General.fcParity
#print axioms General.meetsOdd
#print axioms General.oddHole
#print axioms General.deletedLower
#print axioms General.tutteUpper
#print axioms General.blocksAtB
#print axioms General.Bsub
#print axioms General.gallaiCount
#print axioms General.tutteBerge
#print axioms General.touches
#print axioms General.exposedErase
#print axioms General.strictSurplus
#print axioms General.Assignment
#print axioms General.rowHall
#print axioms General.rowAvoid
#print axioms General.rowForce
#print axioms General.FreeAt
#print axioms General.freeMono
#print axioms General.freeEx
#print axioms General.matePair
#print axioms General.walkStep
#print axioms General.walkBack
#print axioms General.walkSwap
#print axioms General.reachBoundary
#print axioms General.Ready
#print axioms General.Distant
#print axioms General.pairCharge
#print axioms General.earGrowth
#print axioms General.farSlots
#print axioms General.exposureBound
#print axioms General.nearMax
#print axioms General.exposureLemma
#print axioms General.nbrs
#print axioms General.inNbrs
#print axioms General.nbrsMono
#print axioms General.matesCount
#print axioms General.fcSurplus
#print axioms General.Low
#print axioms General.singleHole
#print axioms General.fcDeleteTwo
#print axioms General.restorePair
#print axioms General.residualD
#print axioms General.countBlocks
#print axioms General.residualTight
#print axioms General.tightCover
#print axioms General.threeIndependent
#print axioms General.threeHoles
#print axioms General.deficientRegionSize
#print axioms General.weakHall
#print axioms General.checkM
#print axioms General.readM
#print axioms General.checkHall
#print axioms General.readHall
#print axioms General.checkPairs
#print axioms General.readPairs
#print axioms General.nine
#print axioms General.nineW
#print axioms General.nineTests
#print axioms General.nodes
#print axioms General.nodesEq
#print axioms General.pmMiss
#print axioms General.overlapLE
#print axioms General.overlapIntro
#print axioms General.lowBridge
#print axioms General.lowTest
#print axioms General.nineScore
#print axioms General.nineSize
#print axioms General.ninePM
#print axioms General.readFC
#print axioms General.nineFC
#print axioms General.ports
#print axioms General.portW
#print axioms General.portTests
#print axioms General.portPairs
#print axioms General.maxOn
#print axioms General.portsPM
#print axioms General.portMax
#print axioms General.portGood
#print axioms General.portContacts
#print axioms General.portForbidden
#print axioms General.Hgraph
#print axioms General.Elementary
#print axioms General.incompatible
#print axioms General.rows
#print axioms General.Barrier
#print axioms General.insideDel
#print axioms General.maxPM
#print axioms General.pmEssential
#print axioms General.dropMate
#print axioms General.bMate
#print axioms General.rowBarrier
#print axioms General.barrierPair
#print axioms General.dIff
#print axioms General.allowedRow
#print axioms General.allowedClosed
#print axioms General.onComponent
#print axioms General.incompatibleTrans
#print axioms General.barrierSaturate
#print axioms General.elementaryColumns
#print axioms General.scalarFM
#print axioms General.lin
#print axioms General.eliminate
#print axioms General.linEliminate
#print axioms General.linStep
#print axioms General.linSum
#print axioms General.fmProjection
#print axioms General.rationalFarkas
#print axioms General.feasible
#print axioms General.valLP
#print axioms General.weakDuality
#print axioms General.extendRow
#print axioms General.tailRow
#print axioms General.linExtend
#print axioms General.linDiv
#print axioms General.rationalDuality
#print axioms General.crosses
#print axioms General.boundary
#print axioms General.pairCross
#print axioms General.verticesSum
#print axioms General.shoreCount
#print axioms General.oddBoundary
#print axioms General.Tight
#print axioms General.Split
#print axioms General.loadCut
#print axioms General.slack
#print axioms General.tau
#print axioms General.Dual
#print axioms General.totalLoad
#print axioms General.slackIdentity
#print axioms General.cutCharge
#print axioms General.heavyTight
#print axioms General.optimumCross
#print axioms General.loadTriangle
#print axioms General.deleteMetric
#print axioms General.dualEdge
#print axioms General.twoNeighbors
#print axioms General.Laminar
#print axioms General.Reduced
#print axioms General.zeroCuts
#print axioms General.Bicritical
#print axioms General.splitSeparates
#print axioms General.zeroChain
#print axioms General.chainLength
#print axioms General.noSplitLoad
#print axioms General.selectedCost
#print axioms General.ordinarySlice
#print axioms General.bicriticalPotential
#print axioms General.bicriticalSlice
#print axioms General.markerThreeCharge
#print axioms General.markerTwoCharge
#print axioms General.markerBounds
#print axioms General.Co
#print axioms General.ScoreOne
#print axioms General.tightIff
#print axioms General.complementVerts
#print axioms General.extendPM
#print axioms General.coQuery
#print axioms General.crossOrInside
#print axioms General.crossesOutside
#print axioms General.interiorVerts
#print axioms General.splice
#print axioms General.marks
#print axioms General.signals
#print axioms General.transfer
#print axioms General.coSym
#print axioms General.Accept
#print axioms General.stepIff
#print axioms General.unionMark
#print axioms General.propagate
#print axioms General.finalEmpty
#print axioms General.gain
#print axioms General.retainBest
#print axioms General.interfaceBound
#print axioms General.available
#print axioms General.availableIff
#print axioms General.disjointEdges
#print axioms General.Extendible
#print axioms General.maxQuery
#print axioms General.supported
#print axioms General.Trial
#print axioms General.trialFrom
#print axioms General.trialTo
#print axioms General.trials
#print axioms General.capGood
#print axioms General.supportedMax
#print axioms General.closedEdge
#print axioms General.canJoin
#print axioms General.productMax
#print axioms General.trialLocal
#print axioms General.deficientClosed
#print axioms General.Regions
#print axioms General.localize
#print axioms General.betaViaRegions
#print axioms General.columns
#print axioms General.surplus
#print axioms General.marksRare
#print axioms General.colMem
#print axioms General.twoForced
#print axioms General.obstruction
#print axioms General.Safe
#print axioms General.cone
#print axioms General.coneMem
#print axioms General.safeCone
#print axioms General.coneStart
#print axioms General.noClosed
#print axioms General.noReturn
#print axioms General.markedSeparation
#print axioms General.High
#print axioms General.assignmentCount
#print axioms General.noMarks
#print axioms General.portParity
#print axioms General.fiveRows
#print axioms General.deficientRows
#print axioms General.contacts
#print axioms General.completed
#print axioms General.contactMem
#print axioms General.pairOff
#print axioms General.countDummy
#print axioms General.dummyRestrict
#print axioms General.dummyExtend
#print axioms General.completionPM
#print axioms General.completionScore
#print axioms General.CompletedWitness
#print axioms General.dummyEquivalence
#print axioms General.pmInsert
#print axioms General.elementaryAllowed
#print axioms General.elementaryContact
#print axioms General.scoreIff
#print axioms General.degreeFour
#print axioms General.endsOn
#print axioms General.witnessInterior
#print axioms General.replaceInterior
#print axioms General.interfaceFour
#print axioms General.complementBoundary
#print axioms General.splitSixteen
#print axioms General.Link
#print axioms General.Layout
#print axioms General.Table
#print axioms General.layoutPM
#print axioms General.localOutside
#print axioms General.stateStep
#print axioms General.tableIff
#print axioms General.terminalIff
#print axioms General.markBound
#print axioms General.stateBound
#print axioms General.Determines
#print axioms General.growBasis
#print axioms General.cutBasis
#print axioms General.codes
#print axioms General.codeCount
#print axioms General.decodeUnique
#print axioms General.splitCode
#print axioms General.PMRow
#print axioms General.rhsPM
#print axioms General.colPM
#print axioms General.Fractional
#print axioms General.pmFeasible
#print axioms General.pmVec
#print axioms General.vecPM
#print axioms General.liftFin
#print axioms General.liftSum
#print axioms General.pmY
#print axioms General.pmZ
#print axioms General.matchingObjective
#print axioms General.matchingColumn
#print axioms General.matchingDuality
#print axioms General.spread
#print axioms General.ZRow
#print axioms General.zCol
#print axioms General.zRhs
#print axioms General.zFeasible
#print axioms General.costZ
#print axioms General.minSpread
#print axioms General.oddFamily
#print axioms General.oddMem
#print axioms General.mu
#print axioms General.uncrossIndicators
#print axioms General.spreadEq
#print axioms General.uncross
#print axioms General.shiftMass
#print axioms General.shiftLin
#print axioms General.loadAsSum
#print axioms General.swapDual
#print axioms General.laminarSupport
#print axioms General.lower
#print axioms General.lowerSum
#print axioms General.singletonCross
#print axioms General.absorb
#print axioms General.stripSmall
#print axioms General.reducedDual
#print axioms General.IntegralPM
#print axioms General.dualScore
#print axioms General.bicriticalViaIntegrality
#print axioms General.mass
#print axioms General.supportG
#print axioms General.Fraction
#print axioms General.fullFraction
#print axioms General.massSum
#print axioms General.vertexMass
#print axioms General.oddEndpoint
#print axioms General.edgeBill
#print axioms General.fractionalTutte
#print axioms General.fractionalSupport
#print axioms General.optimalFace
#print axioms General.fracEdgeLe
#print axioms General.optFraction
#print axioms General.massSingle
#print axioms General.pmVecValue
#print axioms General.activeRows
#print axioms General.strictFacePM
#print axioms General.project
#print axioms General.touching
#print axioms General.contract
#print axioms General.pushMass
#print axioms General.projectValue
#print axioms General.projSub
#print axioms General.incidentCross
#print axioms General.contractSimple
#print axioms General.contractAll
#print axioms General.projectMass
#print axioms General.vertexCut
#print axioms General.contractFeasible
#print axioms General.crossingProject
#print axioms General.touchingCross
#print axioms General.projectDelete
#print axioms General.unproject
#print axioms General.positiveEdge
#print axioms General.supportedInterior
#print axioms General.shoreWeight
#print axioms General.shorePM
#print axioms General.bestValue
#print axioms General.bestAttain
#print axioms General.bestUpper
#print axioms General.completions
#print axioms General.memCompletions
#print axioms General.interiorValue
#print axioms General.recombine
#print axioms General.preimagesAt
#print axioms General.leftBonus
#print axioms General.shoreComparison
#print axioms General.coupleShores
#print axioms General.trimFraction
#print axioms General.edmondsIntegral
#print axioms General.integralOfPM
#print axioms General.laminarScore
#print axioms General.bicriticalEight
#print axioms General.portsIn
#print axioms General.portIdentity
#print axioms General.crossPairIn
#print axioms General.columnExit
#print axioms General.columnSum
#print axioms General.columnPartition
#print axioms General.portSum
#print axioms General.oddPort
#print axioms General.columnTight
#print axioms General.elementaryPorts
#print axioms General.sameRows
#print axioms General.strictRows
#print axioms General.Contact
#print axioms General.diagonalAt
#print axioms General.mergePieces
#print axioms General.fullImage
#print axioms General.realizeContacts
#print axioms General.markedCols
#print axioms General.projectedHigh
#print axioms General.contactBound
#print axioms General.missingColumns
#print axioms General.separatorRows
#print axioms General.fivePorts
#print axioms General.fullRows
#print axioms General.soleInterior
#print axioms General.copySole
#print axioms General.singletonColumn
#print axioms General.exhaustedRows
#print axioms General.RowBlock
#print axioms General.exceptionalRows
#print axioms General.differentNeighbor
#print axioms General.anotherMate
#print axioms General.deletableOutside
#print axioms General.optimumSingle
#print axioms General.noSingleAllowed
#print axioms General.Arm
#print axioms General.Fork
#print axioms General.negativeFork
#print axioms General.SliceData
#print axioms General.chargeLimit
#print axioms General.muBounds
#print axioms General.muLoad
#print axioms General.armBound
#print axioms General.armPays
#print axioms General.noFee
#print axioms General.sharedLink
#print axioms General.twoArmBill
#print axioms General.gateDiscount
#print axioms General.twoForks
#print axioms General.oneFork
#print axioms General.sharpSlice
#print axioms General.sliceTwelve
#print axioms General.localGraph
#print axioms General.foldGraph
#print axioms General.localSub
#print axioms General.localSimple
#print axioms General.foldInside
#print axioms General.allowedPM
#print axioms General.foldPM
#print axioms General.foldContains
#print axioms General.foldAllowed
#print axioms General.foldElementary
#print axioms General.foldScore
#print axioms General.liftTight
#print axioms General.otherShore
#print axioms General.Span
#print axioms General.spanSub
#print axioms General.reverseSpan
#print axioms General.liftSplit
#print axioms General.liftSpan
#print axioms General.fullSpan
#print axioms General.Narrow
#print axioms General.closedInside
#print axioms General.spanLayout
#print axioms General.layoutExists
#print axioms General.boundedTerminal
#print axioms General.allInside
#print axioms General.matchHoles
#print axioms General.dCross
#print axioms General.dCrossBound
#print axioms General.dPorts
#print axioms General.dOdd
#print axioms General.dPortSlack
#print axioms General.exposedColumn
#print axioms General.globalColumnNine
#print axioms General.subColumns
#print axioms General.assignedMax
#print axioms General.realizeRows
#print axioms General.deficientHigh
#print axioms General.globalSeparator
#print axioms General.deficientBounded
#print axioms General.insideVerts
#print axioms General.insidePart
#print axioms General.closedMax
#print axioms General.ordinaryClosed
#print axioms General.ordinaryPM
#print axioms General.ordinaryElementary
#print axioms General.factorMax
#print axioms General.contractInternal
#print axioms General.spokes
#print axioms General.exteriorNu
#print axioms General.Accessible
#print axioms General.Exterior
#print axioms General.restrictInner
#print axioms General.accessibleRoot
#print axioms General.tailEstimate
#print axioms General.exteriorBarrier
#print axioms General.rootBlock
#print axioms General.chooseExterior
#print axioms General.peelPM
#print axioms General.pmEven
#print axioms General.pmClosed
#print axioms General.pocketReach
#print axioms General.innerAdj
#print axioms General.splitRootPM
#print axioms General.pocketSide
#print axioms General.neighborCut
#print axioms General.neighborBridge
#print axioms General.compatiblePairs
#print axioms General.pocketNeighbors
#print axioms General.rootedPocket
#print axioms General.pocketFC
#print axioms General.exteriorPocket
#print axioms General.portSet
#print axioms General.clique
#print axioms General.augment
#print axioms General.filled
#print axioms General.joinPM
#print axioms General.liftAllowed
#print axioms General.pocketCrossPM
#print axioms General.onePortClass
#print axioms General.portSaturation
#print axioms General.removePockets
#print axioms General.extendSaturated
#print axioms General.exteriorFull
#print axioms General.hubClosed
#print axioms General.fillSub
#print axioms General.filledPM
#print axioms General.filledElementary
#print axioms General.filledSimple
#print axioms General.portClique
#print axioms General.coveredPorts
#print axioms General.addedPairForbidden
#print axioms General.hub
#print axioms General.Pattern
#print axioms General.RealInside
#print axioms General.evenPairs
#print axioms General.patternPair
#print axioms General.usedPorts
#print axioms General.touchSubset
#print axioms General.pocketEdge
#print axioms General.portPattern
#print axioms General.portDisjoint
#print axioms General.portCover
#print axioms General.mergeOn
#print axioms General.cliqueSub
#print axioms General.notPerfect
#print axioms General.exposed
#print axioms General.Special
#print axioms General.Allocation
#print axioms General.projectPatterns
#print axioms General.menu
#print axioms General.must
#print axioms General.eligible
#print axioms General.prize
#print axioms General.reward
#print axioms General.SeparateClasses
#print axioms General.rewardCount
#print axioms General.eligibleSub
#print axioms General.oneClassPair
#print axioms General.portPairUnique
#print axioms General.allocationReward
#print axioms General.rewardAllocation
#print axioms General.specialDisjoint
#print axioms General.liftAllocation
#print axioms General.pocketTable
#print axioms General.pocketForward
#print axioms General.pocketBackward
#print axioms General.trialExact
#print axioms General.localTwo
#print axioms General.exteriorCounts
#print axioms General.tailFits
#print axioms General.OrdinaryTest
#print axioms General.ordinaryForward
#print axioms General.ordinaryBackward
#print axioms General.DeficientTest
#print axioms General.BoundedRegions
#print axioms General.boundedRegionsIff
#print axioms General.betaViaBounded
#print axioms General.satellites
#print axioms General.bunch
#print axioms General.BlockForm
#print axioms General.blockSatellites
#print axioms General.blockFormOfLarge
#print axioms General.manyRows
#print axioms General.manyMem
#print axioms General.bunchEqual
#print axioms General.markerCases
#print axioms General.markerAt
#print axioms General.markerVerts
#print axioms General.fiberAt
#print axioms General.projected
#print axioms General.markerOn
#print axioms General.fiberData
#print axioms General.rowMarker
#print axioms General.rowNotSatellite
#print axioms General.markerBoundary
#print axioms General.markerCross
#print axioms General.markerProjection
#print axioms General.projectPerfect
#print axioms General.markerBicritical
#print axioms General.pullShore
#print axioms General.projectedCross
#print axioms General.markerAllowed
#print axioms General.markerPiece
#print axioms General.liftMarkers
#print axioms General.liftMarkerCut
#print axioms General.pmWeakDual
#print axioms General.optimalLaminar
#print axioms General.layoutLength
#print axioms General.tableLength
#print axioms General.markedPorts
#print axioms General.encodeSpecial
#print axioms General.markerSingleExcluded
#print axioms General.perfectExteriorCounts
