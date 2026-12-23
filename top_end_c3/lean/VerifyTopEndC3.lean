module
import Radius
import DualMass
import Interfaces
import Embedding
import Cone
import Prices
import Deficient
import RowPrices
import Arms
import FiniteChecks
import LevelExamples
import EightPorts
import SixNeighbors
import LargeColumn
import DualTree
import LowPoints
import Trimming
import Guards
import Restoration
import CrossingSets
import VectorBounds
import VectorDP
import Localization
import LocalPatterns
import SpecialPockets
import Cutwidth
import JointGroups
import BranchMetric
import BranchBill
import Portion
import ClippedCount
import Rims
import Intervals
import DeepSpan
import Windows
import GeneralChain
import SimultaneousCaps
import FullProjection
import Cells
import FixedEdges
import GroupRewards
import GroupLifting
import ZoneGroups
import CellCompleteness
import BoundedSearch
import GlobalDecision
import StripGraph
import StripBrick
import StripMatchings
import StripDual
import StripValue
import StripWindows
import StripOptimal
import ShortChanges
import ThreeChanges
import BicliqueGraph
import OrdinaryGrid
import ReductionBrick
import FreeEnds
import PartnerSets
import MiddlePair
import RectangleMatching
import BrickReduction
import BarrierFamily
import DenseFamily
import ShoreFamily
import BarrierCrash
import TightShores
import TightEnds
import StarShore
import BrickCuts
import BrickDual
import GoodRun
import RunLayers
import LayerMetric
import BrickGeometry
import LayerEdges
import ForcedLinks
import Subdivision

set_option pp.universes false

/- Radius, witness and twin reduction -/
#check C3.Witness
#check C3.Score
#check C3.dropIff
#check C3.radiusIff
#check C3.dichotomy
#check C3.budgetIff
#check C3.capInside
#check C3.capLocal
#check C3.capBeta
#check C3.kernelSize
#check C3.smallKernel
#check C3.cappedBound
#check C3.cappedDrop

/- Arbitrary score and cut charges -/
#check C3.weightCount
#check C3.optimalLaminar
#check C3.massTight
#check C3.tripleLimit
#check C3.exclusiveTriple
#check C3.unitTriple

/- Exposed neighbors and split interfaces -/
#check C3.exposedDegree
#check C3.interfaceSize
#check C3.interfaceProduct
#check C3.splitWidth

/- Change of vertex type -/
#check C3.rename
#check C3.edgeEmbedding
#check C3.renameVerts
#check C3.renameSimple
#check C3.renameMatch
#check C3.renamePM
#check C3.unrenamePM
#check C3.renameFC
#check C3.intersectionSize

/- Universal apex and odd columns -/
#check C3.NearScore
#check C3.apexUpper
#check C3.apexCharge
#check C3.coneWithLabel
#check C3.coneInjective
#check C3.coneTheorem
#check C3.globalColumn
#check C3.columnFifteen

/- Integral assignment prices and missing pairs -/
#check C3.cost
#check C3.Priced
#check C3.priceNonneg
#check C3.priceMin
#check C3.tightAssignment
#check C3.pairPrice
#check C3.Cheap
#check C3.coverage

/- Universal rows and real deficient order -/
#check C3.filteredWitness
#check C3.deficientRows
#check C3.deficientRowsWeak
#check C3.regionLimit
#check C3.regionBound

/- Counting distinct projected contacts -/
#check C3.markRow
#check C3.countedContacts
#check C3.project
#check C3.missingOffRows
#check C3.ordinaryMarks
#check C3.portBound
#check C3.rowBound
#check C3.holeRowBound

/- Layered arms and the selected pairs -/
#check C3.Numbering
#check C3.arm
#check C3.fan
#check C3.link
#check C3.arms
#check C3.selected
#check C3.allSelected
#check C3.armMem
#check C3.armTag
#check C3.fanMem
#check C3.fanIn
#check C3.armCount
#check C3.armApart
#check C3.fanCount
#check C3.armsSimple
#check C3.armsSupport
#check C3.armEdge
#check C3.armNext
#check C3.armSucc
#check C3.selectedPM
#check C3.armFC
#check C3.selectedCount
#check C3.chosenMatch
#check C3.freeArm
#check C3.fanBound
#check C3.fanExtend
#check C3.fanFC
#check C3.fanAttain
#check C3.FanLabel
#check C3.armLabel
#check C3.coneSharp
#check C3.fcConnected
#check C3.fcRegion
#check C3.threeArms
#check C3.fifteenSharp

/- Finite matching and price certificates -/
#check C3.readPerfect
#check C3.readHoles
#check C3.allowedInPM
#check C3.rankedConnected
#check C3.checkedElementary
#check C3.halfRows
#check C3.independentRows
#check C3.readPrice
#check C3.scoreWitness
#check C3.attained

/- Sharp deletion classes at score two -/
#check C3.cycleRank
#check C3.eightG
#check C3.eightW
#check C3.eightA
#check C3.eightB
#check C3.eightBest
#check C3.eightPrice
#check C3.eightElementary
#check C3.eightRows
#check C3.eightSharp
#check C3.fiveG
#check C3.fiveW
#check C3.fiveA
#check C3.fiveB
#check C3.fiveBest
#check C3.fivePrice
#check C3.fiveElementary
#check C3.fiveRows
#check C3.fiveSharp

/- An allowed component and an eight-port pocket -/
#check C3.pairExterior
#check C3.confirmPair
#check C3.confirmPorts
#check C3.noExit
#check C3.pairQ
#check C3.eightLinks
#check C3.pocketG
#check C3.pocketW
#check C3.pocketBest
#check C3.linkPrice
#check C3.pocketPerfect
#check C3.eightPocket

/- Six exposed allowed neighbors in the eight-vertex example -/
#check C3.nonadjacentHoles
#check C3.certifyDegree
#check C3.minusPair
#check C3.sixW
#check C3.sixBest
#check C3.sixPMs
#check C3.checkSix
#check C3.noPair
#check C3.degreeCheck
#check C3.sixSharp

/- Large columns in split-free elementary graphs -/
#check C3.B₀
#check C3.width
#check C3.D₀
#check C3.widthsAtTwo
#check C3.copyContact
#check C3.smallColumn
#check C3.outsideBound
#check C3.largeColumn

/- Inclusion tree and rational path metric -/
#check C3.nodesOf
#check C3.Parent
#check C3.nodePoint
#check C3.label
#check C3.along
#check C3.dz
#check C3.adjusted
#check C3.IsLow
#check C3.Routes
#check C3.comparableAt
#check C3.parentUnique
#check C3.labelNode
#check C3.parentPoint
#check C3.dzSelf
#check C3.dzSym
#check C3.dzTriangle
#check C3.dzLabel
#check C3.alongLength
#check C3.crossRoutes
#check C3.adjustedDeletion
#check C3.adjustedEdge
#check C3.edgeSpan

/- High classes, deep edges and centroids -/
#check C3.Avoids
#check C3.HighBranch
#check C3.highBranch
#check C3.avoidsSide
#check C3.deepLow
#check C3.midpointLow
#check C3.avoidsCongr
#check C3.avoidedNode
#check C3.CoreNode
#check C3.coreLow
#check C3.centroidLow

/- End trimming and shallow cut count -/
#check C3.TrimEnd
#check C3.lowCongr
#check C3.trimEnd
#check C3.keptLower
#check C3.closedMass
#check C3.deepCuts
#check C3.shallowCount

/- Nested chains and two surrounding tight interfaces -/
#check C3.Chain
#check C3.jump
#check C3.concat
#check C3.chainMap
#check C3.Shore
#check C3.Fence
#check C3.Guarded
#check C3.BoundedShore
#check C3.splitGuard
#check C3.plainGuard
#check C3.allowedData
#check C3.reverseFence
#check C3.reverseGuard
#check C3.reverseChain
#check C3.fenceWidth
#check C3.guardWidth

/- Recursive lifting of splits and original allowed boundary bounds -/
#check C3.foldBound
#check C3.liftFence
#check C3.liftGuard
#check C3.liftChain
#check C3.SplitFreeCase
#check C3.restore
#check C3.restoreWidth
#check C3.splitFreeOne
#check C3.chainAtOne

/- Exact crossing sets, splicing and conditional overlap vectors -/
#check C3.indices
#check C3.conditional
#check C3.vector
#check C3.indexMem
#check C3.indexBound
#check C3.insideExact
#check C3.exchange
#check C3.exactSplice
#check C3.exchangeOut
#check C3.exchangeIn
#check C3.exchangeOuter
#check C3.checkIndex
#check C3.vecLe
#check C3.leVec
#check C3.conditionalBest
#check C3.scoreVector
#check C3.vecMono
#check C3.vectorStep

/- State bound, spanning tree codes and reward dominance -/
#check C3.states
#check C3.vecOffIndex
#check C3.stateCount
#check C3.shoreCodes
#check C3.codeSize
#check C3.fullBoundary
#check C3.emptyBoundary
#check C3.basisConnected
#check C3.spanningCode
#check C3.dominate

/- Exact vector recurrence and elementary chain test -/
#check C3.advance
#check C3.advanceExact
#check C3.Next
#check C3.Prefix
#check C3.DP
#check C3.prefixPM
#check C3.prefixStep
#check C3.vectorEmpty
#check C3.dpExact
#check C3.chainPrefix
#check C3.ChainTest
#check C3.chainSound
#check C3.chainComplete
#check C3.elementaryTest

/- Simultaneous active component and exterior cut bounds -/
#check C3.cutBalance
#check C3.active
#check C3.activeCount
#check C3.ordinaryBalance
#check C3.activePorts

/- Projection and obligatory rewards with general local caps -/
#check C3.LocalSelection
#check C3.localPocketEdge
#check C3.localPortPattern
#check C3.localPortDisjoint
#check C3.localPortCover
#check C3.projectLocal
#check C3.pricedAllocation
#check C3.PricedTest
#check C3.pricedForward
#check C3.pricedBackward

/- Special pocket count and residual component containment -/
#check C3.supportedPocket
#check C3.connectedIn
#check C3.hitPockets
#check C3.occupied
#check C3.specialPockets
#check C3.hitCount
#check C3.occupiedBound
#check C3.specialBound
#check C3.jointBoundarySize
#check C3.residualPocket
#check C3.isolatedOwner

/- Refinement of the chain to single vertex steps -/
#check C3.HasCutwidth
#check C3.intervalBound
#check C3.unitSteps
#check C3.chainCutwidth
#check C3.allowedCutwidth

/- Joint residual matching tests and unique owners -/
#check C3.touchInternal
#check C3.outsideMate
#check C3.jointPair
#check C3.jointEmpty
#check C3.pocketIsolation

/- Cut coordinates of an omitted branch -/
#check C3.Internal
#check C3.branchCuts
#check C3.AtRim
#check C3.rimIn
#check C3.rimOut
#check C3.cropLoad
#check C3.loadInternal
#check C3.loadExternal

/- Dual cost of removing a branch at a low point -/
#check C3.net
#check C3.toll
#check C3.netGe
#check C3.endpointBill
#check C3.branchBill
#check C3.oddToll
#check C3.branchLower

/- Disjoint branches and the clipped cost identity -/
#check C3.branchUnion
#check C3.removed
#check C3.saving
#check C3.branchDisjoint
#check C3.singleRemoval
#check C3.insideSeparated
#check C3.removeBound
#check C3.clipIdentity

/- Clipped matching inequality in Equation 5 -/
#check C3.netCount
#check C3.savedMass
#check C3.clippedCount

/- Maximal disjoint removals and the four boundary directions -/
#check C3.Side
#check C3.Rim
#check C3.outermost
#check C3.maximalCover
#check C3.maximalVertices
#check C3.sideCompare
#check C3.maximalApart
#check C3.trimRim
#check C3.rimCross
#check C3.crossingCount
#check C3.fourBounds

/- Label bound for an interval of deep shores -/
#check C3.Landscape
#check C3.between
#check C3.deepInfo
#check C3.orderedDeep
#check C3.labelEstimate
#check C3.intervalBounded

/- Deep mass between the two extremes of a routed edge -/
#check C3.deepSpan

/- Bounding mass on both sides of a deep shore -/
#check C3.leftWindow
#check C3.rightWindow
#check C3.massWindow

/- Unconditional chain, allowed cutwidth and elementary test -/
#check C3.deepGuard
#check C3.deepChain
#check C3.positiveSupport
#check C3.splitFreeGeneral
#check C3.boundedChain
#check C3.cutwidthGeneral
#check C3.elementaryTestGeneral

/- Independent component optima and the bounded paid remainder -/
#check C3.ordinary
#check C3.componentCap
#check C3.attainOverlap
#check C3.ordinaryApart
#check C3.coattain
#check C3.totalCaps
#check C3.capScore
#check C3.capPositive
#check C3.fixedPaid
#check C3.paidCount

/- Projection allowing paid edges in other components -/
#check C3.FullPattern
#check C3.fullPair
#check C3.FullSelection
#check C3.fullPocketEdge
#check C3.fullPortPattern
#check C3.fullPortDisjoint
#check C3.fullPortCover
#check C3.projectFull

/- Partition by exclusive pocket membership -/
#check C3.Tracks
#check C3.tracksPM
#check C3.twoEndpoints
#check C3.trackOutside
#check C3.cell
#check C3.cellApart
#check C3.cellTracks
#check C3.tailTracks
#check C3.foot
#check C3.loss
#check C3.lossPM
#check C3.normalTrack
#check C3.clearPockets
#check C3.clearProperties
#check C3.footEdge
#check C3.matchHits

/- Bounded fixed edges and untouched ordinary contacts -/
#check C3.activeFoot
#check C3.locked
#check C3.lockSub
#check C3.footAvoid
#check C3.lockAvoid
#check C3.restTracks
#check C3.normalContact
#check C3.fullActive
#check C3.footSize

/- Obligatory reward assignment and injectivity -/
#check C3.groupMenu
#check C3.obligatory
#check C3.groupPrize
#check C3.available
#check C3.CellTest
#check C3.availableSub
#check C3.menuInside
#check C3.availablePart
#check C3.replaced
#check C3.groupAllocation

/- Joint group realization and local soundness -/
#check C3.mergeGroups
#check C3.cellSound

/- Free matchings on entire residual pocket groups -/
#check C3.rest
#check C3.zone
#check C3.coreZone
#check C3.footSub
#check C3.zoneSub
#check C3.zoneTracks
#check C3.zoneEdge
#check C3.remainingPaid
#check C3.zoneGroup

/- Realizing all mandatory rewards from a witness -/
#check C3.cellComplete

/- Simultaneous global decision on a graph of capped deficiency -/
#check C3.fixedLimit
#check C3.rooted
#check C3.rootedExterior
#check C3.footprints
#check C3.BoundedSearch
#check C3.searchSound
#check C3.searchComplete

/- Strict drop and budget equivalences for all finite simple graphs -/
#check C3.deficitLimit
#check C3.cappedSearch
#check C3.smallCap
#check C3.budgetTest
#check C3.decideBudget
#check C3.dropTest
#check C3.betaViaBoundedGeneral

/- The strip and its ordered positive and negative vertices -/
#check C3.ThreeConnected
#check C3.Brick
#check C3.Rail
#check C3.posV
#check C3.negV
#check C3.posInj
#check C3.negInj
#check C3.posEq
#check C3.negEq
#check C3.posNeg
#check C3.negPos
#check C3.bands
#check C3.stripX
#check C3.location
#check C3.twiceY
#check C3.stripLink
#check C3.permitted
#check C3.strip
#check C3.bandCases
#check C3.negBand
#check C3.posBand
#check C3.bandCard
#check C3.stripOrder
#check C3.stripSimple
#check C3.stripSupport
#check C3.stripAdj
#check C3.bandNP
#check C3.bandPP
#check C3.bandNeighbors

/- Connectivity and two-deletion matchings in the strip -/
#check C3.tripleSurvivor
#check C3.stripThree
#check C3.railPairs
#check C3.railMatching
#check C3.bypass
#check C3.stripDeletePos
#check C3.substituteDeletion
#check C3.stripBicritical
#check C3.stripBrick

/- Explicit near and attaining perfect matchings -/
#check C3.stripW
#check C3.stripNear
#check C3.frontShift
#check C3.stripF
#check C3.stripFull
#check C3.stripAttains

/- Unit gap masses and feasibility of the rational strip dual -/
#check C3.gap
#check C3.gaps
#check C3.stripPot
#check C3.gapCard
#check C3.gapInj
#check C3.gapLocation
#check C3.stripLoad
#check C3.selectedWeight
#check C3.stripDual

/- Exact score two by duality and attainment -/
#check C3.stripValue
#check C3.stripScore

/- Tight cut constraints on consecutive windows -/
#check C3.extendPairs
#check C3.stepPM
#check C3.bridgePM
#check C3.sameSide
#check C3.agrees
#check C3.majorityWindow
#check C3.bridgeSide

/- No nontrivial tight cut and exclusion of score one -/
#check C3.sparseTriple
#check C3.sparseSide
#check C3.sparseBound
#check C3.stripNoSplit
#check C3.stripNoOne

/- Strict drop at radius three and short matching replacements -/
#check C3.Resistant
#check C3.perfectNumber
#check C3.dropThree
#check C3.noPatch
#check C3.edgeDist
#check C3.noFirst
#check C3.noSecond

/- Two displaced pairs and injectivity of partners -/
#check C3.pairDistinct
#check C3.patchThree
#check C3.pmReverse
#check C3.mateExists
#check C3.mateSym
#check C3.mateEq
#check C3.mateMany

/- Padded matrix, ordinary edges and two extra edges -/
#check C3.dim
#check C3.ord
#check C3.redN
#check C3.lows
#check C3.highs
#check C3.chosen
#check C3.redX
#check C3.entry
#check C3.HasAllOnesSquare
#check C3.rectangle
#check C3.linkRC
#check C3.bonus
#check C3.redEdge
#check C3.brickReduction
#check C3.redSimple
#check C3.redSupport
#check C3.redCases
#check C3.rowMem
#check C3.colMem
#check C3.redOrder
#check C3.chosenHigh
#check C3.chosenSize
#check C3.highSize
#check C3.highRange
#check C3.redCross
#check C3.crossOnly
#check C3.highRow
#check C3.highCol
#check C3.allRows
#check C3.allCols

/- Padding equivalence, ordinary completion and connectivity -/
#check C3.paddedSquare
#check C3.grid
#check C3.gridDelete
#check C3.ordinaryFill
#check C3.chooseSurvivor
#check C3.redThree

/- Balanced deletions and bicriticality of the enlarged graph -/
#check C3.gridAdd
#check C3.availableChosen
#check C3.removeExtra
#check C3.balancedFill
#check C3.bonusIndex
#check C3.redBonus
#check C3.gridTwo
#check C3.redBicritical
#check C3.reductionBrick
#check C3.redNumber

/- Free sides and exclusion of both added matching edges -/
#check C3.rowSide
#check C3.colSide
#check C3.sideBalance
#check C3.rowBonusUsed
#check C3.colBonusUsed
#check C3.excludeSame
#check C3.orientHoles
#check C3.excludeBonuses

/- Unrestricted witnesses force the padded missing rectangle -/
#check C3.pool
#check C3.poolSize
#check C3.poolRow
#check C3.poolCol
#check C3.partnerSets
#check C3.missingRectangle

/- Forced middle edge and prescribed bipartite matchings -/
#check C3.forcedMiddle
#check C3.crossFill
#check C3.gridJoin

/- A square gives a resistant matching without fixing opponents -/
#check C3.squareMatching
#check C3.specialMates
#check C3.squareDrop

/- Balanced Biclique equivalence on bricks for both decisions -/
#check C3.strictDrop
#check C3.brickRadiusThree
#check C3.brickReductionIff

/- Odd component families obtained from an incompatible pair -/
#check C3.BarrierFamily
#check C3.oddBudget
#check C3.fullFromNumber
#check C3.blockChange
#check C3.oddClosed
#check C3.familyRest
#check C3.seedFamily

/- Minimal balanced families and realization of every contact -/
#check C3.DenseFamily
#check C3.fewerRows
#check C3.familyDense
#check C3.denseAssign
#check C3.denseSet
#check C3.denseContact

/- A one-sided barrier when a connected cut has no usable edge -/
#check C3.leavesSet
#check C3.tracksOther
#check C3.contactParity
#check C3.hitFromShore
#check C3.touchParity
#check C3.parityClash
#check C3.unsplitRows
#check C3.shoreFamily

/- Bicriticality and three-connectivity exclude the restored barrier -/
#check C3.brickOdd
#check C3.blockRestrict
#check C3.barrierCrash
#check C3.noRowStar

/- Connectivity and shrinking nontrivial tight shores -/
#check C3.fullConnect
#check C3.tightSwap
#check C3.brickPair
#check C3.tightTrack
#check C3.tightConnected
#check C3.smallTight

/- Finding a crossing with connected residual shores -/
#check C3.leafEnd
#check C3.properTight
#check C3.goodEnds

/- Restoring two deleted endpoints or a deleted star -/
#check C3.eraseBarrier
#check C3.uniqueEnds
#check C3.cutStar
#check C3.starKeep
#check C3.starAt
#check C3.starConnected
#check C3.starOther

/- Nontrivial tight cuts are impossible in a three-connected bicritical graph -/
#check C3.starBad
#check C3.brickNoTight
#check C3.brickNoSplit

/- Vertex potential bounds and the deficit inequality in Equation 7 -/
#check C3.avoidTwo
#check C3.brickLower
#check C3.brickBounds
#check C3.heavyShore
#check C3.costly
#check C3.deficitSum

/- Rational mass and slack charges and fourteen consecutive indices -/
#check C3.slot
#check C3.slotSize
#check C3.slotNested
#check C3.goodCount
#check C3.affected
#check C3.firstAffected
#check C3.fourteen

/- Selected two-vertex layers and absence of a separating mass -/
#check C3.units
#check C3.RunCuts
#check C3.extractRun
#check C3.layerSelected
#check C3.layerConstant
#check C3.flatLoad

/- Integer bounds from the rational cut distances -/
#check C3.level
#check C3.levelAt
#check C3.levelEdge
#check C3.Regular
#check C3.Geometry

/- Thirteen regular layers from an unrestricted score-two witness -/
#check C3.layerCosts
#check C3.brickGeometry

/- A low seed and the forced three neighbors -/
#check C3.geoLayer
#check C3.highAt
#check C3.lowAt
#check C3.geoCost
#check C3.gapBypass
#check C3.seedLow
#check C3.lowContacts

/- Propagation across five layers and the two length-three jumps -/
#check C3.propagateLow
#check C3.forceSpan

/- Explicit disjoint paths and the order 8430 ceiling -/
#check C3.shortPath
#check C3.K33Subdivision
#check C3.interiorHigh
#check C3.centralPaths
#check C3.geometrySubdivision
#check C3.brickSubdivision
#check C3.subdivisionFreeCeiling

/- Transitive dependencies -/
#print axioms C3.Witness
#print axioms C3.Score
#print axioms C3.dropIff
#print axioms C3.radiusIff
#print axioms C3.dichotomy
#print axioms C3.budgetIff
#print axioms C3.capInside
#print axioms C3.capLocal
#print axioms C3.capBeta
#print axioms C3.kernelSize
#print axioms C3.smallKernel
#print axioms C3.cappedBound
#print axioms C3.cappedDrop
#print axioms C3.weightCount
#print axioms C3.optimalLaminar
#print axioms C3.massTight
#print axioms C3.tripleLimit
#print axioms C3.exclusiveTriple
#print axioms C3.unitTriple
#print axioms C3.exposedDegree
#print axioms C3.interfaceSize
#print axioms C3.interfaceProduct
#print axioms C3.splitWidth
#print axioms C3.rename
#print axioms C3.edgeEmbedding
#print axioms C3.renameVerts
#print axioms C3.renameSimple
#print axioms C3.renameMatch
#print axioms C3.renamePM
#print axioms C3.unrenamePM
#print axioms C3.renameFC
#print axioms C3.intersectionSize
#print axioms C3.NearScore
#print axioms C3.apexUpper
#print axioms C3.apexCharge
#print axioms C3.coneWithLabel
#print axioms C3.coneInjective
#print axioms C3.coneTheorem
#print axioms C3.globalColumn
#print axioms C3.columnFifteen
#print axioms C3.cost
#print axioms C3.Priced
#print axioms C3.priceNonneg
#print axioms C3.priceMin
#print axioms C3.tightAssignment
#print axioms C3.pairPrice
#print axioms C3.Cheap
#print axioms C3.coverage
#print axioms C3.filteredWitness
#print axioms C3.deficientRows
#print axioms C3.deficientRowsWeak
#print axioms C3.regionLimit
#print axioms C3.regionBound
#print axioms C3.markRow
#print axioms C3.countedContacts
#print axioms C3.project
#print axioms C3.missingOffRows
#print axioms C3.ordinaryMarks
#print axioms C3.portBound
#print axioms C3.rowBound
#print axioms C3.holeRowBound
#print axioms C3.Numbering
#print axioms C3.arm
#print axioms C3.fan
#print axioms C3.link
#print axioms C3.arms
#print axioms C3.selected
#print axioms C3.allSelected
#print axioms C3.armMem
#print axioms C3.armTag
#print axioms C3.fanMem
#print axioms C3.fanIn
#print axioms C3.armCount
#print axioms C3.armApart
#print axioms C3.fanCount
#print axioms C3.armsSimple
#print axioms C3.armsSupport
#print axioms C3.armEdge
#print axioms C3.armNext
#print axioms C3.armSucc
#print axioms C3.selectedPM
#print axioms C3.armFC
#print axioms C3.selectedCount
#print axioms C3.chosenMatch
#print axioms C3.freeArm
#print axioms C3.fanBound
#print axioms C3.fanExtend
#print axioms C3.fanFC
#print axioms C3.fanAttain
#print axioms C3.FanLabel
#print axioms C3.armLabel
#print axioms C3.coneSharp
#print axioms C3.fcConnected
#print axioms C3.fcRegion
#print axioms C3.threeArms
#print axioms C3.fifteenSharp
#print axioms C3.readPerfect
#print axioms C3.readHoles
#print axioms C3.allowedInPM
#print axioms C3.rankedConnected
#print axioms C3.checkedElementary
#print axioms C3.halfRows
#print axioms C3.independentRows
#print axioms C3.readPrice
#print axioms C3.scoreWitness
#print axioms C3.attained
#print axioms C3.cycleRank
#print axioms C3.eightG
#print axioms C3.eightW
#print axioms C3.eightA
#print axioms C3.eightB
#print axioms C3.eightBest
#print axioms C3.eightPrice
#print axioms C3.eightElementary
#print axioms C3.eightRows
#print axioms C3.eightSharp
#print axioms C3.fiveG
#print axioms C3.fiveW
#print axioms C3.fiveA
#print axioms C3.fiveB
#print axioms C3.fiveBest
#print axioms C3.fivePrice
#print axioms C3.fiveElementary
#print axioms C3.fiveRows
#print axioms C3.fiveSharp
#print axioms C3.pairExterior
#print axioms C3.confirmPair
#print axioms C3.confirmPorts
#print axioms C3.noExit
#print axioms C3.pairQ
#print axioms C3.eightLinks
#print axioms C3.pocketG
#print axioms C3.pocketW
#print axioms C3.pocketBest
#print axioms C3.linkPrice
#print axioms C3.pocketPerfect
#print axioms C3.eightPocket
#print axioms C3.nonadjacentHoles
#print axioms C3.certifyDegree
#print axioms C3.minusPair
#print axioms C3.sixW
#print axioms C3.sixBest
#print axioms C3.sixPMs
#print axioms C3.checkSix
#print axioms C3.noPair
#print axioms C3.degreeCheck
#print axioms C3.sixSharp
#print axioms C3.B₀
#print axioms C3.width
#print axioms C3.D₀
#print axioms C3.widthsAtTwo
#print axioms C3.copyContact
#print axioms C3.smallColumn
#print axioms C3.outsideBound
#print axioms C3.largeColumn
#print axioms C3.nodesOf
#print axioms C3.Parent
#print axioms C3.nodePoint
#print axioms C3.label
#print axioms C3.along
#print axioms C3.dz
#print axioms C3.adjusted
#print axioms C3.IsLow
#print axioms C3.Routes
#print axioms C3.comparableAt
#print axioms C3.parentUnique
#print axioms C3.labelNode
#print axioms C3.parentPoint
#print axioms C3.dzSelf
#print axioms C3.dzSym
#print axioms C3.dzTriangle
#print axioms C3.dzLabel
#print axioms C3.alongLength
#print axioms C3.crossRoutes
#print axioms C3.adjustedDeletion
#print axioms C3.adjustedEdge
#print axioms C3.edgeSpan
#print axioms C3.Avoids
#print axioms C3.HighBranch
#print axioms C3.highBranch
#print axioms C3.avoidsSide
#print axioms C3.deepLow
#print axioms C3.midpointLow
#print axioms C3.avoidsCongr
#print axioms C3.avoidedNode
#print axioms C3.CoreNode
#print axioms C3.coreLow
#print axioms C3.centroidLow
#print axioms C3.TrimEnd
#print axioms C3.lowCongr
#print axioms C3.trimEnd
#print axioms C3.keptLower
#print axioms C3.closedMass
#print axioms C3.deepCuts
#print axioms C3.shallowCount
#print axioms C3.Chain
#print axioms C3.jump
#print axioms C3.concat
#print axioms C3.chainMap
#print axioms C3.Shore
#print axioms C3.Fence
#print axioms C3.Guarded
#print axioms C3.BoundedShore
#print axioms C3.splitGuard
#print axioms C3.plainGuard
#print axioms C3.allowedData
#print axioms C3.reverseFence
#print axioms C3.reverseGuard
#print axioms C3.reverseChain
#print axioms C3.fenceWidth
#print axioms C3.guardWidth
#print axioms C3.foldBound
#print axioms C3.liftFence
#print axioms C3.liftGuard
#print axioms C3.liftChain
#print axioms C3.SplitFreeCase
#print axioms C3.restore
#print axioms C3.restoreWidth
#print axioms C3.splitFreeOne
#print axioms C3.chainAtOne
#print axioms C3.indices
#print axioms C3.conditional
#print axioms C3.vector
#print axioms C3.indexMem
#print axioms C3.indexBound
#print axioms C3.insideExact
#print axioms C3.exchange
#print axioms C3.exactSplice
#print axioms C3.exchangeOut
#print axioms C3.exchangeIn
#print axioms C3.exchangeOuter
#print axioms C3.checkIndex
#print axioms C3.vecLe
#print axioms C3.leVec
#print axioms C3.conditionalBest
#print axioms C3.scoreVector
#print axioms C3.vecMono
#print axioms C3.vectorStep
#print axioms C3.states
#print axioms C3.vecOffIndex
#print axioms C3.stateCount
#print axioms C3.shoreCodes
#print axioms C3.codeSize
#print axioms C3.fullBoundary
#print axioms C3.emptyBoundary
#print axioms C3.basisConnected
#print axioms C3.spanningCode
#print axioms C3.dominate
#print axioms C3.advance
#print axioms C3.advanceExact
#print axioms C3.Next
#print axioms C3.Prefix
#print axioms C3.DP
#print axioms C3.prefixPM
#print axioms C3.prefixStep
#print axioms C3.vectorEmpty
#print axioms C3.dpExact
#print axioms C3.chainPrefix
#print axioms C3.ChainTest
#print axioms C3.chainSound
#print axioms C3.chainComplete
#print axioms C3.elementaryTest
#print axioms C3.cutBalance
#print axioms C3.active
#print axioms C3.activeCount
#print axioms C3.ordinaryBalance
#print axioms C3.activePorts
#print axioms C3.LocalSelection
#print axioms C3.localPocketEdge
#print axioms C3.localPortPattern
#print axioms C3.localPortDisjoint
#print axioms C3.localPortCover
#print axioms C3.projectLocal
#print axioms C3.pricedAllocation
#print axioms C3.PricedTest
#print axioms C3.pricedForward
#print axioms C3.pricedBackward
#print axioms C3.supportedPocket
#print axioms C3.connectedIn
#print axioms C3.hitPockets
#print axioms C3.occupied
#print axioms C3.specialPockets
#print axioms C3.hitCount
#print axioms C3.occupiedBound
#print axioms C3.specialBound
#print axioms C3.jointBoundarySize
#print axioms C3.residualPocket
#print axioms C3.isolatedOwner
#print axioms C3.HasCutwidth
#print axioms C3.intervalBound
#print axioms C3.unitSteps
#print axioms C3.chainCutwidth
#print axioms C3.allowedCutwidth
#print axioms C3.touchInternal
#print axioms C3.outsideMate
#print axioms C3.jointPair
#print axioms C3.jointEmpty
#print axioms C3.pocketIsolation
#print axioms C3.Internal
#print axioms C3.branchCuts
#print axioms C3.AtRim
#print axioms C3.rimIn
#print axioms C3.rimOut
#print axioms C3.cropLoad
#print axioms C3.loadInternal
#print axioms C3.loadExternal
#print axioms C3.net
#print axioms C3.toll
#print axioms C3.netGe
#print axioms C3.endpointBill
#print axioms C3.branchBill
#print axioms C3.oddToll
#print axioms C3.branchLower
#print axioms C3.branchUnion
#print axioms C3.removed
#print axioms C3.saving
#print axioms C3.branchDisjoint
#print axioms C3.singleRemoval
#print axioms C3.insideSeparated
#print axioms C3.removeBound
#print axioms C3.clipIdentity
#print axioms C3.netCount
#print axioms C3.savedMass
#print axioms C3.clippedCount
#print axioms C3.Side
#print axioms C3.Rim
#print axioms C3.outermost
#print axioms C3.maximalCover
#print axioms C3.maximalVertices
#print axioms C3.sideCompare
#print axioms C3.maximalApart
#print axioms C3.trimRim
#print axioms C3.rimCross
#print axioms C3.crossingCount
#print axioms C3.fourBounds
#print axioms C3.Landscape
#print axioms C3.between
#print axioms C3.deepInfo
#print axioms C3.orderedDeep
#print axioms C3.labelEstimate
#print axioms C3.intervalBounded
#print axioms C3.deepSpan
#print axioms C3.leftWindow
#print axioms C3.rightWindow
#print axioms C3.massWindow
#print axioms C3.deepGuard
#print axioms C3.deepChain
#print axioms C3.positiveSupport
#print axioms C3.splitFreeGeneral
#print axioms C3.boundedChain
#print axioms C3.cutwidthGeneral
#print axioms C3.elementaryTestGeneral
#print axioms C3.ordinary
#print axioms C3.componentCap
#print axioms C3.attainOverlap
#print axioms C3.ordinaryApart
#print axioms C3.coattain
#print axioms C3.totalCaps
#print axioms C3.capScore
#print axioms C3.capPositive
#print axioms C3.fixedPaid
#print axioms C3.paidCount
#print axioms C3.FullPattern
#print axioms C3.fullPair
#print axioms C3.FullSelection
#print axioms C3.fullPocketEdge
#print axioms C3.fullPortPattern
#print axioms C3.fullPortDisjoint
#print axioms C3.fullPortCover
#print axioms C3.projectFull
#print axioms C3.Tracks
#print axioms C3.tracksPM
#print axioms C3.twoEndpoints
#print axioms C3.trackOutside
#print axioms C3.cell
#print axioms C3.cellApart
#print axioms C3.cellTracks
#print axioms C3.tailTracks
#print axioms C3.foot
#print axioms C3.loss
#print axioms C3.lossPM
#print axioms C3.normalTrack
#print axioms C3.clearPockets
#print axioms C3.clearProperties
#print axioms C3.footEdge
#print axioms C3.matchHits
#print axioms C3.activeFoot
#print axioms C3.locked
#print axioms C3.lockSub
#print axioms C3.footAvoid
#print axioms C3.lockAvoid
#print axioms C3.restTracks
#print axioms C3.normalContact
#print axioms C3.fullActive
#print axioms C3.footSize
#print axioms C3.groupMenu
#print axioms C3.obligatory
#print axioms C3.groupPrize
#print axioms C3.available
#print axioms C3.CellTest
#print axioms C3.availableSub
#print axioms C3.menuInside
#print axioms C3.availablePart
#print axioms C3.replaced
#print axioms C3.groupAllocation
#print axioms C3.mergeGroups
#print axioms C3.cellSound
#print axioms C3.rest
#print axioms C3.zone
#print axioms C3.coreZone
#print axioms C3.footSub
#print axioms C3.zoneSub
#print axioms C3.zoneTracks
#print axioms C3.zoneEdge
#print axioms C3.remainingPaid
#print axioms C3.zoneGroup
#print axioms C3.cellComplete
#print axioms C3.fixedLimit
#print axioms C3.rooted
#print axioms C3.rootedExterior
#print axioms C3.footprints
#print axioms C3.BoundedSearch
#print axioms C3.searchSound
#print axioms C3.searchComplete
#print axioms C3.deficitLimit
#print axioms C3.cappedSearch
#print axioms C3.smallCap
#print axioms C3.budgetTest
#print axioms C3.decideBudget
#print axioms C3.dropTest
#print axioms C3.betaViaBoundedGeneral
#print axioms C3.ThreeConnected
#print axioms C3.Brick
#print axioms C3.Rail
#print axioms C3.posV
#print axioms C3.negV
#print axioms C3.posInj
#print axioms C3.negInj
#print axioms C3.posEq
#print axioms C3.negEq
#print axioms C3.posNeg
#print axioms C3.negPos
#print axioms C3.bands
#print axioms C3.stripX
#print axioms C3.location
#print axioms C3.twiceY
#print axioms C3.stripLink
#print axioms C3.permitted
#print axioms C3.strip
#print axioms C3.bandCases
#print axioms C3.negBand
#print axioms C3.posBand
#print axioms C3.bandCard
#print axioms C3.stripOrder
#print axioms C3.stripSimple
#print axioms C3.stripSupport
#print axioms C3.stripAdj
#print axioms C3.bandNP
#print axioms C3.bandPP
#print axioms C3.bandNeighbors
#print axioms C3.tripleSurvivor
#print axioms C3.stripThree
#print axioms C3.railPairs
#print axioms C3.railMatching
#print axioms C3.bypass
#print axioms C3.stripDeletePos
#print axioms C3.substituteDeletion
#print axioms C3.stripBicritical
#print axioms C3.stripBrick
#print axioms C3.stripW
#print axioms C3.stripNear
#print axioms C3.frontShift
#print axioms C3.stripF
#print axioms C3.stripFull
#print axioms C3.stripAttains
#print axioms C3.gap
#print axioms C3.gaps
#print axioms C3.stripPot
#print axioms C3.gapCard
#print axioms C3.gapInj
#print axioms C3.gapLocation
#print axioms C3.stripLoad
#print axioms C3.selectedWeight
#print axioms C3.stripDual
#print axioms C3.stripValue
#print axioms C3.stripScore
#print axioms C3.extendPairs
#print axioms C3.stepPM
#print axioms C3.bridgePM
#print axioms C3.sameSide
#print axioms C3.agrees
#print axioms C3.majorityWindow
#print axioms C3.bridgeSide
#print axioms C3.sparseTriple
#print axioms C3.sparseSide
#print axioms C3.sparseBound
#print axioms C3.stripNoSplit
#print axioms C3.stripNoOne
#print axioms C3.Resistant
#print axioms C3.perfectNumber
#print axioms C3.dropThree
#print axioms C3.noPatch
#print axioms C3.edgeDist
#print axioms C3.noFirst
#print axioms C3.noSecond
#print axioms C3.pairDistinct
#print axioms C3.patchThree
#print axioms C3.pmReverse
#print axioms C3.mateExists
#print axioms C3.mateSym
#print axioms C3.mateEq
#print axioms C3.mateMany
#print axioms C3.dim
#print axioms C3.ord
#print axioms C3.redN
#print axioms C3.lows
#print axioms C3.highs
#print axioms C3.chosen
#print axioms C3.redX
#print axioms C3.entry
#print axioms C3.HasAllOnesSquare
#print axioms C3.rectangle
#print axioms C3.linkRC
#print axioms C3.bonus
#print axioms C3.redEdge
#print axioms C3.brickReduction
#print axioms C3.redSimple
#print axioms C3.redSupport
#print axioms C3.redCases
#print axioms C3.rowMem
#print axioms C3.colMem
#print axioms C3.redOrder
#print axioms C3.chosenHigh
#print axioms C3.chosenSize
#print axioms C3.highSize
#print axioms C3.highRange
#print axioms C3.redCross
#print axioms C3.crossOnly
#print axioms C3.highRow
#print axioms C3.highCol
#print axioms C3.allRows
#print axioms C3.allCols
#print axioms C3.paddedSquare
#print axioms C3.grid
#print axioms C3.gridDelete
#print axioms C3.ordinaryFill
#print axioms C3.chooseSurvivor
#print axioms C3.redThree
#print axioms C3.gridAdd
#print axioms C3.availableChosen
#print axioms C3.removeExtra
#print axioms C3.balancedFill
#print axioms C3.bonusIndex
#print axioms C3.redBonus
#print axioms C3.gridTwo
#print axioms C3.redBicritical
#print axioms C3.reductionBrick
#print axioms C3.redNumber
#print axioms C3.rowSide
#print axioms C3.colSide
#print axioms C3.sideBalance
#print axioms C3.rowBonusUsed
#print axioms C3.colBonusUsed
#print axioms C3.excludeSame
#print axioms C3.orientHoles
#print axioms C3.excludeBonuses
#print axioms C3.pool
#print axioms C3.poolSize
#print axioms C3.poolRow
#print axioms C3.poolCol
#print axioms C3.partnerSets
#print axioms C3.missingRectangle
#print axioms C3.forcedMiddle
#print axioms C3.crossFill
#print axioms C3.gridJoin
#print axioms C3.squareMatching
#print axioms C3.specialMates
#print axioms C3.squareDrop
#print axioms C3.strictDrop
#print axioms C3.brickRadiusThree
#print axioms C3.brickReductionIff
#print axioms C3.BarrierFamily
#print axioms C3.oddBudget
#print axioms C3.fullFromNumber
#print axioms C3.blockChange
#print axioms C3.oddClosed
#print axioms C3.familyRest
#print axioms C3.seedFamily
#print axioms C3.DenseFamily
#print axioms C3.fewerRows
#print axioms C3.familyDense
#print axioms C3.denseAssign
#print axioms C3.denseSet
#print axioms C3.denseContact
#print axioms C3.leavesSet
#print axioms C3.tracksOther
#print axioms C3.contactParity
#print axioms C3.hitFromShore
#print axioms C3.touchParity
#print axioms C3.parityClash
#print axioms C3.unsplitRows
#print axioms C3.shoreFamily
#print axioms C3.brickOdd
#print axioms C3.blockRestrict
#print axioms C3.barrierCrash
#print axioms C3.noRowStar
#print axioms C3.fullConnect
#print axioms C3.tightSwap
#print axioms C3.brickPair
#print axioms C3.tightTrack
#print axioms C3.tightConnected
#print axioms C3.smallTight
#print axioms C3.leafEnd
#print axioms C3.properTight
#print axioms C3.goodEnds
#print axioms C3.eraseBarrier
#print axioms C3.uniqueEnds
#print axioms C3.cutStar
#print axioms C3.starKeep
#print axioms C3.starAt
#print axioms C3.starConnected
#print axioms C3.starOther
#print axioms C3.starBad
#print axioms C3.brickNoTight
#print axioms C3.brickNoSplit
#print axioms C3.avoidTwo
#print axioms C3.brickLower
#print axioms C3.brickBounds
#print axioms C3.heavyShore
#print axioms C3.costly
#print axioms C3.deficitSum
#print axioms C3.slot
#print axioms C3.slotSize
#print axioms C3.slotNested
#print axioms C3.goodCount
#print axioms C3.affected
#print axioms C3.firstAffected
#print axioms C3.fourteen
#print axioms C3.units
#print axioms C3.RunCuts
#print axioms C3.extractRun
#print axioms C3.layerSelected
#print axioms C3.layerConstant
#print axioms C3.flatLoad
#print axioms C3.level
#print axioms C3.levelAt
#print axioms C3.levelEdge
#print axioms C3.Regular
#print axioms C3.Geometry
#print axioms C3.layerCosts
#print axioms C3.brickGeometry
#print axioms C3.geoLayer
#print axioms C3.highAt
#print axioms C3.lowAt
#print axioms C3.geoCost
#print axioms C3.gapBypass
#print axioms C3.seedLow
#print axioms C3.lowContacts
#print axioms C3.propagateLow
#print axioms C3.forceSpan
#print axioms C3.shortPath
#print axioms C3.K33Subdivision
#print axioms C3.interiorHigh
#print axioms C3.centralPaths
#print axioms C3.geometrySubdivision
#print axioms C3.brickSubdivision
#print axioms C3.subdivisionFreeCeiling
