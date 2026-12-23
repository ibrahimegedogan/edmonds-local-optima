module
import Pairs
import Alternation
import Overlap
import GeneralTop
import Relabel
import TwinKernel
import Levels
import BipartiteFPT
import Peeling
import Intervals
import PathGaps
import ChordPairs
import FlexibleFamily
import IndependentSets
import Candidates
import Pieces
import BipartiteIS
import CliqueGraph
import ComplementClique

set_option pp.universes false

/- Matching primitives and forced edges -/
#check TopEnd.Edges
#check TopEnd.verts
#check TopEnd.memV
#check TopEnd.vmono
#check TopEnd.Match
#check TopEnd.blank
#check TopEnd.Match.part
#check TopEnd.Match.mono
#check TopEnd.Match.count
#check TopEnd.Match.merge
#check TopEnd.Match.separate
#check TopEnd.hit
#check TopEnd.hitSub
#check TopEnd.hitMono
#check TopEnd.hitSelf
#check TopEnd.matchings
#check TopEnd.memM
#check TopEnd.nu
#check TopEnd.Match.le
#check TopEnd.MaxM
#check TopEnd.maximum
#check TopEnd.Allowed
#check TopEnd.Forced
#check TopEnd.degreeOne
#check TopEnd.forcedIff

/- Augmentations, flips and charging -/
#check TopEnd.Aug
#check TopEnd.extract
#check TopEnd.Aug.balance
#check TopEnd.Aug.both
#check TopEnd.Aug.closed
#check TopEnd.Aug.newEdges
#check TopEnd.Aug.ends
#check TopEnd.Aug.connected
#check TopEnd.Aug.flip
#check TopEnd.more
#check TopEnd.chargeAux

/- Local optimality, overlap and lifting -/
#check TopEnd.ell
#check TopEnd.Aug.bound
#check TopEnd.shortest
#check TopEnd.charge
#check TopEnd.charging
#check TopEnd.Local
#check TopEnd.localIff
#check TopEnd.MaxM.localAt
#check TopEnd.forcedSize
#check TopEnd.best
#check TopEnd.bestLe
#check TopEnd.bestGe
#check TopEnd.Step
#check TopEnd.stepExists
#check TopEnd.overlapSum
#check TopEnd.overlap
#check TopEnd.test
#check TopEnd.twoStep
#check TopEnd.R
#check TopEnd.Riff
#check TopEnd.Rle
#check TopEnd.beta
#check TopEnd.attain
#check TopEnd.betaLe
#check TopEnd.liftDrop
#check TopEnd.strictDrop

/- Forbidden edges and the active part -/
#check TopEnd.forb
#check TopEnd.forbLt
#check TopEnd.avoid
#check TopEnd.generalOne
#check TopEnd.active
#check TopEnd.fixed
#check TopEnd.maximumOverlap
#check TopEnd.addPoint
#check TopEnd.additivity
#check TopEnd.meetsCore
#check TopEnd.freeNeighbor

/- Permutations and twin representatives -/
#check TopEnd.relabel
#check TopEnd.relCard
#check TopEnd.relV
#check TopEnd.Match.move
#check TopEnd.relInv
#check TopEnd.relBest
#check TopEnd.Independent
#check TopEnd.useBound
#check TopEnd.adj
#check TopEnd.Simple
#check TopEnd.twins
#check TopEnd.Keep
#check TopEnd.pack

/- Preservation of size, cost and overlap -/
#check TopEnd.trim
#check TopEnd.trimmed
#check TopEnd.stays
#check TopEnd.relCost
#check TopEnd.kernelNu
#check TopEnd.kernelCost
#check TopEnd.twinKernel
#check TopEnd.coreUse
#check TopEnd.coreRepresentatives

/- Bipartite levels and cut accounting -/
#check TopBip.lev
#check TopBip.colLev
#check TopBip.cap
#check TopBip.atMost
#check TopBip.freeRow
#check TopBip.freeCol
#check TopBip.matched
#check TopBip.rise
#check TopBip.downward
#check TopBip.cross
#check TopBip.filtered
#check TopBip.accounting
#check TopBip.equation

/- Forced levels and the flexible part -/
#check TopBip.Forced
#check TopBip.layer
#check TopBip.closedCut
#check TopBip.forcedLevel
#check TopBip.flexible
#check TopBip.forcedBound

/- Shortest chains and reconstruction -/
#check TopBip.Chain
#check TopBip.orderWalk
#check TopBip.Chain.level
#check TopBip.Live
#check TopBip.Leaf
#check TopBip.peel
#check TopBip.outside
#check TopBip.reconstruct
#check TopBip.survives
#check TopBip.initialTwins
#check TopBip.singleStar
#check TopBip.fromCost

/- Path graphs and perfect matchings -/
#check TopEnd.Line.graph
#check TopEnd.Line.graphMem
#check TopEnd.Line.pairMem
#check TopEnd.Line.graphBound
#check TopEnd.Line.bound
#check TopEnd.Line.span
#check TopEnd.Line.graphSub
#check TopEnd.Line.graphMatch
#check TopEnd.Line.graphMax
#check TopEnd.Line.incident
#check TopEnd.Line.clash
#check TopEnd.Line.line
#check TopEnd.Line.odd
#check TopEnd.Line.even
#check TopEnd.Line.diagonal
#check TopEnd.Line.oddCard

/- Parity of runs and overlap on natural vertices -/
#check TopEnd.Line.hole
#check TopEnd.Line.consecutive
#check TopEnd.Line.runPairs
#check TopEnd.Line.gapParity
#check TopEnd.Line.rigid
#check TopEnd.Line.disjointShifts
#check TopEnd.Line.lineMaximum
#check TopEnd.Line.lineLower

/- Chord savings and concrete witnesses -/
#check TopEnd.Line.chords
#check TopEnd.Line.ordered
#check TopEnd.Line.saving
#check TopEnd.Line.pathBase
#check TopEnd.Line.pathSum
#check TopEnd.Line.uniqueRuns
#check TopEnd.Line.chordBase
#check TopEnd.Line.chordOrder
#check TopEnd.Line.splice
#check TopEnd.Line.spliceMax
#check TopEnd.Line.chordEnumeration
#check TopEnd.Line.spliceOverlap
#check TopEnd.Line.chordSaving
#check TopEnd.Line.chordCost
#check TopEnd.Line.repairMono
#check TopEnd.Line.chordObstruction
#check TopEnd.Line.singleChord
#check TopEnd.Line.bridge
#check TopEnd.Line.forwardJump
#check TopEnd.Line.leaflessFour
#check TopEnd.Line.multi
#check TopEnd.Line.multiPM
#check TopEnd.Line.multiMax
#check TopEnd.Line.multiBound
#check TopEnd.Line.multiEight

/- Enumeration of the flexible family -/
#check TopEnd.Line.wires
#check TopEnd.Line.fan
#check TopEnd.Line.old
#check TopEnd.Line.witness
#check TopEnd.Line.choice
#check TopEnd.Line.tile
#check TopEnd.Line.baseline
#check TopEnd.Line.witnessSize
#check TopEnd.Line.tiling
#check TopEnd.Line.allAllowed
#check TopEnd.Line.noForced
#check TopEnd.Line.adj5
#check TopEnd.Line.cycle
#check TopEnd.Line.firstJump
#check TopEnd.Line.afterJump
#check TopEnd.Line.fanEnumeration
#check TopEnd.Line.fanOverlap
#check TopEnd.Line.witnessAllowed
#check TopEnd.Line.fanCost
#check TopEnd.Line.fanR
#check TopEnd.Line.fanOverlapLe
#check TopEnd.Line.fanCount

/- Bipartite independence and Hall tests -/
#check TopIS.nb
#check TopIS.nbSub
#check TopIS.nbMono
#check TopIS.nbUnion
#check TopIS.score
#check TopIS.supermod
#check TopIS.rev
#check TopIS.Indep
#check TopIS.Indep.turn
#check TopIS.Stable
#check TopIS.turn
#check TopIS.family
#check TopIS.memFamily
#check TopIS.alpha
#check TopIS.Indep.le
#check TopIS.maxPair
#check TopIS.alphaTurn
#check TopIS.shore
#check TopIS.has
#check TopIS.gamma
#check TopIS.gammaIff
#check TopIS.Hall
#check TopIS.stableHall
#check TopIS.hallSide
#check TopIS.hallIff
#check TopIS.rest
#check TopIS.complete
#check TopIS.Indep.contained
#check TopIS.completeSize
#check TopIS.isRest

/- Compression and candidate pools -/
#check TopIS.longSide
#check TopIS.subScore
#check TopIS.eqThree
#check TopIS.Least
#check TopIS.leastExists
#check TopIS.compressed
#check TopIS.Blocks
#check TopIS.blockPool
#check TopIS.Listed
#check TopIS.onSide
#check TopIS.candidates

/- Submodular boundaries and bounded unions -/
#check TopIS.System
#check TopIS.bd
#check TopIS.cost
#check TopIS.boundarySub
#check TopIS.Largest
#check TopIS.largest
#check TopIS.strictBranch
#check TopIS.Piece
#check TopIS.pieceSpec
#check TopIS.insideBest
#check TopIS.growInside
#check TopIS.boundaryUnion
#check TopIS.unionIff

/- Deficient regions and Hall certificates -/
#check TopIS.closure
#check TopIS.systemOf
#check TopIS.inU
#check TopIS.reachedRow
#check TopIS.reachedCol
#check TopIS.restrictCount
#check TopIS.restrictIff
#check TopIS.deficiency
#check TopIS.loss
#check TopIS.boundaryIff
#check TopIS.hallCertificates

/- Construction of the reduction -/
#check TopIS.Reduction.Left
#check TopIS.Reduction.Right
#check TopIS.Reduction.co
#check TopIS.Reduction.pad
#check TopIS.Reduction.v
#check TopIS.Reduction.a
#check TopIS.Reduction.left
#check TopIS.Reduction.right
#check TopIS.Reduction.label
#check TopIS.Reduction.graph
#check TopIS.Reduction.Clique
#check TopIS.Reduction.formula
#check TopIS.Reduction.big
#check TopIS.Reduction.sizes
#check TopIS.Reduction.privateOnly
#check TopIS.Reduction.independence
#check TopIS.Reduction.sole
#check TopIS.Reduction.lost
#check TopIS.Reduction.lostCount

/- Equivalence with the complement of Clique -/
#check TopIS.Reduction.tally
#check TopIS.Reduction.makeOmission
#check TopIS.Reduction.hallClique
#check TopIS.Reduction.emptyStable
#check TopIS.Reduction.complementClique

/- Transitive dependencies -/
#print axioms TopEnd.Edges
#print axioms TopEnd.verts
#print axioms TopEnd.memV
#print axioms TopEnd.vmono
#print axioms TopEnd.Match
#print axioms TopEnd.blank
#print axioms TopEnd.Match.part
#print axioms TopEnd.Match.mono
#print axioms TopEnd.Match.count
#print axioms TopEnd.Match.merge
#print axioms TopEnd.Match.separate
#print axioms TopEnd.hit
#print axioms TopEnd.hitSub
#print axioms TopEnd.hitMono
#print axioms TopEnd.hitSelf
#print axioms TopEnd.matchings
#print axioms TopEnd.memM
#print axioms TopEnd.nu
#print axioms TopEnd.Match.le
#print axioms TopEnd.MaxM
#print axioms TopEnd.maximum
#print axioms TopEnd.Allowed
#print axioms TopEnd.Forced
#print axioms TopEnd.degreeOne
#print axioms TopEnd.forcedIff
#print axioms TopEnd.Aug
#print axioms TopEnd.extract
#print axioms TopEnd.Aug.balance
#print axioms TopEnd.Aug.both
#print axioms TopEnd.Aug.closed
#print axioms TopEnd.Aug.newEdges
#print axioms TopEnd.Aug.ends
#print axioms TopEnd.Aug.connected
#print axioms TopEnd.Aug.flip
#print axioms TopEnd.more
#print axioms TopEnd.chargeAux
#print axioms TopEnd.ell
#print axioms TopEnd.Aug.bound
#print axioms TopEnd.shortest
#print axioms TopEnd.charge
#print axioms TopEnd.charging
#print axioms TopEnd.Local
#print axioms TopEnd.localIff
#print axioms TopEnd.MaxM.localAt
#print axioms TopEnd.forcedSize
#print axioms TopEnd.best
#print axioms TopEnd.bestLe
#print axioms TopEnd.bestGe
#print axioms TopEnd.Step
#print axioms TopEnd.stepExists
#print axioms TopEnd.overlapSum
#print axioms TopEnd.overlap
#print axioms TopEnd.test
#print axioms TopEnd.twoStep
#print axioms TopEnd.R
#print axioms TopEnd.Riff
#print axioms TopEnd.Rle
#print axioms TopEnd.beta
#print axioms TopEnd.attain
#print axioms TopEnd.betaLe
#print axioms TopEnd.liftDrop
#print axioms TopEnd.strictDrop
#print axioms TopEnd.forb
#print axioms TopEnd.forbLt
#print axioms TopEnd.avoid
#print axioms TopEnd.generalOne
#print axioms TopEnd.active
#print axioms TopEnd.fixed
#print axioms TopEnd.maximumOverlap
#print axioms TopEnd.addPoint
#print axioms TopEnd.additivity
#print axioms TopEnd.meetsCore
#print axioms TopEnd.freeNeighbor
#print axioms TopEnd.relabel
#print axioms TopEnd.relCard
#print axioms TopEnd.relV
#print axioms TopEnd.Match.move
#print axioms TopEnd.relInv
#print axioms TopEnd.relBest
#print axioms TopEnd.Independent
#print axioms TopEnd.useBound
#print axioms TopEnd.adj
#print axioms TopEnd.Simple
#print axioms TopEnd.twins
#print axioms TopEnd.Keep
#print axioms TopEnd.pack
#print axioms TopEnd.trim
#print axioms TopEnd.trimmed
#print axioms TopEnd.stays
#print axioms TopEnd.relCost
#print axioms TopEnd.kernelNu
#print axioms TopEnd.kernelCost
#print axioms TopEnd.twinKernel
#print axioms TopEnd.coreUse
#print axioms TopEnd.coreRepresentatives
#print axioms TopBip.lev
#print axioms TopBip.colLev
#print axioms TopBip.cap
#print axioms TopBip.atMost
#print axioms TopBip.freeRow
#print axioms TopBip.freeCol
#print axioms TopBip.matched
#print axioms TopBip.rise
#print axioms TopBip.downward
#print axioms TopBip.cross
#print axioms TopBip.filtered
#print axioms TopBip.accounting
#print axioms TopBip.equation
#print axioms TopBip.Forced
#print axioms TopBip.layer
#print axioms TopBip.closedCut
#print axioms TopBip.forcedLevel
#print axioms TopBip.flexible
#print axioms TopBip.forcedBound
#print axioms TopBip.Chain
#print axioms TopBip.orderWalk
#print axioms TopBip.Chain.level
#print axioms TopBip.Live
#print axioms TopBip.Leaf
#print axioms TopBip.peel
#print axioms TopBip.outside
#print axioms TopBip.reconstruct
#print axioms TopBip.survives
#print axioms TopBip.initialTwins
#print axioms TopBip.singleStar
#print axioms TopBip.fromCost
#print axioms TopEnd.Line.graph
#print axioms TopEnd.Line.graphMem
#print axioms TopEnd.Line.pairMem
#print axioms TopEnd.Line.graphBound
#print axioms TopEnd.Line.bound
#print axioms TopEnd.Line.span
#print axioms TopEnd.Line.graphSub
#print axioms TopEnd.Line.graphMatch
#print axioms TopEnd.Line.graphMax
#print axioms TopEnd.Line.incident
#print axioms TopEnd.Line.clash
#print axioms TopEnd.Line.line
#print axioms TopEnd.Line.odd
#print axioms TopEnd.Line.even
#print axioms TopEnd.Line.diagonal
#print axioms TopEnd.Line.oddCard
#print axioms TopEnd.Line.hole
#print axioms TopEnd.Line.consecutive
#print axioms TopEnd.Line.runPairs
#print axioms TopEnd.Line.gapParity
#print axioms TopEnd.Line.rigid
#print axioms TopEnd.Line.disjointShifts
#print axioms TopEnd.Line.lineMaximum
#print axioms TopEnd.Line.lineLower
#print axioms TopEnd.Line.chords
#print axioms TopEnd.Line.ordered
#print axioms TopEnd.Line.saving
#print axioms TopEnd.Line.pathBase
#print axioms TopEnd.Line.pathSum
#print axioms TopEnd.Line.uniqueRuns
#print axioms TopEnd.Line.chordBase
#print axioms TopEnd.Line.chordOrder
#print axioms TopEnd.Line.splice
#print axioms TopEnd.Line.spliceMax
#print axioms TopEnd.Line.chordEnumeration
#print axioms TopEnd.Line.spliceOverlap
#print axioms TopEnd.Line.chordSaving
#print axioms TopEnd.Line.chordCost
#print axioms TopEnd.Line.repairMono
#print axioms TopEnd.Line.chordObstruction
#print axioms TopEnd.Line.singleChord
#print axioms TopEnd.Line.bridge
#print axioms TopEnd.Line.forwardJump
#print axioms TopEnd.Line.leaflessFour
#print axioms TopEnd.Line.multi
#print axioms TopEnd.Line.multiPM
#print axioms TopEnd.Line.multiMax
#print axioms TopEnd.Line.multiBound
#print axioms TopEnd.Line.multiEight
#print axioms TopEnd.Line.wires
#print axioms TopEnd.Line.fan
#print axioms TopEnd.Line.old
#print axioms TopEnd.Line.witness
#print axioms TopEnd.Line.choice
#print axioms TopEnd.Line.tile
#print axioms TopEnd.Line.baseline
#print axioms TopEnd.Line.witnessSize
#print axioms TopEnd.Line.tiling
#print axioms TopEnd.Line.allAllowed
#print axioms TopEnd.Line.noForced
#print axioms TopEnd.Line.adj5
#print axioms TopEnd.Line.cycle
#print axioms TopEnd.Line.firstJump
#print axioms TopEnd.Line.afterJump
#print axioms TopEnd.Line.fanEnumeration
#print axioms TopEnd.Line.fanOverlap
#print axioms TopEnd.Line.witnessAllowed
#print axioms TopEnd.Line.fanCost
#print axioms TopEnd.Line.fanR
#print axioms TopEnd.Line.fanOverlapLe
#print axioms TopEnd.Line.fanCount
#print axioms TopIS.nb
#print axioms TopIS.nbSub
#print axioms TopIS.nbMono
#print axioms TopIS.nbUnion
#print axioms TopIS.score
#print axioms TopIS.supermod
#print axioms TopIS.rev
#print axioms TopIS.Indep
#print axioms TopIS.Indep.turn
#print axioms TopIS.Stable
#print axioms TopIS.turn
#print axioms TopIS.family
#print axioms TopIS.memFamily
#print axioms TopIS.alpha
#print axioms TopIS.Indep.le
#print axioms TopIS.maxPair
#print axioms TopIS.alphaTurn
#print axioms TopIS.shore
#print axioms TopIS.has
#print axioms TopIS.gamma
#print axioms TopIS.gammaIff
#print axioms TopIS.Hall
#print axioms TopIS.stableHall
#print axioms TopIS.hallSide
#print axioms TopIS.hallIff
#print axioms TopIS.rest
#print axioms TopIS.complete
#print axioms TopIS.Indep.contained
#print axioms TopIS.completeSize
#print axioms TopIS.isRest
#print axioms TopIS.longSide
#print axioms TopIS.subScore
#print axioms TopIS.eqThree
#print axioms TopIS.Least
#print axioms TopIS.leastExists
#print axioms TopIS.compressed
#print axioms TopIS.Blocks
#print axioms TopIS.blockPool
#print axioms TopIS.Listed
#print axioms TopIS.onSide
#print axioms TopIS.candidates
#print axioms TopIS.System
#print axioms TopIS.bd
#print axioms TopIS.cost
#print axioms TopIS.boundarySub
#print axioms TopIS.Largest
#print axioms TopIS.largest
#print axioms TopIS.strictBranch
#print axioms TopIS.Piece
#print axioms TopIS.pieceSpec
#print axioms TopIS.insideBest
#print axioms TopIS.growInside
#print axioms TopIS.boundaryUnion
#print axioms TopIS.unionIff
#print axioms TopIS.closure
#print axioms TopIS.systemOf
#print axioms TopIS.inU
#print axioms TopIS.reachedRow
#print axioms TopIS.reachedCol
#print axioms TopIS.restrictCount
#print axioms TopIS.restrictIff
#print axioms TopIS.deficiency
#print axioms TopIS.loss
#print axioms TopIS.boundaryIff
#print axioms TopIS.hallCertificates
#print axioms TopIS.Reduction.Left
#print axioms TopIS.Reduction.Right
#print axioms TopIS.Reduction.co
#print axioms TopIS.Reduction.pad
#print axioms TopIS.Reduction.v
#print axioms TopIS.Reduction.a
#print axioms TopIS.Reduction.left
#print axioms TopIS.Reduction.right
#print axioms TopIS.Reduction.label
#print axioms TopIS.Reduction.graph
#print axioms TopIS.Reduction.Clique
#print axioms TopIS.Reduction.formula
#print axioms TopIS.Reduction.big
#print axioms TopIS.Reduction.sizes
#print axioms TopIS.Reduction.privateOnly
#print axioms TopIS.Reduction.independence
#print axioms TopIS.Reduction.sole
#print axioms TopIS.Reduction.lost
#print axioms TopIS.Reduction.lostCount
#print axioms TopIS.Reduction.tally
#print axioms TopIS.Reduction.makeOmission
#print axioms TopIS.Reduction.hallClique
#print axioms TopIS.Reduction.emptyStable
#print axioms TopIS.Reduction.complementClique
