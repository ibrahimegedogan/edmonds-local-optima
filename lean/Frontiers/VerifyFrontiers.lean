module
import WallCounts
import WallClosure
import WallGraph
import ClosedPart
import RepairLabels
import SCCTransfer
import GuardRouting
import Cloning
import GuardClass
import Guard4
import SparseBounds

set_option pp.universes false

/- Search layers and slack -/
#check Matching.Wall.reserve
#check Matching.Wall.layers
#check Matching.Wall.fronts
#check Matching.Wall.rowBound
#check Matching.Wall.colBound
#check Matching.Wall.deficit

/- Weighted groups and the square criterion -/
#check Matching.Wall.Data
#check Matching.Wall.Data.b
#check Matching.Wall.Data.w
#check Matching.Wall.Data.s
#check Matching.Wall.Data.t
#check Matching.Wall.Data.z
#check Matching.Wall.Data.widths
#check Matching.Wall.Data.wide
#check Matching.Wall.Data.U
#check Matching.Wall.Data.Z
#check Matching.Wall.Data.Base
#check Matching.Wall.Data.V
#check Matching.Wall.Data.D
#check Matching.Wall.Data.H
#check Matching.Wall.Data.baseSize
#check Matching.Wall.Data.size
#check Matching.Wall.Data.dSize
#check Matching.Wall.Data.hSize
#check Matching.Wall.Data.apart
#check Matching.Wall.Data.F
#check Matching.Wall.Data.diag
#check Matching.Wall.Data.toD
#check Matching.Wall.Data.fromH
#check Matching.Wall.Data.group
#check Matching.Wall.Data.groupSize
#check Matching.Wall.Data.selection
#check Matching.Wall.Data.selectionSize
#check Matching.Wall.Data.shut
#check Matching.Wall.Data.digits
#check Matching.Wall.Data.imageGroups
#check Matching.Wall.Data.closure

/- Exact surplus, forced ends, outcomes and residues -/
#check Matching.Wall.Data.O
#check Matching.Wall.Data.L
#check Matching.Wall.Data.R
#check Matching.Wall.Data.E
#check Matching.Wall.Data.graph
#check Matching.Wall.Data.order
#check Matching.Wall.Data.pack
#check Matching.Wall.Data.packCard
#check Matching.Wall.Data.core
#check Matching.Wall.Data.capacity
#check Matching.Wall.Data.packed
#check Matching.Wall.Data.surplus
#check Matching.Wall.Data.perfect
#check Matching.Wall.Data.connected
#check Matching.Wall.Data.exactDegree
#check Matching.Wall.Data.tight
#check Matching.Wall.Data.forced
#check Matching.Wall.Data.extract
#check Matching.Wall.Data.route
#check Matching.Wall.Data.routed
#check Matching.Wall.Data.liftValid
#check Matching.Wall.Data.height
#check Matching.Wall.Data.late
#check Matching.Wall.Data.liftCost
#check Matching.Wall.Data.hardness
#check Matching.Wall.Data.dichotomy
#check Matching.Wall.Data.everyResidue

/- Localization and costs on induced graphs -/
#check Matching.Ball
#check Matching.Ball.mono
#check Matching.Ports.Diagonal
#check Matching.Ports.Closed
#check Matching.Ports.Arc
#check Matching.Ports.region
#check Matching.Ports.inside
#check Matching.Ports.closed
#check Matching.Ports.Defect
#check Matching.Ports.Defect.rowAt
#check Matching.Ports.Defect.colAt
#check Matching.Ports.mates
#check Matching.Ports.noCross
#check Matching.Ports.restrict
#check Matching.Ports.restricted
#check Matching.Ports.pieces
#check Matching.Ports.trip
#check Matching.Ports.cost
#check Matching.Ports.upper
#check Matching.Ports.lower
#check Matching.Ports.subTrip
#check Matching.Ports.preserve
#check Matching.Ports.Defect.exposed
#check Matching.Ports.Defect.globalCost
#check Matching.Ports.induced
#check Matching.Ports.internal
#check Matching.Ports.internalMem
#check Matching.Ports.Defect.internalTrip
#check Matching.Ports.Defect.inducedBlock
#check Matching.Ports.Defect.inducedCost
#check Matching.Ports.feasible
#check Matching.Ports.localization
#check Matching.Ports.fill
#check Matching.Ports.extend
#check Matching.Ports.sameCosts
#check Matching.Ports.distance
#check Matching.Ports.alternative

/- Repair labels -/
#check Matching.Repair.Labels
#check Matching.Repair.Labels.sound
#check Matching.Repair.capped
#check Matching.Repair.dist
#check Matching.Repair.complete
#check Matching.Repair.characterization
#check Matching.Repair.uniqueRow

/- Crossings and additive costs -/
#check Matching.Ports.concatTrip
#check Matching.Ports.crossUpper
#check Matching.Ports.splitTrip
#check Matching.Ports.cutCost
#check Matching.Ports.lowCost
#check Matching.Ports.crossing
#check Matching.Ports.crossPieces
#check Matching.Ports.Ranking
#check Matching.Ports.hasRanking
#check Matching.Ports.Ranking.Suffix
#check Matching.Ports.Ranking.Class
#check Matching.Ports.Ranking.Chain
#check Matching.Ports.Ranking.stationary
#check Matching.Ports.Ranking.internalFeasible
#check Matching.Ports.Ranking.decompose
#check Matching.Ports.Ranking.transfer
#check Matching.Ports.Ranking.Route
#check Matching.Ports.Ranking.route
#check Matching.Ports.Ranking.pad
#check Matching.Ports.Ranking.joinAcross
#check Matching.Ports.Ranking.realize
#check Matching.Ports.Ranking.attainable

/- Guarded graph, uniform bounds, decoding and completion -/
#check Matching.Guard.Formula
#check Matching.Guard.Formula.Sat
#check Matching.Guard.Formula.Three
#check Matching.Guard.Formula.Distinct
#check Matching.Guard.Formula.conflicts
#check Matching.Guard.Formula.Bounded
#check Matching.Guard.Formula.fillersL
#check Matching.Guard.Formula.fillersR
#check Matching.Guard.Formula.D
#check Matching.Guard.Formula.Z
#check Matching.Guard.Formula.Key
#check Matching.Guard.Formula.L
#check Matching.Guard.Formula.R
#check Matching.Guard.Formula.E
#check Matching.Guard.Formula.direct
#check Matching.Guard.Formula.graph
#check Matching.Guard.Formula.balance
#check Matching.Guard.Formula.Near
#check Matching.Guard.Formula.holes
#check Matching.Guard.Formula.Near.size
#check Matching.Guard.Formula.Near.rowMate
#check Matching.Guard.Formula.Near.colMate
#check Matching.Guard.Formula.See
#check Matching.Guard.Formula.hit
#check Matching.Guard.Formula.routes
#check Matching.Guard.Formula.mainRoutes
#check Matching.Guard.Formula.gRoutes
#check Matching.Guard.Formula.viaMain
#check Matching.Guard.Formula.go
#check Matching.Guard.Formula.xRoute
#check Matching.Guard.Formula.shortTail
#check Matching.Guard.Formula.uniform
#check Matching.Guard.Formula.prescribedBound
#check Matching.Guard.Formula.guard4
#check Matching.Guard.Formula.tipRoute
#check Matching.Guard.Formula.endpoints
#check Matching.Guard.Formula.decode
#check Matching.Guard.Formula.sound
#check Matching.Guard.Formula.Choice
#check Matching.Guard.Formula.Mark
#check Matching.Guard.Formula.middle
#check Matching.Guard.Formula.marked
#check Matching.Guard.Formula.Source
#check Matching.Guard.Formula.Keep
#check Matching.Guard.Formula.initial
#check Matching.Guard.Formula.complete

/- Cyclic cloning and occurrence bounds -/
#check Matching.Guard.Formula.rotate
#check Matching.Guard.Formula.rotInj
#check Matching.Guard.Formula.around
#check Matching.Guard.Formula.Fiber
#check Matching.Guard.Formula.numbering
#check Matching.Guard.Formula.turn
#check Matching.Guard.Formula.next
#check Matching.Guard.Formula.nextVar
#check Matching.Guard.Formula.nextAt
#check Matching.Guard.Formula.nextInj
#check Matching.Guard.Formula.propagate
#check Matching.Guard.Formula.Link
#check Matching.Guard.Formula.clone
#check Matching.Guard.Formula.cloneSat
#check Matching.Guard.Formula.cloneDistinct
#check Matching.Guard.Formula.cloneThree
#check Matching.Guard.Formula.cloneBounded

/- Elimination order, excluded bicliques and connectedness -/
#check Matching.Guard.Order
#check Matching.Guard.Order.noK33
#check Matching.Guard.Formula.rankL
#check Matching.Guard.Formula.rankR
#check Matching.Guard.Formula.elimination
#check Matching.Guard.Formula.connected

/- Prescribed and unrestricted reductions -/
#check Matching.Guard.Formula.firstReach
#check Matching.Guard.Formula.early
#check Matching.Guard.Formula.Choice.Good
#check Matching.Guard.Formula.slow
#check Matching.Guard.Formula.choices
#check Matching.Guard.Formula.prescribed
#check Matching.Guard.Formula.hardness
#check Matching.Guard.Formula.exactWorst
#check Matching.Guard.Formula.perfect
#check Matching.Guard.Formula.baseCosts
#check Matching.Guard.Formula.costFive
#check Matching.Guard.Formula.reduction

/- Local completion, four-cycle bound and high girth -/
#check Matching.Sparse.radius
#check Matching.Sparse.window
#check Matching.Sparse.sameReach
#check Matching.Sparse.completion
#check Matching.Sparse.LocalCompletion
#check Matching.Sparse.overlap
#check Matching.Sparse.expansion
#check Matching.Sparse.dense
#check Matching.Sparse.C4FreeUpper
#check Matching.Sparse.underlying
#check Matching.Sparse.HighGirth
#check Matching.Sparse.HighGirthUnique
#check Matching.Sparse.reverseEdge
#check Matching.Sparse.EvenMatched
#check Matching.Sparse.twoMore
#check Matching.Sparse.supportBound
#check Matching.Sparse.toPath
#check Matching.Sparse.fromPath
#check Matching.Sparse.pathCriterion
#check Matching.Sparse.missingEven
#check Matching.Sparse.noShortPath

/- Transitive dependencies -/
#print axioms Matching.Wall.reserve
#print axioms Matching.Wall.layers
#print axioms Matching.Wall.fronts
#print axioms Matching.Wall.rowBound
#print axioms Matching.Wall.colBound
#print axioms Matching.Wall.deficit
#print axioms Matching.Wall.Data
#print axioms Matching.Wall.Data.b
#print axioms Matching.Wall.Data.w
#print axioms Matching.Wall.Data.s
#print axioms Matching.Wall.Data.t
#print axioms Matching.Wall.Data.z
#print axioms Matching.Wall.Data.widths
#print axioms Matching.Wall.Data.wide
#print axioms Matching.Wall.Data.U
#print axioms Matching.Wall.Data.Z
#print axioms Matching.Wall.Data.Base
#print axioms Matching.Wall.Data.V
#print axioms Matching.Wall.Data.D
#print axioms Matching.Wall.Data.H
#print axioms Matching.Wall.Data.baseSize
#print axioms Matching.Wall.Data.size
#print axioms Matching.Wall.Data.dSize
#print axioms Matching.Wall.Data.hSize
#print axioms Matching.Wall.Data.apart
#print axioms Matching.Wall.Data.F
#print axioms Matching.Wall.Data.diag
#print axioms Matching.Wall.Data.toD
#print axioms Matching.Wall.Data.fromH
#print axioms Matching.Wall.Data.group
#print axioms Matching.Wall.Data.groupSize
#print axioms Matching.Wall.Data.selection
#print axioms Matching.Wall.Data.selectionSize
#print axioms Matching.Wall.Data.shut
#print axioms Matching.Wall.Data.digits
#print axioms Matching.Wall.Data.imageGroups
#print axioms Matching.Wall.Data.closure
#print axioms Matching.Wall.Data.O
#print axioms Matching.Wall.Data.L
#print axioms Matching.Wall.Data.R
#print axioms Matching.Wall.Data.E
#print axioms Matching.Wall.Data.graph
#print axioms Matching.Wall.Data.order
#print axioms Matching.Wall.Data.pack
#print axioms Matching.Wall.Data.packCard
#print axioms Matching.Wall.Data.core
#print axioms Matching.Wall.Data.capacity
#print axioms Matching.Wall.Data.packed
#print axioms Matching.Wall.Data.surplus
#print axioms Matching.Wall.Data.perfect
#print axioms Matching.Wall.Data.connected
#print axioms Matching.Wall.Data.exactDegree
#print axioms Matching.Wall.Data.tight
#print axioms Matching.Wall.Data.forced
#print axioms Matching.Wall.Data.extract
#print axioms Matching.Wall.Data.route
#print axioms Matching.Wall.Data.routed
#print axioms Matching.Wall.Data.liftValid
#print axioms Matching.Wall.Data.height
#print axioms Matching.Wall.Data.late
#print axioms Matching.Wall.Data.liftCost
#print axioms Matching.Wall.Data.hardness
#print axioms Matching.Wall.Data.dichotomy
#print axioms Matching.Wall.Data.everyResidue
#print axioms Matching.Ball
#print axioms Matching.Ball.mono
#print axioms Matching.Ports.Diagonal
#print axioms Matching.Ports.Closed
#print axioms Matching.Ports.Arc
#print axioms Matching.Ports.region
#print axioms Matching.Ports.inside
#print axioms Matching.Ports.closed
#print axioms Matching.Ports.Defect
#print axioms Matching.Ports.Defect.rowAt
#print axioms Matching.Ports.Defect.colAt
#print axioms Matching.Ports.mates
#print axioms Matching.Ports.noCross
#print axioms Matching.Ports.restrict
#print axioms Matching.Ports.restricted
#print axioms Matching.Ports.pieces
#print axioms Matching.Ports.trip
#print axioms Matching.Ports.cost
#print axioms Matching.Ports.upper
#print axioms Matching.Ports.lower
#print axioms Matching.Ports.subTrip
#print axioms Matching.Ports.preserve
#print axioms Matching.Ports.Defect.exposed
#print axioms Matching.Ports.Defect.globalCost
#print axioms Matching.Ports.induced
#print axioms Matching.Ports.internal
#print axioms Matching.Ports.internalMem
#print axioms Matching.Ports.Defect.internalTrip
#print axioms Matching.Ports.Defect.inducedBlock
#print axioms Matching.Ports.Defect.inducedCost
#print axioms Matching.Ports.feasible
#print axioms Matching.Ports.localization
#print axioms Matching.Ports.fill
#print axioms Matching.Ports.extend
#print axioms Matching.Ports.sameCosts
#print axioms Matching.Ports.distance
#print axioms Matching.Ports.alternative
#print axioms Matching.Repair.Labels
#print axioms Matching.Repair.Labels.sound
#print axioms Matching.Repair.capped
#print axioms Matching.Repair.dist
#print axioms Matching.Repair.complete
#print axioms Matching.Repair.characterization
#print axioms Matching.Repair.uniqueRow
#print axioms Matching.Ports.concatTrip
#print axioms Matching.Ports.crossUpper
#print axioms Matching.Ports.splitTrip
#print axioms Matching.Ports.cutCost
#print axioms Matching.Ports.lowCost
#print axioms Matching.Ports.crossing
#print axioms Matching.Ports.crossPieces
#print axioms Matching.Ports.Ranking
#print axioms Matching.Ports.hasRanking
#print axioms Matching.Ports.Ranking.Suffix
#print axioms Matching.Ports.Ranking.Class
#print axioms Matching.Ports.Ranking.Chain
#print axioms Matching.Ports.Ranking.stationary
#print axioms Matching.Ports.Ranking.internalFeasible
#print axioms Matching.Ports.Ranking.decompose
#print axioms Matching.Ports.Ranking.transfer
#print axioms Matching.Ports.Ranking.Route
#print axioms Matching.Ports.Ranking.route
#print axioms Matching.Ports.Ranking.pad
#print axioms Matching.Ports.Ranking.joinAcross
#print axioms Matching.Ports.Ranking.realize
#print axioms Matching.Ports.Ranking.attainable
#print axioms Matching.Guard.Formula
#print axioms Matching.Guard.Formula.Sat
#print axioms Matching.Guard.Formula.Three
#print axioms Matching.Guard.Formula.Distinct
#print axioms Matching.Guard.Formula.conflicts
#print axioms Matching.Guard.Formula.Bounded
#print axioms Matching.Guard.Formula.fillersL
#print axioms Matching.Guard.Formula.fillersR
#print axioms Matching.Guard.Formula.D
#print axioms Matching.Guard.Formula.Z
#print axioms Matching.Guard.Formula.Key
#print axioms Matching.Guard.Formula.L
#print axioms Matching.Guard.Formula.R
#print axioms Matching.Guard.Formula.E
#print axioms Matching.Guard.Formula.direct
#print axioms Matching.Guard.Formula.graph
#print axioms Matching.Guard.Formula.balance
#print axioms Matching.Guard.Formula.Near
#print axioms Matching.Guard.Formula.holes
#print axioms Matching.Guard.Formula.Near.size
#print axioms Matching.Guard.Formula.Near.rowMate
#print axioms Matching.Guard.Formula.Near.colMate
#print axioms Matching.Guard.Formula.See
#print axioms Matching.Guard.Formula.hit
#print axioms Matching.Guard.Formula.routes
#print axioms Matching.Guard.Formula.mainRoutes
#print axioms Matching.Guard.Formula.gRoutes
#print axioms Matching.Guard.Formula.viaMain
#print axioms Matching.Guard.Formula.go
#print axioms Matching.Guard.Formula.xRoute
#print axioms Matching.Guard.Formula.shortTail
#print axioms Matching.Guard.Formula.uniform
#print axioms Matching.Guard.Formula.prescribedBound
#print axioms Matching.Guard.Formula.guard4
#print axioms Matching.Guard.Formula.tipRoute
#print axioms Matching.Guard.Formula.endpoints
#print axioms Matching.Guard.Formula.decode
#print axioms Matching.Guard.Formula.sound
#print axioms Matching.Guard.Formula.Choice
#print axioms Matching.Guard.Formula.Mark
#print axioms Matching.Guard.Formula.middle
#print axioms Matching.Guard.Formula.marked
#print axioms Matching.Guard.Formula.Source
#print axioms Matching.Guard.Formula.Keep
#print axioms Matching.Guard.Formula.initial
#print axioms Matching.Guard.Formula.complete
#print axioms Matching.Guard.Formula.rotate
#print axioms Matching.Guard.Formula.rotInj
#print axioms Matching.Guard.Formula.around
#print axioms Matching.Guard.Formula.Fiber
#print axioms Matching.Guard.Formula.numbering
#print axioms Matching.Guard.Formula.turn
#print axioms Matching.Guard.Formula.next
#print axioms Matching.Guard.Formula.nextVar
#print axioms Matching.Guard.Formula.nextAt
#print axioms Matching.Guard.Formula.nextInj
#print axioms Matching.Guard.Formula.propagate
#print axioms Matching.Guard.Formula.Link
#print axioms Matching.Guard.Formula.clone
#print axioms Matching.Guard.Formula.cloneSat
#print axioms Matching.Guard.Formula.cloneDistinct
#print axioms Matching.Guard.Formula.cloneThree
#print axioms Matching.Guard.Formula.cloneBounded
#print axioms Matching.Guard.Order
#print axioms Matching.Guard.Order.noK33
#print axioms Matching.Guard.Formula.rankL
#print axioms Matching.Guard.Formula.rankR
#print axioms Matching.Guard.Formula.elimination
#print axioms Matching.Guard.Formula.connected
#print axioms Matching.Guard.Formula.firstReach
#print axioms Matching.Guard.Formula.early
#print axioms Matching.Guard.Formula.Choice.Good
#print axioms Matching.Guard.Formula.slow
#print axioms Matching.Guard.Formula.choices
#print axioms Matching.Guard.Formula.prescribed
#print axioms Matching.Guard.Formula.hardness
#print axioms Matching.Guard.Formula.exactWorst
#print axioms Matching.Guard.Formula.perfect
#print axioms Matching.Guard.Formula.baseCosts
#print axioms Matching.Guard.Formula.costFive
#print axioms Matching.Guard.Formula.reduction
#print axioms Matching.Sparse.radius
#print axioms Matching.Sparse.window
#print axioms Matching.Sparse.sameReach
#print axioms Matching.Sparse.completion
#print axioms Matching.Sparse.LocalCompletion
#print axioms Matching.Sparse.overlap
#print axioms Matching.Sparse.expansion
#print axioms Matching.Sparse.dense
#print axioms Matching.Sparse.C4FreeUpper
#print axioms Matching.Sparse.underlying
#print axioms Matching.Sparse.HighGirth
#print axioms Matching.Sparse.HighGirthUnique
#print axioms Matching.Sparse.reverseEdge
#print axioms Matching.Sparse.EvenMatched
#print axioms Matching.Sparse.twoMore
#print axioms Matching.Sparse.supportBound
#print axioms Matching.Sparse.toPath
#print axioms Matching.Sparse.fromPath
#print axioms Matching.Sparse.pathCriterion
#print axioms Matching.Sparse.missingEven
#print axioms Matching.Sparse.noShortPath
