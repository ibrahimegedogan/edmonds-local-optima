module
import SimpleRoutes
import BlossomMatching
import NoLeak
import MinorContacts
import PlanarContact
import PathCore
import Completion
import Bags
import SmallBudgets
import RepairCost
import Contraction
import WalkLimits
import WalkExamples
import Extendable
import Family

set_option pp.universes false

/- Simple paths, reversal and splitting -/
#check Blossom.Path
#check Blossom.Path.ends
#check Blossom.Path.turn
#check Blossom.Path.cut
#check Blossom.Path.first
#check Blossom.Path.last

/- Matchings, hole exchanges and separation -/
#check Blossom.Reln
#check Blossom.Valid
#check Blossom.supp
#check Blossom.PM
#check Blossom.except
#check Blossom.Near
#check Blossom.D
#check Blossom.A
#check Blossom.core
#check Blossom.C
#check Blossom.PM.ends
#check Blossom.Near.free
#check Blossom.Near.exposed
#check Blossom.nextCore
#check Blossom.restrict
#check Blossom.join
#check Blossom.Valid.restrictTo
#check Blossom.PM.piece
#check Blossom.PM.combine
#check Blossom.slide
#check Blossom.Near.move
#check Blossom.keepEdge
#check Blossom.separation
#check Blossom.coreClosed
#check Blossom.outsidePM

/- Even prefixes, simple paths and exact costs -/
#check Blossom.Steps
#check Blossom.Aug
#check Blossom.Alternates
#check Blossom.Path.tail
#check Blossom.alternating
#check Blossom.Steps.map
#check Blossom.Layers
#check Blossom.evenPrefixes
#check Blossom.noLeak
#check Blossom.inside
#check Blossom.chainInside
#check Blossom.pathInside
#check Blossom.liftPath
#check Blossom.samePaths
#check Blossom.Short
#check Blossom.ell
#check Blossom.ell_le
#check Blossom.equalCosts
#check Blossom.restriction
#check Blossom.extension
#check Blossom.attainable

/- Connected branch sets and the six-set obstruction -/
#check Blossom.Branch
#check Blossom.Touch
#check Blossom.Triple
#check Blossom.Across
#check Blossom.Minor33
#check Blossom.singleBranch
#check Blossom.interior
#check Blossom.chainConst
#check Blossom.interiorBranch
#check Blossom.Route
#check Blossom.Marked
#check Blossom.Attached
#check Blossom.branches
#check Blossom.threePaths
#check Blossom.blocker
#check Blossom.Route.turn
#check Blossom.Route.split

/- Marked vertices and the contact recurrence -/
#check Blossom.F
#check Blossom.F_one
#check Blossom.contacts
#check Blossom.contact
#check Blossom.turnContact
#check Blossom.pairContacts
#check Blossom.pairBound
#check Blossom.reduceContact
#check Blossom.contactBound
#check Blossom.apexContact

/- Short odd paths, radius and exterior contacts -/
#check Blossom.shortCore
#check Blossom.ports
#check Blossom.wholeRoute
#check Blossom.Within
#check Blossom.shortRadius
#check Blossom.exteriorBound
#check Blossom.Steps.even
#check Blossom.shortPaths
#check Blossom.shortTest

/- Component partition and exact completion tables -/
#check Blossom.Partition
#check Blossom.piece
#check Blossom.Table
#check Blossom.Allocation
#check Blossom.slot
#check Blossom.block
#check Blossom.outside
#check Blossom.internalBlock
#check Blossom.externalBlock
#check Blossom.Feasible
#check Blossom.assign
#check Blossom.assignment
#check Blossom.project
#check Blossom.assemble
#check Blossom.prescribed
#check Blossom.flat
#check Blossom.classOfVertex
#check Blossom.Index
#check Blossom.components
#check Blossom.componentBranch
#check Blossom.boundedTables

/- Table scopes, running intersection and bag size -/
#check Blossom.IncidenceBags
#check Blossom.TableBags
#check Blossom.replaceNode
#check Blossom.expandBags
#check Blossom.inExpansion
#check Blossom.runningIntersection
#check Blossom.replaceBags
#check Blossom.pathCoreBags

/- Budgets one to three and localization at a pivot -/
#check Blossom.two
#check Blossom.conflict
#check Blossom.direct
#check Blossom.twoSteps
#check Blossom.threeSteps
#check Blossom.oneTest
#check Blossom.twoTest
#check Blossom.rectangle
#check Blossom.prune
#check Blossom.deletion
#check Blossom.Within.step
#check Blossom.far
#check Blossom.pivot

/- Minimum perfect matching weight -/
#check Blossom.fresh
#check Blossom.freshEdge
#check Blossom.slidePrice
#check Blossom.closePair
#check Blossom.flipBound
#check Blossom.commonAvoid
#check Blossom.freshSmaller
#check Blossom.follow
#check Blossom.costIdentity
#check Blossom.minimumCost

/- Connectedness, contraction and the torso decomposition -/
#check Blossom.branchConnected
#check Blossom.TreeBags
#check Blossom.active
#check Blossom.link
#check Blossom.incidence
#check Blossom.leftRadius
#check Blossom.incidenceRadius
#check Blossom.incidenceBags
#check Blossom.torso
#check Blossom.torsoBags
#check Blossom.prescribedReduction

/- Lower bounds for false walk decisions -/
#check Blossom.WalkAug
#check Blossom.WalkShort
#check Blossom.Short.walk
#check Blossom.shortWalkSimple
#check Blossom.walkThroughThree
#check Blossom.walkFourCore
#check Blossom.walkTransfer
#check Blossom.longCore
#check Blossom.walkErrorLower
#check Blossom.changedPair
#check Blossom.switchLower

/- Certified ten- and sixteen-vertex examples -/
#check Blossom.Examples.pairs
#check Blossom.Examples.matching
#check Blossom.Examples.walks
#check Blossom.Examples.enumerate
#check Blossom.Examples.edge10
#check Blossom.Examples.ten
#check Blossom.Examples.stem
#check Blossom.Examples.stemNear
#check Blossom.Examples.tenWalks
#check Blossom.Examples.certify
#check Blossom.Examples.firstError
#check Blossom.Examples.edge16
#check Blossom.Examples.sixteen
#check Blossom.Examples.cycleA
#check Blossom.Examples.cycleB
#check Blossom.Examples.nearA
#check Blossom.Examples.nearB
#check Blossom.Examples.cycleWalks
#check Blossom.Examples.exposable
#check Blossom.Examples.coreBound
#check Blossom.Examples.sameCore
#check Blossom.Examples.switchExample

/- One-extendability, order minimality and the eight-vertex graph -/
#check Blossom.EveryEdge
#check Blossom.edgeBound
#check Blossom.smallerOrders
#check Blossom.Examples.first
#check Blossom.Examples.second
#check Blossom.Examples.third
#check Blossom.Examples.holes
#check Blossom.Examples.edge8
#check Blossom.Examples.eight
#check Blossom.Examples.pmEight
#check Blossom.Examples.extendEight
#check Blossom.Examples.eightConnected
#check Blossom.Examples.counterexample

/- Extendability counterexamples for every positive parameter -/
#check Blossom.SizeMatching
#check Blossom.Extendable
#check Blossom.ofSubgraph
#check Blossom.pairSets
#check Blossom.family
#check Blossom.independent
#check Blossom.freeCount
#check Blossom.fill
#check Blossom.allExtend
#check Blossom.familyExtendable
#check Blossom.familyWitness
#check Blossom.allParameters

/- Transitive dependencies -/
#print axioms Blossom.Path
#print axioms Blossom.Path.ends
#print axioms Blossom.Path.turn
#print axioms Blossom.Path.cut
#print axioms Blossom.Path.first
#print axioms Blossom.Path.last
#print axioms Blossom.Reln
#print axioms Blossom.Valid
#print axioms Blossom.supp
#print axioms Blossom.PM
#print axioms Blossom.except
#print axioms Blossom.Near
#print axioms Blossom.D
#print axioms Blossom.A
#print axioms Blossom.core
#print axioms Blossom.C
#print axioms Blossom.PM.ends
#print axioms Blossom.Near.free
#print axioms Blossom.Near.exposed
#print axioms Blossom.nextCore
#print axioms Blossom.restrict
#print axioms Blossom.join
#print axioms Blossom.Valid.restrictTo
#print axioms Blossom.PM.piece
#print axioms Blossom.PM.combine
#print axioms Blossom.slide
#print axioms Blossom.Near.move
#print axioms Blossom.keepEdge
#print axioms Blossom.separation
#print axioms Blossom.coreClosed
#print axioms Blossom.outsidePM
#print axioms Blossom.Steps
#print axioms Blossom.Aug
#print axioms Blossom.Alternates
#print axioms Blossom.Path.tail
#print axioms Blossom.alternating
#print axioms Blossom.Steps.map
#print axioms Blossom.Layers
#print axioms Blossom.evenPrefixes
#print axioms Blossom.noLeak
#print axioms Blossom.inside
#print axioms Blossom.chainInside
#print axioms Blossom.pathInside
#print axioms Blossom.liftPath
#print axioms Blossom.samePaths
#print axioms Blossom.Short
#print axioms Blossom.ell
#print axioms Blossom.ell_le
#print axioms Blossom.equalCosts
#print axioms Blossom.restriction
#print axioms Blossom.extension
#print axioms Blossom.attainable
#print axioms Blossom.Branch
#print axioms Blossom.Touch
#print axioms Blossom.Triple
#print axioms Blossom.Across
#print axioms Blossom.Minor33
#print axioms Blossom.singleBranch
#print axioms Blossom.interior
#print axioms Blossom.chainConst
#print axioms Blossom.interiorBranch
#print axioms Blossom.Route
#print axioms Blossom.Marked
#print axioms Blossom.Attached
#print axioms Blossom.branches
#print axioms Blossom.threePaths
#print axioms Blossom.blocker
#print axioms Blossom.Route.turn
#print axioms Blossom.Route.split
#print axioms Blossom.F
#print axioms Blossom.F_one
#print axioms Blossom.contacts
#print axioms Blossom.contact
#print axioms Blossom.turnContact
#print axioms Blossom.pairContacts
#print axioms Blossom.pairBound
#print axioms Blossom.reduceContact
#print axioms Blossom.contactBound
#print axioms Blossom.apexContact
#print axioms Blossom.shortCore
#print axioms Blossom.ports
#print axioms Blossom.wholeRoute
#print axioms Blossom.Within
#print axioms Blossom.shortRadius
#print axioms Blossom.exteriorBound
#print axioms Blossom.Steps.even
#print axioms Blossom.shortPaths
#print axioms Blossom.shortTest
#print axioms Blossom.Partition
#print axioms Blossom.piece
#print axioms Blossom.Table
#print axioms Blossom.Allocation
#print axioms Blossom.slot
#print axioms Blossom.block
#print axioms Blossom.outside
#print axioms Blossom.internalBlock
#print axioms Blossom.externalBlock
#print axioms Blossom.Feasible
#print axioms Blossom.assign
#print axioms Blossom.assignment
#print axioms Blossom.project
#print axioms Blossom.assemble
#print axioms Blossom.prescribed
#print axioms Blossom.flat
#print axioms Blossom.classOfVertex
#print axioms Blossom.Index
#print axioms Blossom.components
#print axioms Blossom.componentBranch
#print axioms Blossom.boundedTables
#print axioms Blossom.IncidenceBags
#print axioms Blossom.TableBags
#print axioms Blossom.replaceNode
#print axioms Blossom.expandBags
#print axioms Blossom.inExpansion
#print axioms Blossom.runningIntersection
#print axioms Blossom.replaceBags
#print axioms Blossom.pathCoreBags
#print axioms Blossom.two
#print axioms Blossom.conflict
#print axioms Blossom.direct
#print axioms Blossom.twoSteps
#print axioms Blossom.threeSteps
#print axioms Blossom.oneTest
#print axioms Blossom.twoTest
#print axioms Blossom.rectangle
#print axioms Blossom.prune
#print axioms Blossom.deletion
#print axioms Blossom.Within.step
#print axioms Blossom.far
#print axioms Blossom.pivot
#print axioms Blossom.fresh
#print axioms Blossom.freshEdge
#print axioms Blossom.slidePrice
#print axioms Blossom.closePair
#print axioms Blossom.flipBound
#print axioms Blossom.commonAvoid
#print axioms Blossom.freshSmaller
#print axioms Blossom.follow
#print axioms Blossom.costIdentity
#print axioms Blossom.minimumCost
#print axioms Blossom.branchConnected
#print axioms Blossom.TreeBags
#print axioms Blossom.active
#print axioms Blossom.link
#print axioms Blossom.incidence
#print axioms Blossom.leftRadius
#print axioms Blossom.incidenceRadius
#print axioms Blossom.incidenceBags
#print axioms Blossom.torso
#print axioms Blossom.torsoBags
#print axioms Blossom.prescribedReduction
#print axioms Blossom.WalkAug
#print axioms Blossom.WalkShort
#print axioms Blossom.Short.walk
#print axioms Blossom.shortWalkSimple
#print axioms Blossom.walkThroughThree
#print axioms Blossom.walkFourCore
#print axioms Blossom.walkTransfer
#print axioms Blossom.longCore
#print axioms Blossom.walkErrorLower
#print axioms Blossom.changedPair
#print axioms Blossom.switchLower
#print axioms Blossom.Examples.pairs
#print axioms Blossom.Examples.matching
#print axioms Blossom.Examples.walks
#print axioms Blossom.Examples.enumerate
#print axioms Blossom.Examples.edge10
#print axioms Blossom.Examples.ten
#print axioms Blossom.Examples.stem
#print axioms Blossom.Examples.stemNear
#print axioms Blossom.Examples.tenWalks
#print axioms Blossom.Examples.certify
#print axioms Blossom.Examples.firstError
#print axioms Blossom.Examples.edge16
#print axioms Blossom.Examples.sixteen
#print axioms Blossom.Examples.cycleA
#print axioms Blossom.Examples.cycleB
#print axioms Blossom.Examples.nearA
#print axioms Blossom.Examples.nearB
#print axioms Blossom.Examples.cycleWalks
#print axioms Blossom.Examples.exposable
#print axioms Blossom.Examples.coreBound
#print axioms Blossom.Examples.sameCore
#print axioms Blossom.Examples.switchExample
#print axioms Blossom.EveryEdge
#print axioms Blossom.edgeBound
#print axioms Blossom.smallerOrders
#print axioms Blossom.Examples.first
#print axioms Blossom.Examples.second
#print axioms Blossom.Examples.third
#print axioms Blossom.Examples.holes
#print axioms Blossom.Examples.edge8
#print axioms Blossom.Examples.eight
#print axioms Blossom.Examples.pmEight
#print axioms Blossom.Examples.extendEight
#print axioms Blossom.Examples.eightConnected
#print axioms Blossom.Examples.counterexample
#print axioms Blossom.SizeMatching
#print axioms Blossom.Extendable
#print axioms Blossom.ofSubgraph
#print axioms Blossom.pairSets
#print axioms Blossom.family
#print axioms Blossom.independent
#print axioms Blossom.freeCount
#print axioms Blossom.fill
#print axioms Blossom.allExtend
#print axioms Blossom.familyExtendable
#print axioms Blossom.familyWitness
#print axioms Blossom.allParameters
