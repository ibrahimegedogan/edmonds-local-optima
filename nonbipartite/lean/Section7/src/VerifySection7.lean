module
import SplitGrid
import GridRoutes
import GridEmbedding
import GridBall
import WeightedCentroid
import MatchingLinks
import Mimicking
import ArmChoices

set_option pp.universes false

/- Split vertices, terminals and the necessary count -/
#check Blossom.Grid.Site
#check Blossom.Grid.tip
#check Blossom.Grid.K
#check Blossom.Grid.pins
#check Blossom.Grid.target
#check Blossom.Grid.out
#check Blossom.Grid.wire
#check Blossom.Grid.polar
#check Blossom.Grid.network
#check Blossom.Grid.targetCell
#check Blossom.Grid.targetArm
#check Blossom.Grid.pinCard
#check Blossom.Grid.pinDisjoint
#check Blossom.Grid.orient
#check Blossom.Grid.shoreCount
#check Blossom.Grid.necessary

/- Disjoint routes and a matching for every balanced choice -/
#check Blossom.Grid.Routing
#check Blossom.Grid.lane
#check Blossom.Grid.track
#check Blossom.Grid.level
#check Blossom.Grid.separate
#check Blossom.Grid.uniqueLevel
#check Blossom.Grid.neighbor
#check Blossom.Grid.atLevel
#check Blossom.Grid.forward
#check Blossom.Grid.backward
#check Blossom.Grid.flow
#check Blossom.Grid.flowRight
#check Blossom.Grid.flowLeft
#check Blossom.Grid.routed
#check Blossom.Grid.signature

/- The ambient graph, perfect matching and Gallai–Edmonds sets -/
#check Blossom.Grid.Frame
#check Blossom.Grid.frameNe
#check Blossom.Grid.ambient
#check Blossom.Grid.frameEdge
#check Blossom.Grid.mono
#check Blossom.Grid.pmMap
#check Blossom.Grid.noFrame
#check Blossom.Grid.embeddedSignature
#check Blossom.Grid.arms
#check Blossom.Grid.armsPM
#check Blossom.Grid.tailPM
#check Blossom.Grid.nearBase
#check Blossom.Grid.ambientPM
#check Blossom.Grid.baseAdj
#check Blossom.Grid.Dbase
#check Blossom.Grid.Abase
#check Blossom.Grid.Cbase

/- Distances, connectedness and the exact boundary -/
#check Blossom.Grid.depth
#check Blossom.Grid.wireDepth
#check Blossom.Grid.frameDepth
#check Blossom.Grid.edgeDepth
#check Blossom.Grid.depthBound
#check Blossom.Grid.armPath
#check Blossom.Grid.ball
#check Blossom.Grid.armInside
#check Blossom.Grid.terminalDistance
#check Blossom.Grid.exterior
#check Blossom.Grid.gridBranch
#check Blossom.Grid.touches
#check Blossom.Grid.boundary
#check Blossom.Grid.boundarySize
#check Blossom.Grid.closedGrid
#check Blossom.Grid.actualComponent
#check Blossom.Grid.triangle

/- Weighted tree centroid and terminal separation -/
#check Blossom.Separator.side
#check Blossom.Separator.away
#check Blossom.Separator.crossing
#check Blossom.Separator.directions
#check Blossom.Separator.sameDirection
#check Blossom.Separator.hasDirection
#check Blossom.Separator.shorter
#check Blossom.Separator.centroid
#check Blossom.Separator.bagSeparator
#check Blossom.Separator.grouping
#check Blossom.Separator.splitLabels

/- Matching components, separator capacity and treewidth -/
#check Blossom.Separator.accepts
#check Blossom.Separator.Balanced
#check Blossom.Separator.overlay
#check Blossom.Separator.baseMatching
#check Blossom.Separator.localBalance
#check Blossom.Separator.leaves
#check Blossom.Separator.mate
#check Blossom.Separator.paired
#check Blossom.Separator.componentEnds
#check Blossom.Separator.linked
#check Blossom.Separator.capacity
#check Blossom.Separator.widthBound
#check Blossom.Separator.treewidth
#check Blossom.Separator.treewidthBound

/- The terminal relation and all exact replacements -/
#check Blossom.Grid.subsetTest
#check Blossom.Grid.decode
#check Blossom.Grid.balancedPins
#check Blossom.Grid.gridSignature
#check Blossom.Grid.exteriorSignature
#check Blossom.Grid.Mimics
#check Blossom.Grid.mimickingBound

/- Accessible requests, grid order and the combined result -/
#check Blossom.Grid.Paired
#check Blossom.Grid.available
#check Blossom.Grid.sends
#check Blossom.Grid.send
#check Blossom.Grid.sendSpec
#check Blossom.Grid.sent
#check Blossom.Grid.received
#check Blossom.Grid.selection
#check Blossom.Grid.armChoice
#check Blossom.Grid.reserve
#check Blossom.Grid.reserved
#check Blossom.Grid.armChoices
#check Blossom.Grid.accessible
#check Blossom.Grid.prefixPairs
#check Blossom.Grid.splitOrder
#check Blossom.Grid.sectionSeven

/- Transitive dependencies -/
#print axioms Blossom.Grid.Site
#print axioms Blossom.Grid.tip
#print axioms Blossom.Grid.K
#print axioms Blossom.Grid.pins
#print axioms Blossom.Grid.target
#print axioms Blossom.Grid.out
#print axioms Blossom.Grid.wire
#print axioms Blossom.Grid.polar
#print axioms Blossom.Grid.network
#print axioms Blossom.Grid.targetCell
#print axioms Blossom.Grid.targetArm
#print axioms Blossom.Grid.pinCard
#print axioms Blossom.Grid.pinDisjoint
#print axioms Blossom.Grid.orient
#print axioms Blossom.Grid.shoreCount
#print axioms Blossom.Grid.necessary
#print axioms Blossom.Grid.Routing
#print axioms Blossom.Grid.lane
#print axioms Blossom.Grid.track
#print axioms Blossom.Grid.level
#print axioms Blossom.Grid.separate
#print axioms Blossom.Grid.uniqueLevel
#print axioms Blossom.Grid.neighbor
#print axioms Blossom.Grid.atLevel
#print axioms Blossom.Grid.forward
#print axioms Blossom.Grid.backward
#print axioms Blossom.Grid.flow
#print axioms Blossom.Grid.flowRight
#print axioms Blossom.Grid.flowLeft
#print axioms Blossom.Grid.routed
#print axioms Blossom.Grid.signature
#print axioms Blossom.Grid.Frame
#print axioms Blossom.Grid.frameNe
#print axioms Blossom.Grid.ambient
#print axioms Blossom.Grid.frameEdge
#print axioms Blossom.Grid.mono
#print axioms Blossom.Grid.pmMap
#print axioms Blossom.Grid.noFrame
#print axioms Blossom.Grid.embeddedSignature
#print axioms Blossom.Grid.arms
#print axioms Blossom.Grid.armsPM
#print axioms Blossom.Grid.tailPM
#print axioms Blossom.Grid.nearBase
#print axioms Blossom.Grid.ambientPM
#print axioms Blossom.Grid.baseAdj
#print axioms Blossom.Grid.Dbase
#print axioms Blossom.Grid.Abase
#print axioms Blossom.Grid.Cbase
#print axioms Blossom.Grid.depth
#print axioms Blossom.Grid.wireDepth
#print axioms Blossom.Grid.frameDepth
#print axioms Blossom.Grid.edgeDepth
#print axioms Blossom.Grid.depthBound
#print axioms Blossom.Grid.armPath
#print axioms Blossom.Grid.ball
#print axioms Blossom.Grid.armInside
#print axioms Blossom.Grid.terminalDistance
#print axioms Blossom.Grid.exterior
#print axioms Blossom.Grid.gridBranch
#print axioms Blossom.Grid.touches
#print axioms Blossom.Grid.boundary
#print axioms Blossom.Grid.boundarySize
#print axioms Blossom.Grid.closedGrid
#print axioms Blossom.Grid.actualComponent
#print axioms Blossom.Grid.triangle
#print axioms Blossom.Separator.side
#print axioms Blossom.Separator.away
#print axioms Blossom.Separator.crossing
#print axioms Blossom.Separator.directions
#print axioms Blossom.Separator.sameDirection
#print axioms Blossom.Separator.hasDirection
#print axioms Blossom.Separator.shorter
#print axioms Blossom.Separator.centroid
#print axioms Blossom.Separator.bagSeparator
#print axioms Blossom.Separator.grouping
#print axioms Blossom.Separator.splitLabels
#print axioms Blossom.Separator.accepts
#print axioms Blossom.Separator.Balanced
#print axioms Blossom.Separator.overlay
#print axioms Blossom.Separator.baseMatching
#print axioms Blossom.Separator.localBalance
#print axioms Blossom.Separator.leaves
#print axioms Blossom.Separator.mate
#print axioms Blossom.Separator.paired
#print axioms Blossom.Separator.componentEnds
#print axioms Blossom.Separator.linked
#print axioms Blossom.Separator.capacity
#print axioms Blossom.Separator.widthBound
#print axioms Blossom.Separator.treewidth
#print axioms Blossom.Separator.treewidthBound
#print axioms Blossom.Grid.subsetTest
#print axioms Blossom.Grid.decode
#print axioms Blossom.Grid.balancedPins
#print axioms Blossom.Grid.gridSignature
#print axioms Blossom.Grid.exteriorSignature
#print axioms Blossom.Grid.Mimics
#print axioms Blossom.Grid.mimickingBound
#print axioms Blossom.Grid.Paired
#print axioms Blossom.Grid.available
#print axioms Blossom.Grid.sends
#print axioms Blossom.Grid.send
#print axioms Blossom.Grid.sendSpec
#print axioms Blossom.Grid.sent
#print axioms Blossom.Grid.received
#print axioms Blossom.Grid.selection
#print axioms Blossom.Grid.armChoice
#print axioms Blossom.Grid.reserve
#print axioms Blossom.Grid.reserved
#print axioms Blossom.Grid.armChoices
#print axioms Blossom.Grid.accessible
#print axioms Blossom.Grid.prefixPairs
#print axioms Blossom.Grid.splitOrder
#print axioms Blossom.Grid.sectionSeven
