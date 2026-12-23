module
import Defs
import PrivatePath
import ShortestAug
import Layers
import Reduced
import Witness
import MainConstruction
import VaryingGap
import Subdivision
import ColorClasses
import BColoring
import Bounds
import Consequences

/- Every authored theorem, grouped by manuscript topic. -/
set_option pp.universes false

/- Graphs, paths, replacement and extremal quantities -/
#check Matching.mem_rows
#check Matching.mem_cols
#check Matching.row
#check Matching.col
#check Matching.empty_valid
#check Matching.Valid.sub
#check Matching.Valid.nr
#check Matching.Valid.nc
#check Matching.Valid.join
#check Matching.one
#check Matching.Valid.add
#check Matching.Walk.start
#check Matching.Walk.suffix
#check Matching.Walk.next
#check Matching.Walk.prev
#check Matching.Walk.minimal
#check Matching.short_walk
#check Matching.flip_spec
#check Matching.Reach.mono
#check Matching.Reach.finish
#check Matching.Reach.hit
#check Matching.Short.mono
#check Matching.short_iff
#check Matching.no_zero
#check Matching.Local.cover
#check Matching.Valid.fr
#check Matching.Valid.fc
#check Matching.Valid.cut
#check Matching.paid_step
#check Matching.Local.charge
#check Matching.replacement_iff
#check Matching.diff_count
#check Matching.removal_iff
#check Matching.ell_le
#check Matching.local_iff
#check Matching.hasLocal
#check Matching.mem_family
#check Matching.Valid.le
#check Matching.maximum
#check Matching.minimum
#check Matching.Local.le
#check Matching.beta_le_nu
#check Matching.Valid.optimal
#check Matching.Valid.ell_top

/- Private paths and the minimum-size identity -/
#check Matching.mem_pairs
#check Matching.local_intro
#check Matching.Valid.full
#check Matching.Valid.sizes
#check Matching.PrivatePath.proj
#check Matching.PrivatePath.project_valid
#check Matching.PrivatePath.orig
#check Matching.PrivatePath.outward
#check Matching.PrivatePath.covered
#check Matching.PrivatePath.root_reach
#check Matching.PrivatePath.projection
#check Matching.PrivatePath.size
#check Matching.PrivatePath.lift_old
#check Matching.PrivatePath.lift_new
#check Matching.PrivatePath.lift_valid
#check Matching.PrivatePath.lift_private
#check Matching.PrivatePath.project_lift
#check Matching.PrivatePath.lift_size
#check Matching.PrivatePath.free_tip
#check Matching.PrivatePath.lift_distance
#check Matching.PrivatePath.lifting
#check Matching.PrivatePath.identity
#check Matching.PrivatePath.perfect
#check Matching.PrivatePath.gap

/- Shortest repair, exposed sets, surplus and sharpness -/
#check Matching.Next.spec
#check Matching.next_exists
#check Matching.two_steps
#check Matching.monotone_step
#check Matching.interpolate
#check Matching.exact_size
#check Matching.HasPerfect.size
#check Matching.worst_gt
#check Matching.threshold
#check Matching.reach_zero
#check Matching.reach_succ
#check Matching.free_l
#check Matching.free_r
#check Matching.small
#check Matching.exposed
#check Matching.rectangle
#check Matching.nb
#check Matching.hall
#check Matching.box
#check Matching.Surplus.extend
#check Matching.Surplus.perfect
#check Matching.in_reached
#check Matching.Local.growth
#check Matching.Local.expand
#check Matching.Surplus.bound
#check Matching.in_first
#check Matching.first_card
#check Matching.stair_surplus
#check Matching.succ_le_enat
#check Matching.stair_tight

/- Search in the layered construction -/
#check Matching.Layers.Csize
#check Matching.Layers.Xsize
#check Matching.Layers.inC
#check Matching.Layers.notC
#check Matching.Layers.inX
#check Matching.Layers.notX
#check Matching.Layers.level_le
#check Matching.Layers.level_zero
#check Matching.Layers.count_rows
#check Matching.Layers.balanced
#check Matching.Layers.Frame.high_mem
#check Matching.Layers.Frame.high_size
#check Matching.Layers.Frame.ph
#check Matching.Layers.Frame.existsP
#check Matching.Layers.Frame.packSize
#check Matching.Layers.Frame.surplus
#check Matching.Layers.Frame.extendable
#check Matching.Layers.Frame.access
#check Matching.Layers.Frame.c_cover
#check Matching.Layers.Frame.c_mate
#check Matching.Layers.Frame.far_free
#check Matching.Layers.Frame.cold_fill
#check Matching.Layers.Frame.cold_special
#check Matching.Layers.Frame.last_size
#check Matching.Layers.Frame.high_reach
#check Matching.Layers.Frame.high_free
#check Matching.Layers.Frame.high_impossible
#check Matching.Layers.Frame.one_ordinary
#check Matching.Layers.Frame.deficiency_two
#check Matching.Layers.Frame.cold_of_long
#check Matching.Layers.Frame.top_exists
#check Matching.Layers.Frame.top_exit
#check Matching.Layers.Frame.y_free
#check Matching.Layers.Frame.universal_bound
#check Matching.Layers.Frame.upper
#check Matching.Layers.Frame.rise
#check Matching.Layers.Frame.slow
#check Matching.Layers.Frame.x_free
#check Matching.Layers.Frame.prefix_fill
#check Matching.Layers.Frame.forcing

/- Reduction to the ordinary rows and columns -/
#check Matching.Layers.Frame.in_trim
#check Matching.Layers.Frame.trim_none
#check Matching.Layers.Frame.trim_valid
#check Matching.Layers.Frame.trim_edge
#check Matching.Layers.Frame.entry_edge
#check Matching.Layers.Frame.cold_trim
#check Matching.Layers.Frame.map_reach
#check Matching.Layers.Frame.lift_short
#check Matching.Layers.Frame.in_T
#check Matching.Layers.Frame.in_U
#check Matching.Layers.Frame.extract

/- Bijections, costs and the two outcomes -/
#check Matching.Layers.Frame.make_design
#check Matching.Layers.Frame.w_valid
#check Matching.Layers.Frame.w_free
#check Matching.Layers.Frame.w_near
#check Matching.Layers.Frame.walk_lower
#check Matching.Layers.Frame.lower
#check Matching.Layers.Frame.w_run
#check Matching.Layers.Frame.exact_cost
#check Matching.Layers.Frame.trim_free
#check Matching.Layers.Frame.target_sets
#check Matching.Layers.Frame.w_base
#check Matching.Layers.Frame.w_iff
#check Matching.Layers.Frame.base_worst
#check Matching.Layers.Frame.local_sizes
#check Matching.Layers.Frame.hardness
#check Matching.Layers.Frame.dichotomy

/- Padded matrices, order and the main theorem -/
#check Matching.Main.pad_witness
#check Matching.Main.padding
#check Matching.Main.low_size
#check Matching.Main.chosen_size
#check Matching.Main.holes
#check Matching.Main.order
#check Matching.Main.expansion
#check Matching.Main.main
#check Matching.Main.parameter_reduction

/- Arbitrary requested deficiency -/
#check Matching.Square.down
#check Matching.square_zero
#check Matching.square_iff
#check Matching.el_size
#check Matching.er_size
#check Matching.in_lefts
#check Matching.in_rights
#check Matching.el_mem
#check Matching.er_mem
#check Matching.el_no
#check Matching.er_no
#check Matching.split_card
#check Matching.restrict_left
#check Matching.Block.merge
#check Matching.full_block
#check Matching.Varying.witness
#check Matching.Varying.perfect
#check Matching.Varying.extract
#check Matching.Varying.identity
#check Matching.Varying.varying_gap
#check Matching.Varying.preserved

/- Incidence graphs, perfect codes and degree restrictions -/
#check Matching.extend_maximal
#check Matching.SimpleInput.hood_mem
#check Matching.SimpleInput.endpoints
#check Matching.SimpleInput.other
#check Matching.SimpleInput.forced
#check Matching.SimpleInput.packing_free
#check Matching.SimpleInput.avoid
#check Matching.SimpleInput.max_pack
#check Matching.SimpleInput.subdivision
#check Matching.SimpleInput.hood_four
#check Matching.SimpleInput.count_hoods
#check Matching.SimpleInput.perfect_code
#check Matching.SimpleInput.reduction
#check Matching.SimpleInput.nondivisible
#check Matching.NoFour.complement
#check Matching.NoFour.attach
#check Matching.SimpleInput.no_four
#check Matching.SimpleInput.degree
#check Matching.SimpleInput.supplied

/- Raw colors, representatives and the matching correspondence -/
#check Matching.Colors.same
#check Matching.Colors.Proper.l
#check Matching.Colors.Proper.r
#check Matching.Colors.Proper.valid
#check Matching.Colors.Proper.size
#check Matching.Colors.Proper.repL
#check Matching.Colors.Proper.repR
#check Matching.Colors.bonomo
#check Matching.Colors.paint_same
#check Matching.Colors.paint_ok
#check Matching.Colors.has_proper
#check Matching.Colors.chromatic
#check Matching.Colors.b_chromatic
#check Matching.Colors.gap
#check Matching.Colors.above
#check Matching.Colors.test_gap

/- The one-extra-color reduction and isolated rows -/
#check Matching.mem_pre
#check Matching.mem_post
#check Matching.pre_matched
#check Matching.post_matched
#check Matching.Valid.pre_size
#check Matching.Valid.post_size
#check Matching.Block.combine
#check Matching.Equality.left_size
#check Matching.Equality.right_size
#check Matching.Equality.maximum_size
#check Matching.Equality.deficiency
#check Matching.Equality.reverse
#check Matching.Equality.forward
#check Matching.Equality.result
#check Matching.Isolate.old
#check Matching.Isolate.new
#check Matching.Isolate.size
#check Matching.Isolate.valid
#check Matching.Isolate.back
#check Matching.Isolate.diff
#check Matching.Isolate.preserve
#check Matching.Isolate.unchanged
#check Matching.Isolate.balance
#check Matching.color_transfer

/- Search counts, cutoff and scaling -/
#check Matching.diff_disjoint_parts
#check Matching.walk_distance
#check Matching.private_bound
#check Matching.test_count
#check Matching.balanced_count
#check Matching.general_count
#check Matching.cutoff
#check Matching.Main.constant_exists
#check Matching.Main.scaling
#check Matching.Main.scaled_extension
#check Matching.Main.every_edge

/- Connectedness, sizes and explicit witnesses -/
#check Matching.Surplus.connected
#check Matching.SimpleInput.cubic_sizes
#check Matching.Layers.Frame.exact_layers
#check Matching.Layers.Frame.reduced_cost
#check Matching.Main.connected
#check Matching.Main.yes_witness

/- Kernel dependency report -/
#print axioms Matching.mem_rows
#print axioms Matching.mem_cols
#print axioms Matching.row
#print axioms Matching.col
#print axioms Matching.empty_valid
#print axioms Matching.Valid.sub
#print axioms Matching.Valid.nr
#print axioms Matching.Valid.nc
#print axioms Matching.Valid.join
#print axioms Matching.one
#print axioms Matching.Valid.add
#print axioms Matching.Walk.start
#print axioms Matching.Walk.suffix
#print axioms Matching.Walk.next
#print axioms Matching.Walk.prev
#print axioms Matching.Walk.minimal
#print axioms Matching.short_walk
#print axioms Matching.flip_spec
#print axioms Matching.Reach.mono
#print axioms Matching.Reach.finish
#print axioms Matching.Reach.hit
#print axioms Matching.Short.mono
#print axioms Matching.short_iff
#print axioms Matching.no_zero
#print axioms Matching.Local.cover
#print axioms Matching.Valid.fr
#print axioms Matching.Valid.fc
#print axioms Matching.Valid.cut
#print axioms Matching.paid_step
#print axioms Matching.Local.charge
#print axioms Matching.replacement_iff
#print axioms Matching.diff_count
#print axioms Matching.removal_iff
#print axioms Matching.ell_le
#print axioms Matching.local_iff
#print axioms Matching.hasLocal
#print axioms Matching.mem_family
#print axioms Matching.Valid.le
#print axioms Matching.maximum
#print axioms Matching.minimum
#print axioms Matching.Local.le
#print axioms Matching.beta_le_nu
#print axioms Matching.Valid.optimal
#print axioms Matching.Valid.ell_top
#print axioms Matching.mem_pairs
#print axioms Matching.local_intro
#print axioms Matching.Valid.full
#print axioms Matching.Valid.sizes
#print axioms Matching.PrivatePath.proj
#print axioms Matching.PrivatePath.project_valid
#print axioms Matching.PrivatePath.orig
#print axioms Matching.PrivatePath.outward
#print axioms Matching.PrivatePath.covered
#print axioms Matching.PrivatePath.root_reach
#print axioms Matching.PrivatePath.projection
#print axioms Matching.PrivatePath.size
#print axioms Matching.PrivatePath.lift_old
#print axioms Matching.PrivatePath.lift_new
#print axioms Matching.PrivatePath.lift_valid
#print axioms Matching.PrivatePath.lift_private
#print axioms Matching.PrivatePath.project_lift
#print axioms Matching.PrivatePath.lift_size
#print axioms Matching.PrivatePath.free_tip
#print axioms Matching.PrivatePath.lift_distance
#print axioms Matching.PrivatePath.lifting
#print axioms Matching.PrivatePath.identity
#print axioms Matching.PrivatePath.perfect
#print axioms Matching.PrivatePath.gap
#print axioms Matching.Next.spec
#print axioms Matching.next_exists
#print axioms Matching.two_steps
#print axioms Matching.monotone_step
#print axioms Matching.interpolate
#print axioms Matching.exact_size
#print axioms Matching.HasPerfect.size
#print axioms Matching.worst_gt
#print axioms Matching.threshold
#print axioms Matching.reach_zero
#print axioms Matching.reach_succ
#print axioms Matching.free_l
#print axioms Matching.free_r
#print axioms Matching.small
#print axioms Matching.exposed
#print axioms Matching.rectangle
#print axioms Matching.nb
#print axioms Matching.hall
#print axioms Matching.box
#print axioms Matching.Surplus.extend
#print axioms Matching.Surplus.perfect
#print axioms Matching.in_reached
#print axioms Matching.Local.growth
#print axioms Matching.Local.expand
#print axioms Matching.Surplus.bound
#print axioms Matching.in_first
#print axioms Matching.first_card
#print axioms Matching.stair_surplus
#print axioms Matching.succ_le_enat
#print axioms Matching.stair_tight
#print axioms Matching.Layers.Csize
#print axioms Matching.Layers.Xsize
#print axioms Matching.Layers.inC
#print axioms Matching.Layers.notC
#print axioms Matching.Layers.inX
#print axioms Matching.Layers.notX
#print axioms Matching.Layers.level_le
#print axioms Matching.Layers.level_zero
#print axioms Matching.Layers.count_rows
#print axioms Matching.Layers.balanced
#print axioms Matching.Layers.Frame.high_mem
#print axioms Matching.Layers.Frame.high_size
#print axioms Matching.Layers.Frame.ph
#print axioms Matching.Layers.Frame.existsP
#print axioms Matching.Layers.Frame.packSize
#print axioms Matching.Layers.Frame.surplus
#print axioms Matching.Layers.Frame.extendable
#print axioms Matching.Layers.Frame.access
#print axioms Matching.Layers.Frame.c_cover
#print axioms Matching.Layers.Frame.c_mate
#print axioms Matching.Layers.Frame.far_free
#print axioms Matching.Layers.Frame.cold_fill
#print axioms Matching.Layers.Frame.cold_special
#print axioms Matching.Layers.Frame.last_size
#print axioms Matching.Layers.Frame.high_reach
#print axioms Matching.Layers.Frame.high_free
#print axioms Matching.Layers.Frame.high_impossible
#print axioms Matching.Layers.Frame.one_ordinary
#print axioms Matching.Layers.Frame.deficiency_two
#print axioms Matching.Layers.Frame.cold_of_long
#print axioms Matching.Layers.Frame.top_exists
#print axioms Matching.Layers.Frame.top_exit
#print axioms Matching.Layers.Frame.y_free
#print axioms Matching.Layers.Frame.universal_bound
#print axioms Matching.Layers.Frame.upper
#print axioms Matching.Layers.Frame.rise
#print axioms Matching.Layers.Frame.slow
#print axioms Matching.Layers.Frame.x_free
#print axioms Matching.Layers.Frame.prefix_fill
#print axioms Matching.Layers.Frame.forcing
#print axioms Matching.Layers.Frame.in_trim
#print axioms Matching.Layers.Frame.trim_none
#print axioms Matching.Layers.Frame.trim_valid
#print axioms Matching.Layers.Frame.trim_edge
#print axioms Matching.Layers.Frame.entry_edge
#print axioms Matching.Layers.Frame.cold_trim
#print axioms Matching.Layers.Frame.map_reach
#print axioms Matching.Layers.Frame.lift_short
#print axioms Matching.Layers.Frame.in_T
#print axioms Matching.Layers.Frame.in_U
#print axioms Matching.Layers.Frame.extract
#print axioms Matching.Layers.Frame.make_design
#print axioms Matching.Layers.Frame.w_valid
#print axioms Matching.Layers.Frame.w_free
#print axioms Matching.Layers.Frame.w_near
#print axioms Matching.Layers.Frame.walk_lower
#print axioms Matching.Layers.Frame.lower
#print axioms Matching.Layers.Frame.w_run
#print axioms Matching.Layers.Frame.exact_cost
#print axioms Matching.Layers.Frame.trim_free
#print axioms Matching.Layers.Frame.target_sets
#print axioms Matching.Layers.Frame.w_base
#print axioms Matching.Layers.Frame.w_iff
#print axioms Matching.Layers.Frame.base_worst
#print axioms Matching.Layers.Frame.local_sizes
#print axioms Matching.Layers.Frame.hardness
#print axioms Matching.Layers.Frame.dichotomy
#print axioms Matching.Main.pad_witness
#print axioms Matching.Main.padding
#print axioms Matching.Main.low_size
#print axioms Matching.Main.chosen_size
#print axioms Matching.Main.holes
#print axioms Matching.Main.order
#print axioms Matching.Main.expansion
#print axioms Matching.Main.main
#print axioms Matching.Main.parameter_reduction
#print axioms Matching.Square.down
#print axioms Matching.square_zero
#print axioms Matching.square_iff
#print axioms Matching.el_size
#print axioms Matching.er_size
#print axioms Matching.in_lefts
#print axioms Matching.in_rights
#print axioms Matching.el_mem
#print axioms Matching.er_mem
#print axioms Matching.el_no
#print axioms Matching.er_no
#print axioms Matching.split_card
#print axioms Matching.restrict_left
#print axioms Matching.Block.merge
#print axioms Matching.full_block
#print axioms Matching.Varying.witness
#print axioms Matching.Varying.perfect
#print axioms Matching.Varying.extract
#print axioms Matching.Varying.identity
#print axioms Matching.Varying.varying_gap
#print axioms Matching.Varying.preserved
#print axioms Matching.extend_maximal
#print axioms Matching.SimpleInput.hood_mem
#print axioms Matching.SimpleInput.endpoints
#print axioms Matching.SimpleInput.other
#print axioms Matching.SimpleInput.forced
#print axioms Matching.SimpleInput.packing_free
#print axioms Matching.SimpleInput.avoid
#print axioms Matching.SimpleInput.max_pack
#print axioms Matching.SimpleInput.subdivision
#print axioms Matching.SimpleInput.hood_four
#print axioms Matching.SimpleInput.count_hoods
#print axioms Matching.SimpleInput.perfect_code
#print axioms Matching.SimpleInput.reduction
#print axioms Matching.SimpleInput.nondivisible
#print axioms Matching.NoFour.complement
#print axioms Matching.NoFour.attach
#print axioms Matching.SimpleInput.no_four
#print axioms Matching.SimpleInput.degree
#print axioms Matching.SimpleInput.supplied
#print axioms Matching.Colors.same
#print axioms Matching.Colors.Proper.l
#print axioms Matching.Colors.Proper.r
#print axioms Matching.Colors.Proper.valid
#print axioms Matching.Colors.Proper.size
#print axioms Matching.Colors.Proper.repL
#print axioms Matching.Colors.Proper.repR
#print axioms Matching.Colors.bonomo
#print axioms Matching.Colors.paint_same
#print axioms Matching.Colors.paint_ok
#print axioms Matching.Colors.has_proper
#print axioms Matching.Colors.chromatic
#print axioms Matching.Colors.b_chromatic
#print axioms Matching.Colors.gap
#print axioms Matching.Colors.above
#print axioms Matching.Colors.test_gap
#print axioms Matching.mem_pre
#print axioms Matching.mem_post
#print axioms Matching.pre_matched
#print axioms Matching.post_matched
#print axioms Matching.Valid.pre_size
#print axioms Matching.Valid.post_size
#print axioms Matching.Block.combine
#print axioms Matching.Equality.left_size
#print axioms Matching.Equality.right_size
#print axioms Matching.Equality.maximum_size
#print axioms Matching.Equality.deficiency
#print axioms Matching.Equality.reverse
#print axioms Matching.Equality.forward
#print axioms Matching.Equality.result
#print axioms Matching.Isolate.old
#print axioms Matching.Isolate.new
#print axioms Matching.Isolate.size
#print axioms Matching.Isolate.valid
#print axioms Matching.Isolate.back
#print axioms Matching.Isolate.diff
#print axioms Matching.Isolate.preserve
#print axioms Matching.Isolate.unchanged
#print axioms Matching.Isolate.balance
#print axioms Matching.color_transfer
#print axioms Matching.diff_disjoint_parts
#print axioms Matching.walk_distance
#print axioms Matching.private_bound
#print axioms Matching.test_count
#print axioms Matching.balanced_count
#print axioms Matching.general_count
#print axioms Matching.cutoff
#print axioms Matching.Main.constant_exists
#print axioms Matching.Main.scaling
#print axioms Matching.Main.scaled_extension
#print axioms Matching.Main.every_edge
#print axioms Matching.Surplus.connected
#print axioms Matching.SimpleInput.cubic_sizes
#print axioms Matching.Layers.Frame.exact_layers
#print axioms Matching.Layers.Frame.reduced_cost
#print axioms Matching.Main.connected
#print axioms Matching.Main.yes_witness
