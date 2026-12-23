# Lean declaration index

Each link opens the source declaration. The final column lists its transitive primitive dependencies.

## Graphs, paths, replacement and extremal quantities

| Declaration | Source | Dependencies |
|---|---|---|
| `Matching.mem_rows` | [Defs.lean, line 25](Defs.lean#L25) | Classical.choice, Quot.sound, propext |
| `Matching.mem_cols` | [Defs.lean, line 27](Defs.lean#L27) | Classical.choice, Quot.sound, propext |
| `Matching.row` | [Defs.lean, line 29](Defs.lean#L29) | Classical.choice, Quot.sound, propext |
| `Matching.col` | [Defs.lean, line 30](Defs.lean#L30) | Classical.choice, Quot.sound, propext |
| `Matching.empty_valid` | [Defs.lean, line 37](Defs.lean#L37) | Classical.choice, Quot.sound, propext |
| `Matching.Valid.sub` | [Defs.lean, line 38](Defs.lean#L38) | Classical.choice, Quot.sound, propext |
| `Matching.Valid.nr` | [Defs.lean, line 42](Defs.lean#L42) | Classical.choice, Quot.sound, propext |
| `Matching.Valid.nc` | [Defs.lean, line 46](Defs.lean#L46) | Classical.choice, Quot.sound, propext |
| `Matching.Valid.join` | [Defs.lean, line 50](Defs.lean#L50) | Classical.choice, Quot.sound, propext |
| `Matching.one` | [Defs.lean, line 68](Defs.lean#L68) | Classical.choice, Quot.sound, propext |
| `Matching.Valid.add` | [Defs.lean, line 71](Defs.lean#L71) | Classical.choice, Quot.sound, propext |
| `Matching.Walk.start` | [Defs.lean, line 98](Defs.lean#L98) | Classical.choice, Quot.sound, propext |
| `Matching.Walk.suffix` | [Defs.lean, line 103](Defs.lean#L103) | Classical.choice, Quot.sound, propext |
| `Matching.Walk.next` | [Defs.lean, line 117](Defs.lean#L117) | Classical.choice, Quot.sound, propext |
| `Matching.Walk.prev` | [Defs.lean, line 129](Defs.lean#L129) | Classical.choice, Quot.sound, propext |
| `Matching.Walk.minimal` | [Defs.lean, line 145](Defs.lean#L145) | Classical.choice, Quot.sound, propext |
| `Matching.short_walk` | [Defs.lean, line 176](Defs.lean#L176) | Classical.choice, Quot.sound, propext |
| `Matching.flip_spec` | [Defs.lean, line 185](Defs.lean#L185) | Classical.choice, Quot.sound, propext |
| `Matching.Reach.mono` | [Defs.lean, line 233](Defs.lean#L233) | Classical.choice, Quot.sound, propext |
| `Matching.Reach.finish` | [Defs.lean, line 241](Defs.lean#L241) | Classical.choice, Quot.sound, propext |
| `Matching.Reach.hit` | [Defs.lean, line 249](Defs.lean#L249) | Classical.choice, Quot.sound, propext |
| `Matching.Short.mono` | [Defs.lean, line 252](Defs.lean#L252) | Classical.choice, Quot.sound, propext |
| `Matching.short_iff` | [Defs.lean, line 256](Defs.lean#L256) | Classical.choice, Quot.sound, propext |
| `Matching.no_zero` | [Defs.lean, line 274](Defs.lean#L274) | Classical.choice, Quot.sound, propext |
| `Matching.Local.cover` | [Defs.lean, line 278](Defs.lean#L278) | Classical.choice, Quot.sound, propext |
| `Matching.Valid.fr` | [Defs.lean, line 292](Defs.lean#L292) | Classical.choice, Quot.sound, propext |
| `Matching.Valid.fc` | [Defs.lean, line 295](Defs.lean#L295) | Classical.choice, Quot.sound, propext |
| `Matching.Valid.cut` | [Defs.lean, line 307](Defs.lean#L307) | Classical.choice, Quot.sound, propext |
| `Matching.paid_step` | [Defs.lean, line 340](Defs.lean#L340) | Classical.choice, Quot.sound, propext |
| `Matching.Local.charge` | [Defs.lean, line 358](Defs.lean#L358) | Classical.choice, Quot.sound, propext |
| `Matching.replacement_iff` | [Defs.lean, line 386](Defs.lean#L386) | Classical.choice, Quot.sound, propext |
| `Matching.diff_count` | [Defs.lean, line 400](Defs.lean#L400) | Classical.choice, Quot.sound, propext |
| `Matching.removal_iff` | [Defs.lean, line 407](Defs.lean#L407) | Classical.choice, Quot.sound, propext |
| `Matching.ell_le` | [Defs.lean, line 431](Defs.lean#L431) | Classical.choice, Quot.sound, propext |
| `Matching.local_iff` | [Defs.lean, line 441](Defs.lean#L441) | Classical.choice, Quot.sound, propext |
| `Matching.hasLocal` | [Defs.lean, line 446](Defs.lean#L446) | Classical.choice, Quot.sound, propext |
| `Matching.mem_family` | [Defs.lean, line 457](Defs.lean#L457) | Classical.choice, Quot.sound, propext |
| `Matching.Valid.le` | [Defs.lean, line 458](Defs.lean#L458) | Classical.choice, Quot.sound, propext |
| `Matching.maximum` | [Defs.lean, line 460](Defs.lean#L460) | Classical.choice, Quot.sound, propext |
| `Matching.minimum` | [Defs.lean, line 466](Defs.lean#L466) | Classical.choice, Quot.sound, propext |
| `Matching.Local.le` | [Defs.lean, line 469](Defs.lean#L469) | Classical.choice, Quot.sound, propext |
| `Matching.beta_le_nu` | [Defs.lean, line 472](Defs.lean#L472) | Classical.choice, Quot.sound, propext |
| `Matching.Valid.optimal` | [Defs.lean, line 475](Defs.lean#L475) | Classical.choice, Quot.sound, propext |
| `Matching.Valid.ell_top` | [Defs.lean, line 481](Defs.lean#L481) | Classical.choice, Quot.sound, propext |

## Private paths and the minimum-size identity

| Declaration | Source | Dependencies |
|---|---|---|
| `Matching.mem_pairs` | [PrivatePath.lean, line 12](PrivatePath.lean#L12) | Classical.choice, Quot.sound, propext |
| `Matching.local_intro` | [PrivatePath.lean, line 16](PrivatePath.lean#L16) | Classical.choice, Quot.sound, propext |
| `Matching.Valid.full` | [PrivatePath.lean, line 26](PrivatePath.lean#L26) | Classical.choice, Quot.sound, propext |
| `Matching.Valid.sizes` | [PrivatePath.lean, line 30](PrivatePath.lean#L30) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.proj` | [PrivatePath.lean, line 45](PrivatePath.lean#L45) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.project_valid` | [PrivatePath.lean, line 48](PrivatePath.lean#L48) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.orig` | [PrivatePath.lean, line 54](PrivatePath.lean#L54) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.outward` | [PrivatePath.lean, line 69](PrivatePath.lean#L69) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.covered` | [PrivatePath.lean, line 101](PrivatePath.lean#L101) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.root_reach` | [PrivatePath.lean, line 118](PrivatePath.lean#L118) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.projection` | [PrivatePath.lean, line 128](PrivatePath.lean#L128) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.size` | [PrivatePath.lean, line 135](PrivatePath.lean#L135) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.lift_old` | [PrivatePath.lean, line 150](PrivatePath.lean#L150) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.lift_new` | [PrivatePath.lean, line 152](PrivatePath.lean#L152) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.lift_valid` | [PrivatePath.lean, line 156](PrivatePath.lean#L156) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.lift_private` | [PrivatePath.lean, line 182](PrivatePath.lean#L182) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.project_lift` | [PrivatePath.lean, line 187](PrivatePath.lean#L187) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.lift_size` | [PrivatePath.lean, line 191](PrivatePath.lean#L191) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.free_tip` | [PrivatePath.lean, line 195](PrivatePath.lean#L195) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.lift_distance` | [PrivatePath.lean, line 210](PrivatePath.lean#L210) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.lifting` | [PrivatePath.lean, line 231](PrivatePath.lean#L231) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.identity` | [PrivatePath.lean, line 242](PrivatePath.lean#L242) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.perfect` | [PrivatePath.lean, line 252](PrivatePath.lean#L252) | Classical.choice, Quot.sound, propext |
| `Matching.PrivatePath.gap` | [PrivatePath.lean, line 259](PrivatePath.lean#L259) | Classical.choice, Quot.sound, propext |

## Shortest repair, exposed sets, surplus and sharpness

| Declaration | Source | Dependencies |
|---|---|---|
| `Matching.Next.spec` | [ShortestAug.lean, line 18](ShortestAug.lean#L18) | Classical.choice, Quot.sound, propext |
| `Matching.next_exists` | [ShortestAug.lean, line 26](ShortestAug.lean#L26) | Classical.choice, Quot.sound, propext |
| `Matching.two_steps` | [ShortestAug.lean, line 37](ShortestAug.lean#L37) | Classical.choice, Quot.sound, propext |
| `Matching.monotone_step` | [ShortestAug.lean, line 53](ShortestAug.lean#L53) | Classical.choice, Quot.sound, propext |
| `Matching.interpolate` | [ShortestAug.lean, line 63](ShortestAug.lean#L63) | Classical.choice, Quot.sound, propext |
| `Matching.exact_size` | [ShortestAug.lean, line 74](ShortestAug.lean#L74) | Classical.choice, Quot.sound, propext |
| `Matching.HasPerfect.size` | [ShortestAug.lean, line 78](ShortestAug.lean#L78) | Classical.choice, Quot.sound, propext |
| `Matching.worst_gt` | [ShortestAug.lean, line 87](ShortestAug.lean#L87) | Classical.choice, Quot.sound, propext |
| `Matching.threshold` | [ShortestAug.lean, line 98](ShortestAug.lean#L98) | Classical.choice, Quot.sound, propext |
| `Matching.reach_zero` | [ShortestAug.lean, line 111](ShortestAug.lean#L111) | Classical.choice, Quot.sound, propext |
| `Matching.reach_succ` | [ShortestAug.lean, line 117](ShortestAug.lean#L117) | Classical.choice, Quot.sound, propext |
| `Matching.free_l` | [ShortestAug.lean, line 135](ShortestAug.lean#L135) | Classical.choice, Quot.sound, propext |
| `Matching.free_r` | [ShortestAug.lean, line 137](ShortestAug.lean#L137) | Classical.choice, Quot.sound, propext |
| `Matching.small` | [ShortestAug.lean, line 139](ShortestAug.lean#L139) | Classical.choice, Quot.sound, propext |
| `Matching.exposed` | [ShortestAug.lean, line 170](ShortestAug.lean#L170) | Classical.choice, Quot.sound, propext |
| `Matching.rectangle` | [ShortestAug.lean, line 194](ShortestAug.lean#L194) | Classical.choice, Quot.sound, propext |
| `Matching.nb` | [ShortestAug.lean, line 221](ShortestAug.lean#L221) | Classical.choice, Quot.sound, propext |
| `Matching.hall` | [ShortestAug.lean, line 231](ShortestAug.lean#L231) | Classical.choice, Quot.sound, propext |
| `Matching.box` | [ShortestAug.lean, line 281](ShortestAug.lean#L281) | Classical.choice, Quot.sound, propext |
| `Matching.Surplus.extend` | [ShortestAug.lean, line 294](ShortestAug.lean#L294) | Classical.choice, Quot.sound, propext |
| `Matching.Surplus.perfect` | [ShortestAug.lean, line 326](ShortestAug.lean#L326) | Classical.choice, Quot.sound, propext |
| `Matching.in_reached` | [ShortestAug.lean, line 333](ShortestAug.lean#L333) | Classical.choice, Quot.sound, propext |
| `Matching.Local.growth` | [ShortestAug.lean, line 336](ShortestAug.lean#L336) | Classical.choice, Quot.sound, propext |
| `Matching.Local.expand` | [ShortestAug.lean, line 365](ShortestAug.lean#L365) | Classical.choice, Quot.sound, propext |
| `Matching.Surplus.bound` | [ShortestAug.lean, line 380](ShortestAug.lean#L380) | Classical.choice, Quot.sound, propext |
| `Matching.in_first` | [ShortestAug.lean, line 393](ShortestAug.lean#L393) | Classical.choice, Quot.sound, propext |
| `Matching.first_card` | [ShortestAug.lean, line 394](ShortestAug.lean#L394) | Classical.choice, Quot.sound, propext |
| `Matching.stair_surplus` | [ShortestAug.lean, line 410](ShortestAug.lean#L410) | Classical.choice, Quot.sound, propext |
| `Matching.succ_le_enat` | [ShortestAug.lean, line 424](ShortestAug.lean#L424) | Classical.choice, Quot.sound, propext |
| `Matching.stair_tight` | [ShortestAug.lean, line 430](ShortestAug.lean#L430) | Classical.choice, Quot.sound, propext |

## Search in the layered construction

| Declaration | Source | Dependencies |
|---|---|---|
| `Matching.Layers.Csize` | [Layers.lean, line 44](Layers.lean#L44) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Xsize` | [Layers.lean, line 46](Layers.lean#L46) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.inC` | [Layers.lean, line 48](Layers.lean#L48) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.notC` | [Layers.lean, line 50](Layers.lean#L50) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.inX` | [Layers.lean, line 52](Layers.lean#L52) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.notX` | [Layers.lean, line 55](Layers.lean#L55) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.level_le` | [Layers.lean, line 56](Layers.lean#L56) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.level_zero` | [Layers.lean, line 58](Layers.lean#L58) | propext |
| `Matching.Layers.count_rows` | [Layers.lean, line 61](Layers.lean#L61) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.balanced` | [Layers.lean, line 64](Layers.lean#L64) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.high_mem` | [Layers.lean, line 80](Layers.lean#L80) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.high_size` | [Layers.lean, line 81](Layers.lean#L81) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.ph` | [Layers.lean, line 87](Layers.lean#L87) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.existsP` | [Layers.lean, line 89](Layers.lean#L89) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.packSize` | [Layers.lean, line 95](Layers.lean#L95) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.surplus` | [Layers.lean, line 98](Layers.lean#L98) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.extendable` | [Layers.lean, line 179](Layers.lean#L179) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.access` | [Layers.lean, line 189](Layers.lean#L189) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.c_cover` | [Layers.lean, line 212](Layers.lean#L212) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.c_mate` | [Layers.lean, line 220](Layers.lean#L220) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.far_free` | [Layers.lean, line 226](Layers.lean#L226) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.cold_fill` | [Layers.lean, line 233](Layers.lean#L233) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.cold_special` | [Layers.lean, line 255](Layers.lean#L255) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.last_size` | [Layers.lean, line 273](Layers.lean#L273) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.high_reach` | [Layers.lean, line 296](Layers.lean#L296) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.high_free` | [Layers.lean, line 327](Layers.lean#L327) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.high_impossible` | [Layers.lean, line 338](Layers.lean#L338) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.one_ordinary` | [Layers.lean, line 353](Layers.lean#L353) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.deficiency_two` | [Layers.lean, line 372](Layers.lean#L372) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.cold_of_long` | [Layers.lean, line 388](Layers.lean#L388) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.top_exists` | [Layers.lean, line 391](Layers.lean#L391) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.top_exit` | [Layers.lean, line 396](Layers.lean#L396) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.y_free` | [Layers.lean, line 405](Layers.lean#L405) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.universal_bound` | [Layers.lean, line 413](Layers.lean#L413) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.upper` | [Layers.lean, line 424](Layers.lean#L424) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.rise` | [Layers.lean, line 430](Layers.lean#L430) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.slow` | [Layers.lean, line 461](Layers.lean#L461) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.x_free` | [Layers.lean, line 475](Layers.lean#L475) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.prefix_fill` | [Layers.lean, line 487](Layers.lean#L487) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.forcing` | [Layers.lean, line 510](Layers.lean#L510) | Classical.choice, Quot.sound, propext |

## Reduction to the ordinary rows and columns

| Declaration | Source | Dependencies |
|---|---|---|
| `Matching.Layers.Frame.in_trim` | [Reduced.lean, line 28](Reduced.lean#L28) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.trim_none` | [Reduced.lean, line 30](Reduced.lean#L30) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.trim_valid` | [Reduced.lean, line 32](Reduced.lean#L32) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.trim_edge` | [Reduced.lean, line 52](Reduced.lean#L52) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.entry_edge` | [Reduced.lean, line 58](Reduced.lean#L58) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.cold_trim` | [Reduced.lean, line 62](Reduced.lean#L62) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.map_reach` | [Reduced.lean, line 88](Reduced.lean#L88) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.lift_short` | [Reduced.lean, line 102](Reduced.lean#L102) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.in_T` | [Reduced.lean, line 115](Reduced.lean#L115) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.in_U` | [Reduced.lean, line 116](Reduced.lean#L116) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.extract` | [Reduced.lean, line 122](Reduced.lean#L122) | Classical.choice, Quot.sound, propext |

## Bijections, costs and the two outcomes

| Declaration | Source | Dependencies |
|---|---|---|
| `Matching.Layers.Frame.make_design` | [Witness.lean, line 24](Witness.lean#L24) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.w_valid` | [Witness.lean, line 91](Witness.lean#L91) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.w_free` | [Witness.lean, line 103](Witness.lean#L103) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.w_near` | [Witness.lean, line 121](Witness.lean#L121) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.walk_lower` | [Witness.lean, line 129](Witness.lean#L129) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.lower` | [Witness.lean, line 166](Witness.lean#L166) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.w_run` | [Witness.lean, line 190](Witness.lean#L190) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.exact_cost` | [Witness.lean, line 199](Witness.lean#L199) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.trim_free` | [Witness.lean, line 214](Witness.lean#L214) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.target_sets` | [Witness.lean, line 220](Witness.lean#L220) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.w_base` | [Witness.lean, line 246](Witness.lean#L246) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.w_iff` | [Witness.lean, line 273](Witness.lean#L273) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.base_worst` | [Witness.lean, line 293](Witness.lean#L293) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.local_sizes` | [Witness.lean, line 301](Witness.lean#L301) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.hardness` | [Witness.lean, line 311](Witness.lean#L311) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.dichotomy` | [Witness.lean, line 321](Witness.lean#L321) | Classical.choice, Quot.sound, propext |

## Padded matrices, order and the main theorem

| Declaration | Source | Dependencies |
|---|---|---|
| `Matching.Main.pad_witness` | [MainConstruction.lean, line 26](MainConstruction.lean#L26) | Classical.choice, Quot.sound, propext |
| `Matching.Main.padding` | [MainConstruction.lean, line 34](MainConstruction.lean#L34) | Classical.choice, Quot.sound, propext |
| `Matching.Main.low_size` | [MainConstruction.lean, line 56](MainConstruction.lean#L56) | Classical.choice, Quot.sound, propext |
| `Matching.Main.chosen_size` | [MainConstruction.lean, line 58](MainConstruction.lean#L58) | Classical.choice, Quot.sound, propext |
| `Matching.Main.holes` | [MainConstruction.lean, line 73](MainConstruction.lean#L73) | Classical.choice, Quot.sound, propext |
| `Matching.Main.order` | [MainConstruction.lean, line 95](MainConstruction.lean#L95) | Classical.choice, Quot.sound, propext |
| `Matching.Main.expansion` | [MainConstruction.lean, line 103](MainConstruction.lean#L103) | Classical.choice, Quot.sound, propext |
| `Matching.Main.main` | [MainConstruction.lean, line 108](MainConstruction.lean#L108) | Classical.choice, Quot.sound, propext |
| `Matching.Main.parameter_reduction` | [MainConstruction.lean, line 134](MainConstruction.lean#L134) | Classical.choice, Quot.sound, propext |

## Arbitrary requested deficiency

| Declaration | Source | Dependencies |
|---|---|---|
| `Matching.Square.down` | [VaryingGap.lean, line 16](VaryingGap.lean#L16) | Classical.choice, Quot.sound, propext |
| `Matching.square_zero` | [VaryingGap.lean, line 23](VaryingGap.lean#L23) | Classical.choice, Quot.sound, propext |
| `Matching.square_iff` | [VaryingGap.lean, line 28](VaryingGap.lean#L28) | Classical.choice, Quot.sound, propext |
| `Matching.el_size` | [VaryingGap.lean, line 46](VaryingGap.lean#L46) | Classical.choice, Quot.sound, propext |
| `Matching.er_size` | [VaryingGap.lean, line 49](VaryingGap.lean#L49) | Classical.choice, Quot.sound, propext |
| `Matching.in_lefts` | [VaryingGap.lean, line 54](VaryingGap.lean#L54) | Classical.choice, Quot.sound, propext |
| `Matching.in_rights` | [VaryingGap.lean, line 56](VaryingGap.lean#L56) | Classical.choice, Quot.sound, propext |
| `Matching.el_mem` | [VaryingGap.lean, line 58](VaryingGap.lean#L58) | Classical.choice, Quot.sound, propext |
| `Matching.er_mem` | [VaryingGap.lean, line 60](VaryingGap.lean#L60) | Classical.choice, Quot.sound, propext |
| `Matching.el_no` | [VaryingGap.lean, line 62](VaryingGap.lean#L62) | Classical.choice, Quot.sound, propext |
| `Matching.er_no` | [VaryingGap.lean, line 64](VaryingGap.lean#L64) | Classical.choice, Quot.sound, propext |
| `Matching.split_card` | [VaryingGap.lean, line 66](VaryingGap.lean#L66) | Classical.choice, Quot.sound, propext |
| `Matching.restrict_left` | [VaryingGap.lean, line 70](VaryingGap.lean#L70) | Classical.choice, Quot.sound, propext |
| `Matching.Block.merge` | [VaryingGap.lean, line 78](VaryingGap.lean#L78) | Classical.choice, Quot.sound, propext |
| `Matching.full_block` | [VaryingGap.lean, line 86](VaryingGap.lean#L86) | Classical.choice, Quot.sound, propext |
| `Matching.Varying.witness` | [VaryingGap.lean, line 111](VaryingGap.lean#L111) | Classical.choice, Quot.sound, propext |
| `Matching.Varying.perfect` | [VaryingGap.lean, line 154](VaryingGap.lean#L154) | Classical.choice, Quot.sound, propext |
| `Matching.Varying.extract` | [VaryingGap.lean, line 158](VaryingGap.lean#L158) | Classical.choice, Quot.sound, propext |
| `Matching.Varying.identity` | [VaryingGap.lean, line 175](VaryingGap.lean#L175) | Classical.choice, Quot.sound, propext |
| `Matching.Varying.varying_gap` | [VaryingGap.lean, line 184](VaryingGap.lean#L184) | Classical.choice, Quot.sound, propext |
| `Matching.Varying.preserved` | [VaryingGap.lean, line 193](VaryingGap.lean#L193) | Classical.choice, Quot.sound, propext |

## Incidence graphs, perfect codes and degree restrictions

| Declaration | Source | Dependencies |
|---|---|---|
| `Matching.extend_maximal` | [Subdivision.lean, line 12](Subdivision.lean#L12) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.hood_mem` | [Subdivision.lean, line 45](Subdivision.lean#L45) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.endpoints` | [Subdivision.lean, line 48](Subdivision.lean#L48) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.other` | [Subdivision.lean, line 56](Subdivision.lean#L56) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.forced` | [Subdivision.lean, line 67](Subdivision.lean#L67) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.packing_free` | [Subdivision.lean, line 81](Subdivision.lean#L81) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.avoid` | [Subdivision.lean, line 98](Subdivision.lean#L98) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.max_pack` | [Subdivision.lean, line 136](Subdivision.lean#L136) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.subdivision` | [Subdivision.lean, line 142](Subdivision.lean#L142) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.hood_four` | [Subdivision.lean, line 154](Subdivision.lean#L154) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.count_hoods` | [Subdivision.lean, line 180](Subdivision.lean#L180) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.perfect_code` | [Subdivision.lean, line 194](Subdivision.lean#L194) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.reduction` | [Subdivision.lean, line 207](Subdivision.lean#L207) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.nondivisible` | [Subdivision.lean, line 215](Subdivision.lean#L215) | Classical.choice, Quot.sound, propext |
| `Matching.NoFour.complement` | [Subdivision.lean, line 236](Subdivision.lean#L236) | Classical.choice, Quot.sound, propext |
| `Matching.NoFour.attach` | [Subdivision.lean, line 244](Subdivision.lean#L244) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.no_four` | [Subdivision.lean, line 257](Subdivision.lean#L257) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.degree` | [Subdivision.lean, line 264](Subdivision.lean#L264) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.supplied` | [Subdivision.lean, line 316](Subdivision.lean#L316) | Classical.choice, Quot.sound, propext |

## Raw colors, representatives and the matching correspondence

| Declaration | Source | Dependencies |
|---|---|---|
| `Matching.Colors.same` | [ColorClasses.lean, line 28](ColorClasses.lean#L28) | Classical.choice, Quot.sound, propext |
| `Matching.Colors.Proper.l` | [ColorClasses.lean, line 31](ColorClasses.lean#L31) | Classical.choice, Quot.sound, propext |
| `Matching.Colors.Proper.r` | [ColorClasses.lean, line 34](ColorClasses.lean#L34) | Classical.choice, Quot.sound, propext |
| `Matching.Colors.Proper.valid` | [ColorClasses.lean, line 37](ColorClasses.lean#L37) | Classical.choice, Quot.sound, propext |
| `Matching.Colors.Proper.size` | [ColorClasses.lean, line 42](ColorClasses.lean#L42) | Classical.choice, Quot.sound, propext |
| `Matching.Colors.Proper.repL` | [ColorClasses.lean, line 69](ColorClasses.lean#L69) | Classical.choice, Quot.sound, propext |
| `Matching.Colors.Proper.repR` | [ColorClasses.lean, line 85](ColorClasses.lean#L85) | Classical.choice, Quot.sound, propext |
| `Matching.Colors.bonomo` | [ColorClasses.lean, line 101](ColorClasses.lean#L101) | Classical.choice, Quot.sound, propext |
| `Matching.Colors.paint_same` | [ColorClasses.lean, line 144](ColorClasses.lean#L144) | Classical.choice, Quot.sound, propext |
| `Matching.Colors.paint_ok` | [ColorClasses.lean, line 154](ColorClasses.lean#L154) | Classical.choice, Quot.sound, propext |
| `Matching.Colors.has_proper` | [ColorClasses.lean, line 172](ColorClasses.lean#L172) | Classical.choice, Quot.sound, propext |
| `Matching.Colors.chromatic` | [ColorClasses.lean, line 182](ColorClasses.lean#L182) | Classical.choice, Quot.sound, propext |
| `Matching.Colors.b_chromatic` | [ColorClasses.lean, line 195](ColorClasses.lean#L195) | Classical.choice, Quot.sound, propext |
| `Matching.Colors.gap` | [ColorClasses.lean, line 212](ColorClasses.lean#L212) | Classical.choice, Quot.sound, propext |
| `Matching.Colors.above` | [ColorClasses.lean, line 220](ColorClasses.lean#L220) | Classical.choice, Quot.sound, propext |
| `Matching.Colors.test_gap` | [ColorClasses.lean, line 229](ColorClasses.lean#L229) | Classical.choice, Quot.sound, propext |

## The one-extra-color reduction and isolated rows

| Declaration | Source | Dependencies |
|---|---|---|
| `Matching.mem_pre` | [BColoring.lean, line 19](BColoring.lean#L19) | Classical.choice, Quot.sound, propext |
| `Matching.mem_post` | [BColoring.lean, line 21](BColoring.lean#L21) | Classical.choice, Quot.sound, propext |
| `Matching.pre_matched` | [BColoring.lean, line 23](BColoring.lean#L23) | Classical.choice, Quot.sound, propext |
| `Matching.post_matched` | [BColoring.lean, line 27](BColoring.lean#L27) | Classical.choice, Quot.sound, propext |
| `Matching.Valid.pre_size` | [BColoring.lean, line 31](BColoring.lean#L31) | Classical.choice, Quot.sound, propext |
| `Matching.Valid.post_size` | [BColoring.lean, line 44](BColoring.lean#L44) | Classical.choice, Quot.sound, propext |
| `Matching.Block.combine` | [BColoring.lean, line 60](BColoring.lean#L60) | Classical.choice, Quot.sound, propext |
| `Matching.Equality.left_size` | [BColoring.lean, line 81](BColoring.lean#L81) | Classical.choice, Quot.sound, propext |
| `Matching.Equality.right_size` | [BColoring.lean, line 82](BColoring.lean#L82) | Classical.choice, Quot.sound, propext |
| `Matching.Equality.maximum_size` | [BColoring.lean, line 84](BColoring.lean#L84) | Classical.choice, Quot.sound, propext |
| `Matching.Equality.deficiency` | [BColoring.lean, line 106](BColoring.lean#L106) | Classical.choice, Quot.sound, propext |
| `Matching.Equality.reverse` | [BColoring.lean, line 112](BColoring.lean#L112) | Classical.choice, Quot.sound, propext |
| `Matching.Equality.forward` | [BColoring.lean, line 184](BColoring.lean#L184) | Classical.choice, Quot.sound, propext |
| `Matching.Equality.result` | [BColoring.lean, line 244](BColoring.lean#L244) | Classical.choice, Quot.sound, propext |
| `Matching.Isolate.old` | [BColoring.lean, line 273](BColoring.lean#L273) | Classical.choice, Quot.sound, propext |
| `Matching.Isolate.new` | [BColoring.lean, line 275](BColoring.lean#L275) | Classical.choice, Quot.sound, propext |
| `Matching.Isolate.size` | [BColoring.lean, line 277](BColoring.lean#L277) | Classical.choice, Quot.sound, propext |
| `Matching.Isolate.valid` | [BColoring.lean, line 282](BColoring.lean#L282) | Classical.choice, Quot.sound, propext |
| `Matching.Isolate.back` | [BColoring.lean, line 304](BColoring.lean#L304) | Classical.choice, Quot.sound, propext |
| `Matching.Isolate.diff` | [BColoring.lean, line 312](BColoring.lean#L312) | Classical.choice, Quot.sound, propext |
| `Matching.Isolate.preserve` | [BColoring.lean, line 316](BColoring.lean#L316) | Classical.choice, Quot.sound, propext |
| `Matching.Isolate.unchanged` | [BColoring.lean, line 332](BColoring.lean#L332) | Classical.choice, Quot.sound, propext |
| `Matching.Isolate.balance` | [BColoring.lean, line 350](BColoring.lean#L350) | Classical.choice, Quot.sound, propext |
| `Matching.color_transfer` | [BColoring.lean, line 359](BColoring.lean#L359) | Classical.choice, Quot.sound, propext |

## Search counts, cutoff and scaling

| Declaration | Source | Dependencies |
|---|---|---|
| `Matching.diff_disjoint_parts` | [Bounds.lean, line 18](Bounds.lean#L18) | Classical.choice, Quot.sound, propext |
| `Matching.walk_distance` | [Bounds.lean, line 24](Bounds.lean#L24) | Classical.choice, Quot.sound, propext |
| `Matching.private_bound` | [Bounds.lean, line 33](Bounds.lean#L33) | Classical.choice, Quot.sound, propext |
| `Matching.test_count` | [Bounds.lean, line 42](Bounds.lean#L42) | Classical.choice, Quot.sound, propext |
| `Matching.balanced_count` | [Bounds.lean, line 47](Bounds.lean#L47) | Classical.choice, Quot.sound, propext |
| `Matching.general_count` | [Bounds.lean, line 53](Bounds.lean#L53) | Classical.choice, Quot.sound, propext |
| `Matching.cutoff` | [Bounds.lean, line 67](Bounds.lean#L67) | Classical.choice, Quot.sound, propext |
| `Matching.Main.constant_exists` | [Bounds.lean, line 80](Bounds.lean#L80) | Classical.choice, Quot.sound, propext |
| `Matching.Main.scaling` | [Bounds.lean, line 90](Bounds.lean#L90) | Classical.choice, Quot.sound, propext |
| `Matching.Main.scaled_extension` | [Bounds.lean, line 100](Bounds.lean#L100) | Classical.choice, Quot.sound, propext |
| `Matching.Main.every_edge` | [Bounds.lean, line 113](Bounds.lean#L113) | Classical.choice, Quot.sound, propext |

## Connectedness, sizes and explicit witnesses

| Declaration | Source | Dependencies |
|---|---|---|
| `Matching.Surplus.connected` | [Consequences.lean, line 18](Consequences.lean#L18) | Classical.choice, Quot.sound, propext |
| `Matching.SimpleInput.cubic_sizes` | [Consequences.lean, line 51](Consequences.lean#L51) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.exact_layers` | [Consequences.lean, line 70](Consequences.lean#L70) | Classical.choice, Quot.sound, propext |
| `Matching.Layers.Frame.reduced_cost` | [Consequences.lean, line 82](Consequences.lean#L82) | Classical.choice, Quot.sound, propext |
| `Matching.Main.connected` | [Consequences.lean, line 108](Consequences.lean#L108) | Classical.choice, Quot.sound, propext |
| `Matching.Main.yes_witness` | [Consequences.lean, line 115](Consequences.lean#L115) | Classical.choice, Quot.sound, propext |
