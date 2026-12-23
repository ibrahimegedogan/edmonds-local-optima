# When is every k-maximal matching maximum?

Lean 4 companion to the [eight-page manuscript](../matching_note.md). Start with the signatures in [Verify.lean](Verify.lean) or the [linked index of every proof](INDEX.md). Names below are relative to the `Matching` namespace. The [build log](build.log), [full type and axiom output](verification.log) and [audit summary](audit.log) accompany the sources.

## Reproduce the checks

Use Lean and Mathlib **v4.37.0-rc1**. The [manifest](lake-manifest.json) pins Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The local build reused a matching prebuilt cache. For a fresh copy with Elan installed, run the first two commands to obtain dependencies and their prebuilt oleans. Skip them in the prepared workspace. If the cache is unavailable, resolve that before building.

~~~sh
lake update
lake exe cache get
lake build
python -B audit.py
~~~

The audit uses Python 3.10+ and the standard library. It scans authored Lean sources for forbidden whole tokens, checks that the verification file lists every theorem, runs Lake and Lean, and checks each dependency list against `propext`, `Classical.choice` and `Quot.sound`. The plural command `#print axioms` is a query. The scan excludes third-party sources and build artifacts under `.lake`. Run `python -B audit.py --generate` after changing theorem names or adding proofs, then rerun the audit.

## Statement map

| Manuscript | Lean declarations |
|---|---|
| 1–2. Matching conventions | [Defs](Defs.lean) defines `Graph`, `Edges`, `Valid`, `symDiff`, `Walk`, `Simple`, `Aug`, `Reach`, `Local`, `Replace`, `Remove`, `ell`, `nu`, `beta`, `worst`. The equivalences are `replacement_iff`, `removal_iff` for positive k, `short_iff`, `ell_le`, `Valid.ell_top` and [Bounds](Bounds.lean) `walk_distance`. |
| 1. Private 2d-edge paths | [PrivatePath](PrivatePath.lean) `PrivatePath.graph`, `outward`, `covered`, `projection`, `lift_distance`, `lifting`, `identity`, `perfect`, `gap`. The identity includes d = 0. [Bounds](Bounds.lean) `private_bound` translates the input bound. |
| 2. Shortest augmentation and exposed sets | [ShortestAug](ShortestAug.lean) `two_steps`, `monotone_step`, `interpolate`, `exact_size`, `threshold`, `small`, `exposed`, `rectangle`. [Bounds](Bounds.lean) `balanced_count` and `general_count` bound the number of tests. |
| 2. Surplus and the extremal graph | [ShortestAug](ShortestAug.lean) `Surplus`, `hall`, `Surplus.extend`, `Surplus.perfect`, `Local.expand`, `Surplus.bound`, `stair_surplus`, `stair_tight`. The ceiling is written as natural division of n + r by r + 1. |
| 3. Matrix and graph | [MainConstruction](MainConstruction.lean) `Main.pad_witness`, `padding`, `frame`, `holes`, `graph`, `order`, `expansion`. [Layers](Layers.lean) `Layers.Frame.graph`, `surplus`, `extendable`. [Consequences](Consequences.lean) `Main.connected`. |
| 4. Arbitrary exposed vertices | [Layers](Layers.lean) `Layers.Frame.access`, `c_cover`, `c_mate`, `cold_fill`, `high_reach`, `one_ordinary`, `deficiency_two`, `universal_bound`, `upper`. [Reduced](Reduced.lean) `Layers.Frame.trim`, `map_reach`, `lift_short`, `extract`. |
| 5. Forced layers and explicit matching | [Layers](Layers.lean) `Layers.Frame.rise`, `slow`, `prefix_fill`, `forcing`. [Witness](Witness.lean) `Layers.Frame.make_design`, `witness`, `walk_lower`, `lower`, `exact_cost`, `w_base`, `w_iff`, `local_sizes`, `dichotomy`. [Consequences](Consequences.lean) `Layers.Frame.exact_layers`, `reduced_cost`, `Main.yes_witness`. |
| 1 and 5. Main conclusions | [MainConstruction](MainConstruction.lean) `Main.main` and `Main.parameter_reduction`. [Bounds](Bounds.lean) `Main.constant_exists`, `Main.scaling`, `Main.scaled_extension`, `Main.every_edge`, `cutoff`. |
| 5. Variable gap | [VaryingGap](VaryingGap.lean) `Square`, `maxBicliqueOrder`, `square_iff`, `Varying.witness`, `extract`, `identity`, `varying_gap`, `preserved`. |
| 6. Subdivision | [Subdivision](Subdivision.lean) `SimpleInput.packing_free`, `avoid`, `subdivision`, `hood_four`, `count_hoods`, `perfect_code`, `nondivisible`, `reduction`, `no_four`, `degree`, `NoFour.complement`. [Consequences](Consequences.lean) `SimpleInput.cubic_sizes`. |
| 7. Colorings from vertices | [ColorClasses](ColorClasses.lean) `Colors.adj`, `Proper`, `Rep`, `BColor`, `count`, `chi`, `chiB`, `Proper.size`, `bonomo`, `paint_ok`, `chromatic`, `b_chromatic`, `gap`, `above`, `test_gap`. |
| 7–8. The two reductions | [BColoring](BColoring.lean) `Equality.graph`, `maximum_size`, `deficiency`, `reverse`, `forward`, `result`, `Isolate.unchanged`, `Isolate.balance`, `color_transfer`. [Subdivision](Subdivision.lean) `SimpleInput.supplied` transfers the subcubic construction to a supplied color target. |

## Reading the proofs

A forward-step walk retains its support and its step count. Equality of those two sizes rules out repetition of an edge. Matching uniqueness on that support rules out repetition of a row or column. `Walk.minimal` and `flip_spec` prove simplification and augmentation. For the converse, `Local.charge` counts distinct new edges across search cuts. For every larger matching N it proves at least (k + 1)(|N| − |M|) new edges when M is k-maximal. This gives the replacement equivalences and the two-step bound without needing a separate graph decomposition theorem.

The approved hypotheses appear explicitly. `rectangle` requires the exposed pair to be nonadjacent. `Layers.Frame.forcing` requires `Near M`, defined by |M| strictly below the row count. This matters because `ell` is infinite on maximum matchings. `worst` maximizes over valid matchings of size n − 1. Under a perfect matching the relevant family is nonempty for n ≥ 1.

Matrices are arbitrary predicates on finite index types. A true entry means one. High vertices can be independently relabeled on the two sides, so the chosen high sets use the same indices. The two copies remain separate vertex classes. A simple input graph uses an injective map from edges to unordered two-element endpoint sets. Colors may use vertex labels, of which there are enough for every partition. The characterization of arbitrary proper colorings works for any label type.

## Scope

The project checks the finite combinatorics, existence arguments, numerical bounds and reduction biconditionals. It uses Mathlib's proved finite Hall theorem. Complexity classes, machine encodings, running-time analysis, Cook–Levin, the cited source-problem hardness results and topological planarity are outside the formalization. The code proves the degree and induced-subgraph restrictions used with the separate planarity argument. Literature priority and the historical comparisons are outside the proof statements.
