# TopEndC3

Lean 4 formalization of the [matching threshold report](../report.md). Declarations live in `C3`. The [index](INDEX.md) links each declaration to its source and records the dependencies printed by Lean.

## Main result

[GlobalDecision.lean](GlobalDecision.lean) proves `betaViaBoundedGeneral`. For a simple finite edge set `G` with endpoints in the finite set `X`, let `n = nu G`. For every `c ≥ 1` the theorem gives both equivalences.

* `beta G (n-c) < n ↔ dropTest G X c`
* `∀ b, beta G (n-c) ≤ b ↔ budgetTest G X c b`

Subtraction is on natural numbers. The small case `n < 2*c-1` uses a bounded twin kernel. The general case caps twins, checks the resulting deficiency bound, and invokes [BoundedSearch](BoundedSearch.lean). No layout, dual, pocket completion, deficiency hypothesis or fresh elements of the vertex type are required from the caller.

## Proof guide

| Report | Entry points |
|---|---|
| §§2–3 | [Cone](Cone.lean) proves the factor-critical bound. [Arms](Arms.lean) proves sharpness and the deficiency-one witnesses. [LevelExamples](LevelExamples.lean), [EightPorts](EightPorts.lean) and [SixNeighbors](SixNeighbors.lean) give the score-two equalities. |
| §4 | [ClippedCount](ClippedCount.lean) proves Equation 5. [GeneralChain](GeneralChain.lean) supplies `splitFreeGeneral`, `boundedChain` and `cutwidthGeneral`. Trimming uses low endpoints of small branches. The restored bound counts original allowed edges. |
| §5 | [CrossingSets](CrossingSets.lean), [VectorBounds](VectorBounds.lean) and [VectorDP](VectorDP.lean) give exact splicing, spanning codes, state bounds and reward dominance. `elementaryTestGeneral` discharges the chain hypothesis. |
| §§6–7 | [Localization](Localization.lean) proves the balance directly on real vertices. [SimultaneousCaps](SimultaneousCaps.lean) combines optima. [GroupRewards](GroupRewards.lean), [GroupLifting](GroupLifting.lean) and [CellCompleteness](CellCompleteness.lean) handle simultaneous choices. |
| §9 | [StripBrick](StripBrick.lean), [StripValue](StripValue.lean) and [StripOptimal](StripOptimal.lean) prove brick status, exact overlap two for the displayed witness, and exclusion of score one for every near-perfect matching when `k ≥ 2`. |
| §10 | [BrickCuts](BrickCuts.lean) rules out nontrivial tight cuts. [BrickDual](BrickDual.lean) and [GoodRun](GoodRun.lean) prove the rational deficit and run bounds. [Subdivision](Subdivision.lean) gives six distinct branches and nine paths above order 8430. Seven paths are edges and two use distinct internal vertices. |
| §11 | [BrickReduction](BrickReduction.lean) proves `brickReductionIff` for an `a × a` Boolean matrix and `1 ≤ p ≤ a`. It includes both decisions at radius three with `c = n-3`. [FreeEnds](FreeEnds.lean) and [PartnerSets](PartnerSets.lean) derive the necessary holes from unrestricted witnesses. |

The simultaneous search uses a variant of §7. For each active component it takes the union of the component and its pockets free of local losses and other active components. It fixes the matching edges leaving each such union and the remaining paid edges outside the active components. Each cell contains the remaining vertices belonging to exactly one such union. Overlaps go to the forbidden-edge remainder. The proof bounds the fixed edges by `fixedLimit` and the removed vertices by the bound in `BoundedSearch`. The values of the search functions outside the chosen component set are immaterial.

The barrier argument in [ShoreFamily](ShoreFamily.lean) and [StarShore](StarShore.lean) follows the strategy in Carvalho, Lucchesi and Murty, [On Tight Cuts in Matching Covered Graphs](https://www.facom.ufms.br/wp-content/uploads/2016/04/elp-bondy.pdf), §§2–4. The proof of the ceiling scales rational potentials by 1,000 and rounds down. [LayerMetric](LayerMetric.lean) proves the rounding allowance in the edge inequality.

## Verification and trust boundary

Use the pinned Lean `v4.37.0-rc1` and the existing binary package views under `cached/`. From this directory run

```powershell
python -B audit.py --generate
python -B audit.py --protected --replay *> audit.log
```

The audit checks the source inventory and forbidden tokens, builds the library, runs [VerifyTopEndC3](VerifyTopEndC3.lean), checks each declaration against the allowlist `propext`, `Classical.choice`, `Quot.sound`, and calls `LeanChecker.replayFromImports` for every authored module including the queries. See [audit output](audit.log), [Lean queries](verification.log) and [replay](replay.log). In this standalone export, run `python -B audit.py --replay` or the repository root `verify_all.py`.

Replay assumes the imported environments, including prebuilt Mathlib, TopEnd and TopEndGeneral. The audit scripts and hashes provide inventory and integrity checks. The mathematical results depend on Lean's kernel and the printed primitive dependencies. The search and dynamic program are mathematical relations using finite optima and classical choice. This development does not verify the Python implementation, machine runtime, solver logs, geometric planarity, or formal complexity classes. The hardness result is the graph reduction and its equivalences. The complexity classification of Balanced Biclique and polynomial runtime analysis remain external.
