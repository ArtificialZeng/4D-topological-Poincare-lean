# DS067 — ordered bands for all three actual critical strata

Owner: DeepSeek, `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`.
Exclusive new scope: `research/git_deepseek/DS-067-all-strata-ordered-bands/`.

## Fixed inputs; no duplicate task

- DS064 completed `69df5697`: `AllStrataCriticalValues.lean`, both `exact_membership_checkpoint` and `common_band_checkpoint`.
- Original contract `c63674c3`: `HCAllStrataCriticalValueContract.allCriticalValues F` is the UNION of the finite interior, bottom-end and top-end critical-value sets on the SAME `JointFamily U g f₀ f₁ u v N`.
- This packet imports the actual filename `AllStrataCriticalValues`, not a newly mirrored DS064 definition.
- A direct search of DS064–066 and current Codex HC sources finds no all-strata ordered-band schedule. The historical `resume-012/OrderedCriticalValues.lean` / `ActualRegularGaps.lean` handle INTERIOR values only and do not discharge this target.

## Exact endpoints — continue both without review wait

The typechecked statements are definitions in `AllStrataOrderedBandsContract.lean`, namespace
`Poincare4D.HCAllStrataOrderedBandsContract`.

1. `ordered_values_checkpoint (F : JointFamily U g f₀ f₁ u v N) : OrderedValuesCheckpoint F`
   produces `n`, `c : Fin n → ℝ`, `StrictMono c` and `range c = ↑(allCriticalValues F)`.
2. `ordered_bands_checkpoint (F : JointFamily U g f₀ f₁ u v N) : OrderedBandsCheckpoint F`
   takes ONLY the existing endpoint regularity and produces the same kind of enumeration and ONE `δ > 0` for all values, closed bands inside `(u,v)`, strictly separated bands for all `i < j`, and regularity of **g, f₀ and f₁** at every remaining level in `[u,v]`.

Empty finite critical-value sets are allowed (`n = 0`); choose any positive δ in that case. Do not add nonemptiness, `u < v`, distinct critical POINT values, a globally end-regular interior band, or geometric crossing hypotheses. Multiple points and multiple strata with one value stay represented by that one distinct value.

## Bounded proof route

- Reuse Mathlib `Finset.orderEmbOfFin` / `Finset.range_orderEmbOfFin` and its strict monotonicity. The old interior-only file shows the exact API but its critical-value definition must not be reused.
- Use DS064's actual exact-membership theorem to transfer endpoint regularity to strict interior position of all enum values.
- Choose a common sufficiently small positive δ below finitely many endpoint distances and half-pair gaps; handle the empty finite family separately. Alternatively shrink the already proved per-value DS064 radii and finite pair separation. No new choice certificate is an input.
- For complement regularity, an actual critical point would have its value equal to some `c i` by DS064 membership; since δ is positive that level is in the open band, contradiction. Do not reprove three-stratum finite criticality or local bands.

## Real downstream consumer and literature

This is finite scheduling data for the actual common-cut end-critical half-handle producer and the subsequent same-W recursion through **all** critical values. Root/Codex owns the geometric half-handle, common end cuts, collars/rounding and regular flow. This task claims none of those crossings or any proper product.
Mathematical source: finite critical-value ordering and elementary separation in ℝ; the genuine critical-point finiteness and original map identities are imported from `JointFamily` and DS064. Existing manuscript route: Freedman 1982 §10 (local `research/sources/freedman1982.txt`, Theorem10.3 around line3271, proper Morse function at line3450). The finite schedule is formal infrastructure for that route, not a claim that these exact auxiliary lemmas appear verbatim in the paper. No external search is needed.

## Build / handoff

Copy `environment.json` and `compile.py` from this packet to the exclusive new scope. Change `cwd`, `objects` and prepend only your own new object directory to `LEAN_PATH`; retain the packet object directory so `import AllStrataOrderedBandsContract` resolves. Output `AllStrataOrderedBands.lean`; invoke:

`python3 /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-067-all-strata-ordered-bands/compile.py AllStrataOrderedBands`

The driver compiles through official Lean4.35.0 and the existing read-only object banks. No full library rebuild. Add the two terminal `#print axioms` queries, require the standard three axioms and no sorry/admit/unsafe custom axiom. Commit scoped source and successful build evidence, then a short Handoff with the proof SHA and exact unresolved downstream geometry. Do not edit old frozen inputs or another author's HC source. A compiled submitted checkpoint immediately permits the next checkpoint.

Specification/source/object bank: Codex commit `1b3ac6b9`, read-only `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/all_strata_ordered_bands_contract/`. Copy that producer environment/compile.py as instructed.
