# DS-074 STATUS — CP1 compiled; CP2/CP3 open (handoff)

**Scope**: `research/git_deepseek/DS-074-interior-morse-correction/InteriorMorseCorrection.lean`,
namespace `Poincare4D.ActualInteriorMorseCorrection`.  Packet: integration `2f2678cf`.

## Compiled CP1 (official Lean 4.35, standard three axioms)

```lean
def interiorCorrection (z : X × ℝ) : ℝ :=
  morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D z.2 z.1 -
    (f z.1 - c + q.ε * (1 - 2 * z.2))

theorem interiorCorrection_eq (z : X × ℝ) :
    interiorCorrection z =
      (1 - z.2) * (morseRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ D z.1 - f z.1 - q.ε)
theorem interiorCorrection_at_one (x : X) : interiorCorrection (x, 1) = 0
theorem contMDiff_interiorCorrection [T2Space X]
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : X × ℝ => interiorCorrection z)
```
Key algebraic reduction (proved by `ring`): the literal correction is `(1-s)·(morseRoundedFunction − f − ε)`,
so joint smoothness follows from `contMDiff_morseRoundedFunction` (with `R₁' := q.R₂` and
`q.R₀_R₁`, `q.R₀_nonneg`, `q.R₁_R₂`, `q.R₂_le`, `q.R₂_smooth`) composed with `contMDiff_fst`, and from the
smooth factor `1 − s`.  No boundaryless assumption, no new chart/manifold input.  Note that
`morseRoundedFunction`/`morseSublevelIsotopyFamily` are at universe `Type 0`, matching the actual
`CappedCylinder U`, so CP1 is stated for `X : Type`.

Build receipt: `build/InteriorMorseCorrection-001.json`, exit 0.

## Remaining CP2/CP3 (exact plan, not yet formalized)

* CP2: `K := D.χ '' {y | morseNorm (m+1) y ≤ q.R₁}`; `IsCompact K` from `D.χ.continuousOn`/image of the
  compact `morseNorm` closed ball; zero off `K` for every real `s` via
  `interiorCorrection_eq` + `morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall` (then the
  `(1-s)·0` factor); joint tsupport ⊆ `K × univ`, pointwise compact support on `K`.
* CP3: `A.sameI`/`A.boundI` plus `OriginalEndBoxCore.small_model_mem_closedHandle` to place each `K`
  inside the original `closedHandle` range, giving disjointness from bottom/top boxes without rebuilding
  global separation.

## DS073 prose correction (required by this packet)

The actual common cut is `A.cut.δ = A.b/4 = (A.qI/B/T p).ε` — **not** `A.b`.  The DS073 compiled code and
receipts are unaffected; only the handoff wording was wrong.

## Boundaries

This is the interior local Morse rounding input for the finite same-critical-level three-stratum smooth
patching; it does not prove handle cancellation, the proper product or the original Poincaré theorem.
