# DS-075 COMPLETE — literal original interior model on the actual smooth chart core

**Scope**: `research/git_deepseek/DS-075-original-interior-model/InteriorModelOnCore.lean`,
namespace `Poincare4D.ActualInteriorModelOnCore`.  Packet: integration `ff18a400`.  DS074
(`3f53a4e3`) is reused unchanged; the scope `environment.json` prepends the DS074 object bank (plus the
OriginalEndBoxCore bank inherited from DS074, needed only by DS074).

## Actual compiler result (official Lean 4.35)

```
python3 …/DS-075-original-interior-model/compile.py InteriorModelOnCore
→ InteriorModelOnCore EXIT 0
→ build/InteriorModelOnCore-001.json: exit_code 0,
  source_sha256 = 9cb5c1748615a06d7f92906629b6c946498e6ea6110ae6d06c33421b88ada312
```
All four owned terminals audited to `[propext, Classical.choice, Quot.sound]` only.

## Checkpoint 1 — the original family/correction IS the model on the core

```lean
theorem original_family_on_core (s : ℝ) {y : MorseModel (m + 1)}
    (hy : morseNorm (m + 1) y < q.R₂) :
    morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D s (D.χ y) =
      modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s y

theorem original_correction_on_core (s : ℝ) {y} (hy : morseNorm (m + 1) y < q.R₂) :
    ActualInteriorMorseCorrection.interiorCorrection (D := D) (q := q) (D.χ y, s) =
      modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s y -
        (morseNormalForm hk c y - c + q.ε * (1 - 2 * s))
```
Proof uses exactly the original chart data: `morseRoundedFunction_eq_model_of_mem_openBall` with
`R₁' = q.R₂` (`q.R₀_R₁`, `q.R₀_nonneg`, `q.R₁_R₂`, `q.R₂_le`), `D.χ.left_inv` on
`y ∈ D.χ.source` (from `D.closedBall_subset_source`), and the literal `D.normalForm_on` at
`morseNorm y ≤ D.R`.  No model-equality premise, no global regularity and no critical-point uniqueness
is used or added; same-value fibers may still have several critical points and empty/extreme indices are
untouched (the statements are pointwise in `y`).

## Checkpoint 2 — genuine open spatial core and uniform-in-parameter locality

```lean
def interiorCore (D) (q) : Set X := D.χ '' {z | morseNorm (m + 1) z < q.R₂}
theorem isOpen_interiorCore : IsOpen (interiorCore D q)
theorem correctionBall_subset_interiorCore :
    ActualInteriorMorseCorrection.correctionBall D q ⊆ interiorCore D q
theorem eventually_family_eq_model (x) (hx : x ∈ interiorCore D q) :
    ∀ᶠ z in 𝓝 x, ∀ s : ℝ,
      morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D s z =
        modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s (D.χ.symm z)
```
Openness is the open-mapping property of the chart on its source (`image_mem_nhds` with the open model
ball `morseNorm < q.R₂`, whose continuity is `continuous_morseNorm`); the compact `correctionBall` sits
inside the core since `R₁ < R₂`; and on the core `D.χ.symm z` is the literal model point, so checkpoint 1
gives the formula for every real `s` simultaneously (one neighbourhood, unbounded parameter).

## Consumer and boundaries

Supplies the original five-dimensional `W` finite simultaneous rounding with the actual interior
chart-model identity on an OPEN neighbourhood, so the global patch can transport model noncriticality at a
moving level.  This task does not assert that noncriticality, and does not prove full HC/DET, the proper
product or the original Poincaré theorem.
