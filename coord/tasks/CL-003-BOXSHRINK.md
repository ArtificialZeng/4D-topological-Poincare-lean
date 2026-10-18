# CL-003-BOXSHRINK — Piecewise-linear box shrink in the standard solid torus

> **Superseded 2026-10-18 by `CL-003-BOXSHRINK-2`** (candidate `3d398ef8056b44237b5e83d218abec30035cdc4d`), after Codex's specification review (11:13Z, NEEDS_HUMAN): the geometric support claim needs `0 < R₂`, absent from the constructor (counterexample `R₂ = 0`, division by zero). Accepted; `boxShrink` now takes `hR₂ : 0 < R₂` and the support is stated geometrically (`boxShrink_apply_of_notMem_box`). See `coord/tasks/CL-003-BOXSHRINK-2.md`, `coord/handoffs/CL-003-BOXSHRINK-2-shrink.md`. Kept unmodified below as the record.

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-003-TWISTS** (MERGED). Second task of the standard Whitehead model programme (`research/git_claude/docs/D7-GEOMETRIC-INPUTS.md`): the final move of every shrinking of a solid-torus stage is a radial contraction inside a chart; this task provides it as an explicit homeomorphism of the model `S¹ × ℝ × ℂ`.
- Dependencies: `CL-003-TWISTS` (`WhiteheadModel`: `Ambient`, `solidTorus`, the circle instances). Mathlib: `Real.Angle.toReal` (`coe_toReal`, `toReal_coe_eq_self_iff`, `abs_toReal_le_pi`), `AddCircle.norm_coe_eq_abs_iff`, `AddCircle.continuousAt_equivIoc`, `Continuous.if_le`, `Prod.dist_eq`.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-BOXSHRINK/`, `coord/tasks/CL-003-BOXSHRINK.md` (+ `coord/handoffs/CL-003-BOXSHRINK-*.md`).
- Source: Freedman 1982, Theorem 7.4 (p. 423): the shrinking homeomorphisms are "tapered continuously … to the identity near `∂T_i`"; Addendum B (p. 424): "`T_{i+1}` may be shrunk small inside `T_i`". The contraction of a small set inside a chart to arbitrarily small diameter by a radial piecewise-linear map is the standard last step (Bing's shrinking), not a numbered statement of the paper.

## Exact Lean content (namespace `Poincare4D.BingShrinking.Whitehead`, file `BoxShrink.lean`)

```lean
def profile (l r : ℝ) : ℝ                 -- l·r on [0, 1/2], linear from (1/2, l/2) to (1, 1), r beyond
def scale (l r : ℝ) : ℝ                   -- profile l r / r, in a form continuous on ℝ
def profileInv (l r : ℝ) : ℝ
def scaleInv (l r : ℝ) : ℝ
theorem scale_mul {r : ℝ} (hr : 0 ≤ r) : scale l r * r = profile l r
theorem scaleInv_profile_mul_scale (hl : 0 < l) (hl1 : l ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    scaleInv l (profile l r) * scale l r = 1
theorem scale_profileInv_mul_scaleInv (hl : 0 < l) (hl1 : l ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    scale l (profileInv l r) * scaleInv l r = 1
theorem continuous_scale : Continuous (scale l)
theorem continuous_scaleInv (hl : 0 < l) (hl1 : l ≤ 1) : Continuous (scaleInv l)

theorem norm_angle_eq_abs_toReal (φ : Real.Angle) : ‖φ‖ = |φ.toReal|
theorem continuousAt_toReal {θ : Real.Angle} (h : θ ≠ π) : ContinuousAt Real.Angle.toReal θ

variable (θ₀ : Real.Angle) (R₁ R₂ : ℝ)
def lift (p : Ambient) : ℝ := (p.1 - θ₀).toReal
def boxNorm (p : Ambient) : ℝ := max (‖p.1 - θ₀‖ / R₁) (‖p.2‖ / R₂)
theorem dist_center_le (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (p : Ambient) :
    dist p (θ₀, (0 : ℝ × ℂ)) ≤ max R₁ R₂ * boxNorm θ₀ R₁ R₂ p
def boxMap (l : ℝ) (p : Ambient) : Ambient      -- (θ₀ + ↑(scale l (boxNorm p) * lift p), scale l (boxNorm p) • p.2)
def boxMapInv (l : ℝ) (p : Ambient) : Ambient   -- the same with scaleInv

/-- the box shrink, supported in {‖θ − θ₀‖ < R₁, ‖y‖ < R₂}, R₁ < π -/
def boxShrink (hR₁ : 0 < R₁) (hR₁π : R₁ < π) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) : Ambient ≃ₜ Ambient
theorem boxShrink_apply_of_one_le (h : 1 ≤ boxNorm θ₀ R₁ R₂ p) : boxShrink θ₀ R₂ hR₁ hR₁π hl hl1 p = p
theorem boxNorm_boxShrink (p) : boxNorm θ₀ R₁ R₂ (boxShrink θ₀ R₂ hR₁ hR₁π hl hl1 p) = profile l (boxNorm θ₀ R₁ R₂ p)
theorem boxNorm_boxShrink_le_of_le_half (h : boxNorm θ₀ R₁ R₂ p ≤ 1 / 2) :
    boxNorm θ₀ R₁ R₂ (boxShrink θ₀ R₂ hR₁ hR₁π hl hl1 p) ≤ l / 2
theorem norm_snd_boxShrink_le (p) : ‖(boxShrink θ₀ R₂ hR₁ hR₁π hl hl1 p).2‖ ≤ ‖p.2‖
theorem boxShrink_mem_solidTorus (hp : p ∈ solidTorus r) : boxShrink θ₀ R₂ hR₁ hR₁π hl hl1 p ∈ solidTorus r
theorem dist_boxShrink_center_le (hR₂ : 0 < R₂) (h : boxNorm θ₀ R₁ R₂ p ≤ 1 / 2) :
    dist (boxShrink θ₀ R₂ hR₁ hR₁π hl hl1 p) (θ₀, (0 : ℝ × ℂ)) ≤ max R₁ R₂ * (l / 2)
```

## Faithfulness notes

- The box `{‖θ − θ₀‖ < R₁, ‖y‖ < R₂}` with `R₁ < π` is a chart (a 4-cell) around `(θ₀, 0)`; `boxNorm` is its "cube norm". `boxShrink` scales a point towards the centre by the factor `scale l (boxNorm p)`: `l` on the inner half-box, linearly tapered to `1` at the boundary of the box, `1` outside — so it is the identity outside the box (`boxShrink_apply_of_one_le`) and carries the inner half-box into the box of norm `l/2` (`boxNorm_boxShrink_le_of_le_half`); by `dist_center_le` the image of the inner half-box has diameter `≤ l · max R₁ R₂`, arbitrarily small as `l → 0`. The fibre norm never increases, so every solid torus is preserved (`boxShrink_mem_solidTorus`), as needed for `ShrinksInside`.
- The inverse is explicit: scaling by the inverse profile at the new norm (`scaleInv_profile_mul_scale`, `scale_profileInv_mul_scaleInv`). The circle coordinate is handled through the lift `Real.Angle.toReal` to `(−π, π]`, which is continuous away from `π` (`continuousAt_toReal`, from Mathlib's `AddCircle.continuousAt_equivIoc`); at the antipode `θ₀ + π` the box norm exceeds `1` so the map is locally the identity. No inverse-function or isotopy-extension theorem is used.
- `scale` and `scaleInv` are written with `max r (1/2)` (resp. `max r (l/2)`) in the middle-piece denominator so that the formulas are continuous on all of `ℝ` (`Continuous.if_le`); they agree with `profile l r / r` where it matters.

## Nonvacuity and consumers

- `l = 1` gives the identity; any `0 < l < 1` gives a genuine contraction. Consumer: `CL-003-UNCLASP` (the final shrink of the unclasped tube, and the self-similar induction for `ShrinksInside`, design note §"Freedman's moves" item 4).

## Completion criteria

`tools/lean_check.py --task CL-003-BOXSHRINK research/git_claude/shrinking/WhiteheadModel.lean research/git_claude/shrinking/BoxShrink.lean`; all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`, zero diagnostics; Codex review; handoff.
