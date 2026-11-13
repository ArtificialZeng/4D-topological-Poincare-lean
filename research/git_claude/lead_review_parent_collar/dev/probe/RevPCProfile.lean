import PCollStatements
import JunctionBlend
noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.RevPC
open Poincare4D.ParentCollarLead

/-- An admissible profile exists for every `δ` and every `ε > 0` (the exact `lam_profile` shape of
`ParentCollar`: Lipschitz constant `1/4`, bound `κ = ε`). -/
theorem exists_profile (δ ε : ℝ) (hε : 0 < ε) : ∃ lam : ℝ → ℝ, IsProfile lam δ (1 / 4) ε := by
  obtain ⟨B, hB0, hB⟩ := ThreeStageSmoothAtlas.exists_stD_bound
  set c : ℝ := min ε (1 / (4 * (B + 1))) with hc
  have hc0 : 0 < c := lt_min hε (by positivity)
  have hcε : c ≤ ε := min_le_left _ _
  have hcB : c * B ≤ 1 / 4 := by
    have h1 : c ≤ 1 / (4 * (B + 1)) := min_le_right _ _
    have h2 : c * B ≤ 1 / (4 * (B + 1)) * B := mul_le_mul_of_nonneg_right h1 hB0
    have h3 : 1 / (4 * (B + 1)) * B ≤ 1 / 4 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hlip : ∀ x y : ℝ, |Real.smoothTransition x - Real.smoothTransition y| ≤ B * |x - y| := by
    intro x y
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Real.smoothTransition) (C := B)
      (s := univ) (fun z _ => Real.smoothTransition.contDiff.differentiable_one.differentiableAt)
      (fun z _ => by
        rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [ThreeStageSmoothAtlas.stD_nonneg z, show ThreeStageSmoothAtlas.stD z = deriv Real.smoothTransition z from rfl], hB z⟩)
      convex_univ (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs] using h
  refine ⟨fun s => c * Real.smoothTransition (s - δ), ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  · intro s hs; simp [Real.smoothTransition.zero_of_nonpos (by linarith : s - δ ≤ 0)]
  · intro s hs; exact mul_pos hc0 (Real.smoothTransition.pos_of_pos (by linarith))
  · intro s s'
    have h := hlip (s - δ) (s' - δ)
    rw [← mul_sub, abs_mul, abs_of_pos hc0]
    calc c * |Real.smoothTransition (s - δ) - Real.smoothTransition (s' - δ)|
        ≤ c * (B * |s - δ - (s' - δ)|) := mul_le_mul_of_nonneg_left h hc0.le
      _ = c * B * |s - s'| := by ring_nf
      _ ≤ 1 / 4 * |s - s'| := mul_le_mul_of_nonneg_right hcB (abs_nonneg _)
  · intro s
    have := Real.smoothTransition.le_one (s - δ)
    nlinarith [Real.smoothTransition.nonneg (s - δ)]

theorem st_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  unfold Real.smoothTransition
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h]
  have hp : 0 < expNegInvGlue (1 / 2 : ℝ) := expNegInvGlue.pos_of_pos (by norm_num)
  field_simp; ring

/-- **The depth-zero junction model for the positive sign** (`2·jRL false = 1/2`, outside speed `3/2`): at
`D = 0` the only `D̃`-dependence is the cone width, and the radial row of `jPolarR` is, to first order,
`r(X) = −X·(1/2 + w)`, `w = 1 − smoothTransition(2X/D̃)` (`mA`, `mB`, `jLin` of `JunctionDeriv`/`JunctionBlend`
with the `+D` term of `jLin` equal to `0`). The other three model rows do not depend on `X`. This model is NOT
injective: `X = D̃/4` and `X = D̃/2` have the same image. -/
def modelR (Dt X : ℝ) : ℝ := -X * (1 / 2 + (1 - Real.smoothTransition (2 * X / Dt)))

theorem modelR_not_inj (Dt : ℝ) (hD : 0 < Dt) : modelR Dt (Dt / 4) = modelR Dt (Dt / 2) ∧ Dt / 4 ≠ Dt / 2 := by
  refine ⟨?_, by intro h; linarith⟩
  unfold modelR
  have e1 : 2 * (Dt / 4) / Dt = 1 / 2 := by field_simp; ring
  have e2 : 2 * (Dt / 2) / Dt = 1 := by field_simp
  rw [e1, e2, st_half, Real.smoothTransition.one]
  ring

/-- For contrast, the ORIGINAL cone (cone width = true depth `D`, `jLin` radial `= −X + D`) at depth `D > 0`:
`r(X) = −X/2 + w·(−X + D)`, which is the injective `JunctionBlend` regime; at `X = D/4` vs `X = D/2` it differs. -/
def modelRorig (D X : ℝ) : ℝ := -X / 2 + (1 - Real.smoothTransition (2 * X / D)) * (-X + D)

theorem modelRorig_differs (D : ℝ) (hD : 0 < D) : modelRorig D (D / 4) ≠ modelRorig D (D / 2) := by
  unfold modelRorig
  have e1 : 2 * (D / 4) / D = 1 / 2 := by field_simp; ring
  have e2 : 2 * (D / 2) / D = 1 := by field_simp
  rw [e1, e2, st_half, Real.smoothTransition.one]
  intro h; nlinarith

end Poincare4D.RevPC
