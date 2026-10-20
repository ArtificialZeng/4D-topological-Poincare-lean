import ActualBoundaryPsiTargetNormal
import ActualBoundaryPsiTorusMaps

/-!
# E2.6b: the page part of `Σ' = LN_F⁻¹ ∘ LN_C ∘ R`, exactly

Same task (CL-ACTUAL-BOUNDARY-PSI), `E2-SIGMA-SOURCE-DESIGN.md`. Floor level `θF = 2π - 1/4`, ceiling level `θC = 1/4`,
window symmetry on bases `Rq q = C(i) q` (`C = baseConj s`).

* The level data: `connArg θF = 0`, `connArg θC = π/2`, `holeMod = 1` at both (so both hole shears are trivial),
  `AI θF = 0`, `AI θC = π/2`, and the two hole-twist increments are equal: **`omegaI_thC`, `omegaIII_thC`**:
  `ω(θC) = ω(θF) + Δtw`, `Δtw = εS (π - 1/4)`.
* `holeTwist_add`, `holeTwist_comm`: twists about one centre add; twists about `1` and `-1` commute.
* `innerRot_thC_Rq`: `innerRot θC ∘ Rq` is the ring spiral `q ↦ e^{iψ(|q|)} q`, `ψ(r) = εS (π/2)(1 - rotCut r)`.
* **`levelNormal_sigmaPage`**: `levelNormal θF (sigmaPage q) = levelNormal θC (Rq q)` for EVERY `q`, where
  `sigmaPage = (twist about 1 by Δtw) ∘ (twist about -1 by Δtw) ∘ (ring spiral)`. So `sigmaPage = LN_F⁻¹ ∘ LN_C ∘ Rq`.
* In torus coordinates (`floorChart`): **`floorChart_sigmaPage_ring`** (the corner spiral `w ↦ e^{-iψ} w`),
  **`floorChart_sigmaPage_collarI`/`III`** (vertical shears `∓ Δtw twCut/2π`), `sigmaPage_mid` (identity).

Not claimed: the band part of `Σ'`, the source chart, the isotopy, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi

open Complex Set Metric Topology
open Poincare4D.BingShrinking.Whitehead

variable (s : Bool)

/-! ### The floor and ceiling levels -/

theorem WI_thF : WI TorusCore.thF' = lq := WI_of_ge TorusCore.thF'_ge
theorem WI_thC : WI (1 / 4) = liq := WI_of_le (by norm_num)
theorem four_lq : (4 : ℂ) * lq = 1 := by unfold lq; push_cast; ring
theorem four_liq : (4 : ℂ) * liq = Complex.I := by unfold liq; push_cast; ring
theorem connArg_thF : connArg TorusCore.thF' = 0 := by unfold connArg; rw [WI_thF, four_lq, Complex.arg_one]
theorem connArg_thC : connArg (1 / 4) = Real.pi / 2 := by unfold connArg; rw [WI_thC, four_liq, Complex.arg_I]
theorem holeMod_thF : holeMod TorusCore.thF' = 1 := by unfold holeMod; rw [WI_thF, four_lq, norm_one]
theorem holeMod_thC : holeMod (1 / 4) = 1 := by unfold holeMod; rw [WI_thC, four_liq, Complex.norm_I]
theorem AI_thF : AI TorusCore.thF' = 0 := AI_of_ge TorusCore.thF'_ge_one
theorem AI_thC : AI (1 / 4) = Real.pi / 2 := AI_of_le (by norm_num)

theorem holeShear_thF (q : ℂ) : holeShear TorusCore.thF' q = q := by
  unfold holeShear shearAmp; rw [holeMod_thF]; simp

theorem holeShear_thC (q : ℂ) : holeShear (1 / 4) q = q := by
  unfold holeShear shearAmp; rw [holeMod_thC]; simp

theorem innerRot_thF (q : ℂ) : innerRot s TorusCore.thF' q = q := by
  unfold innerRot innerRotBy; rw [connArg_thF]; simp [baseConj_baseConj]

/-- The common hole-twist increment `εS (π - 1/4)`. -/
def Δtw : ℝ := epsS s * (Real.pi - 1 / 4)

theorem omegaI_thC : omegaI s (1 / 4) = omegaI s TorusCore.thF' + Δtw s := by
  unfold omegaI Δtw sigI; rw [AI_thF, AI_thC, connArg_thF, connArg_thC]; unfold TorusCore.thF'; ring

theorem omegaIII_thC : omegaIII s (1 / 4) = omegaIII s TorusCore.thF' + Δtw s := by
  unfold omegaIII Δtw sigIII; rw [AI_thF, AI_thC, connArg_thF, connArg_thC]; unfold TorusCore.thF'; ring

/-! ### Hole twists -/

theorem holeTwist_add (c : ℂ) (a b : ℝ) (q : ℂ) : holeTwist c a (holeTwist c b q) = holeTwist c (a + b) q := by
  unfold holeTwist
  rw [show ‖c + Complex.exp (((b * twCut ‖q - c‖ : ℝ) : ℂ) * Complex.I) * (q - c) - c‖ = ‖q - c‖ by
    rw [add_sub_cancel_left, norm_mul, norm_exp_real_mul_I, one_mul], add_sub_cancel_left, ← mul_assoc,
    ← Complex.exp_add]
  congr 3
  push_cast; ring

theorem norm_far_of_near {q c c' : ℂ} (hcc : ‖c - c'‖ = 2) (h : ‖q - c‖ < 1 / 4) : 1 / 4 ≤ ‖q - c'‖ := by
  have := norm_sub_norm_le (c - c') (c - q)
  rw [show c - c' - (c - q) = q - c' by ring, norm_sub_rev c q] at this
  linarith

theorem norm_one_neg_one : ‖(1 : ℂ) - (-1)‖ = 2 := by norm_num
theorem norm_neg_one_one : ‖(-1 : ℂ) - 1‖ = 2 := by norm_num

theorem holeTwist_comm (a b : ℝ) (q : ℂ) :
    holeTwist 1 a (holeTwist (-1) b q) = holeTwist (-1) b (holeTwist 1 a q) := by
  by_cases h1 : ‖q - 1‖ < 1 / 4
  · have hq : holeTwist (-1) b q = q := holeTwist_of_far _ _ (norm_far_of_near norm_one_neg_one h1)
    have h1' : ‖holeTwist 1 a q - 1‖ < 1 / 4 := by rw [norm_holeTwist_sub]; exact h1
    rw [hq, holeTwist_of_far (-1) b (norm_far_of_near norm_one_neg_one h1')]
  · rw [holeTwist_of_far 1 a (not_lt.mp h1)]
    by_cases h2 : ‖q - (-1)‖ < 1 / 4
    · have h2' : ‖holeTwist (-1) b q - (-1)‖ < 1 / 4 := by rw [norm_holeTwist_sub]; exact h2
      rw [holeTwist_of_far 1 a (norm_far_of_near norm_neg_one_one h2')]
    · rw [holeTwist_of_far (-1) b (not_lt.mp h2), holeTwist_of_far 1 a (not_lt.mp h1)]

/-! ### The window symmetry and the ring spiral -/

/-- The window symmetry on bases, `q ↦ C(i) q`. -/
def Rq (q : ℂ) : ℂ := baseConj s Complex.I * q

theorem baseConj_mul (a b : ℂ) : baseConj s (a * b) = baseConj s a * baseConj s b := by
  unfold baseConj; split_ifs <;> simp [map_mul]

theorem norm_Rq (q : ℂ) : ‖Rq s q‖ = ‖q‖ := by
  rw [Rq, norm_mul, norm_baseConj, Complex.norm_I, one_mul]

/-- The ring spiral angle `ψ(r) = εS (π/2)(1 - rotCut r)`. -/
def ringAngle (r : ℝ) : ℝ := epsS s * (Real.pi / 2 * (1 - rotCut r))

theorem baseConj_exp (ψ : ℝ) :
    baseConj s (Complex.exp ((ψ : ℂ) * Complex.I)) = Complex.exp (((epsS s * ψ : ℝ) : ℂ) * Complex.I) := by
  have := baseConj_exp_mul s ψ 1
  rwa [mul_one, show baseConj s 1 = 1 from baseConj_ofReal s 1, mul_one] at this

theorem I_eq_exp : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I]; push_cast; simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

theorem baseConj_I : baseConj s Complex.I = Complex.exp (((epsS s * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
  conv_lhs => rw [I_eq_exp]
  exact baseConj_exp s _

theorem innerRot_thC_Rq (q : ℂ) :
    innerRot s (1 / 4) (Rq s q) = Complex.exp (((ringAngle s ‖q‖ : ℝ) : ℂ) * Complex.I) * q := by
  unfold innerRot innerRotBy
  rw [connArg_thC, norm_Rq, Rq, baseConj_mul, baseConj_baseConj,
    show -((Real.pi / 2 * rotCut ‖q‖ : ℝ) : ℂ) * Complex.I = ((-(Real.pi / 2 * rotCut ‖q‖) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    baseConj_exp, baseConj_I, ← mul_assoc, ← Complex.exp_add]
  congr 2
  unfold ringAngle; push_cast; ring

/-! ### The page part of `Σ'` -/

/-- **The page part of `Σ'`**: the ring spiral, then the two common hole twists. -/
def sigmaPage (q : ℂ) : ℂ :=
  holeTwist 1 (Δtw s) (holeTwist (-1) (Δtw s) (Complex.exp (((ringAngle s ‖q‖ : ℝ) : ℂ) * Complex.I) * q))

/-- **`sigmaPage = LN_F⁻¹ ∘ LN_C ∘ Rq`**, as an exact identity of the level normalizations. -/
theorem levelNormal_sigmaPage (q : ℂ) :
    levelNormal s TorusCore.thF' (sigmaPage s q) = levelNormal s (1 / 4) (Rq s q) := by
  unfold levelNormal
  rw [innerRot_thF, holeShear_thF, innerRot_thC_Rq, holeShear_thC]
  unfold sigmaPage
  rw [← holeTwist_comm (Δtw s) (omegaIII s TorusCore.thF'), holeTwist_add, holeTwist_add, omegaI_thC,
    omegaIII_thC]

theorem sigmaPage_eq_inv (q : ℂ) :
    sigmaPage s q = Function.surjInv (levelNormal_bijective s TorusCore.thF').surjective
      (levelNormal s (1 / 4) (Rq s q)) := by
  apply (levelNormal_bijective s TorusCore.thF').injective
  rw [levelNormal_sigmaPage]
  exact (Function.surjInv_eq _ _).symm

theorem norm_exp_mul (a : ℝ) (q : ℂ) : ‖Complex.exp ((a : ℂ) * Complex.I) * q‖ = ‖q‖ := by
  rw [norm_mul, norm_exp_real_mul_I, one_mul]

theorem ringAngle_of_le {r : ℝ} (h : r ≤ 2) : ringAngle s r = 0 := by
  unfold ringAngle; rw [rotCut_of_le h]; ring

theorem sigmaPage_of_le (q : ℂ) (h : ‖q‖ ≤ 2) :
    sigmaPage s q = holeTwist 1 (Δtw s) (holeTwist (-1) (Δtw s) q) := by
  unfold sigmaPage; rw [ringAngle_of_le s h]; simp

/-- In the middle of the page `Σ'` is the identity. -/
theorem sigmaPage_mid (q : ℂ) (h : ‖q‖ ≤ 2) (h1 : 1 / 4 ≤ ‖q - 1‖) (h3 : 1 / 4 ≤ ‖q + 1‖) : sigmaPage s q = q := by
  rw [sigmaPage_of_le s q h, holeTwist_of_far (-1) _ (by rwa [sub_neg_eq_add]), holeTwist_of_far 1 _ h1]

theorem sigmaPage_ring (q : ℂ) (h : 2 ≤ ‖q‖) :
    sigmaPage s q = Complex.exp (((ringAngle s ‖q‖ : ℝ) : ℂ) * Complex.I) * q := by
  have hn := norm_exp_mul (ringAngle s ‖q‖) q
  set p := Complex.exp (((ringAngle s ‖q‖ : ℝ) : ℂ) * Complex.I) * q with hp
  have h1 : 1 / 4 ≤ ‖p - 1‖ := by
    have := norm_sub_norm_le p 1; rw [norm_one] at this; linarith
  have h3 : 1 / 4 ≤ ‖p - (-1)‖ := by
    have := norm_sub_norm_le p (-1); rw [norm_neg, norm_one] at this; linarith
  unfold sigmaPage
  rw [← hp, holeTwist_of_far (-1) _ h3, holeTwist_of_far 1 _ h1]

/-! ### In torus coordinates -/

theorem angCls_rot (α : ℝ) {v : ℂ} (hv : v ≠ 0) :
    TorusCore.angCls (Complex.exp ((α : ℂ) * Complex.I) * v) =
      TorusCore.angCls v + ((-α / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv' := Complex.norm_mul_exp_arg_mul_I v
  have e : Complex.exp ((α : ℂ) * Complex.I) * v =
      ((‖v‖ : ℝ) : ℂ) * Complex.exp (((α + Complex.arg v : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← hv']
    rw [show (((α + Complex.arg v : ℝ) : ℂ) * Complex.I) = (α : ℂ) * Complex.I + (Complex.arg v : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_add]; ring
  have e2 : v = ((‖v‖ : ℝ) : ℂ) * Complex.exp (((Complex.arg v : ℝ) : ℂ) * Complex.I) := hv'.symm
  rw [e, TorusCore.angCls_exp _ hpos]
  conv_rhs => rw [e2, TorusCore.angCls_exp _ hpos, ← AddCircle.coe_add]
  congr 1; ring

/-- On the ring, `Θ Σ' Θ⁻¹` is the corner spiral `w ↦ e^{-iψ} w`. -/
theorem floorChart_sigmaPage_ring {q : ℂ} (h2 : 2 ≤ ‖q‖) (h8 : ‖q‖ ≤ 8) :
    TorusCore.floorChart (sigmaPage s q) =
      TorusCore.π (Complex.exp (((-ringAngle s ‖q‖ : ℝ) : ℂ) * Complex.I) * TorusCore.ringLift q) := by
  rw [sigmaPage_ring s q h2]
  have hn := norm_exp_mul (ringAngle s ‖q‖) q
  rw [TorusCore.floorChart_ring (by rw [hn]; exact h2) (by rw [hn]; exact h8), TorusCore.ringChart,
    mul_comm (Complex.exp _) q, TorusCore.ringLift_rot]
  congr 1
  rw [mul_comm]; congr 2; push_cast; ring

/-- On the collar about hole I, `Θ Σ' Θ⁻¹` is the vertical shear by `-Δtw twCut/2π`. -/
theorem floorChart_sigmaPage_collarI {q : ℂ} (hq : q ∈ TorusCore.collarI) :
    TorusCore.floorChart (sigmaPage s q) =
      (((TorusCore.collarX ‖q - 1‖ : ℝ) : AddCircle (1 : ℝ)),
        TorusCore.angCls (q - 1) + ((-(Δtw s * twCut ‖q - 1‖) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) := by
  obtain ⟨h1, h2⟩ := hq
  have hq2 : ‖q‖ ≤ 2 := by have := norm_sub_norm_le q 1; rw [norm_one] at this; linarith
  have hfar : 1 / 4 ≤ ‖q - (-1)‖ := by
    have := norm_sub_norm_le (2 : ℂ) (1 - q)
    rw [show (2 : ℂ) - (1 - q) = q - (-1) by ring, norm_sub_rev 1 q] at this
    have h2' : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  rw [sigmaPage_of_le s q hq2, holeTwist_of_far (-1) _ hfar]
  have hn : ‖holeTwist 1 (Δtw s) q - 1‖ = ‖q - 1‖ := norm_holeTwist_sub 1 _ q
  rw [TorusCore.floorChart_collarI ⟨by rw [hn]; exact h1, by rw [hn]; exact h2⟩, TorusCore.collarIChart, hn]
  have hv : q - 1 ≠ 0 := by intro h; rw [h, norm_zero] at h1; norm_num at h1
  have e : holeTwist 1 (Δtw s) q - 1 = Complex.exp (((Δtw s * twCut ‖q - 1‖ : ℝ) : ℂ) * Complex.I) * (q - 1) := by
    unfold holeTwist; ring
  rw [e, angCls_rot _ hv]

/-- On the collar about hole III, `Θ Σ' Θ⁻¹` is the vertical shear by `+Δtw twCut/2π`. -/
theorem floorChart_sigmaPage_collarIII {q : ℂ} (hq : q ∈ TorusCore.collarIII) :
    TorusCore.floorChart (sigmaPage s q) =
      (((-TorusCore.collarX ‖q + 1‖ : ℝ) : AddCircle (1 : ℝ)),
        ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) - TorusCore.angCls (q + 1) +
          ((Δtw s * twCut ‖q + 1‖ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) := by
  obtain ⟨h1, h2⟩ := hq
  have hq2 : ‖q‖ ≤ 2 := by have := norm_sub_norm_le q (-1); rw [norm_neg, norm_one, sub_neg_eq_add] at this; linarith
  have hfar : 1 / 4 ≤ ‖holeTwist (-1) (Δtw s) q - 1‖ := by
    have hn : ‖holeTwist (-1) (Δtw s) q - (-1)‖ = ‖q + 1‖ := by rw [norm_holeTwist_sub, sub_neg_eq_add]
    have := norm_sub_norm_le (2 : ℂ) (holeTwist (-1) (Δtw s) q - (-1))
    rw [show (2 : ℂ) - (holeTwist (-1) (Δtw s) q - (-1)) = -(holeTwist (-1) (Δtw s) q - 1) by ring, norm_neg,
      hn] at this
    have h2' : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  rw [sigmaPage_of_le s q hq2, holeTwist_of_far 1 _ hfar]
  have hn : ‖holeTwist (-1) (Δtw s) q + 1‖ = ‖q + 1‖ := by
    have := norm_holeTwist_sub (-1) (Δtw s) q; rwa [sub_neg_eq_add, sub_neg_eq_add] at this
  rw [TorusCore.floorChart_collarIII ⟨by rw [hn]; exact h1, by rw [hn]; exact h2⟩, TorusCore.collarIIIChart, hn]
  have hv : q + 1 ≠ 0 := by intro h; rw [h, norm_zero] at h1; norm_num at h1
  have e : holeTwist (-1) (Δtw s) q + 1 =
      Complex.exp (((Δtw s * twCut ‖q + 1‖ : ℝ) : ℂ) * Complex.I) * (q + 1) := by
    unfold holeTwist; rw [sub_neg_eq_add]; ring
  rw [e, angCls_rot _ hv]
  refine Prod.ext rfl ?_
  have e3 : ((-(Δtw s * twCut ‖q + 1‖) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
      -((Δtw s * twCut ‖q + 1‖ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_neg]; congr 1; ring
  show ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) - (TorusCore.angCls (q + 1) +
      ((-(Δtw s * twCut ‖q + 1‖) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) = _
  rw [e3]
  abel_nf

end Poincare4D.ActualBoundaryPsi
