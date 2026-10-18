import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# DS-011 (proposed): the trumpet chart, model layer (definitions)

The trumpet domain is the open cone `Umodel r = {p | -2 < p.1 ∧ ‖p.2‖ < 2 r p.1}`.  The forward chart
sends it into `ℝ × ball 0 1` (axis `s ↦ log (s+2)`, transverse scaled by `(2 r s)⁻¹`); composing with
`ℝ × ball ≃ ℝ × E3` (the unit-ball homeomorphism) gives the chart into the model.  The chart
definitions and their membership lemmas are compiled here; the round-trip proofs are the immediate
next obligation (they were not committed while still failing).
-/

open Set Metric

noncomputable section

namespace DSTubeModel

abbrev E3 := EuclideanSpace ℝ (Fin 3)

abbrev Model := ℝ × E3

def Umodel (r : ℝ → ℝ) : Set Model := {p | -2 < p.1 ∧ ‖p.2‖ < 2 * r p.1}
theorem mem_Umodel {r : ℝ → ℝ} {p : Model} : p ∈ Umodel r ↔ -2 < p.1 ∧ ‖p.2‖ < 2 * r p.1 := Iff.rfl
variable {r : ℝ → ℝ}

/-- The normalised transverse point lies in the unit ball. -/
theorem normalized_mem_ball (hpos : ∀ s > -2, 0 < r s) (p : Umodel r) :
    ((2 * r p.1.1)⁻¹ • p.1.2 : E3) ∈ ball (0 : E3) 1 := by
  have hs : -2 < p.1.1 := (mem_Umodel.mp p.2).1
  have hpos' : 0 < r p.1.1 := hpos _ hs
  have h2 : 0 < 2 * r p.1.1 := by positivity
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2]
  have hlt : ‖p.1.2‖ < 2 * r p.1.1 := (mem_Umodel.mp p.2).2
  rw [← div_eq_inv_mul, div_lt_one h2]
  exact hlt

noncomputable def trumpetForward (hpos : ∀ s > -2, 0 < r s) (p : Umodel r) : ℝ × ↥(ball (0 : E3) 1) :=
  (Real.log (p.1.1 + 2), ⟨(2 * r p.1.1)⁻¹ • p.1.2, normalized_mem_ball hpos p⟩)

noncomputable def trumpetInverse (hpos : ∀ s > -2, 0 < r s) (q : ℝ × ↥(ball (0 : E3) 1)) : Umodel r :=
  ⟨(Real.exp q.1 - 2, (2 * r (Real.exp q.1 - 2)) • (q.2 : E3)), by
    have hs : -2 < Real.exp q.1 - 2 := by
      have := Real.exp_pos q.1
      linarith
    refine ⟨hs, ?_⟩
    have hpos' : 0 < r (Real.exp q.1 - 2) := hpos _ hs
    have h2 : 0 < 2 * r (Real.exp q.1 - 2) := by positivity
    have hu : ‖(q.2 : E3)‖ < 1 := mem_ball_zero_iff.mp q.2.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2]
    nlinarith⟩



theorem trumpet_left_inv (hpos : ∀ s > -2, 0 < r s) :
    Function.LeftInverse (trumpetInverse (r := r) hpos) (trumpetForward (r := r) hpos) := by
  intro p
  apply Subtype.ext
  obtain ⟨⟨s, x⟩, hm⟩ := p
  have hsm : -2 < s := (mem_Umodel.mp hm).1
  have hxm : ‖x‖ < 2 * r s := (mem_Umodel.mp hm).2
  have hs2 : 0 < s + 2 := by linarith
  have h2 : 0 < 2 * r s := by
    have := hpos s hsm
    positivity
  have hu : ((2 * r s)⁻¹ • x : E3) ∈ ball (0 : E3) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2]
    rw [← div_eq_inv_mul, div_lt_one h2]
    exact hxm
  apply Prod.ext
  · simp only [trumpetForward, trumpetInverse]
    rw [Real.exp_log hs2]
    ring
  · simp only [trumpetForward, trumpetInverse]
    rw [Real.exp_log hs2, add_sub_cancel_right]
    show (2 * r s) • ((2 * r s)⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt h2), one_smul]

theorem trumpet_right_inv (hpos : ∀ s > -2, 0 < r s) :
    Function.RightInverse (trumpetInverse (r := r) hpos) (trumpetForward (r := r) hpos) := by
  intro q
  obtain ⟨t, w⟩ := q
  apply Prod.ext
  · simp only [trumpetForward, trumpetInverse]
    calc Real.log (Real.exp t - 2 + 2) = Real.log (Real.exp t) := by
          congr 1
          ring
      _ = t := Real.log_exp t
  · simp only [trumpetForward, trumpetInverse]
    apply Subtype.ext
    have hs : -2 < Real.exp t - 2 := by
      have := Real.exp_pos t
      linarith
    have h2 : 0 < 2 * r (Real.exp t - 2) := by
      have := hpos _ hs
      positivity
    show ((2 * r (Real.exp t - 2))⁻¹ • ((2 * r (Real.exp t - 2)) • (w : E3))) = (w : E3)
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt h2), one_smul]


theorem continuous_trumpetForward (hr : ContinuousOn r (Set.Ioi (-2)))
    (hpos : ∀ s > -2, 0 < r s) : Continuous (trumpetForward (r := r) hpos) := by
  have haxis : Continuous fun p : Umodel r => p.1.1 + 2 :=
    (continuous_fst.comp continuous_subtype_val).add continuous_const
  have hposarg : ∀ p : Umodel r, p.1.1 + 2 ∈ ({0}ᶜ : Set ℝ) := by
    intro p
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    have := (mem_Umodel.mp p.2).1
    linarith
  have hlog : Continuous fun p : Umodel r => Real.log (p.1.1 + 2) :=
    Real.continuousOn_log.comp_continuous haxis hposarg
  have hr' : Continuous fun p : Umodel r => r p.1.1 :=
    hr.comp_continuous (continuous_fst.comp continuous_subtype_val)
      (fun p => (mem_Umodel.mp p.2).1)
  have hscalar : Continuous fun p : Umodel r => (2 * r p.1.1)⁻¹ := by
    refine Continuous.inv₀ (continuous_const.mul hr') ?_
    intro p
    have := hpos p.1.1 (mem_Umodel.mp p.2).1
    positivity
  have htrans : Continuous fun p : Umodel r => (2 * r p.1.1)⁻¹ • p.1.2 :=
    hscalar.smul (continuous_snd.comp continuous_subtype_val)
  have hball : Continuous fun p : Umodel r =>
      (⟨(2 * r p.1.1)⁻¹ • p.1.2, normalized_mem_ball hpos p⟩ : ↥(ball (0 : E3) 1)) :=
    Continuous.subtype_mk htrans (fun p => normalized_mem_ball hpos p)
  exact hlog.prodMk hball

theorem continuous_trumpetInverse (hr : ContinuousOn r (Set.Ioi (-2)))
    (hpos : ∀ s > -2, 0 < r s) : Continuous (trumpetInverse (r := r) hpos) := by
  have hexp : Continuous fun q : ℝ × ↥(ball (0 : E3) 1) => Real.exp q.1 - 2 :=
    (Real.continuous_exp.comp continuous_fst).sub continuous_const
  have harg : ∀ q : ℝ × ↥(ball (0 : E3) 1), Real.exp q.1 - 2 ∈ Set.Ioi (-2 : ℝ) := by
    intro q
    simp only [Set.mem_Ioi]
    have := Real.exp_pos q.1
    linarith
  have hr' : Continuous fun q : ℝ × ↥(ball (0 : E3) 1) => r (Real.exp q.1 - 2) :=
    hr.comp_continuous hexp harg
  have hscalar : Continuous fun q : ℝ × ↥(ball (0 : E3) 1) => 2 * r (Real.exp q.1 - 2) :=
    continuous_const.mul hr'
  have hq2 : Continuous fun q : ℝ × ↥(ball (0 : E3) 1) => (q.2 : E3) :=
    continuous_subtype_val.comp continuous_snd
  have htrans : Continuous fun q : ℝ × ↥(ball (0 : E3) 1) =>
      (2 * r (Real.exp q.1 - 2)) • (q.2 : E3) :=
    hscalar.smul hq2
  have hpair : Continuous fun q : ℝ × ↥(ball (0 : E3) 1) =>
      (Real.exp q.1 - 2, (2 * r (Real.exp q.1 - 2)) • (q.2 : E3)) :=
    hexp.prodMk htrans
  exact Continuous.subtype_mk hpair (fun q => (trumpetInverse (r := r) hpos q).2)

/-- The trumpet chart into `ℝ × ball 0 1`. -/
noncomputable def trumpet (hr : ContinuousOn r (Set.Ioi (-2)))
    (hpos : ∀ s > -2, 0 < r s) : Umodel r ≃ₜ ℝ × ↥(ball (0 : E3) 1) where
  toEquiv :=
    { toFun := trumpetForward hpos
      invFun := trumpetInverse hpos
      left_inv := trumpet_left_inv hpos
      right_inv := trumpet_right_inv hpos }
  continuous_toFun := continuous_trumpetForward hr hpos
  continuous_invFun := continuous_trumpetInverse hr hpos

/-- The trumpet chart into the model. -/
noncomputable def trumpetModel (hr : ContinuousOn r (Set.Ioi (-2)))
    (hpos : ∀ s > -2, 0 < r s) : Umodel r ≃ₜ Model :=
  (trumpet (r := r) hr hpos).trans
    (Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.unitBall (E := E3))).symm

end DSTubeModel
