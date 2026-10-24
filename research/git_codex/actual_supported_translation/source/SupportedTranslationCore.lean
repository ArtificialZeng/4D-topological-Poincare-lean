import SupportedTranslationRaw
noncomputable section
set_option autoImplicit false
universe u
namespace Poincare4D.ActualSupportedTranslation
open Set Metric Function
open scoped ContDiff NNReal
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

omit [FiniteDimensional ℝ V] [Nontrivial V] in
/-- The actual perturbation is small relative to the identity linear map. -/
theorem push_approximates {ρ : V → ℝ} {L : ℝ≥0} (hL : LipschitzWith L ρ) (v : V) :
    ApproximatesLinearOn (push ρ v) (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V)
      univ (L * ‖v‖₊) := by
  intro x _ y _
  have heq : push ρ v x - push ρ v y - (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) (x-y) =
      (ρ x - ρ y) • v := by
    simp only [push,ContinuousLinearEquiv.coe_refl,ContinuousLinearMap.id_apply,sub_smul]
    abel
  rw [heq,norm_smul]
  calc
    ‖ρ x - ρ y‖ * ‖v‖ ≤ ((L : ℝ) * ‖x-y‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using hL.dist_le_mul x y) (norm_nonneg v)
    _ = (↑(L * ‖v‖₊) : ℝ) * ‖x-y‖ := by simp only [NNReal.coe_mul,coe_nnnorm]; ring

/-- Explicit threshold from the cutoff's proved global Lipschitz constant. -/
theorem exists_supported_translation {ρ : V → ℝ} {K W : Set V} (hρ : Cutoff ρ K W) :
    ∃ η : ℝ, 0 < η ∧ ∀ v : V, ‖v‖ < η → ∃ h : V ≃ₜ V, Move ρ K W v h := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hρ.2.1 hρ.1 (by simp)
  have hpos : 0 < (L : ℝ) + 1 := by positivity
  refine ⟨1 / ((L : ℝ) + 1), by positivity, ?_⟩
  intro v hv
  have hprod : (L : ℝ) * ‖v‖ < 1 := by
    have hh := (lt_div_iff₀ hpos).mp hv
    nlinarith [norm_nonneg v]
  have hc : L * ‖v‖₊ < 1 := by exact_mod_cast hprod
  have hc' : L * ‖v‖₊ < ‖((ContinuousLinearEquiv.refl ℝ V).symm : V →L[ℝ] V)‖₊⁻¹ := by
    simpa using hc
  let h : V ≃ₜ V := (push_approximates hL v).toHomeomorph (push ρ v) (Or.inr hc')
  have hformula (x : V) : h x = push ρ v x := rfl
  have hdist (x : V) : dist (h x) x ≤ ‖v‖ := by
    rw [hformula,dist_eq_norm]
    simp only [push,add_sub_cancel_left,norm_smul]
    have hh : ‖ρ x‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (hρ.2.2.1 x).1]
      exact (hρ.2.2.1 x).2
    simpa using mul_le_mul_of_nonneg_right hh (norm_nonneg v)
  refine ⟨h,hformula,?_,?_,?_,?_,hdist,?_⟩
  · change ContDiff ℝ ∞ (push ρ v)
    exact contDiff_id.add (hρ.1.smul contDiff_const)
  · intro x hx
    rw [hformula,push,hρ.2.2.2.1 hx,one_smul]
  · intro x hx
    have hz : ρ x = 0 := by
      by_contra hn
      exact hx (hρ.2.2.2.2 (subset_closure hn))
    simp [hformula,push,hz]
  · simpa only [hformula,push,add_sub_cancel_left,Pi.smul_def'] using
      (hρ.2.1.smul_right (f' := fun _ : V => v))
  · intro x
    have hh := hdist (h.symm x)
    rwa [h.apply_symm_apply,dist_comm] at hh

/-- An actual four-dimensional cutoff, with a smaller outer radius so its
closed support lies STRICTLY inside the requested support ball. -/
theorem exists_ball_cutoff (c : E4) (r R : ℝ) (hr : 0 < r) (hR : r < R) :
    ∃ ρ : E4 → ℝ, Cutoff ρ (closedBall c r) (ball c R) := by
  let b : ContDiffBump c := ⟨r,(r+R)/2,hr,by linarith⟩
  refine ⟨b,b.contDiff,b.hasCompactSupport,fun _ => ⟨b.nonneg,b.le_one⟩,?_,?_⟩
  · intro x hx
    exact b.one_of_mem_closedBall hx
  · rw [b.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [b]; linarith)

theorem supportedTranslationTarget_holds : supportedTranslationTarget.{u} := by
  refine ⟨fun _ _ _ _ _ _ _ _ hρ => exists_supported_translation hρ,?_⟩
  intro c r R hr hR
  obtain ⟨ρ,hρ⟩ := exists_ball_cutoff c r R hr hR
  exact ⟨ρ,hρ,exists_supported_translation hρ⟩

end Poincare4D.ActualSupportedTranslation
