import RelativeNormalTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRelativeFiniteNormalRegularization
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid

def activeSet (beta : ℂ → ℝ) : Set ℂ := {z | beta z ≠ 0}
def dividedField (h0 : ℂ → ℂ) (beta : ℂ → ℝ) (z : ℂ) : ℂ :=
  (beta z)⁻¹ • h0 z

theorem dividedField_smoothOn (h0 : ℂ → ℂ) (beta : ℂ → ℝ)
    (hh : ContDiff ℝ ∞ h0) (hb : ContDiff ℝ ∞ beta) :
    ContDiffOn ℝ ∞ (dividedField h0 beta) (activeSet beta) := by
  exact (hb.contDiffOn.inv (fun _ hz => hz)).smul hh.contDiffOn

theorem activeSet_open (beta : ℂ → ℝ) (hb : ContDiff ℝ ∞ beta) :
    IsOpen (activeSet beta) :=
  isClosed_singleton.isOpen_compl.preimage hb.continuous

theorem perturbation_smooth (h0 : ℂ → ℂ) (beta : ℂ → ℝ)
    (hh : ContDiff ℝ ∞ h0) (hb : ContDiff ℝ ∞ beta) (v : ℂ) :
    ContDiff ℝ ∞ (fieldPerturbation h0 beta v) :=
  hh.sub (hb.smul contDiff_const)

/-- At an ACTUAL zero, the derivative of the literal perturbed field is beta
 times the derivative of the divided field; the derivative-of-beta term vanishes. -/
theorem derivative_at_actual_zero (h0 : ℂ → ℂ) (beta : ℂ → ℝ)
    (hh : ContDiff ℝ ∞ h0) (hb : ContDiff ℝ ∞ beta)
    (v z : ℂ) (hn : beta z ≠ 0) (hz : fieldPerturbation h0 beta v z = 0) :
    fderiv ℝ (fieldPerturbation h0 beta v) z =
      beta z • fderiv ℝ (dividedField h0 beta) z := by
  let F := dividedField h0 beta
  have hF : DifferentiableAt ℝ F z :=
    ((dividedField_smoothOn h0 beta hh hb).contDiffAt
      ((activeSet_open beta hb).mem_nhds hn)).differentiableAt (by simp)
  have hFz : F z = v := by
    have hbase : h0 z = beta z • v := sub_eq_zero.mp hz
    change (beta z)⁻¹ • h0 z = v
    rw [hbase,smul_smul,inv_mul_cancel₀ hn,one_smul]
  have heq : fieldPerturbation h0 beta v =ᶠ[𝓝 z]
      (fun x => beta x • (F x-v)) := by
    filter_upwards [(activeSet_open beta hb).mem_nhds hn] with x hx
    change h0 x-beta x • v=beta x • ((beta x)⁻¹ • h0 x-v)
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hx,one_smul]
  have hd := (hb.differentiable (by simp) z).hasFDerivAt.smul (hF.hasFDerivAt.sub_const v)
  have hfun : (beta • (fun x => F x-v)) = (fun x => beta x • (F x-v)) := by
    funext x
    rfl
  rw [hfun] at hd
  have hd' : HasFDerivAt (fun x => beta x • (F x-v))
      (beta z • fderiv ℝ F z) z := by
    simpa only [hFz,sub_self,ContinuousLinearMap.smulRight_zero,add_zero] using hd
  exact heq.fderiv_eq.trans hd'.fderiv

/-- The actual small regular value is selected on the OPEN active domain only.
 No false global smoothness of division at beta=0 is used. -/
theorem exists_small_regular_parameter (h0 : ℂ → ℂ) (beta : ℂ → ℝ)
    (hh : ContDiff ℝ ∞ h0) (hb : ContDiff ℝ ∞ beta)
    (K : Set ℂ) (hprotected : ∀ z ∈ K, beta z=0 → h0 z≠0)
    (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃ v : ℂ, ‖v‖<epsilon ∧
      ∀ z∈K, fieldPerturbation h0 beta v z=0 →
        Surjective (fderiv ℝ (fieldPerturbation h0 beta v) z) := by
  let a := (Diffeomorph.refl 𝓘(ℝ,ℂ) ℂ ∞).toPartialDiffeomorph
  obtain ⟨v,hv,hreg⟩ :=
    DifferentialGeometry.Manifold.exists_norm_lt_regular_value_on_partialDiffeomorph
      a (dividedField_smoothOn h0 beta hh hb).contMDiffOn (activeSet_open beta hb) hepsilon
  refine ⟨v,hv,?_⟩
  intro z hzK hz
  have hn : beta z≠0 := by
    intro hzero
    exact hprotected z hzK hzero (by simpa only [fieldPerturbation,hzero,zero_smul,sub_zero] using hz)
  have hFz : dividedField h0 beta z=v := by
    have hbase : h0 z=beta z • v := sub_eq_zero.mp hz
    change (beta z)⁻¹ • h0 z=v
    rw [hbase,smul_smul,inv_mul_cancel₀ hn,one_smul]
  have hsurj : Surjective (fderiv ℝ (dividedField h0 beta) z) := by
    have h := hreg z ⟨hn,mem_univ z⟩ hFz
    rw [mfderiv_eq_fderiv] at h
    exact h
  rw [derivative_at_actual_zero h0 beta hh hb v z hn hz]
  intro y
  obtain ⟨x,hx⟩ := hsurj ((beta z)⁻¹ • y)
  refine ⟨x,?_⟩
  change beta z • (fderiv ℝ (dividedField h0 beta) z x)=y
  rw [hx,smul_smul,mul_inv_cancel₀ hn,one_smul]

end Poincare4D.ActualRelativeFiniteNormalRegularization
#print axioms Poincare4D.ActualRelativeFiniteNormalRegularization.exists_small_regular_parameter
