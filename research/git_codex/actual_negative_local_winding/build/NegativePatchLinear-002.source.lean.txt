import NegativePatchTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualNegativeLocalWinding
open ActualIntegerFramingObstruction ActualFramingCoordinateNaturality
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch

def planeDerivativeEquiv (τ : ℝ) (hp : 0<deriv flatTime τ) : Plane ≃L[ℝ] Plane :=
  (LinearEquiv.ofBijective (zeroDerivative τ).toLinearMap (by
    constructor
    · intro p q he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      simp [zeroDerivative] at h1 h2
      have hn : 2*Real.pi*deriv flatTime τ≠0 := ne_of_gt (by positivity)
      have ha : p.1=q.1 := h1.resolve_right hp.ne'
      apply Prod.ext ha
      rw [ha] at h2
      linarith
    · rintro ⟨a,b⟩
      refine ⟨(a/(2*Real.pi*deriv flatTime τ),-b/2-a/4),?_⟩
      ext <;> simp [zeroDerivative] <;> field_simp <;> ring)).toContinuousLinearEquiv

def complexDerivativeEquiv (τ : ℝ) (hp : 0<deriv flatTime τ) : ℂ≃L[ℝ]ℂ :=
  (Complex.equivRealProdCLM.trans (planeDerivativeEquiv τ hp)).trans Complex.equivRealProdCLM.symm

theorem complexDerivative_apply (τ : ℝ) (hp : 0<deriv flatTime τ) (z : ℂ) :
    complexDerivativeEquiv τ hp z=complexify
      (2*Real.pi*deriv flatTime τ*z.re,-Real.pi*deriv flatTime τ*z.re-2*z.im) := by
  rfl

theorem complexDerivative_det (τ : ℝ) (hp : 0<deriv flatTime τ) :
    LinearMap.det (complexDerivativeEquiv τ hp : ℂ→ₗ[ℝ]ℂ)= -4*Real.pi*deriv flatTime τ := by
  rw [real_det_formula,complexDerivative_apply,complexDerivative_apply]
  simp [complexify,Complex.equivRealProdCLM_symm_apply]
  ring

theorem center_coordinates (τ : ℝ) : Complex.equivRealProdCLM (center τ)=(τ,1/4) := by
  change ((center τ).re,(center τ).im)=(τ,1/4)
  ext <;> simp [center]

theorem patch_hasFDerivAt {τ : ℝ} (ht : flatTime τ=1/4) (hp : 0<deriv flatTime τ) :
    HasFDerivAt patchSection (complexDerivativeEquiv τ hp : ℂ→L[ℝ]ℂ) (center τ) := by
  have hs := (local_hasFDerivAt ht).congr_of_eventuallyEq (local_section_eq ht)
  rw [←center_coordinates τ] at hs
  have hc := hs.comp (center τ) Complex.equivRealProdCLM.hasFDerivAt
  have hout := Complex.equivRealProdCLM.symm.hasFDerivAt.comp (center τ) hc
  convert hout using 1 <;> rfl

theorem patch_center_zero {τ : ℝ} (ht : flatTime τ=1/4) : patchSection (center τ)=0 := by
  change complexify (sectionReading (Complex.equivRealProdCLM (center τ)))=0
  rw [center_coordinates,section_zero ht]
  exact map_zero Complex.equivRealProdCLM.symm

theorem parameter_coordinates (τ r : ℝ) (z : Circle) :
    Complex.equivRealProdCLM (center τ+(r:ℂ)*(z:ℂ))=smallParameter τ r z := by
  change ((center τ+(r:ℂ)*(z:ℂ)).re,(center τ+(r:ℂ)*(z:ℂ)).im)=smallParameter τ r z
  ext <;> simp [center,smallParameter]

end Poincare4D.ActualNegativeLocalWinding
