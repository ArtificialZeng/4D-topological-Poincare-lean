import TwistedLowerTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTwistedPrescribedLowerSection
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom

theorem vector_mfderiv {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : U→V) (q : U) :
    mfderiv 𝓘(ℝ,U) 𝓘(ℝ,V) f q=fderiv ℝ f q := by
  rw [mfderiv_eq_fderiv]
  rfl

def scaleEquiv (ε : ℝ) (hε : ε≠0) : ActualBoundaryTwistStrip.Four≃L[ℝ]ActualBoundaryTwistStrip.Four :=
  (LinearEquiv.ofBijective (ε • ContinuousLinearMap.id ℝ ActualBoundaryTwistStrip.Four).toLinearMap (by
    constructor
    · intro v w h
      have he := congrArg (fun x : ActualBoundaryTwistStrip.Four=>ε⁻¹ • x) h
      simpa [smul_smul,hε] using he
    · intro v
      refine ⟨ε⁻¹ • v,?_⟩
      simp [smul_smul,hε])).toContinuousLinearEquiv

theorem affine_formula (ε τ : ℝ) (x : ActualBoundaryTwistStrip.Four) :
    affine ε τ x=![1/2-ε*τ,0,0,0]+ε • x := by
  ext i; fin_cases i <;> simp [affine,smul_eq_mul] <;> ring
@[fun_prop] theorem affine_smooth (ε τ : ℝ) : ContDiff ℝ ∞ (affine ε τ) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [affine] <;> fun_prop

theorem affine_hasFDerivAt (ε τ : ℝ) (x : ActualBoundaryTwistStrip.Four) :
    HasFDerivAt (affine ε τ) (ε • ContinuousLinearMap.id ℝ ActualBoundaryTwistStrip.Four) x := by
  have hi : HasFDerivAt (id : ActualBoundaryTwistStrip.Four→ActualBoundaryTwistStrip.Four)
      (ContinuousLinearMap.id ℝ ActualBoundaryTwistStrip.Four) x := hasFDerivAt_id x
  have h := (hi.const_smul ε).const_add (![1/2-ε*τ,0,0,0] : ActualBoundaryTwistStrip.Four)
  convert h using 1
  funext y
  exact affine_formula ε τ y

theorem affine_fderiv (ε τ : ℝ) (x : ActualBoundaryTwistStrip.Four) :
    fderiv ℝ (affine ε τ) x=ε • ContinuousLinearMap.id ℝ ActualBoundaryTwistStrip.Four :=
  (affine_hasFDerivAt ε τ x).fderiv

@[fun_prop] theorem model_smooth (σ : Bool) : ContDiff ℝ ∞ (modelPatch σ) := by
  cases σ
  · exact patch_smooth
  · exact ActualPositiveBoundaryTwist.positive_smooth

theorem model_derivative_injective (σ : Bool) (q : ActualBoundaryTwistStrip.Plane) : Injective (fderiv ℝ (modelPatch σ) q) := by
  cases σ
  · exact patch_derivative_injective q
  · change Injective (fderiv ℝ ActualPositiveBoundaryTwist.Fplus q)
    rw [ActualPositiveBoundaryTwist.positive_fderiv]
    exact ActualPositiveBoundaryTwist.T_injective.comp (patch_derivative_injective q)

theorem model_bottom (σ : Bool) (u : ℝ) : modelPatch σ (u,0)=![u,0,0,0] := by
  cases σ
  · exact patch_bottom u
  · change ActualPositiveBoundaryTwist.T (completePatch (u,0))=_
    rw [patch_bottom]
    ext i; fin_cases i <;> simp

theorem affine_model_bottom (σ : Bool) (ε τ u : ℝ) :
    affine ε τ (modelPatch σ (u,0))=![1/2+ε*(u-τ),0,0,0] := by
  rw [model_bottom]
  ext i; fin_cases i <;> simp [affine]
end Poincare4D.ActualTwistedPrescribedLowerSection
