import RetainedPhaseTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundedRetainedTorus
open Set Function
open scoped Manifold ContDiff
open DifferentialGeometry.Topology
open ActualIncomingJointCollar
open ManifoldRelativeImmersion (IPlane)
local instance : Fact (Module.finrank ℝ ℂ=1+1) := ⟨by simp⟩

/-- Smoothness takes place in the actual one-dimensional circle manifold. -/
theorem circleClock_smooth (β:Circle) {θ:ℝ→ℝ} (hθ:ContDiff ℝ ∞ θ) :
    ContMDiff 𝓘(ℝ,ℝ) circleModel ∞ (circleClock β θ) := by
  exact contMDiff_const.mul (contMDiff_circleExp.comp hθ.contMDiff)

/-- Its real ambient derivative is nonzero; no inverse angle chart is assumed. -/
theorem circleClock_ambient_rank (β:Circle) {θ:ℝ→ℝ} (hθ:ContDiff ℝ ∞ θ)
    (h:ℝ) (hh:deriv θ h≠0) :
    Injective (fderiv ℝ (fun t:ℝ=>(circleClock β θ t:ℂ)) h) := by
  have hdθ:HasDerivAt θ (deriv θ h) h:=
    hθ.contDiffAt.differentiableAt (by simp) |>.hasDerivAt
  have hd:=((hdθ.ofReal_comp.mul_const Complex.I).cexp).const_mul (β:ℂ)
  let κ:ℂ:=(β:ℂ)*(phase (θ h)*((deriv θ h:ℝ):ℂ)*Complex.I)
  have hk:κ≠0 := by
    dsimp [κ,phase]
    exact mul_ne_zero β.coe_ne_zero (mul_ne_zero (mul_ne_zero
      (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hh)) Complex.I_ne_zero)
  have hdf:HasDerivAt (fun t:ℝ=>(circleClock β θ t:ℂ)) κ h := by
    simpa [circleClock,Circle.coe_exp,κ,phase,mul_assoc] using hd
  rw [hdf.hasFDerivAt.fderiv]
  intro a b hab
  have hd:(a-b) • κ=0 := by simpa [sub_smul] using sub_eq_zero.mpr hab
  exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_right hk)

/-- The actual circle tangent derivative is injective, by the native chain rule
through its genuine complex inclusion. -/
theorem circleClock_rank (β:Circle) {θ:ℝ→ℝ} (hθ:ContDiff ℝ ∞ θ)
    (h:ℝ) (hh:deriv θ h≠0) :
    Injective (mfderiv 𝓘(ℝ,ℝ) circleModel (circleClock β θ) h) := by
  have hg:ContMDiff circleModel IPlane ∞ (fun u:Circle=>(u:ℂ)):=contMDiff_coe_sphere
  have hf:=circleClock_smooth β hθ
  have hchain:=mfderiv_comp h (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have ha:Injective (mfderiv 𝓘(ℝ,ℝ) IPlane (fun t:ℝ=>(circleClock β θ t:ℂ)) h) := by
    rw [mfderiv_eq_fderiv]
    exact ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (circleClock β θ h:ℂ)).symm.injective.comp
      (circleClock_ambient_rank β hθ h hh)).comp
        (NormedSpace.fromTangentSpace (𝕜:=ℝ) h).injective
  intro x y hxy
  apply ha
  change mfderiv 𝓘(ℝ,ℝ) IPlane ((fun u:Circle=>(u:ℂ)) ∘ circleClock β θ) h x =
    mfderiv 𝓘(ℝ,ℝ) IPlane ((fun u:Circle=>(u:ℂ)) ∘ circleClock β θ) h y
  rw [hchain]
  simp only [ContinuousLinearMap.comp_apply]
  exact congrArg (mfderiv circleModel IPlane (fun u:Circle=>(u:ℂ)) (circleClock β θ h)) hxy

/-- The circle-valued clock has a real native smooth local inverse. Standard
source and circle models alone are boundaryless; the physical ieSet is untouched. -/
theorem circleClock_local_diffeomorph (β:Circle) {θ:ℝ→ℝ} (hθ:ContDiff ℝ ∞ θ)
    (h:ℝ) (hh:deriv θ h≠0) :
    IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) circleModel ∞ (circleClock β θ) h := by
  let D:=mfderiv 𝓘(ℝ,ℝ) circleModel (circleClock β θ) h
  have hdim:Module.finrank ℝ (TangentSpace 𝓘(ℝ,ℝ) h)=
      Module.finrank ℝ (TangentSpace circleModel (circleClock β θ h)) := by
    change Module.finrank ℝ ℝ=Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))
    simp
  let A:=(D.toLinearMap.linearEquivOfInjective (circleClock_rank β hθ h hh) hdim).toContinuousLinearEquiv
  have hinv:D.IsInvertible:=⟨A,rfl⟩
  exact isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    isOpen_univ (mem_univ h) (circleClock_smooth β hθ).contMDiffOn hinv

theorem nativeCircleClockTarget_holds : nativeCircleClockTarget := by
  intro β θ hθ
  exact ⟨circleClock_smooth β hθ,fun h hh=>
    ⟨circleClock_rank β hθ h hh,circleClock_local_diffeomorph β hθ h hh⟩⟩
end Poincare4D.ActualRoundedRetainedTorus
