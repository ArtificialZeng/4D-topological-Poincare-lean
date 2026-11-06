import NativeWhitneyTwistNormalFrameTarget
import RealLinearNormalForm

noncomputable section
set_option autoImplicit false
open Set Function Bundle Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistNormalFrame
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualWholeWhitneyBoundarySection (complexLens frontierBase)
open ActualNormalQuotientBundle (NormalTotal NormalFiber normalFiberBundle)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualIntegerFramingObstruction (diskTrivialization diskTrivialization_baseSet
  diskTrivialization_linear diskCharts diskForward diskForward_continuous diskInverse diskInverse_continuous)
open ActualFramingCoordinateNaturality (real_det_formula)

theorem continuousWhitneyNormalFrameTarget_holds : continuousWhitneyNormalFrameTarget := by
  intro X _ _ _ _ d hd B w hw hne
  let _ := normalFiberBundle hd complexLens (diskCharts B)
  let τ₀ := diskTrivialization B
  have hτ₀ : τ₀.baseSet = univ := diskTrivialization_baseSet B
  let _ : τ₀.IsLinear ℝ := diskTrivialization_linear B
  have hBase (z : complexLens) : z ∈ τ₀.baseSet := by rw [hτ₀]; trivial
  let C (z : complexLens) : DiskNormalQuotient d z ≃L[ℝ] ℂ :=
    τ₀.continuousLinearEquivAt ℝ z (hBase z)
  let c := prescribedDiskCoordinate B w
  have hc : Continuous c :=
    ((diskForward_continuous B).comp hw).snd
  have hcRead (z : complexLens) : c z = C z (w z) := rfl
  have hNZ (z : complexLens) : c z ≠ 0 := by
    intro hz
    exact hne z ((C z).injective ((hcRead z).symm.trans (hz.trans (map_zero (C z)).symm)))
  let M (z : complexLens) : ℂ ≃L[ℝ] ℂ :=
    ((Units.mk0 (c z) (hNZ z)).mulLeftLinearEquiv ℝ ℂ).toContinuousLinearEquiv
  have hMul (z : complexLens) (u : ℂ) : M z u = c z * u := rfl
  have hDiv (z : complexLens) (u : ℂ) : (M z).symm u = u / c z := by
    change (c z)⁻¹ * u = u / c z
    rw [div_eq_mul_inv,mul_comm]
  let F (z : complexLens) : ℂ ≃L[ℝ] DiskNormalQuotient d z :=
    (M z).trans (C z).symm
  let H₀ : NormalTotal d complexLens ≃ₜ complexLens × ℂ :=
    τ₀.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv
      (by rw [τ₀.source_eq,hτ₀]; simp) (by rw [τ₀.target_eq,hτ₀]; simp)
  let Hmul : (complexLens × ℂ) ≃ₜ (complexLens × ℂ) :=
    { toFun := fun p => (p.1,c p.1 * p.2)
      invFun := fun p => (p.1,p.2 / c p.1)
      left_inv := by
        intro p
        change (p.1,(c p.1 * p.2) / c p.1) = (p.1,p.2)
        rw [mul_div_cancel_left₀ p.2 (hNZ p.1)]
      right_inv := by
        intro p
        change (p.1,c p.1 * (p.2 / c p.1)) = (p.1,p.2)
        rw [mul_comm (c p.1),div_mul_cancel₀ _ (hNZ p.1)]
      continuous_toFun := continuous_fst.prodMk ((hc.comp continuous_fst).mul continuous_snd)
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.div (hc.comp continuous_fst) (fun p => hNZ p.1)) }
  let H := H₀.trans Hmul.symm
  let τ : Trivialization ℂ (π ℂ (NormalFiber d complexLens)) :=
    { toOpenPartialHomeomorph := H.toOpenPartialHomeomorph
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := by simp
      target_eq := by simp
      proj_toFun := fun _ _ => rfl }
  have hOldInv (z : complexLens) (u : ℂ) :
      diskInverse B (z,u) = (⟨z,(C z).symm u⟩ : NormalTotal d complexLens) :=
    (τ₀.mk_symm (hBase z) u).symm
  have hInverse (z : complexLens) (u : ℂ) :
      τ.toOpenPartialHomeomorph.symm (z,u) = (⟨z,F z u⟩ : NormalTotal d complexLens) := by
    change diskInverse B (z,c z * u) = _
    rw [← hMul z u]
    exact hOldInv z (M z u)
  have hContinuousInv : Continuous (fun p : complexLens × ℂ =>
      (⟨p.1,F p.1 p.2⟩ : NormalTotal d complexLens)) :=
    H.symm.continuous.congr (fun p => hInverse p.1 p.2)
  have hLinear : τ.IsLinear ℝ := by
    constructor
    intro z _
    let L := (C z).trans (M z).symm
    have hLinearMap := L.toLinearMap.isLinear
    convert hLinearMap using 1
    funext v
    change (C z v) / c z = (M z).symm (C z v)
    exact (hDiv z (C z v)).symm
  have hRead (z : complexLens) (u : ℂ) : (diskTrivialization B ⟨z,F z u⟩).2 = M z u :=
    (C z).apply_symm_apply (M z u)
  have hDet (z : complexLens) : LinearMap.det (M z : ℂ →ₗ[ℝ] ℂ) = Complex.normSq (c z) := by
    rw [real_det_formula,hMul,hMul]
    simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  have hPositive (z : complexLens) : 0 < LinearMap.det (M z : ℂ →ₗ[ℝ] ℂ) := by
    rw [hDet]
    exact Complex.normSq_pos.mpr (hNZ z)
  have hFirst (z : complexLens) : F z 1 = w z := by
    apply (C z).injective
    calc
      C z (F z 1) = M z 1 := hRead z 1
      _ = c z := (hMul z 1).trans (mul_one _)
      _ = C z (w z) := hcRead z
  exact ⟨{
    trivialization := τ
    whole_base := rfl
    fiber_linear := hLinear
    fiber := F
    complexChange := M
    forward_exact := fun _ => rfl
    inverse_exact := hInverse
    forward_continuous := H.continuous
    inverse_continuous := hContinuousInv
    change_read := hRead
    change_mul := hMul
    change_det := hDet
    change_positive := hPositive
    first_exact := hFirst
    second_read := fun z => (hRead z Complex.I).trans (hMul z Complex.I) }⟩

theorem nativeWhitneyTwistNormalFrameTarget_holds : nativeWhitneyTwistNormalFrameTarget := by
  intro X ι _ _ _ _ S g R E i j D C d
  obtain ⟨F⟩ := continuousWhitneyNormalFrameTarget_holds X d C.twist.smooth C.coordinates
    C.extension C.extension_continuous C.extension_nonzero
  refine ⟨F,fun p => ?_⟩
  rw [F.first_exact]
  exact C.extension_frontier p

end Poincare4D.ActualNativeWhitneyTwistNormalFrame
#print axioms Poincare4D.ActualNativeWhitneyTwistNormalFrame.continuousWhitneyNormalFrameTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyTwistNormalFrame.nativeWhitneyTwistNormalFrameTarget_holds
