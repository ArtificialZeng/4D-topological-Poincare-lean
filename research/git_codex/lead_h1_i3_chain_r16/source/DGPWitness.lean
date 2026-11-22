import DGPBasic
import I5XBoundaryWitnessModel

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I5X I3StrictLower
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def middle : unitInterval := ⟨1/2,by norm_num,by norm_num⟩

private def footprint : ℂ →L[ℝ] Euclidean4 :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 1 1)

private theorem footprint_re (z : ℂ) : witnessCoord 0 (footprint z) = z.re := by
  simp [footprint,witnessCoord,ContinuousLinearMap.smulRight_apply,PiLp.single_apply]

private theorem footprint_im (z : ℂ) : witnessCoord 1 (footprint z) = z.im := by
  simp [footprint,witnessCoord,ContinuousLinearMap.smulRight_apply,PiLp.single_apply]

private theorem footprint_injective : Injective footprint := by
  intro a b he
  apply Complex.ext
  · simpa only [footprint_re] using congrArg (witnessCoord 0) he
  · simpa only [footprint_im] using congrArg (witnessCoord 1) he

private def modelRead (z : ℂ) : W witnessU := witnessPoint (footprint z,middle)

private theorem modelRead_smooth : ContMDiff 𝓘(ℝ,ℂ) nativeModel ∞ modelRead :=
  witnessPoint_smooth.comp (footprint.contDiff.contMDiff.prodMk contMDiff_const)

private theorem modelRead_injective : Injective modelRead := by
  intro a b he
  exact footprint_injective (congrArg (haPi witnessU) he)

private theorem modelRead_rank (z : ℂ) : Injective (mfderiv 𝓘(ℝ,ℂ) nativeModel modelRead z) := by
  have he : (haPi witnessU) ∘ modelRead = footprint := rfl
  have h := mfderiv_comp z
    ((haPi_smooth (U := witnessU)).mdifferentiableAt (by simp))
    (modelRead_smooth.mdifferentiableAt (by simp))
  rw [he,mfderiv_eq_fderiv,footprint.fderiv] at h
  intro x y hxy
  apply footprint_injective
  have hx := congrArg (fun L : ℂ →L[ℝ] Euclidean4 => L x) h
  have hy := congrArg (fun L : ℂ →L[ℝ] Euclidean4 => L y) h
  exact hx.trans ((congrArg (mfderiv nativeModel 𝓘(ℝ,Euclidean4) (haPi witnessU) (modelRead z))
    hxy).trans hy.symm)

private theorem modelRead_regular (z : ℂ) :
    fderiv ℝ (boundaryWitnessNeat.ρ ∘ modelRead) z ≠ 0 := by
  have he : boundaryWitnessNeat.ρ ∘ modelRead = Complex.reCLM :=
    funext footprint_re
  rw [he,Complex.reCLM.fderiv]
  intro h
  have he := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h
  norm_num at he

/-- Positive native input with actual transverse crossings in its fixed shell. -/
def modelAdmittedDisk :
    AdmittedDisk boundaryWitnessNeat univ (interiorStratum witnessU) ℂ where
  seed := modelRead
  continuous := modelRead_smooth.continuous.continuousOn
  band := fun _ _ => mem_univ _
  moving := by
    intro z _
    exact interiorStratum_of_depth (by change (0 : ℝ) < 1/2; norm_num)
      (by change (1/2 : ℝ) < 1; norm_num)
  r := 1/2
  r_pos := by norm_num
  r_lt_one := by norm_num
  collar_smooth := modelRead_smooth.contMDiffOn
  collar_inj := modelRead_injective.injOn
  collar_rank := by
    intro z hz
    rw [mfderivWithin_eq_mfderiv ((shell_uniqueDiffOn (by norm_num) (by norm_num) z hz).uniqueMDiffWithinAt)
      (modelRead_smooth.mdifferentiableAt (by simp))]
    exact modelRead_rank z
  collar_regular := by
    intro z hz _
    rw [fderivWithin_eq_fderiv (shell_uniqueDiffOn (by norm_num) (by norm_num) z hz)
      (((contMDiff_iff_contDiff.mp (boundaryWitnessNeat.smooth.comp modelRead_smooth)).differentiable
        (by simp)) z)]
    exact modelRead_regular z

theorem modelAdmittedDisk_crosses_at_i :
    Complex.I ∈ shell ℂ modelAdmittedDisk.r ∧
      boundaryWitnessNeat.ρ (modelAdmittedDisk.seed Complex.I) = boundaryWitnessNeat.c ∧
      fderivWithin ℝ (boundaryWitnessNeat.ρ ∘ modelAdmittedDisk.seed)
        (shell ℂ modelAdmittedDisk.r) Complex.I ≠ 0 := by
  have hS : Complex.I ∈ shell ℂ modelAdmittedDisk.r := by
    exact ⟨by simp,by change (1/2 : ℝ) ≤ ‖Complex.I‖; norm_num⟩
  have hL : boundaryWitnessNeat.ρ (modelAdmittedDisk.seed Complex.I) = boundaryWitnessNeat.c := by
    change witnessCoord 0 (footprint Complex.I) = 0
    rw [footprint_re]
    simp
  exact ⟨hS,hL,modelAdmittedDisk.collar_regular _ hS hL⟩

end Poincare4D.H1.Handle.DGP
