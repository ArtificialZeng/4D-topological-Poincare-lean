import A9XNativeStage
import R3CRow3

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

theorem normalize_to_compatible_rank {Q : LevelTree} (S : SmoothStage Q 2)
    (C : OrientedCharts FourSpace (Handle Q)) (hc : RootChartsCompatible S C)
    (a : PortIndex Q 1) (x : strictStrip) (hx : strictNative a x ∈ C.regular) :
    let g := C.chart (strictNative a x) ∘ strictNativeChart a
    DifferentiableAt ℝ g x.val ∧ Function.Bijective (fderiv ℝ g x.val) := by
  letI := S.charts
  letI := S.manifold
  let y := strictStageRead a x
  let c : Stage Q 2 → FourSpace := fun w => C.chart y.val w.val
  let f := nativeStageCoord a
  let g := C.chart (strictNative a x) ∘ strictNativeChart a
  obtain ⟨φ,hsrc,hφ⟩ := S.block_charts 1 one_le_two a.1 (some (rightPort a))
  have hmem (z : strictStrip) : f z.val ∈ φ.source := by
    rw [hsrc]
    exact nativeStageCoord_mem a z
  have hstage (z : strictStrip) : φ (f z.val) = strictStageRead a z := by
    rw [strictStageRead_blockChart]
    exact hφ (f z.val) (hsrc ▸ hmem z)
  have he : g =ᶠ[𝓝 x.val] c ∘ φ ∘ f := by
    apply Filter.eventuallyEq_of_mem (strictStrip_open.mem_nhds x.property)
    intro w hw
    have h := hstage ⟨w,hw⟩
    change C.chart y.val (strictNativeChart a w) = C.chart y.val (φ (f w)).val
    rw [strictNativeChart_apply a ⟨w,hw⟩,h]
    rfl
  have hΦ := φ.isLocalDiffeomorphAt 𝓘(ℝ,FourSpace) (𝓡∂ 4) ∞ (hmem x)
  have hf : ContMDiffAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ f x.val :=
    contMDiffAt_iff_contDiffAt.mpr
      (((nativeStageLinear a).contDiff.add contDiff_const).contDiffAt)
  obtain ⟨hcd,hcb⟩ := hc y hx
  have hcd' : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,FourSpace) ∞ c (φ (f x.val)) := hstage x ▸ hcd
  have hcomp := hcd'.comp x.val (hΦ.contMDiffAt.comp x.val hf)
  have hdiff : DifferentiableAt ℝ g x.val :=
    (contMDiffAt_iff_contDiffAt.mp (hcomp.congr_of_eventuallyEq he)).differentiableAt (by simp)
  refine ⟨hdiff,?_⟩
  have hfi : Function.Injective (mfderiv 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) f x.val) := by
    rw [mfderiv_eq_fderiv,(nativeStageCoord_hasFDerivAt a x.val).fderiv]
    exact nativeStageLinear_injective a
  have hci : Function.Injective
      (mfderiv (𝓡∂ 4) 𝓘(ℝ,FourSpace) c (φ (f x.val))) := hstage x ▸ hcb.1
  have hm : Function.Injective
      (mfderiv 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) (c ∘ φ ∘ f) x.val) := by
    rw [mfderiv_comp x.val (hcd'.mdifferentiableAt (by simp))
      ((hΦ.contMDiffAt.comp x.val hf).mdifferentiableAt (by simp))]
    rw [mfderiv_comp x.val (hΦ.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
    exact hci.comp ((hΦ.isInvertible_mfderiv (by simp)).injective.comp hfi)
  rw [mfderiv_eq_fderiv,← he.fderiv_eq] at hm
  exact ⟨hm,LinearMap.injective_iff_surjective.mp hm⟩

end Poincare4D.A9X
