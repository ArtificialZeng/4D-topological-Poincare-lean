import A9XRepairContract

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

variable {Q : LevelTree}
  (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)

private theorem foldStageCollar_eq (b : Bool) {z : ℂ} (hz : z ∈ collarWindow) :
    foldStageRead R a b z =
      strictStageRead a ⟨foldCoordinates (R.compression a.1 a.2).phase 1 z,collarWindow_strict _ hz⟩ := by
  apply Subtype.ext
  exact (collarWindow_native_eval R a b hz).trans (strictNativeChart_apply a ⟨_,collarWindow_strict _ hz⟩)

/-- The entire repaired collar is smooth of rank two in the actual
`SmoothStage` supplied by the pinned tower. This includes both repair shoulders. -/
theorem foldStageCollar_regular (S : SmoothStage Q 2) (b : Bool) {z : ℂ} (hz : z ∈ collarWindow) :
    letI := S.charts
    ContMDiffAt 𝓘(ℝ,ℂ) (𝓡∂ 4) ∞ (foldStageRead R a b) z ∧
      Function.Injective (mfderiv 𝓘(ℝ,ℂ) (𝓡∂ 4) (foldStageRead R a b) z) := by
  letI := S.charts
  letI := S.manifold
  let u := foldCoordinates (R.compression a.1 a.2).phase 1
  let g := nativeStageCoord a ∘ u
  obtain ⟨φ,hsrc,hφ⟩ := S.block_charts 1 one_le_two a.1 (some (rightPort a))
  have hmem (w : ℂ) (hw : w ∈ collarWindow) : g w ∈ φ.source := by
    rw [hsrc]
    exact nativeStageCoord_mem a ⟨u w,collarWindow_strict _ hw⟩
  have he : foldStageRead R a b =ᶠ[𝓝 z] φ ∘ g := by
    apply Filter.eventuallyEq_of_mem (collarWindow_open.mem_nhds hz)
    intro w hw
    rw [foldStageCollar_eq R a b hw,strictStageRead_blockChart]
    exact (hφ (g w) (hsrc ▸ hmem w hw)).symm
  have hnorm : z ≠ 0 := norm_pos_iff.mp (show 0 < ‖z‖ from
    (by norm_num : (0 : ℝ) < 3 / 4).trans hz.1)
  have hu : ContDiffAt ℝ ∞ u z := foldCoordinates_smooth _ hnorm
  have hg : ContDiffAt ℝ ∞ g z :=
    (((nativeStageLinear a).contDiff.add contDiff_const).contDiffAt).comp z hu
  have hdg : Function.Injective (fderiv ℝ g z) := by
    rw [((nativeStageCoord_hasFDerivAt a (u z)).comp z
      (hu.differentiableAt (by simp)).hasFDerivAt).fderiv]
    exact (nativeStageLinear_injective a).comp (foldCoordinates_rank _ hnorm)
  have hg' : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,FourSpace) ∞ g z :=
    contMDiffAt_iff_contDiffAt.mpr hg
  have hin : Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,FourSpace) g z) := by
    rw [mfderiv_eq_fderiv]
    exact hdg
  have hf := φ.isLocalDiffeomorphAt 𝓘(ℝ,FourSpace) (𝓡∂ 4) ∞ (hmem z hz)
  refine ⟨(hf.contMDiffAt.comp z hg').congr_of_eventuallyEq he, ?_⟩
  rw [he.mfderiv_eq, mfderiv_comp z (hf.mdifferentiableAt (by simp)) (hg'.mdifferentiableAt (by simp))]
  exact (tangentSpaceCast (𝓡∂ 4) ((φ ∘ g) z) (foldStageRead R a b z)).injective.comp
    ((hf.isInvertible_mfderiv (by simp)).injective.comp hin)

end Poincare4D.A9X
