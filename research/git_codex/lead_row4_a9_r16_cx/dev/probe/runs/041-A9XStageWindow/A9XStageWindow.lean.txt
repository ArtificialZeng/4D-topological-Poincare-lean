import A9XFoldWindow
import A9XNativeStage

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

variable {Q : LevelTree}
  (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)

def foldStageRead (b : Bool) (z : ℂ) : Stage Q 2 :=
  (foldRepaired R a (capCartesian b z)).val

theorem foldStageRead_eq (b : Bool) {z : ℂ} (hz : z ∈ foldWindow) :
    foldStageRead R a b z =
      strictStageRead a ⟨capModel (R.compression a.1 a.2).phase z,capModel_mem _ hz⟩ := by
  apply Subtype.ext
  exact (foldWindow_native_eval R a b hz).trans (strictNativeChart_apply a ⟨_,capModel_mem _ hz⟩)

/-- Smoothness and rank in the prescribed smooth stage follow from its
actual right-port block chart, with the source the original cap coordinates. -/
theorem foldStageRead_regular (S : SmoothStage Q 2) (b : Bool) {z : ℂ}
    (hz : z ∈ foldWindow) :
    letI := S.charts
    ContMDiffAt 𝓘(ℝ,ℂ) (𝓡∂ 4) ∞ (foldStageRead R a b) z ∧
      Function.Injective (mfderiv 𝓘(ℝ,ℂ) (𝓡∂ 4) (foldStageRead R a b) z) := by
  letI := S.charts
  letI := S.manifold
  let u := capModel (R.compression a.1 a.2).phase
  let g := nativeStageCoord a ∘ u
  obtain ⟨φ,hsrc,hφ⟩ := S.block_charts 1 one_le_two a.1 (some (rightPort a))
  have hmem (w : ℂ) (hw : w ∈ foldWindow) : g w ∈ φ.source := by
    rw [hsrc]
    exact nativeStageCoord_mem a ⟨u w,capModel_mem _ hw⟩
  have he : foldStageRead R a b =ᶠ[𝓝 z] φ ∘ g := by
    apply Filter.eventuallyEq_of_mem (foldWindow_open.mem_nhds hz)
    intro w hw
    rw [foldStageRead_eq R a b hw,strictStageRead_blockChart]
    exact (hφ (g w) (hsrc ▸ hmem w hw)).symm
  have hnorm : z ≠ 0 := norm_pos_iff.mp (show 0 < ‖z‖ from
    (by norm_num : (0 : ℝ) < 27 / 32).trans hz.1)
  have hu : ContDiffAt ℝ ∞ u z := capModel_smooth _ hnorm
  have hg : ContDiffAt ℝ ∞ g z :=
    (((nativeStageLinear a).contDiff.add contDiff_const).contDiffAt).comp z hu
  have hdg : Function.Injective (fderiv ℝ g z) := by
    rw [((nativeStageCoord_hasFDerivAt a (u z)).comp z
      (hu.differentiableAt (by simp)).hasFDerivAt).fderiv]
    exact (nativeStageLinear_injective a).comp (capModel_rank _ hnorm)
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

/-- In a compatible root chart the literal repaired read is regular at every
point of the cutoff window that belongs to the root chart system's regular locus. -/
theorem foldRootRead_regular (S : SmoothStage Q 2) (C : OrientedCharts FourSpace (Handle Q))
    (hC : RootChartsCompatible S C) (b : Bool) {z : ℂ} (hz : z ∈ foldWindow)
    (hreg : (foldStageRead R a b z).val ∈ C.regular) :
    let read := (C.chart (foldStageRead R a b z).val) ∘ Subtype.val ∘ foldStageRead R a b
    ContDiffAt ℝ ∞ read z ∧ Function.Injective (fderiv ℝ read z) := by
  letI := S.charts
  letI := S.manifold
  let g := foldStageRead R a b
  let f := (C.chart (g z).val) ∘ (Subtype.val : Stage Q 2 → Handle Q)
  have hs := foldStageRead_regular R a S b hz
  have hf := hC (g z) hreg
  change ContDiffAt ℝ ∞ (f ∘ g) z ∧ Function.Injective (fderiv ℝ (f ∘ g) z)
  constructor
  · exact contMDiffAt_iff_contDiffAt.mp (hf.1.comp z hs.1)
  · have hd : Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,FourSpace) (f ∘ g) z) := by
      have hMd : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,FourSpace) ∞ f (g z) := hf.1
      rw [mfderiv_comp z (hMd.mdifferentiableAt (by simp)) (hs.1.mdifferentiableAt (by simp))]
      exact hf.2.injective.comp hs.2
    rw [mfderiv_eq_fderiv] at hd
    exact hd

end Poincare4D.A9X
