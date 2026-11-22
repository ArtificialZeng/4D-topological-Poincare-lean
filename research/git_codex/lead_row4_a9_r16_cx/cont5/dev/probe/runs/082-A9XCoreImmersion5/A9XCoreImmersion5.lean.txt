import A9XGeometryAssembly5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.style.haveILetI false
open Set Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def JoinedCoreStageRegular {Q : LevelTree} (S : SmoothStage Q 2) (a : PortIndex Q 1) : Prop :=
  letI := S.charts
  ∀ z : Plane,
    let g := fun w : Plane => (joinedCore a w).val
    ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ g z ∧
      Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 4) g z)

theorem joinedCore_stage_to_root_regular {Q : LevelTree} (S : SmoothStage Q 2)
    (C : OrientedCharts FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)
    (a : PortIndex Q 1) (z : Plane)
    (h : letI := S.charts
      let g := fun w : Plane => (joinedCore a w).val
      ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ g z ∧
        Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 4) g z)) :
    let f := fun w : Plane => C.chart (joinedCore a z).val.val (joinedCore a w).val.val
    ContDiffAt ℝ ∞ f z ∧ Function.Injective (fderiv ℝ f z) := by
  letI := S.charts
  letI := S.manifold
  let g := fun w : Plane => (joinedCore a w).val
  let f := fun x : Stage Q 2 => C.chart (g z).val x.val
  change ContDiffAt ℝ ∞ (f ∘ g) z ∧ Function.Injective (fderiv ℝ (f ∘ g) z)
  obtain ⟨hg,hgr⟩ := h
  obtain ⟨hf,hfr⟩ := hC (g z) (hcover _ (joinTrack_off_physicalBoundary S a 1 z))
  refine ⟨contMDiffAt_iff_contDiffAt.mp (hf.comp z hg),?_⟩
  have hd : Function.Injective (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) (f ∘ g) z) := by
    rw [mfderiv_comp z (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
    exact hfr.1.comp hgr
  rwa [mfderiv_eq_fderiv] at hd

def joinedCoreImmersionOfStage {Q : LevelTree} (S : SmoothStage Q 2)
    (C : OrientedCharts FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)
    (a : PortIndex Q 1) (h : JoinedCoreStageRegular S a) :
    ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C) (joinedCore a) where
  source := standardCharts Plane
  image_regular z _ := hcover _ (joinTrack_off_physicalBoundary S a 1 z)
  smooth z _ := (joinedCore_stage_to_root_regular S C hC hcover a z (h z)).1
  rank_two z _ := (joinedCore_stage_to_root_regular S C hC hcover a z (h z)).2

theorem joinedCoreImmersionOfStage_regular {Q : LevelTree} (S : SmoothStage Q 2)
    (C : OrientedCharts FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)
    (a : PortIndex Q 1) (h : JoinedCoreStageRegular S a) :
    (joinedCoreImmersionOfStage S C hC hcover a h).source.regular = univ := rfl

end Poincare4D.A9X
