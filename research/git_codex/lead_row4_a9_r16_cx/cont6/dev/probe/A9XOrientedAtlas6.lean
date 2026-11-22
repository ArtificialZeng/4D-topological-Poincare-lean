import A9XOrientedBall6
import A9XBallCharts6

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open Set Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree)
open DifferentialGeometry.LocalDegree

variable {Q : LevelTree} (S : SmoothStage Q 2) (hN : Nonempty (stageInteriorInHandle Q))

theorem orientedBallEChart_smooth (x y : Handle Q)
    (hx : x ∈ stageInteriorInHandle Q) (hy : y ∈ stageInteriorInHandle Q) :
    let X := orientedBallEChart S hN x hx
    let Y := orientedBallEChart S hN y hy
    ContDiffOn ℝ ∞ (Y ∘ X.symm) (X.target ∩ X.symm ⁻¹' Y.source) :=
  postLinearChart_smooth (ballEChart S x hx) (ballEChart S y hy) _ _
    (postLinearChart_smooth _ _ fourEuclideanEquiv fourEuclideanEquiv
      (interiorBallChart_smooth_transition S x y hx hy))

theorem orientedBallEChart_positive (x y z : Handle Q)
    (hx : x ∈ stageInteriorInHandle Q) (hy : y ∈ stageInteriorInHandle Q)
    (hzx : z ∈ (orientedBallEChart S hN x hx).source)
    (hzy : z ∈ (orientedBallEChart S hN y hy).source) :
    let X := orientedBallEChart S hN x hx
    let Y := orientedBallEChart S hN y hy
    0 < LinearMap.det (fderiv ℝ (Y ∘ X.symm) (X z)).toLinearMap := by
  let X := orientedBallEChart S hN x hx
  let Y := orientedBallEChart S hN y hy
  let X₁ := ballEChart S x hx
  let Y₁ := ballEChart S y hy
  let X₀ := interiorBallChart S x hx
  let Y₀ := interiorBallChart S y hy
  let L := fourEuclideanEquiv
  have hzX : z ∈ X₀.source := by
    simpa only [orientedBallEChart_source,postLinearChart_source] using hzx
  have hzY : z ∈ Y₀.source := by
    simpa only [orientedBallEChart_source,postLinearChart_source] using hzy
  have hI₀ : Function.Injective (fderiv ℝ (Y₀ ∘ X₀.symm) (X₀ z)) := by
    have h₀ := interiorHandleChart_bijective_transition S (fun _ => false) x y z
      (interiorBallChart_source_subset S x hx hzX) (interiorBallChart_source_subset S y hy hzY)
    exact h₀.1
  have hd₀ := postLinearChart_overlap_differentiable X₀ Y₀
    (interiorBallChart_smooth_transition S x y hx hy) z hzX hzY
  have hI₁ : Function.Injective (fderiv ℝ (Y₁ ∘ X₁.symm) (X₁ z)) := by
    change Function.Injective (fderiv ℝ (postLinearChart Y₀ L ∘ (postLinearChart X₀ L).symm)
      (postLinearChart X₀ L z))
    rw [postLinearChart_transition_deriv X₀ Y₀ L L z hd₀]
    exact L.injective.comp (hI₀.comp L.symm.injective)
  have hd₁ := postLinearChart_overlap_differentiable X₁ Y₁
    (postLinearChart_smooth X₀ Y₀ L L (interiorBallChart_smooth_transition S x y hx hy)) z
    (by simpa [X₁, X₀] using hzX) (by simpa [Y₁, Y₀] using hzY)
  let A := parityCorrection (ballChartParity S hN x hx)
  let B := parityCorrection (ballChartParity S hN y hy)
  have hI : Function.Injective (fderiv ℝ (Y ∘ X.symm) (X z)) := by
    change Function.Injective (fderiv ℝ (postLinearChart Y₁ B ∘ (postLinearChart X₁ A).symm)
      (postLinearChart X₁ A z))
    rw [postLinearChart_transition_deriv X₁ Y₁ A B z hd₁]
    exact B.injective.comp (hI₁.comp A.symm.injective)
  have hdet : LinearMap.det (fderiv ℝ (Y ∘ X.symm) (X z)).toLinearMap ≠ 0 :=
    fun he => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he) (LinearMap.ker_eq_bot.mpr hI)
  have hd := postLinearChart_overlap_differentiable X Y
    (orientedBallEChart_smooth S hN x y hx hy) z hzx hzy
  have hp := orientedBallEChart_overlap_parity S hN x y z hx hy hzx hzy
  change chartOrientationParity X Y z hzx hzy = 0 at hp
  rw [chartParity_eq_sign X Y z hzx hzy hd hdet] at hp
  by_contra h
  rw [ite_eq_right h] at hp
  exact one_ne_zero hp

def orientedInteriorChart (x : Handle Q) : OpenPartialHomeomorph (Handle Q) FourSpace := open Classical in
  if hx : x ∈ stageInteriorInHandle Q then
    postLinearChart (orientedBallEChart S hN x hx) fourEuclideanEquiv.symm
  else interiorHandleChart S (fun _ => false) x

theorem orientedInteriorChart_active (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) :
    orientedInteriorChart S hN x =
      postLinearChart (orientedBallEChart S hN x hx) fourEuclideanEquiv.symm := by
  rw [orientedInteriorChart,dite_eq_left hx]

theorem orientedInteriorChart_empty (x : Handle Q) (hx : x ∉ stageInteriorInHandle Q) :
    (orientedInteriorChart S hN x).source = ∅ := by
  rw [orientedInteriorChart,dite_eq_right hx,interiorHandleChart,dite_eq_right hx] <;> rfl

theorem orientedInteriorChart_source_subset (x : Handle Q) :
    (orientedInteriorChart S hN x).source ⊆ stageInteriorInHandle Q := by
  by_cases hx : x ∈ stageInteriorInHandle Q
  · rw [orientedInteriorChart_active S hN x hx,postLinearChart_source,orientedBallEChart_source]
    exact ballEChart_source_subset S x hx
  · rw [orientedInteriorChart_empty S hN x hx]
    exact empty_subset _

theorem orientedInteriorChart_mem (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) :
    x ∈ (orientedInteriorChart S hN x).source := by
  rw [orientedInteriorChart_active S hN x hx,postLinearChart_source,orientedBallEChart_source]
  exact ballEChart_mem S x hx

theorem orientedInteriorChart_smooth (x y : Handle Q) :
    let X := orientedInteriorChart S hN x
    let Y := orientedInteriorChart S hN y
    ContDiffOn ℝ ∞ (Y ∘ X.symm) (X.target ∩ X.symm ⁻¹' Y.source) := by
  let X := orientedInteriorChart S hN x
  let Y := orientedInteriorChart S hN y
  change ContDiffOn ℝ ∞ (Y ∘ X.symm) (X.target ∩ X.symm ⁻¹' Y.source)
  by_cases hx : x ∈ stageInteriorInHandle Q
  · by_cases hy : y ∈ stageInteriorInHandle Q
    · have hX : X = _ := orientedInteriorChart_active S hN x hx
      have hY : Y = _ := orientedInteriorChart_active S hN y hy
      rw [hX,hY]
      exact postLinearChart_smooth _ _ fourEuclideanEquiv.symm fourEuclideanEquiv.symm
        (orientedBallEChart_smooth S hN x y hx hy)
    · have hY : Y.source = ∅ := orientedInteriorChart_empty S hN y hy
      simp [hY]
  · have hX : X.target = ∅ := by
      have hs : X.source = ∅ := orientedInteriorChart_empty S hN x hx
      rw [← X.image_source_eq_target,hs,image_empty]
    simp [hX]

theorem orientedInteriorChart_positive (x y z : Handle Q)
    (hx : z ∈ (orientedInteriorChart S hN x).source)
    (hy : z ∈ (orientedInteriorChart S hN y).source) :
    0 < LinearMap.det (fderiv ℝ ((orientedInteriorChart S hN y) ∘
      (orientedInteriorChart S hN x).symm) (orientedInteriorChart S hN x z)).toLinearMap := by
  have hX : x ∈ stageInteriorInHandle Q := by
    by_contra h
    rw [orientedInteriorChart_empty S hN x h] at hx
    exact hx
  have hY : y ∈ stageInteriorInHandle Q := by
    by_contra h
    rw [orientedInteriorChart_empty S hN y h] at hy
    exact hy
  rw [orientedInteriorChart_active S hN x hX] at hx ⊢
  rw [orientedInteriorChart_active S hN y hY] at hy ⊢
  rw [postLinearChart_source] at hx hy
  have hd := postLinearChart_overlap_differentiable _ _
    (orientedBallEChart_smooth S hN x y hX hY) z hx hy
  rw [postLinearChart_transition_det_conj _ _ fourEuclideanEquiv.symm z hd]
  exact orientedBallEChart_positive S hN x y z hX hY hx hy

def orientedStageInteriorAtlas : OrientedCharts FourSpace (Handle Q) where
  regular := stageInteriorInHandle Q
  open_regular := stageInteriorInHandle_open S
  chart := orientedInteriorChart S hN
  source_subset := orientedInteriorChart_source_subset S hN
  mem_source := orientedInteriorChart_mem S hN
  smooth_transition := orientedInteriorChart_smooth S hN
  positive_transition := orientedInteriorChart_positive S hN

theorem orientedStageInteriorAtlas_cover (x : Stage Q 2) (hx : x ∉ physicalBoundary Q 2) :
    x.val ∈ (orientedStageInteriorAtlas S hN).regular := ⟨x,hx,rfl⟩

end Poincare4D.A9X
