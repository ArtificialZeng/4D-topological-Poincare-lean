import A9XInteriorBalls5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option linter.style.haveILetI false
open Set Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree)

theorem interiorBallChart_stage_compatible {Q : LevelTree} (S : SmoothStage Q 2)
    (x : Stage Q 2) (hx : x ∉ physicalBoundary Q 2) :
    letI := S.charts
    let e := interiorBallChart S x.val ⟨x,hx,rfl⟩
    let f := fun y : Stage Q 2 => e y.val
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,FourSpace) ∞ f x ∧
      Function.Bijective (mfderiv (𝓡∂ 4) 𝓘(ℝ,FourSpace) f x) := by
  letI := S.charts
  letI := S.manifold
  let n : x.val ∈ stageInteriorInHandle Q := ⟨x,hx,rfl⟩
  let f := fun y : Stage Q 2 => interiorHandleChart S (fun _ => false) x.val y.val
  change ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,FourSpace) ∞ f x ∧
    Function.Bijective (mfderiv (𝓡∂ 4) 𝓘(ℝ,FourSpace) f x)
  have he : f = fun y : Stage Q 2 => adjustedRootChart S (fun _ => false) x hx y.val := by
    funext y
    exact congrArg (fun c : OpenPartialHomeomorph (Handle Q) FourSpace => c y.val)
      (interiorHandleChart_at_stage S (fun _ => false) x hx)
  rw [he]
  exact extended_chart_stage_compatible (adjustedStageDiffeo S (fun _ => false) x)
    (adjustedStageTargetWitness S (fun _ => false) x hx) x (adjustedStageChart_mem S _ x hx)

theorem interiorBallChart_smooth_transition {Q : LevelTree} (S : SmoothStage Q 2)
    (x y : Handle Q) (hx : x ∈ stageInteriorInHandle Q) (hy : y ∈ stageInteriorInHandle Q) :
    let X := interiorBallChart S x hx
    let Y := interiorBallChart S y hy
    ContDiffOn ℝ ∞ (Y ∘ X.symm) (X.target ∩ X.symm ⁻¹' Y.source) := by
  let X := interiorBallChart S x hx
  let Y := interiorBallChart S y hy
  let X₀ := interiorHandleChart S (fun _ => false) x
  let Y₀ := interiorHandleChart S (fun _ => false) y
  change ContDiffOn ℝ ∞ (Y₀ ∘ X₀.symm) (X.target ∩ X.symm ⁻¹' Y.source)
  apply (interiorHandleChart_smooth S (fun _ => false) x y).mono
  intro u hu
  have h₁ : X.symm u ∈ X₀.source := interiorBallChart_source_subset S x hx (X.map_target hu.1)
  have h₁' : X₀ (X.symm u) = u := X.right_inv hu.1
  exact ⟨h₁' ▸ X₀.map_source h₁,interiorBallChart_source_subset S y hy hu.2⟩

end Poincare4D.A9X
