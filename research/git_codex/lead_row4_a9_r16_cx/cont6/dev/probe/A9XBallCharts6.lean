import A9XInteriorBalls5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.style.haveILetI false
open Set Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree)

@[simp] theorem interiorBallChart_coe {Q : LevelTree} (S : SmoothStage Q 2)
    (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) :
    (interiorBallChart S x hx : Handle Q → FourSpace) =
      interiorHandleChart S (fun _ => false) x := by
  funext v
  unfold interiorBallChart
  rw [OpenPartialHomeomorph.restr_symm_apply,OpenPartialHomeomorph.symm_symm]

@[simp] theorem interiorBallChart_symm_coe {Q : LevelTree} (S : SmoothStage Q 2)
    (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) :
    ((interiorBallChart S x hx).symm : FourSpace → Handle Q) =
      (interiorHandleChart S (fun _ => false) x).symm := by
  funext v
  unfold interiorBallChart
  rw [OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.restr_apply]

theorem interiorBallChart_smooth_transition {Q : LevelTree} (S : SmoothStage Q 2)
    (x y : Handle Q) (hx : x ∈ stageInteriorInHandle Q) (hy : y ∈ stageInteriorInHandle Q) :
    let X := interiorBallChart S x hx
    let Y := interiorBallChart S y hy
    ContDiffOn ℝ ∞ (Y ∘ X.symm) (X.target ∩ X.symm ⁻¹' Y.source) := by
  let X := interiorBallChart S x hx
  let Y := interiorBallChart S y hy
  let X₀ := interiorHandleChart S (fun _ => false) x
  let Y₀ := interiorHandleChart S (fun _ => false) y
  change ContDiffOn ℝ ∞ (Y ∘ X.symm) (X.target ∩ X.symm ⁻¹' Y.source)
  have hEq : (Y ∘ X.symm) = Y₀ ∘ X₀.symm := by
    change ((interiorBallChart S y hy : Handle Q → FourSpace) ∘
      ((interiorBallChart S x hx).symm : FourSpace → Handle Q)) = _
    rw [interiorBallChart_coe,interiorBallChart_symm_coe]
  rw [hEq]
  apply (interiorHandleChart_smooth S (fun _ => false) x y).mono
  intro u hu
  have h₁ : X.symm u ∈ X₀.source := interiorBallChart_source_subset S x hx (X.map_target hu.1)
  have hX : (X : Handle Q → FourSpace) = X₀ := interiorBallChart_coe S x hx
  have h₁' : X₀ (X.symm u) = u := by
    rw [← hX]
    exact X.right_inv hu.1
  have hU := X₀.map_source h₁
  rw [h₁'] at hU
  exact ⟨hU,interiorBallChart_source_subset S y hy hu.2⟩

end Poincare4D.A9X
