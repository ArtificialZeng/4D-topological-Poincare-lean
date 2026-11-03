import SelectedAdjunctionRead

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalSelectedCellCollapse
open ProperCobordism ProperJointHandles AllStrataCommonCut
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

theorem actual_selected_cell_collapse : selectedCellCollapseTarget := by
  intro P _ _ _ U g f₀ f₁ u v N F c ε T hg p h₂
  exact selectedCellCollapseProperty_holds T p h₂ hg

theorem actual_original_selected_cell_collapse : originalSelectedCellCollapseTarget := by
  intro P _ _ _ U g f₀ f₁ u v N F c ε hε hg
  obtain ⟨T⟩ := exists_cutFamily F c ε hε
  exact ⟨T,fun p h₂=>selectedCellCollapseProperty_holds T p h₂ hg⟩

theorem actual_selected_cell_collapse_literal :
    ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
      (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
      (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
      (F : JointFamily U g f₀ f₁ u v N) (c ε : ℝ) (T : CutFamily F c ε)
      (_hg : Continuous g) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
      (h₂ : F.interior.k p.val=2),selectedCellCollapseProperty T p h₂ :=
  actual_selected_cell_collapse

theorem actual_original_selected_cell_collapse_literal :
    ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
      (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
      (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
      (F : JointFamily U g f₀ f₁ u v N) (c ε : ℝ) (_hε : 0<ε) (_hg : Continuous g),
      ∃T : CutFamily F c ε,∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,
        ∀h₂ : F.interior.k p.val=2,selectedCellCollapseProperty T p h₂ :=
  actual_original_selected_cell_collapse

end Poincare4D.ActualOriginalSelectedCellCollapse
