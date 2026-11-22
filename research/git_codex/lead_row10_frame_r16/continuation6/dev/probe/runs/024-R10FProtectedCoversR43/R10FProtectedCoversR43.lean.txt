import R10FHostSmoothInteriorR43

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 ActualMitosis
open R41 R42

local notation "E₄" => EuclideanSpace ℝ (Fin 4)

theorem finite_protected_smooth_cover {Q : LevelTree} {G : GeometricTower Q 5}
    (P : PlacementThirteen G) :
    letI := G.smoothStage.charts
    ∃ U : Vertex P.tree 6 → Opens (Stage Q 5),
      (∀ v, (U v : Set (Stage Q 5)) ⊆
        (physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ) ∧
      Pairwise (fun v w => Disjoint (U v : Set (Stage Q 5)) (U w)) ∧
      ∀ v, ∃ (charts : placedUpperSix P.into v →
          PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ,E₄) (Stage Q 5) E₄ ∞)
        (F : Finset (placedUpperSix P.into v)),
        placedUpperSix P.into v ⊆ ⋃ x ∈ F, (U v : Set (Stage Q 5)) ∩ (charts x).source := by
  letI := G.smoothStage.charts
  obtain ⟨U,hU,havoid,hdisjoint⟩ := exists_protected_upper_neighborhoods P
  refine ⟨U,havoid,hdisjoint,fun v => ?_⟩
  choose charts hcharts using placedUpper_point_smooth_chart P v
  let V : placedUpperSix P.into v → Set (Stage Q 5) := fun x => U v ∩ (charts x).source
  have hv (x : placedUpperSix P.into v) : IsOpen (V x) :=
    (U v).isOpen.inter (charts x).open_source
  have hcov : placedUpperSix P.into v ⊆ ⋃ x, V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hU v hx,hcharts ⟨x,hx⟩⟩
  obtain ⟨F,hF⟩ := (isCompact_placedUpperSix P.into v).elim_finite_subcover V hv hcov
  exact ⟨charts,F,hF⟩

end Poincare4D.R10F.R43
