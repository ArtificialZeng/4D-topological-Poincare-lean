import ActualOppositePhysicalPairAtlas
import ActualPhysicalCompactCuts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualProperNextStage
open ProperCobordism OriginalCountableMorseDecomposition
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles ActualStrictPhysicalTails
  ActualPhysicalStageRefinement ActualPhysicalCompactCuts ActualFullPhysicalFrontierAtlas
  ActualOppositePhysicalFrontier ActualOppositePhysicalPairAtlas ActualFootCornerPullback

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- Every point of the original outer cut avoids the ENTIRE next physical tail,
not just its next frontier or the selected handle cores. -/
theorem outer_frontier_avoids_inner (F : CofinalFamily R) (n : ℕ)
    {x : CappedCylinder (U:Set P)} (hx : x∈frontier (physicalTail F (n+1))) :
    x∉physicalTail F (n+2) := by
  intro h
  exact hx.2 (physicalTail_next_subset_interior F (n+1) h)

/-- The whole inner cut belongs to the actual open outer tail. -/
theorem inner_frontier_mem_outer_interior (F : CofinalFamily R) (n : ℕ)
    {x : CappedCylinder (U:Set P)} (hx : x∈frontier (physicalTail F (n+2))) :
    x∈interior (physicalTail F (n+1)) :=
  physicalTail_next_subset_interior F (n+1)
    ((physicalTail_closed F (n+2)).frontier_subset hx)

/-- Away from the complete inner tail, the actual full shell has exactly the
outer tail's membership. This formula holds on an open ambient neighborhood. -/
theorem outer_shell_iff (F : CofinalFamily R) (n : ℕ)
    {x : CappedCylinder (U:Set P)} (hx : x∉physicalTail F (n+2)) :
    x∈actualShell F (n+1) (n+2) ↔ x∈physicalTail F (n+1) := by
  exact ⟨fun h=>h.1,fun h=>⟨h,fun hi=>hx (interior_subset hi)⟩⟩

/-- Throughout the open outer interior, actual full-shell membership is the
literal opposite closed side of the SAME original inner tail. -/
theorem inner_shell_iff (F : CofinalFamily R) (n : ℕ)
    {x : CappedCylinder (U:Set P)} (hx : x∈interior (physicalTail F (n+1))) :
    x∈actualShell F (n+1) (n+2) ↔ x∈oppositePhysicalTail F (n+1) := by
  change (x∈physicalTail F (n+1) ∧ x∉interior (physicalTail F (n+2))) ↔ _
  simp only [oppositePhysicalTail,closure_compl,mem_compl_iff]
  exact ⟨fun h=>h.2,fun h=>⟨interior_subset hx,h⟩⟩

private theorem localize_real_chart
    (A C V : Set (CappedCylinder (U:Set P))) (hV : IsOpen V)
    (x : CappedCylinder (U:Set P)) (hxV : x∈V)
    (hAC : ∀z∈V,z∈A ↔ z∈C) (h : RealChartAt C x) : RealChartAt A x := by
  obtain ⟨φ,hxφ,hφ⟩ := h
  let ψ := restrictTarget φ V hV
  refine ⟨ψ,⟨hxφ,hxV⟩,?_⟩
  intro y hy
  have hz := hφ y hy.1
  exact ⟨(hAC (φ y) hy.2).trans hz.1,hz.2.1,hz.2.2⟩

private theorem localize_boundary_chart
    (A C V own opposite : Set (CappedCylinder (U:Set P))) (hV : IsOpen V)
    (x : CappedCylinder (U:Set P)) (hxV : x∈V)
    (hAC : ∀z∈V,z∈A ↔ z∈C) (h : BoundaryChartAt C own opposite x) :
    BoundaryChartAt A own opposite x := by
  obtain ⟨φ,hxφ,hφ⟩ := h
  let ψ := restrictTarget φ V hV
  refine ⟨ψ,⟨hxφ,hxV⟩,?_⟩
  intro y hy
  have hz := hφ y hy.1
  exact ⟨(hAC (φ y) hy.2).trans hz.1,hz.2.1,hz.2.2⟩

/-- The real outer-boundary chart is restricted away from the whole next tail.
Its actual map, inverse and both physical-end exclusions remain unchanged. -/
theorem outer_shell_real_chart (F : CofinalFamily R) (n : ℕ)
    {x : CappedCylinder (U:Set P)} (hx : x∈frontier (physicalTail F (n+1)))
    (hxB : x∉range (bottom (U:Set P))) (hxT : x∉range (top (U:Set P))) :
    RealChartAt (actualShell F (n+1) (n+2)) x := by
  have atlas := exists_actual_physical_frontier_pair_atlas (F.stage (n+1))
    (physicalRefinement (F.stage (n+1)))
  exact localize_real_chart _ _ ((physicalTail F (n+2))ᶜ)
    (physicalTail_closed F (n+2)).isOpen_compl x (outer_frontier_avoids_inner F n hx)
    (fun z hz=>outer_shell_iff F n hz) (atlas.1 x hx hxB hxT)

/-- Full physical bottom corner on the original outer cut, with the original
independent halfline clock and top exclusion on the entire actual source. -/
theorem outer_shell_bottom_chart (F : CofinalFamily R) (n : ℕ)
    {x : CappedCylinder (U:Set P)} (hx : x∈frontier (physicalTail F (n+1)))
    (hxB : x∈range (bottom (U:Set P))) :
    BoundaryChartAt (actualShell F (n+1) (n+2))
      (range (bottom (U:Set P))) (range (top (U:Set P))) x := by
  have atlas := exists_actual_physical_frontier_pair_atlas (F.stage (n+1))
    (physicalRefinement (F.stage (n+1)))
  exact localize_boundary_chart _ _ ((physicalTail F (n+2))ᶜ) _ _
    (physicalTail_closed F (n+2)).isOpen_compl x (outer_frontier_avoids_inner F n hx)
    (fun z hz=>outer_shell_iff F n hz) (atlas.2.1 x hx hxB)

/-- Symmetric full original U-valued top corner on the outer cut. -/
theorem outer_shell_top_chart (F : CofinalFamily R) (n : ℕ)
    {x : CappedCylinder (U:Set P)} (hx : x∈frontier (physicalTail F (n+1)))
    (hxT : x∈range (top (U:Set P))) :
    BoundaryChartAt (actualShell F (n+1) (n+2))
      (range (top (U:Set P))) (range (bottom (U:Set P))) x := by
  have atlas := exists_actual_physical_frontier_pair_atlas (F.stage (n+1))
    (physicalRefinement (F.stage (n+1)))
  exact localize_boundary_chart _ _ ((physicalTail F (n+2))ᶜ) _ _
    (physicalTail_closed F (n+2)).isOpen_compl x (outer_frontier_avoids_inner F n hx)
    (fun z hz=>outer_shell_iff F n hz) (atlas.2.2 x hx hxT)

/-- At the genuine inner cut the normal is reversed by the already proved
opposite-side chart, then restricted to the original outer interior. -/
theorem inner_shell_real_chart (F : CofinalFamily R) (n : ℕ)
    {x : CappedCylinder (U:Set P)} (hx : x∈frontier (physicalTail F (n+2)))
    (hxB : x∉range (bottom (U:Set P))) (hxT : x∉range (top (U:Set P))) :
    RealChartAt (actualShell F (n+1) (n+2)) x := by
  have atlas := exists_actual_opposite_physical_pair_atlas F (n+1)
  have hx' : x∈frontier (oppositePhysicalTail F (n+1)) := by
    rwa [oppositePhysicalTail_frontier F (n+1)]
  exact localize_real_chart _ _ (interior (physicalTail F (n+1))) isOpen_interior x
    (inner_frontier_mem_outer_interior F n hx)
    (fun z hz=>inner_shell_iff F n hz) (atlas.1 x hx' hxB hxT)

/-- Inner physical-bottom corner. Only the cut normal was reversed; the actual
bottom normal clock and opposite physical top remain the original ones. -/
theorem inner_shell_bottom_chart (F : CofinalFamily R) (n : ℕ)
    {x : CappedCylinder (U:Set P)} (hx : x∈frontier (physicalTail F (n+2)))
    (hxB : x∈range (bottom (U:Set P))) :
    BoundaryChartAt (actualShell F (n+1) (n+2))
      (range (bottom (U:Set P))) (range (top (U:Set P))) x := by
  have atlas := exists_actual_opposite_physical_pair_atlas F (n+1)
  have hx' : x∈frontier (oppositePhysicalTail F (n+1)) := by
    rwa [oppositePhysicalTail_frontier F (n+1)]
  exact localize_boundary_chart _ _ (interior (physicalTail F (n+1))) _ _ isOpen_interior x
    (inner_frontier_mem_outer_interior F n hx)
    (fun z hz=>inner_shell_iff F n hz) (atlas.2.1 x hx' hxB)

/-- Inner physical-top corner, retaining the true U-valued original top. -/
theorem inner_shell_top_chart (F : CofinalFamily R) (n : ℕ)
    {x : CappedCylinder (U:Set P)} (hx : x∈frontier (physicalTail F (n+2)))
    (hxT : x∈range (top (U:Set P))) :
    BoundaryChartAt (actualShell F (n+1) (n+2))
      (range (top (U:Set P))) (range (bottom (U:Set P))) x := by
  have atlas := exists_actual_opposite_physical_pair_atlas F (n+1)
  have hx' : x∈frontier (oppositePhysicalTail F (n+1)) := by
    rwa [oppositePhysicalTail_frontier F (n+1)]
  exact localize_boundary_chart _ _ (interior (physicalTail F (n+1))) _ _ isOpen_interior x
    (inner_frontier_mem_outer_interior F n hx)
    (fun z hz=>inner_shell_iff F n hz) (atlas.2.2 x hx' hxT)

end Poincare4D.ActualProperNextStage
