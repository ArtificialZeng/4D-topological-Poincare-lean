import OpenNeighborhoodTarget
import JointCellInteriorCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpenNeighborhood
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalOpenWindows ActualOriginalTubeWindows
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
  (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (L : WindowLocalizedResidualTubes D B H)

lemma whole_cap_image_covered (E : JointCellInteriors J) :
    cap '' S⊆openPlumbingUnion L := by
  rintro z ⟨s,hs,rfl⟩
  by_cases hf : s∈capOpenFeet J
  · have hUnion : s∈⋃ j,allCapOpenFoot J j := E.cap_feet_union.symm ▸ hf
    obtain ⟨j,hj⟩ := mem_iUnion.mp hUnion
    have hin : s∈S∩cap ⁻¹' interior (jointCells J.mixed J.capSelf J.opposingSelf j) := by
      rw [E.cap_preimage j]
      exact hj
    exact Or.inr (mem_iUnion.mpr ⟨j,hin.2⟩)
  · exact Or.inl (Or.inl (zero_inside_actual_tube L.capRef.tube ⟨s,⟨hs,hf⟩,rfl⟩))

lemma whole_opposing_image_covered (E : JointCellInteriors J) :
    g '' C⊆openPlumbingUnion L := by
  rintro z ⟨s,hs,rfl⟩
  by_cases hf : s∈opposingOpenFeet J
  · have hUnion : s∈⋃ j,allOpposingOpenFoot J j := E.opposing_feet_union.symm ▸ hf
    obtain ⟨j,hj⟩ := mem_iUnion.mp hUnion
    have hin : s∈C∩g ⁻¹' interior (jointCells J.mixed J.capSelf J.opposingSelf j) := by
      rw [E.opposing_preimage j]
      exact hj
    exact Or.inr (mem_iUnion.mpr ⟨j,hin.2⟩)
  · exact Or.inl (Or.inr (zero_inside_actual_tube L.opposingRef.tube ⟨s,⟨hs,hf⟩,rfl⟩))

lemma actual_open_union_old_control : openPlumbingUnion L⊆
    (actualTubeImage D.capTube ∪ actualTubeImage D.opposingTube) ∪
      ⋃ j,jointNeighborhoods J.mixed J.capSelf J.opposingSelf j := by
  rintro z ((hc|hg)|hCell)
  · exact Or.inl (Or.inl (L.capRef.image_old hc))
  · exact Or.inl (Or.inr (L.opposingRef.image_old hg))
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hCell
    exact Or.inr (mem_iUnion.mpr ⟨j,joint_cell_in_neighborhood J j (interior_subset hj)⟩)

theorem openPlumbingNeighborhoodTarget_holds : openPlumbingNeighborhoodTarget := by
  intro X _ _ _ _ cap g S C J D B H L hWhole
  obtain ⟨E⟩ := jointCellInteriorTarget_holds _ cap g S C J hWhole
  exact ⟨{
    cells := E
    ambient_open := (L.cap_image_open.union L.opposing_image_open).union
      (isOpen_iUnion (fun _ => isOpen_interior))
    image_covered := union_subset (whole_cap_image_covered D B H L E)
      (whole_opposing_image_covered D B H L E)
    old_control := actual_open_union_old_control D B H L
    open_cells_disjoint := fun _ _ hij => (J.cells_disjoint hij).mono interior_subset interior_subset
    cap_overlap := fun j _ hz => L.cap_localized j ⟨hz.1,interior_subset hz.2⟩
    opposing_overlap := fun j _ hz => L.opposing_localized j ⟨hz.1,interior_subset hz.2⟩
    compact_image := fun hS hC hc hg =>
      (hS.image_of_continuousOn hc).union (hC.image_of_continuousOn hg) }⟩

end Poincare4D.ActualOriginalOpenNeighborhood
#print axioms Poincare4D.ActualOriginalOpenNeighborhood.openPlumbingNeighborhoodTarget_holds
