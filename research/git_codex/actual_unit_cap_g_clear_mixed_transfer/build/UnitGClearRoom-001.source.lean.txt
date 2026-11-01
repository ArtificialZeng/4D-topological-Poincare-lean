import UnitGClearTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapGClearMixedTransfer
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Compact actual opposing image gives a genuinely open clear subset of
the SAME caller U. The actual polar room is then constructed inside it. -/
theorem unitGClearRoomTarget_holds : unitGClearRoomTarget (X := X) := by
  intro cap g C hC hg c theta0 beta a U ha hU hpoint hclear hsource hcol
  let O : Set X := U ∩ (g '' C)ᶜ
  have hclosed : IsClosed (g '' C) := (hC.image_of_continuousOn hg).isClosed
  have hO : IsOpen O := hU.inter hclosed.isOpen_compl
  have hp : cap (theta0 : ℂ)∈O := ⟨hpoint,hclear⟩
  have hbase : cap (theta0 : ℂ)=c ((theta0 : ℂ),beta) :=
    hcol _ (by simpa only [Circle.norm_coe,sub_self,abs_zero] using ha)
  obtain ⟨E⟩ := actual_unit_boundary_polar_room X cap c theta0 beta a O
    ha hsource hO (hbase ▸ hp) hcol
  refine ⟨O,hO,inter_subset_left,hp,?_,⟨E⟩⟩
  exact disjoint_left.mpr (fun _ hx hy=>hx.2 hy)
end Poincare4D.ActualUnitCapGClearMixedTransfer
#print axioms Poincare4D.ActualUnitCapGClearMixedTransfer.unitGClearRoomTarget_holds
