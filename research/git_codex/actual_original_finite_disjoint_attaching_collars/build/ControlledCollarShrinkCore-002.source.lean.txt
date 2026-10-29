import ControlledCollarRoomCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteCollars
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersedNormalThickening
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualOriginalFootCell ActualOriginalAttachingCollar
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Fill the original full collar record from the actually controlled room;
all maps/old metadata are the SAME. No successful image-control assumption. -/
theorem produce_controlled_collar_shrink (B : CollarBundle X) (V : Set X)
    (hV : IsOpen V) (hCore : range (bundleCore B)⊆V) : Nonempty (ControlledCollarShrink B V) := by
  obtain ⟨R⟩ := produce_controlled_room B V hV hCore
  let p := B.selected
  let L := R.room
  let c : TwoSidedAttachingCollar B.P p.annular p.foot p.product p.cell p.overlap := {
    room := L
    embedding := actual_collar_embedding B.P p.annular p.foot p.product p.cell p.overlap L
    compact := actual_collar_compact B.P p.annular p.foot p.product p.cell p.overlap L
    chart_identity := collar_chart_identity B.P p.annular p.foot p.product p.cell p.overlap L
    zero_core := collar_zero_core B.P p.annular p.foot p.product p.cell p.overlap L
    old_torus_mark := collar_old_torus_mark B.P p.annular p.foot p.product p.cell p.overlap L
    cell_iff := collar_cell_iff B.P p.annular p.foot p.product p.cell p.overlap L
    frontier_iff := collar_frontier_iff B.P p.annular p.foot p.product p.cell p.overlap L
    frontier_range := collar_frontier_range B.P p.annular p.foot p.product p.cell p.overlap L
    radial_recovery := collar_radial_recovery B.P p.annular p.foot p.product p.cell p.overlap L
    circle_recovery := collar_circle_recovery B.P p.annular p.foot p.product p.cell p.overlap L
    normal_recovery := collar_normal_recovery B.P p.annular p.foot p.product p.cell p.overlap L
    parameter_left := collar_parameter_left B.P p.annular p.foot p.product p.cell p.overlap L
    parameter_right := collar_parameter_right B.P p.annular p.foot p.product p.cell p.overlap L
  }
  exact ⟨{
    collar := c
    eps_lt := R.eps_lt
    eta_lt := R.eta_lt
    agreement := fun _ => rfl
    image_in := R.image_in }⟩

theorem controlledCollarShrinkTarget_holds : controlledCollarShrinkTarget := by
  intro X _ _ _ _ B V hV hCore
  exact produce_controlled_collar_shrink B V hV hCore

end Poincare4D.ActualOriginalFiniteCollars
#print axioms Poincare4D.ActualOriginalFiniteCollars.controlledCollarShrinkTarget_holds
