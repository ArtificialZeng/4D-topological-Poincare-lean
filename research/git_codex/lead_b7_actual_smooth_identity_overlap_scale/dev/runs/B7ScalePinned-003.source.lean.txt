import B7ScaleOverlap
import CylinderPieces

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContDiff
namespace Poincare4D.B7IdentityScale

open FiniteBranchingPlumbingTower (LevelTree rootVertex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open B7Thinning B7RetainedScale B7OuterCollar
open B7AngularRepair (Rooms)
open DifferentialGeometry.Topology

variable {Q : LevelTree}

/-- The pin fixes the original real cylinder, including its time
parameter. This is an exact read of the accepted finite plumbing flow. -/
theorem pinned_cylinderPoint (G : GeometricTower Q 3) (pin : BlockPin G)
    (p : RootPositive Q) (t : unitInterval) :
    cylinderPoint G p t = FiniteKinkRetraction.homotopyFun (RootSign Q) (unitInterval.symm t,p.val) := by
  have h : rootSpine G = BlockSpineInstances.blockSpine (RootSign Q) := pin 0 (rootVertex Q)
  unfold cylinderPoint
  dsimp only
  rw [h]
  rfl

theorem pinned_height (G : GeometricTower Q 3) (pin : BlockPin G)
    (p : RootPositive Q) (t : unitInterval) :
    BlockSpineConstruction.height (RootSign Q) (cylinderPoint G p t) = t.val := by
  rw [pinned_cylinderPoint G pin]
  exact BlockSpineConstruction.height_product (RootSign Q) p t

variable {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k} (A : Band W k E)

/-- The patched image is the same pinned original flow at the exact
rescaled height. The collar-to-flow coordinate transition is a separate read. -/
theorem pinned_output (G : GeometricTower Q 3) (pin : BlockPin G) (τ : ℝ)
    (b : baseWindow A τ) (t : unitInterval) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    rootMap A hc hc' G (cylinderPoint G (pointOf A τ b) t) =
      rootIn Q (FiniteKinkRetraction.homotopyFun (RootSign Q)
        (unitInterval.symm (constTime c hc.le hc'.le t),(pointOf A τ b).val)) := by
  rw [native_formula A G τ b t hc hc']
  change rootIn Q (cylinderPoint G (pointOf A τ b) (constTime c hc.le hc'.le t)) = _
  rw [pinned_cylinderPoint G pin]

/-- The old actual metric read. Only its values on the open real
base window occur in the original native overlap. -/
def oldMetricRead (τ : ℝ) (v : ℝ × ℂ) : ℝ := by
  classical
  exact if h : v ∈ baseWindow A τ then (OldScale Q).scale (pointOf A τ ⟨v,h⟩) else 0

theorem old_metric_read (τ : ℝ) (b : baseWindow A τ) :
    oldMetricRead A τ b.val = (OldScale Q).scale (pointOf A τ b) :=
  dite_eq_left b.property

theorem old_metric_smooth_iff (τ : ℝ) (u : CylinderCoords) (hu : u.2 ≠ 0) :
    ContDiffAt ℝ ∞ (verticalFormula (oldMetricRead A τ)) u ↔
      ContDiffAt ℝ ∞ (oldMetricRead A τ) u.1 :=
  ⟨scale_contDiffAt_of_vertical hu,vertical_contDiffAt⟩

theorem old_metric_image_height {η : ℝ} (hη : 0 < η)
    (A : Band (chooseOuter (I := I) hη) k E) (G : GeometricTower Q 3) (pin : BlockPin G)
    (τ : ℝ) (b : baseWindow A τ) (t : unitInterval) :
    let p := pointOf A τ b
    let t' := newTime p t
    B7OuterCollar.rootMap (chooseOuter (I := I) hη) G (cylinderPoint G p t) =
      rootIn Q (cylinderPoint G p t') ∧
      BlockSpineConstruction.height (RootSign Q) (cylinderPoint G p t') =
        (verticalFormula (oldMetricRead A τ) (b.val,t.val)).2 := by
  dsimp only
  have hp := pointOf_identity A τ b
  refine ⟨B7OuterCollar.root_on_identityRoom _ G k _ t hp,?_⟩
  rw [pinned_height G pin]
  change (replacement (rootRooms Q)).scale (pointOf A τ b) * t.val =
    t.val * oldMetricRead A τ b.val
  rw [scale_eq_metric_on_identityRoom hη k _ hp,old_metric_read A τ b,mul_comm]

end Poincare4D.B7IdentityScale
