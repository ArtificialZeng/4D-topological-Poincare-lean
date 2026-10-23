import BlockPortCollapseMain
import StageConnectingGeometry
import DifferentialGeometry.Topology.Homotopy.ClosedCoverHomotopy
import DifferentialGeometry.Topology.Manifold.Attachment.AdjunctionSeparation

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTwoBlockRelativeCollapse
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homotopy
open ActualReembeddingContract ActualBlockPortRelativeCollapse CoreFramedTubeBridge

abbrev TwoBlock {n m : ℕ} (sign : Fin n → Bool) (childSign : Fin m → Bool) (k : Fin n) :=
  AdjunctionSpace (FiniteCorrectedOuterMark.correctedMark childSign)
    (explicitAttachMap sign (fun _ => m) k)

def pairSpine {n m : ℕ} (sign : Fin n → Bool) (childSign : Fin m → Bool) (k : Fin n) :
    Set (TwoBlock sign childSign k) :=
  (adjunctionLower (i := FiniteCorrectedOuterMark.correctedMark childSign)
    (explicitAttachMap sign (fun _ => m) k)) '' portSpine sign k ∪
  (adjunctionCell (FiniteCorrectedOuterMark.correctedMark childSign)
    (explicitAttachMap sign (fun _ => m) k)) '' range (FiniteKinkCore.coreDisk childSign)

/-- Original whole solid-torus attachment, not a replaced two-core model. -/
def actualTwoBlockRelativeCollapseTarget : Prop :=
  ∀ (n m : ℕ) (sign : Fin n → Bool) (childSign : Fin m → Bool) (k : Fin n),
    Nonempty (StrongDeformationRetract (pairSpine sign childSign k))

end Poincare4D.ActualTwoBlockRelativeCollapse
