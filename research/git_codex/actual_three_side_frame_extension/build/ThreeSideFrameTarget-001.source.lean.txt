import Poincare4D.SquareThreeSideStraightening
import ClosedPatchTarget

/-! The literal three gluing sides of the existing closed twist rectangle.
The family topology is expressed by joint evaluation and inverse evaluation,
as required for the actual normal-coordinate consumer. No extension input. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualThreeSideFrameExtension
open Set Topology

abbrev Rectangle := ClosedBoundaryTwistPatch.rectangle

def ThreeSides : Set Rectangle :=
  {q | q.val.1 = 0 ∨ q.val.2 = 2 ∨ q.val.1 = 1}

abbrev Side := ThreeSides

def retractionTarget : Prop :=
  ∃ r : Rectangle → Side, Continuous r ∧ ∀ q : Side, r q.val = q

def frameExtensionTarget : Prop :=
  ∀ f : Side → (ℂ ≃L[ℝ] ℂ),
    Continuous (fun p : Side × ℂ => f p.1 p.2) →
    Continuous (fun p : Side × ℂ => (f p.1).symm p.2) →
    ∃ F : Rectangle → (ℂ ≃L[ℝ] ℂ),
      Continuous (fun p : Rectangle × ℂ => F p.1 p.2) ∧
      Continuous (fun p : Rectangle × ℂ => (F p.1).symm p.2) ∧
      ∀ q : Side, F q.val = f q

end Poincare4D.ActualThreeSideFrameExtension
#print axioms Poincare4D.ActualThreeSideFrameExtension.retractionTarget
#print axioms Poincare4D.ActualThreeSideFrameExtension.frameExtensionTarget
