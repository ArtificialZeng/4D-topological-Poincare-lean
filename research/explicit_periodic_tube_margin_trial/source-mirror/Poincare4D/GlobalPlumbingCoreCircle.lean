import Poincare4D.GlobalPlumbingCore
import Poincare4D.PinchedConvexCore

/-!
The actual global plumbing core, with its proved exact double fiber, is an
instance of the compact convex pinched-source construction. This compares
the actual core to its actual marked connector circle, with no geometric
identification or homotopy assertion assumed as input.
-/

noncomputable section

namespace Poincare4D.GlobalPlumbingCoreCircle

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingCore

abbrev CoreImage (negative : Bool) := Set.range (core negative)

instance (negative : Bool) : CompactSpace (CoreImage negative) :=
  isCompact_iff_compactSpace.mp (isCompact_core_image negative)

def coreImageMap (negative : Bool) : C(SourceDisk, CoreImage negative) :=
  ⟨fun x => ⟨core negative x, ⟨x, rfl⟩⟩, (continuous_core negative).subtype_mk _⟩

def pinchData (negative : Bool) :
    PinchedConvexCore.Data SourceDisk (CoreImage negative) where
  convex := convex_closedBall (0 : Plane) 3
  map := coreImageMap negative
  surjective y := by
    obtain ⟨x, hx⟩ := y.2
    exact ⟨x, Subtype.ext hx⟩
  first := sourceCenter false
  second := sourceCenter true
  first_ne_second := sourceCenter_ne
  fiber_eq_iff x y := by
    change (⟨core negative x, ⟨x, rfl⟩⟩ : CoreImage negative) =
      ⟨core negative y, ⟨y, rfl⟩⟩ ↔ _
    rw [Subtype.ext_iff]
    exact core_eq_iff negative x y

/-- The marked circle is the actual image of the straight connector between
the two hole centers, with its endpoints identified by the actual quotient. -/
def circleLoop (negative : Bool) : C(loopCircle, CoreImage negative) :=
  (pinchData negative).circleLoop

theorem circleLoop_isClosedEmbedding (negative : Bool) :
    IsClosedEmbedding (circleLoop negative) :=
  (pinchData negative).circleLoop_isClosedEmbedding

theorem exists_circle_strong_retraction (negative : Bool) :
    ∃ r : C(CoreImage negative, loopCircle),
      (∀ z, r (circleLoop negative z) = z) ∧
      ∃ H : (ContinuousMap.id (CoreImage negative)).Homotopy
        ((circleLoop negative).comp r),
        ∀ t z, H (t, circleLoop negative z) = circleLoop negative z :=
  (pinchData negative).exists_circle_strong_retraction

def homotopyEquivCircle (negative : Bool) : CoreImage negative ≃ₕ loopCircle :=
  (pinchData negative).homotopyEquivCircle

end Poincare4D.GlobalPlumbingCoreCircle
