import Poincare4D.FiniteKinkChildrenAttachment
import Poincare4D.FinitePinchedRecursion

/-! Actual paths in finite-kink blocks and their family adjunction.
The children may have independent counts, including zero. The disjoint
union of children is never assumed path connected: each individual child
is joined to the actual parent through its actual outer marking. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Poincare4D.FiniteKinkAttachmentPaths
open Set Topology ContinuousMap
open DifferentialGeometry.Topology
universe u v

instance blockPathConnected {n : ℕ} (sign : Fin n → Bool) :
    PathConnectedSpace (FiniteKinkPlumbing.Space sign) where
  nonempty := ⟨FiniteKinkFundamentalGroup.actualBasepoint sign⟩
  joined x y := by
    let e := FiniteKinkHomotopyType.homotopyEquivPinchedInterval sign
    exact ⟨(e.left_inv.some.evalAt x).symm.trans
      (((PathConnectedSpace.somePath (e x) (e y)).map e.invFun.continuous).trans
        (e.left_inv.some.evalAt y))⟩

def markingPoint (n : ℕ) : FiniteKinkPorts.OuterTorus n :=
  ((FiniteOuterCoordinates.circleCoordinate n).symm 0, GlobalPlumbingCore.normalZero)

variable {ι : Type u} {P : Type v} [TopologicalSpace P] [PathConnectedSpace P]
variable {count : ι → ℕ}

theorem joined_parent_to_child (sign : ∀ i, Fin (count i) → Bool)
    (f : ∀ i, C(FiniteKinkPorts.OuterTorus (count i), P))
    (p : P) (i : ι) (y : FiniteKinkPlumbing.Space (sign i)) :
    Joined (FiniteKinkMarkedAttachment.parentInclusion sign f p)
      (FiniteKinkMarkedAttachment.childInclusion sign f i y) := by
  have hp := (PathConnectedSpace.joined p (f i (markingPoint (count i)))).map
    (FiniteKinkMarkedAttachment.parentInclusion sign f).continuous
  have hc := (PathConnectedSpace.joined
    (FiniteKinkPlumbing.outerMark (sign i) (markingPoint (count i))) y).map
      (FiniteKinkMarkedAttachment.childInclusion sign f i).continuous
  rw [FiniteKinkMarkedAttachment.coherence] at hc
  exact hp.trans hc

theorem joined_parent_to_point (sign : ∀ i, Fin (count i) → Bool)
    (f : ∀ i, C(FiniteKinkPorts.OuterTorus (count i), P))
    (p : P) (q : FiniteKinkMarkedAttachment.Space sign f) :
    Joined (FiniteKinkMarkedAttachment.parentInclusion sign f p) q := by
  refine Quot.induction_on q ?_
  intro z
  cases z with
  | inl y => exact joined_parent_to_child sign f p y.1 y.2
  | inr x =>
      exact (PathConnectedSpace.joined p x).map
        (FiniteKinkMarkedAttachment.parentInclusion sign f).continuous

instance familyPathConnected (sign : ∀ i, Fin (count i) → Bool)
    (f : ∀ i, C(FiniteKinkPorts.OuterTorus (count i), P)) :
    PathConnectedSpace (FiniteKinkMarkedAttachment.Space sign f) where
  nonempty := ⟨FiniteKinkMarkedAttachment.parentInclusion sign f
    (Classical.choice (PathConnectedSpace.nonempty (X := P)))⟩
  joined x y := by
    let p : P := Classical.choice (PathConnectedSpace.nonempty (X := P))
    exact (joined_parent_to_point sign f p x).symm.trans
      (joined_parent_to_point sign f p y)

instance nextPathConnected {n : ℕ} (parentSign : Fin n → Bool)
    (count : Fin n → ℕ) (childSign : ∀ k, Fin (count k) → Bool) :
    PathConnectedSpace (FiniteKinkActualChildren.Next parentSign count childSign) :=
  familyPathConnected childSign (FiniteKinkActualChildren.attachMap parentSign count)

end Poincare4D.FiniteKinkAttachmentPaths
