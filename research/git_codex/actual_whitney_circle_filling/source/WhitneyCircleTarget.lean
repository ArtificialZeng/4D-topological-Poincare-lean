import Mathlib.Analysis.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Contractible

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped unitInterval

namespace Poincare4D.ActualWhitneyCircle
universe u

/-- Two actual embedded sheet arcs, meeting only at their shared endpoints.
Producing these arcs from intersection data is a separate obligation. -/
structure CleanArcPair (V : Type u) [TopologicalSpace V] where
  left : C(unitInterval,V)
  right : C(unitInterval,V)
  left_injective : Injective left
  right_injective : Injective right
  start : left 0 = right 0
  finish : left 1 = right 1
  cross : ∀ s t, left s = right t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)

/-- Read the horizontal coordinate on the unit circle as an interval time. -/
def circleTime (z : Circle) : unitInterval :=
  Set.projIcc 0 1 (by norm_num) (((z : ℂ).re+1)/2)

abbrev ClosedDisk := closedBall (0 : ℂ) 1

/-- The precise remaining boundary-frame extension question after an actual
oriented normal trivialization is supplied. It is not assumed to hold. -/
def BoundaryFrameExtends (γ : C(Circle,Circle)) : Prop :=
  ∃ F : C(ClosedDisk,Circle),
    ∀ z : Circle, F ⟨z.val,sphere_subset_closedBall z.property⟩ = γ z

/-- Raw T-circle target: an embedded circle with both exact arc traces and a
continuous disk in the SAME simply connected space. No immersion is claimed. -/
def whitneyCircleFillingTarget : Prop :=
  ∀ (V : Type u) [TopologicalSpace V] [T2Space V] [SimplyConnectedSpace V]
    (A : CleanArcPair V),
    ∃ c : C(Circle,V), IsClosedEmbedding c ∧
      (∀ z : Circle, c z = if 0 ≤ (z : ℂ).im then A.left (circleTime z)
        else A.right (circleTime z)) ∧
      range c = range A.left ∪ range A.right ∧
      ∃ D : C(ClosedDisk,V),
        ∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ = c z

/-- The obstruction is an actual homotopy class of the specified normalized
boundary section. Comparison with the relative Euler integer remains separate. -/
def boundaryFrameExtensionTarget : Prop :=
  ∀ γ : C(Circle,Circle), BoundaryFrameExtends γ ↔ γ.Nullhomotopic

/-- Frozen scope target. The generic-immersion and Whitney-section producers
needed for a full framed immersed Whitney disk are deliberately not claimed. -/
def whitneyCircleCoreTarget : Prop :=
  whitneyCircleFillingTarget.{u} ∧ boundaryFrameExtensionTarget

end Poincare4D.ActualWhitneyCircle
