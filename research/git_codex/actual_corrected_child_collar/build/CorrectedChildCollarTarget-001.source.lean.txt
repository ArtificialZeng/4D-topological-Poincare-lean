import Poincare4D.FiniteChildOuterCollar
import Poincare4D.FiniteCorrectedOuterMark

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCorrectedChildCollar
open Set Metric Topology Function
open GlobalSelfPlumbing (Plane normalRadius)
open FiniteKinkPorts (OuterTorus)
open unitInterval

/-- The complete original parameter space remains closed in normal direction. -/
def initialStrip (n : ℕ) : Set (OuterTorus n × I) := {p | (p.2 : ℝ) < 1}

/-- Only the strict normal interior is used for the seam-interior chart. -/
def strictStrip (n : ℕ) : Set (OuterTorus n × I) :=
  {p | ‖(p.1.2 : Plane)‖ < normalRadius ∧ (p.2 : ℝ) < 1}

def actualCorrectedChildCollarTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool),
    ∃ C : C(OuterTorus n × I, FiniteKinkPlumbing.Space sign),
      (∀ a t, C (a,t) = FiniteChildOuterCollar.collar sign
        (FiniteCorrectedOuterMark.markingTwist sign a,t)) ∧
      IsClosedEmbedding C ∧
      (∀ a, C (a,0) = FiniteCorrectedOuterMark.correctedMark sign a) ∧
      IsOpen (C '' initialStrip n) ∧
      IsOpen (C '' strictStrip n) ∧
      IsOpenEmbedding (fun p : strictStrip n => C p.val) ∧
      (∀ p, C p ∈ range (FiniteCorrectedOuterMark.correctedMark sign) ↔ p.2 = 0)

end Poincare4D.ActualCorrectedChildCollar
