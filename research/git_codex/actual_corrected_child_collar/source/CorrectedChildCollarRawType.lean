import CorrectedChildCollarTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCorrectedChildCollar
open Set Metric Topology Function
open GlobalSelfPlumbing (Plane normalRadius)
open FiniteKinkPorts (OuterTorus)
open unitInterval

def actualCorrectedChildCollarRawType : Prop :=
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

example : actualCorrectedChildCollarRawType = actualCorrectedChildCollarTarget := rfl
end Poincare4D.ActualCorrectedChildCollar
