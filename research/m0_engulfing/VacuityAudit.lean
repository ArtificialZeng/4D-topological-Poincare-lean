import DifferentialGeometry.Topology.Engulfing.Newman.Membrane.NewmanLocalAttachment

/-! These theorems diagnose the unmodified reference interface. Their proofs
are from an impossible dimension premise, not from four-dimensional geometry.
They must never be counted as four-dimensional engulfing progress. -/
namespace Poincare4D.M0Engulfing

open DifferentialGeometry.Topology.Engulfing

variable (M : Type*) [MetricSpace M] (q : ℕ)

theorem original_local_four_two_is_vacuous :
    localSkeletalAttachmentAt M 4 2 q := by
  intro E _ _ _ _ K L hK hLK hd g X U hX hU hdim
  omega

theorem original_problem_four_two_is_empty
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsEmpty (NewmanProblem E M 4 2 q) :=
  ⟨fun P => by have := P.codimension; omega⟩

theorem original_relative_four_two_is_vacuous :
    relativeNewmanAt M 4 2 q := by
  intro E _ _ _ P
  have := P.codimension
  omega

end Poincare4D.M0Engulfing
