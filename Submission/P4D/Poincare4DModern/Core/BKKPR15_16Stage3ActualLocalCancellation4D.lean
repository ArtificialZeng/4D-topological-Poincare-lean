import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PreparedLocalCancellation4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SelectedActualWhitneyFamily4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The remaining single move is on the selected actual Whitney family
with its certified inner genericity, not an arbitrary abstract collar
and immersed-disc package. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Remaining Casson geometry on the actual small, oriented and framed
Whitney family selected by the new input-scale producer. -/
def P1ACassonPreparedActualCancellationHyp : Prop :=
  ∀ (η : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
    {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
    {D : Stage3MixedWhitneyArcs S}
    (T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η)),
    T.actualInnerGenericity → T.SingleCancellationRule

theorem p1a_casson_geometric_fine_of_prepared_actual
    (h : P1ACassonPreparedActualCancellationHyp)
    (η : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι) :
    Nonempty (Stage3CassonGeometricData P (p1aPreparedCassonRadius η)) := by
  obtain ⟨S,D,T,hT,_⟩ := exists_p1a_initial_mixed_whitney_family_with_actual_probes P η (fun _ => le_rfl)
  obtain ⟨Q⟩ := T.exists_single_cancellation (h η T hT)
  obtain ⟨plan⟩ := stage3_iteration_plan_of_single_mixed_cancellation Q
  exact stage3_casson_geometric_of_iteration_plan (p1aPreparedInitialState (S := S)) plan

#print axioms p1a_casson_geometric_fine_of_prepared_actual
end Poincare4DModern.Core
