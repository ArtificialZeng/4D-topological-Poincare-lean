import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SelectedMixedWhitneyFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SingleCancellation4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual selected mixed Whitney supports and their fixed compact envelopes.
Only an individual localized cancellation rule, on states prepared for this
chosen geometric system, remains as the Casson residual. Both the inner
finite descent and the outer locally finite iteration are proved. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section FixedSupports
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
  {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
  {D : Stage3MixedWhitneyArcs S}
  (T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η))

abbrev p1aPreparedInitialState : Stage2BalancedDETData P (p1aPreparedCassonRadius η) :=
  S.weakenForCasson (p1aPreparedBalancedRadius_le_casson η)

def Stage3SelectedMixedWhitneyFamily.pairSupport
    (p : Stage3ActivePair (p1aPreparedInitialState (S := S))) : Set M :=
  ⋃ k ∈ {k : D.κ | (D.pair k).disc = p.1.1 ∧ (D.pair k).sphere = p.1.2}, T.carrier k

/-- All local supports associated to one initial active mixed pair lie
within the controlled radius of that pair's original sheet carriers. -/
theorem Stage3SelectedMixedWhitneyFamily.pairSupport_track
    (p : Stage3ActivePair (p1aPreparedInitialState (S := S))) (x : M)
    (hx : x ∈ T.pairSupport p) :
    ∃ y ∈ Stage3PairCarrier (p1aPreparedInitialState (S := S)) p,
      dist (r x) (r y) ≤ p1aPreparedCassonRadius η (r x) := by
  obtain ⟨k,hk,hxk⟩ := Set.mem_iUnion₂.mp hx
  let y := D.discArc k (Stage3MixedWhitneyArcs.endParam false)
  have hyArc : y ∈ Set.range (D.discArc k) := ⟨_,rfl⟩
  have hyT := T.image_subset_carrier k (Or.inl hyArc)
  have hyOrig : y ∈ Stage3PairCarrier (p1aPreparedInitialState (S := S)) p := by
    apply Or.inl
    apply Or.inl
    have hy := D.discArc_sub k hyArc
    exact hk.1 ▸ hy
  exact ⟨y,hyOrig,(T.carrier_small k x hxk y hyT).le.trans
    (chainControlRadius_le_self _ (by omega) (r x))⟩

/-- No carrier selection, compactness, propagation radius or schedule
is a remaining hypothesis. This Prop is the one-step geometric operation
inside the chosen actual Whitney system. Its reachable-state predicate
must preserve the fixed compact envelopes and all previously clean pairs. -/
def Stage3SelectedMixedWhitneyFamily.SingleCancellationRule : Prop :=
  let S₀ := p1aPreparedInitialState (S := S)
  let E := stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier
  ∃ good : Stage2BalancedDETData P (p1aPreparedCassonRadius η) → Prop,
    good S₀ ∧
    (∀ S', good S' → ∀ i, Stage3InitialCarrier S' i ⊆ E i) ∧
    ∀ (p : Stage3ActivePair S₀) (S' : Stage2BalancedDETData P (p1aPreparedCassonRadius η)),
      good S' → ¬ S'.pairClean p.1.1 p.1.2 →
      ∃ T' : Stage2BalancedDETData P (p1aPreparedCassonRadius η), good T' ∧
        (T'.excessMixed p.1.1 p.1.2).ncard < (S'.excessMixed p.1.1 p.1.2).ncard ∧
        (∀ i j, S'.pairClean i j → T'.pairClean i j) ∧
        (∀ i, Disjoint (T.pairSupport p) (E i) → T'.F₁ i = S'.F₁ i ∧ T'.G₁ i = S'.G₁ i)

theorem Stage3SelectedMixedWhitneyFamily.exists_single_cancellation
    (h : T.SingleCancellationRule) :
    Nonempty (Stage3SingleMixedCancellation (p1aPreparedInitialState (S := S))) := by
  obtain ⟨hE_cpt,hE_lf,_,_,_⟩ := T.control_envelopes (p1aPreparedCassonRadius η)
    (stage3WhitneySourceRadius_le_twoHop _) (fun _ => le_rfl)
  obtain ⟨good,hInit,hCarrier,hCancel⟩ := h
  exact ⟨{
    E := stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier
    E_cpt := hE_cpt
    E_lf := hE_lf
    U := T.pairSupport
    U_track := T.pairSupport_track
    good := good
    initial := hInit
    carrier_sub := hCarrier
    cancelOne := hCancel }⟩

end FixedSupports

/-- Remaining Casson geometry on the actual small, oriented and framed
Whitney family selected by the new input-scale producer. -/
def P1ACassonPreparedSingleCancellationHyp : Prop :=
  ∀ (η : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
    {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
    {D : Stage3MixedWhitneyArcs S}
    (T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η)),
    T.SingleCancellationRule

theorem p1a_casson_geometric_fine_of_prepared_single
    (h : P1ACassonPreparedSingleCancellationHyp)
    (η : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι) :
    Nonempty (Stage3CassonGeometricData P (p1aPreparedCassonRadius η)) := by
  obtain ⟨S,D,⟨T⟩⟩ := exists_p1a_initial_mixed_whitney_family P η (fun _ => le_rfl)
  obtain ⟨Q⟩ := T.exists_single_cancellation (h η T)
  obtain ⟨plan⟩ := stage3_iteration_plan_of_single_mixed_cancellation Q
  exact stage3_casson_geometric_of_iteration_plan (p1aPreparedInitialState (S := S)) plan

#print axioms Stage3SelectedMixedWhitneyFamily.pairSupport_track
#print axioms Stage3SelectedMixedWhitneyFamily.exists_single_cancellation
#print axioms p1a_casson_geometric_fine_of_prepared_single
end Poincare4DModern.Core
