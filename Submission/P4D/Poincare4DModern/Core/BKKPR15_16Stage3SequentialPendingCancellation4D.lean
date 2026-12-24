import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ForeignWhitneyHits4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PendingPairBookkeeping4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PieceV3Handoff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A single pending-label cancellation on the actual selected, globally
compatible Whitney geometry. Full genericity and the global pairing and
iteration are proved, rather than leaving a universal inner-only rule. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Actual local geometric step over the globally selected Whitney family.
The source labels are the original two opposite-sign crossings and the
local move deletes exactly these. All global same-family preparation,
selection, cardinal descent and locally finite stabilization are compiled. -/
def P1ACassonSequentialPendingHyp : Prop :=
  ∀ (η : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
    {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
    {D : Stage3MixedWhitneyArcs S}
    (T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η)),
    T.actualWholeGenericity →
    (∀ k, {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      (T.framed k).wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite) →
    (∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 (T.framed k).wCore (T.framed l).wCore p q) →
    (∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      (T.framed k).wCore p = (T.framed l).wCore q →
      ∀ a : SheetDom ι, (T.framed k).wCore p ≠ sheetCore S.F₁ S.G₁ a) →
    (∀ k l j, k ≠ l → k ≠ j → l ≠ j →
      ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, ∀ u ∈ parabLens2D,
      (T.framed k).wCore p = (T.framed l).wCore q →
      (T.framed k).wCore p ≠ (T.framed j).wCore u) →
    (∀ k, (T.foreignHitSet k).Finite) →
    T.PendingLabelCancellationRule

theorem p1a_casson_geometric_fine_of_sequential_pending
    (h : P1ACassonSequentialPendingHyp) (η : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι) :
    Nonempty (Stage3CassonGeometricData P (p1aPreparedCassonRadius η)) := by
  obtain ⟨S,D,T,hWhole,hFinite,hWW,hClear,hTriple,hForeign⟩ :=
    exists_p1a_initial_sequential_whitney_family P η (fun _ => le_rfl)
  obtain ⟨Q⟩ := T.exists_single_cancellation
    (T.singleCancellation_of_pending (h η T hWhole hFinite hWW hClear hTriple hForeign))
  obtain ⟨plan⟩ := stage3_iteration_plan_of_single_mixed_cancellation Q
  exact stage3_casson_geometric_of_iteration_plan (p1aPreparedInitialState (η := η) (S := S)) plan

/-- The adopted V3 target with the fully selected global mixed-Whitney
construction and fixed source-label deletion. -/
theorem p1a_reduction_v3_sequential_pending
    (hCasson : P1ACassonSequentialPendingHyp)
    (hWhitney : P1AWhitneyCompletionHyp_piece)
    (hTorus : P1AStage4TorusAttachments_piece) : hP1A_v3 := by
  intro η_fill
  refine ⟨p1aPieceInputRadius η_fill,?_⟩
  intro M _ _ _ _ r K ι P
  obtain ⟨A⟩ := p1a_casson_geometric_fine_of_sequential_pending hCasson (stage4PieceRadius_A3 η_fill) P
  obtain ⟨Q,_,_,hCross,hAway⟩ := hWhitney η_fill P A
  exact ⟨Q.toOG,stage4_v3_of_piece_torus Q hCross hAway hTorus⟩

#print axioms p1a_casson_geometric_fine_of_sequential_pending
#print axioms p1a_reduction_v3_sequential_pending
end Poincare4DModern.Core
