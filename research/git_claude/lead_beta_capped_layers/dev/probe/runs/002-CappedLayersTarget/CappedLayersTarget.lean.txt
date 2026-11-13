import BetaGeneralAdapter

/-! LEAD-CL-BETA-CUTS frozen producer statements. Statements only; no proof here.
The capped-layer producer is stated on the ACTUAL frozen β objects, in exactly the
form consumed by `BetaLocalization.actualBetaRecognition_of_layers`. Its remaining
inputs (model equation, `InteriorConditions`, and the frozen B8 package
`betaSphereControlTarget`) are named hypotheses, not proved here. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BetaCappedLayers
open Poincare4D.BetaLocalization

/-- Producer of cofinal capped layers for actual D(β), from B8 sphere control. -/
def cappedLayersTarget : Prop :=
  ∀ {L : FiniteBranchingPlumbingTower.LevelTree} {D : PlacementContract.SBDefiningData L}
    (B : ActualBetaDesign.BetaPresentation D) {Y : Type} [MetricSpace Y]
    (r : B.Space ≃ₜ Y) (X : Type) [MetricSpace X] (m : X ≃ₜ D.Retained) (q : C(X,Y)),
    (∀ x, q x = ActualBetaDesign.realizedBetaMap B r (m x)) →
    InteriorConditions q (m ⁻¹' B.Interior) →
    ActualBetaDesign.betaSphereControlTarget B →
    Nonempty (InteriorLayers q (m ⁻¹' B.Interior) (m ⁻¹' range B.collar))

/-- Literal frozen actual β recognition with the capped-layer input discharged. -/
def actualBetaRecognitionFromControlTarget : Prop :=
  ∀ {L : FiniteBranchingPlumbingTower.LevelTree} {D : PlacementContract.SBDefiningData L}
    (B : ActualBetaDesign.BetaPresentation D) {Y : Type} [MetricSpace Y]
    (r : B.Space ≃ₜ Y) (X : Type) [MetricSpace X] (m : X ≃ₜ D.Retained) (q : C(X,Y)),
    (∀ x, q x = ActualBetaDesign.realizedBetaMap B r (m x)) →
    InteriorConditions q (m ⁻¹' B.Interior) →
    ActualBetaDesign.betaSphereControlTarget B →
    ActualBetaDesign.actualBetaRecognitionTarget B r
end Poincare4D.BetaCappedLayers
