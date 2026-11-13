import ActualBetaRecognitionTarget

/-! β halves of link 5 and link 8. A T-only design quotient and actual marked
model comparison are still missing. These are definitions, not proved producers. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.ActualBetaDesign
open FiniteBranchingPlumbingTower PlacementContract ThreadingContract
universe u v
variable {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentation D)

/-- UNPROVED link 5 β half, matching the actual-alpha design proposal.
`Φ`, `designToY`, and `designCollar` must come from the SAME S,theta. The actual
embedding is an OUTPUT, not a free input. The representative equation covers
all Φ, not just the collar. No cross-overlay import is attempted. -/
def actualBetaDesignIdentificationTarget {Φ : Type u} [TopologicalSpace Φ]
    {Y : Type v} [TopologicalSpace Y] (designToY : C(Φ,Y))
    (designCollar : C(OpenCollar T B.cut,Φ)) : Prop :=
  ∃ g : C(Φ,D.Retained), IsEmbedding g ∧ range g = B.openDesign ∧
    (∀ x, g (designCollar x) = B.collar x) ∧
    ∃ r : B.Space ≃ₜ Y, ∀ z, r (B.q (g z)) = designToY z

/-- The literal β map on the same domain as the fixed placement. `model` is a
geometric model comparison, not a recognition X ≃ standard open handle. -/
def betaOnPlacement {N X : Type u} [TopologicalSpace N] [TopologicalSpace X]
    {Q : LevelTree} {F : FramedTower N Q} (_P : OpenCassonPlacement F X)
    (model : X ≃ₜ D.Retained) {Y : Type v} [MetricSpace Y] (r : B.Space ≃ₜ Y) : C(X,Y) :=
  ⟨fun x => realizedBetaMap B r (model x),
    (realizedBetaMap B r).continuous.comp model.continuous⟩

/-- UNPROVED β half of CommonQuotientInput for a fixed P and SAME actual qα,Y.
The caller does not supply the conclusion as a field. No α approximation or
normalization theorem is inferred. Exact full-collar matching is part of this
output obligation, not inferred from small approximation error. -/
def actualBetaToCommonQuotientTarget {N X : Type u} [TopologicalSpace N] [TopologicalSpace X]
    {Q : LevelTree} {F : FramedTower N Q} (P : OpenCassonPlacement F X)
    (model : X ≃ₜ D.Retained) {Y : Type v} [MetricSpace Y]
    (qα : C(OpenHandle Q,Y)) : Prop :=
  ∃ r : B.Space ≃ₜ Y,
    IsQuotientMap (betaOnPlacement B P model r) ∧
    IsProperMap (betaOnPlacement B P model r) ∧
    CollarEndpoint.RelativeMajorantApproximation (betaOnPlacement B P model r) (range P.collar) ∧
    ∀ x : OpenCollar Q F.cut, qα x.val = betaOnPlacement B P model r (P.collar x)

end Poincare4D.ActualBetaDesign
