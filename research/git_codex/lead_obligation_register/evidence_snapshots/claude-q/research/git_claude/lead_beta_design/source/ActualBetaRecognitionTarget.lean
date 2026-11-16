import ActualBetaDecomposition
import Poincare4D.RelativeSphereShrinking
import Mathlib.Topology.Maps.Proper.Basic

/-! UNPROVED per-presentation targets. Supplying a metric realization of the
quotient is not supplying recognition of its domain. No target is a theorem. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped OnePoint
namespace Poincare4D.ActualBetaDesign
open FiniteBranchingPlumbingTower PlacementContract
universe v
variable {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentation D)

/-- The geometry must protect the WHOLE supplied collar from every augmented gap. -/
def betaCollarSeparationTarget : Prop := Disjoint (range B.collar) B.support

/-- A metric realization of the explicit quotient, not an X-to-standard-handle map. -/
def realizedBetaMap {Y : Type v} [MetricSpace Y] (r : B.Space ≃ₜ Y) : C(D.Retained,Y) :=
  ⟨fun x => r (B.q x),r.continuous.comp B.q.continuous⟩

/-- Link 7, UNPROVED. No universal assertion that an arbitrary `BetaPresentation`
has this property. The actual Φ(S(T)) producer and its control are still missing. -/
def actualBetaRecognitionTarget {Y : Type v} [MetricSpace Y] (r : B.Space ≃ₜ Y) : Prop :=
  IsProperMap (realizedBetaMap B r) ∧
    CollarEndpoint.RelativeMajorantApproximation (realizedBetaMap B r) (range B.collar)

/-- Canonical sphere map after geometric sphere identifications are supplied. -/
def betaSphereMap (s : OnePoint B.Interior ≃ₜ DiagramSphere)
    (t : B.SphereQuotient ≃ₜ DiagramSphere) : C(DiagramSphere,DiagramSphere) :=
  ⟨fun x => t (B.sphereQ (s.symm x)),
    t.continuous.comp (B.sphereQ.continuous.comp s.symm.continuous)⟩

/-- UNPROVED geometric sphere-control package. Its quotient sphere recognition
must come from actual α / Theorem 8.3, not from the β conclusion. The closed
regular set protects infinity and all interior points of the supplied collar.
This package alone does not state the missing whole-pair decompactification lemma. -/
def betaSphereControlTarget : Prop :=
  ∃ (s : OnePoint B.Interior ≃ₜ DiagramSphere)
    (t : B.SphereQuotient ≃ₜ DiagramSphere),
    (∀ δ : ℝ, 0 < δ → (LargeFiberValues (betaSphereMap B s t) δ).Finite) ∧
    IsNowhereDense (SingularValues (betaSphereMap B s t)) ∧
    ∃ C : Set DiagramSphere, IsClosed C ∧ Disjoint C (SingularValues (betaSphereMap B s t)) ∧
      betaSphereMap B s t (s ∞) ∈ C ∧
      ∀ x : B.Interior, x.val ∈ range B.collar → betaSphereMap B s t (s ↑x) ∈ C

end Poincare4D.ActualBetaDesign
