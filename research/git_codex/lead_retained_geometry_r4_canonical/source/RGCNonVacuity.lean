import RGCActualBetaWitness
import RGCBetaDirect
import RGCPort

/-!
# T3 (Part 2): Compiled Non-Vacuity & Explicit-Atlas Instantiations of Every Migrated Consumer

Instantiates EVERY migrated R4 consumer statement from `RGCConsumers.lean` and re-proved theorem
from `RGCConsumerTheorems.lean` / `RGCBetaDirect.lean` on the canonical explicit-atlas actual data
(`ActualStableStage.definingData T hT`, `RGXActual.retainedGeometryR4_explicit hT`, and
`actualGeometricTower5 Q hQ`), with concrete ground-term specialization to `JointAssociation.unary`
and `JointAssociation.unaryOrdered`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped OnePoint ContinuousMap

namespace Poincare4D.R4NonVacuity
open FiniteBranchingPlumbingTower PlacementContractR3 PlacementContractR4
open CoreCassonTarget (NoTerminalVertices)
open ActualStableStage (definingData)
open ActualBetaDesignR4 JointAssociation JointAssociationR4

/-- Unconditional explicit-atlas `GeometricTower Q 5` for every nonterminal tree `Q`. -/
def actualGeometricTower5 (Q : LevelTree) (hQ : NoTerminalVertices Q) : GeometricTower Q 5 where
  nonterminal d v := hQ d.val v
  calibration := correctedCalibration
  spines := SpinesR3Assembly.finiteSpines Q 5
  smoothStage := ActualExplicitSeam.smoothStage Q 5

theorem nonempty_actualGeometricTower5 (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    Nonempty (GeometricTower Q 5) :=
  ⟨actualGeometricTower5 Q hQ⟩

/-- Concrete nonterminal tree `JointAssociation.unary`. -/
theorem unary_nonterminal : NoTerminalVertices unary :=
  fun _ _ => Nat.zero_lt_succ 0

/-- 1. Explicit-atlas `RetainedGeometryR4` + non-degenerate `BetaPresentationR4` for all nonterminal `T`. -/
theorem explicit_retained_and_beta (T : LevelTree) (hT : NoTerminalVertices T) :
    Nonempty (RetainedGeometryR4 (definingData T hT)) ∧
      Nonempty (BetaPresentationR4 (definingData T hT)) ∧
      (actualBetaPresentationR4 T hT).Unexplored.Nonempty ∧
      (actualBetaPresentationR4 T hT).support.Nonempty ∧
      (actualBetaPresentationR4 T hT).Interior.Nonempty ∧
      (actualBetaPresentationR4 T hT).design ≠ Set.univ := by
  refine ⟨retainedGeometryR4_explicit hT, nonempty_betaPresentationR4_explicit T hT,
    actualBetaPresentationR4_unexplored_nonempty T hT,
    actualBetaPresentationR4_support_nonempty T hT,
    actualBetaPresentationR4_interior_nonempty T hT, ?_⟩
  intro huniv
  obtain ⟨x, hx⟩ := actualBetaPresentationR4_unexplored_nonempty T hT
  exact hx (by change x.val ∈ (actualBetaPresentationR4 T hT).design; rw [huniv]; trivial)

/-- Concrete ground-term witness on `JointAssociation.unary`: explicit retained geometry,
explicit non-degenerate beta presentation, explicit 5-stage geometric tower, and ordered association. -/
theorem unary_explicit_data_nonempty :
    Nonempty (RetainedGeometryR4 (definingData unary unary_nonterminal)) ∧
      Nonempty (BetaPresentationR4 (definingData unary unary_nonterminal)) ∧
      Nonempty (GeometricTower unary 5) ∧
      Nonempty (OrderedAssociation unary) :=
  ⟨retainedGeometryR4_explicit unary_nonterminal,
   nonempty_betaPresentationR4_explicit unary unary_nonterminal,
   nonempty_actualGeometricTower5 unary unary_nonterminal,
   unaryOrdered_nonempty⟩

/-- 2. Instantiation of `BetaPresentationR4` proved theorems and target Props on `actualBetaPresentationR4`. -/
theorem explicit_beta_quotient_q (T : LevelTree) (hT : NoTerminalVertices T) :
    IsQuotientMap (actualBetaPresentationR4 T hT).q :=
  (actualBetaPresentationR4 T hT).quotient_q

theorem explicit_beta_endPoint_singleton (T : LevelTree) (hT : NoTerminalVertices T)
    (R : RetainedGeometryR4 (definingData T hT)) {y : (definingData T hT).K}
    (h : (actualBetaPresentationR4 T hT).compactQ ((definingData T hT).q R.endPoint.val) =
      (actualBetaPresentationR4 T hT).compactQ y) :
    (definingData T hT).q R.endPoint.val = y :=
  (actualBetaPresentationR4 T hT).compact_frontier_singleton
    ⟨R.endPoint.val, Or.inr R.endPoint.property, rfl⟩ h

theorem explicit_beta_sphere_infty_singleton (T : LevelTree) (hT : NoTerminalVertices T)
    {z : OnePoint (actualBetaPresentationR4 T hT).Interior}
    (h : (actualBetaPresentationR4 T hT).sphereQ z =
      (actualBetaPresentationR4 T hT).sphereQ (∞ : OnePoint _)) :
    z = ∞ :=
  (actualBetaPresentationR4 T hT).sphere_infty_singleton h

def explicit_betaCollarSeparationTarget (T : LevelTree) (hT : NoTerminalVertices T) : Prop :=
  betaCollarSeparationTargetR4 (actualBetaPresentationR4 T hT)

def explicit_betaRecognitionTarget (T : LevelTree) (hT : NoTerminalVertices T)
    {Y : Type} [MetricSpace Y] (r : (actualBetaPresentationR4 T hT).Space ≃ₜ Y) : Prop :=
  actualBetaRecognitionTargetR4 (actualBetaPresentationR4 T hT) r

def explicit_betaSphereControlTarget (T : LevelTree) (hT : NoTerminalVertices T) : Prop :=
  betaSphereControlTargetR4 (actualBetaPresentationR4 T hT)

def explicit_betaDesignIdentificationTarget (T : LevelTree) (hT : NoTerminalVertices T)
    {Φ Y : Type} [TopologicalSpace Φ] [TopologicalSpace Y]
    (designToY : C(Φ, Y))
    (designCollar : C(ThreadingContract.OpenCollar T (actualBetaPresentationR4 T hT).cut, Φ)) : Prop :=
  actualBetaDesignIdentificationTargetR4 (actualBetaPresentationR4 T hT) designToY designCollar

def explicit_betaToCommonQuotientTarget (T : LevelTree) (hT : NoTerminalVertices T)
    {N X Y : Type} [TopologicalSpace N] [TopologicalSpace X] [MetricSpace Y]
    {Q : LevelTree} {F : ThreadingContract.FramedTower N Q}
    (P : ThreadingContract.OpenCassonPlacement F X)
    (model : X ≃ₜ (definingData T hT).Retained)
    (qα : C(ThreadingContract.OpenHandle Q, Y)) : Prop :=
  actualBetaToCommonQuotientTargetR4 (actualBetaPresentationR4 T hT) P model qα

theorem explicit_beta_interior_iff (T : LevelTree) (hT : NoTerminalVertices T)
    {Y X : Type} [MetricSpace Y] [MetricSpace X]
    (r : (actualBetaPresentationR4 T hT).Space ≃ₜ Y)
    (m : X ≃ₜ (definingData T hT).Retained) (q : C(X, Y))
    (model_eq : ∀ x, q x = realizedBetaMapR4 (actualBetaPresentationR4 T hT) r (m x)) :
    BetaInteriorGeometryR4 (actualBetaPresentationR4 T hT) ↔
      BetaLocalization.InteriorConditions q (m ⁻¹' (actualBetaPresentationR4 T hT).Interior) :=
  geometry_iff_interiorConditions_r4 (actualBetaPresentationR4 T hT) r m q model_eq

/-- 3. Instantiation of `finiteInKR4` on `definingData T hT`: embedding into `R.regular` for
every `R : RetainedGeometryR4 (definingData T hT)` (inhabited by `retainedGeometryR4_explicit hT`). -/
theorem explicit_finiteInKR4_embedding (T : LevelTree) (hT : NoTerminalVertices T) (m : ℕ) :
    IsEmbedding (finiteInKR4 (definingData T hT) m) :=
  CorrectedPresentation.actual_finitePoint_embedding (definingData T hT) rfl m

theorem explicit_finiteInKR4_mem_regular (T : LevelTree) (hT : NoTerminalVertices T)
    (R : RetainedGeometryR4 (definingData T hT)) (m : ℕ) (x : PlacementContractR3.Stage T m) :
    finiteInKR4 (definingData T hT) m x ∈ R.regular := by
  rw [R.regular_eq]
  exact ActualOffLimitStage.finitePoint_mem_offLimit hT m x

/-- 4. Instantiation of `gapForR4`, `GeometricAssociationR4`, `MeetingR4`, `BranchBindingR4` on
explicit-atlas actual data (`definingData`, `retainedGeometryR4_explicit`, `unaryOrdered`). -/
def explicit_gapForR4 (T : LevelTree) (hT : NoTerminalVertices T)
    (j : ConnectedComponents (actualBetaPresentationR4 T hT).Unexplored) :
    Set (definingData T hT).Retained :=
  gapForR4 (actualBetaPresentationR4 T hT) j

theorem explicit_gapForR4_nonempty (T : LevelTree) (hT : NoTerminalVertices T) :
    Nonempty (ConnectedComponents (actualBetaPresentationR4 T hT).Unexplored) := by
  obtain ⟨x, hx⟩ := actualBetaPresentationR4_unexplored_nonempty T hT
  exact ⟨ConnectedComponents.mk ⟨x, hx⟩⟩

abbrev unaryGeometricAssociationType : Type :=
  GeometricAssociationR4 unaryOrdered (definingData unary unary_nonterminal)

abbrev unaryMeetingType (Y : Type) [MetricSpace Y] : Type :=
  MeetingR4 unaryOrdered (definingData unary unary_nonterminal) Y

abbrev unaryBranchBindingType (G : unaryGeometricAssociationType) {Y : Type} [MetricSpace Y]
    (M : unaryMeetingType Y) : Type :=
  BranchBindingR4 G M

theorem unary_meeting_design_instantiation {Y : Type} [MetricSpace Y] (M : unaryMeetingType Y) :
    actualBetaDesignIdentificationTargetR4 M.B M.f M.designCollar :=
  beta_design_instantiation_r4 M

/-- 5. Instantiation of `geometricAssociationProducerTargetR4` and
`jointAssociationMeetingProducerTargetR4` on the explicit-atlas `actualGeometricTower5 Q hQ`
(and end-to-end R4 Row 10 reduction on `ControlledSBPlacementR4 (actualGeometricTower5 Q hQ) C`). -/
def explicit_geometricAssociationProducerTarget (Q : LevelTree) (hQ : NoTerminalVertices Q)
    (S : SourcePlacementR4 (actualGeometricTower5 Q hQ)) : Prop :=
  geometricAssociationProducerTargetR4 S

def explicit_jointAssociationMeetingProducerTarget (Q : LevelTree) (hQ : NoTerminalVertices Q)
    (S : SourcePlacementR4 (actualGeometricTower5 Q hQ))
    {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
    {F : ThreadingContract.FramedTower N Q} (P : ThreadingContract.OpenCassonPlacement F X)
    (model : X ≃ₜ S.defining.Retained) : Prop :=
  jointAssociationMeetingProducerTargetR4 S P model

theorem explicit_row10_beta_common_of_meeting {N : Type} [TopologicalSpace N]
    (Q : LevelTree) (hQ : NoTerminalVertices Q)
    {F : ThreadingContract.FramedTower N Q} {C : AdmissibleCollar Q F.cut}
    (P : ControlledSBPlacementR4 (actualGeometricTower5 Q hQ) C)
    (B : RawStageComparison Q) (hf : FrameAgreement F B C)
    (hmeet : explicit_jointAssociationMeetingProducerTarget Q hQ P.source
      (P.toPlacement B hf) (Homeomorph.refl _)) :
    ∃ (O : OrderedAssociation P.source.tree) (Y : Type) (_ : MetricSpace Y)
      (M : MeetingR4 O P.source.defining Y)
      (cb : M.ConsumerBinding (P.toPlacement B hf) (Homeomorph.refl _)),
      actualBetaToCommonQuotientTargetR4 M.B (P.toPlacement B hf) (Homeomorph.refl _)
        (MeetingR4.ConsumerBinding.qAlpha M cb) :=
  controlledSBPlacementR4_beta_common_of_meeting P B hf hmeet

/-- Concrete unary verification that `RetainedGeometryR4 (definingData unary unary_nonterminal)`
is inhabited and every point of its `regular` set lies in the intrinsic locus (while never
demanding the reverse intrinsic equality). -/
theorem unary_retained_regular_sanity :
    ∃ R : RetainedGeometryR4 (definingData unary unary_nonterminal),
      IsOpen R.regular ∧ Nonempty R.regular ∧
        (definingData unary unary_nonterminal).Retained ⊆ R.regular ∧
        R.regular ⊆ {x : (definingData unary unary_nonterminal).K |
          ∃ c : OpenPartialHomeomorph (EuclideanHalfSpace 4) (definingData unary unary_nonterminal).K,
            x ∈ c.target} := by
  obtain ⟨R⟩ := retainedGeometryR4_explicit unary_nonterminal
  exact ⟨R, R.isOpen_regular, R.nonempty_regular, R.retained_subset_regular, R.regular_subset_intrinsic⟩

end Poincare4D.R4NonVacuity
