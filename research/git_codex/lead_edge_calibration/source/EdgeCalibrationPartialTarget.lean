import EdgeCalibrationTarget
import Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps

/-! Frozen additional finite statements for the explicitly corrected comparison
and a limited normal-loop obstruction. Neither asserts the raw target or its negation. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.EdgeCalibration
open GlobalSelfPlumbing DifferentialGeometry.Topology
open FramingInvariant

def correctedAttach (s : Fin 1 → Bool) : C(FiniteKinkPorts.OuterTorus 1,Block s) :=
  CoreFramedTubeBridge.explicitAttachMap s (fun _ => 1) 0

def correctedRelation (s : Fin 1 → Bool) (x y : OneSource s) : Prop :=
  ∃ a : FiniteKinkPorts.OuterTorus 1,
    (x = Sum.inl (correctedAttach s a) ∧ y = Sum.inr (standardMark 1 a)) ∨
    (y = Sum.inl (correctedAttach s a) ∧ x = Sum.inr (standardMark 1 a))
abbrev CorrectedFilled (s : Fin 1 → Bool) := Quot (correctedRelation s)
def correctedParentMark (s : Fin 1 → Bool) (a : FiniteKinkPorts.OuterTorus 1) : CorrectedFilled s :=
  Quot.mk _ (Sum.inl (FiniteCorrectedOuterMark.correctedMark s a))
def CorrectedCalibrated (s : Fin 1 → Bool) : Prop :=
  ∃ e : CorrectedFilled s ≃ₜ Handle 1,
    ∀ a, e (correctedParentMark s a) = standardMark 1 a

/-- σ is quantified to record all four cases. Its twist is absent from the
corrected parent leg after replacing the child through its corrected marking. -/
def edgeCalibrationOneOneCorrectedTarget : Prop :=
  ∀ s σ : Fin 1 → Bool, CorrectedCalibrated s

def oneKinkCorrectionStatement : Prop :=
  ∀ σ : Fin 1 → Bool, FiniteCorrectedOuterMark.correction σ = if σ 0 then 2 else -2

def oneKinkCorrectionNonzeroStatement : Prop :=
  ∀ σ : Fin 1 → Bool, FiniteCorrectedOuterMark.correction σ ≠ 0

def normalLoopObstructionStatement : Prop :=
  ∀ (σ : Fin 1 → Bool) (a : ℝ) (ha : 0 < a) (har : a ≤ normalRadius),
    ¬ (normalRotationLoop normalRadius (FiniteCorrectedOuterMark.correction σ)
        (positivePoint normalRadius a ha har)).Homotopic
      (normalRotationLoop normalRadius 0 (positivePoint normalRadius a ha har))

/-- A normal-component disk extension of a constant positive parallel, with
no normal zeros, is an explicit restricted extension requirement. -/
abbrev BaseDisk := closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius 1)
def boundaryBase : C(loopCircle,BaseDisk) :=
  ⟨fun θ => ⟨((FiniteOuterCoordinates.circleCoordinate 1).symm θ).val,
    sphere_subset_closedBall ((FiniteOuterCoordinates.circleCoordinate 1).symm θ).property⟩,
    by fun_prop⟩
def diskExtensionObstructionStatement : Prop :=
  ∀ (σ : Fin 1 → Bool) (a : ℝ) (ha : 0 < a) (har : a ≤ normalRadius),
    ¬ ∃ f : C(BaseDisk,PuncturedDisk normalRadius),
      ∀ θ, f (boundaryBase θ) = FiniteCorrectedOuterMark.normalCircle σ
        (positivePoint normalRadius a ha har) θ

/-- A precise, sufficient comparison goal. It fixes the whole original parent
pointwise, so transfers its corrected outer marking. Not asserted necessary. -/
def RawCorrectedComparison (s σ : Fin 1 → Bool) : Prop :=
  ∃ E : OneOneFilled s σ ≃ₜ CorrectedFilled s,
    ∀ p : Block s, E (Quot.mk _ (Sum.inl p)) = Quot.mk _ (Sum.inl p)

def rawFromComparisonStatement : Prop :=
  ∀ s σ : Fin 1 → Bool, RawCorrectedComparison s σ → Calibrated s σ

end Poincare4D.EdgeCalibration
