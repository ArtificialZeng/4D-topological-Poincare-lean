import OutsideSheetMain
import FiniteConcaveCollarMain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPieceInverses
open Set Filter Topology
open scoped ContDiff

/-- A local inverse of the literal physical extension, at the original point.
This is NOT a claim of one smooth inverse across different corner pieces. -/
def SmoothInverseAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (a : E) : Prop :=
  ∃ e : OpenPartialHomeomorph E F, (e : E → F) = f ∧ a ∈ e.source ∧
    ContDiffAt ℝ ∞ e.symm (f a)

def boundaryPieceInverseTarget : Prop :=
  (∀ (c d : ℝ) (b : Bool) (p : ActualFiniteConcaveCollarPS.domain),
    ActualFiniteConcaveCollarPS.onPiece b (ActualFiniteConcaveCollarPS.raw p.val) →
    SmoothInverseAt (ActualFiniteConcaveCollarPS.extension c d b)
      (ActualFiniteConcaveCollarPS.raw p.val)) ∧
  (∀ (n : ℕ) (c d : ℝ) (b : Bool) (p : ActualFiniteOuterCornerPS.domain),
    ActualFiniteOuterCornerPS.onPiece b (ActualFiniteOuterCornerPS.raw p.val) →
    SmoothInverseAt (ActualFiniteOuterCornerPS.extension n c d b)
      (ActualFiniteOuterCornerPS.raw p.val)) ∧
  (∀ (n : ℕ) (b : Bool) (c : ℝ) (p : ActualFiniteOutsideSheetPS.domain n b),
    SmoothInverseAt (ActualFiniteOutsideSheetPS.physical n b c)
      (ActualFiniteOutsideSheetPS.raw p.val))

/-- The exact analytic consumer for closed-piece transitions. Physical equality
and continuity are retained explicitly, rather than smuggled into a PS claim. -/
def relativeTransitionTarget : Prop :=
  ∀ (f : ActualFiniteConcaveCollarPS.E → ℂ × ℂ)
    (g : ActualFiniteOutsideSheetPS.E → ℂ × ℂ)
    (T : ActualFiniteOutsideSheetPS.E → ActualFiniteConcaveCollarPS.E)
    (s : Set ActualFiniteOutsideSheetPS.E) (a : ActualFiniteOutsideSheetPS.E),
    a ∈ s → SmoothInverseAt f (T a) → ContDiffAt ℝ ∞ g a →
    ContinuousWithinAt T s a → (∀ x ∈ s, f (T x) = g x) → ContDiffWithinAt ℝ ∞ T s a
end Poincare4D.ActualBoundaryPieceInverses
