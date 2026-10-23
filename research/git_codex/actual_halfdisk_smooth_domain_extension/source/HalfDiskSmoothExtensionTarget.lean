import HalfDiskOriginalConsumer
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualHalfDiskSmoothDomainExtension
open ActualHalfDiskLensCoordinates ActualLensEdgeExchange

/-- A fixed open neighborhood of the entire original closed upper half-disk. -/
def preservedStrip : Set ℂ := {z | -(1 / 2 : ℝ) < z.im}

/-- A genuine smooth global source modification, identity on the specified
open neighborhood. No injectivity or global retraction property is assumed. -/
def halfDiskSmoothDomainExtensionTarget : Prop :=
  ∃ R : ℂ → ℂ,
    ContDiff ℝ ∞ R ∧
    (∀ z, (R z).re = z.re) ∧
    (∀ z, -1 < (R z).im) ∧
    EqOn R id preservedStrip ∧
    IsOpen preservedStrip ∧ upperHalfDisk ⊆ preservedStrip ∧
    ContDiff ℝ ∞ (toLens ∘ R) ∧
    EqOn (toLens ∘ R) toLens preservedStrip ∧
    ContDiff ℝ ∞ (sigma ∘ toLens ∘ R) ∧
    EqOn (sigma ∘ toLens ∘ R) originalCoordinates preservedStrip

end Poincare4D.ActualHalfDiskSmoothDomainExtension
