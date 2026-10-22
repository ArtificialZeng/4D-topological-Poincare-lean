import CanonicalCellSphere
import Mathlib.LinearAlgebra.CrossProduct

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.CanonicalSphereArcNormal
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

/-- The literal ambient velocity of the same original sphere curve. -/
def ambientVelocity (γ : ℝ → CellBoundary 3) (t : ℝ) : E3 :=
  mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E3) (fun q => (γ q).val) t 1

/-- Canonical outward-radial cross velocity, with no second normalization. -/
def canonicalAmbientNormal (γ : ℝ → CellBoundary 3) (t : ℝ) : E3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp (γ t).val)
    (WithLp.ofLp (ambientVelocity γ t)))

/-- Raw original sphere-curve producer. Regularity is required ONLY on the
closed unit interval. The section, native continuity, oriented inclusion
identity and independent pair are outputs, with no successful lift/frame input. -/
def canonicalSphereArcNormalTarget : Prop :=
  ∀ (γ : ℝ → CellBoundary 3),
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ →
    (∀ t ∈ Icc (0 : ℝ) 1, Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t)) →
    ∃ ν : (t : ℝ) → TangentSpace 𝓘(ℝ,E2) (γ t),
      Continuous (fun t : ℝ => (⟨γ t,ν t⟩ : TangentBundle 𝓘(ℝ,E2) (CellBoundary 3))) ∧
      (∀ t, mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3)
        (γ t) (ν t) = canonicalAmbientNormal γ t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        LinearIndependent ℝ ![mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t 1,ν t]

end Poincare4D.CanonicalSphereArcNormal
