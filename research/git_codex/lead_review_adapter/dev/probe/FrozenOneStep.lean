import DesignOpenCharts
import IdealPathDesignTarget

/-!
LEAD-CX-ADAPTER I2, phase 1. Definitions and unproved propositions only.
The correction is in PARENT coordinates, after the child affine map. One shear
serves all ports of a node. Its support uses hosting blocks, not child tubes.
No declaration in this file asserts that a target holds.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.IdealAdapter

open Set Metric
open Poincare4D.ActualDesignOpenCharts
open Poincare4D.IdealDesign
open Poincare4D.BingShrinking.Whitehead (stageT)

abbrev TorusAmbient := Real.Angle × ℂ

/-- Closed cross-section block on which the exact correction is prescribed. -/
def childCore {n : ℕ} (k : Fin n) : Set ℂ :=
  closedBall (childA k) (2 * childC (n := n))

/-- Slightly larger, disjoint open hosting blocks for the cutoff. -/
def nodeSupport (n : ℕ) : Set ℂ :=
  ⋃ k : Fin n, ball (childA k) ((9 / 4 : ℝ) * childC (n := n))

/-- Required circle-valued rotation, pulled back through the child affine map. -/
def correctionPhase {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (Z : ℂ) : Circle :=
  childPhase sign k ((childC (n := n))⁻¹ • (Z - childA k)) *
    (angleH ((idealShift : ℝ) : Real.Angle))⁻¹

/-- Exact content needed of the supported one-node shear. -/
structure IsOneStepAdapter {n : ℕ} (sign : Fin n → Bool)
    (ℓ : ℂ → ℝ) (Ψ : TorusAmbient ≃ₜ TorusAmbient) : Prop where
  continuous_lift : Continuous ℓ
  apply_eq : ∀ x, Ψ x = (x.1 + ((ℓ x.2 : ℝ) : Real.Angle), x.2)
  phase_eq : ∀ k : Fin n, ∀ Z ∈ childCore k,
    angleH ((ℓ Z : ℝ) : Real.Angle) = correctionPhase sign k Z
  off_blocks : ∀ Z ∉ nodeSupport n, ℓ Z = 0
  boundary_collar : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 2 ∧ ∀ Z : ℂ, ρ ≤ ‖Z‖ → ℓ Z = 0
  preserves_frame : Ψ '' stageT = stageT
  factor : ∀ (k : Fin n) (x : TorusAmbient), x ∈ stageT →
    stepChart sign k x = Ψ (idealStep sign k x)
  source_eq : ∀ k : Fin n, (stepChart sign k).source = (idealStep sign k).source

/-- I2(a), UNPROVED: no valence bound, sign restriction, or lifting hypothesis. -/
def oneStepAdapterTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool),
    ∃ (ℓ : ℂ → ℝ) (Ψ : TorusAmbient ≃ₜ TorusAmbient), IsOneStepAdapter sign ℓ Ψ

end Poincare4D.IdealAdapter
