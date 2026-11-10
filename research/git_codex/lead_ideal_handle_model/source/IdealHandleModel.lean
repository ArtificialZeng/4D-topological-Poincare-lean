import IdealAmbientLocalizationTarget
import DesignOpenCharts

/-! Explicit normalized open-handle and annular coordinates. Only membership
proofs needed by the definitions occur here; no recognition target is proved. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Metric
open Poincare4D.BingShrinking.Whitehead (Ambient)
open Poincare4D.ActualDesignOpenCharts (angleH)

/-- D^2_4 × int D^2_4, with the attaching boundary retained. -/
def handleSet : Set (ℂ × ℂ) := {z | ‖z.1‖ ≤ 4 ∧ ‖z.2‖ < 4}
abbrev Handle := ↥handleSet

def attachingRegion : Set Handle := {z | ‖(z : ℂ × ℂ).1‖ = 4}
/-- A relative-open collar of the attaching region; it uses all normal radii. -/
def collarRegion : Set Handle := {z | 3 < ‖(z : ℂ × ℂ).1‖}
def attachingCollar : Set Handle := {z | 7/2 < ‖(z : ℂ × ℂ).1‖}
def protectedCollar : Set Handle := {z | 7/2 ≤ ‖(z : ℂ × ℂ).1‖}

/-- The product of the two smaller closed disks, D'_3 × D'_1. -/
def typeIII : Set Handle := {z | ‖(z : ℂ × ℂ).1‖ ≤ 3 ∧ ‖(z : ℂ × ℂ).2‖ ≤ 1}

/-- The height is the normalized radial collar coordinate, not an extra handle coordinate. -/
def radial (t : ℝ) : ℝ := 1 + 3*t

def rawChart (X : Ambient) : ℂ × ℂ := (X.2.2, (radial X.2.1 : ℂ) * (angleH X.1 : ℂ))

/-- Only 0<t<1 and the open base frame are charted. The endpoints are not silently included. -/
def annularDomain : Set Ambient := {X | 0 < X.2.1 ∧ X.2.1 < 1 ∧ ‖X.2.2‖ < 4}
abbrev Annular := ↥annularDomain

def chart (X : Annular) : Handle := ⟨rawChart X, X.2.2.2.le, by
  change ‖(radial (X : Ambient).2.1 : ℂ) * (angleH (X : Ambient).1 : ℂ)‖ < 4
  rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by dsimp [radial]; have := X.2.1; linarith)]
  dsimp [radial]
  have := X.2.2.1
  linarith⟩

/-- The exact intended image; openness is proved in the sanity module. -/
def annularImage : Set Handle := {z | ‖(z : ℂ × ℂ).1‖ < 4 ∧ 1 < ‖(z : ℂ × ℂ).2‖}

/-- A stage tube restricted to the actual annular coordinate domain. -/
def handleTube (e : List Bool) (p : List Poincare4D.IdealDesign.Step) : Set Handle :=
  chart '' {X : Annular | (X : Ambient) ∈ Poincare4D.IdealDesign.piece4 e p}

end Poincare4D.IdealHandleModel
