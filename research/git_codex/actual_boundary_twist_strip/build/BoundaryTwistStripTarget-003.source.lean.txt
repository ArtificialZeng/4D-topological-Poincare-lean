import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ContDiff.Operations
import WindingTwists

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualBoundaryTwistStrip
open ActualIntegerFramingObstruction
abbrev Plane := ℝ × ℝ
abbrev Four := Fin 4→ℝ

def stripModel (p : Plane) : Four :=
  ![p.1,p.2*Real.sin (2*Real.pi*p.1),p.2*Real.cos (2*Real.pi*p.1),
    p.2^2-p.2*Real.sin (2*Real.pi*p.1)/2]
def baseline (p : Plane) : Four := ![p.1,0,p.2,p.2^2]
def sheet : Set Four := {x | x 2=0 ∧ x 3=0}
def normalModel (p : Plane) : Plane := ((stripModel p) 2,(stripModel p) 3)
def pCross : Plane := (1/4,1/2)

/-- Fully expanded, certificate-free raw local geometry of the specified
GLOBAL formula, with exact incidence on the CLOSED unit square. -/
def stripRawTarget : Prop :=
  ContDiff ℝ ∞ stripModel ∧ Injective stripModel ∧
  (∀ p, Injective (fderiv ℝ stripModel p)) ∧
  (∀ (p w : Plane), fderiv ℝ stripModel p w =
    ![w.1,2*Real.pi*p.2*Real.cos (2*Real.pi*p.1)*w.1+Real.sin (2*Real.pi*p.1)*w.2,
      -2*Real.pi*p.2*Real.sin (2*Real.pi*p.1)*w.1+Real.cos (2*Real.pi*p.1)*w.2,
      -Real.pi*p.2*Real.cos (2*Real.pi*p.1)*w.1+(2*p.2-Real.sin (2*Real.pi*p.1)/2)*w.2]) ∧
  (∀ u v : ℝ, 0≤u → u≤1 → 0≤v → v≤1 →
    (stripModel (u,v)∈sheet ↔ v=0 ∨ (u=1/4 ∧ v=1/2))) ∧
  stripModel pCross=![1/4,1/2,0,0] ∧
  (∀ a b : ℝ, fderiv ℝ normalModel pCross (a,b)=(-Real.pi*a,b/2)) ∧
  Bijective (fderiv ℝ normalModel pCross) ∧
  (∀ u : ℝ, stripModel (u,0)=![u,0,0,0]) ∧
  (∀ v : ℝ, stripModel (0,v)=baseline (0,v) ∧ stripModel (1,v)=baseline (1,v)) ∧
  (∀ u : ℝ, fderiv ℝ normalModel (u,0) (0,1)=
    (Real.cos (2*Real.pi*u),-Real.sin (2*Real.pi*u)/2)) ∧
  (∀ u : ℝ, fderiv ℝ normalModel (u,0) (0,1)≠0) ∧
  (∀ v : ℝ, (fderiv ℝ stripModel (0,v) (1,0)) 1=2*Real.pi*v ∧
    (fderiv ℝ stripModel (1,v) (1,0)) 1=2*Real.pi*v) ∧
  (∀ p w : Plane, (fderiv ℝ baseline p w) 1=0) ∧
  stripModel (1/4,1)≠baseline (1/4,1)

/-- Genuine SHEET-normal loop/homotopy, not the canonical prescribed
Whitney normal-to-DISK integer. No full boundary twist is asserted. -/
def sheetNormalWindingTarget : Prop :=
  ∃ e : ContinuousMap Circle Punctured,
    (∀ z, (e z:ℂ)=(z:ℂ).re-Complex.I*((z:ℂ).im/2)) ∧
    (∀ u : ℝ, (e (circleParameter ((u:ℝ):Turns)):ℂ)=
      (Real.cos (2*Real.pi*u):ℂ)-Complex.I*(Real.sin (2*Real.pi*u)/2)) ∧
    (∃ H : ContinuousMap.Homotopy e (standardTwist (-1)),
      ∀ t z, (H (t,z):ℂ)=(z:ℂ).re-Complex.I*(((1+(t:ℝ))/2)*(z:ℂ).im)) ∧
    integerWinding e= -1

end Poincare4D.ActualBoundaryTwistStrip
