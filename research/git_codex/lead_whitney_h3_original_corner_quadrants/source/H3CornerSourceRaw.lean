import H3OriginalSheetPairLiteral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.H3.OriginalSheetPair (NativeChart ChartArc)

namespace Poincare4D.H3.OriginalCorner

def outward (reverse : Bool) (s : ℝ) : ℝ := if reverse then 1 - s else s

def outwardParam (reverse : Bool) (s : unitInterval) : unitInterval :=
  if reverse then unitInterval.symm s else s

def velocity (γ : ℝ → ℂ) (reverse : Bool) : ℂ := deriv (γ ∘ outward reverse) 0

/-- The full curve is used on the real axis, with the second coordinate
in the fixed rotated velocity at the chosen endpoint. -/
def sourceMap (γ : ℝ → ℂ) (reverse : Bool) (z : ℂ) : ℂ :=
  γ (outward reverse z.re) + z.im • (Complex.I * velocity γ reverse)

def nativeRead (χ : NativeChart) (γ : ℝ → ℂ) (reverse : Bool) (z : ℂ) : Sphere2 :=
  χ.e.symm (sourceMap γ reverse z)

structure SourceGerm {χ : NativeChart} {p q : Sphere2} {u v : ℂ}
    (A : ChartArc χ p q u v) (reverse : Bool) where
  derivative : ℂ ≃L[ℝ] ℂ
  derivative_eq : HasFDerivAt (sourceMap A.curve reverse) derivative.toContinuousLinearMap 0
  derivative_formula : ∀ z : ℂ, derivative z = z * velocity A.curve reverse
  velocity_ne : velocity A.curve reverse ≠ 0
  chart : PartialDiffeomorph 𝓘(ℝ, ℂ) SphereModel ℂ Sphere2 ∞
  origin : (0 : ℂ) ∈ chart.source
  formula : ∀ z, chart z = nativeRead χ A.curve reverse z
  axes : ∀ s : unitInterval, chart (s.val : ℂ) = A.arc (outwardParam reverse s)

def sourceTarget : Prop :=
  ∀ (χ : NativeChart) (p q : Sphere2) (u v : ℂ)
    (A : ChartArc χ p q u v) (reverse : Bool), Nonempty (SourceGerm A reverse)

end Poincare4D.H3.OriginalCorner
