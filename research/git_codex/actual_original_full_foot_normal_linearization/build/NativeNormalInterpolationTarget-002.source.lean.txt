import OriginalCanonicalPatchForget
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeNormalLinearization
open Set Function Metric Topology
open scoped ContDiff

/-- SAME original complex source parameter, in normalized left-axis coordinates. -/
def nativeAxis (center : ℂ) (z : ℂ) : ℂ × ℂ := (z-center,0)

/-- The actual normal derivative of the SAME native map, not a freely chosen frame. -/
def nativeLinear (Phi : ℂ × ℂ → ℂ × ℂ) (center : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  nativeAxis center p.1 + (fderiv ℝ Phi (p.1,0)) (0,p.2)

/-- Explicit joint polynomial interpolation. Unlike the UNFROZEN divided-
difference proposal, it involves no division by time and retains every zero jet. -/
def nativeInterpolation (Phi : ℂ × ℂ → ℂ × ℂ) (center : ℂ)
    (q : ℝ × (ℂ × ℂ)) : ℂ × ℂ :=
  (1-q.1) • nativeLinear Phi center q.2 + q.1 • Phi q.2

def nativeNormalInterpolationTarget : Prop :=
  ∀ (Phi : ℂ × ℂ → ℂ × ℂ) (center : ℂ) (O : Set ℂ) (rho : ℝ),
    IsOpen O → 0<rho → ContDiffOn ℝ ∞ Phi (O ×ˢ ball (0:ℂ) rho) →
    (∀ z∈O,Phi (z,0)=nativeAxis center z) →
    ContDiffOn ℝ ∞ (nativeInterpolation Phi center) (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)) ∧
    (∀ (t : ℝ) z,z∈O → nativeInterpolation Phi center (t,(z,0))=nativeAxis center z) ∧
    (∀ (t : ℝ) z,z∈O → fderiv ℝ (fun p => nativeInterpolation Phi center (t,p)) (z,0)=
      fderiv ℝ Phi (z,0)) ∧
    (∀ p,nativeInterpolation Phi center (0,p)=nativeLinear Phi center p) ∧
    (∀ p,nativeInterpolation Phi center (1,p)=Phi p)

end Poincare4D.ActualNativeNormalLinearization
#print axioms Poincare4D.ActualNativeNormalLinearization.nativeNormalInterpolationTarget
