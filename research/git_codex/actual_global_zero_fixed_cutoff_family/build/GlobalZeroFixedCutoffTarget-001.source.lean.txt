import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Support

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualGlobalZeroFixedCutoffFamily
open Set Function Filter Metric Topology
open scoped ContDiff

def globalCutoffFamily (Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (chi : ℂ → ℝ)
    (q : ℝ × (ℂ × ℂ)) : ℂ × ℂ :=
  Phi (Real.smoothTransition q.1 * chi q.2.1,q.2)

/-- The SAME literal globally localized family, with real identity germs beyond
closed cutoff support. No global Phi smoothness or embedding is asserted. -/
structure GlobalZeroFixedCutoffFamily (Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ)
    (chi : ℂ → ℝ) (rho : ℝ) : Prop where
  joint_smooth : ContDiffOn ℝ ∞ (globalCutoffFamily Phi chi)
    (univ ×ˢ (univ ×ˢ ball (0:ℂ) rho))
  zero : ∀ (s : ℝ) (z : ℂ),globalCutoffFamily Phi chi (s,(z,0)) = (z,0)
  start : ∀ p,globalCutoffFamily Phi chi (0,p) = p
  outside_support : ∀ (s : ℝ) (p : ℂ × ℂ),p.1 ∉ tsupport chi →
    globalCutoffFamily Phi chi (s,p) = p
  joint_identity_germ : ∀ q : ℝ × (ℂ × ℂ),q.2.1 ∉ tsupport chi →
    globalCutoffFamily Phi chi =ᶠ[𝓝 q] Prod.snd
  slice_identity_germ : ∀ (s : ℝ) (p : ℂ × ℂ),p.1 ∉ tsupport chi →
    (fun v => globalCutoffFamily Phi chi (s,v)) =ᶠ[𝓝 p] id
  exterior_fderiv : ∀ (s : ℝ) (p : ℂ × ℂ),p.1 ∉ tsupport chi →
    fderiv ℝ (fun v => globalCutoffFamily Phi chi (s,v)) p =
      ContinuousLinearMap.id ℝ (ℂ × ℂ)
  finish_on_one : ∀ p : ℂ × ℂ,chi p.1 = 1 →
    globalCutoffFamily Phi chi (1,p) = Phi (1,p)

def globalZeroFixedCutoffFamilyTarget : Prop :=
  ∀ (Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (chi : ℂ → ℝ)
    (J : Set ℝ) (O : Set ℂ) (rho : ℝ),
    IsOpen J → Icc (0:ℝ) 1 ⊆ J → IsOpen O → 0 < rho →
    ContDiffOn ℝ ∞ Phi (J ×ˢ (O ×ˢ ball (0:ℂ) rho)) →
    (∀ t ∈ J,∀ z ∈ O,Phi (t,(z,0)) = (z,0)) →
    (∀ p,Phi (0,p) = p) →
    ContDiff ℝ ∞ chi → (∀ z,chi z ∈ Icc (0:ℝ) 1) → tsupport chi ⊆ O →
    GlobalZeroFixedCutoffFamily Phi chi rho

end Poincare4D.ActualGlobalZeroFixedCutoffFamily
#print axioms Poincare4D.ActualGlobalZeroFixedCutoffFamily.globalZeroFixedCutoffFamilyTarget
