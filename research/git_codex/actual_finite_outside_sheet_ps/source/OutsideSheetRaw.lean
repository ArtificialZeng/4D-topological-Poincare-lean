import OutsideSheetTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteOutsideSheetPS
open Set Metric Topology GlobalSelfPlumbing PlumbingCorner BoundaryPhaseCoordinates
open scoped ContDiff
theorem exactRaw (h : outsideSheetTarget) :
  (∀ (n : ℕ) (b : Bool), IsOpen (domain n b)) ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (b : Bool) (c : ℝ),
    ∃ F : domain n b → FiniteKinkPlumbing.Space sign,
      IsOpenEmbedding F ∧
      (∀ p, ∃ q : FiniteKinkPorts.Outside n,
        F p = FiniteKinkPlumbing.outsideInclusion sign q ∧
        ((q.1:ℂ),(q.2:ℂ)) = physical n b c (raw p.val)) ∧
      (∀ p, F p ∈ FiniteKinkBoundary.boundarySet sign ↔ p.val.1.val = 0)) ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (b : Bool) (q : FiniteKinkPorts.Outside n),
    onSheet b q → ∃ (c : ℝ) (p : domain n b)
      (F : domain n b → FiniteKinkPlumbing.Space sign),
      IsOpenEmbedding F ∧
      (∀ u, ∃ r : FiniteKinkPorts.Outside n,
        F u = FiniteKinkPlumbing.outsideInclusion sign r ∧
        ((r.1:ℂ),(r.2:ℂ)) = physical n b c (raw u.val)) ∧
      F p = FiniteKinkPlumbing.outsideInclusion sign q ∧
      p.val.1.val = 0 ∧ p.val.2.1 = 0) ∧
  (∀ (n : ℕ) (b : Bool) (c : ℝ), ContDiff ℝ ∞ (physical n b c) ∧
    ∀ p : domain n b, Function.Injective (fderiv ℝ (physical n b c) (raw p.val))) := h
end Poincare4D.ActualFiniteOutsideSheetPS
