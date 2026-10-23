import FiniteOuterCornerTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteOuterCornerPS
open Set Metric Topology GlobalSelfPlumbing PlumbingCorner
open scoped ContDiff
-- Literal raw consumer of the full frozen conjunction.
theorem exactRaw (h : finiteOuterCornerTarget) :
  IsOpen domain ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (c d : ℝ),
    ∃ F : domain → FiniteKinkPlumbing.Space sign,
      IsOpenEmbedding F ∧
      (∀ p, ∃ q : FiniteKinkPorts.Outside n,
        F p = FiniteKinkPlumbing.outsideInclusion sign q ∧
        ((q.1 : ℂ),(q.2 : ℂ)) = physical n c d (raw p.val)) ∧
      (∀ p, F p ∈ FiniteKinkBoundary.boundarySet sign ↔ p.val.1.val.2 = 0) ∧
      (∀ (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n))
         (w : sphere (0 : ℂ) normalRadius),
        (z : ℂ) = FiniteKinkPorts.outerRadius n • (Circle.exp c : ℂ) →
        (w : ℂ) = normalRadius • (Circle.exp d : ℂ) →
        ∃ p, raw p.val = ((0,0),(0,0)) ∧
          F p = FiniteKinkPlumbing.outsideInclusion sign
            (FiniteKinkPorts.outerMark (z,⟨w.val,mem_closedBall_zero_iff.mpr
              (mem_sphere_zero_iff_norm.mp w.property).le⟩)))) ∧
  (∀ (n : ℕ) (c d : ℝ) (b : Bool),
    ContDiff ℝ ∞ (extension n c d b) ∧
    ∀ p : domain, onPiece b (raw p.val) →
      extension n c d b (raw p.val) = physical n c d (raw p.val) ∧
      Function.Injective (fderiv ℝ (extension n c d b) (raw p.val))) := h
end Poincare4D.ActualFiniteOuterCornerPS
