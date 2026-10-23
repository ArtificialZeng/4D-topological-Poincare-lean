import FiniteConcaveCollarTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteConcaveCollarPS
open Set Metric Topology GlobalSelfPlumbing PlumbingCorner BoundaryPhaseCoordinates
open scoped ContDiff
-- Literal expanded frozen consumer, with no successful geometry or rank input hidden.
theorem exactRaw (h : finiteConcaveCollarTarget) :
  IsOpen domain ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (c d : ℝ),
    ∃ F : domain → FiniteKinkPlumbing.Space sign,
      IsOpenEmbedding F ∧
      (∀ p, F p = FiniteKinkPlumbing.localInclusion sign k
        (LocalPlumbingInwardCollar.localCollar (sign k) (parameters c d p))) ∧
      (∀ p, KinkyPlumbing.closedRealization (sign k)
        (by norm_num : normalRadius ≤ portRadius)
        (LocalPlumbingInwardCollar.localCollar (sign k) (parameters c d p)) = physical c d (raw p.val)) ∧
      (∀ p, F p ∈ FiniteKinkBoundary.boundarySet sign ↔ p.val.1.val.2 = 0) ∧
      (∀ p, F p = FiniteKinkPlumbing.localInclusion sign k
        (GlobalPlumbingRetraction.localHomotopy (sign k)
          (LocalPlumbingInwardCollar.timeToInterval (parameters c d p).1,
           LocalPlumbingInwardCollar.localCollar (sign k)
             (LocalPlumbingInwardCollar.initialSource (parameters c d p)))))) ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (q : LocalPatch (sign k)),
    ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q).1‖ = normalRadius →
    ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q).2‖ = normalRadius →
    ∃ (c d : ℝ) (p : domain), raw p.val = ((0,0),(0,0)) ∧
      LocalPlumbingInwardCollar.localCollar (sign k) (parameters c d p) = q) ∧
  (∀ (c d : ℝ) (b : Bool), ContDiff ℝ ∞ (extension c d b) ∧
    ∀ p : domain, onPiece b (raw p.val) →
      extension c d b (raw p.val) = physical c d (raw p.val) ∧
      Function.Injective (fderiv ℝ (extension c d b) (raw p.val))) := h
end Poincare4D.ActualFiniteConcaveCollarPS
