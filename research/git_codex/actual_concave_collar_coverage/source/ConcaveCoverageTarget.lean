import FiniteConcaveCollarMain
import Poincare4D.SideBoundaryAtlas

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualConcaveCollarCoverage
open Set Metric Topology GlobalSelfPlumbing PlumbingCorner BoundaryPhaseCoordinates
open ActualFiniteConcaveCollarPS LocalPlumbingInwardCollar
open scoped ContDiff

def concaveCoverageTarget : Prop :=
  (∀ (negative : Bool) (q : LocalPatch negative),
    (∃ (c d : ℝ) (p : domain), localCollar negative (parameters c d p) = q) ↔
      q ∈ LocalPlumbingBoundary.localWindow negative ∧ q ∈ localImage negative) ∧
  (∀ (negative : Bool) (q : LocalPatch negative),
    q ∈ LocalPlumbingBoundary.localWindow negative → q ∈ localImage negative →
    ∃ (c d : ℝ) (p : domain), localCollar negative (parameters c d p) = q ∧
      p.val.2 = (0,0) ∧
      p.val.1.val.2 = inverseTime normalRadius
        (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q) ∧
      p.val.1.val.1 = inverseSigma normalRadius
        (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q)) ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (q : LocalPatch (sign k)),
    FiniteKinkPlumbing.localInclusion sign k q ∈ FiniteKinkBoundary.boundarySet sign →
    (∃ (c d : ℝ) (p : domain),
      chart sign k c d p = FiniteKinkPlumbing.localInclusion sign k q ∧
      p.val.1.val.2 = 0 ∧ p.val.2 = (0,0) ∧
      IsOpenEmbedding (chart sign k c d) ∧
      (∀ (b : Bool), ContDiff ℝ ∞ (extension c d b) ∧
        ∀ u : domain, onPiece b (raw u.val) →
          extension c d b (raw u.val) = physical c d (raw u.val) ∧
          Function.Injective (fderiv ℝ (extension c d b) (raw u.val)))) ∨
    (∃ (b : Bool) (a : Torus), ‖(a.2 : Plane)‖ = normalRadius ∧
      GlobalSelfPlumbing.localPorts (sign k) (b,a) = q))

end Poincare4D.ActualConcaveCollarCoverage
