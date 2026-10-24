import NativeAnnularOpenTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeAnnularOpenNeighborhood
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric Topology unitInterval
open GlobalSelfPlumbing (Plane)
open DifferentialGeometry.Topology (loopCircle)
open ActualReembeddingContract (PositiveBoundary)
open ActualNativeAnnularFullDiskNext (fullBand)


theorem exactRaw (h : nativeAnnularOpenTarget) :
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I),
    0 < (r : ℝ) → r < s → (s : ℝ) < 1 →
    IsOpenEmbedding (openAnnularChart sign k r s) ∧
    ∀ (q : loopCircle × I)
      (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k))
      (hw : ‖(w : Plane)‖ < ExplicitFiniteGeneratorTubes.radius sign k),
      ∃ t : ExpandedClock r s,
        (t : ℝ) = (Icc.convexComb r s q.2 : ℝ) ∧
        openAnnularChart sign k r s ((q.1,⟨w,mem_ball_zero_iff.mpr hw⟩),t) =
          fullBand sign k r s (q,w) := h

end Poincare4D.ActualNativeAnnularOpenNeighborhood
