import NativeAnnularOpenCore
import PositiveRayOpen

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeAnnularOpenNeighborhood
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric Topology unitInterval
open GlobalSelfPlumbing (Plane)
open DifferentialGeometry.Topology (loopCircle)
open ActualNativeAnnularFullDiskNext (fullBand)

/-- The actual positive-ray producer discharges the only assembly input. -/
theorem nativeAnnularOpenTarget_holds : nativeAnnularOpenTarget :=
  openNeighborhood_of_positiveRay
    (fun _ sign => ActualPositiveRayOpenProof.isOpenEmbedding_positiveRay sign)

/-- Exact frozen original-object consumer; no successful neighborhood is assumed. -/
theorem exact_consumer : nativeAnnularOpenTarget :=
  exactRaw nativeAnnularOpenTarget_holds

/-- Apply this to the SAME G produced by RelativeAnnularFullFeetMain. -/
theorem moved_openAnnularChart {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (r s : I) (hr : 0 < (r : ℝ)) (hrs : r < s) (hs : (s : ℝ) < 1)
    (G : FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign) :
    IsOpenEmbedding (fun p => G (openAnnularChart sign k r s p)) :=
  G.isOpenEmbedding.comp (nativeAnnularOpenTarget_holds n sign k r s hr hrs hs).1

/-- The ENTIRE derived closed thickening, including both clock ends and its normal
edge, lies in the actual open chart. G can be any time of the same produced isotopy.
This preserves original normal coordinates; it does not certify prescribed framing. -/
theorem moved_closed_thickening_mem_openChart {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (r s : I) (hr : 0 < (r : ℝ)) (hrs : r < s) (hs : (s : ℝ) < 1)
    (δ : ℝ) (hδ : δ < ExplicitFiniteGeneratorTubes.radius sign k)
    (G : FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign)
    (q : loopCircle × I)
    (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k))
    (hw : ‖(w : Plane)‖ ≤ δ) :
    G (fullBand sign k r s (q,w)) ∈ range (fun p => G (openAnnularChart sign k r s p)) := by
  have hwr : ‖(w : Plane)‖ < ExplicitFiniteGeneratorTubes.radius sign k := hw.trans_lt hδ
  obtain ⟨t,_,ht⟩ := (nativeAnnularOpenTarget_holds n sign k r s hr hrs hs).2 q w hwr
  exact ⟨((q.1,⟨w,mem_ball_zero_iff.mpr hwr⟩),t),congrArg G ht⟩

end Poincare4D.ActualNativeAnnularOpenNeighborhood
