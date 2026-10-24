import RelativeAnnularFullFeetMain
import Poincare4D.ExplicitFiniteTubeInterior

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeAnnularOpenNeighborhood
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric Topology unitInterval
open GlobalSelfPlumbing (Plane)
open DifferentialGeometry.Topology (loopCircle)
open ActualReembeddingContract (PositiveBoundary)
open ActualNativeAnnularFullDiskNext (fullBand)

/-- Original open normal disk, with the same circle and normal coordinates. -/
def originalOpenPositiveTube {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (p : loopCircle × ball (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)) :
    PositiveBoundary sign :=
  ActualAttachingCoreNDR.originalPositiveTube sign k (p.1,⟨p.2,ball_subset_closedBall p.2.2⟩)

/-- A strictly larger original physical-clock interval, not a new isotopy parameter. -/
abbrev ExpandedClock (r s : I) := Set.Ioo ((r : ℝ)/2) (((s : ℝ)+1)/2)

def clockPositive (r s : I) (t : ExpandedClock r s) : ActualPlumbingMappingCylinder.PositiveTime :=
  ⟨t, lt_of_le_of_lt (by linarith [r.2.1]) t.2.1,
    le_trans t.2.2.le (by linarith [s.2.2])⟩

/-- Literal ORIGINAL positive ray with the original tube coordinates and clock. -/
def openAnnularChart {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I)
    (p : (loopCircle × ball (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)) × ExpandedClock r s) :
    FiniteKinkPlumbing.Space sign :=
  ActualKinkyBlockMappingCylinder.positiveRay sign (originalOpenPositiveTube sign k p.1,clockPositive r s p.2)

/-- An actual open normal neighborhood containing both clock ends of the original
closed band and every original normal point strictly inside the original disk. -/
def nativeAnnularOpenTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I),
    0 < (r : ℝ) → r < s → (s : ℝ) < 1 →
    IsOpenEmbedding (openAnnularChart sign k r s) ∧
    ∀ (q : loopCircle × I)
      (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k))
      (hw : ‖(w : Plane)‖ < ExplicitFiniteGeneratorTubes.radius sign k),
      ∃ t : ExpandedClock r s,
        (t : ℝ) = (Icc.convexComb r s q.2 : ℝ) ∧
        openAnnularChart sign k r s ((q.1,⟨w,mem_ball_zero_iff.mpr hw⟩),t) =
          fullBand sign k r s (q,w)

end Poincare4D.ActualNativeAnnularOpenNeighborhood
