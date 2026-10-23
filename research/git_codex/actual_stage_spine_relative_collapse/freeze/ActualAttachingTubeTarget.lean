import StageConnectingGeometry
import Poincare4D.ExplicitFiniteTubeInterior
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageSpineRelativeCollapse
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract

abbrev TubeCoordinates (R : ℝ) := loopCircle × ball (0 : Plane) R

def radialDisk (R : ℝ) (t : I) (w : ball (0 : Plane) R) : ball (0 : Plane) R :=
  ⟨(1 - (t : ℝ)) • (w : Plane), by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.1])).trans_lt
      (mem_ball_zero_iff.mp w.2)⟩

/-- Actual larger product neighborhood, preserving the entire old closed tube.
The homotopy is local in the image of the chart, not a global boundary isotopy. -/
def actualAttachingTubeTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n),
    ∃ (R : ℝ) (hR : ExplicitFiniteGeneratorTubes.radius sign k < R)
      (e : C(TubeCoordinates R, PositiveBoundary sign)),
      IsOpenEmbedding e ∧
      (∀ (z : loopCircle) (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)),
        (e (z, ⟨w.val, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.2).trans_lt hR)⟩)).val =
          ExplicitFiniteGeneratorTubes.tube sign k (z,w)) ∧
      (∀ p, (e p).val ∉ range (FiniteChildOuterCollar.collar sign)) ∧
      ∃ H : C(I × range e, range e),
        (∀ (t : I) (z : loopCircle) (w : ball (0 : Plane) R),
          (H (t,⟨e (z,w),⟨(z,w),rfl⟩⟩)).val = e (z,radialDisk R t w)) ∧
        (∀ x, H (0,x) = x) ∧
        (∀ (t : I) (z : loopCircle),
          H (t,⟨e (z,⟨0, by simpa using (ExplicitFiniteGeneratorTubes.radius_pos sign k).trans hR⟩),
            ⟨_,rfl⟩⟩) =
          ⟨e (z,⟨0, by simpa using (ExplicitFiniteGeneratorTubes.radius_pos sign k).trans hR⟩),
            ⟨_,rfl⟩⟩) ∧
        (∀ x, (H (1,x)).val.val ∈ range (ExplicitFiniteGeneratorTubes.coreCircle sign k))

end Poincare4D.ActualStageSpineRelativeCollapse
