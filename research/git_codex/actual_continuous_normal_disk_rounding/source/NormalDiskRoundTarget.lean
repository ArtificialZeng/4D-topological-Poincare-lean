import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualContinuousNormalDiskRounding
open Set Function Filter Metric Topology

/-- The literal norm-radial map. Lean division gives the intended zero value
at w=0, without a freely selected extension. -/
def radialRound (L : ℂ →L[ℝ] ℂ) (w : ℂ) : ℂ :=
  (‖w‖/‖L w‖) • L w

def radialized {B : Type} (A : B → ℂ →L[ℝ] ℂ) (b : B) (w : ℂ) : ℂ :=
  radialRound (A b) w

structure ContinuousNormalDiskRounding {B : Type} [TopologicalSpace B]
    (A : B → ℂ →L[ℝ] ℂ) where
  plane : B → ℂ ≃ₜ ℂ
  plane_apply : ∀ b w,plane b w=radialized A b w
  plane_symm_apply : ∀ b w,(plane b).symm w=radialized (fun b => (A b).inverse) b w
  zero : ∀ b,plane b 0=0
  norm : ∀ b w,‖plane b w‖=‖w‖
  joint_forward : Continuous (fun p : B × ℂ => plane p.1 p.2)
  joint_inverse : Continuous (fun p : B × ℂ => (plane p.1).symm p.2)
  disk : ∀ (r : ℝ),0<r → B → closedBall (0:ℂ) r ≃ₜ closedBall (0:ℂ) r
  disk_apply : ∀ r hr b (w : closedBall (0:ℂ) r),
    (disk r hr b w).val=radialized A b w.val
  disk_symm_apply : ∀ r hr b (w : closedBall (0:ℂ) r),
    ((disk r hr b).symm w).val=radialized (fun b => (A b).inverse) b w.val
  disk_joint_forward : ∀ r hr,
    Continuous (fun p : B × closedBall (0:ℂ) r => disk r hr p.1 p.2)
  disk_joint_inverse : ∀ r hr,
    Continuous (fun p : B × closedBall (0:ℂ) r => (disk r hr p.1).symm p.2)

/-- Only actual continuity and invertibility of the original operator family.
No frame-nullhomotopy, smooth radial extension, or successful homeomorphism is
assumed. The possibly nonzero normal loop is retained. -/
def continuousNormalDiskRoundingTarget : Prop :=
  ∀ (B : Type) [TopologicalSpace B] (A : B → ℂ →L[ℝ] ℂ),
    Continuous A → (∀ b,(A b).IsInvertible) →
    Nonempty (ContinuousNormalDiskRounding A)

end Poincare4D.ActualContinuousNormalDiskRounding
#print axioms Poincare4D.ActualContinuousNormalDiskRounding.continuousNormalDiskRoundingTarget
