import InverseNormalDiskTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGInverseNormalDiskControl
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGNormalDiskRounding
open ActualContinuousNormalDiskRounding

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  (Dov : SameGMarkedOverlap cap g C P G c β a S R U)

/-- Literal inverse operator continuity, with its invertibility hypotheses
proved for the SAME actual Xi rather than chosen as input. -/
theorem actual_inverse_continuous :
    Continuous (fun theta : Circle => (circleNormalBlock Dov theta).inverse) :=
  continuous_inverse_family (circle_normal_continuous Dov) (circle_normal_invertible Dov)

theorem actual_inverse_joint : Continuous
    (fun p : Circle × ℂ => (circleNormalBlock Dov p.1).inverse p.2) :=
  ((actual_inverse_continuous Dov).comp continuous_fst).clm_apply continuous_snd

theorem actual_normal_left_inverse (theta : Circle) (w : ℂ) :
    circleNormalBlock Dov theta ((circleNormalBlock Dov theta).inverse w)=w := by
  obtain ⟨E,hE⟩ := circle_normal_invertible Dov theta
  rw [← hE,ContinuousLinearMap.inverse_equiv]
  exact E.apply_symm_apply w

theorem actual_normal_right_inverse (theta : Circle) (w : ℂ) :
    (circleNormalBlock Dov theta).inverse (circleNormalBlock Dov theta w)=w := by
  obtain ⟨E,hE⟩ := circle_normal_invertible Dov theta
  rw [← hE,ContinuousLinearMap.inverse_equiv]
  exact E.symm_apply_apply w

/-- Compactness of the original circle gives a genuine positive uniform norm
bound on the actual inverses; no successful bound is an input. -/
theorem actual_inverse_uniform_bound : ∃ M : ℝ,0<M ∧
    ∀ theta : Circle,‖(circleNormalBlock Dov theta).inverse‖≤M := by
  obtain ⟨M,hM,hBound⟩ :=
    (isCompact_univ.image (actual_inverse_continuous Dov)).isBounded.exists_pos_norm_le
  refine ⟨M,hM,fun theta => ?_⟩
  exact hBound _ ⟨theta,mem_univ _,rfl⟩

/-- The input radius is rho/M. The operator norm inequality controls every
point in every entire original closed normal disk, retaining anisotropy. -/
theorem actual_inverse_disk_control (rho : ℝ) (hrho : 0<rho) :
    Nonempty (InverseNormalDiskControl Dov rho) := by
  obtain ⟨M,hM,hBound⟩ := actual_inverse_uniform_bound Dov
  refine ⟨{
    radius := rho/M
    radius_pos := div_pos hrho hM
    inverse_into := ?_
    left_inverse := actual_normal_left_inverse Dov
    right_inverse := actual_normal_right_inverse Dov
    joint_inverse := actual_inverse_joint Dov
  }⟩
  intro theta w hw
  apply mem_closedBall_zero_iff.mpr
  calc
    ‖(circleNormalBlock Dov theta).inverse w‖ ≤
        ‖(circleNormalBlock Dov theta).inverse‖*‖w‖ :=
      (circleNormalBlock Dov theta).inverse.le_opNorm w
    _ ≤ M*‖w‖ := mul_le_mul_of_nonneg_right (hBound theta) (norm_nonneg w)
    _ ≤ M*(rho/M) := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) hM.le
    _ = rho := mul_div_cancel₀ rho (ne_of_gt hM)

end Poincare4D.ActualSameGInverseNormalDiskControl
#print axioms Poincare4D.ActualSameGInverseNormalDiskControl.actual_inverse_disk_control
