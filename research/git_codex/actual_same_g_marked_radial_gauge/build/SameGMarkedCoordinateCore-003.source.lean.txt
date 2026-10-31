import SameGMarkedCoordinateFamily
import MarkedRadialParametersTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGMarkedRadialGauge
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGProtectedAmbientCollar
open ActualSameGNormalDiskRounding ActualParametricRadialShell
open ActualMarkedRadialGaugeParameters ActualSameGAnnularJetRoom

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  (Dov : SameGMarkedOverlap cap g C P G c β a S R U)

/-- Entire closed-disk tracking by the actual shell, including normal zero. -/
theorem shell_tracks_normalGauge (Q : MarkedRadialParameters Dov)
    {sigma Rout : ℝ}
    (D : ParametricRadialShellData (ℝ × ℂ) (markedGaugeScale Dov Q.base) sigma Rout)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (theta : Circle) (v : ℂ)
    (hv : v∈closedBall (0:ℂ) sigma) :
    productGauge D t (theta.val,v)=(theta.val,normalGaugeVector Dov t theta v) := by
  apply Prod.ext
  · rfl
  · change D.plane (t,theta.val) v=normalGaugeVector Dov t theta v
    by_cases hv0 : v=0
    · simp [hv0,D.zero,normalGaugeVector]
    have hnv : ‖v‖≠0 := norm_ne_zero_iff.mpr hv0
    have hinner := D.inner (t,theta.val) (direction v) ‖v‖ (norm_nonneg v)
      (mem_closedBall_zero_iff.mp hv)
    rw [norm_smul_direction,Q.on_circle,Q.clipped_on_unit t ht] at hinner
    have hAnorm := congrArg norm
      (congrArg (circleNormalBlock Dov theta) (norm_smul_direction v))
    rw [map_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg v)] at hAnorm
    have hdiv : ‖circleNormalBlock Dov theta v‖/‖v‖=
        ‖circleNormalBlock Dov theta (direction v).val‖ := by
      apply (div_eq_iff hnv).mpr
      exact hAnorm.symm.trans (mul_comm _ _)
    rw [hinner]
    dsimp [normalGaugeVector]
    rw [hdiv]
    calc
      (‖v‖*((1-t)+t*‖circleNormalBlock Dov theta (direction v).val‖)) • (direction v:ℂ)=
          ((1-t)+t*‖circleNormalBlock Dov theta (direction v).val‖) •
            (‖v‖ • (direction v:ℂ)) := by
        rw [smul_smul]
        congr 1
        ring
      _ = ((1-t)+t*‖circleNormalBlock Dov theta (direction v).val‖) • v := by
        rw [norm_smul_direction]

/-- Actual small radii and compact support are constructed from the SAME
child marking and the real parameter data. The final producer supplies Q. -/
theorem markedCoordinateRadialGauge_of_parameters (Q : MarkedRadialParameters Dov) :
    Nonempty (MarkedCoordinateRadialGauge Dov) := by
  let Rout := Dov.placed.placed.child.radius/2
  let sigma := Rout/(2*Q.upper)
  have hR : 0<Rout := half_pos Dov.placed.placed.child.radius_pos
  have hRc : Rout<Dov.placed.placed.child.radius := half_lt_self Dov.placed.placed.child.radius_pos
  have hu : 0<Q.upper := zero_lt_one.trans_le Q.one_le_upper
  have hs : 0<sigma := div_pos hR (mul_pos zero_lt_two hu)
  have hsu : sigma*Q.upper=Rout/2 := by
    dsimp [sigma]
    field_simp [ne_of_gt hu]
  have hroom : sigma*max 1 Q.upper<Rout := by
    rw [max_eq_right Q.one_le_upper,hsu]
    exact half_lt_self hR
  have hsR : sigma<Rout := by
    have hp : 0 ≤ sigma*(Q.upper-1) := mul_nonneg hs.le (sub_nonneg.mpr Q.one_le_upper)
    nlinarith
  obtain ⟨D⟩ := parametricRadialShellTarget_holds (ℝ × ℂ)
    (markedGaugeScale Dov Q.base) Q.joint_scale sigma Q.lower Q.upper Rout
    hs Q.lower_pos Q.ordered Q.bounds hroom
  have htrack := shell_tracks_normalGauge Dov Q D
  refine ⟨{
    sigma := sigma
    sigma_pos := hs
    sigma_lt := hsR.trans hRc
    Phi := productGauge D
    joint_forward := productGauge_joint D
    joint_inverse := productGauge_inverse_joint D
    initial := productGauge_initial D Q.initial
    support := tsupport Q.base.bump ×ˢ closedBall (0:ℂ) Rout
    support_compact := Q.base.compact.prod (isCompact_closedBall (0:ℂ) Rout)
    support_in_marked := ?_
    outside_support := ?_
    fixed_zero := productGauge_zero D
    domain_valid := ?_
    tracking := htrack }⟩
  · intro p hp
    exact ⟨(Q.base.support_in_base hp.1).1,
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt hRc)⟩
  · intro t p hp
    exact productGauge_outside D (tsupport Q.base.bump)
      (fun t z hz u => Q.outside_support t z u hz) t p hp
  · intro t ht theta v hv
    have htheta := actual_circle_in_base Dov theta.property
    have hvin : v∈closedBall (0:ℂ) Rout := (closedBall_subset_closedBall hsR.le) hv
    have hvimage := D.closedBall_maps (t,theta.val) hvin
    have heq := congrArg Prod.snd (htrack t ht theta v hv)
    change D.plane (t,theta.val) v=normalGaugeVector Dov t theta v at heq
    refine ⟨⟨htheta,mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hv).trans_lt (hsR.trans hRc))⟩,⟨htheta,?_⟩⟩
    rw [← heq]
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hvimage).trans_lt hRc)

end Poincare4D.ActualSameGMarkedRadialGauge
#print axioms Poincare4D.ActualSameGMarkedRadialGauge.markedCoordinateRadialGauge_of_parameters
