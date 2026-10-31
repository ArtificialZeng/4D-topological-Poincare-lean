import SameGMarkedRadialGaugeTarget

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
open ActualSameGNormalDiskRounding ActualSameGInverseNormalDiskControl
open ActualSameGAnnularJetRoom

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  (Dov : SameGMarkedOverlap cap g C P G c β a S R U)

/-- A genuine compact bump is chosen on the actual marked base, away from the
phase singularity; none of these successful geometric inputs is assumed. -/
theorem markedGaugeBaseTarget_holds : markedGaugeBaseTarget := by
  intro X _ _ _ _ cap g C P G c β a S R U Dov
  have hopen : IsOpen (markedBoundaryAnnulus Dov.placed.placed.child.delta \ {(0:ℂ)}) :=
    isOpen_thickening.sdiff isClosed_singleton
  have hcircle : sphere (0:ℂ) 1 ⊆
      markedBoundaryAnnulus Dov.placed.placed.child.delta \ {(0:ℂ)} := by
    intro z hz
    refine ⟨actual_circle_in_base Dov hz,?_⟩
    intro heq
    have hnorm := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z=0 := mem_singleton_iff.mp heq
    rw [hz0,norm_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨b,hb1,hbc,hbs,hbounds⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_sphere (0:ℂ) 1) hopen hcircle
  exact ⟨{
    bump := b
    one := fun theta => hb1 theta.property
    bounds := hbounds
    compact := hbc
    support_in_base := hbs }⟩

/-- Actual upper and strictly positive lower bounds on EVERY unit direction.
The lower estimate uses the existing actual inverse bound and true inverse law. -/
theorem normalGaugeBoundsTarget_holds : normalGaugeBoundsTarget := by
  intro X _ _ _ _ cap g C P G c β a S R U Dov
  obtain ⟨N,hN,hNB⟩ := actual_inverse_uniform_bound Dov
  obtain ⟨M,_hM,hMB⟩ :=
    (isCompact_univ.image (circle_normal_continuous Dov)).isBounded.exists_pos_norm_le
  refine ⟨1/N,max M (1/N),div_pos zero_lt_one hN,le_max_right _ _,?_,?_⟩
  · intro theta u
    have hu : ‖u.val‖=1 := mem_sphere_zero_iff_norm.mp u.property
    constructor
    · apply (div_le_iff₀ hN).mpr
      calc
        1=‖(circleNormalBlock Dov theta).inverse (circleNormalBlock Dov theta u.val)‖ := by
          rw [actual_normal_right_inverse Dov theta u.val]
          exact hu.symm
        _ ≤ ‖(circleNormalBlock Dov theta).inverse‖*‖circleNormalBlock Dov theta u.val‖ :=
          (circleNormalBlock Dov theta).inverse.le_opNorm _
        _ ≤ N*‖circleNormalBlock Dov theta u.val‖ :=
          mul_le_mul_of_nonneg_right (hNB theta) (norm_nonneg _)
        _ = ‖circleNormalBlock Dov theta u.val‖*N := mul_comm _ _
    · calc
        ‖circleNormalBlock Dov theta u.val‖ ≤ ‖circleNormalBlock Dov theta‖*‖u.val‖ :=
          (circleNormalBlock Dov theta).le_opNorm _
        _ = ‖circleNormalBlock Dov theta‖ := by rw [hu,mul_one]
        _ ≤ M := hMB _ ⟨theta,mem_univ _,rfl⟩
        _ ≤ max M (1/N) := le_max_left _ _
  · exact (((circle_normal_continuous Dov).comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)).norm

end Poincare4D.ActualSameGMarkedRadialGauge
#print axioms Poincare4D.ActualSameGMarkedRadialGauge.markedGaugeBaseTarget_holds
#print axioms Poincare4D.ActualSameGMarkedRadialGauge.normalGaugeBoundsTarget_holds
