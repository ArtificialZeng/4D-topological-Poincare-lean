import ProtectedRoundWholeCutCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualProtectedRoundMarkedWholeCut
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGProtectedAmbientCollar
open ActualSameGNormalDiskRounding ActualSameGInverseNormalDiskControl
open ActualUnitCapWholeOuterMark ActualOriginalFiniteSourceFootNormalization
open ActualRealizedPlumbingCut ActualWholeFiniteCutComparison ActualPlumbingCutPresentation
open ActualProtectedMarkedWholeCut ActualSameGMarkedRadialGauge ActualContinuousNormalDiskRounding

theorem protectedRoundMarkedWholeCutFactoryTarget_holds :
    protectedRoundMarkedWholeCutFactoryTarget := by
  intro X _ _ _ _ cap g C P G c β a S R U Dov B W n κ sign hParent rmax hrmax
  obtain ⟨K⟩ := inverseNormalDiskControlTarget_holds X cap g C P G c β a S R U
    Dov W.sigma W.sigma_pos
  obtain ⟨aCut,rCut,haCut,hr,hrbound,hra,Rc,⟨D⟩⟩ :=
    hParent (min rmax K.radius) (lt_min hrmax K.radius_pos)
  have hcaller : rCut<rmax :=
    (lt_of_lt_of_le hrbound (min_le_left _ _)).trans_le (min_le_left _ _)
  have hrho : rCut<G.rho := lt_of_lt_of_le hrbound (min_le_right _ _)
  have hrK : rCut<K.radius :=
    (lt_of_lt_of_le hrbound (min_le_left _ _)).trans_le (min_le_right _ _)
  have hhalf : rCut/2≤K.radius := by linarith
  have hinverse (theta : Circle) (w : closedBall (0:ℂ) (rCut/2)) :
      (circleNormalBlock Dov theta).inverse w.val∈closedBall (0:ℂ) W.sigma :=
    K.inverse_into theta w.val ((closedBall_subset_closedBall hhalf) w.property)
  obtain ⟨Q⟩ := continuousNormalDiskRoundingTarget_holds Circle (circleNormalBlock Dov)
    (circle_normal_continuous Dov) (circle_normal_invertible Dov)
  let E := inverseRoundParameter Dov Q (rCut/2) (half_pos hr)
  have hOuter (theta : Circle) (w : closedBall (0:ℂ) (rCut/2)) :
      combinedAmbient B W 1 (realizedMap Rc D.comparison.equiv
        (FiniteKinkPlumbing.outerMark sign (reflectedStandardOuter n D.χ D.normal_radius theta w)))=
      markedBoundaryPhysical c β (theta.val,radialRound (circleNormalBlock Dov theta).inverse w.val) := by
    change W.J 1 (B.H 1 (realizedMap Rc D.comparison.equiv
      (FiniteKinkPlumbing.outerMark sign (reflectedStandardOuter n D.χ D.normal_radius theta w))))=_
    rw [D.outer_marked theta w,W.terminal theta _ (hinverse theta w)]
    rw [normal_inverse_radial Dov theta w.val]
  refine ⟨aCut,rCut,haCut,hr,lt_min hcaller hrho,hra,Rc,⟨{
    toProtectedMarkedWholeCutData := D
    inverse_into_gauge := hinverse
    joint_forward := combined_joint_forward B W
    joint_inverse := combined_joint_inverse B W
    common_support_compact := B.support_compact.union W.support_compact
    common_support_in_U := union_subset B.support_in_U W.support_in_U
    outside_common_support := combined_outside B W
    fixed_cap := combined_cap_fixed B W
    fixed_g := combined_g_fixed B W
    combined_closed := fun t => (W.J t).isClosedEmbedding.comp (D.transported_closed t)
    combined_in_U := ?_
    combined_initial := fun q => combined_initial B W _
    parameter := E
    parameter_fst := inverseRoundParameter_fst Dov Q (rCut/2) (half_pos hr)
    parameter_snd := inverseRoundParameter_snd Dov Q (rCut/2) (half_pos hr)
    outer_round := hOuter
    outer_range := ?_ }⟩⟩
  · intro t
    rintro _ ⟨q,rfl⟩
    exact gauge_maps_U W t (D.transported_in_U t ⟨q,rfl⟩)
  · apply range_of_parameter_homeomorph E _ (markedBoundaryClosedMap c β rCut)
    intro p
    rw [hOuter p.1 p.2]
    change c.toPartialEquiv (p.1.val,β+radialRound (circleNormalBlock Dov p.1).inverse p.2.val)=
      c.toPartialEquiv ((E p).1.val,β+(E p).2.val)
    rw [inverseRoundParameter_fst Dov Q (rCut/2) (half_pos hr),
      inverseRoundParameter_snd Dov Q (rCut/2) (half_pos hr)]

/-- The actual original marked gauge is supplied internally. The parent
per-caller supply is explicitly discharged by the subsequent original consumer. -/
theorem protectedRoundMarkedWholeCutTarget_holds : protectedRoundMarkedWholeCutTarget := by
  intro X _ _ _ _ cap g C P G c β a S R U Dov B n κ sign hParent
  obtain ⟨W⟩ := sameGMarkedRadialGaugeTarget_holds X cap g C P G c β a S R U Dov
  exact ⟨W,protectedRoundMarkedWholeCutFactoryTarget_holds
    X cap g C P G c β a S R U Dov B W n κ sign hParent⟩

end Poincare4D.ActualProtectedRoundMarkedWholeCut
#print axioms Poincare4D.ActualProtectedRoundMarkedWholeCut.protectedRoundMarkedWholeCutFactoryTarget_holds
#print axioms Poincare4D.ActualProtectedRoundMarkedWholeCut.protectedRoundMarkedWholeCutTarget_holds
