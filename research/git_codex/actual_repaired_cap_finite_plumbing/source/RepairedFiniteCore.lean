import RepairedFiniteGeometry
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapFinitePlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualOriginalSameCapBoundaryFrame
open ActualIntegerFramingObstruction ActualUnitCapSelfPairPreservation ActualRepairedCapNativeLedger
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalBoundarySelfCleaning
open ActualOriginalInteriorSelfPlumbing ActualOriginalFiniteSelfPlumbing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {C : Set ℂ} {hc : ContMDiff IPlane JFour ∞ cap}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {beta : ℂ}
  {M : MarkedBoundaryFrame cap c beta}
  {Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma}
  {theta0 : Circle} {a : ℝ} {U : Set X} {caller : ℝ}

/-- Every construction is on SAME repaired cap and SAME returned mixed Q.
Successful ledger is only an internal interface, supplied by actual parent Main
in both public raws below. Generic IFT/plumbing producers are reused unchanged. -/
theorem actual_finite_plumbing_from_ledger
    (R : UnitSelfGClearRepairData M Dold g C theta0 a U caller) (m : ℤ)
    (N : RepairedNativeLedger R m) (hg : ContMDiff IPlane JFour ∞ g) (hC : IsCompact C)
    (oldHint : ∀ z∈disk,JFour.IsInteriorPoint (cap z))
    (hU : ∀ p∈U,JFour.IsInteriorPoint p)
    (hOldMixed : ∀ x∈disk,∀ y∈C,cap x=g y → x∈interior disk ∧ y∈interior C) :
    Nonempty (RepairedFinitePlumbingData R m) := by
  let f : ℂ → X := (R.repaired.F.L m).capNew
  have hInt : ∀ z∈disk,JFour.IsInteriorPoint (f z) :=
    actual_repaired_cap_interior R m oldHint hU
  have hIso : ∀ x∈disk,∀ y∈C,∀ heq : f x=g y,
      Nonempty (IsolatedMixedPlumbing f g disk C x y (f x)) := by
    intro x hx y hy heq
    have hold : cap x=g y := (R.repaired.mixed m x hx y hy).mp heq
    obtain ⟨hxInt,hyInt⟩ := hOldMixed x hx y hy hold
    obtain ⟨hLeft,hRight⟩ := mixed_source_unique f g disk C
      N.generic.two_cap_one_g N.generic.one_cap_two_g x y hx hy heq
    have hNative := actual_plane_mixed_native_surjective f g N.smooth hg C
      N.generic.mixed_transverse x y hx hy heq
    exact isolatedMixedPlumbingTarget_holds X f g N.smooth hg disk C
      (isCompact_closedBall _ _) hC x y (f x) rfl heq.symm hxInt hyInt (hInt x hx)
      hNative hLeft hRight
  obtain ⟨Q⟩ := finiteMixedPlumbingTarget_holds X f g N.smooth hg disk C
    N.generic.mixed_pairs_finite N.mixed_image_injective
    (fun p => hIso p.val.1 p.prop.1 p.val.2 p.prop.2.1 p.prop.2.2)
  have hRec := finiteMixedPairRecognitionTarget_holds X f g disk C Q
  have hSelf := interiorSelfPlumbingTarget_holds X f N.smooth disk
    (isCompact_closedBall _ _) hInt N.generic.self_transverse N.generic.no_self_triples
  have hFull : FullSelfPlumbingOn f disk := by
    intro x hx y hy hne heq
    obtain ⟨hxInt,hyInt⟩ := boundary_clean_pair_interior f N.generic.boundary_clean x y hx hy hne heq
    exact hSelf x hxInt y hyInt hne heq
  obtain ⟨SF⟩ := finiteSelfPlumbingTarget_holds X f g N.smooth disk C Q
    N.self_images_finite N.generic.no_self_triples hFull
  exact ⟨⟨Q,fun p => Classical.choice (hRec p),hFull,SF⟩⟩

theorem repairedFinitePlumbingChosenTarget_holds : repairedFinitePlumbingChosenTarget := by
  intro X _ _ _ _ cap g C hc hg hC c beta M Dold theta0 a U caller R old oldHint hU hOldMixed m
  have N := actual_repaired_cap_native_ledger X cap g C hc c beta M Dold theta0 a U caller R old m
  exact actual_finite_plumbing_from_ledger R m N hg hC oldHint hU hOldMixed

theorem repairedFinitePlumbingPrimitiveTarget_holds : repairedFinitePlumbingPrimitiveTarget := by
  intro X _ _ _ _ cap g C hC hg hc himm oldHint c theta0 beta a U hU caller M Dold
    hopen hanchor hclear hcaller ha hcol hsource old hOldMixed
  obtain ⟨R,N⟩ := actual_repaired_cap_native_ledger_primitive X cap g C hC
    hg.continuous.continuousOn hc himm oldHint c theta0 beta a U hU caller M Dold
    hopen hanchor hclear hcaller ha hcol hsource old
  exact ⟨R,fun m => ⟨N m,actual_finite_plumbing_from_ledger R m (N m) hg hC oldHint hU hOldMixed⟩⟩
end Poincare4D.ActualRepairedCapFinitePlumbing
#print axioms Poincare4D.ActualRepairedCapFinitePlumbing.repairedFinitePlumbingChosenTarget_holds
#print axioms Poincare4D.ActualRepairedCapFinitePlumbing.repairedFinitePlumbingPrimitiveTarget_holds
