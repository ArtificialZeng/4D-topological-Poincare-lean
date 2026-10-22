import GlobalPlumbingMix

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingCompatibility
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

/-- FULL compatibility in the explicitly empty-family case: the genuine
free immersed H already suffices, and all local matching fields are empty. -/
def compatible_of_empty_representatives (J : PlumbingJetData d S P)
    [IsEmpty P.representatives] : CompatiblePlumbingData d S P where
  jets := J
  Omega := J.free.Omega
  open_Omega := J.free.open_Omega
  source_sub := J.free.source_sub
  rho := J.free.rho
  rho_pos := J.free.rho_pos
  delta := J.rooms.radius
  delta_pos := J.rooms.radius_pos
  delta_room := le_rfl
  source_interior := fun i=>isEmptyElim i
  H := J.free.H
  smooth := J.free.smooth
  zero := J.free.zero
  rank := J.free.rank
  left_source_room := fun i=>isEmptyElim i
  right_source_room := fun i=>isEmptyElim i
  left_matches := fun i=>isEmptyElim i
  right_matches := fun i=>isEmptyElim i
  actual_transition := fun i=>isEmptyElim i

/-- Actual nonempty-family conjugated transition is also recorded at CP1;
it does NOT require, or assert, a global glued thickening. -/
theorem actual_local_transition (J : PlumbingJetData d S P)
    (i : P.representatives) (z : Ambient) :
    H0 (P.normal_form i) ((J.left i).change.Lambda z)=
      H1 (P.normal_form i) ((J.right i).change.Lambda
        (plumbingTransition (J.left i).change (J.right i).change z)) := by
  change (P.normal_form i).chart.symm ((J.left i).change.Lambda z)=
    (P.normal_form i).chart.symm
      (((J.right i).change.Lambda
        ((J.right i).change.Lambda.symm (((J.left i).change.Lambda z).swap))).swap)
  rw [(J.right i).change.Lambda.apply_symm_apply,Prod.swap_swap]

/-- Exact frozen CP1 Prop. FULL global target is intentionally a different Prop. -/
theorem exact_raw_jet_target : actualPlumbingJetTarget := actualPlumbingJetTarget_holds

/-- Literal expanded raw-data consumer, including both actual coordinate jets
and the exact nonzero-framing-unconstrained conjugated transitions. -/
theorem expanded_actual_raw_jet_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (hr : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z∈S, JFour.IsInteriorPoint (d z))
    (P : IsolatedDoublePointPacket d S)
    (hcenters : ∀ i : P.representatives,
      i.val.val.1∈interior S ∧ i.val.val.2∈interior S),
    ∃ J : PlumbingJetData d S P,
      ∀ (i : P.representatives) z,
        H0 (P.normal_form i) ((J.left i).change.Lambda z)=
          H1 (P.normal_form i) ((J.right i).change.Lambda
            (plumbingTransition (J.left i).change (J.right i).change z)) := by
  intro X _ _ _ _ d hd S hS _ hr hi P hcenters
  obtain ⟨J⟩ := actualPlumbingJetTarget_holds X d hd S hS hr hi P hcenters
  exact ⟨J,actual_local_transition J⟩

/-- Exact CP2 center-jet leaf for both original branches in the SAME P chart. -/
def BothMixCenterJets (J : PlumbingJetData d S P) (i : P.representatives) (alpha : ℂ → ℝ) : Prop :=
  HasFDerivAt (branchCoordinateMix J.free i.val.val.1 (P.normal_form i).chart
    (J.left i).change alpha) (J.left i).change.Lambda.toContinuousLinearMap (0,0) ∧
  HasFDerivAt (branchCoordinateMix J.free i.val.val.2 (swappedChart (P.normal_form i).chart)
    (J.right i).change alpha) (J.right i).change.Lambda.toContinuousLinearMap (0,0)

theorem actual_two_branch_mix_center_jets (J : PlumbingJetData d S P)
    (hcenters : ∀ i : P.representatives, i.val.val.1∈interior S ∧ i.val.val.2∈interior S)
    (i : P.representatives) (alpha : ℂ → ℝ) (ha : DifferentiableAt ℝ alpha 0) :
    BothMixCenterJets J i alpha := by
  let C := P.normal_form i
  have hz : (0:ℂ)∈ball 0 C.radius := mem_ball_self C.radius_pos
  have hsL : d i.val.val.1∈C.chart.source := by simpa only [add_zero] using C.left_mem 0 hz
  have haL : C.chart (d i.val.val.1)=(0,0) := by simpa only [add_zero] using C.left_axis 0 hz
  have hsR : d i.val.val.2∈(swappedChart C.chart).source :=
    mem_swappedChart_source C.chart (by simpa only [add_zero] using C.right_mem 0 hz)
  have haR : swappedChart C.chart (d i.val.val.2)=(0,0) := by
    change (C.chart (d i.val.val.2)).swap=(0,0)
    have hh : C.chart (d i.val.val.2)=(0,0) := by simpa only [add_zero] using C.right_axis 0 hz
    rw [hh]
    rfl
  exact ⟨actual_branch_mix_center_jet J.free _
      (J.free.source_sub (interior_subset (hcenters i).1)) C.chart (J.left i) hsL haL alpha ha,
    actual_branch_mix_center_jet J.free _
      (J.free.source_sub (interior_subset (hcenters i).2)) (swappedChart C.chart)
      (J.right i) hsR haR alpha ha⟩

/-- Raw d/S/P produces all data and BOTH actual interpolation center jets.
No desired coordinate-jet, compatibility, local addition or successful global
pasting hypothesis is hidden in this theorem. This is a CP2 LEAF, not CP2 gluing. -/
theorem expanded_actual_raw_mix_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (hr : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z∈S, JFour.IsInteriorPoint (d z))
    (P : IsolatedDoublePointPacket d S)
    (hcenters : ∀ i : P.representatives,
      i.val.val.1∈interior S ∧ i.val.val.2∈interior S),
    ∃ J : PlumbingJetData d S P, ∀ (i : P.representatives) (alpha : ℂ → ℝ),
      DifferentiableAt ℝ alpha 0 → BothMixCenterJets J i alpha := by
  intro X _ _ _ _ d hd S hS _ hr hi P hcenters
  obtain ⟨J⟩ := actualPlumbingJetTarget_holds X d hd S hS hr hi P hcenters
  exact ⟨J,actual_two_branch_mix_center_jets J hcenters⟩

/-- The separately frozen FULL result is really proved when P is empty. -/
theorem actual_empty_global_compatibility
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (hr : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z∈S, JFour.IsInteriorPoint (d z))
    (P : IsolatedDoublePointPacket d S)
    (hcenters : ∀ i : P.representatives,
      i.val.val.1∈interior S ∧ i.val.val.2∈interior S)
    (hempty : P.representatives=∅) : Nonempty (CompatiblePlumbingData d S P) := by
  letI : IsEmpty P.representatives := ⟨fun i=>by simpa only [hempty,mem_empty_iff_false] using i.property⟩
  obtain ⟨J⟩ := actualPlumbingJetTarget_holds X d hd S hS hr hi P hcenters
  exact ⟨compatible_of_empty_representatives J⟩

end Poincare4D.ActualGlobalPlumbingCompatibility
