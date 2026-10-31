import SameGGlobalPushOffCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGGlobalPushOff
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualGlobalPlumbingCompatibility ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualSameGPushOffCells ActualPlumbingCollisionClassification ActualSameGPushOffAggregate

theorem sameGGlobalPushOffTarget_holds : sameGGlobalPushOffTarget := by
  intro X _ _ _ _ cap S hS P G
  obtain ⟨D⟩ := sameGPushOffCellsTarget_holds X cap S P G
  obtain ⟨O,_hO,hSO,_hOG,r,hr,_hrr,hclass⟩ := actualPlumbingCollisionTarget_holds X cap S hS P G
  let epsilon := min (D.epsilon/2) (r/2)
  have he : 0 < epsilon := lt_min (half_pos D.epsilon_pos) (half_pos hr)
  have heD : epsilon < D.epsilon :=
    (min_le_left _ _).trans_lt (half_lt_self D.epsilon_pos)
  have her : epsilon < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hSmall : ∀ delta∈ball (0:ℂ) epsilon,delta∈ball (0:ℂ) D.epsilon :=
    fun _ hd => ball_subset_ball heD.le hd
  have hLaw : ∀ delta,delta∈ball (0:ℂ) epsilon → delta≠0 → GlobalCollisionLaw G delta := by
    intro delta hd hne
    exact global_collision_from_room G D O r hr hSO hclass delta (hSmall delta hd)
      (ball_subset_ball her.le hd) hne
  have hPairs : ∀ delta,delta∈ball (0:ℂ) epsilon → delta≠0 →
      globalSourceHits G delta=range (indexedSourcePair G delta) := by
    intro delta hd hne
    exact global_hits_eq_range G D delta (hSmall delta hd) (hLaw delta hd hne)
  have hPhysical : ∀ delta,delta∈ball (0:ℂ) epsilon → delta≠0 →
      globalPhysicalHits G delta=physicalUnion G delta := by
    intro delta hd hne
    exact global_physical_eq_union G D delta (hSmall delta hd) (hPairs delta hd hne)
  refine ⟨{
    cells := D
    epsilon := epsilon
    epsilon_pos := he
    epsilon_lt_cells := heD
    epsilon_lt_rho := heD.trans D.epsilon_lt_rho
    global_collision := hLaw
    source_pairs := hPairs
    source_pairs_injective := fun delta hd hne =>
      indexed_sources_injective G D delta (hSmall delta hd) hne
    physical_exact := hPhysical
    source_finite := fun delta hd hne => global_source_finite G delta (hPairs delta hd hne)
    physical_finite := ?_
    source_count := fun delta hd hne =>
      global_source_count G D delta (hSmall delta hd) hne (hPairs delta hd hne)
    physical_count := ?_
  }⟩
  · intro delta hd hne
    rw [hPhysical delta hd hne]
    exact physical_union_finite G delta
  · intro delta hd hne
    rw [hPhysical delta hd hne]
    exact physical_union_count_of_cells G D delta (hSmall delta hd) hne

end Poincare4D.ActualSameGGlobalPushOff
#print axioms Poincare4D.ActualSameGGlobalPushOff.sameGGlobalPushOffTarget_holds
