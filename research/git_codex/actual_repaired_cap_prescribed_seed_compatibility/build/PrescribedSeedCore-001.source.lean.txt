import GivenCoordinatesSeedMain
import SelectedSelfPacket
import GivenSeedPlumbingJets
import GivenJetsGlobalCore
import FixedBoundaryEnrichment

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalSameCapBoundaryFrame
open ActualIntegerFramingObstruction ActualUnitCapSelfPairPreservation
open ActualRepairedCapNativeLedger ActualRepairedCapFinitePlumbing
open ActualOriginalFiniteSelfPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalIsolatedMixedPlumbing OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualFinitePlumbingRooms
open ActualSmoothNormalTrivialization

theorem repairedSelectedSeedCompatibilityTarget_holds : repairedSelectedSeedCompatibilityTarget := by
  intro X _ _ _ _ cap g C hc c beta M Dold theta0 a U caller R old m D
  dsimp only
  let L := R.repaired.F.L m
  let f := L.capNew
  let B := (R.repaired.F.Match m).integer.coordinates
  let SF := D.selfFamily
  have ledger := actual_repaired_cap_native_ledger X cap g C hc c beta M Dold
    theta0 a U caller R old m
  obtain ⟨A⟩ := selected_self_packet_of_family SF L.smooth.continuous
    (isCompact_closedBall _ _) ledger.generic.no_self_triples
  let P := A.packet
  let e := A.physicalEquiv
  obtain ⟨F,hFv,hFOmega⟩ := actual_given_smooth_coordinates_free_seed X f L.smooth disk
    (isCompact_closedBall _ _) B
  have hcenters : ∀ i : P.representatives,
      i.val.val.1∈interior disk ∧ i.val.val.2∈interior disk := by
    intro i
    have hi : i.val.val.1∈disk ∧ i.val.val.2∈disk ∧
        i.val.val.1≠i.val.val.2 ∧ f i.val.val.1=f i.val.val.2 := i.val.property
    exact ActualOriginalBoundarySelfCleaning.boundary_clean_pair_interior f
      ledger.generic.boundary_clean _ _ hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  obtain ⟨J,hJF⟩ := given_free_plumbing_jets f L.smooth disk (isCompact_closedBall _ _)
    P hcenters F
  obtain ⟨G,hGJ⟩ := given_jets_global_compatibility f disk (isCompact_closedBall _ _)
    P hcenters J
  refine ⟨P,e,G,?_,?_,A.labels,A.same_normal_form,A.target_cell,?_,?_⟩
  · rw [hGJ,hJF]
    exact hFv
  · rw [hGJ,hJF]
    exact hFOmega
  · intro i
    rw [hGJ]
    exact (J.rooms.room_subset_target i).trans (A.target_cell i)
  · intro i
    apply (SF.avoids_existing_mixed (e i)).mono_left
    intro x hx
    have hcell := A.target_cell i hx
    rcases hcell with ⟨p,hp,hpx⟩|⟨p,hp,hpx⟩
    · exact hpx ▸ (SF.localData (e i)).localData.left_closed_in hp
    · exact hpx ▸ (SF.localData (e i)).localData.right_closed_in hp

end Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
#print axioms Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.repairedSelectedSeedCompatibilityTarget_holds
