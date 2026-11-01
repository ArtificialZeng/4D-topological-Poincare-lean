import SelectedOpenBranches
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualDoublePointNormalForm ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing
open OriginalRawGenericWhitneyFilling
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {f g : ℂ → X} {S C : Set ℂ} {Q : FiniteMixedPlumbingFamily f g S C}

/-- The exact packet bridge, with all physical centers/source labels and the
chosen actual chart/radius. No normal form or ordering is reselected. -/
structure SelectedSelfPacketData (SF : FiniteSelfPlumbingFamily f g S C Q) where
  packet : IsolatedDoublePointPacket f S
  physicalEquiv : packet.representatives ≃ SelfCenters f S
  labels : ∀ i : packet.representatives,
    (physicalEquiv i).val=f i.val.val.1 ∧
    i.val.val.1=SF.leftPoint (physicalEquiv i) ∧ i.val.val.2=SF.rightPoint (physicalEquiv i)
  same_normal_form : ∀ i : packet.representatives,
    (packet.normal_form i).chart=((SF.localData (physicalEquiv i)).localData.plumbing.normalForm).chart ∧
    (packet.normal_form i).radius=((SF.localData (physicalEquiv i)).localData.plumbing.normalForm).radius
  target_cell : ∀ i : packet.representatives,
    packet.target i⊆selfCell (SF.localData (physicalEquiv i))

theorem selected_self_packet_of_family (SF : FiniteSelfPlumbingFamily f g S C Q)
    (hf : Continuous f) (hS : IsCompact S) (hNo : selfTriples f S=∅) :
    Nonempty (SelectedSelfPacketData SF) := by
  let E := selectedPhysicalEquiv SF
  let B : ∀ i : selectedRepresentatives SF,SelectedOpenBranches SF i :=
    fun i=>Classical.choice (selected_open_branches_holds SF hf hS hNo i)
  obtain ⟨mate,hm,hne,hswap⟩ := actual_pair_swap_involution f S
  have horbit := selected_orbits SF hNo mate hm hne hswap
  have hpair : Pairwise (fun i j : selectedRepresentatives SF=>Disjoint (B i).target (B j).target) := by
    intro i j hij
    exact (SF.neighborhoods_disjoint (E.injective.ne hij)).mono
      (B i).target_old_neighborhood (B j).target_old_neighborhood
  have hisol : ∀ i : selectedRepresentatives SF,
      (B i).target∩doublePointImages f S={f i.val.val.1} := by
    intro i
    ext q
    constructor
    · rintro ⟨hqV,hqI⟩
      have hqR : q∈range (fun j : selectedRepresentatives SF=>f j.val.val.1) := by
        rw [selected_image_range SF]
        exact hqI
      obtain ⟨j,rfl⟩ := hqR
      by_cases hji : j=i
      · subst j
        exact mem_singleton _
      · exact False.elim (Set.disjoint_left.mp (hpair (Ne.symm hji)) hqV (B j).target_center)
    · intro hq
      rw [mem_singleton_iff] at hq
      subst q
      refine ⟨(B i).target_center,?_⟩
      rw [←selected_image_range SF]
      exact mem_range_self i
  let P : IsolatedDoublePointPacket f S := {
    mate := mate
    mate_involutive := hm
    mate_ne := hne
    mate_swap := hswap
    representatives := selectedRepresentatives SF
    representatives_finite := selected_representatives_finite SF
    representative_orbits := horbit
    matching_bijective := matching_endpoints_fixed mate hm _ horbit
    image_injective := selected_images_injective SF
    image_range := selected_image_range SF
    normal_form := selectedNormalForm SF
    target := fun i=>(B i).target
    target_open := fun i=>(B i).target_open
    target_center := fun i=>(B i).target_center
    target_chart := fun i=>(B i).target_chart
    target_pairwise := hpair
    target_isolates := hisol
    source_left := fun i=>(B i).left
    source_right := fun i=>(B i).right
    source_left_open := fun i=>(B i).left_open
    source_right_open := fun i=>(B i).right_open
    source_left_center := fun i=>(B i).left_center
    source_right_center := fun i=>(B i).right_center
    source_disjoint := fun i=>(B i).disjoint
    source_left_target := fun i=>(B i).left_target
    source_right_target := fun i=>(B i).right_target
    source_left_domain := fun i=>(B i).left_domain
    source_right_domain := fun i=>(B i).right_domain
    source_left_axis := fun i=>(B i).left_axis
    source_right_axis := fun i=>(B i).right_axis
    no_hidden_sheet := fun i=>(B i).no_hidden }
  exact ⟨{
    packet := P
    physicalEquiv := E
    labels := selected_physical_labels SF
    same_normal_form := fun i=>⟨selectedNormalForm_chart SF i,selectedNormalForm_radius SF i⟩
    target_cell := fun i=>(B i).target_old_cell }⟩
end Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
