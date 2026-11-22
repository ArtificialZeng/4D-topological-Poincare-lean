import R10FBareGapsR43

noncomputable section
set_option autoImplicit false
open Set Topology Function

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4
open R42

variable {T : LevelTree} {D : SBDefiningData T} {O : OrderedAssociation T}
  {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y)

/-- The geometric residue is compactness in the retained space of each
individual bare gap, including the independently indexed central gap. -/
def BareGapCompactLeaf : Prop :=
  ∀ j : M.B.Unexplored, IsCompact (M.B.bareGap j)

theorem bare_frontier_in_design (j : M.B.Unexplored) :
    frontier (M.B.bareGap j) ⊆ M.B.openDesign := by
  obtain ⟨i,hi⟩ := M.gapIndex.surjective (ConnectedComponents.mk j)
  rw [bareGap_eq_gapFor_mk, ← hi, ← M.gap_frontier, ← M.g_range]
  exact image_subset_range _ _

theorem preconnected_inter_frontier {X : Type} [TopologicalSpace X] {A K : Set X}
    (hA : IsPreconnected A) (hK : IsClosed K)
    (hin : (A ∩ interior K).Nonempty) (hout : (A ∩ Kᶜ).Nonempty) :
    (A ∩ frontier K).Nonempty := by
  by_contra h
  have hsub : A ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hi : x ∈ interior K
    · exact Or.inl hi
    · exact Or.inr (fun hk => h ⟨x,hx,subset_closure hk,hi⟩)
  have hd : A ∩ (interior K ∩ Kᶜ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨_,hi,hk⟩
    exact hk (interior_subset hi)
  rcases (isPreconnected_iff_subset_of_disjoint.mp hA)
      (interior K) Kᶜ isOpen_interior hK.isOpen_compl hsub hd with hi | hk
  · obtain ⟨x,hx,hn⟩ := hout
    exact hn (interior_subset (hi hx))
  · obtain ⟨x,hx,hn⟩ := hin
    exact hk hx (interior_subset hn)

theorem compact_gapPlus_of_bare [T2Space D.Retained] [LocallyCompactSpace D.Retained]
    [LocallyConnectedSpace D.Retained] (H : BareGapCompactLeaf M) :
    CompactGapPlusLeaf M.B := by
  letI : T2Space M.B.Space := M.r.isEmbedding.t2Space
  intro x
  rw [← beta_gapPlus_fiber]
  let y := M.B.q x.val
  let F := M.B.q ⁻¹' {y}
  have hF : IsClosed F := isClosed_singleton.preimage M.B.q.continuous
  obtain ⟨K,hK,hKi,_⟩ := exists_compact_between (designFiber_compact M y)
    isOpen_univ (subset_univ (designFiber M y))
  let S := frontier K ∩ F
  have hS : IsCompact S := hK.of_isClosed_subset (isClosed_frontier.inter hF)
    (inter_subset_left.trans hK.isClosed.frontier_subset)
  have hDis (z : D.Retained) (hz : z ∈ S) : z ∉ M.B.openDesign :=
    fun hD => hz.1.2 (hKi ⟨hD,hz.2⟩)
  have hFsup : F ⊆ M.B.support := by
    change M.B.q ⁻¹' {M.B.q x.val} ⊆ M.B.support
    rw [beta_gapPlus_fiber]
    exact connectedComponentIn_subset _ _
  have hCover : S ⊆ ⋃ j : M.B.Unexplored, interior (M.B.bareGap j) := by
    intro z hz
    rcases hFsup hz.2 with hg | hd
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hg
      have he : z ∈ interior (M.B.bareGap j) := by
        by_contra hh
        exact hDis z hz (bare_frontier_in_design M j ⟨subset_closure hj,hh⟩)
      exact mem_iUnion.mpr ⟨j,he⟩
    · obtain ⟨n,p,rfl⟩ := mem_iUnion.mp hd
      exact (hDis _ hz (M.B.disk_in_design n p)).elim
  obtain ⟨s,hs⟩ := hS.elim_finite_subcover (fun j => interior (M.B.bareGap j))
    (fun _ => isOpen_interior) hCover
  let K' := K ∪ ⋃ j ∈ s, M.B.bareGap j
  have hK' : IsCompact K' := hK.union (s.finite_toSet.isCompact_biUnion (fun j _ => H j))
  apply hK'.of_isClosed_subset hF
  intro z hz
  by_cases hzk : z ∈ K
  · exact Or.inl hzk
  · rcases hFsup hz with hg | hd
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hg
      have hsame : M.B.bareGap j ⊆ F := fun _ hw =>
        (bareGap_q_constant M.B j hw hj).trans hz
      obtain ⟨a,ha,haD⟩ := bareGap_has_anchor M j
      obtain ⟨b,hb,hbK⟩ := preconnected_inter_frontier (bareGap_preconnected M.B j)
        hK.isClosed ⟨a,ha,hKi ⟨haD,hsame ha⟩⟩ ⟨z,hj,hzk⟩
      have hbS : b ∈ S := ⟨hbK,hsame hb⟩
      obtain ⟨i,hi,hbi⟩ := mem_iUnion₂.mp (hs hbS)
      have eq := bareGap_off_design_eq M.B (hDis b hbS) hb (interior_subset hbi)
      exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,eq ▸ hj⟩)
    · obtain ⟨n,p,rfl⟩ := mem_iUnion.mp hd
      exact (hzk (interior_subset (hKi ⟨M.B.disk_in_design n p,hz⟩))).elim

theorem proper_iff_bareGap_compact (hD : R10F.DefinesActual D) :
    IsProperMap M.B.q ↔ BareGapCompactLeaf M := by
  constructor
  · intro hp j
    have hj : j.val ∈ M.B.bareGap j := subset_closure (mem_connectedComponentIn j.2)
    exact (hp.isCompact_preimage (isCompact_singleton (x := M.B.q j.val))).of_isClosed_subset
      isClosed_closure (fun _ hz => bareGap_q_constant M.B j hz hj)
  · intro h
    have hregion : D.region = CorrectedPresentation.definingRegion T := by
      change D = ActualStableStage.definingData T D.infinite at hD
      rw [hD]
      rfl
    letI : T2Space D.K := CorrectedPresentation.definingQuotientT2 D hregion
    letI : LocallyCompactSpace D.Retained :=
      (CorrectedPresentation.isOpen_retained D hregion).isOpenEmbedding_subtypeVal.locallyCompactSpace
    letI : LocallyConnectedSpace D.Retained := actual_retained_locallyConnected hD
    exact proper_of_actual_compact_gapPlus M hD (compact_gapPlus_of_bare M h)

end Poincare4D.R10F.R43
