import R10FStatementsR42
import R10FComponentsR42
import RGCNonVacuity

/-! With the metrizability already in the meeting, properness has an exact
geometric residue: compactness of each gap-plus, including exceptional gaps. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Function

namespace Poincare4D.R10F.R42

theorem proper_of_compact_connected_fibers
    {X Y : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hq : IsQuotientMap f)
    (hc : ∀ y, IsCompact (f ⁻¹' {y})) (hcon : ∀ y, IsPreconnected (f ⁻¹' {y})) :
    IsProperMap f := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous, ?_, hc⟩
  intro A hA
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hd : f ⁻¹' {y} ⊆ Aᶜ := by
    intro x hx hxA
    exact hy ⟨x,hxA,hx⟩
  obtain ⟨K,hK,hki,hka⟩ := exists_compact_between (hc y) hA.isOpen_compl hd
  have hfr : IsCompact (frontier K) :=
    hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset
  let V : Set Y := (f '' frontier K)ᶜ
  have hV : IsOpen V := (hfr.image hq.continuous).isClosed.isOpen_compl
  have hyV : y ∈ V := by
    rintro ⟨x,hx,he⟩
    exact hx.2 (hki he)
  let W : Set Y := {z | z ∈ V ∧ f ⁻¹' {z} ⊆ interior K}
  have hW : f ⁻¹' W = f ⁻¹' V ∩ interior K := by
    ext x
    constructor
    · rintro ⟨hx,hh⟩
      exact ⟨hx, hh rfl⟩
    · rintro ⟨hx,hxK⟩
      refine ⟨hx, fun z hz => ?_⟩
      by_contra hzi
      have hcover : f ⁻¹' {f x} ⊆ interior K ∪ Kᶜ := by
        intro w hw
        by_cases hwi : w ∈ interior K
        · exact Or.inl hwi
        · exact Or.inr (fun hwK => hx ⟨w,⟨subset_closure hwK,hwi⟩,hw⟩)
      have hd' : (f ⁻¹' {f x}) ∩ (interior K ∩ Kᶜ) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨_,hwi,hwo⟩
        exact hwo (interior_subset hwi)
      rcases isPreconnected_iff_subset_of_disjoint.mp (hcon (f x))
          (interior K) Kᶜ isOpen_interior hK.isClosed.isOpen_compl hcover hd' with h | h
      · exact hzi (h hz)
      · exact h (by rfl : x ∈ f ⁻¹' {f x}) (interior_subset hxK)
  have hWO : IsOpen W := by
    apply hq.isCoinducing.isOpen_preimage.mp
    rw [hW]
    exact (hV.preimage hq.continuous).inter isOpen_interior
  apply Filter.mem_of_superset (hWO.mem_nhds ⟨hyV,hki⟩)
  rintro z ⟨_,hz⟩ ⟨x,hxa,he⟩
  exact hka (interior_subset (hz he)) hxa

section Beta
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4

variable {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentationR4 D)

theorem beta_gapPlus_fiber (x : B.support) :
    B.q ⁻¹' {B.q x.val} = B.gapPlus x := by
  ext y
  change B.q y = B.q x.val ↔ y ∈ connectedComponentIn B.support x.val
  by_cases hy : y ∈ B.support
  · rw [B.q_eq_iff_of_mem_support hy x.2]
    rw [connectedComponentIn_eq_image x.2]
    constructor
    · intro h
      exact ⟨⟨y,hy⟩, componentLabel_eq_iff.mp h.symm, rfl⟩
    · rintro ⟨z,hz,hzy⟩
      have he : z = (⟨y,hy⟩ : B.support) := Subtype.ext hzy
      subst z
      exact (componentLabel_eq_iff.mpr hz).symm
  · constructor
    · intro he
      exact (hy (B.singleton_off_support hy he ▸ x.2)).elim
    · intro h
      exact (hy (connectedComponentIn_subset _ _ h)).elim

def CompactGapPlusLeaf : Prop :=
  ∀ x : B.support, IsCompact (B.gapPlus x)

theorem proper_iff_compact_gapPlus [T2Space D.Retained] [LocallyCompactSpace D.Retained]
    [T2Space B.Space] : IsProperMap B.q ↔ CompactGapPlusLeaf B := by
  constructor
  · intro h x
    rw [← beta_gapPlus_fiber B x]
    exact h.isCompact_preimage isCompact_singleton
  · intro h
    apply proper_of_compact_connected_fibers B.quotient_q
    · intro y
      obtain ⟨x,rfl⟩ := B.quotient_q.surjective y
      by_cases hx : x ∈ B.support
      · rw [beta_gapPlus_fiber B ⟨x,hx⟩]
        exact h ⟨x,hx⟩
      · have he : B.q ⁻¹' {B.q x} = {x} := by
          ext z
          change B.q z = B.q x ↔ z = x
          exact ⟨fun hh => (B.singleton_off_support hx hh.symm).symm, fun hh => congrArg B.q hh⟩
        rw [he]
        exact isCompact_singleton
    · intro y
      obtain ⟨x,rfl⟩ := B.quotient_q.surjective y
      by_cases hx : x ∈ B.support
      · rw [beta_gapPlus_fiber B ⟨x,hx⟩]
        exact isPreconnected_connectedComponentIn
      · have he : B.q ⁻¹' {B.q x} = {x} := by
          ext z
          change B.q z = B.q x ↔ z = x
          exact ⟨fun hh => (B.singleton_off_support hx hh.symm).symm, fun hh => congrArg B.q hh⟩
        rw [he]
        exact isPreconnected_singleton

theorem proper_of_actual_compact_gapPlus {O : OrderedAssociation T} {Y : Type} [MetricSpace Y]
    (M : MeetingR4 O D Y) (hD : R10F.DefinesActual D)
    (h : CompactGapPlusLeaf M.B) : IsProperMap M.B.q := by
  have hregion : D.region = CorrectedPresentation.definingRegion T := by
    change D = ActualStableStage.definingData T D.infinite at hD
    rw [hD]
    rfl
  letI : T2Space D.K := CorrectedPresentation.definingQuotientT2 D hregion
  letI : T2Space M.B.Space := M.r.isEmbedding.t2Space
  letI : LocallyCompactSpace D.Retained :=
    (CorrectedPresentation.isOpen_retained D hregion).isOpenEmbedding_subtypeVal.locallyCompactSpace
  exact (proper_iff_compact_gapPlus M.B).mpr h

end Beta
end Poincare4D.R10F.R42
