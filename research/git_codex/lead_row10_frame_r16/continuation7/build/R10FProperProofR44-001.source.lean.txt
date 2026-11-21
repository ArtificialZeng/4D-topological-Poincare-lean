import R10FRetainedEndR44
import R10FProperFromBareR43
import R10FFrameR43

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Metric Topology TopologicalSpace Function
open scoped ContinuousMap

namespace Poincare4D.R10F.R44

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4
open CoreCassonTarget (NoTerminalVertices)
open IdealHandleModel ActualAlphaDesign
open R42 R43

/-- `IdealHandleModel.Handle` is not compact (its open normal disk has no maximum norm). -/
theorem not_compact_handle : ¬ CompactSpace IdealHandleModel.Handle := by
  intro hc
  have hcomp : IsCompact (univ : Set IdealHandleModel.Handle) := isCompact_univ
  let z₀ : IdealHandleModel.Handle := ⟨(0, 0), by simp, by norm_num⟩
  obtain ⟨z, _, hzmax⟩ := hcomp.exists_isMaxOn ⟨z₀, mem_univ _⟩
    (continuous_subtype_val.snd.norm).continuousOn
  have hzlt : ‖z.val.2‖ < 4 := z.property.2
  let r : ℝ := (‖z.val.2‖ + 4) / 2
  have hr_gt : ‖z.val.2‖ < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr_gt
  have hr_lt : r < 4 := by dsimp [r]; linarith
  have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  let w : IdealHandleModel.Handle := ⟨(0, (r : ℂ)), by simp, by rwa [hr_norm]⟩
  have hle : ‖w.val.2‖ ≤ ‖z.val.2‖ := hzmax (mem_univ w)
  change ‖(r : ℂ)‖ ≤ ‖z.val.2‖ at hle
  rw [hr_norm] at hle
  linarith

/-- On any meeting, `M.B.openDesign` cannot be compact (its continuous image `Y` is homeomorphic
to the noncompact `IdealHandleModel.Handle`). -/
theorem not_compact_openDesign {T : LevelTree} {O : OrderedAssociation T}
    {D : SBDefiningData T} {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y) :
    ¬ IsCompact M.B.openDesign := by
  intro hC
  have hpre : M.g ⁻¹' M.B.openDesign = univ := by rw [← M.g_range, preimage_range]
  have hC_des : IsCompact (univ : Set (DesignSpace O.readout)) :=
    hpre ▸ M.g_embedding.isInducing.isCompact_preimage' hC (by rw [M.g_range])
  have hC_sp : IsCompact (univ : Set M.B.Space) := by
    have hsurj : Surjective (M.B.q ∘ M.g) := (design_beta_proper_quotient M).2.surjective
    rw [← hsurj.range_eq, ← image_univ]
    exact hC_des.image (M.B.q.continuous.comp M.g.continuous)
  have hC_Y : IsCompact (univ : Set Y) := by
    rw [← M.r.surjective.range_eq, ← image_univ]
    exact hC_sp.image M.r.continuous
  have hrel := (actualAlphaRecognition_holds T O.base_infinite O.readout O.readout_valid
    M.θ M.admissible).2.2 M.qA M.alpha_exact
  obtain ⟨a, _, _⟩ := hrel.2.1 (fun _ => 1) continuous_const (fun _ => zero_lt_one)
  have hC_H : IsCompact (univ : Set IdealHandleModel.Handle) := by
    rw [← a.symm.surjective.range_eq, ← image_univ]
    exact hC_Y.image a.symm.continuous
  exact not_compact_handle (isCompact_univ_iff.mp hC_H)

/-- T2 CLOSURE (LEAF #12): For EVERY `MeetingR4 O D Y` on actual defining data (`DefinesActual D`),
EVERY bare gap is compact! This closes `BareGapCompactLeaf` outright without any extra hypothesis. -/
theorem bareGapCompact_of_meeting {T : LevelTree} {O : OrderedAssociation T}
    {D : SBDefiningData T} {Y : Type} [MetricSpace Y]
    (M : MeetingR4 O D Y) (hD : R10F.DefinesActual D) :
    BareGapCompactLeaf M := by
  have hT : CoreCassonTarget.NoTerminalVertices T := D.infinite
  change D = ActualStableStage.definingData T hT at hD
  subst hD
  letI : LocallyConnectedSpace (ActualStableStage.definingData T hT).Retained :=
    actual_retained_locallyConnected rfl
  intro j
  let U : Set _ := connectedComponentIn M.B.openDesignᶜ j.val
  have hU_open : IsOpen U :=
    (M.B.design_closed.preimage continuous_subtype_val).isOpen_compl.connectedComponentIn
  have hF_sub : frontier U ⊆ designFiber M (M.B.q j.val) := by
    intro x hx
    have hxG : x ∈ M.B.bareGap j := hx.1
    have hxnotU : x ∉ U := fun h => hx.2 (by rwa [hU_open.interior_eq])
    have hxDes : x ∈ M.B.openDesign := by
      by_contra hnot
      exact hxnotU ((bareGap_inter_unexplored M.B j).subset ⟨hxG, hnot⟩)
    exact ⟨hxDes, bareGap_q_constant M.B j hxG (subset_closure (mem_connectedComponentIn j.property))⟩
  have hF_comp : IsCompact (frontier U) :=
    (designFiber_compact M (M.B.q j.val)).of_isClosed_subset isClosed_frontier hF_sub
  obtain ⟨K', E, hK', _, hEpre, hK'c, hEFc⟩ :=
    exists_connected_end_retained T hT (frontier U) hF_comp
  have hEcov : E ⊆ U ∪ (M.B.bareGap j)ᶜ := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · right; intro hxG; exact hEFc hx ⟨hxG, by rwa [hU_open.interior_eq]⟩
  have hEdisj : E ∩ (U ∩ (M.B.bareGap j)ᶜ) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨_, hxU, hxGc⟩
    exact hxGc (subset_closure hxU)
  rcases (isPreconnected_iff_subset_of_disjoint.mp hEpre) U (M.B.bareGap j)ᶜ
      hU_open isClosed_closure.isOpen_compl hEcov hEdisj with hEU | hEGc
  · exfalso
    have hDes_sub : M.B.openDesign ⊆ K' := by
      intro x hx
      by_contra hnot
      exact (connectedComponentIn_subset M.B.openDesignᶜ j.val (hEU (hK'c hnot))) hx
    exact not_compact_openDesign M
      (hK'.of_isClosed_subset (M.B.design_closed.preimage continuous_subtype_val) hDes_sub)
  · have hG_sub : M.B.bareGap j ⊆ K' := by
      intro x hx
      by_contra hnot
      exact hEGc (hK'c hnot) hx
    exact hK'.of_isClosed_subset isClosed_closure hG_sub

/-- Properness of `M.B.q` follows unconditionally on actual defining data. -/
theorem proper_of_meeting {T : LevelTree} {O : OrderedAssociation T}
    {D : SBDefiningData T} {Y : Type} [MetricSpace Y]
    (M : MeetingR4 O D Y) (hD : R10F.DefinesActual D) :
    IsProperMap M.B.q :=
  (proper_iff_bareGap_compact M hD).mpr (bareGapCompact_of_meeting M hD)

/-- `GapAvoidsPositiveLeaf M` follows unconditionally on actual defining data. -/
theorem gapAvoidsPositive_of_meeting {T : LevelTree} {O : OrderedAssociation T}
    {D : SBDefiningData T} {Y : Type} [MetricSpace Y]
    (M : MeetingR4 O D Y) (hD : R10F.DefinesActual D) :
    GapAvoidsPositiveLeaf M :=
  (gapAvoidsPositive_iff_bareGap_compact M hD).mpr (bareGapCompact_of_meeting M hD)

/-- Non-vacuous unary instance of one-endedness of `D.Retained` (on the empty compact set). -/
theorem unary_retained_one_ended_nonvacuous :
    let D := ActualStableStage.definingData JointAssociation.unary R4NonVacuity.unary_nonterminal
    ∃ (K' E : Set D.Retained), IsCompact K' ∧ IsPreconnected E ∧ K'ᶜ ⊆ E := by
  obtain ⟨K', E, hK', _, hE, hK'c, _⟩ :=
    exists_connected_end_retained JointAssociation.unary R4NonVacuity.unary_nonterminal ∅ isCompact_empty
  exact ⟨K', E, hK', hE, hK'c⟩

end Poincare4D.R10F.R44
