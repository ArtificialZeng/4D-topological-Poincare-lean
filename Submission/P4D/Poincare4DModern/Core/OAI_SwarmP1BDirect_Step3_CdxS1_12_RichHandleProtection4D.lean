import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_09_RichSlotGuard4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_36_RichActiveLocusProtection4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_15_RichOriginalBaseClear4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000

noncomputable section
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private s2p1_term_sub_h1_int from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P1_02_TopDownAssembly4D
open private close3A_t6_collar_disj_foreign_H5U from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D

section ProtectedHandle

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

variable (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)

def cdxS1_richH2 (h : CdxUltra3ARichHdl P1) : Set M :=
  (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support

theorem cdxS1_richH2_sub_base (h : CdxUltra3ARichHdl P1) :
    cdxS1_richH2 P1 h ⊆ (P1.T6₁ h.1).baseCarrier :=
  (image_mono ((cdxUltra3A_rich_h2_sub_tower P1 h).trans subset_union_left)).trans subset_union_left

/-- Every cap on a different handle misses the entire active subtree, not
only the internal push locus. -/
theorem cdxS1_richCap7_disj_otherH2 (a : CdxUltra3APlusTerm P1)
    (h : CdxUltra3ARichHdl P1) (hne : cdxUltra3A_termHandle P1 a ≠ h) :
    Disjoint (range (P1.cap7_pos a.1 a.2).disc.disc.core) (cdxS1_richH2 P1 h) := by
  by_cases hl : a.1 = h.1
  · rcases a with ⟨l,t⟩
    rcases h with ⟨k,i,j⟩
    dsimp only at hl
    subst k
    let T6 := P1.T6₁ l
    let dec := P1.dec₁ l
    rw [disjoint_left]
    rintro _ ⟨u,rfl⟩ ⟨x,hx,heq⟩
    have hx1 : x ∈ (dec.h₁ i).support :=
      (congrArg Tower.support (dec.eq₂ i) ▸ Tower.child_subset _ j.1) hx
    have hxT : x ∈ T6.tower.support :=
      cdxUltra3A_rich_h2_sub_tower P1 ⟨l,i,j⟩ hx
    by_cases hu : ‖(u : Euc2)‖ < 1
    · have hc := (P1.cap7_pos l t).disc.disc.extMap_eq (u,⟨0,mem_closedBall_self zero_le_one⟩)
      exact cdxUltra3A_richCap7_open_own P1 ⟨l,t⟩ u.1 hu
        (hc.symm ▸ heq ▸ (Or.inl ⟨x,Or.inl hxT,rfl⟩ : T6.Φ x ∈ T6.baseCarrier))
    · have hu1 : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hb : (P1.cap7_pos l t).disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary t.1).support := by
        rw [← p1bStep3_outletDisk_core_bdy_eq (P1.cap7_pos l t)]
        exact ⟨u,hu1,rfl⟩
      obtain ⟨y,hy,hyEq⟩ := hb
      have hyx := T6.injective (T6.base_sub (Or.inl (T6.tower.outlet_subset t.1 hy)))
        (T6.base_sub (Or.inl hxT)) (hyEq.trans heq.symm)
      have hy2 := cdxS2P2_plus_terminal_interior dec T6.admissible t.1 hy
      have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
      by_cases hi : (dec.terminalToSigma t.1).1.1 = i
      · subst i
        have hj : (dec.terminalToSigma t.1).1.2.1 ≠ j.1 := by
          intro hEq
          apply hne
          exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext hEq))))
        have ha₂ : (Tower.attach (dec.r₂ (dec.terminalToSigma t.1).1.1)
          (dec.h₂ (dec.terminalToSigma t.1).1.1)).Admissible := dec.eq₂ _ ▸ ha₁.sub _
        exact disjoint_left.mp (ha₂.sibling_interior_disjoint hj) hy2 (hyx.symm ▸ hx)
      · exact disjoint_left.mp (ha₁.sibling_interior_disjoint hi)
          (s2p1_term_sub_h1_int dec T6.admissible t.1 hy) (hyx.symm ▸ hx1)
  · exact (cdxUltra3A_richCap7_foreign_base P1 a h.1 hl).mono_right (cdxS1_richH2_sub_base P1 h)

theorem cdxS1_rich_room_disj_foreign_base (h : CdxUltra3ARichHdl P1)
    (l : OG.κ) (hne : h.1 ≠ l) :
    Disjoint (P1.W_h h) (P1.T6₁ l).baseCarrier := by
  refine (Disjoint.union_right ?_ ?_).mono_left (P1.hWh_sub_H5U h)
  · exact (H5.U_pw hne).mono_right ((image_mono (P1.T6₁ l).base_sub).trans (P1.T6₁ l).image_sub)
  · exact (close3A_t6_collar_disj_foreign_H5U (P1.T6₁ l) hne.symm).symm

/-- All globally protected sets while processing one handle. -/
def cdxS1_richKeep (h : CdxUltra3ARichHdl P1) (todo : Finset (CdxUltra3ARichHdl P1)) : Set M :=
  (⋃ l : {l : OG.κ // l ≠ h.1}, (P1.T6₁ l.1).baseCarrier) ∪
  (⋃ q : CdxUltra3ARichHdl P1, closure (P1.U_A1 q)) ∪
  (⋃ q : CdxUltra3ARichHdl P1, range (P1.D_pos3 q).disc.core) ∪
  (⋃ a : {a : CdxUltra3APlusTerm P1 // cdxUltra3A_termHandle P1 a ∉ insert h todo},
    range (P1.cap7_pos a.1.1 a.1.2).disc.disc.core) ∪
  (⋃ q ∈ todo, (P1.slot_r3 q).closedCarrier)

theorem cdxS1_richKeep_closed (h : CdxUltra3ARichHdl P1) (todo : Finset (CdxUltra3ARichHdl P1)) :
    IsClosed (cdxS1_richKeep P1 h todo) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hbase : LocallyFinite (fun l => (P1.T6₁ l).baseCarrier) :=
    p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1)
      (by omega) (by omega) _ fun l _ hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx
  have hcap : LocallyFinite (fun a : CdxUltra3APlusTerm P1 => range (P1.cap7_pos a.1 a.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 1) (m_del := 1)
      (by omega) (by omega) _ (cdxUltra3A_richCap7_mixed P1)
  have hroom : LocallyFinite (fun h : CdxUltra3ARichHdl P1 => closure (P1.U_A1 h)) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1)
      (by omega) (by omega) (fun l p => closure (P1.U_A1 ⟨l,p⟩))
      (fun l p _ hx => p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ l)
        (P1.hWh_sub_H5U ⟨l,p⟩ (P1.hUA1_cl_sub ⟨l,p⟩ hx).1))
  have hdisc : LocallyFinite (fun h : CdxUltra3ARichHdl P1 => range (P1.D_pos3 h).disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1)
      (by omega) (by omega) (fun l p => range (P1.D_pos3 ⟨l,p⟩).disc.core)
      (fun l p _ hx => p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ l)
        (P1.hWh_sub_H5U ⟨l,p⟩ (P1.hVext_sub_W ⟨l,p⟩
          (P1.hDpos3_sub_Vext ⟨l,p⟩ ((P1.D_pos3 ⟨l,p⟩).disc.range_core_subset hx)))))
  exact (((((hbase.comp_injective Subtype.val_injective).isClosed_iUnion
    fun l => (P1.T6₁ l.1).isCompact_baseCarrier.isClosed).union
    (hroom.isClosed_iUnion fun _ => isClosed_closure)).union
    (hdisc.isClosed_iUnion fun q => (isCompact_range (P1.D_pos3 q).disc.core.continuous).isClosed)).union
    ((hcap.comp_injective Subtype.val_injective).isClosed_iUnion fun a =>
      (isCompact_range (P1.cap7_pos a.1.1 a.1.2).disc.disc.core.continuous).isClosed)).union
      (todo.finite_toSet.isClosed_biUnion fun q _ => (P1.slot_r3 q).isCompact_closedCarrier.isClosed)

theorem cdxS1_richKeep_slot_disj (h : CdxUltra3ARichHdl P1)
    (todo : Finset (CdxUltra3ARichHdl P1)) (hnot : h ∉ todo) :
    Disjoint (P1.slot_r3 h).closedCarrier (cdxS1_richKeep P1 h todo) := by
  have hstatic := cdxUltra3A_richSlot_static P1
  rw [disjoint_left]
  intro x hx hK
  rcases hK with ((((hb | hu) | hd) | hc) | hs)
  · obtain ⟨l,hl⟩ := mem_iUnion.mp hb
    exact disjoint_left.mp (cdxS1_rich_room_disj_foreign_base P1 h l.1 (Ne.symm l.2))
      ((P1.slot_r3 h).closedCarrier_sub_U hx) hl
  · obtain ⟨q,hq⟩ := mem_iUnion.mp hu
    exact disjoint_left.mp (hstatic.2.2.2.1 h q) hx hq
  · obtain ⟨q,hq⟩ := mem_iUnion.mp hd
    exact disjoint_left.mp (hstatic.2.2.2.2 h q) hx hq
  · obtain ⟨a,ha⟩ := mem_iUnion.mp hc
    exact disjoint_left.mp (hstatic.2.1 h a.1.1 a.1.2) hx ha
  · obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hs
    have hne : h ≠ q := fun he => hnot (he.symm ▸ hq)
    exact disjoint_left.mp (hstatic.2.2.1 hne) hx hxq

theorem cdxS1_richKeep_h2_inter (h : CdxUltra3ARichHdl P1)
    (todo : Finset (CdxUltra3ARichHdl P1)) (hnot : h ∉ todo) :
    cdxS1_richKeep P1 h todo ∩ cdxS1_richH2 P1 h ⊆
      {(P1.D_pos3 h).disc.core ⟨0,mem_closedBall_self zero_le_one⟩} := by
  rintro x ⟨hK,hH⟩
  have hB := cdxS1_richH2_sub_base P1 h hH
  rcases hK with ((((hb | hu) | hd) | hc) | hs)
  · obtain ⟨l,hl⟩ := mem_iUnion.mp hb
    exact (disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint P1.T6₁ l.2) hl hB).elim
  · obtain ⟨q,hq⟩ := mem_iUnion.mp hu
    by_cases he : q = h
    · subst q; exact ((P1.hUA1_cl_sub h hq).2 hB).elim
    · exact (disjoint_left.mp (P1.hWh_disj_other_h2 q h he) (P1.hUA1_cl_sub q hq).1 hH).elim
  · obtain ⟨q,hq⟩ := mem_iUnion.mp hd
    by_cases he : q = h
    · subst q
      obtain ⟨u,rfl⟩ := hq
      rw [P1.hDpos3_core_inter_base h u hB]
      exact mem_singleton _
    · exact (disjoint_left.mp (P1.hWh_disj_other_h2 q h he)
        (P1.hVext_sub_W q (P1.hDpos3_sub_Vext q ((P1.D_pos3 q).disc.range_core_subset hq))) hH).elim
  · obtain ⟨a,ha⟩ := mem_iUnion.mp hc
    exact (disjoint_left.mp (cdxS1_richCap7_disj_otherH2 P1 a.1 h
      (fun he => a.2 (by rw [he]; exact Finset.mem_insert_self h todo))) ha hH).elim
  · obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hs
    exact (disjoint_left.mp (P1.hWh_disj_other_h2 q h (fun he => hnot (he ▸ hq)))
      ((P1.slot_r3 q).closedCarrier_sub_U hxq) hH).elim

theorem cdxS1_richKeep_cap_preimage_finite (h : CdxUltra3ARichHdl P1)
    (todo : Finset (CdxUltra3ARichHdl P1))
    (a : CdxUltra3APlusTerm P1) (ha : cdxUltra3A_termHandle P1 a = h) :
    {u : ClosedD2 | (P1.cap7_pos a.1 a.2).disc.disc.core u ∈ cdxS1_richKeep P1 h todo}.Finite := by
  refine (cdxUltra3A_richCap7_preimage_union_finite P1 a).subset ?_
  intro u hu
  have hca : (P1.cap7_pos a.1 a.2).disc.disc.core u ∈ range (P1.cap7_pos a.1 a.2).disc.disc.core :=
    mem_range_self _
  have ha1 : a.1 = h.1 := congrArg Sigma.fst ha
  rcases hu with ((((hb | hu) | hd) | hc) | hs)
  · obtain ⟨l,hl⟩ := mem_iUnion.mp hb
    exact (disjoint_left.mp (cdxUltra3A_richCap7_foreign_base P1 a l.1
      (fun he => l.2 (he.symm.trans ha1))) hca hl).elim
  · obtain ⟨q,hq⟩ := mem_iUnion.mp hu
    exact (disjoint_left.mp (P1.hWh_disj_cap7 q a.1 a.2) (P1.hUA1_cl_sub q hq).1 hca).elim
  · obtain ⟨q,hq⟩ := mem_iUnion.mp hd
    exact (disjoint_left.mp (P1.hWh_disj_cap7 q a.1 a.2)
      (P1.hVext_sub_W q (P1.hDpos3_sub_Vext q ((P1.D_pos3 q).disc.range_core_subset hq))) hca).elim
  · obtain ⟨b,hb⟩ := mem_iUnion.mp hc
    exact mem_iUnion₂.mpr ⟨b.1,fun he => b.2 (he ▸ ha.symm ▸ Finset.mem_insert_self h todo),hb⟩
  · obtain ⟨q,_,hq⟩ := mem_iUnion₂.mp hs
    exact (disjoint_left.mp (P1.hWh_disj_cap7 q a.1 a.2)
      ((P1.slot_r3 q).closedCarrier_sub_U hq) hca).elim

end ProtectedHandle
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_richH2_sub_base
#print axioms Poincare4DModern.Core.cdxS1_richCap7_disj_otherH2
#print axioms Poincare4DModern.Core.cdxS1_rich_room_disj_foreign_base
#print axioms Poincare4DModern.Core.cdxS1_richKeep_closed
#print axioms Poincare4DModern.Core.cdxS1_richKeep_slot_disj
#print axioms Poincare4DModern.Core.cdxS1_richKeep_h2_inter
#print axioms Poincare4DModern.Core.cdxS1_richKeep_cap_preimage_finite
