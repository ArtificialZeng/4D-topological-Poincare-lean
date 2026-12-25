import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_36_RichActiveLocusProtection4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_15_RichOriginalBaseClear4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Closed keep obstacle for a rich single-handle clearing induction

The single point allowed on the active handle is the reserved exterior
dual's center. Every other protected carrier misses the entire handle.
The global obstacle can be intersected with an arbitrary compact envelope
to supply the compact keep set to a local surgery engine.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private close3A_t6_collar_disj_foreign_H5U from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D

section RichKeepObstacle
variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}
  {P0 : P1BStep3Prop181Step0Data C1 S0}
variable (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)

theorem cdxUltra3A_rich_h2_img_sub_base (h : CdxUltra3ARichHdl P1) :
    (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ (P1.T6₁ h.1).baseCarrier := by
  rintro _ ⟨z,hz,rfl⟩
  exact Or.inl ⟨z,Or.inl (cdxUltra3A_rich_h2_sub_tower P1 h hz),rfl⟩

theorem cdxUltra3A_richCap7_disj_other_h2
    (a : CdxUltra3APlusTerm P1) (h : CdxUltra3ARichHdl P1)
    (hne : cdxUltra3A_termHandle P1 a ≠ h) :
    Disjoint (range (P1.cap7_pos a.1 a.2).disc.disc.core)
      ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support) := by
  rcases a with ⟨l',t'⟩
  rcases h with ⟨l,j₁,j₂⟩
  by_cases hll : l' = l
  · subst l
    rw [disjoint_left]; rintro _ ⟨u,rfl⟩ ⟨z,hz,hEq⟩
    have hz1 : z ∈ ((P1.dec₁ l').h₁ j₁).support :=
      (congrArg Tower.support ((P1.dec₁ l').eq₂ j₁) ▸ Tower.child_subset _ j₂.1) hz
    have hzT : z ∈ (P1.T6₁ l').tower.support :=
      (congrArg Tower.support ((P1.dec₁ l').eq₁) ▸ Tower.child_subset _ j₁) hz1
    by_cases hu : ‖(u : Euc2)‖ < 1
    · exact cdxS2P2_rich_original_open_core_clear P1 l' t' u (mem_ball_zero_iff.mpr hu) l'
        (hEq ▸ Or.inl ⟨z, Or.inl hzT, rfl⟩)
    · have hu1 : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hmem : (P1.T6₁ l').Φ z ∈ (P1.T6₁ l').Φ '' ((P1.T6₁ l').tower.terminalBoundary t'.1).support := by
        rw [← p1bStep3_outletDisk_core_bdy_eq (P1.cap7_pos l' t')]
        exact hEq ▸ ⟨u,hu1,rfl⟩
      obtain ⟨w,hw,hwEq⟩ := hmem
      have hwz := (P1.T6₁ l').injective
        ((subset_union_left.trans (P1.T6₁ l').base_sub) ((P1.T6₁ l').tower.outlet_subset t'.1 hw))
        ((subset_union_left.trans (P1.T6₁ l').base_sub) hzT) hwEq
      have ha₁ : (Tower.attach (P1.dec₁ l').r₁ (P1.dec₁ l').h₁).Admissible :=
        (P1.dec₁ l').eq₁ ▸ (P1.T6₁ l').admissible
      have hw2 := cdxS2P2_plus_terminal_interior (P1.dec₁ l') (P1.T6₁ l').admissible t'.1 hw
      dsimp only [cdxUltra3A_termHandle] at hne
      by_cases h1 : ((P1.dec₁ l').terminalToSigma t'.1).1.1 = j₁
      · subst j₁
        have h2ne : ((P1.dec₁ l').terminalToSigma t'.1).1.2.1 ≠ j₂.1 := fun h2 =>
          hne (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext h2)))))
        have ha₂' : (Tower.attach ((P1.dec₁ l').r₂ ((P1.dec₁ l').terminalToSigma t'.1).1.1)
            ((P1.dec₁ l').h₂ ((P1.dec₁ l').terminalToSigma t'.1).1.1)).Admissible :=
          (P1.dec₁ l').eq₂ _ ▸ ha₁.sub _
        exact disjoint_left.mp (ha₂'.sibling_interior_disjoint h2ne) hw2 (hwz ▸ hz)
      · let a1' : (P1.dec₁ l').r₁.Outlet := ((P1.dec₁ l').terminalToSigma t'.1).1.1
        have ha₂' : (Tower.attach ((P1.dec₁ l').r₂ a1') ((P1.dec₁ l').h₂ a1')).Admissible :=
          (P1.dec₁ l').eq₂ a1' ▸ ha₁.sub a1'
        have hw1 : w ∈ ((P1.dec₁ l').h₁ a1').interiorSupport := by
          rw [(P1.dec₁ l').eq₂ a1']
          exact (((P1.dec₁ l').h₂ a1' ((P1.dec₁ l').terminalToSigma t'.1).1.2.1).nostrict.trans
            (ha₂'.inside ((P1.dec₁ l').terminalToSigma t'.1).1.2.1)) hw2
        exact disjoint_left.mp (ha₁.sibling_interior_disjoint h1) hw1 (hwz ▸ hz1)
  · exact (cdxUltra3A_richCap7_foreign_base P1 ⟨l',t'⟩ l hll).mono_right
      (cdxUltra3A_rich_h2_img_sub_base P1 ⟨l,j₁,j₂⟩)

theorem cdxUltra3A_richWh_foreign_base
    (h : CdxUltra3ARichHdl P1) (l : OG.κ) (hne : h.1 ≠ l) :
    Disjoint (P1.W_h h) (P1.T6₁ l).baseCarrier := by
  refine disjoint_left.mpr fun _ hx hy => ?_
  rcases hy with hy | hy
  · exact disjoint_left.mp (H5.U_pw hne) (P1.hWh_sub_H5U h hx)
      (p1bStep3_t6_chart_sub_U (P1.T6₁ l) hy)
  · exact disjoint_left.mp (close3A_t6_collar_disj_foreign_H5U (P1.T6₁ l) hne.symm) hy
      (P1.hWh_sub_H5U h hx)

/-- Global keep set excluding the active handle and other not-yet-cleared
caps, but including all future live slots. -/
def cdxUltra3A_richKeep
    (h : CdxUltra3ARichHdl P1) (todo : Finset (CdxUltra3ARichHdl P1)) : Set M :=
  (⋃ (l : OG.κ) (_ : l ≠ h.1), (P1.T6₁ l).baseCarrier) ∪
  (⋃ (a : CdxUltra3APlusTerm P1) (_ : cdxUltra3A_termHandle P1 a ∉ insert h todo),
    range (P1.cap7_pos a.1 a.2).disc.disc.core) ∪
  (⋃ q, closure (P1.U_A1 q)) ∪
  (⋃ q, range (P1.D_pos3 q).disc.core) ∪
  (⋃ q ∈ todo, (P1.slot_r3 q).closedCarrier)

theorem cdxUltra3A_richKeep_closed
    (h : CdxUltra3ARichHdl P1) (todo : Finset (CdxUltra3ARichHdl P1)) :
    IsClosed (cdxUltra3A_richKeep P1 h todo) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hBase_lf : LocallyFinite (fun l => (P1.T6₁ l).baseCarrier) :=
    p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      _ fun l x hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx
  have hCap_lf : LocallyFinite (fun a : CdxUltra3APlusTerm P1 => range (P1.cap7_pos a.1 a.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 1) (m_del := 1) (by omega) (by omega)
      _ (cdxUltra3A_richCap7_mixed P1)
  have hU_lf : LocallyFinite (fun q => closure (P1.U_A1 q)) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁
      (I := fun l => Σ i₁ : (P1.dec₁ l).r₁.Outlet, {i₂ : ((P1.dec₁ l).r₂ i₁).Outlet // (P1.dec₁ l).isPlus2 i₂ = true})
      (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun l p => closure (P1.U_A1 ⟨l,p⟩)) (fun l p x hx =>
        p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ l)
          (P1.hWh_sub_H5U ⟨l,p⟩ (P1.hUA1_cl_sub ⟨l,p⟩ hx).1))
  have hD_lf : LocallyFinite (fun q => range (P1.D_pos3 q).disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁
      (I := fun l => Σ i₁ : (P1.dec₁ l).r₁.Outlet, {i₂ : ((P1.dec₁ l).r₂ i₁).Outlet // (P1.dec₁ l).isPlus2 i₂ = true})
      (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun l p => range (P1.D_pos3 ⟨l,p⟩).disc.core) (fun l p x hx =>
        p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ l)
          (P1.hWh_sub_H5U ⟨l,p⟩ (P1.hVext_sub_W ⟨l,p⟩
            (P1.hDpos3_sub_Vext ⟨l,p⟩ ((P1.D_pos3 ⟨l,p⟩).disc.range_core_subset hx)))))
  have hBase_lf' : LocallyFinite (fun l : OG.κ => ⋃ (_ : l ≠ h.1), (P1.T6₁ l).baseCarrier) :=
    hBase_lf.subset fun l => iUnion_subset fun _ => Subset.rfl
  have hCap_lf' : LocallyFinite (fun a : CdxUltra3APlusTerm P1 =>
      ⋃ (_ : cdxUltra3A_termHandle P1 a ∉ insert h todo), range (P1.cap7_pos a.1 a.2).disc.disc.core) :=
    hCap_lf.subset fun a => iUnion_subset fun _ => Subset.rfl
  exact ((((hBase_lf'.isClosed_iUnion fun l => isClosed_iUnion_of_finite fun _ => (P1.T6₁ l).isCompact_baseCarrier.isClosed).union
    (hCap_lf'.isClosed_iUnion fun a => isClosed_iUnion_of_finite fun _ =>
      (isCompact_range (P1.cap7_pos a.1 a.2).disc.disc.core.continuous).isClosed)).union
    (hU_lf.isClosed_iUnion fun _ => isClosed_closure)).union
    (hD_lf.isClosed_iUnion fun q => (isCompact_range (P1.D_pos3 q).disc.core.continuous).isClosed)).union
    (todo.finite_toSet.isCompact_biUnion fun q _ => (P1.slot_r3 q).isCompact_closedCarrier).isClosed

theorem cdxUltra3A_richKeep_inter_h2
    (h : CdxUltra3ARichHdl P1) (todo : Finset (CdxUltra3ARichHdl P1)) (hnot : h ∉ todo) :
    cdxUltra3A_richKeep P1 h todo ∩
      (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆
      {(P1.T6₁ h.1).Φ (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization
        (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion (cdxUltra3A_richDpos3Center P1 h)))} := by
  intro x hx
  rcases hx with ⟨((((hxB | hxG) | hxU) | hxD) | hxS), hx2⟩
  · obtain ⟨l,hne,hxl⟩ := mem_iUnion₂.mp hxB
    exact (disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint P1.T6₁ hne) hxl
      (cdxUltra3A_rich_h2_img_sub_base P1 h hx2)).elim
  · obtain ⟨a,ha,hxG⟩ := mem_iUnion₂.mp hxG
    exact (disjoint_left.mp (cdxUltra3A_richCap7_disj_other_h2 P1 a h
      (fun he => ha (he.symm ▸ Finset.mem_insert_self _ _))) hxG hx2).elim
  · obtain ⟨q,hxU⟩ := mem_iUnion.mp hxU
    by_cases he : q = h
    · subst q
      exact ((P1.hUA1_cl_sub h hxU).2 (cdxUltra3A_rich_h2_img_sub_base P1 h hx2)).elim
    · exact (disjoint_left.mp (P1.hWh_disj_other_h2 q h he) (P1.hUA1_cl_sub q hxU).1 hx2).elim
  · obtain ⟨q,hxD⟩ := mem_iUnion.mp hxD
    by_cases he : q = h
    · subst q
      exact cdxUltra3A_richDpos3_base_inter P1 h ⟨hxD, cdxUltra3A_rich_h2_img_sub_base P1 h hx2⟩
    · exact (disjoint_left.mp (P1.hWh_disj_other_h2 q h he)
        (P1.hVext_sub_W q (P1.hDpos3_sub_Vext q ((P1.D_pos3 q).disc.range_core_subset hxD))) hx2).elim
  · obtain ⟨q,hq,hxS⟩ := mem_iUnion₂.mp hxS
    exact (disjoint_left.mp (P1.hWh_disj_other_h2 q h (fun he => hnot (he ▸ hq)))
      ((P1.slot_r3 q).closedCarrier_sub_U hxS) hx2).elim

set_option maxHeartbeats 1600000 in
theorem cdxUltra3A_richSlot_disj_keep
    (h : CdxUltra3ARichHdl P1) (todo : Finset (CdxUltra3ARichHdl P1)) (hnot : h ∉ todo) :
    Disjoint (P1.slot_r3 h).closedCarrier (cdxUltra3A_richKeep P1 h todo) := by
  obtain ⟨_,hG,hPw,hU,hD⟩ := cdxUltra3A_richSlot_static P1
  rw [disjoint_left]
  intro x hx hy
  rcases hy with ((((hyB | hyG) | hyU) | hyD) | hyS)
  · obtain ⟨l,hne,hyB⟩ := mem_iUnion₂.mp hyB
    exact disjoint_left.mp (cdxUltra3A_richWh_foreign_base P1 h l hne.symm)
      ((P1.slot_r3 h).closedCarrier_sub_U hx) hyB
  · obtain ⟨a,_,hyG⟩ := mem_iUnion₂.mp hyG
    exact disjoint_left.mp (hG h a.1 a.2) hx hyG
  · obtain ⟨q,hyU⟩ := mem_iUnion.mp hyU
    exact disjoint_left.mp (hU h q) hx hyU
  · obtain ⟨q,hyD⟩ := mem_iUnion.mp hyD
    exact disjoint_left.mp (hD h q) hx hyD
  · obtain ⟨q,hq,hyS⟩ := mem_iUnion₂.mp hyS
    exact disjoint_left.mp (hPw (fun he : h = q => hnot (he.symm ▸ hq))) hx hyS

end RichKeepObstacle
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_rich_h2_img_sub_base
#print axioms Poincare4DModern.Core.cdxUltra3A_richCap7_disj_other_h2
#print axioms Poincare4DModern.Core.cdxUltra3A_richWh_foreign_base
#print axioms Poincare4DModern.Core.cdxUltra3A_richKeep_closed
#print axioms Poincare4DModern.Core.cdxUltra3A_richKeep_inter_h2
#print axioms Poincare4DModern.Core.cdxUltra3A_richSlot_disj_keep
