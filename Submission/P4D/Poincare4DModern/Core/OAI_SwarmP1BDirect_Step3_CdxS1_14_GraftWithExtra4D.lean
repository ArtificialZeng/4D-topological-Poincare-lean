import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_02_GraftAndRetag4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage-6 graft retaining the exterior-dual chart

In addition to the protected thinned sphere data, retain a genuine compact
source set for the linked exterior handle geometry, with exact map germs,
the actual replacement decomposition, and the new-stage chart equations.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2400000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private cdxS1_plus_h2_keep cdxS1_rebuild_transport cdxS1_cast_disk_props from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_02_GraftAndRetag4D

section ProtectedGraft

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}


theorem cdxS1_graft_base_with_extra
    (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ)
    (G : CdxS1GraftInput P0 k)
    (K_more : Set complexTwoSpace)
    (hMore_cpt : IsCompact K_more) (hMore_W : K_more ⊆ (C1.T6 k).W)
    (hU_more : ∀ j, Disjoint (G.U_priv j) K_more)
    (hV_more : ∀ j, Disjoint (G.V_priv j) ((C1.T6 k).Φ '' K_more)) :
    ∃ B : CdxS1GraftedBase P0 k,
      ∃ hTow : B.T6.tower = (S0.dec k).rebuildTower ((S0.dec k).replaceMinusStage6 G.stage_new),
        B.dec = (hTow.symm ▸ p1bStep3_rebuiltDecomp (S0.dec k) ((S0.dec k).replaceMinusStage6 G.stage_new)) ∧
        K_more ⊆ B.T6.W ∧
        EqOn B.T6.Φ (C1.T6 k).Φ (S0.K_keep k ∪ K_more) ∧
        (∀ x ∈ S0.K_keep k ∪ K_more, B.T6.Φ =ᶠ[𝓝 x] (C1.T6 k).Φ) ∧
        (∀ j, EqOn B.T6.Φ (G.Φ_new j) (G.stage_new j).support) := by
  classical
  let T := C1.T6 k
  let dec := S0.dec k
  let A := cdxS1_protectedDomain P0 k ∪ K_more
  let Pstage := ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support
  have hUkeep : ∀ j, Disjoint (G.U_priv j) (dec.body5Support ∪ S0.L_min k ∪ Pstage ∪ A) :=
    fun j => Disjoint.union_right ((S0.U_priv_disj_keep k j).mono_left (G.hU_sub j)) ((G.hU_extra j).union_right (hU_more j))
  have hVkeep : ∀ j, Disjoint (G.V_priv j)
      (T.Φ '' (dec.body5Support ∪ S0.L_min k ∪ Pstage ∪ A) ∪ range T.collar.collarMap) := by
    intro j
    have hA : Disjoint (G.V_priv j) (T.Φ '' A) := by
      rw [show A = cdxS1_protectedDomain P0 k ∪ K_more from rfl, image_union]
      refine Disjoint.union_right ?_ (hV_more j)
      rw [cdxS1_protectedDomain_image P0 k]
      exact (cdxS1_protected_disj_clean P0 k k j.1.1).mono_left ((G.hV_sub j).trans subset_closure)
    rw [image_union, union_assoc, union_comm (T.Φ '' A), ← union_assoc]
    exact Disjoint.union_right (G.hV_keep j) hA
  obtain ⟨T', hTow, hL, _, _, _, _, hCol, hAW, hΦ, hΦg, hNew, hbase, h1, hterm⟩ :=
    p1bStep3_uniEng_replace_minus_stage6_with_Kextra T dec (S0.t₀'_ge k) (S0.t₀'_lt k)
      (S0.L_min_cpt k) (S0.L_min_sub k) (S0.prod_min k)
      ((cdxS1_protectedDomain_compact P0 k).union hMore_cpt)
      (show A ⊆ T.W from union_subset inter_subset_left hMore_W)
      G.U_priv (S0.U_mod' k) G.hU_open hUkeep
      (fun _ _ hne => (S0.U_priv_pw k hne).mono (G.hU_sub _) (G.hU_sub _))
      (S0.U_mod'_open k) (S0.U_mod'_sub k) (S0.U_mod'_disk k)
      (fun j t => (S0.U_priv_disj_Umod' k j t).mono_left (G.hU_sub j))
      G.V_priv G.hV_open hVkeep G.hV_pw G.stage_new G.W_new G.Φ_new G.D_st
      G.hW_open G.hStage_W G.hStage_U G.hΦ_cd G.hΦ_inj G.hΦ_bij
      (fun j => (G.hΦ_clean j).trans (subset_closure.trans (P0.U_clean_cl_sub_H5U k j.1.1)))
      G.hΦ_int G.hΦ_germ G.hStage_germ G.hD_dif G.hD_germ G.hD_U G.hD_avoid G.hD_pw
  let rnew := dec.replaceMinusStage6 G.stage_new
  let dec' : SixLevelTowerDecomp T'.tower := hTow.symm ▸ p1bStep3_rebuiltDecomp dec rnew
  obtain ⟨hr1, hr2, hh1, hh2, hpterm⟩ := cdxS1_rebuild_transport dec rnew hTow
  let E := cdxS1_posTermEquiv dec G.stage_new hTow
  have hTermMatch (t : {t : T'.tower.Terminal // dec'.isPlusTerminal t = true}) :
      SameBoundaryGerm (T'.tower.terminalBoundary t.1).chart (T.tower.terminalBoundary (E t).1).chart ∧
      T'.Φ =ᶠ[𝓝ˢ (T.tower.terminalBoundary (E t).1).support] T.Φ ∧
      T'.D_o t.1 = T.D_o (E t).1 ∧
      T'.U_mod t.1 = S0.U_mod' k (E t) := by
    have hp := (hpterm t.1).symm.trans t.2
    obtain ⟨u, hGerm, hSup, hEv, hD, hU⟩ := (hterm t.1).1 hp
    have hu : u = E t := by
      apply Subtype.ext
      by_contra hne
      have hdis := p1bStep3_terminalBoundary_pw T.admissible T.levels T.uncapped_nonempty hne
      have he := cdxS1_posTerm_support dec T.admissible G.stage_new hTow t
      change Disjoint (T.tower.terminalBoundary u.1).support (T.tower.terminalBoundary (E t).1).support at hdis
      change (T'.tower.terminalBoundary t.1).support = (T.tower.terminalBoundary (E t).1).support at he
      rw [← hSup, ← he] at hdis
      let x := (T'.tower.terminalBoundary t.1).circle 1
      exact Set.disjoint_left.mp hdis ((T'.tower.terminalBoundary t.1).circle_mem_image 1)
        (show x ∈ (T'.tower.terminalBoundary t.1).support from (T'.tower.terminalBoundary t.1).circle_mem_image 1)
    subst u
    exact ⟨hGerm, hEv, hD, hU⟩
  let caps (t : {t : T'.tower.Terminal // dec'.isPlusTerminal t = true}) :
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt (T'.tower.terminalBoundary t.1)
        T'.Φ (T'.D_o t.1) (T'.U_mod t.1) :=
    (hTermMatch t).2.2.1.symm ▸ p1bStep3_uniEng_retag_plus_cap7
      (S0.cap7_gp k (E t).1) (hTermMatch t).1 (hTermMatch t).2.1
      (T'.model_open t.1)
      ((hTermMatch t).2.2.1 ▸ T'.model_disk t.1)
  have hcapCore (t : {t : T'.tower.Terminal // dec'.isPlusTerminal t = true}) (u : ClosedD2) :
      (caps t).disc.disc.core u = (S0.cap7_gp k (E t).1).disc.disc.core u := by
    unfold caps
    exact (cdxS1_cast_disk_props (hTermMatch t).2.2.1.symm _).1 u
  have hcapFr (t : {t : T'.tower.Terminal // dec'.isPlusTerminal t = true}) :
      range (caps t).disc.disc.framing = range (S0.cap7_gp k (E t).1).disc.disc.framing := by
    unfold caps
    exact (cdxS1_cast_disk_props (hTermMatch t).2.2.1.symm _).2
  have hkeep_sub_old : dec.body5Support ∪ S0.L_min k ∪ Pstage ⊆ T.tower.support ∪ T.L := by
    refine union_subset (union_subset (dec.body5Support_subset.trans subset_union_left)
      ((S0.L_min_sub k).trans subset_union_right)) ?_
    exact iUnion_subset fun j => (dec.stage6_subset j.1).trans subset_union_left
  refine ⟨{
    T6 := T'
    dec := dec'
    hr1_eq := hr1
    hr2_eq := hr2
    hCol_eq := hCol
    ePlusTerm := E
    cap7_pos := caps
    hcap7_pos_core := hcapCore
    hcap7_pos_fr := hcapFr
    hL_img_sub := ?_
    hΦ_eqOn_r1r2 := ?_
    hSR_in_W := ?_
    h1_sub := ?_
    hbase_sub := ?_
    hminus_term_sub := ?_
    hPlus_h2_img_eq := ?_ }, hTow, rfl, subset_union_right.trans hAW,
    hΦ.mono (union_subset subset_union_left (subset_union_right.trans subset_union_right)),
    fun x hx => hΦg x ((union_subset subset_union_left (subset_union_right.trans subset_union_right)) hx),
    hNew⟩
  · rw [hL, (hΦ.mono (subset_union_right.trans (subset_union_left.trans subset_union_left))).image_eq]
    exact image_mono (S0.L_min_sub k)
  · apply hΦ.mono
    intro x hx
    apply Or.inl
    apply Or.inl
    apply Or.inl
    rcases hx with hR | hR
    · exact Or.inl (Or.inl (Or.inl (Or.inl (dec.r₁.body hR))))
    · rcases mem_iUnion.mp hR with ⟨i₁, hi₁⟩
      exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, (dec.r₂ i₁).body hi₁⟩))))
  · exact cdxS1_preserved_mvf P0 k T' (subset_union_left.trans hAW)
      (hΦ.mono (subset_union_left.trans subset_union_right))
  · intro i₁
    rw [hh1 i₁]
    refine (h1 (hr1 ▸ i₁)).trans (union_subset_union_right _ ?_)
    intro y hy
    rcases mem_iUnion.mp hy with ⟨j, hj⟩
    rcases mem_iUnion.mp hj with ⟨hj', hyj⟩
    exact hj' ▸ G.hV_sub j hyj
  · refine hbase.trans ?_
    rintro y ((hy | hy) | hy)
    · exact Or.inl (Or.inl (image_mono hkeep_sub_old hy))
    · rcases mem_iUnion.mp hy with ⟨j, hyj⟩
      exact Or.inr (mem_iUnion.mpr ⟨j.1.1, G.hV_sub j hyj⟩)
    · exact Or.inl (Or.inr hy)
  · intro t
    exact ((hterm t.1).2 ((hpterm t.1).symm.trans t.2)).trans
      ((G.hV_sub _).trans (subset_iUnion _ _))
  · intro i₁ i₂ hp
    have hpp := (hh2 i₁ i₂).1.symm.trans hp
    rw [(hh2 i₁ i₂).2, cdxS1_plus_h2_support dec T.admissible G.stage_new _ _ hpp]
    refine (hΦ.mono ?_).image_eq
    intro x hx
    rcases cdxS1_plus_h2_keep dec T.admissible G.stage_new _ _ hpp hx with hB | hP
    · exact Or.inl (Or.inl (Or.inl hB))
    · exact Or.inl (Or.inr hP)

end ProtectedGraft
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_graft_base_with_extra
