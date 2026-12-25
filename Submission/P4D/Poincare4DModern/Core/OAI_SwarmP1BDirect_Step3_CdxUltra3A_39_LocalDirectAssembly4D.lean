import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_10_LinkedPiece1Bridge4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_09_AfterP3Bridge4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Local direct assembly of the frozen Step-1 output

The frozen conclusion is independent of the supplied Step-0 witness. It is
therefore sufficient to construct a fresh Step-0 packet and linked Piece 1
for each input tower family, then assemble the same full Step-1 record.
Each constructor below works on the actual chosen data, without assuming
a universal Piece-1 proposition on incompatible previously chosen packets.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private ultra_linked_plus_pw ultra_linked_room_clear from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_10_LinkedPiece1Bridge4D
open private s1_01_contract_disjoint_G4_to_G7_pos from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_01_RichStep1Assembly4D
open private step1_tower_attach_inj from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_03_Step1Assembly4D

section LocalAssembly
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

set_option maxHeartbeats 1600000 in
/-- The exact rich Piece-1 record from one genuine linked input packet. -/
theorem cdxUltra3A_piece1RichData_of_linkedData
    (hCol : P1BStep3CollarAndLShrunk C1)
    (L : RouteBStep1LinkedP1Data C1 S0 P0) :
    Nonempty (P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) := by
  let H := P181S3PlusHdl L.T6₁ L.dec₁
  let U (h : H) := L.U_hdl h.1 h.2.1 h.2.2
  let B (h : H) := (L.T6₁ h.1).Φ '' ((L.dec₁ h.1).h₂ h.2.1 h.2.2.1).support
  let I (k : OG.κ) := Σ i₁ : (L.dec₁ k).r₁.Outlet,
    {i₂ : ((L.dec₁ k).r₂ i₁).Outlet // (L.dec₁ k).isPlus2 i₂ = true}
  have : ∀ k, Finite (I k) := fun k => by
    have : Finite (L.dec₁ k).r₁.Outlet := inferInstance
    have : ∀ i₁, Finite ((L.dec₁ k).r₂ i₁).Outlet := fun _ => inferInstance
    infer_instance
  have hSub (h : H) : ((L.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ (L.T6₁ h.1).W :=
    (cdxUltra3A_h2_sub_tower _ _ _).trans (subset_union_left.trans (L.T6₁ h.1).base_sub)
  have hBase (h : H) : B h ⊆ (L.T6₁ h.1).baseCarrier :=
    (image_mono ((cdxUltra3A_h2_sub_tower _ _ _).trans subset_union_left)).trans subset_union_left
  have hB_lf : LocallyFinite B :=
    p1bStep3_mixedRad_finitePerK_locallyFinite L.T6₁ (I := I) (m_eps := 0) (m_del := 1)
      (by omega) (by omega) (fun k j => B ⟨k,j.1,j.2⟩)
      (fun k j _ hx => p1bStep3_mixedChain_of_mem_H5U (L.T6₁ k)
        ((L.T6₁ k).image_sub ((image_mono (hSub ⟨k,j.1,j.2⟩)) hx)))
  let Z (h : H) : Set M := ⋃ j : {j : H // j ≠ h}, B j.1
  have hZcl (h : H) : IsClosed (Z h) :=
    (hB_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
      (((L.dec₁ j.1.1).h₂ j.1.2.1 j.1.2.2.1).compact_support.image_of_continuousOn
        ((L.T6₁ j.1.1).smooth.continuousOn.mono (hSub j.1))).isClosed
  let W (h : H) := U h \ Z h
  have hZ (h : H) : Z h ⊆ (L.T6₁ h.1).baseCarrier ∪ {x | x ∉ U h} := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨j,hj⟩
    by_cases hk : j.1.1 = h.1
    · exact Or.inl (hk ▸ hBase j.1 hj)
    · exact Or.inr (fun hu => disjoint_left.mp
        (L.hUhdl_cl_disj_foreign_base h.1 h.2.1 h.2.2 j.1.1 (Ne.symm hk))
        (subset_closure hu) (hBase j.1 hj))
  have hR (h : H) : Disjoint ((L.T6₁ h.1).Φ '' ((L.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image) (Z h) :=
    Disjoint.mono_left ((image_mono (((L.dec₁ h.1).r₃ h.2.1 h.2.2.1).body.trans
      ((L.dec₁ h.1).eq₃ h.2.1 h.2.2.1 ▸ Tower.stage _)))) <|
      disjoint_iUnion_right.mpr fun j => ultra_linked_plus_pw L.T6₁ L.dec₁ (Ne.symm j.2)
  let E (h : H) := L.env h.1 h.2.1 h.2.2
  have hClear (h : H) := ultra_linked_room_clear (E h) (hZ h) (hR h)
  let E' (h : H) : P1BStep3UniDualHandleEnv (L.T6₁ h.1) (L.dec₁ h.1) h.2.1 h.2.2.1 (W h) :=
    { E h with
      TM := cdxUltra3A_removeHandleObstacle (E h).TM (hClear h).1 (hClear h).2.1 (hClear h).2.2
      hU_open := (E h).hU_open.sdiff (hZcl h)
      hU_obs := (E h).hU_obs.mono_left sdiff_subset }
  let sp (h : H) := Classical.choice (routeB_split_handleEnv_to_h3Patch_and_liveSlot
    (L.T6₁ h.1) (L.dec₁ h.1) h.2.1 h.2.2.1
    (routeB_linkedP1_collar_L_shrunk hCol L h.1 h.2.1) (E' h))
  have hDbase (h : H) : range (sp h).D_pos3.disc.framing ∩ (L.T6₁ h.1).baseCarrier ⊆ range (sp h).F_patch.core :=
    (inter_subset_inter_left _ ((sp h).hDpos3_sub_Vext.trans subset_closure)).trans (sp h).hVext_inter_base
  refine ⟨{
    T6₁ := L.T6₁, dec₁ := L.dec₁, hL_img_sub := L.hL_img_sub
    hΦ_eqOn_r1r2 := L.hΦ_eqOn_r1r2, hCol_eq := L.hCol_eq, hr1_eq := L.hr1_eq, hr2_eq := L.hr2_eq
    h1_sub := L.h1_sub, hbase_sub := L.hbase_sub, hminus_term_sub := L.hminus_term_sub
    hPlus_h2_img_eq := L.hPlus_h2_img_eq, ePlusTerm := L.ePlusTerm, cap7_pos := L.cap7_pos
    hcap7_pos_core := L.hcap7_pos_core, hcap7_pos_fr := L.hcap7_pos_fr
    S_raw_thin := P0.S_raw, hSraw_thin_car := fun _ _ => Subset.rfl, hSraw_thin_mvf := fun _ _ => Subset.rfl
    hSraw_thin_in_W := L.hSR_in_W
    W_h := W, U_A1 := fun h => (sp h).U_A1, V_ext := fun h => (sp h).V_ext, O_F := fun h => (sp h).O_F
    hWh_open := fun h => (E' h).hU_open
    hWh_sub_H5U := fun h => sdiff_subset.trans (subset_closure.trans (L.hUhdl_cl_sub_H5U h.1 h.2.1 h.2.2))
    hWh_pw := fun h j hne => (L.hUhdl_cl_pw hne).mono
      (sdiff_subset.trans subset_closure) (sdiff_subset.trans subset_closure)
    hWh_disj_Sraw := fun h l j => (L.hUhdl_cl_disj_Sraw h.1 h.2.1 h.2.2 l j).mono_left
      (sdiff_subset.trans subset_closure)
    hWh_disj_cap7 := fun h l t => (L.hUhdl_cl_disj_cap7 h.1 h.2.1 h.2.2 l t).mono_left
      (sdiff_subset.trans subset_closure)
    hWh_disj_other_h2 := fun h j hne => disjoint_left.mpr fun _ hx hj =>
      hx.2 (mem_iUnion.mpr ⟨⟨j,Ne.symm hne⟩,hj⟩)
    hUA1_open := fun h => (sp h).hUA1_open, hUA1_cpt := fun h => (sp h).hUA1_cpt
    hUA1_cl_sub := fun h => (sp h).hUA1_cl_sub
    hVext_open := fun h => (sp h).hVext_open, hVext_sub_W := fun h => subset_closure.trans (sp h).hVext_cl_sub
    hOF_open := fun h => (sp h).hOF_open, hOF_sub_W := fun h => subset_closure.trans (sp h).hOF_cl_sub
    hUA1_disj_OF := fun h => (sp h).hUA1_disj_OF
    b_F := fun h => (sp h).b_F, F_patch := fun h => (sp h).F_patch, z_patch := fun h => (sp h).z_patch
    hF_inj := fun h => (sp h).hF_inj, hF_bij := fun h => (sp h).hF_bij, hF_sub_OF := fun h => (sp h).hF_sub_OF
    hz_cont := fun h => (sp h).hz_cont, hz_inj := fun h => (sp h).hz_inj, hz_props := fun h => (sp h).hz_props
    hF_transv_of_plane := fun h => (sp h).hF_transv_of_plane
    b_pos3 := fun h => (sp h).b_pos3, F_pos3 := fun h => (sp h).F_pos3, D_pos3 := fun h => (sp h).D_pos3
    u₀ := fun _ => 0, hu₀_open := fun _ => mem_ball_self zero_lt_one
    hFpos3_sub := fun h => (sp h).hFpos3_sub_UA1, hDpos3_sub_Vext := fun h => (sp h).hDpos3_sub_Vext
    hFpos3_inter_D := fun h => (sp h).hFpos3_inter_D, hFpos3_open_disj_D := fun h => (sp h).hFpos3_open_disj_D
    hDpos3_inj := fun h => (sp h).hDpos3_inj
    hDpos3_hit0 := fun h => (sp h).hHit0, hDpos3_uniq0 := fun h => (sp h).hUniq0, hDpos3_tr0 := fun h => (sp h).hTr0
    hDpos3_core_inter_base := fun h x hx => (sp h).hUniq0 x (hDbase h ⟨(sp h).D_pos3.disc.range_core_subset (mem_range_self x),hx⟩)
    hDpos3_fr_disj_otherBase := fun h => disjoint_left.mpr fun _ hx hy => hy.2 (hDbase h ⟨hx,hy.1⟩)
    env_r3 := E', slot_r3 := fun h => (sp h).S_slot
    hSlot_disj_UA1 := fun h => (sp h).hSlot_disj_P2.mono_right (subset_union_left.trans subset_union_left)
    hSlot_disj_Dpos3 := fun h => (sp h).hSlot_disj_P2.mono_right
      ((sp h).D_pos3.disc.range_core_subset.trans ((sp h).hDpos3_sub_Vext.trans
        (subset_closure.trans (subset_union_right.trans subset_union_left)))) }⟩

set_option maxHeartbeats 1600000 in
/-- The full local Step-1 output from one concrete Piece-1 packet and
valid global Piece-3 and Piece-2 construction theorems. -/
theorem cdxUltra3A_step1_of_local_rich
    (hCol : P1BStep3CollarAndLShrunk C1)
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hP3 : P1BStep3P181S3_S1_ClearSrawRich)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    Nonempty (P1BStep3Prop181Step1Data D H5) := by
  obtain ⟨S_clean, hS_for, hS_cap7, hS_UA1, hS_Dpos3, hS_mix46⟩ := hP3 ε P OG D H5 C1 hCol S0 P0 P1
  obtain ⟨b_pos, G4_pos, hG4_col, hG4_pw, hG4_own, hG4_for, hG4_S, hG4_mix⟩ :=
    hP2 ε P OG D H5 C1 hCol S0 P0 P1 S_clean hS_for hS_cap7 hS_UA1 hS_Dpos3 hS_mix46
  obtain ⟨G7_pos, hG7_pw_same, hG7_pw_cross, hG7_own, hG7_for, hG7_S, hG7_mix⟩ :=
    s1_01_contract_disjoint_G4_to_G7_pos P1 S_clean hS_mix46 b_pos G4_pos
      hG4_col hG4_pw hG4_own hG4_for hG4_S hG4_mix
  have hCL_sub (k : OG.κ) :
      range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L ⊆
        range (C1.T6 k).collar.collarMap ∪ (C1.T6 k).Φ '' (C1.T6 k).L :=
    union_subset (P1.hCol_eq k ▸ subset_union_left) ((P1.hL_img_sub k).trans subset_union_right)
  have hUclean_disj_colL (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
      Disjoint (range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L) (P0.U_clean k i₁) := by
    refine Disjoint.mono_left (hCL_sub k) ((P0.U_clean_disj_r1_L_col k i₁).symm.mono ?_ subset_closure)
    rintro x (hxC | hxL); exact Or.inr hxC; exact Or.inl (image_mono subset_union_right hxL)
  have hColShrunk₁ : ∀ k (dec : SixLevelTowerDecomp (P1.T6₁ k).tower) (i₁ : dec.r₁.Outlet),
      Disjoint (range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L)
        ((P1.T6₁ k).Φ '' (dec.h₁ i₁).support) := by
    intro k dec i₁
    obtain ⟨hR, hH⟩ := step1_tower_attach_inj (dec.eq₁.symm.trans (P1.dec₁ k).eq₁)
    rw [hH i₁]
    refine Disjoint.mono_right (P1.h1_sub k (hR ▸ i₁)) (Disjoint.union_right ?_ (hUclean_disj_colL k _))
    exact Disjoint.mono_left (hCL_sub k) (hCol k (S0.dec k) _)
  have hDual_foreign : ∀ k l, k ≠ l → Disjoint (range (D.Q.dual k).framing) (P1.T6₁ l).baseCarrier := fun k l hne =>
    Disjoint.mono_right (P1.hbase_sub l) (Disjoint.union_right (C1.T6_dual_foreign_clear k l hne)
      (disjoint_iUnion_right.mpr fun i₁ => (P0.U_clean_disj_Qdual l i₁ k).symm.mono_right subset_closure))
  have hDual_collar : ∀ k, Disjoint (range (D.Q.dual k).framing) (range (P1.T6₁ k).collar.collarMap) := fun k => by
    rw [P1.hCol_eq k]; exact C1.T6_dual_collar_clear k
  have hDual_outside : ∀ k,
      Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (D.Q.patch k)})
        ((P1.T6₁ k).Φ '' ((P1.T6₁ k).tower.support ∪ (P1.T6₁ k).L)) := fun k => by
    rw [disjoint_left]; intro x hxD hxT
    rcases P1.hbase_sub k (Or.inl hxT) with (hxOld | hxCol) | hxU
    · exact disjoint_left.mp (C1.T6_dual_outside_patch_clear k) hxD hxOld
    · exact disjoint_left.mp (C1.T6_dual_collar_clear k) (image_subset_range _ _ hxD) hxCol
    · rcases mem_iUnion.mp hxU with ⟨i₁, hi₁⟩
      exact disjoint_left.mp (P0.U_clean_disj_Qdual k i₁ k) (subset_closure hi₁) (image_subset_range _ _ hxD)
  have hDual_higher : ∀ k (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
      (P1.T6₁ k).tower = Tower.attach r₁ h₁ →
      ∀ i : r₁.Outlet, Disjoint (range (D.Q.dual k).framing) ((P1.T6₁ k).Φ '' (h₁ i).support) := by
    intro k r₁ h₁ hEq i
    obtain ⟨hR, hH⟩ := step1_tower_attach_inj (hEq.symm.trans (P1.dec₁ k).eq₁)
    rw [hH i]
    refine Disjoint.mono_right (P1.h1_sub k (hR ▸ i)) (Disjoint.union_right ?_
      ((P0.U_clean_disj_Qdual k _ k).symm.mono_right subset_closure))
    exact C1.T6_dual_higher_clear k (S0.dec k).r₁ (S0.dec k).h₁ (S0.dec k).eq₁ _
  have hFcont_ex : ∀ k (t : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = false}),
      ∃ F : C(ClosedD2, M),
        range F ⊆ P0.W_pi1_clean k ∧
        ∀ z : BoundaryS1, F (boundaryS1ToD2 z) =
          (P1.T6₁ k).Φ (((P1.T6₁ k).tower.terminalBoundary t.1).chart (complexToEuc2CLE_A8.symm z.1, 0)) := fun k t =>
    p1bStep3_exists_continuousFill_of_inessential
      (routeB_inessentialIn_disjoint_open_iUnion (P0.U_clean_open k)
        (fun _ _ hne => (P0.U_clean_pw k hne).mono subset_closure subset_closure) (P0.U_clean_iness k))
      (iUnion_subset (P0.U_clean_sub_W_pi1 k))
      (P1.T6₁ k).smooth.continuousOn ((P1.T6₁ k).tower.terminalBoundary t.1)
      (((P1.T6₁ k).tower.outlet_subset t.1).trans (subset_union_left.trans (P1.T6₁ k).base_sub))
      (P1.hminus_term_sub k t)
  choose F_cont hFcont_W hFcont_bdy using hFcont_ex
  exact ⟨{
    T6₁ := P1.T6₁, dec₁ := P1.dec₁, collar_L_shrunk₁ := hColShrunk₁
    T6₁_dual_foreign_clear := hDual_foreign, T6₁_dual_collar_clear := hDual_collar
    T6₁_dual_outside_patch_clear := hDual_outside, T6₁_dual_higher_clear := hDual_higher
    G7_pos := G7_pos, G7_pos_pw_same := hG7_pw_same, G7_pos_pw_cross := hG7_pw_cross
    G7_pos_open_own := hG7_own, G7_pos_foreign_base := hG7_for, G7_pos_mixed := hG7_mix
    S_clean := S_clean, S_clean_foreign_base := hS_for
    S_clean_disj_G7_pos := fun k i₁ l s => (hG7_S l s k i₁).symm
    S_clean_mixed := fun k i₁ x hx => p1bStep3_mixedChain_mono (by omega) (by omega) (hS_mix46 k i₁ x hx)
    F_cont := F_cont, F_cont_bdy := hFcont_bdy
    F_cont_obs := fun k t => (P0.W_pi1_clean_obs k).mono_left (hFcont_W k t)
    F_cont_disj_r1 := fun k t => by
      refine (P0.W_pi1_clean_disj_r1 k).mono (hFcont_W k t) ?_
      rintro y (⟨z, hzR | hzL, rfl⟩ | hyCol)
      · rcases hzR with hzI | ⟨h, _⟩
        · have hzI' : z ∈ (S0.dec k).r₁.surface.image := P1.hr1_eq k ▸ hzI
          exact Or.inl ⟨z, Or.inl (Or.inl hzI'), (P1.hΦ_eqOn_r1r2 k (Or.inl hzI')).symm⟩
        · cases h
      · rcases P1.hL_img_sub k ⟨z, hzL, rfl⟩ with ⟨w, hwL, hwEq⟩
        exact Or.inl ⟨w, Or.inr hwL, hwEq⟩
      · exact Or.inr (P1.hCol_eq k ▸ hyCol)
    F_cont_foreign_base := fun k t l hne =>
      (P0.W_pi1_clean_disj_foreign k l hne).mono (hFcont_W k t)
        ((P1.hbase_sub l).trans (union_subset_union_right _ (iUnion_mono fun _ => subset_closure)))
    F_cont_mixed := fun k t x hx => by
      rw [P1.hCol_eq k]; exact P0.W_pi1_clean_mixed k x (hFcont_W k t hx) }⟩

end LocalAssembly

/-- A fresh actual Step-0 witness and linked Piece-1 data for every
ordinary input. This requires no assertion about arbitrary supplied
Step-0 witnesses. It is not the old over-quantified Piece1V2 interface. -/
def CdxUltra3AFreshLinkedP1 : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (_hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1),
    ∃ P0 : P1BStep3Prop181Step0Data C1 S0,
      Nonempty (RouteBStep1LinkedP1Data C1 S0 P0)

/-- A fresh linked construction suffices for the exact frozen Step-1
statement, together with the two genuine rich-piece constructions. -/
theorem cdxUltra3A_step1_of_fresh_linked_and_rich
    (hFresh : CdxUltra3AFreshLinkedP1)
    (hP3 : P1BStep3P181S3_S1_ClearSrawRich)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 _P0
  obtain ⟨P0, ⟨L⟩⟩ := hFresh ε P OG D H5 C1 hCol S0
  obtain ⟨P1⟩ := cdxUltra3A_piece1RichData_of_linkedData hCol L
  exact cdxUltra3A_step1_of_local_rich hCol P1 hP3 hP2

/-- The compiled P3 closure leaves only the fresh linked construction
and genuine Piece 2. -/
theorem cdxUltra3A_step1_of_fresh_linked_and_piece2
    (hFresh : CdxUltra3AFreshLinkedP1)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  cdxUltra3A_step1_of_fresh_linked_and_rich hFresh cdxUltra3A_clearSrawRich_uncond hP2

theorem cdxUltra3A_hP1B_3A_of_fresh_linked_and_piece2
    (hFresh : CdxUltra3AFreshLinkedP1)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_p181s3_hP1B_3A_of_step1_only
    (cdxUltra3A_step1_of_fresh_linked_and_piece2 hFresh hP2)

theorem cdxUltra3A_hP1B_v3_of_fresh_linked_and_piece2
    (hFresh : CdxUltra3AFreshLinkedP1)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_step1_only
    (cdxUltra3A_step1_of_fresh_linked_and_piece2 hFresh hP2)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_piece1RichData_of_linkedData
#print axioms Poincare4DModern.Core.cdxUltra3A_step1_of_local_rich
#print axioms Poincare4DModern.Core.cdxUltra3A_step1_of_fresh_linked_and_rich
#print axioms Poincare4DModern.Core.cdxUltra3A_step1_of_fresh_linked_and_piece2
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_3A_of_fresh_linked_and_piece2
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_v3_of_fresh_linked_and_piece2
