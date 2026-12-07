import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04D1B_RichCapPushDown4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04C2_MultiPatchTubeExactCollar4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_23_RichTubeOutput4D

/-!
# Pillar 1B Direct V2 Step 3 — Unconditional Closure of `P1BStep3P181S3_S1_Piece2Rich` (`M2_04D2`)
(`OAI_SwarmP1BDirect_Step3_UniDrv_M2_04D2_ClosePiece2Rich4D`)

Wires our compiled `M2_04D1A` (`m2_04d1a_build_handlePrep`) + `M2_04D1B` (`m2_04d1b_build_pushedCaps`)
into our compiled height-4 multi-patch tubing engine
`M2_04C2.p1bStep3_uniDrv_multiPatch_tube_h4_exactCollar_avoidSurf` and assembles via
`CdxUltra3A_23.cdxUltra3A_rich_tube_output` to unconditionally export:

- **`Poincare4DModern.Core.p1bStep3_uniDrv_piece2Rich_uncond : P1BStep3P181S3_S1_Piece2Rich`**!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

set_option maxHeartbeats 2400000 in
/-- **Unconditional Closure of Rich Step-1 Piece 2 (`p1bStep3_uniDrv_piece2Rich_uncond`)**:
Given `P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0` and clean Stage-2 dual spheres `S_clean`,
constructs globally pairwise full-carrier-disjoint height-4 `(+)`-side gropes `G4_pos` with exact
OAI collars avoiding `T6₁.baseCarrier` and `S_clean` within the `(3, 10)` mixed-chain budget! -/
theorem p1bStep3_uniDrv_piece2Rich_uncond : P1BStep3P181S3_S1_Piece2Rich := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 P1 S_clean
    hS_for hS_cap hS_UA1 hS_Dpos3 hS_mix46
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
  let H := P181S3PlusHdl P1.T6₁ P1.dec₁
  let B := Σ k, (P1.dec₁ k).r₁.Outlet
  let Z_Sclean : Set M := ⋃ b : B, (S_clean b.1 b.2).closedCarrier
  let Z_base : Set M := ⋃ l, (P1.T6₁ l).baseCarrier
  have hS_lf : LocallyFinite (fun b : B => (S_clean b.1 b.2).closedCarrier) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 4) (m_del := 6) (by omega) (by omega) _ hS_mix46
  have hZSclean_cl : IsClosed Z_Sclean :=
    hS_lf.isClosed_iUnion fun b => (S_clean b.1 b.2).isCompact_closedCarrier.isClosed
  have hZbase_lf : LocallyFinite (fun l : OG.κ => (P1.T6₁ l).baseCarrier) :=
    p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega) _
      fun l _ hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx
  have hZbase_cl : IsClosed Z_base :=
    hZbase_lf.isClosed_iUnion fun l => (P1.T6₁ l).isCompact_baseCarrier.isClosed
  have hWh_lf : LocallyFinite P1.W_h := cdxS2P2_rich_handle_rooms_lf P1
  -- Step 1: Build prepared handle patches & thinned exterior duals (`M2_04D1A`):
  obtain ⟨HP⟩ := m2_04d1a_build_handlePrep hCol P1 S_clean hS_UA1 hS_Dpos3 hS_mix46
  -- Step 2: Build pushed-down, patch-slid, outer-collar-glued embedded caps (`M2_04D1B`):
  obtain ⟨PC⟩ := m2_04d1b_build_pushedCaps hCol P1 S_clean hS_for hS_cap hS_mix46 HP
  -- Step 3: Build locally finite open `(3, 8)` cap control rooms (`CdxUltra3A_29`):
  obtain ⟨V_cap, hVcap_o, hVcap_sub, hVcap_lf, hVcap_mix⟩ :=
    cdxUltra3A_rich_control_rooms P1 (fun a : A => range (PC.C_B3 a).disc.framing) PC.hCB_mix
  -- Step 4: Verify room inclusions & obstacle clearances for `M2_04C2`:
  have hWh_K (h : H) : Disjoint (P1.W_h h) OG.obstacleWExt :=
    disjoint_left.mpr fun _ hx hK => (H5.U_sub_ext h.1 (P1.hWh_sub_H5U h hx)) hK
  have hUA1_W (h : H) : P1.U_A1 h ⊆ P1.W_h h := subset_closure.trans ((P1.hUA1_cl_sub h).trans sdiff_subset)
  have hVext'_W (h : H) : HP.V_ext' h ⊆ P1.W_h h := (HP.hVext'_sub h).trans (P1.hVext_sub_W h)
  have hOF'_W (h : H) : HP.O_F' h ⊆ P1.W_h h := (HP.hOF'_sub h).trans (P1.hOF_sub_W h)
  have hOF'_pw : Pairwise fun h₁ h₂ : H => Disjoint (HP.O_F' h₁) (HP.O_F' h₂) :=
    fun _ _ hne => (P1.hWh_pw hne).mono (hOF'_W _) (hOF'_W _)
  have hOF'_lf : LocallyFinite HP.O_F' := hWh_lf.subset hOF'_W
  have hUA1_disj_OF' (h₁ h₂ : H) : Disjoint (P1.U_A1 h₁) (HP.O_F' h₂) := by
    by_cases he : h₁ = h₂
    · subst h₂; exact (P1.hUA1_disj_OF h₁).mono_right (HP.hOF'_sub h₁)
    · exact (P1.hWh_pw he).mono (hUA1_W h₁) (hOF'_W h₂)
  have hF'_core_int (h : H) :
      range (HP.F_patch' h).core ⊆ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport := by
    let r₃ := (P1.dec₁ h.1).r₃ h.2.1 h.2.2.1
    rintro _ ⟨x, rfl⟩
    rw [(HP.hz'_props h x).2]
    have hz := (HP.hz'_props h x).1
    have hreg : r₃.surface.sites.planeInclusion (HP.z_patch' h x) ∈ r₃.surface.sites.regularInterior :=
      (r₃.surface.sites.planeInclusion_regularInterior (by
        rw [HandleSites.planeChartSource, r₃.surface.sites.remainingPlane_iff]
        intro p hp hm
        exact r₃.surface.sites.remainingPlane_iff.mp hz.2 p hp
          (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num))))).mpr (mem_ball_zero_iff.mp hz.1)
    refine ⟨_, ?_, rfl⟩
    rw [(P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1]
    exact Tower.stageInterior_subset _ (subset_union_left (r₃.surface.interiorImage_eq_image ▸ ⟨_, hreg.1, rfl⟩))
  have hZforb_core (h : H) : Disjoint Z_Sclean (range (HP.F_patch' h).core) :=
    disjoint_iUnion_left.mpr fun b =>
      (cdxS2P2_clean_disj_plus_interior P1 hCol S_clean hS_for b.1 b.2 h).mono_right (hF'_core_int h)
  have hZforb_UA1 (h : H) : Disjoint Z_Sclean (P1.U_A1 h) :=
    disjoint_iUnion_left.mpr fun b => (hS_UA1 b.1 b.2 h).mono_right subset_closure
  have hZforb_Dext (h : H) : Disjoint Z_Sclean (range (HP.D_pos3' h).disc.framing) :=
    disjoint_iUnion_left.mpr fun b => (HP.hVext'_disj_Sclean h b.1 b.2).symm.mono_right (HP.hD'_sub_Vext' h)
  have hFinH (a : A) : {h : H | (range (PC.C_B3 a).disc.framing ∩ HP.O_F' h).Nonempty}.Finite :=
    (step1_locallyFinite_finite_hits hOF'_lf (isCompact_range (PC.C_B3 a).disc.framing.continuous)).subset
      fun _ ⟨y, hy1, hy2⟩ => ⟨y, hy2, hy1⟩
  have hFinB (h : H) : {a : A | (range (PC.C_B3 a).disc.framing ∩ HP.O_F' h).Nonempty}.Finite :=
    (step1_locallyFinite_finite_hits PC.hCB_lf (HP.hOF'_cpt h)).subset
      fun _ hh => hh.mono (inter_subset_inter_right _ subset_closure)
  have hZbase_UA1 (h : H) : Disjoint (P1.U_A1 h) Z_base :=
    disjoint_iUnion_right.mpr fun l => by
      by_cases he : l = h.1
      · subst l; exact disjoint_left.mpr fun _ hx hb => (P1.hUA1_cl_sub h (subset_closure hx)).2 hb
      · exact (m2_04d1a_t6_baseCarrier_disj_foreign_H5U (P1.T6₁ l) he).symm.mono_left
          ((hUA1_W h).trans (P1.hWh_sub_H5U h))
  have hZbase_Vext' (h : H) : HP.V_ext' h ∩ Z_base ⊆ range (HP.F_patch' h).core := by
    intro y hy
    rcases HP.hVext'_inter_base h hy with ⟨_, ⟨_, ⟨z, hzB, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨x, _, rfl⟩ := HP.hBg_sub h (ball_subset_closedBall hzB)
    exact ⟨x, (HP.hz'_props h x).2⟩
  -- Step 5: Invoke compiled `M2_04C2.p1bStep3_uniDrv_multiPatch_tube_h4_exactCollar_avoidSurf`!
  obtain ⟨b_ex, G_ex, hGerm, hBdy_sub, hG_pw, _, hG_sub, _, hG_clear⟩ :=
    p1bStep3_uniDrv_multiPatch_tube_h4_exactCollar_avoidSurf P.orient OG.isClosed_obstacleWExt
      HP.F_patch' HP.hF'_inj HP.hF'_bij
      P1.F_pos3 HP.D_pos3' HP.hFpos3_inter_D' HP.hFpos3_open_disj_D' HP.hD'_inj
      HP.u₀' HP.hu₀'_open HP.hD'_hit0 HP.hD'_uniq0 HP.hD'_tr0
      P1.W_h P1.U_A1 HP.V_ext' HP.O_F'
      hWh_K hWh_lf P1.hUA1_open hUA1_W P1.hFpos3_sub
      HP.hVext'_open hVext'_W HP.hD'_sub_Vext'
      HP.hOF'_open HP.hF'_sub_OF' hOF'_W hOF'_pw hOF'_lf hUA1_disj_OF'
      (fun _ _ hne => (P1.hWh_pw hne).mono (union_subset (hVext'_W _) (hUA1_W _)) (union_subset (hVext'_W _) (hUA1_W _)))
      (fun _ _ hne => (P1.hWh_pw hne).mono ((HP.hD'_sub_Vext' _).trans (hVext'_W _)) ((HP.hF'_sub_OF' _).trans (hOF'_W _)))
      Z_Sclean hZSclean_cl hZforb_core hZforb_UA1 hZforb_Dext
      (fun a : A => (P1.cap7_pos a.1 a.2).disc) PC.η PC.hη0 PC.hη32 PC.C_B3
      PC.r_in PC.hrin_lo PC.hrin_lt PC.hCB_outer PC.hCB_inj PC.hCB_pw PC.hCB_lf
      V_cap hVcap_o hVcap_sub hVcap_lf
      PC.hCB_col_disj_core
      (fun a => (disjoint_iUnion_right.mpr fun b : B => PC.hCB_disj_Sclean a b.1 b.2).mono_left (image_subset_range _ _))
      PC.hCB_disj_UA1 PC.hCB_disj_Dext
      PC.hCB_hits_open PC.hCB_tr PC.hCB_finHits hFinH hFinB
      Z_base hZbase_cl
      (fun h _ hx => HP.hF'_inter_base h ⟨image_subset_range _ _ hx.1.2, hx.2⟩)
      hZbase_UA1 hZbase_Vext' PC.hCB_open_base
  -- Step 6: Assemble the literal `P1BStep3P181S3_S1_Piece2Rich` output via `CdxUltra3A_23.cdxUltra3A_rich_tube_output`!
  exact cdxUltra3A_rich_tube_output P1 S_clean
    (fun a : A => (P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (PC.hη0 a) (PC.hη32 a))
    b_ex G_ex hGerm hBdy_sub PC.hCB_bdy_for
    (fun a l j₁ => (PC.hCB_disj_Sclean a l j₁).mono_left (by
      rintro _ ⟨p, rfl⟩; exact ⟨p.1, (PC.C_B3 a).disc.agrees_boundary p⟩))
    hG_pw
    (fun a => cdxUltra3A_rich_tube_budget P1 a.1 (hVcap_sub a) (hVcap_mix a)
      ((hG_sub a).trans (union_subset_union_right _ fun _ hx => by
        rcases mem_iUnion₂.mp hx with ⟨h, hh, hxW⟩
        exact mem_iUnion₂.mpr ⟨h, hh.mono (inter_subset_inter_right _ (HP.hOF'_sub h)), hxW⟩)))
    (fun a l => (hG_clear a).mono_right
      ((subset_iUnion (fun k => (P1.T6₁ k).baseCarrier) l).trans (subset_union_right.trans subset_union_left)))
    (fun a l j₁ => (hG_clear a).mono_right
      ((subset_iUnion (fun b : B => (S_clean b.1 b.2).closedCarrier) ⟨l, j₁⟩).trans
        (subset_union_left.trans subset_union_left)))

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_piece2Rich_uncond
