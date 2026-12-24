import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_13_RestrictHandleRoom4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_03_HandleRooms4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_01_RichStep1Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_07A_LinkedP1InterfaceAndSplit4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private theorem ultra_linked_plus_pw
    (T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (dec : ∀ k, SixLevelTowerDecomp (T6 k).tower) :
    Pairwise fun h j : P181S3PlusHdl T6 dec =>
      Disjoint ((T6 h.1).Φ '' ((dec h.1).h₂ h.2.1 h.2.2.1).support)
        ((T6 j.1).Φ '' ((dec j.1).h₂ j.2.1 j.2.2.1).support) := by
  intro h j hne
  have hsub (h : P181S3PlusHdl T6 dec) :
      ((dec h.1).h₂ h.2.1 h.2.2.1).support ⊆ (T6 h.1).W :=
    (cdxUltra3A_h2_sub_tower (dec h.1) h.2.1 h.2.2.1).trans
      (subset_union_left.trans (T6 h.1).base_sub)
  by_cases hk : h.1 = j.1
  · rcases h with ⟨k,i₁,i₂⟩; rcases j with ⟨l,j₁,j₂⟩
    dsimp at hk; subst l
    have hij : (⟨i₁,i₂.1⟩ : Σ a : (dec k).r₁.Outlet, ((dec k).r₂ a).Outlet) ≠ ⟨j₁,j₂.1⟩ := by
      intro he
      apply hne
      cases Sigma.mk.inj_iff.mp he with
      | intro e₁ e₂ =>
        cases e₁
        have e : i₂ = j₂ := Subtype.ext (eq_of_heq e₂)
        cases e
        rfl
    have hf : i₂.1.1.2 = j₂.1.1.2 := by
      have h1 := i₂.2; have h2 := j₂.2
      dsimp only [SixLevelTowerDecomp.isPlus2] at h1 h2
      cases e1 : i₂.1.1.2 <;> cases e2 : j₂.1.1.2 <;> simp [e1,e2] at h1 h2 ⊢
    have hd := routeB_h2_support_disjoint_sameFactor (dec k) (T6 k).admissible hij hf
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.mp hd hx
      ((T6 k).injective (hsub ⟨k,i₁,i₂⟩ hx) (hsub ⟨k,j₁,j₂⟩ hy) he.symm ▸ hy)
  · exact (H5.U_pw hk).mono
      ((image_mono (hsub h)).trans (T6 h.1).image_sub)
      ((image_mono (hsub j)).trans (T6 j.1).image_sub)

private lemma ultra_linked_room_clear {k : OG.κ}
    {T6 : P1BDirectRerootedSixLevel D H5.U k} {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet} {U : Set M}
    (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ U) {Z : Set M}
    (hZ : Z ⊆ T6.baseCarrier ∪ {x | x ∉ U})
    (hR : Disjoint (T6.Φ '' (dec.r₃ i₁ i₂).surface.image) Z) :
    Disjoint env.TM.T_ext.carrier Z ∧ Disjoint (range env.TM.D_ext.disc.framing) Z ∧
      (∀ u : Euc2, 1 - env.TM.δ_B' < ‖u‖ → ‖u‖ < 1 →
        env.TM.S_B.baseMap (euc2ProdToEuc4 (u,0)) ∉ Z) := by
  have hAux : ∀ {x : M}, x ∈ U → x ∈ Z →
      x ∉ env.K_avoid_tot →
      x ∉ (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
        T6.Φ '' (dec.r₂ i₁).surface.image) → False := by
    intro x hu hz hk hother
    rcases hZ hz with hb | hn
    · by_cases hr : x ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image
      · exact disjoint_left.mp hR hr hz
      · exact (env.hBase_sub ⟨hb,hr⟩).elim hk hother
    · exact hn hu
  refine ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_, ?_⟩
  · intro x hx hz
    have hh := env.TM.hText_car_clean hx
    exact hAux hh.1 hz (fun he => hh.2 (Or.inl (Or.inl (Or.inl he))))
      (fun he => hh.2 (Or.inl (Or.inl (Or.inr he))))
  · intro x hx hz
    have hh := env.TM.hDext_clean hx
    exact hAux hh.1.2 hz (fun he => hh.2 (Or.inl (Or.inl he)))
      (fun he => hh.2 (Or.inl (Or.inr he)))
  · intro u hlo hhi hz
    have hh := env.TM.hSB_core_clean u hlo hhi
    exact hAux hh.1.2 hz (fun he => hh.2 (Or.inl he)) (fun he => hh.2 (Or.inr he))

/-- A genuine linked input supplies the complete rich Piece 1: first
remove all foreign positive subtrees from the rooms, then invoke the
compiled linked splitter on the restricted environments. -/
theorem cdxUltra3A_piece1Rich_of_linked
    (hLinked : RouteBStep1LinkedP1) :
    P1BStep3P181S3_S1_Piece1Rich := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0
  obtain ⟨L⟩ := hLinked ε P OG D H5 C1 hCol S0 P0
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

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_piece1Rich_of_linked
