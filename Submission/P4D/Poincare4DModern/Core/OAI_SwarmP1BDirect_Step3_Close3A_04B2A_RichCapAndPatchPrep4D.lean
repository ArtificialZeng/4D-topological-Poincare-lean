import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_17_PlusPushRooms4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P2_01_SubtowerAndSplice4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_CapCollarExtend4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Close 3A Prep (`Close3A_04B2A`):
# Open-Collar Base Avoidance for `cap7_pos`
(`OAI_SwarmP1BDirect_Step3_Close3A_04B2A_RichCapAndPatchPrep4D`)

Provides **`close3A_rich_cap7_openCollar_clear`**: for every `(+)`-terminal cap `P1.cap7_pos k t`,
there exists `ρ_open ∈ (0, 1/32]` such that `((P1.cap7_pos k t).disc.subCap 0 ρ_open).disc.framing`
restricted to `{p | (p.1 : Euc2) ∈ OpenD2}` is globally disjoint from ALL `(P1.T6₁ l).baseCarrier`.

Zero banned tokens, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Topology Real BigOperators Classical

open private fplus06c1_subCap_zero_framing from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D

section RichCapAndPatchPrep

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

/-! ## Section 1 — Open-Collar Base Clearance for `P1.cap7_pos` -/

set_option maxHeartbeats 1800000 in
/-- Uniform open inner-collar base avoidance on any Stage-6 terminal outlet of `P1.T6₁ k`. -/
private theorem close3A_t6_terminalBoundary_openBox_disj_baseCarrier
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (k : OG.κ) (t : (P1.T6₁ k).tower.Terminal) :
    ∃ (q s : ℝ), 0 < q ∧ q < 1 / 2 ∧ 0 < s ∧
      ∀ (z w : ℂ), 1 - q < ‖z‖ → ‖z‖ < 1 → ‖w‖ < s →
        (P1.T6₁ k).Φ (((P1.T6₁ k).tower.terminalBoundary t).chart (z, w)) ∉ (P1.T6₁ k).baseCarrier := by
  let T := P1.T6₁ k
  let dec := P1.dec₁ k
  rcases hσ : dec.terminalToSigma t with ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o_s⟩
  let st := dec.r₆ i₁ i₂ i₃ i₄ i₅
  let C := st.surface.sites
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach st (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible := dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  have hFree_second : ∀ {f : TorusFactor}, IsFreeFactor .partiallyCapped f → f = .second := by
    rintro (_ | _) h
    · cases h with | inl h1 => cases h1 | inr h2 => exact h2
    · rfl
  let p₆ : {p // p ∈ C.sites} := o_s.1.1
  have ho_eq : o_s.1 = (p₆, .second) := Prod.ext rfl (hFree_second o_s.2)
  have hrot_s : st.surface.outletRotation o_s.1 = 1 := st.freeFactorUntwisted o_s.1 o_s.2
  have htb_germ : SameBoundaryGerm (T.tower.terminalBoundary t).chart (st.surface.outgoingBoundary o_s.1).chart := by
    have ht_eq : t = dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o_s⟩ := by
      rw [← hσ]; exact (dec.terminalToSigma.symm_apply_apply t).symm
    rw [ht_eq, dec.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o_s]
    exact ha₆.entry o_s
  let oc := C.outletChart p₆.1 .second 1
  have hChart_eq : (st.surface.outgoingBoundary o_s.1).chart = st.surface.chart ∘ oc := by
    rw [ho_eq, FramedSurface.outgoingBoundary_eq, show st.surface.outletRotation (p₆, .second) = 1 from ho_eq ▸ hrot_s]
  have hGerm : (T.Φ ∘ (T.tower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
      (T.Φ ∘ st.surface.chart ∘ oc) := by
    rw [← hChart_eq]
    exact htb_germ.mono fun z hz => congrArg T.Φ hz
  -- Support inclusions & compact `K_far`:
  have hSt_sub_h1 : st.support ⊆ (dec.h₁ i₁).support :=
    ((((s2p2_r6_sub_h5 dec i₁ i₂ i₃ i₄ i₅).trans (s2p2_h5_sub_h4 dec i₁ i₂ i₃ i₄ i₅)).trans
      (s2p2_h4_sub_h3 dec i₁ i₂ i₃ i₄)).trans (s2p2_h3_sub_h2 dec i₁ i₂ i₃)).trans
      (s2p2_h2_sub_h1 dec i₁ i₂)
  have hSt_sub_T : st.support ⊆ T.tower.support :=
    hSt_sub_h1.trans (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ i₁)
  have hSt_int_sub_supp : st.interiorSupport ⊆ st.support := st.nostrict
  let K_restT : Set complexTwoSpace := T.tower.support \ st.interiorSupport
  have hKrestT_cpt : IsCompact K_restT := s2p2_K_rest_T_isCompact dec T.admissible ⟨i₁, i₂, i₃, i₄, i₅⟩
  let K_other_caps : Set complexTwoSpace := ⋃ q ∈ (C.sites \ {p₆.1}), (st.cap q).image
  have hKoc_cpt : IsCompact K_other_caps :=
    (C.finite.subset sdiff_subset).isCompact_biUnion fun q _ => (st.cap q).isCompact_image
  let K_far : Set complexTwoSpace := T.L ∪ K_restT ∪ K_other_caps
  have hKfar_cpt : IsCompact K_far := (T.compactL.union hKrestT_cpt).union hKoc_cpt
  have hSec_sub_int : (st.surface.outgoingBoundary (p₆, .second)).support ⊆ st.interiorSupport :=
    st.direct (p₆, .second)
  have hCL_disj_h1 := cdxS2P2_rich_collar_clear P1 hCol k i₁
  have hSec_disj_L : Disjoint (st.surface.outgoingBoundary (p₆, .second)).support T.L := by
    rw [Set.disjoint_left]; intro x hx hxL
    have hx_h1 : x ∈ (dec.h₁ i₁).support := hSt_sub_h1 (hSt_int_sub_supp (hSec_sub_int hx))
    exact Set.disjoint_left.mp hCL_disj_h1 (Or.inr (mem_image_of_mem _ hxL)) (mem_image_of_mem _ hx_h1)
  have hSec_disj_Kfar : Disjoint (st.surface.outgoingBoundary (p₆, .second)).support K_far := by
    refine Disjoint.union_right (Disjoint.union_right hSec_disj_L ?_) ?_
    · exact Set.disjoint_left.mpr fun _ hx hR => hR.2 (hSec_sub_int hx)
    · rw [Set.disjoint_left]; intro x hx hcap
      obtain ⟨q, ⟨hqC, hqne⟩, hxcap⟩ := mem_iUnion₂.mp hcap
      have hxs : x ∈ st.surface.image := (st.surface.outgoingBoundary_subset_interior (p₆, .second) hx).1
      have hxb : x ∈ (st.cap q).attachingBoundary.support := by
        rw [← st.contact rfl hqC]; exact ⟨hxs, hxcap⟩
      rw [(st.boundaryMatches rfl ⟨q, hqC⟩).framedCircle_image_eq,
        FramedCircle.image_eq_range_circle, st.surface.circle_outgoingBoundary] at hxb
      rw [FramedCircle.image_eq_range_circle, st.surface.circle_outgoingBoundary] at hx
      obtain ⟨u, rfl⟩ := hx; obtain ⟨v, hv⟩ := hxb
      have hg_eq : C.generatingCircle q .first v = C.generatingCircle p₆.1 .second u :=
        st.surface.embeddingOn_parametrization.injOn
          (C.axisCircles_subset_interior (C.generatingCircle_axisCircles hqC .first v)).1
          (C.axisCircles_subset_interior (C.generatingCircle_axisCircles p₆.2 .second u)).1 hv
      exact hqne (C.torusInclusion_eq hqC p₆.2
        (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first v)))
        (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second u))) hg_eq).1
  have hSec_disj_collar : Disjoint (T.Φ '' (st.surface.outgoingBoundary (p₆, .second)).support)
      (range T.collar.collarMap) :=
    hCL_disj_h1.symm.mono (image_mono ((hSec_sub_int.trans hSt_int_sub_supp).trans hSt_sub_h1)) subset_union_left
  -- Tubular neighborhood `O` of `C.zeroSection` inside `T.W`:
  obtain ⟨O, hOo, hZero_O, hO_diffeo⟩ := st.surface.diffeoOn.extends_to_open C.isCompact_zeroSection
  have hSurf_W : st.surface.image ⊆ T.W := (st.body.trans hSt_sub_T).trans (subset_union_left.trans T.base_sub)
  let O_W : Set (C.ambientSurface × ℂ) := O ∩ st.surface.chart ⁻¹' T.W
  have hOW_o : IsOpen O_W := hO_diffeo.cont.isOpen_inter_preimage hOo T.openW
  -- Analyze `(st.cap p₆.1).image` near `attachingCircle`:
  let cap := st.cap p₆.1
  have hCap_no := surface_of_no_sites (st.capsHaveNoSites rfl p₆.1 p₆.2)
  have hCap_img_eq : cap.image = cap.attachingBoundary.chart '' zeroSlice closedUnitDisk := by
    rw [FramedSurface.image_eq, HandleSites.zeroSection, hCap_no.2.2]
    ext y; constructor
    · rintro ⟨⟨_, w⟩, ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
      exact ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩
    · rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
      exact ⟨(cap.sites.planeInclusion z, 0), ⟨⟨z, hz, rfl⟩, rfl⟩, rfl⟩
  have hCap_germ : cap.attachingBoundary.chart =ᶠ[𝓝ˢ attachingCircle]
      (st.surface.chart ∘ C.outletChart p₆.1 .first (st.surface.outletRotation (p₆, .first))) :=
    st.boundaryMatches rfl p₆
  have hCap_near : (fun z : complexTwoSpace =>
      cap.attachingBoundary.chart z =
        st.surface.chart (C.outletChart p₆.1 .first (st.surface.outletRotation (p₆, .first)) z) ∧
      C.outletChart p₆.1 .first (st.surface.outletRotation (p₆, .first)) z ∈ O_W) =ᶠ[𝓝ˢ attachingCircle]
      (fun _ => True) := by
    obtain ⟨H_f, hHf_o, hAtt_Hf, hHf_d⟩ :=
      (C.outletChart_diffeoOn .first p₆.2 (st.surface.smoothTwists p₆.1 p₆.2 .first)).extends_to_open isCompact_attachingCircle
    have hInO : attachingCircle ⊆ H_f ∩ C.outletChart p₆.1 .first (st.surface.outletRotation (p₆, .first)) ⁻¹' O_W :=
      fun z hz => ⟨hAtt_Hf hz, hZero_O (C.outletChart_maps .first p₆.2 hz),
        hSurf_W (st.surface.image_eq ▸ mem_image_of_mem _ (C.outletChart_maps .first p₆.2 hz))⟩
    have hOpen_f : IsOpen (H_f ∩ C.outletChart p₆.1 .first (st.surface.outletRotation (p₆, .first)) ⁻¹' O_W) :=
      hHf_d.cont.isOpen_inter_preimage hHf_o hOW_o
    filter_upwards [hCap_germ, hOpen_f.mem_nhdsSet.mpr hInO] with z hz1 hz2
    exact propext ⟨fun _ => trivial, fun _ => ⟨hz1, hz2.2⟩⟩
  obtain ⟨q_cap, s_cap, hqcap_pos, _, hscap_pos, _, hCap_box⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST hCap_near
  let K_cap_in : Set complexTwoSpace :=
    cap.attachingBoundary.chart '' zeroSlice (Metric.closedBall (0 : ℂ) (1 - q_cap / 2))
  have hKcap_in_cpt : IsCompact K_cap_in := by
    have hcd : ContinuousOn cap.attachingBoundary.chart (zeroSlice closedUnitDisk) := by
      have h1 : cap.attachingBoundary.chart = cap.chart ∘ cap.sites.thickenedBase := rfl
      rw [h1]
      exact cap.diffeoOn.cont.comp (cap.sites.thickenedBase_diffeoOn.cont.mono
        (by rw [hCap_no.2.1])) (by rw [← hCap_no.2.1]; exact cap.sites.thickenedBase_maps)
    refine ((isCompact_closedBall (0 : ℂ) (1 - q_cap / 2)).prod isCompact_singleton).image_of_continuousOn
      (hcd.mono fun z hz => ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans (by linarith)), hz.2⟩)
  have hKcap_in_disj : Disjoint K_cap_in st.surface.image := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ hx_surf
    have hw0 : w = 0 := hw; subst hw0
    have hz_lt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
    have hmem_cap : cap.attachingBoundary.chart (z, 0) ∈ cap.image :=
      hCap_img_eq ▸ ⟨(z, 0), ⟨mem_closedBall_zero_iff.mpr hz_lt1.le, rfl⟩, rfl⟩
    have hmem_bdy : cap.attachingBoundary.chart (z, 0) ∈ cap.attachingBoundary.support := by
      rw [← st.contact rfl p₆.2]; exact ⟨hx_surf, hmem_cap⟩
    obtain ⟨⟨z', w'⟩, hz', hEq⟩ := hmem_bdy
    rcases attachingCircle_iff.mp hz' with ⟨hz'1, rfl⟩
    have hinj := cap.embeddingOn_parametrization.injOn
      (hCap_no.2.2 ▸ ⟨z, mem_closedBall_zero_iff.mpr hz_lt1.le, rfl⟩)
      (hCap_no.2.2 ▸ ⟨z', mem_closedBall_zero_iff.mpr hz'1.le, rfl⟩) hEq.symm
    have hzz' : z = z' := cap.sites.diffeoOn_planeInclusion.injOn
      (hCap_no.1 ▸ trivial) (hCap_no.1 ▸ trivial) hinj
    linarith [hzz' ▸ hz'1]
  have hCol_cpt : IsCompact (range T.collar.collarMap) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hAnn : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnn
    exact isCompact_range T.collar.isEmbedding.continuous
  obtain ⟨U_germ, hUg_o, hAtt_Ug, hUg_eq⟩ := mem_nhdsSet_iff_exists.mp hGerm
  obtain ⟨H_oc, hHoc_o, hAtt_Hoc, hHoc_d⟩ :=
    (C.outletChart_diffeoOn .second p₆.2 (fun _ => SmoothAt.const _ _)).extends_to_open isCompact_attachingCircle
  let W_bad : Set complexTwoSpace := K_far ∪ K_cap_in
  have hWbad_cpt : IsCompact W_bad := hKfar_cpt.union hKcap_in_cpt
  have hPointwise : (fun q : complexTwoSpace =>
      ‖q.1‖ < 1 → T.Φ ((T.tower.terminalBoundary t).chart q) ∉ T.baseCarrier) =ᶠ[𝓝ˢ attachingCircle]
      (fun _ => True) := by
    rw [Filter.EventuallyEq, eventually_nhdsSet_iff_forall]
    rintro _ ⟨u, rfl⟩
    have hoc_at : oc (circleInPlane u) = (C.generatingCircle p₆.1 .second u, 0) :=
      C.outletChart_on_circle .second p₆.1 1 u
    have hsurf_at : st.surface.chart (oc (circleInPlane u)) =
        st.surface.parametrization (C.generatingCircle p₆.1 .second u) := by
      rw [hoc_at]; rfl
    have hmem_sec : st.surface.parametrization (C.generatingCircle p₆.1 .second u) ∈
        (st.surface.outgoingBoundary (p₆, .second)).support := by
      rw [FramedCircle.image_eq_range_circle, st.surface.circle_outgoingBoundary]; exact ⟨u, rfl⟩
    have hnot_bad : st.surface.chart (oc (circleInPlane u)) ∉ W_bad := by
      rw [hsurf_at]; rintro (hf | hc)
      · exact disjoint_left.mp hSec_disj_Kfar hmem_sec hf
      · exact disjoint_left.mp hKcap_in_disj hc (st.surface.outgoingBoundary_subset_interior _ hmem_sec).1
    have hnot_col : T.Φ (st.surface.chart (oc (circleInPlane u))) ∉ range T.collar.collarMap := by
      rw [hsurf_at]; exact disjoint_left.mp hSec_disj_collar (mem_image_of_mem _ hmem_sec)
    have hIn_OW : oc (circleInPlane u) ∈ O_W := by
      rw [hoc_at]
      have hz : (C.generatingCircle p₆.1 .second u, (0 : ℂ)) ∈ C.zeroSection :=
        ⟨(C.axisCircles_subset_interior (C.generatingCircle_axisCircles p₆.2 .second u)).1, rfl⟩
      exact ⟨hZero_O hz, hSurf_W (st.surface.image_eq ▸ mem_image_of_mem _ hz)⟩
    let U₁ := H_oc ∩ oc ⁻¹' O_W
    have hU₁_o : IsOpen U₁ := hHoc_d.cont.isOpen_inter_preimage hHoc_o hOW_o
    have hu_U₁ : circleInPlane u ∈ U₁ := ⟨hAtt_Hoc (circleInPlane_attachingCircle u), hIn_OW⟩
    have hCont_j : ContinuousOn (st.surface.chart ∘ oc) U₁ :=
      (hO_diffeo.cont.mono inter_subset_left).comp (hHoc_d.cont.mono inter_subset_left) (fun _ hz => hz.2)
    have hCont_Φ : ContinuousOn (T.Φ ∘ st.surface.chart ∘ oc) U₁ :=
      T.smooth.continuousOn.comp hCont_j (fun _ hz => hz.2.2)
    have hNh_U₁ : U₁ ∈ 𝓝 (circleInPlane u) := hU₁_o.mem_nhds hu_U₁
    have hNh_bad : U₁ ∩ (st.surface.chart ∘ oc) ⁻¹' W_badᶜ ∈ 𝓝 (circleInPlane u) :=
      (hCont_j.isOpen_inter_preimage hU₁_o hWbad_cpt.isClosed.isOpen_compl).mem_nhds ⟨hu_U₁, hnot_bad⟩
    have hNh_col : U₁ ∩ (T.Φ ∘ st.surface.chart ∘ oc) ⁻¹' (range T.collar.collarMap)ᶜ ∈ 𝓝 (circleInPlane u) :=
      (hCont_Φ.isOpen_inter_preimage hU₁_o hCol_cpt.isClosed.isOpen_compl).mem_nhds ⟨hu_U₁, hnot_col⟩
    have hNh_ug : U_germ ∈ 𝓝 (circleInPlane u) := hUg_o.mem_nhds (hAtt_Ug (circleInPlane_attachingCircle u))
    filter_upwards [hNh_U₁, hNh_bad, hNh_col, hNh_ug] with q hqU1 hqBad hqCol hqUg
    refine propext ⟨fun _ => trivial, fun _ hq_lt1 hmem => ?_⟩
    have hEq_germ : T.Φ ((T.tower.terminalBoundary t).chart q) = T.Φ (st.surface.chart (oc q)) :=
      hUg_eq hqUg
    rw [hEq_germ] at hmem
    rcases hmem with ⟨y, hy_base, hy_eq⟩ | hcol
    · have hy_eq' : y = st.surface.chart (oc q) :=
        T.injective (T.base_sub hy_base) hqU1.2.2 hy_eq
      subst hy_eq'
      have hnot_Kfar : st.surface.chart (oc q) ∉ K_far := fun h => hqBad.2 (Or.inl h)
      have hnot_Kcapin : st.surface.chart (oc q) ∉ K_cap_in := fun h => hqBad.2 (Or.inr h)
      have hin_st_or_cap : st.surface.chart (oc q) ∈ st.surface.image ∨ st.surface.chart (oc q) ∈ cap.image := by
        rcases hy_base with hTsupp | hL
        · by_cases hint : st.surface.chart (oc q) ∈ st.interiorSupport
          · have hst : st.surface.chart (oc q) ∈ st.support := hSt_int_sub_supp hint
            rw [st.support_eq_caps_union rfl] at hst
            rcases hst with hsf | hc
            · exact Or.inl hsf
            · obtain ⟨q', hq'C, hq'm⟩ := mem_iUnion₂.mp hc
              by_cases hqq : q' = p₆.1
              · exact Or.inr (by subst hqq; exact hq'm)
              · exact (hnot_Kfar (Or.inr (mem_iUnion₂.mpr ⟨q', ⟨hq'C, hqq⟩, hq'm⟩))).elim
          · exact (hnot_Kfar (Or.inl (Or.inr ⟨hTsupp, hint⟩))).elim
        · exact (hnot_Kfar (Or.inl (Or.inl hL))).elim
      have hNorm_nonneg : ∃ R : ℝ, 0 ≤ R ∧ (oc q).2 = (R : ℂ) := by
        rcases hin_st_or_cap with hsf | hcap
        · rw [st.surface.image_eq] at hsf
          obtain ⟨p₀, hp₀, hp₀_eq⟩ := hsf
          have hEq_p := hO_diffeo.injOn (hZero_O hp₀) hqU1.2.1 hp₀_eq
          exact ⟨0, le_rfl, (congrArg Prod.snd hEq_p).symm.trans hp₀.2⟩
        · rw [hCap_img_eq] at hcap
          obtain ⟨⟨z_c, w_c⟩, ⟨hz_c, hw_c⟩, hzc_eq⟩ := hcap
          have hwc0 : w_c = 0 := hw_c; subst hwc0
          have hzc_gt : 1 - q_cap / 2 < ‖z_c‖ := by
            by_contra hle; push Not at hle
            exact hnot_Kcapin ⟨(z_c, 0), ⟨mem_closedBall_zero_iff.mpr hle, rfl⟩, hzc_eq⟩
          have hzc_le1 : ‖z_c‖ ≤ 1 := mem_closedBall_zero_iff.mp hz_c
          obtain ⟨hEq_cap, hMem_OW⟩ :=
            (hCap_box (z_c, 0) (by linarith) (by linarith) (by simpa using hscap_pos)).mpr trivial
          rw [hEq_cap] at hzc_eq
          have hEq_p := hO_diffeo.injOn hMem_OW.1 hqU1.2.1 hzc_eq
          have hsnd := congrArg Prod.snd hEq_p
          rw [C.outletChart_base .first p₆.1 _ z_c] at hsnd
          exact ⟨1 - ‖z_c‖, sub_nonneg.mpr hzc_le1, hsnd.symm⟩
      obtain ⟨R, hR0, hR_eq⟩ := hNorm_nonneg
      have hre := congrArg Complex.re hR_eq
      simp [oc, HandleSites.outletChart, TorusFactor.outletCoordinates, TorusFactor.signedDistance] at hre
      linarith
    · exact hqCol.2 hcol
  obtain ⟨q, s, hq_pos, hq_lt, hs_pos, _, hBox⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST hPointwise
  exact ⟨q, s, hq_pos, by linarith, hs_pos, fun z w hlo hlt1 hw =>
    ((hBox (z, w) hlo (by linarith) hw).mpr trivial) hlt1⟩

set_option maxHeartbeats 1200000 in
/-- **Open-Collar Global Base Avoidance for `P1.cap7_pos k t`**:
Finds `ρ_open ∈ (0, 1/32]` such that the normal-shrunk `(+)`-cap `(P1.cap7_pos k t).disc.subCap 0 ρ_open`
avoids EVERY `(P1.T6₁ l).baseCarrier` on its entire open interior `{p | (p.1 : Euc2) ∈ OpenD2}`! -/
theorem close3A_rich_cap7_openCollar_clear
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (k : OG.κ) (t : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}) :
    ∃ (ρ_open : ℝ) (hρ0 : 0 < ρ_open) (hρ32 : ρ_open ≤ 1 / 32),
      ∀ l : OG.κ, Disjoint
        (((P1.cap7_pos k t).disc.subCap (α := 0) (by norm_num) hρ0 hρ32).disc.framing ''
          {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (P1.T6₁ l).baseCarrier := by
  let G := P1.cap7_pos k t
  obtain ⟨q_b, s_b, hqb0, _, hsb0, hBase_box⟩ :=
    close3A_t6_terminalBoundary_openBox_disj_baseCarrier P1 hCol k t.1
  have hGerm_near : (fun z : complexTwoSpace =>
      ((P1.T6₁ k).Φ ∘ ((P1.T6₁ k).tower.terminalBoundary t.1).chart) z =
        (G.disc.disc.extMap ∘ complexTwoToEuc4CLE_A8) z) =ᶠ[𝓝ˢ attachingCircle] (fun _ => True) := by
    filter_upwards [G.collar] with z hz; exact propext ⟨fun _ => trivial, fun _ => hz⟩
  obtain ⟨q_g, s_g, hqg0, _, hsg0, _, hGerm_box⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST hGerm_near
  let r_c : ℝ := max (1 / 2) (1 - min q_b q_g / 2)
  have hrc_lt1 : r_c < 1 := max_lt (by norm_num) (by linarith [lt_min hqb0 hqg0])
  -- Closed set of all bases `Z_base_all` and foreign bases `Z_base_for`:
  let Z_base_all : Set M := ⋃ l : OG.κ, (P1.T6₁ l).baseCarrier
  have hZall_cl : IsClosed Z_base_all :=
    (p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun l => (P1.T6₁ l).baseCarrier)
      (fun l _ hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx)).isClosed_iUnion
      fun l => (P1.T6₁ l).isCompact_baseCarrier.isClosed
  let Z_base_for : Set M := ⋃ l : OG.κ, if l = k then ∅ else (P1.T6₁ l).baseCarrier
  have hZfor_cl : IsClosed Z_base_for :=
    (p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun l => if l = k then ∅ else (P1.T6₁ l).baseCarrier)
      (fun l _ hx => by
        split_ifs at hx
        · exact hx.elim
        · exact p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx)).isClosed_iUnion
      fun l => by split_ifs; exact isClosed_empty; exact (P1.T6₁ l).isCompact_baseCarrier.isClosed
  -- Compact inner core `{‖u‖ ≤ r_c}` avoids `Z_base_all`:
  let K_in4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) r_c ×ˢ {(0 : Euc2)})
  have hKin4_cpt : IsCompact K_in4 :=
    ((isCompact_closedBall (0 : Euc2) r_c).prod isCompact_singleton).image continuous_euc2ProdToEuc4
  have hKin4_pre : K_in4 ⊆ G.disc.disc.extMap ⁻¹' Z_base_allᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ hz
    have hv0 : v = 0 := hv; subst hv0
    have hult : ‖u‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hu) hrc_lt1
    rcases mem_iUnion.mp hz with ⟨l, hl⟩
    have hcore : G.disc.disc.core ⟨u, mem_closedBall_zero_iff.mpr hult.le⟩ ∈ (P1.T6₁ l).baseCarrier := by
      rwa [← discCoreMap4D_eq_core G.disc.disc]
    exact cdxS2P2_rich_original_open_core_clear P1 k t ⟨u, mem_closedBall_zero_iff.mpr hult.le⟩
      (mem_ball_zero_iff.mpr hult) l hcore
  obtain ⟨s_in, hsin0, hsin_sub⟩ :=
    hKin4_cpt.exists_thickening_subset_open (hZall_cl.isOpen_compl.preimage G.disc.disc.contMDiff_extMap.continuous) hKin4_pre
  -- Full core `{‖u‖ ≤ 1}` avoids `Z_base_for`:
  let K_full4 : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hKfull4_cpt : IsCompact K_full4 :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image continuous_euc2ProdToEuc4
  have hKfull4_pre : K_full4 ⊆ G.disc.disc.extMap ⁻¹' Z_base_forᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ hz
    have hv0 : v = 0 := hv; subst hv0
    rcases mem_iUnion.mp hz with ⟨l, hl⟩
    split_ifs at hl with hlk
    · exact hl
    · have hcore : G.disc.disc.core ⟨u, hu⟩ ∈ (P1.T6₁ l).baseCarrier := by
        rwa [← discCoreMap4D_eq_core G.disc.disc]
      have hc0 : G.disc.disc.core ⟨u, hu⟩ ∈ range (S0.cap7_gp k (P1.ePlusTerm k t).1).disc.disc.core :=
        ⟨⟨u, hu⟩, (P1.hcap7_pos_core k t ⟨u, hu⟩).symm⟩
      rcases P1.hbase_sub l hcore with hOld | hNew
      · exact Set.disjoint_left.mp (S0.cap7_foreign_base k (P1.ePlusTerm k t).1 l (Ne.symm hlk))
          ((S0.cap7_gp k (P1.ePlusTerm k t).1).disc.disc.range_core_subset hc0) hOld
      · rcases mem_iUnion.mp hNew with ⟨i, hi⟩
        exact Set.disjoint_left.mp (P0.U_clean_disj_for_cap7 l i k hlk (P1.ePlusTerm k t).1)
          (subset_closure hi) hc0
  obtain ⟨s_for, hsfor0, hsfor_sub⟩ :=
    hKfull4_cpt.exists_thickening_subset_open (hZfor_cl.isOpen_compl.preimage G.disc.disc.contMDiff_extMap.continuous) hKfull4_pre
  let ρ_open : ℝ := min (1 / 32) (min (min s_b s_g / 2) (min (s_in / 2) (s_for / 2)))
  have hρ0 : 0 < ρ_open :=
    lt_min (by norm_num) (lt_min (half_pos (lt_min hsb0 hsg0)) (lt_min (half_pos hsin0) (half_pos hsfor0)))
  have hρ32 : ρ_open ≤ 1 / 32 := min_le_left _ _
  refine ⟨ρ_open, hρ0, hρ32, fun l => Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨p, hp_open, rfl⟩ hl
  rw [fplus06c1_subCap_zero_framing G.disc hρ0 hρ32] at hl
  have hρ_le_sb : ρ_open < s_b := by
    have h1 : ρ_open ≤ min s_b s_g / 2 := (min_le_right (1 / 32 : ℝ) _).trans (min_le_left _ _)
    have h2 : min s_b s_g ≤ s_b := min_le_left s_b s_g
    linarith [lt_min hsb0 hsg0]
  have hρ_le_sg : ρ_open < s_g := by
    have h1 : ρ_open ≤ min s_b s_g / 2 := (min_le_right (1 / 32 : ℝ) _).trans (min_le_left _ _)
    have h2 : min s_b s_g ≤ s_g := min_le_right s_b s_g
    linarith [lt_min hsb0 hsg0]
  have hρ_lt_sin : ρ_open < s_in := by
    have h1 : ρ_open ≤ s_in / 2 := ((min_le_right (1 / 32 : ℝ) _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith
  have hρ_lt_sfor : ρ_open < s_for := by
    have h1 : ρ_open ≤ s_for / 2 := ((min_le_right (1 / 32 : ℝ) _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith
  have hdist_le : dist (euc2ProdToEuc4 (p.1.1, ρ_open • p.2.1)) (euc2ProdToEuc4 (p.1.1, 0)) ≤ ρ_open := by
    rw [dist_eq_norm]
    have hn := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ_open • p.2.1) p.1.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at hn
    exact hn.trans (by nlinarith [mem_closedBall_zero_iff.mp p.2.2])
  by_cases hlk : l = k
  · subst hlk
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ r_c
    · exact hsin_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
        ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hle, rfl⟩, rfl⟩,
        lt_of_le_of_lt hdist_le hρ_lt_sin⟩) (mem_iUnion.mpr ⟨l, hl⟩)
    · push Not at hle
      let z_c : ℂ := complexToEuc2CLE_A8.symm p.1.1
      let w_c : ℂ := complexToEuc2CLE_A8.symm (ρ_open • p.2.1)
      have hzc_norm : ‖z_c‖ = ‖(p.1 : Euc2)‖ := complexToEuc2CLE_A8_symm_norm p.1.1
      have hwc_norm : ‖w_c‖ ≤ ρ_open := by
        rw [complexToEuc2CLE_A8_symm_norm, norm_smul, Real.norm_of_nonneg hρ0.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      have hzc_gt_b : 1 - q_b < ‖z_c‖ := by
        rw [hzc_norm]; linarith [le_max_right (1 / 2 : ℝ) (1 - min q_b q_g / 2), min_le_left q_b q_g, hqb0]
      have hzc_gt_g : 1 - q_g < ‖z_c‖ := by
        rw [hzc_norm]; linarith [le_max_right (1 / 2 : ℝ) (1 - min q_b q_g / 2), min_le_right q_b q_g, hqg0]
      have hzc_lt1 : ‖z_c‖ < 1 := by rw [hzc_norm]; exact mem_ball_zero_iff.mp hp_open
      have harg : euc2ProdToEuc4 (p.1.1, ρ_open • p.2.1) = complexTwoToEuc4CLE_A8 (z_c, w_c) := by
        rw [complexTwoToEuc4CLE_A8_apply]
        dsimp [z_c, w_c]
        rw [complexToEuc2CLE_A8.apply_symm_apply, complexToEuc2CLE_A8.apply_symm_apply]
      rw [harg] at hl
      have hEq := (hGerm_box (z_c, w_c) hzc_gt_g (by linarith) (lt_of_le_of_lt hwc_norm hρ_le_sg)).mpr trivial
      change (P1.T6₁ l).Φ (((P1.T6₁ l).tower.terminalBoundary t.1).chart (z_c, w_c)) =
        G.disc.disc.extMap (complexTwoToEuc4CLE_A8 (z_c, w_c)) at hEq
      rw [← hEq] at hl
      exact hBase_box z_c w_c hzc_gt_b hzc_lt1 (lt_of_le_of_lt hwc_norm hρ_le_sb) hl
  · exact hsfor_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
      ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, rfl⟩,
      lt_of_le_of_lt hdist_le hρ_lt_sfor⟩) (mem_iUnion.mpr ⟨l, by rw [ite_eq_right hlk]; exact hl⟩)

end RichCapAndPatchPrep

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.close3A_rich_cap7_openCollar_clear
