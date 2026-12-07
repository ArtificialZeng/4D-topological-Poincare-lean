import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2B_BdyTwist_01_GaugeAndTwist4D
import Poincare4DModern.Core.OAI_SwarmL4Disk_Assemble4D
import Poincare4DModern.Core.OAI_SwarmTower_CapCollarExtend4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 2B Helper — Module 2: Twisted-Outlet Base Avoidance & Proper Thinning
(`OAI_SwarmP1BDirect_Step2B_BdyTwist_02_OutletThin4D`)

Standalone, zero-warning `.direct` helper module (< 850 lines) proving:
1. `p1bStep2B_twistedOutlet_openBase_disj_baseCarrier`: uniform open inner-collar avoidance of
   `ER.extra.T6.baseCarrier` for any twisted Stage-6 outlet `TW`.
2. `p1bStep2B_outletDisk_squashNormal`: normal-fiber squashing of a `SwarmLevel4OutletDisk`
   preserving core, double-point invariants, and `𝓝ˢ attachingCircle` collar germ.
3. **`p1bStep2B_sub4_outletDiskAndProperThin`**: directly closes
   `P1BDirectV2Step2B_Sub4_OutletDiskAndProperThin` (`Sub2Reduction4D`).

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

open private cinfFramedDisc_of_global_smooth_l4 from Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

/-! ## Section 4 — Twisted-Outlet Base Avoidance, Normal Squashing & Proper Thinning (`Sub4`) -/

section OutletProperThin

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

private lemma p1bStep2B_sixLevel_root_attach
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D} {k : OG.κ}
    (E : P1BDirectRerootedSixLevelExtra D H5 k) :
    ∃ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
      E.T6.tower = Tower.attach r₁ h₁ := by
  have hlev := E.T6.levels
  cases h : E.T6.tower with
  | terminal _ => rw [h] at hlev; simp [Tower.HasLevels, p1bSixLevelBodyPattern] at hlev
  | @attach m₀ r₀ h₀ =>
    rw [h] at hlev; rcases hlev with ⟨rest, hhead, _⟩
    have hm₀ : m₀ = .uncapped :=
      (by simpa [p1bSixLevelBodyPattern] using congrArg List.head? hhead : StageType.uncapped = m₀).symm
    subst hm₀; exact ⟨r₀, h₀, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **Uniform Open-Base Collar Avoidance on Any Twisted Stage-6 Outlet**:
For ANY `TW : P1BStep2TwistedSixLevel D H5 ER m` and terminal outlet `t : TW.T6_tw.tower.Terminal`,
there exist uniform `q ∈ (0, 1/2)` and `s > 0` such that on the open inner half-collar
`{1 - q < ‖z‖ < 1 ∧ ‖w‖ < s}`, the twisted outlet chart `TW.T6_tw.Φ ((terminalBoundary t).chart (z, w))`
NEVER meets `ER.extra.T6.baseCarrier` (avoiding Stage-6 surface, paired `.first` cap, higher/lower
stages, `L`, and `range collarMap`)! -/
theorem p1bStep2B_twistedOutlet_openBase_disj_baseCarrier
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} {ER : P1BDirectRerootedSixLevelRim D H5 k}
    {m : ER.extra.B_tower.Terminal → ScaledDisk → ℤ}
    (TW : P1BStep2TwistedSixLevel D H5 ER m)
    (t : TW.T6_tw.tower.Terminal) :
    ∃ (q s : ℝ), 0 < q ∧ q < 1 / 2 ∧ 0 < s ∧
      ∀ (z w : ℂ), 1 - q < ‖z‖ → ‖z‖ < 1 → ‖w‖ < s →
        TW.T6_tw.Φ ((TW.T6_tw.tower.terminalBoundary t).chart (z, w)) ∉ ER.extra.T6.baseCarrier := by
  classical
  let E := ER.extra
  let T := E.T6
  let t₀ : T.tower.Terminal := p1bStep2_castTerminal TW.tower_eq t
  let sp := p1bStep2_terminalStage6Site E t₀
  let s₆ := sp.1
  let p₆ := sp.2
  let st := E.stage6 s₆
  let C := st.surface.sites
  let oc := C.outletChart p₆.1 .second 1
  let sg := swarmNormalGauge (TW.h s₆) (TW.hh s₆)
  have hbc_eq : TW.T6_tw.tower.terminalBoundary t = st.surface.outgoingBoundary (p₆, .second) :=
    (p1bStep2_castTerminal_boundary TW.tower_eq t).symm.trans
      (p1bStep2_terminalBoundary_eq_stage6_outgoing E t₀)
  have hGerm : (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
      (T.Φ ∘ st.surface.chart ∘ sg ∘ oc) := by
    rw [hbc_eq]; exact TW.outlet_germ s₆ p₆
  -- Step 1: Decompose `T.tower.support ∪ T.L` into `st.surface.image`, `(st.cap p₆).image`, and compact `K_far`.
  let ch : E.B_tower.Terminal → Tower := fun s =>
    Tower.attach (E.stage6 s) (fun o => Tower.terminal ((E.stage6 s).outletCircle o))
  have hAdm_ext : (E.B_tower.extend ch).Admissible := by rw [← E.tower_eq]; exact T.admissible
  have hSupp_eq : T.tower.support =
      p1bStep2B_nonTermSupport E.B_tower ∪ ⋃ s : E.B_tower.Terminal, (E.stage6 s).support := by
    rw [E.tower_eq, p1bStep2B_extend_support_eq]
    congr 1; ext x; simp [p1bStep2B_stage6_leaf_support_eq]
  have hSt_sub (s : E.B_tower.Terminal) : (E.stage6 s).support ⊆ T.tower.support := by
    rw [hSupp_eq]; exact (subset_iUnion (fun s' => (E.stage6 s').support) s).trans subset_union_right
  have : Finite {j : E.B_tower.Terminal // j ≠ s₆} := Subtype.finite
  let K_other_caps : Set complexTwoSpace := ⋃ q ∈ (C.sites \ {p₆.1}), (st.cap q).image
  have hKoc_cpt : IsCompact K_other_caps :=
    (C.finite.subset sdiff_subset).isCompact_biUnion fun q _ => (st.cap q).isCompact_image
  let K_far : Set complexTwoSpace :=
    T.L ∪ p1bStep2B_nonTermSupport E.B_tower ∪
      (⋃ s' : {j : E.B_tower.Terminal // j ≠ s₆}, (E.stage6 s'.1).support) ∪ K_other_caps
  have hKfar_cpt : IsCompact K_far :=
    ((T.compactL.union (p1bStep2B_nonTermSupport_isCompact E.B_tower)).union
      (isCompact_iUnion fun s' => (E.stage6 s'.1).compact_support)).union hKoc_cpt
  have hSec_sub_int : (st.surface.outgoingBoundary (p₆, .second)).support ⊆ st.interiorSupport :=
    st.direct (p₆, .second)
  have hSec_disj_Kfar : Disjoint (st.surface.outgoingBoundary (p₆, .second)).support K_far := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_
    · exact (E.hL_disj_stage6 s₆).symm.mono_left hSec_sub_int
    · have hd := p1bStep2B_extend_disj_nonTerm E.B_tower ch hAdm_ext s₆
      rw [p1bStep2B_stage6_leaf_interiorSupport_eq] at hd
      exact hd.symm.mono_left hSec_sub_int
    · refine disjoint_iUnion_right.mpr fun ⟨s', hne⟩ => ?_
      have hd := p1bStep2B_extend_disj_other E.B_tower ch hAdm_ext hne
      rw [p1bStep2B_stage6_leaf_support_eq, p1bStep2B_stage6_leaf_interiorSupport_eq] at hd
      exact hd.symm.mono_left hSec_sub_int
    · rw [Set.disjoint_left]
      intro x hx hcap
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
  -- Step 2: `T.Φ '' (st.surface.outgoingBoundary (p₆, .second)).support` avoids `range T.collar.collarMap`.
  have hSec_disj_collar : Disjoint (T.Φ '' (st.surface.outgoingBoundary (p₆, .second)).support)
      (range T.collar.collarMap) := by
    obtain ⟨r₁, h₁, hT_att⟩ := p1bStep2B_sixLevel_root_attach E
    obtain ⟨i, hi_sub⟩ := p1bStep2B_stage6_sub_child_of_attach E.B_levels E.stage6
      (E.tower_eq.symm.trans hT_att) s₆
    exact (ER.collar_L_disj_higher r₁ h₁ hT_att i).symm.mono
      (image_mono ((hSec_sub_int.trans st.nostrict).trans hi_sub)) subset_union_left
  -- Step 3: Tubular neighborhood `O` of `C.zeroSection` inside `T.W` avoiding `K_far`.
  obtain ⟨O, hOo, hZero_O, hO_diffeo⟩ := st.surface.diffeoOn.extends_to_open C.isCompact_zeroSection
  have hSurf_W : st.surface.image ⊆ T.W := (st.body.trans (hSt_sub s₆)).trans (subset_union_left.trans T.base_sub)
  let O_W : Set (C.ambientSurface × ℂ) := O ∩ st.surface.chart ⁻¹' T.W
  have hOW_o : IsOpen O_W := hO_diffeo.cont.isOpen_inter_preimage hOo T.openW
  -- Step 4: Analyze `(st.cap p₆).image` near `attachingCircle` using `surface_of_no_sites`!
  let cap := st.cap p₆.1
  have hCap_no := surface_of_no_sites (st.capsHaveNoSites rfl p₆.1 p₆.2)
  have hCap_img_eq : cap.image = cap.attachingBoundary.chart '' zeroSlice closedUnitDisk := by
    rw [FramedSurface.image_eq, HandleSites.zeroSection, hCap_no.2.2]
    ext y; constructor
    · rintro ⟨⟨_, w⟩, ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩
    · rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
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
  obtain ⟨q_cap, s_cap, hqcap_pos, hqcap_lt, hscap_pos, _, hCap_box⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST hCap_near
  -- Compact inner cap `K_cap_in := cap.attachingBoundary.chart '' zeroSlice (closedBall 0 (1 - q_cap / 2))` avoids `st.surface.image`!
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
    rw [Set.disjoint_left]
    rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ hx_surf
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
  -- Step 5: Build the pointwise neighborhood property on `attachingCircle` (`u : unitCircle`)!
  have hCol_cpt : IsCompact (range T.collar.collarMap) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hAnn : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnn
    exact isCompact_range T.collar.isEmbedding.continuous
  obtain ⟨U_germ, hUg_o, hAtt_Ug, hUg_eq⟩ := mem_nhdsSet_iff_exists.mp hGerm
  obtain ⟨H_oc, hHoc_o, hAtt_Hoc, hHoc_d⟩ :=
    (C.outletChart_diffeoOn .second p₆.2 (fun _ => SmoothAt.const _ _)).extends_to_open isCompact_attachingCircle
  have hSg_cont : Continuous sg := sg.continuous
  let W_bad : Set complexTwoSpace := K_far ∪ K_cap_in
  have hWbad_cpt : IsCompact W_bad := hKfar_cpt.union hKcap_in_cpt
  have hPointwise : (fun q : complexTwoSpace =>
      ‖q.1‖ < 1 → TW.T6_tw.Φ ((TW.T6_tw.tower.terminalBoundary t).chart q) ∉ T.baseCarrier) =ᶠ[𝓝ˢ attachingCircle]
      (fun _ => True) := by
    rw [Filter.EventuallyEq, eventually_nhdsSet_iff_forall]
    rintro _ ⟨u, rfl⟩
    have hoc_at : oc (circleInPlane u) = (C.generatingCircle p₆.1 .second u, 0) :=
      C.outletChart_on_circle .second p₆.1 1 u
    have hsg_at : sg (oc (circleInPlane u)) = (C.generatingCircle p₆.1 .second u, 0) := by
      rw [hoc_at]; exact swarmNormalGauge_zero (TW.h s₆) (TW.hh s₆) _
    have hsurf_at : st.surface.chart (sg (oc (circleInPlane u))) =
        st.surface.parametrization (C.generatingCircle p₆.1 .second u) := by
      rw [hsg_at]; rfl
    have hmem_sec : st.surface.parametrization (C.generatingCircle p₆.1 .second u) ∈
        (st.surface.outgoingBoundary (p₆, .second)).support := by
      rw [FramedCircle.image_eq_range_circle, st.surface.circle_outgoingBoundary]; exact ⟨u, rfl⟩
    have hnot_bad : st.surface.chart (sg (oc (circleInPlane u))) ∉ W_bad := by
      rw [hsurf_at]; rintro (hf | hc)
      · exact disjoint_left.mp hSec_disj_Kfar hmem_sec hf
      · exact disjoint_left.mp hKcap_in_disj hc (st.surface.outgoingBoundary_subset_interior _ hmem_sec).1
    have hnot_col : T.Φ (st.surface.chart (sg (oc (circleInPlane u)))) ∉ range T.collar.collarMap := by
      rw [hsurf_at]; exact disjoint_left.mp hSec_disj_collar (mem_image_of_mem _ hmem_sec)
    -- Open neighborhood of `circleInPlane u` landing in `U_germ`, `sg ∘ oc ∈ O_W`, avoiding `W_bad` & `range collarMap`:
    have hIn_OW : sg (oc (circleInPlane u)) ∈ O_W := by
      rw [hsg_at]
      have hz : (C.generatingCircle p₆.1 .second u, (0 : ℂ)) ∈ C.zeroSection :=
        ⟨(C.axisCircles_subset_interior (C.generatingCircle_axisCircles p₆.2 .second u)).1, rfl⟩
      exact ⟨hZero_O hz, hSurf_W (st.surface.image_eq ▸ mem_image_of_mem _ hz)⟩
    have hCont_sgoc : ContinuousOn (sg ∘ oc) H_oc := hSg_cont.comp_continuousOn hHoc_d.cont
    let U₁ := H_oc ∩ (sg ∘ oc) ⁻¹' O_W
    have hU₁_o : IsOpen U₁ := hCont_sgoc.isOpen_inter_preimage hHoc_o hOW_o
    have hu_U₁ : circleInPlane u ∈ U₁ := ⟨hAtt_Hoc (circleInPlane_attachingCircle u), hIn_OW⟩
    have hCont_j : ContinuousOn (st.surface.chart ∘ sg ∘ oc) U₁ :=
      (hO_diffeo.cont.mono inter_subset_left).comp (hCont_sgoc.mono inter_subset_left) (fun _ hz => hz.2)
    have hCont_Φ : ContinuousOn (T.Φ ∘ st.surface.chart ∘ sg ∘ oc) U₁ :=
      T.smooth.continuousOn.comp hCont_j (fun _ hz => hz.2.2)
    have hNh_U₁ : U₁ ∈ 𝓝 (circleInPlane u) := hU₁_o.mem_nhds hu_U₁
    have hNh_bad : U₁ ∩ (st.surface.chart ∘ sg ∘ oc) ⁻¹' W_badᶜ ∈ 𝓝 (circleInPlane u) :=
      (hCont_j.isOpen_inter_preimage hU₁_o hWbad_cpt.isClosed.isOpen_compl).mem_nhds ⟨hu_U₁, hnot_bad⟩
    have hNh_col : U₁ ∩ (T.Φ ∘ st.surface.chart ∘ sg ∘ oc) ⁻¹' (range T.collar.collarMap)ᶜ ∈ 𝓝 (circleInPlane u) :=
      (hCont_Φ.isOpen_inter_preimage hU₁_o hCol_cpt.isClosed.isOpen_compl).mem_nhds ⟨hu_U₁, hnot_col⟩
    have hNh_ug : U_germ ∈ 𝓝 (circleInPlane u) := hUg_o.mem_nhds (hAtt_Ug (circleInPlane_attachingCircle u))
    by_cases hu1 : u = 1
    · -- Case `u = 1`: `(TW.h s₆ (generatingCircle p₆ .second 1)).val = 1`, so `Re > 0` on a neighborhood!
      subst hu1
      have hval1 : TW.h s₆ (C.generatingCircle p₆.1 .second 1) = 1 := by
        have hg := congrFun (TW.h_gen s₆ p₆.1 p₆.2) 1
        change TW.h s₆ (C.generatingCircle p₆.1 .second 1) = l4BodyPush_localizedCirclePow (m s₆ p₆.1) 1 at hg
        rw [hg, ← circleParam_zero]
        exact l4BodyPush_localizedCirclePow_eq_one_of_le le_rfl (by norm_num)
      have hRe_pos_at : 0 < ((TW.h s₆ (oc (circleInPlane 1)).1).val).re := by
        rw [hoc_at, hval1]; simp
      have hCont_hre : ContinuousOn (fun q : complexTwoSpace => ((TW.h s₆ (oc q).1).val).re) H_oc :=
        Complex.continuous_re.comp_continuousOn
          (continuous_subtype_val.comp_continuousOn
            ((TW.hh s₆).comp_continuousOn (continuous_fst.comp_continuousOn hHoc_d.cont)))
      have hNh_re : H_oc ∩ (fun q => ((TW.h s₆ (oc q).1).val).re) ⁻¹' Ioi 0 ∈ 𝓝 (circleInPlane 1) :=
        (hCont_hre.isOpen_inter_preimage hHoc_o isOpen_Ioi).mem_nhds
          ⟨hAtt_Hoc (circleInPlane_attachingCircle 1), hRe_pos_at⟩
      filter_upwards [hNh_U₁, hNh_bad, hNh_col, hNh_ug, hNh_re] with q hqU1 hqBad hqCol hqUg hqRe
      refine propext ⟨fun _ => trivial, fun _ hq_lt1 hmem => ?_⟩
      rw [hUg_eq hqUg] at hmem
      rcases hmem with ⟨y, hy_base, hy_eq⟩ | hcol
      · have hy_eq' : y = st.surface.chart (sg (oc q)) :=
          T.injective (T.base_sub hy_base) hqU1.2.2 hy_eq
        subst hy_eq'
        have hnot_Kfar : st.surface.chart (sg (oc q)) ∉ K_far := fun h => hqBad.2 (Or.inl h)
        have hnot_Kcapin : st.surface.chart (sg (oc q)) ∉ K_cap_in := fun h => hqBad.2 (Or.inr h)
        -- Must lie in `st.surface.image ∪ cap.image`:
        have hin_st_or_cap : st.surface.chart (sg (oc q)) ∈ st.surface.image ∨
            st.surface.chart (sg (oc q)) ∈ cap.image := by
          rcases hy_base with hTsupp | hL
          · rw [hSupp_eq] at hTsupp
            rcases hTsupp with hNT | hU
            · exact (hnot_Kfar (Or.inl (Or.inl (Or.inr hNT)))).elim
            · obtain ⟨s', hs'⟩ := mem_iUnion.mp hU
              by_cases he : s' = s₆
              · subst he
                rw [st.support_eq_caps_union rfl] at hs'
                rcases hs' with hsf | hc
                · exact Or.inl hsf
                · obtain ⟨q', hq'C, hq'm⟩ := mem_iUnion₂.mp hc
                  by_cases hqq : q' = p₆.1
                  · exact Or.inr (hqq ▸ hq'm)
                  · exact (hnot_Kfar (Or.inr (mem_iUnion₂.mpr ⟨q', ⟨hq'C, hqq⟩, hq'm⟩))).elim
              · exact (hnot_Kfar (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨s', he⟩, hs'⟩)))).elim
          · exact (hnot_Kfar (Or.inl (Or.inl (Or.inl hL)))).elim
        -- In EITHER case, `(sg (oc q)).2 = (R : ℂ)` for some `R ≥ 0`!
        have hNorm_nonneg : ∃ R : ℝ, 0 ≤ R ∧ (sg (oc q)).2 = (R : ℂ) := by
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
            obtain ⟨hEq_cap, hMem_OW⟩ := (hCap_box (z_c, 0) (by linarith) (by linarith) (by simpa using hscap_pos)).mpr trivial
            rw [hEq_cap] at hzc_eq
            have hEq_p := hO_diffeo.injOn hMem_OW.1 hqU1.2.1 hzc_eq
            have hsnd := congrArg Prod.snd hEq_p
            rw [C.outletChart_base .first p₆.1 _ z_c] at hsnd
            exact ⟨1 - ‖z_c‖, sub_nonneg.mpr hzc_le1, hsnd.symm⟩
        obtain ⟨R, hR0, hR_eq⟩ := hNorm_nonneg
        -- Algebraic miracle: `ζ * toComplex (-(1 - ‖q.1‖)) q.2.im = (R : ℂ)` with `ζ.re > 0` contradicts `1 - ‖q.1‖ > 0`!
        let ζ : ℂ := (TW.h s₆ (oc q).1).val
        have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp (TW.h s₆ (oc q).1).2
        have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; norm_num)
        have hζ_re_pos : 0 < ζ.re := hqRe.2
        have hProd : ζ * (oc q).2 = (R : ℂ) := hR_eq
        have hOc_snd : (oc q).2 = toComplex (-(1 - ‖q.1‖)) q.2.im := by
          simp [oc, HandleSites.outletChart, TorusFactor.outletCoordinates, TorusFactor.signedDistance]
        have hInv_mul : (oc q).2 = ζ⁻¹ * (R : ℂ) := by
          rw [← hProd, ← mul_assoc, inv_mul_cancel₀ hζ_ne, one_mul]
        have hRe_eq : -(1 - ‖q.1‖) = R * (ζ⁻¹).re := by
          have := congrArg Complex.re hInv_mul
          rw [hOc_snd, toComplex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm] at this
          exact this
        have hInv_re : (ζ⁻¹).re = ζ.re := by
          rw [Complex.inv_re, Complex.normSq_eq_norm_sq, hζ_norm, one_pow, div_one]
        rw [hInv_re] at hRe_eq
        have hneg : -(1 - ‖q.1‖) < 0 := by linarith
        have hnonneg : 0 ≤ R * ζ.re := mul_nonneg hR0 hζ_re_pos.le
        linarith
      · exact hqCol.2 hcol
    · -- Case `u ≠ 1`: `st.surface.chart (generatingCircle p₆ .second u, 0) ∉ cap.image`!
      have hnot_cap : st.surface.chart (sg (oc (circleInPlane u))) ∉ cap.image := by
        rw [hsurf_at]
        intro hmem
        have hxs : st.surface.parametrization (C.generatingCircle p₆.1 .second u) ∈ st.surface.image :=
          (st.surface.outgoingBoundary_subset_interior (p₆, .second) hmem_sec).1
        have hxb : st.surface.parametrization (C.generatingCircle p₆.1 .second u) ∈ cap.attachingBoundary.support := by
          rw [← st.contact rfl p₆.2]; exact ⟨hxs, hmem⟩
        rw [(st.boundaryMatches rfl p₆).framedCircle_image_eq,
          FramedCircle.image_eq_range_circle, st.surface.circle_outgoingBoundary] at hxb
        obtain ⟨v, hv⟩ := hxb
        have hg_eq : C.generatingCircle p₆.1 .first v = C.generatingCircle p₆.1 .second u :=
          st.surface.embeddingOn_parametrization.injOn
            (C.axisCircles_subset_interior (C.generatingCircle_axisCircles p₆.2 .first v)).1
            (C.axisCircles_subset_interior (C.generatingCircle_axisCircles p₆.2 .second u)).1 hv
        have ht_eq := (C.torusInclusion_eq p₆.2 p₆.2
          (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first v)))
          (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second u))) hg_eq).2
        exact hu1 (TorusFactor.coordinateCircle_intersection (by decide) ht_eq).2
      have hNh_cap : U₁ ∩ (st.surface.chart ∘ sg ∘ oc) ⁻¹' cap.imageᶜ ∈ 𝓝 (circleInPlane u) :=
        (hCont_j.isOpen_inter_preimage hU₁_o cap.isCompact_image.isClosed.isOpen_compl).mem_nhds ⟨hu_U₁, hnot_cap⟩
      filter_upwards [hNh_U₁, hNh_bad, hNh_col, hNh_ug, hNh_cap] with q hqU1 hqBad hqCol hqUg hqCap
      refine propext ⟨fun _ => trivial, fun _ hq_lt1 hmem => ?_⟩
      rw [hUg_eq hqUg] at hmem
      rcases hmem with ⟨y, hy_base, hy_eq⟩ | hcol
      · have hy_eq' : y = st.surface.chart (sg (oc q)) :=
          T.injective (T.base_sub hy_base) hqU1.2.2 hy_eq
        subst hy_eq'
        have hnot_Kfar : st.surface.chart (sg (oc q)) ∉ K_far := fun h => hqBad.2 (Or.inl h)
        have hin_st : st.surface.chart (sg (oc q)) ∈ st.surface.image := by
          rcases hy_base with hTsupp | hL
          · rw [hSupp_eq] at hTsupp
            rcases hTsupp with hNT | hU
            · exact (hnot_Kfar (Or.inl (Or.inl (Or.inr hNT)))).elim
            · obtain ⟨s', hs'⟩ := mem_iUnion.mp hU
              by_cases he : s' = s₆
              · subst he
                rw [st.support_eq_caps_union rfl] at hs'
                rcases hs' with hsf | hc
                · exact hsf
                · obtain ⟨q', hq'C, hq'm⟩ := mem_iUnion₂.mp hc
                  by_cases hqq : q' = p₆.1
                  · exact (hqCap.2 (hqq ▸ hq'm)).elim
                  · exact (hnot_Kfar (Or.inr (mem_iUnion₂.mpr ⟨q', ⟨hq'C, hqq⟩, hq'm⟩))).elim
              · exact (hnot_Kfar (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨s', he⟩, hs'⟩)))).elim
          · exact (hnot_Kfar (Or.inl (Or.inl (Or.inl hL)))).elim
        rw [st.surface.image_eq] at hin_st
        obtain ⟨p₀, hp₀, hp₀_eq⟩ := hin_st
        have hEq_p := hO_diffeo.injOn (hZero_O hp₀) hqU1.2.1 hp₀_eq
        have hzero : (sg (oc q)).2 = 0 := (congrArg Prod.snd hEq_p).symm.trans hp₀.2
        have hnorm0 : ‖(oc q).2‖ = 0 := by
          rw [← swarmNormalGauge_norm (TW.h s₆) (TW.hh s₆) (oc q), hzero, norm_zero]
        have hoc0 : (oc q).2 = 0 := norm_eq_zero.mp hnorm0
        have hre0 := congrArg Complex.re hoc0
        simp [oc, HandleSites.outletChart, TorusFactor.outletCoordinates, TorusFactor.signedDistance] at hre0
        linarith
      · exact hqCol.2 hcol
  obtain ⟨q, s, hq_pos, hq_lt, hs_pos, _, hBox⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST hPointwise
  exact ⟨q, s, hq_pos, by linarith, hs_pos, fun z w hlo hlt1 hw =>
    ((hBox (z, w) hlo (by linarith) hw).mpr trivial) hlt1⟩

/-- Precompose a `SwarmLevel4OutletDisk` with `normalSquashMap_ST R_w` (`0 < R_w ≤ 1`) on normal
fibers: preserves `discCoreMap4D`, `collar` germ (`=ᶠ[𝓝ˢ attachingCircle]`), `balanced`, `dp_open`,
`transverse`, `no_triple`, and `range framing ⊆ range F.disc.disc.framing`, while forcing EVERY
normal fiber parameter in `StandardHandle` into `‖v'‖ < R_w`! -/
theorem p1bStep2B_outletDisk_squashNormal
    {K_obs : Set M} {g : FramedCircle} {ψ : complexTwoSpace → M}
    {D_o : ambientSelfMap} {U_mod : Set complexTwoSpace}
    (F : SwarmLevel4OutletDisk P.orient K_obs g ψ D_o U_mod)
    {R_w : ℝ} (hRw0 : 0 < R_w) (hRw1 : R_w ≤ 1) :
    ∃ F' : SwarmLevel4OutletDisk P.orient K_obs g ψ D_o U_mod,
      (∀ z : Euc4, F'.disc.disc.extMap z =
        F.disc.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
          complexToEuc2CLE_A8 (normalSquashMap_ST R_w (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).2))))) ∧
      (∀ u : Euc2, discCoreMap4D F'.disc.disc u = discCoreMap4D F.disc.disc u) ∧
      range F'.disc.disc.framing ⊆ range F.disc.disc.framing := by
  let sq : Euc2 → Euc2 := fun v => complexToEuc2CLE_A8 (normalSquashMap_ST R_w (complexToEuc2CLE_A8.symm v))
  have hsq_cd : ContDiff ℝ ∞ sq :=
    complexToEuc2CLE_A8.contDiff.comp ((normalSquashMap_ST_contDiff hRw0).comp complexToEuc2CLE_A8.symm.contDiff)
  have hsq_zero : sq 0 = 0 := by
    dsimp only [sq]
    rw [map_zero, normalSquashMap_ST_eq_id hRw0 (by rw [norm_zero]; linarith), map_zero]
  have hsq_id (v : Euc2) (hv : ‖v‖ ≤ R_w / 2) : sq v = v := by
    dsimp only [sq]
    rw [normalSquashMap_ST_eq_id hRw0 (by rw [complexToEuc2CLE_A8_symm_norm]; exact hv),
      complexToEuc2CLE_A8.apply_symm_apply]
  have hsq_norm_le (v : Euc2) (hv : ‖v‖ ≤ 1) : ‖sq v‖ ≤ 1 := by
    dsimp only [sq]
    rw [complexToEuc2CLE_A8_norm, normalSquashMap_ST_norm hRw0 hRw1, complexToEuc2CLE_A8_symm_norm]
    exact (normalSquash_ST_lt_of_le_one hRw0 hRw1 hv).le.trans hRw1
  have hsq_inj : Injective sq :=
    complexToEuc2CLE_A8.injective.comp ((normalSquashMap_ST_injective hRw0 hRw1).comp complexToEuc2CLE_A8.symm.injective)
  have hsq_bij (v : Euc2) : Function.Bijective (fderiv ℝ sq v) := by
    have h1 := ((normalSquashMap_ST_contDiff hRw0).differentiable (by simp) (complexToEuc2CLE_A8.symm v)).hasFDerivAt
    have h2 := (complexToEuc2CLE_A8.hasFDerivAt.comp _ h1).comp v complexToEuc2CLE_A8.symm.hasFDerivAt
    change Function.Bijective (fderiv ℝ ((⇑complexToEuc2CLE_A8 ∘ normalSquashMap_ST R_w) ∘ ⇑complexToEuc2CLE_A8.symm) v)
    rw [h2.fderiv]
    exact complexToEuc2CLE_A8.bijective.comp ((normalSquashMap_ST_bijective_fderiv hRw0 hRw1 _).comp
      complexToEuc2CLE_A8.symm.bijective)
  let G : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, sq (euc4ToEuc2Prod z).2)
  have hG_cd : ContDiff ℝ ∞ G :=
    contDiff_euc2ProdToEuc4.comp (euc4FstCLM.contDiff.prodMk (hsq_cd.comp euc4SndCLM.contDiff))
  have hG_bij (z : Euc4) : Function.Bijective (fderiv ℝ G z) := by
    have hL : HasFDerivAt G (euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((fderiv ℝ sq (euc4ToEuc2Prod z).2).comp euc4SndCLM))) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z
        (euc4FstCLM.hasFDerivAt.prodMk (((hsq_cd.differentiable (by simp) _).hasFDerivAt).comp z euc4SndCLM.hasFDerivAt))
    rw [hL.fderiv]
    have hbi := hsq_bij (euc4ToEuc2Prod z).2
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · have h1 : ((euc4ToEuc2Prod a).1, fderiv ℝ sq (euc4ToEuc2Prod z).2 (euc4ToEuc2Prod a).2) =
          ((euc4ToEuc2Prod b).1, fderiv ℝ sq (euc4ToEuc2Prod z).2 (euc4ToEuc2Prod b).2) := by
        have h0 := congrArg euc4ToEuc2Prod hab
        change euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod a).1,
          fderiv ℝ sq (euc4ToEuc2Prod z).2 (euc4ToEuc2Prod a).2)) =
          euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod b).1,
          fderiv ℝ sq (euc4ToEuc2Prod z).2 (euc4ToEuc2Prod b).2)) at h0
        rwa [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h0
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod a, ← euc2ProdToEuc4_euc4ToEuc2Prod b]
      exact congrArg euc2ProdToEuc4 (Prod.ext (Prod.mk.inj h1).1 (hbi.1 (Prod.mk.inj h1).2))
    · obtain ⟨v, hv⟩ := hbi.2 (euc4ToEuc2Prod y).2
      refine ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod y).1, v), ?_⟩
      change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod y).1, v))).1,
        fderiv ℝ sq (euc4ToEuc2Prod z).2 (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod y).1, v))).2) = y
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hv, euc2ProdToEuc4_euc4ToEuc2Prod]
  let mapH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨sq p.2.1, mem_closedBall_zero_iff.mpr (hsq_norm_le p.2.1 (mem_closedBall_zero_iff.mp p.2.2))⟩)
  have hG_H (p : StandardHandle) : G (handleToEuc4 p) = handleToEuc4 (mapH p) := by
    simp [G, handleToEuc4, mapH, euc4ToEuc2Prod_euc2ProdToEuc4]
  let E_sq : Euc4 → M := F.disc.disc.extMap ∘ G
  have hEsq_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_sq :=
    F.disc.disc.contMDiff_extMap.comp hG_cd.contMDiff
  have hEsq_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_sq (handleToEuc4 p)) ∘ E_sq) (handleToEuc4 p)) := by
    have hF_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (F.disc.disc.extMap (G (handleToEuc4 p))) ∘ F.disc.disc.extMap) (G (handleToEuc4 p)) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        F.disc.disc.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hF_at).differentiableAt (by simp)).hasFDerivAt.comp
      (handleToEuc4 p) (hG_cd.differentiable (by simp) _).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F.disc.disc.extMap (G (handleToEuc4 p))) ∘ F.disc.disc.extMap) ∘ G) (handleToEuc4 p))
    rw [hch.fderiv, hG_H]
    exact (F.disc.bij_fderiv (mapH p)).comp (hG_bij (handleToEuc4 p))
  have hEsq_sub : E_sq '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ range F.disc.disc.framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    exact ⟨mapH p, by change F.disc.disc.framing (mapH p) = F.disc.disc.extMap (G (handleToEuc4 p)); rw [← F.disc.disc.extMap_eq, hG_H]⟩
  have hMapH_bdy : ∀ p : attachingRegion, (mapH p.1) ∈ attachingRegion := fun p => p.2
  have hBdy_inj : Injective (fun p : attachingRegion => E_sq (handleToEuc4 p.1)) := fun p q hEq => by
    have h1 : F.b.map ⟨mapH p.1, hMapH_bdy p⟩ = F.b.map ⟨mapH q.1, hMapH_bdy q⟩ := by
      rw [← F.disc.disc.agrees_boundary, ← F.disc.disc.agrees_boundary,
        ← F.disc.disc.extMap_eq, ← F.disc.disc.extMap_eq, ← hG_H, ← hG_H]
      exact hEq
    have h2 := F.b.isEmbedding.injective h1
    have h3 : mapH p.1 = mapH q.1 := congrArg Subtype.val h2
    have hfst : p.1.1 = q.1.1 := by simpa [mapH] using congrArg Prod.fst h3
    have hsnd : p.1.2 = q.1.2 := Subtype.ext (hsq_inj (congrArg (fun x => x.2.1) h3))
    exact Subtype.ext (Prod.ext hfst hsnd)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let b' : FramedDiskBoundary M K_obs :=
    { map := fun p => E_sq (handleToEuc4 p.1)
      isEmbedding := ((hEsq_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hBdy_inj).isEmbedding
      disjoint_obstacle := (F.disc.disc.disjoint_K.mono_left hEsq_sub).mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let disc' : CInfFramedDisc b' :=
    cinfFramedDisc_of_global_smooth_l4 b' E_sq hEsq_cd (fun _ => rfl) (F.disc.disc.disjoint_K.mono_left hEsq_sub) hEsq_bij
  have hOpen_disj : Disjoint (disc'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b'.map) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have h1 : F.disc.disc.framing (mapH p) = F.b.map ⟨mapH q.1, hMapH_bdy q⟩ := by
      rw [← F.disc.disc.agrees_boundary, ← F.disc.disc.extMap_eq, ← F.disc.disc.extMap_eq, ← hG_H, ← hG_H]
      exact hq.symm
    exact disjoint_left.mp F.disc.open_disj_bdy ⟨mapH p, hp, rfl⟩ ⟨⟨mapH q.1, hMapH_bdy q⟩, h1.symm⟩
  let C' : SmoothCap4D b' := ⟨disc', hEsq_bij, hOpen_disj⟩
  have hCore_eq (u : Euc2) : discCoreMap4D C'.disc u = discCoreMap4D F.disc.disc u := by
    change F.disc.disc.extMap (G (euc2ProdToEuc4 (u, 0))) = F.disc.disc.extMap (euc2ProdToEuc4 (u, 0))
    simp [G, euc4ToEuc2Prod_euc2ProdToEuc4, hsq_zero]
  obtain ⟨hdp, htr, hnt, hSign⟩ :=
    l4Disk_preserve_dp_invariants_of_eqCore P.orient F.disc C' (fun u _ => hCore_eq u) F.dp_open F.transverse F.no_triple
  have hCollar' : ψ ∘ g.chart =ᶠ[𝓝ˢ attachingCircle] (C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) := by
    let U_w : Set complexTwoSpace := {z | ‖z.2‖ < R_w / 2}
    have hUw_o : IsOpen U_w := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
    have hAtt_Uw : attachingCircle ⊆ U_w := fun z hz => by
      change ‖z.2‖ < R_w / 2; rw [(attachingCircle_iff.mp hz).2, norm_zero]; positivity
    refine F.collar.trans (Filter.eventually_of_mem (hUw_o.mem_nhdsSet.mpr hAtt_Uw) fun z hz => ?_)
    change F.disc.disc.extMap (complexTwoToEuc4CLE_A8 z) = F.disc.disc.extMap (G (complexTwoToEuc4CLE_A8 z))
    congr 1; dsimp only [G]
    rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4,
      hsq_id _ (by rw [complexToEuc2CLE_A8_norm]; exact hz.le)]
  exact ⟨⟨b', C', hdp, htr, hnt, hSign.trans F.balanced, hCollar',
      F.D_diffeo, F.D_germ, F.model_open, F.model_disk⟩,
    fun _ => rfl, hCore_eq,
    fun _ ⟨p, hp⟩ => by subst hp; exact hEsq_sub ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, rfl⟩⟩

/-- **Directly closes `P1BDirectV2Step2B_Sub4_OutletDiskAndProperThin`** (`Sub2Reduction4D`):
Combines `l4Disk_outletDisk_of_balanced_angleLift`, `p1bStep2B_twistedOutlet_openBase_disj_baseCarrier`,
`p1bStep2B_outletDisk_squashNormal`, and `SmoothCap4D.thinNormal` to emit a literal
`SwarmLevel4OutletDisk` with `cap7_open_disj_base`, `cap7_foreign_base`, `cap7_disj_obs`, and
`cap7_small` (`p1bEps1 ε`)! -/
theorem p1bStep2B_sub4_outletDiskAndProperThin : P1BDirectV2Step2B_Sub4_OutletDiskAndProperThin := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 R6 k m TW t NWC
  -- Step 1: Collar-blend `NWC.C` into a literal `SwarmLevel4OutletDisk` `F₀` inside `NWC.Ω_star`:
  obtain ⟨F₀, hF₀_core, hF₀_Ω⟩ :=
    l4Disk_outletDisk_of_balanced_angleLift P.orient NWC.C
      (TW.T6_tw.tower.terminalBoundary t) TW.T6_tw.Φ (TW.T6_tw.D_o t) (TW.T6_tw.U_mod t)
      (TW.T6_tw.D_diffeo t) (TW.T6_tw.D_germ t) (TW.T6_tw.model_open t) (TW.T6_tw.model_disk t)
      NWC.generic.dp_open NWC.generic.transverse NWC.generic.no_triple NWC.balanced
      NWC.hUcol_o NWC.hVcol_o NWC.hd_pos NWC.hd_lt1 NWC.hR_gt1 NWC.hεcol
      NWC.hAnn_sub_U NWC.hΦcol_cd NWC.hΦcol_bij NWC.hΦcol_maps NWC.hΦinv_cd NWC.hΦ_left NWC.hΦ_right
      NWC.collar_match NWC.θ NWC.A_det_pos NWC.θ_cd NWC.θ_cos NWC.θ_sin
      NWC.Ω_open NWC.Ω_disj_obs NWC.core_sub_Ω
  -- Step 2: Uniform open-base avoidance radius `(q_b, s_b)` + collar germ box `(q_g, s_g)`:
  obtain ⟨q_b, s_b, hqb0, hqb_lt, hsb0, hBase_box⟩ :=
    p1bStep2B_twistedOutlet_openBase_disj_baseCarrier TW t
  have hGerm_near : (fun z : complexTwoSpace =>
      (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart) z =
        (F₀.disc.disc.extMap ∘ complexTwoToEuc4CLE_A8) z) =ᶠ[𝓝ˢ attachingCircle] (fun _ => True) := by
    filter_upwards [F₀.collar] with z hz; exact propext ⟨fun _ => trivial, fun _ => hz⟩
  obtain ⟨q_g, s_g, hqg0, hqg_lt, hsg0, _, hGerm_box⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST hGerm_near
  -- Step 3: Squash normal fibers into `R_w := min 1 (min s_b s_g)` so outer open collar avoids `baseCarrier`!
  let R_w : ℝ := min 1 (min s_b s_g)
  have hRw0 : 0 < R_w := lt_min zero_lt_one (lt_min hsb0 hsg0)
  have hRw1 : R_w ≤ 1 := min_le_left _ _
  obtain ⟨F₁, hF₁_ext, hF₁_core, hF₁_sub⟩ := p1bStep2B_outletDisk_squashNormal F₀ hRw0 hRw1
  have hF₁_Ω : range F₁.disc.disc.framing ⊆ NWC.Ω_star := hF₁_sub.trans hF₀_Ω
  -- Step 4: Proper normal thinning into `V_clean := NWC.Ω_star \ (R6 k).extra.T6.baseCarrier`!
  let V_clean : Set M := NWC.Ω_star \ (R6 k).extra.T6.baseCarrier
  have hVclean_o : IsOpen V_clean := NWC.Ω_open.sdiff (R6 k).extra.T6.isCompact_baseCarrier.isClosed
  let r_col : ℝ := max (1 / 2) (1 - min q_b q_g / 2)
  have hrcol_pos : 0 < r_col := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hrcol_lt1 : r_col < 1 := max_lt (by norm_num) (by linarith [lt_min hqb0 hqg0])
  have hCore_V : ∀ u : ClosedD2, (u : Euc2) ∈ OpenD2 → F₁.disc.disc.core u ∈ V_clean := fun u hu => by
    have hcore_eq : F₁.disc.disc.core u = discCoreMap4D NWC.C.disc u.1 := by
      rw [← discCoreMap4D_eq_core F₁.disc.disc u, hF₁_core u.1, hF₀_core u.1 u.2]
    refine ⟨hF₁_Ω ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩, ?_⟩
    rw [hcore_eq, ← TW.baseCarrier_eq]
    exact NWC.open_core_disj_own u.1 (mem_ball_zero_iff.mp hu)
  have hCollar_V : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ → (p.1 : Euc2) ∈ OpenD2 →
      F₁.disc.disc.framing p ∈ V_clean := fun p hp_ge hp_open => by
    refine ⟨hF₁_Ω (mem_range_self p), ?_⟩
    let z_c : ℂ := complexToEuc2CLE_A8.symm p.1.1
    let w_c : ℂ := normalSquashMap_ST R_w (complexToEuc2CLE_A8.symm p.2.1)
    have hzc_norm : ‖z_c‖ = ‖(p.1 : Euc2)‖ := complexToEuc2CLE_A8_symm_norm p.1.1
    have hwc_lt : ‖w_c‖ < R_w := by
      rw [normalSquashMap_ST_norm hRw0 hRw1, complexToEuc2CLE_A8_symm_norm]
      exact normalSquash_ST_lt_of_le_one hRw0 hRw1 (mem_closedBall_zero_iff.mp p.2.2)
    have hzc_gt_b : 1 - q_b < ‖z_c‖ := by
      rw [hzc_norm]; linarith [le_max_right (1 / 2 : ℝ) (1 - min q_b q_g / 2), min_le_left q_b q_g, hqb0]
    have hzc_gt_g : 1 - q_g < ‖z_c‖ := by
      rw [hzc_norm]; linarith [le_max_right (1 / 2 : ℝ) (1 - min q_b q_g / 2), min_le_right q_b q_g, hqg0]
    have hzc_lt1 : ‖z_c‖ < 1 := by rw [hzc_norm]; exact mem_ball_zero_iff.mp hp_open
    have hEq_pt : F₁.disc.disc.framing p = TW.T6_tw.Φ ((TW.T6_tw.tower.terminalBoundary t).chart (z_c, w_c)) := by
      rw [← F₁.disc.disc.extMap_eq p, hF₁_ext (handleToEuc4 p)]
      have harg : euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1,
          complexToEuc2CLE_A8 (normalSquashMap_ST R_w (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (handleToEuc4 p)).2))) =
          complexTwoToEuc4CLE_A8 (z_c, w_c) := by
        simp [handleToEuc4, z_c, w_c, complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [harg]
      exact ((hGerm_box (z_c, w_c) hzc_gt_g (by linarith)
        (hwc_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).mpr trivial).symm
    rw [hEq_pt]
    exact hBase_box z_c w_c hzc_gt_b hzc_lt1
      (hwc_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  -- Build `F_thin` via `F₁.disc.thinNormal hρ0 hρ1 hrcol_pos hrcol_lt1` (same proof as `sep_thinProperIntoOpen` + `collar`!):
  let L_in : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) r_col ×ˢ {(0 : Euc2)})
  have hLin_cpt : IsCompact L_in :=
    ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hLin_V : L_in ⊆ F₁.disc.disc.extMap ⁻¹' V_clean := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst hv0
    have hnorm : ‖u‖ ≤ r_col := mem_closedBall_zero_iff.mp hu
    let a : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (hnorm.trans hrcol_lt1.le)⟩
    change F₁.disc.disc.extMap (handleToEuc4 (a, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ V_clean
    rw [F₁.disc.disc.extMap_eq]
    exact hCore_V a (mem_ball_zero_iff.mpr (hnorm.trans_lt hrcol_lt1))
  obtain ⟨η, hη0, hη_sub⟩ := hLin_cpt.exists_thickening_subset_open
    (hVclean_o.preimage F₁.disc.disc.contMDiff_extMap.continuous) hLin_V
  let ρ : ℝ := min 1 (η / 2)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (half_pos hη0)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  let C_thin := F₁.disc.thinNormal hρ0 hρ1 hrcol_pos hrcol_lt1
  have hCthin_core : ∀ u : Euc2, discCoreMap4D C_thin.disc u = discCoreMap4D F₁.disc.disc u := fun u => by
    change F₁.disc.disc.extMap (thinNormalMap4D ρ r_col (euc2ProdToEuc4 (u, 0))) = _
    rw [thinNormalMap4D_core]; rfl
  obtain ⟨hdp', htr', hnt', hSign'⟩ :=
    l4Disk_preserve_dp_invariants_of_eqCore P.orient F₁.disc C_thin (fun u _ => hCthin_core u)
      F₁.dp_open F₁.transverse F₁.no_triple
  have hCollar_thin : (TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
      (C_thin.disc.extMap ∘ complexTwoToEuc4CLE_A8) := by
    let U_out : Set complexTwoSpace := {z | (1 + r_col) / 2 < ‖z.1‖}
    have hUout_o : IsOpen U_out := isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
    have hAtt_Uout : attachingCircle ⊆ U_out := fun z hz => by
      change (1 + r_col) / 2 < ‖z.1‖; rw [(attachingCircle_iff.mp hz).1]; linarith
    refine F₁.collar.trans (Filter.eventually_of_mem (hUout_o.mem_nhdsSet.mpr hAtt_Uout) fun z hz => ?_)
    change F₁.disc.disc.extMap (complexTwoToEuc4CLE_A8 z) =
      F₁.disc.disc.extMap (thinNormalMap4D ρ r_col (complexTwoToEuc4CLE_A8 z))
    congr 1
    rw [thinNormalMap4D_eq_id_of_ge hrcol_lt1]
    rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm]
    exact hz.le
  let F_out : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      (TW.T6_tw.tower.terminalBoundary t) TW.T6_tw.Φ (TW.T6_tw.D_o t) (TW.T6_tw.U_mod t) :=
    ⟨F₁.b, C_thin, hdp', htr', hnt', hSign'.trans F₁.balanced, hCollar_thin,
      F₁.D_diffeo, F₁.D_germ, F₁.model_open, F₁.model_disk⟩
  have hFr_sub_Ω : range F_out.disc.disc.framing ⊆ NWC.Ω_star :=
    (F₁.disc.thinNormal_range_subset hρ0 hρ1 hrcol_pos hrcol_lt1).trans hF₁_Ω
  have hOpen_Vclean : F_out.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_clean := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hpr : ‖(p.1 : Euc2)‖ ≤ r_col
    · change (F₁.disc.thinNormal hρ0 hρ1 hrcol_pos hrcol_lt1).disc.framing p ∈ V_clean
      rw [F₁.disc.thinNormal_framing_of_le hρ0 hρ1 hrcol_pos hrcol_lt1 p hpr]
      apply hη_sub
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
        ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hpr, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at h
      have hρle : ρ ≤ η / 2 := min_le_right _ _
      nlinarith only [h, hρle, hρ0, mem_closedBall_zero_iff.mp p.2.2, hη0]
    · let s : ℝ := thinNormalScale ρ r_col ‖(p.1 : Euc2)‖
      have hs0 : 0 ≤ s := hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      let q : StandardHandle := (p.1, ⟨s • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
      exact hCollar_V q (le_of_not_ge hpr) hp
  refine ⟨F_out, fun l => ?_, fun l hne => (NWC.Ω_disj_foreign l hne.symm).mono_left hFr_sub_Ω,
    NWC.Ω_disj_obs.mono_left hFr_sub_Ω, NWC.Ω_ctrl.mono hFr_sub_Ω⟩
  by_cases hlk : l = k
  · subst hlk; exact disjoint_left.mpr fun _ hx hb => (hOpen_Vclean hx).2 hb
  · exact (NWC.Ω_disj_foreign l hlk).mono_left (image_subset_range _ _ |>.trans hFr_sub_Ω)

end OutletProperThin


end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2B_twistedOutlet_openBase_disj_baseCarrier
#print axioms Poincare4DModern.Core.p1bStep2B_outletDisk_squashNormal
#print axioms Poincare4DModern.Core.p1bStep2B_sub4_outletDiskAndProperThin
