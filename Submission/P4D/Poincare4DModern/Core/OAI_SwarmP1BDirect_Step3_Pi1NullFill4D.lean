import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage6Graft4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4BodyPush_Stage3Gauge4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Seam_CrossIndexSep4D
import Submission.P4D.OAI.DifferentialTopology.Handles.AxisRetraction
import Submission.P4D.OAI.DifferentialTopology.Handles.Towers

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 6B: Intrinsic Tower `π₁`-Nullity & Stage-6 Gauge Framing

Provides the two intrinsic building blocks for constructing new `(-)`-side Level-7 outlet disks
WITHOUT ever touching `D.Q.dual` or `OG.one_connected_compl_eta` (and with zero spin assumption):
1. **Intrinsic `π₁`-Nullity in Any Smooth 4-Manifold (`p1bStep3_tower_hasInessentialNeighborhood`)**:
   Given an admissible OAI `Tower` embedded by `(W, Φ, chart)` into an open set `W' ⊆ M` such that
   every terminal boundary circle bounds a continuous disk in `W'`, constructs an open neighborhood
   `U_in ⊆ Φ '' W ⊆ W'` of `Φ '' T.support` with `InessentialIn W' U_in`!
2. **Continuous & Smooth Generic Relative Fills (`p1bStep3_exists_continuousFill_of_inessential`,
   `p1bStep3_exists_smoothCap_of_inessential`)**:
   Converts `InessentialIn W' U_in` directly into a continuous fill `F : C(ClosedD2, M)` and then
   a smooth generic, self-transverse, finite-DP, triple-free `SmoothCap4D b` inside `W'` agreeing
   with `Φ ∘ g.chart (·, 0)` on a full two-sided collar `{d ≤ ‖u‖ ≤ R}`.
3. **Single-Stage Stage-6 Gauge Twisting (`p1bStep3_twist_stage6_chart_cancel_winding`)**:
   Applies `l4BodyPush_stage3_handleGauge` + `l4BodyPush_surfaceGauge_openDiffeo` directly to any
   single Stage-6 `st : TowerStage .partiallyCapped`, cancelling ANY prescribed integer twist vector
   `w : st.Outlet → ℤ` (even or odd, non-spin safe!) while fixing `st.support ∪ K_rest` pointwise
   and keeping exact germs near `K_rest`, `attachingBoundary`, and every `.first` cap!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Intrinsic `π₁`-Nullity of Embedded Capped OAI Towers in `M` -/

section IntrinsicPi1Nullity

variable {M : Type} [MetricSpace M]

private lemma p1bStep3_locallyPathConnected_manifold
    [ChartedSpace Euc4 M] : LocallyPathConnectedSpace M := by
  refine ⟨fun x => ?_⟩
  rw [Filter.hasBasis_iff]
  intro s
  constructor
  swap
  · rintro ⟨i, ⟨hi, _⟩, his⟩; exact mem_of_superset hi his
  intro hs
  let e := chartAt Euc4 x
  have hx : x ∈ e.source := mem_chart_source Euc4 x
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' interior s) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target isOpen_interior
  have hmem : e x ∈ e.target ∩ e.symm ⁻¹' interior s :=
    ⟨e.map_source hx, by rw [mem_preimage, e.left_inv hx]; exact mem_interior_iff_mem_nhds.mpr hs⟩
  obtain ⟨r, hr0, hrsub⟩ := Metric.isOpen_iff.mp hopen (e x) hmem
  let U : Set M := e.symm '' Metric.ball (e x) r
  refine ⟨U, ⟨?_, ?_⟩, ?_⟩
  · have hU_eq : U = e.source ∩ e ⁻¹' Metric.ball (e x) r := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        have hzt : z ∈ e.target := (hrsub hz).1
        exact ⟨e.map_target hzt, by rw [mem_preimage, e.right_inv hzt]; exact hz⟩
      · rintro ⟨hys, hyb⟩
        exact ⟨e y, hyb, e.left_inv hys⟩
    have hUo : IsOpen U := hU_eq ▸ e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    exact hUo.mem_nhds ⟨e x, Metric.mem_ball_self hr0, e.left_inv hx⟩
  · exact ((convex_ball (e x) r).isPathConnected (Metric.nonempty_ball.mpr hr0)).image'
      (e.continuousOn_symm.mono fun z hz => (hrsub hz).1)
  · rintro _ ⟨z, hz, rfl⟩
    exact interior_subset (hrsub hz).2

/-- Push an open subset of `W ⊆ ℂ²` forward via an open embedding homeomorphism `chart : (Φ '' W) ≃ₜ W`. -/
private lemma p1bStep3_open_image_via_chart
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hVo : IsOpen (Φ '' W)) (chart : (Φ '' W) ≃ₜ W)
    (hchart_eq : ∀ z : W, Φ z.1 = (chart.symm z).1)
    {U : Set complexTwoSpace} (hUo : IsOpen U) (hUW : U ⊆ W) :
    IsOpen (Φ '' U) := by
  let S : Set (Φ '' W) := chart ⁻¹' (Subtype.val ⁻¹' U)
  have hSo : IsOpen S := (hUo.preimage continuous_subtype_val).preimage chart.continuous
  have hEq : Subtype.val '' S = Φ '' U := by
    ext y; constructor
    · rintro ⟨⟨y, hyV⟩, hyS, rfl⟩
      refine ⟨(chart ⟨y, hyV⟩).1, hyS, ?_⟩
      rw [hchart_eq (chart ⟨y, hyV⟩), Homeomorph.symm_apply_apply]
    · rintro ⟨z, hzU, rfl⟩
      have hzW : z ∈ W := hUW hzU
      refine ⟨⟨Φ z, ⟨z, hzW, rfl⟩⟩, ?_, rfl⟩
      change (chart ⟨Φ z, ⟨z, hzW, rfl⟩⟩).1 ∈ U
      have heq : (⟨Φ z, ⟨z, hzW, rfl⟩⟩ : Φ '' W) = chart.symm ⟨z, hzW⟩ :=
        Subtype.ext (hchart_eq ⟨z, hzW⟩)
      rw [heq, Homeomorph.apply_symm_apply]
      exact hzU
  rw [← hEq]
  exact hVo.isOpenMap_subtype_val S hSo

/-- Pull `chart` back to a continuous map `Φ_inv` on `Φ '' W`. -/
private lemma p1bStep3_chart_leftInv_cont
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (chart : (Φ '' W) ≃ₜ W) (hchart_eq : ∀ z : W, Φ z.1 = (chart.symm z).1) :
    ∃ Φ_inv : M → complexTwoSpace,
      ContinuousOn Φ_inv (Φ '' W) ∧
      MapsTo Φ_inv (Φ '' W) W ∧
      (∀ z ∈ W, Φ_inv (Φ z) = z) ∧
      (∀ y ∈ Φ '' W, Φ (Φ_inv y) = y) := by
  classical
  let Φ_inv : M → complexTwoSpace := fun y => if h : y ∈ Φ '' W then (chart ⟨y, h⟩).1 else 0
  have hleft : ∀ z ∈ W, Φ_inv (Φ z) = z := fun z hz => by
    have hm : Φ z ∈ Φ '' W := ⟨z, hz, rfl⟩
    dsimp only [Φ_inv]; rw [dite_eq_left hm]
    have heq : (⟨Φ z, hm⟩ : Φ '' W) = chart.symm ⟨z, hz⟩ := Subtype.ext (hchart_eq ⟨z, hz⟩)
    rw [heq, Homeomorph.apply_symm_apply]
  have hright : ∀ y ∈ Φ '' W, Φ (Φ_inv y) = y := by
    rintro _ ⟨z, hz, rfl⟩; rw [hleft z hz]
  have hmaps : MapsTo Φ_inv (Φ '' W) W := fun y hy => by
    dsimp only [Φ_inv]; rw [dite_eq_left hy]; exact (chart ⟨y, hy⟩).2
  have hcont : ContinuousOn Φ_inv (Φ '' W) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (Φ '' W).domRestrict Φ_inv = fun y : Φ '' W => (chart y).1 := by
      funext y; change (if h : y.1 ∈ Φ '' W then (chart ⟨y.1, h⟩).1 else 0) = (chart y).1
      exact dite_eq_left y.2
    rw [hEq]
    exact continuous_subtype_val.comp chart.continuous
  exact ⟨Φ_inv, hcont, hmaps, hleft, hright⟩

/-- Transport `HasInessentialNeighborhood W'` back along a chart-internal homotopy in `W ⊆ ℂ²`. -/
private lemma p1bStep3_hasIness_of_chart_homotopic
    {X : Type} [TopologicalSpace X] [Nonempty X]
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M} {W' : Set M}
    (hWo : IsOpen W) (hVo : IsOpen (Φ '' W)) (hVW' : Φ '' W ⊆ W')
    (hΦc : ContinuousOn Φ W) (chart : (Φ '' W) ≃ₜ W)
    (hchart_eq : ∀ z : W, Φ z.1 = (chart.symm z).1)
    {K : Set X} {f s : X → complexTwoSpace}
    (hKc : IsCompact K) (hfi : InjOn f K)
    (hq : HomotopicOn f s K W)
    (hw : HasInessentialNeighborhood W' (Φ '' (s '' K))) :
    HasInessentialNeighborhood W' (Φ '' (f '' K)) := by
  have hfl : IsCompact (f '' K) := hKc.image_of_continuousOn hq.cont
  obtain ⟨A, hAc, hfl_int, hAW⟩ := exists_compact_between hfl hWo (image_subset_iff.mpr hq.maps)
  let g := invFunOn f K
  obtain ⟨hgc, hgm, hge⟩ := invFunOn_spec hKc hq.cont hfi
  obtain ⟨p, hd, hj⟩ := HomotopicOn.extend hAc hfl continuousOn_id hWo (f := id) hAW
    (hge.mono inter_subset_left) (hq.front hgc hgm)
  obtain ⟨B, hBo, hsB, hBW', hBiness⟩ := hw
  let B_mod : Set complexTwoSpace := W ∩ Φ ⁻¹' B
  have hBmod_o : IsOpen B_mod := hΦc.isOpen_inter_preimage hWo hBo
  have hp_cont : ContinuousOn p (interior A) := hd.swap.cont.mono interior_subset
  let U_mod : Set complexTwoSpace := interior A ∩ p ⁻¹' B_mod
  have hUmod_o : IsOpen U_mod := hp_cont.isOpen_inter_preimage isOpen_interior hBmod_o
  have hUmod_W : U_mod ⊆ W := inter_subset_left.trans (interior_subset.trans hAW)
  have hfK_Umod : f '' K ⊆ U_mod := fun z hz => by
    refine ⟨hfl_int hz, ?_⟩
    rw [mem_preimage, hj hz]
    have hsm : s (g z) ∈ s '' K := mem_image_of_mem s (hgm hz)
    exact ⟨hq.swap.maps (hgm hz), hsB (mem_image_of_mem Φ hsm)⟩
  obtain ⟨Φ_inv, hΦinv_c, hΦinv_m, hΦinv_l, hΦinv_r⟩ := p1bStep3_chart_leftInv_cont chart hchart_eq
  refine ⟨Φ '' U_mod, p1bStep3_open_image_via_chart hVo chart hchart_eq hUmod_o hUmod_W,
    image_mono hfK_Umod, (image_mono hUmod_W).trans hVW', ?_⟩
  intro G _ H hH γ hγ he
  have hγ_inv : ContinuousInto (Φ_inv ∘ γ) U_mod := by
    refine ⟨hΦinv_c.comp_continuous hγ.continuous (fun t => image_mono hUmod_W (hγ.mapsInto t)), fun t => ?_⟩
    rcases hγ.mapsInto t with ⟨z, hzU, hzEq⟩
    change Φ_inv (γ t) ∈ U_mod; rw [← hzEq, hΦinv_l z (hUmod_W hzU)]; exact hzU
  have hdM : HomotopicOn (Φ ∘ id) (Φ ∘ p) A W' :=
    hd.join hΦc (fun _ hz => hVW' (mem_image_of_mem Φ hz))
  have hγ_eq : (Φ ∘ id) ∘ (Φ_inv ∘ γ) = γ := by
    funext t; change Φ (Φ_inv (γ t)) = γ t
    exact hΦinv_r (γ t) (image_mono hUmod_W (hγ.mapsInto t))
  rw [← hγ_eq]
  refine hH.homotopicOn hdM (hγ_inv.mono (inter_subset_left.trans interior_subset)) (congrArg Φ_inv he) ?_
  refine hBiness H hH ?_ (congrArg (Φ ∘ p ∘ Φ_inv) he)
  refine ⟨(hΦc.comp hp_cont (fun z hz => hd.swap.maps (interior_subset hz))).comp_continuous
      hγ_inv.continuous (fun t => (hγ_inv.mapsInto t).1), fun t => ?_⟩
  exact (hγ_inv.mapsInto t).2.2

/-- Single injective continuous circle `a : unitCircle → W` whose `Φ`-image has `TrivialBoundaryTransport W'`
has an inessential open neighborhood in `W'`. -/
private lemma p1bStep3_circle_hasIness
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M} {W' : Set M}
    (hWo : IsOpen W) (hVo : IsOpen (Φ '' W)) (hVW' : Φ '' W ⊆ W')
    (hΦc : ContinuousOn Φ W) (chart : (Φ '' W) ≃ₜ W)
    (hchart_eq : ∀ z : W, Φ z.1 = (chart.symm z).1)
    {a : unitCircle → complexTwoSpace}
    (hac : Continuous a) (hai : Injective a) (haW : range a ⊆ W)
    (htr : TrivialBoundaryTransport W' (Φ ∘ a)) :
    HasInessentialNeighborhood W' (Φ '' range a) := by
  obtain ⟨g, hg⟩ := htr.exists_spanningDisk
  have hKc : IsCompact (range a) := isCompact_range hac
  have hinv := invFunOn_spec (K := (univ : Set unitCircle)) isCompact_univ hac.continuousOn hai.injOn
  rw [image_univ] at hinv
  let invC : complexTwoSpace → ℂ := fun z => (invFunOn a univ z).1
  have hinvC_c : ContinuousOn invC (range a) := continuous_subtype_val.comp_continuousOn hinv.1
  obtain ⟨rC, hrC_c, hrC_eq⟩ := tietze_flat hKc.isClosed hinvC_c
  let U₀ : Set complexTwoSpace := W ∩ rC ⁻¹' {w : ℂ | w ≠ 0}
  have hU₀_o : IsOpen U₀ := hWo.inter (isOpen_ne.preimage hrC_c)
  have hK_U₀ : range a ⊆ U₀ := fun z hz => by
    refine ⟨haW hz, ?_⟩
    change rC z ≠ 0; rw [hrC_eq hz]
    exact norm_ne_zero_iff.mp (by rw [unitSphere.unit]; norm_num)
  let proj : complexTwoSpace → unitCircle := fun z =>
    if h : rC z ≠ 0 then radialDirection (rC z) else 1
  have hproj_c : ContinuousOn proj U₀ := by
    intro z hz
    have hne : rC z ≠ 0 := hz.2
    have hrad : ContinuousAt (fun w : complexTwoSpace => radialDirection (rC w)) z := by
      rw [Topology.IsInducing.subtypeVal'.continuousAt_iff]
      have hinv_c : ContinuousAt (fun w : complexTwoSpace => (‖rC w‖)⁻¹ • rC w) z :=
        (hrC_c.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul hrC_c.continuousAt
      refine hinv_c.congr ?_
      filter_upwards [hrC_c.continuousAt.eventually (isOpen_ne.mem_nhds hne)] with w hw
      calc (‖rC w‖)⁻¹ • rC w
          = (‖rC w‖)⁻¹ • (‖rC w‖ • (radialDirection (rC w)).1) := by rw [scale_radialDirection]
        _ = (radialDirection (rC w)).1 := by rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
    refine hrad.continuousWithinAt.congr_of_eventuallyEq ?_ (dite_eq_left hne)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU₀_o.mem_nhds hz)] with w hw
    exact dite_eq_left hw.2
  have hproj_eq : ∀ z ∈ range a, a (proj z) = z := fun z hz => by
    have hne : rC z ≠ 0 := (hK_U₀ hz).2
    have hrad : radialDirection (rC z) = invFunOn a univ z := by
      apply Subtype.ext; rw [hrC_eq hz]
      have hn : ‖(invFunOn a univ z).1‖ = 1 := unitSphere.unit _
      have hsc := scale_radialDirection (invFunOn a univ z).1
      rw [hn, one_smul] at hsc
      exact hsc
    change a (if h : rC z ≠ 0 then radialDirection (rC z) else 1) = z
    rw [dite_eq_left hne, hrad]
    exact (hinv.2.2 hz).symm
  -- Straight-line retraction `z ↦ (1 - t) • z + t • a (proj z)` stays in `W` near `range a`.
  let seg : ℝ × complexTwoSpace → complexTwoSpace := fun p => (1 - p.1) • p.2 + p.1 • a (proj p.2)
  have hseg_c : ContinuousOn seg (timeInterval ×ˢ U₀) :=
    ((continuousOn_const.sub continuousOn_fst).smul continuousOn_snd).add
      (continuousOn_fst.smul (hac.comp_continuousOn (hproj_c.comp continuousOn_snd fun _ h => (by exact h.2))))
  have hnear : ∀ z ∈ range a, ∃ O : Set complexTwoSpace, IsOpen O ∧ z ∈ O ∧ O ⊆ U₀ ∧
      MapsTo seg (timeInterval ×ˢ O) W := fun z hz => by
    have htube : ∀ t ∈ timeInterval, seg (t, z) ∈ W := fun t _ => by
      have : seg (t, z) = z := by
        dsimp only [seg]; rw [hproj_eq z hz, ← add_smul]; ring_nf; simp
      rw [this]; exact haW hz
    have hev : ∀ t ∈ timeInterval, ∃ A B, IsOpen A ∧ IsOpen B ∧ t ∈ A ∧ z ∈ B ∧
        B ⊆ U₀ ∧ ∀ p ∈ (A ∩ timeInterval) ×ˢ B, seg p ∈ W := fun t ht => by
      have hm := (hseg_c (t, z) ⟨ht, hK_U₀ hz⟩).preimage_mem_nhdsWithin (hWo.mem_nhds (htube t ht))
      rw [mem_nhdsWithin] at hm
      obtain ⟨Q, hQo, htzQ, hQsub⟩ := hm
      rw [isOpen_prod_iff] at hQo
      obtain ⟨A, B, hAo, hBo, htA, hzB, hAB⟩ := hQo t z htzQ
      refine ⟨A, B ∩ U₀, hAo, hBo.inter hU₀_o, htA, ⟨hzB, hK_U₀ hz⟩, inter_subset_right, ?_⟩
      rintro ⟨s, w⟩ ⟨⟨hsA, hsI⟩, ⟨hwB, hwU⟩⟩
      exact hQsub ⟨hAB ⟨hsA, hwB⟩, ⟨hsI, hwU⟩⟩
    choose A B hAo hBo htA hzB hBU hABW using hev
    obtain ⟨tF, htF_sub, htF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image
      (c := fun t : ℝ => if h : t ∈ timeInterval then A t h else ∅)
      (fun t ht => by rw [dite_eq_left ht]; exact hAo t ht)
      (fun t ht => mem_iUnion₂.mpr ⟨t, ht, by rw [dite_eq_left ht]; exact htA t ht⟩)
    let O : Set complexTwoSpace := U₀ ∩ ⋂ t ∈ tF, if h : t ∈ timeInterval then B t h else univ
    refine ⟨O, hU₀_o.inter (htF_fin.isOpen_biInter fun t _ => by split_ifs with h; exact hBo t h; exact isOpen_univ),
      ⟨hK_U₀ hz, mem_iInter₂.mpr fun t _ => by split_ifs with h; exact hzB t h; trivial⟩,
      inter_subset_left, ?_⟩
    rintro ⟨s, w⟩ ⟨hs, hw⟩
    obtain ⟨t, htF, hst⟩ := mem_iUnion₂.mp (hF_cov hs)
    have htI : t ∈ timeInterval := htF_sub htF
    rw [dite_eq_left htI] at hst
    have hwB := mem_iInter₂.mp hw.2 t htF
    rw [dite_eq_left htI] at hwB
    exact hABW t htI (s, w) ⟨⟨hst, hs⟩, hwB⟩
  choose O_z hOo hzO hOU hOW using hnear
  let U_m : Set complexTwoSpace := ⋃ z : range a, O_z z.1 z.2
  have hUm_o : IsOpen U_m := isOpen_iUnion fun z => hOo z.1 z.2
  have hK_Um : range a ⊆ U_m := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzO z hz⟩
  have hUm_U₀ : U_m ⊆ U₀ := iUnion_subset fun z => hOU z.1 z.2
  have hUm_W : U_m ⊆ W := hUm_U₀.trans inter_subset_left
  have hUm_seg : MapsTo seg (timeInterval ×ˢ U_m) W := by
    rintro ⟨s, w⟩ ⟨hs, hw⟩
    rcases mem_iUnion.mp hw with ⟨z, hzw⟩
    exact hOW z.1 z.2 ⟨hs, hzw⟩
  have hHom_ret : HomotopicOn id (a ∘ proj) U_m W :=
    ⟨seg, hseg_c.mono (Set.prod_mono Subset.rfl hUm_U₀), hUm_seg,
      fun w _ => by simp [seg], fun w _ => by simp [seg], fun _ _ _ _ m => m.elim⟩
  obtain ⟨Φ_inv, hΦinv_c, _, hΦinv_l, hΦinv_r⟩ := p1bStep3_chart_leftInv_cont chart hchart_eq
  refine ⟨Φ '' U_m, p1bStep3_open_image_via_chart hVo chart hchart_eq hUm_o hUm_W,
    image_mono hK_Um, (image_mono hUm_W).trans hVW', ?_⟩
  intro G _ H hH γ hγ he
  have hγ_inv : ContinuousInto (Φ_inv ∘ γ) U_m := by
    refine ⟨hΦinv_c.comp_continuous hγ.continuous (fun t => image_mono hUm_W (hγ.mapsInto t)), fun t => ?_⟩
    rcases hγ.mapsInto t with ⟨z, hzU, hzEq⟩
    change Φ_inv (γ t) ∈ U_m; rw [← hzEq, hΦinv_l z (hUm_W hzU)]; exact hzU
  have hγ_eq : (Φ ∘ id) ∘ (Φ_inv ∘ γ) = γ := by
    funext t; change Φ (Φ_inv (γ t)) = γ t
    exact hΦinv_r (γ t) (image_mono hUm_W (hγ.mapsInto t))
  rw [← hγ_eq]
  refine hH.homotopicOn (hHom_ret.join hΦc (fun _ hz => hVW' (mem_image_of_mem Φ hz))) hγ_inv (congrArg Φ_inv he) ?_
  -- Contract `Φ ∘ a ∘ (proj ∘ Φ_inv ∘ γ)` to `g 0` inside `W'` via the spanning disk `g`!
  let δ : timeParameter → unitCircle := proj ∘ Φ_inv ∘ γ
  have hδ_c : ContinuousInto δ univ :=
    ⟨hproj_c.comp_continuous hγ_inv.continuous (fun t => hUm_U₀ (hγ_inv.mapsInto t)), fun _ => trivial⟩
  have hHom_disk : HomotopicOn (Φ ∘ a) (fun _ : unitCircle => g 0) univ W' := by
    refine ⟨fun p => g ((1 - p.1) • p.2.1), ?_, ?_, ?_, ?_, fun _ _ _ _ m => m.elim⟩
    · refine hg.continuousOn.comp
        ((continuousOn_const.sub continuousOn_fst).smul (continuous_subtype_val.comp continuous_snd).continuousOn) ?_
      rintro ⟨t, u⟩ ⟨ht, _⟩
      rw [mem_closedUnitDisk_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), unitSphere.unit, mul_one]
      linarith [ht.1]
    · rintro ⟨t, u⟩ ⟨ht, _⟩
      refine hg.mapsTo ?_
      rw [mem_closedUnitDisk_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), unitSphere.unit, mul_one]
      linarith [ht.1]
    · intro u _; simp only [sub_zero, one_smul]
      exact congrFun hg.boundary_eq u
    · intro u _; simp
  have hconst : H ((fun _ : unitCircle => g 0) ∘ δ) = 1 :=
    hH.const (g 0) (hg.mapsTo (by simp [closedUnitDisk]))
  change H ((Φ ∘ a) ∘ δ) = 1
  exact hH.homotopicOn hHom_disk hδ_c (congrArg (proj ∘ Φ_inv) he) hconst

/-- Punctured torus embedded in `W ⊆ ℂ²` with trivial boundary transports in `W' ⊆ M`. -/
private lemma p1bStep3_puncturedTorus_hasIness
    [ChartedSpace Euc4 M]
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M} {W' : Set M}
    (hWo : IsOpen W) (hVo : IsOpen (Φ '' W)) (hVW' : Φ '' W ⊆ W')
    (hΦc : ContinuousOn Φ W) (chart : (Φ '' W) ≃ₜ W)
    (hchart_eq : ∀ z : W, Φ z.1 = (chart.symm z).1)
    {f : twoTorus → complexTwoSpace}
    (hfc : ContinuousOn f puncturedTorus) (hfm : MapsTo f puncturedTorus W)
    (hfi : InjOn f puncturedTorus)
    (ht : ∀ r : TorusFactor, TrivialBoundaryTransport W' (Φ ∘ f ∘ r.coordinateCircle)) :
    HasInessentialNeighborhood W' (Φ '' (f '' puncturedTorus)) := by
  have : LocallyPathConnectedSpace M := p1bStep3_locallyPathConnected_manifold
  refine p1bStep3_hasIness_of_chart_homotopic hWo hVo hVW' hΦc chart hchart_eq
    isCompact_puncturedTorus hfi (retractTorus_pack.1.join hfc hfm) ?_
  refine HasInessentialNeighborhood.mono (L := Φ '' (f '' axes)) ?_
    (image_mono (by rw [image_comp]; exact image_mono (image_subset_iff.mpr retractTorus_pack.2))) Subset.rfl
  have haxes : axes = range TorusFactor.first.coordinateCircle ∪ range TorusFactor.second.coordinateCircle := by
    ext x; rw [mem_axes_iff, mem_union]; constructor
    · rintro ⟨_ | _, k⟩; exact .inl k; exact .inr k
    · rintro (k | k); exact ⟨.first, k⟩; exact ⟨.second, k⟩
  have hrf (r : TorusFactor) : f '' range r.coordinateCircle = range (f ∘ r.coordinateCircle) :=
    (range_comp f r.coordinateCircle).symm
  rw [haxes, image_union, image_union, hrf, hrf]
  have hcc (r : TorusFactor) : Continuous r.coordinateCircle := by
    cases r
    · change Continuous (fun u : unitCircle => (u, (1 : unitCircle))); fun_prop
    · change Continuous (fun u : unitCircle => ((1 : unitCircle), u)); fun_prop
  have hc_r (r : TorusFactor) : Continuous (f ∘ r.coordinateCircle) :=
    hfc.comp_continuous (hcc r)
      (fun _ => axes_subset_puncturedTorus (coordinateCircle_axes ..))
  have hi_r (r : TorusFactor) : Injective (f ∘ r.coordinateCircle) := fun _ _ h =>
    TorusFactor.coordinateCircle_injective r
      (hfi (axes_subset_puncturedTorus (coordinateCircle_axes ..))
        (axes_subset_puncturedTorus (coordinateCircle_axes ..)) h)
  have hm_r (r : TorusFactor) : range (f ∘ r.coordinateCircle) ⊆ W := by
    rintro _ ⟨u, rfl⟩; exact hfm (axes_subset_puncturedTorus (coordinateCircle_axes ..))
  refine HasInessentialNeighborhood.union
    ((isCompact_range (hc_r .first)).image_of_continuousOn (hΦc.mono (hm_r .first)))
    ((isCompact_range (hc_r .second)).image_of_continuousOn (hΦc.mono (hm_r .second))) ?_
    (p1bStep3_circle_hasIness hWo hVo hVW' hΦc chart hchart_eq (hc_r .first) (hi_r .first) (hm_r .first) (ht .first))
    (p1bStep3_circle_hasIness hWo hVo hVW' hΦc chart hchart_eq (hc_r .second) (hi_r .second) (hm_r .second) (ht .second))
  have hΦinj : InjOn Φ W := by
    intro z₁ hz₁ z₂ hz₂ hEq
    obtain ⟨Φ_inv, _, _, hl, _⟩ := p1bStep3_chart_leftInv_cont chart hchart_eq
    rw [← hl z₁ hz₁, ← hl z₂ hz₂, hEq]
  have hsub : (Φ '' range (f ∘ TorusFactor.first.coordinateCircle)) ∩
      (Φ '' range (f ∘ TorusFactor.second.coordinateCircle)) ⊆ {Φ (f (1, 1))} := by
    rintro _ ⟨⟨_, ⟨x, rfl⟩, rfl⟩, ⟨_, ⟨y, rfl⟩, hEq⟩⟩
    have hfEq := hΦinj (hm_r .second ⟨y, rfl⟩) (hm_r .first ⟨x, rfl⟩) hEq
    have hxy := TorusFactor.coordinateCircle_intersection (by decide : TorusFactor.second ≠ TorusFactor.first)
      (hfi (axes_subset_puncturedTorus (coordinateCircle_axes ..))
        (axes_subset_puncturedTorus (coordinateCircle_axes ..)) hfEq)
    simp [hxy.2, TorusFactor.coordinateCircle]
  exact Set.Subsingleton.isPreconnected (fun _ u _ v => subsingleton_singleton (hsub u) (hsub v))

/-- Punctured-disk base image of `C : HandleSites` embedded in `W ⊆ ℂ²` with trivial `.first` transports. -/
private lemma p1bStep3_baseImage_hasIness
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M} {W' : Set M}
    (hWo : IsOpen W) (hVo : IsOpen (Φ '' W)) (hVW' : Φ '' W ⊆ W')
    (hΦc : ContinuousOn Φ W) (chart : (Φ '' W) ≃ₜ W)
    (hchart_eq : ∀ z : W, Φ z.1 = (chart.symm z).1)
    (C : HandleSites) {f : C.ambientSurface → complexTwoSpace}
    (hfc : ContinuousOn f C.surface) (hfm : MapsTo f C.surface W) (hfi : InjOn f C.surface)
    (ha : ∀ p ∈ C.sites, ∀ r, TrivialBoundaryTransport W' (Φ ∘ f ∘ C.generatingCircle p r)) :
    HasInessentialNeighborhood W' (Φ '' (f '' (C.planeInclusion '' C.puncturedDisk))) := by
  rw [← image_comp f C.planeInclusion]
  let g : ℂ → complexTwoSpace := f ∘ C.planeInclusion
  have hv : MapsTo C.planeInclusion C.puncturedDisk C.surface := fun _ => C.plane_mem_surface
  have hgc : ContinuousOn g C.puncturedDisk := hfc.comp C.puncturedDisk_cont hv
  have hgi : InjOn g C.puncturedDisk :=
    hfi.comp (C.diffeoOn_planeInclusion.injOn.mono C.puncturedDisk_subset_chart) hv
  have hKc : IsCompact (g '' C.puncturedDisk) := C.isCompact_puncturedDisk.image_of_continuousOn hgc
  let invG := invFunOn g C.puncturedDisk
  obtain ⟨hinvG_c, hinvG_m, hinvG_e⟩ := invFunOn_spec C.isCompact_puncturedDisk hgc hgi
  obtain ⟨j, hj_c, hj_eq⟩ := tietze_flat hKc.isClosed hinvG_c
  let r : complexTwoSpace → ℂ := C.avoidSites ∘ j
  let U₀ : Set complexTwoSpace := W ∩ j ⁻¹' C.siteCentersᶜ
  have hU₀_o : IsOpen U₀ := hWo.inter (C.finite_siteCenters.isClosed.isOpen_compl.preimage hj_c)
  have hK_U₀ : g '' C.puncturedDisk ⊆ U₀ := fun z hz => by
    have hgm : z ∈ W := by rcases hz with ⟨w, hw, rfl⟩; exact hfm (hv hw)
    have hjz : j z ∈ C.puncturedDisk := by rw [hj_eq hz]; exact hinvG_m hz
    exact ⟨hgm, C.puncturedPlane_avoids_centers hjz.2⟩
  have hr_c : ContinuousOn r U₀ := fun z hz =>
    ((C.avoidSites_cont.continuousAt (C.finite_siteCenters.isClosed.isOpen_compl.mem_nhds hz.2)).comp
      hj_c.continuousAt).continuousWithinAt
  have hr_m : MapsTo r U₀ C.puncturedDisk := fun _ hz => C.avoidSites_mem_puncturedDisk hz.2
  have hr_eq : ∀ z ∈ g '' C.puncturedDisk, g (r z) = z := fun z hz => by
    have hjz : j z ∈ C.puncturedDisk := by rw [hj_eq hz]; exact hinvG_m hz
    dsimp only [r, comp_apply]; rw [C.avoidSites_puncturedDisk hjz, hj_eq hz]; exact (hinvG_e hz).symm
  let seg : ℝ × complexTwoSpace → complexTwoSpace := fun p => (1 - p.1) • p.2 + p.1 • g (r p.2)
  have hseg_c : ContinuousOn seg (timeInterval ×ˢ U₀) :=
    ((continuousOn_const.sub continuousOn_fst).smul continuousOn_snd).add
      (continuousOn_fst.smul (hgc.comp (hr_c.comp continuousOn_snd fun _ h => (by exact h.2)) fun _ h => hr_m h.2))
  have hnear : ∀ z ∈ g '' C.puncturedDisk, ∃ O : Set complexTwoSpace, IsOpen O ∧ z ∈ O ∧ O ⊆ U₀ ∧
      MapsTo seg (timeInterval ×ˢ O) W := fun z hz => by
    have htube : ∀ t ∈ timeInterval, seg (t, z) ∈ W := fun t _ => by
      have : seg (t, z) = z := by dsimp only [seg]; rw [hr_eq z hz, ← add_smul]; ring_nf; simp
      rw [this]; exact (hK_U₀ hz).1
    have hev : ∀ t ∈ timeInterval, ∃ A B, IsOpen A ∧ IsOpen B ∧ t ∈ A ∧ z ∈ B ∧
        B ⊆ U₀ ∧ ∀ p ∈ (A ∩ timeInterval) ×ˢ B, seg p ∈ W := fun t ht => by
      have hm := (hseg_c (t, z) ⟨ht, hK_U₀ hz⟩).preimage_mem_nhdsWithin (hWo.mem_nhds (htube t ht))
      rw [mem_nhdsWithin] at hm
      obtain ⟨Q, hQo, htzQ, hQsub⟩ := hm
      obtain ⟨A, B, hAo, hBo, htA, hzB, hAB⟩ := isOpen_prod_iff.mp hQo t z htzQ
      refine ⟨A, B ∩ U₀, hAo, hBo.inter hU₀_o, htA, ⟨hzB, hK_U₀ hz⟩, inter_subset_right, ?_⟩
      rintro ⟨s, w⟩ ⟨⟨hsA, hsI⟩, ⟨hwB, hwU⟩⟩
      exact hQsub ⟨hAB ⟨hsA, hwB⟩, ⟨hsI, hwU⟩⟩
    choose A B hAo hBo htA hzB hBU hABW using hev
    obtain ⟨tF, htF_sub, htF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image
      (c := fun t : ℝ => if h : t ∈ timeInterval then A t h else ∅)
      (fun t ht => by rw [dite_eq_left ht]; exact hAo t ht)
      (fun t ht => mem_iUnion₂.mpr ⟨t, ht, by rw [dite_eq_left ht]; exact htA t ht⟩)
    let O : Set complexTwoSpace := U₀ ∩ ⋂ t ∈ tF, if h : t ∈ timeInterval then B t h else univ
    refine ⟨O, hU₀_o.inter (htF_fin.isOpen_biInter fun t _ => by split_ifs with h; exact hBo t h; exact isOpen_univ),
      ⟨hK_U₀ hz, mem_iInter₂.mpr fun t _ => by split_ifs with h; exact hzB t h; trivial⟩,
      inter_subset_left, ?_⟩
    rintro ⟨s, w⟩ ⟨hs, hw⟩
    obtain ⟨t, htF, hst⟩ := mem_iUnion₂.mp (hF_cov hs)
    have htI : t ∈ timeInterval := htF_sub htF
    rw [dite_eq_left htI] at hst
    have hwB := mem_iInter₂.mp hw.2 t htF
    rw [dite_eq_left htI] at hwB
    exact hABW t htI (s, w) ⟨⟨hst, hs⟩, hwB⟩
  choose O_z hOo hzO hOU hOW using hnear
  let U_m : Set complexTwoSpace := ⋃ z : g '' C.puncturedDisk, O_z z.1 z.2
  have hUm_o : IsOpen U_m := isOpen_iUnion fun z => hOo z.1 z.2
  have hK_Um : g '' C.puncturedDisk ⊆ U_m := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzO z hz⟩
  have hUm_U₀ : U_m ⊆ U₀ := iUnion_subset fun z => hOU z.1 z.2
  have hUm_W : U_m ⊆ W := hUm_U₀.trans inter_subset_left
  have hHom_ret : HomotopicOn id (g ∘ r) U_m W :=
    ⟨seg, hseg_c.mono (Set.prod_mono Subset.rfl hUm_U₀), by
      rintro ⟨s, w⟩ ⟨hs, hw⟩; rcases mem_iUnion.mp hw with ⟨z, hzw⟩; exact hOW z.1 z.2 ⟨hs, hzw⟩,
      fun w _ => by simp [seg], fun w _ => by simp [seg], fun _ _ _ _ m => m.elim⟩
  obtain ⟨Φ_inv, hΦinv_c, _, hΦinv_l, hΦinv_r⟩ := p1bStep3_chart_leftInv_cont chart hchart_eq
  refine ⟨Φ '' U_m, p1bStep3_open_image_via_chart hVo chart hchart_eq hUm_o hUm_W,
    image_mono hK_Um, (image_mono hUm_W).trans hVW', ?_⟩
  intro G _ H hH γ hγ he
  have hγ_inv : ContinuousInto (Φ_inv ∘ γ) U_m := by
    refine ⟨hΦinv_c.comp_continuous hγ.continuous (fun t => image_mono hUm_W (hγ.mapsInto t)), fun t => ?_⟩
    rcases hγ.mapsInto t with ⟨z, hzU, hzEq⟩
    change Φ_inv (γ t) ∈ U_m; rw [← hzEq, hΦinv_l z (hUm_W hzU)]; exact hzU
  have hγ_eq : (Φ ∘ id) ∘ (Φ_inv ∘ γ) = γ := by
    funext t; change Φ (Φ_inv (γ t)) = γ t
    exact hΦinv_r (γ t) (image_mono hUm_W (hγ.mapsInto t))
  rw [← hγ_eq]
  refine hH.homotopicOn (hHom_ret.join hΦc (fun _ hz => hVW' (mem_image_of_mem Φ hz))) hγ_inv (congrArg Φ_inv he) ?_
  have hrp : ContinuousInto (r ∘ Φ_inv ∘ γ) C.puncturedDisk :=
    ⟨hr_c.comp_continuous hγ_inv.continuous (fun t => hUm_U₀ (hγ_inv.mapsInto t)),
      fun t => hr_m (hUm_U₀ (hγ_inv.mapsInto t))⟩
  have hpull : IsPathTransport C.surface (fun l => H ((Φ ∘ f) ∘ l)) :=
    hH.pullback (hΦc.comp hfc hfm) (fun _ hx => hVW' (mem_image_of_mem Φ (hfm hx)))
  apply C.cycle_trivialTransport hpull (fun p hp => ?_) hrp (congrArg (r ∘ Φ_inv) he)
  change Commute (H (circlePath (Φ ∘ f ∘ C.generatingCircle p .first))) _
  rw [(ha p hp .first).trivialTransport H hH]
  exact Commute.one_left _

/-- Full `HandleSites` surface embedded in `W ⊆ ℂ²` has an inessential open neighborhood in `W' ⊆ M`. -/
private lemma p1bStep3_handleSites_hasIness
    [ChartedSpace Euc4 M]
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M} {W' : Set M}
    (hWo : IsOpen W) (hVo : IsOpen (Φ '' W)) (hVW' : Φ '' W ⊆ W')
    (hΦc : ContinuousOn Φ W) (chart : (Φ '' W) ≃ₜ W)
    (hchart_eq : ∀ z : W, Φ z.1 = (chart.symm z).1)
    (C : HandleSites) {f : C.ambientSurface → complexTwoSpace}
    (hfc : ContinuousOn f C.surface) (hfm : MapsTo f C.surface W) (hfi : InjOn f C.surface)
    (ha : ∀ p ∈ C.sites, ∀ r, TrivialBoundaryTransport W' (Φ ∘ f ∘ C.generatingCircle p r)) :
    HasInessentialNeighborhood W' (Φ '' (f '' C.surface)) := by
  have : LocallyPathConnectedSpace M := p1bStep3_locallyPathConnected_manifold
  suffices ∀ S : Set ScaledDisk, S.Finite → S ⊆ C.sites →
      HasInessentialNeighborhood W' (Φ '' (f '' (C.planeInclusion '' C.puncturedDisk ∪
        ⋃ p ∈ S, C.torusInclusion p '' puncturedTorus))) from this _ C.finite Subset.rfl
  intro S hSf
  induction S, hSf using Set.Finite.induction_on with
  | empty => simp; exact p1bStep3_baseImage_hasIness hWo hVo hVW' hΦc chart hchart_eq C hfc hfm hfi ha
  | @insert p S hpS hSf ih =>
    intro hsub
    obtain ⟨hp, hS⟩ := insert_subset_iff.mp hsub
    rw [biUnion_insert, union_comm (C.torusInclusion p '' _), ← union_assoc, image_union, image_union]
    let K := C.planeInclusion '' C.puncturedDisk ∪ ⋃ q ∈ S, C.torusInclusion q '' puncturedTorus
    have hKv : K ⊆ C.surface := union_subset_union Subset.rfl (biUnion_mono hS fun _ _ => Subset.rfl)
    have htm : MapsTo (C.torusInclusion p) puncturedTorus C.surface := C.torus_mem_surface hp
    have htc := (C.diffeoOn_torusInclusion hp).cont.mono puncturedTorus_subset_chart
    have hKc : IsCompact K := (C.isCompact_puncturedDisk.image_of_continuousOn C.puncturedDisk_cont).union
      (hSf.isCompact_biUnion fun q hq => isCompact_puncturedTorus.image_of_continuousOn
        ((C.diffeoOn_torusInclusion (hS hq)).cont.mono puncturedTorus_subset_chart))
    have hΦi : InjOn Φ W := fun z₁ hz₁ z₂ hz₂ hEq => by
      obtain ⟨Φ_inv, _, _, hl, _⟩ := p1bStep3_chart_leftInv_cont chart hchart_eq
      rw [← hl z₁ hz₁, ← hl z₂ hz₂, hEq]
    have hfpt_W : f '' (C.torusInclusion p '' puncturedTorus) ⊆ W := by
      rintro _ ⟨_, ⟨_, ht, rfl⟩, rfl⟩; exact hfm (htm ht)
    refine HasInessentialNeighborhood.union
      ((hKc.image_of_continuousOn (hfc.mono hKv)).image_of_continuousOn (hΦc.mono (image_subset_iff.mpr fun _ h => hfm (hKv h))))
      (((isCompact_puncturedTorus.image_of_continuousOn htc).image_of_continuousOn (hfc.mono (image_subset_iff.mpr htm))).image_of_continuousOn
        (hΦc.mono hfpt_W))
      ?_ (ih hS) ?_
    · rw [← hΦi.image_inter (image_subset_iff.mpr fun _ h => hfm (hKv h)) hfpt_W,
          ← hfi.image_inter hKv (image_subset_iff.mpr htm)]
      have hKinter : K ∩ C.torusInclusion p '' puncturedTorus = C.torusInclusion p '' (diskInTorus '' unitCircleSet) := by
        ext x; constructor
        · rintro ⟨l, t, b, rfl⟩
          rcases l with ⟨x, r, d⟩ | s
          · obtain ⟨_, u, -, rfl⟩ := C.exists_circle_coordinates hp r.2 b d
            exact ⟨_, mem_image_of_mem _ u, rfl⟩
          · obtain ⟨q, t', n, m, z⟩ := mem_iUnion₂.mp s
            exact (hpS ((C.torusInclusion_eq (hS t') hp (puncturedTorus_subset_chart m)
              (puncturedTorus_subset_chart b) z).1 ▸ t')).elim
        · rintro ⟨_, ⟨x, u, rfl⟩, rfl⟩
          exact ⟨Or.inl ⟨_, C.circle_mem_puncturedDisk hp u, C.circle_identification hp u⟩,
            _, diskInTorus_mem_of_circle u, rfl⟩
      rw [hKinter]
      have hpre : IsPreconnected (C.torusInclusion p '' (diskInTorus '' unitCircleSet)) :=
        (preconnected_unitCircle.image diskInTorus continuous_diskInTorus.continuousOn).image _
          (htc.mono (image_subset_iff.mpr fun _ d => diskInTorus_mem_of_circle d))
      exact (hpre.image f (hfc.mono (by rintro _ ⟨_, ⟨_, u, rfl⟩, rfl⟩; exact htm (diskInTorus_mem_of_circle u)))).image Φ
        (hΦc.mono (by rintro _ ⟨_, ⟨_, ⟨_, u, rfl⟩, rfl⟩, rfl⟩; exact hfm (htm (diskInTorus_mem_of_circle u))))
    · rw [← image_comp f (C.torusInclusion p)]
      exact p1bStep3_puncturedTorus_hasIness hWo hVo hVW' hΦc chart hchart_eq
        (hfc.comp htc htm) (hfm.comp htm)
        (hfi.comp ((C.diffeoOn_torusInclusion hp).injOn.mono puncturedTorus_subset_chart) htm)
        (ha p hp)

/-- Single `TowerStage m` embedded in `W ⊆ ℂ²`: trivial boundary transports on `r.Outlet` imply
both `TrivialBoundaryTransport W'` on `r.surface.attachingBoundary` and `HasInessentialNeighborhood W' (Φ '' r.support)`. -/
private lemma p1bStep3_stage_hasIness
    [ChartedSpace Euc4 M]
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M} {W' : Set M}
    (hWo : IsOpen W) (hVo : IsOpen (Φ '' W)) (hVW' : Φ '' W ⊆ W')
    (hΦc : ContinuousOn Φ W) (chart : (Φ '' W) ≃ₜ W)
    (hchart_eq : ∀ z : W, Φ z.1 = (chart.symm z).1)
    {m : StageType} (r : TowerStage m) (hrW : r.support ⊆ W)
    (ha : ∀ o : r.Outlet, TrivialBoundaryTransport W' (Φ ∘ (r.outletCircle o).circle)) :
    HasInessentialNeighborhood W' (Φ '' r.support) ∧
    TrivialBoundaryTransport W' (Φ ∘ r.surface.attachingBoundary.circle) := by
  have : LocallyPathConnectedSpace M := p1bStep3_locallyPathConnected_manifold
  have hΦm : MapsTo Φ W W' := fun _ hx => hVW' (mem_image_of_mem Φ hx)
  have hsurf_W : r.surface.image ⊆ W := subset_union_left.trans hrW
  have hgen : ∀ p ∈ r.surface.sites.sites, ∀ tf : TorusFactor,
      TrivialBoundaryTransport W' (Φ ∘ r.surface.parametrization ∘ r.surface.sites.generatingCircle p tf) := by
    intro p hp tf
    by_cases hfree : IsFreeFactor m tf
    · have h1 := ha ⟨(⟨p, hp⟩, tf), hfree⟩
      simpa [TowerStage.outletCircle, FramedSurface.circle_outgoingBoundary] using h1
    · obtain ⟨hm, htf⟩ := stage_and_factor_of_not_isFreeFactor hfree
      subst hm; subst htf
      have hcap_empty : (r.cap p).sites.sites = ∅ := r.capsHaveNoSites rfl p hp
      have hcap_W : (r.cap p).image ⊆ W := by
        intro x hx
        by_cases hint : x ∈ (r.cap p).interiorImage
        · exact hrW (Or.inr ⟨rfl, p, hp, hint⟩)
        · have hb : x ∈ (r.cap p).attachingBoundary.support := by
            rw [FramedSurface.image_eq_interior_union_boundary] at hx; exact hx.resolve_left hint
          rw [(r.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq] at hb
          exact hsurf_W (r.surface.outgoingBoundary_subset_interior (⟨p, hp⟩, .first) hb).1
      have hcap_tr : TrivialBoundaryTransport W ((r.cap p).attachingBoundary.circle) :=
        (r.cap p).empty_span hcap_empty hcap_W
      have hcap_trM : TrivialBoundaryTransport W' (Φ ∘ (r.cap p).attachingBoundary.circle) :=
        hcap_tr.map hΦc hΦm
      rw [(r.boundaryMatches rfl ⟨p, hp⟩).circle_eq, FramedSurface.circle_outgoingBoundary] at hcap_trM
      exact hcap_trM
  have hsurf_iness : HasInessentialNeighborhood W' (Φ '' r.surface.image) :=
    p1bStep3_handleSites_hasIness hWo hVo hVW' hΦc chart hchart_eq r.surface.sites
      r.surface.continuousOn_parametrization (fun _ hx => hsurf_W ⟨_, hx, rfl⟩)
      r.surface.embeddingOn_parametrization.injOn hgen
  have hatt_tr : TrivialBoundaryTransport W' (Φ ∘ r.surface.attachingBoundary.circle) := by
    obtain ⟨A, _, hsub, hAW', hiness⟩ := hsurf_iness
    have hcmem (u : unitCircle) : r.surface.attachingBoundary.circle u ∈ r.surface.attachingBoundary.support :=
      r.surface.attachingBoundary.image_eq_range_circle.symm ▸ mem_range_self u
    refine ⟨⟨(hΦc.mono (r.surface.attachingBoundary_subset_image.trans hsurf_W)).comp_continuous
        r.surface.attachingBoundary.continuous_circle hcmem,
      fun u => hVW' (mem_image_of_mem Φ (hsurf_W (r.surface.attachingBoundary_subset_image (hcmem u))))⟩,
      fun H hH => ?_⟩
    refine hiness H hH ⟨(hΦc.mono (r.surface.attachingBoundary_subset_image.trans hsurf_W)).comp_continuous
        (r.surface.attachingBoundary.continuous_circle.comp continuous_parametrizeCircle)
        (fun _ => hcmem _),
      fun t => hsub (mem_image_of_mem Φ (r.surface.attachingBoundary_subset_image (hcmem _)))⟩ ?_
    simp [circlePath]
  refine ⟨?_, hatt_tr⟩
  cases m with
  | uncapped =>
    have heq : r.support = r.surface.image := by
      ext x; simp [TowerStage.support, TowerStage.capInteriors]
    rw [heq]; exact hsurf_iness
  | partiallyCapped =>
    have hsupp_eq : r.support = r.surface.image ∪ ⋃ p ∈ r.surface.sites.sites, (r.cap p).image := by
      ext x; constructor
      · rintro (hs | ⟨-, p, hp, hi⟩)
        · exact Or.inl hs
        · exact Or.inr (mem_iUnion₂.mpr ⟨p, hp, hi.1⟩)
      · rintro (hs | hc)
        · exact Or.inl hs
        · rcases mem_iUnion₂.mp hc with ⟨p, hp, hxi⟩
          by_cases hint : x ∈ (r.cap p).interiorImage
          · exact Or.inr ⟨rfl, p, hp, hint⟩
          · have hb : x ∈ (r.cap p).attachingBoundary.support := by
              rw [FramedSurface.image_eq_interior_union_boundary] at hxi; exact hxi.resolve_left hint
            rw [(r.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq] at hb
            exact Or.inl (r.surface.outgoingBoundary_subset_interior (⟨p, hp⟩, .first) hb).1
    rw [hsupp_eq]
    suffices ∀ S : Set ScaledDisk, S.Finite → S ⊆ r.surface.sites.sites →
        HasInessentialNeighborhood W' (Φ '' (r.surface.image ∪ ⋃ p ∈ S, (r.cap p).image)) from
      this _ r.surface.sites.finite Subset.rfl
    intro S hSf
    induction S, hSf using Set.Finite.induction_on with
    | empty => simp [hsurf_iness]
    | @insert p S hpS hSf ih =>
      intro hsub
      obtain ⟨hp, hS⟩ := insert_subset_iff.mp hsub
      rw [biUnion_insert, union_comm ((r.cap p).image), ← union_assoc, image_union]
      have hcap_W (q : ScaledDisk) (hq : q ∈ r.surface.sites.sites) : (r.cap q).image ⊆ W := fun x hx =>
        hrW (hsupp_eq ▸ Or.inr (mem_iUnion₂.mpr ⟨q, hq, hx⟩))
      have hcap_iness : HasInessentialNeighborhood W' (Φ '' (r.cap p).image) :=
        p1bStep3_handleSites_hasIness hWo hVo hVW' hΦc chart hchart_eq (r.cap p).sites
          (r.cap p).continuousOn_parametrization (fun _ hx => hcap_W p hp ⟨_, hx, rfl⟩)
          (r.cap p).embeddingOn_parametrization.injOn
          (fun q hq => by rw [r.capsHaveNoSites rfl p hp] at hq; exact hq.elim)
      let K_s := r.surface.image ∪ ⋃ q ∈ S, (r.cap q).image
      have hKs_W : K_s ⊆ W := union_subset hsurf_W (iUnion₂_subset fun q hq => hcap_W q (hS hq))
      have hKs_c : IsCompact K_s := r.surface.isCompact_image.union
        (hSf.isCompact_biUnion fun q _ => (r.cap q).isCompact_image)
      have hΦi : InjOn Φ W := fun z₁ hz₁ z₂ hz₂ hEq => by
        obtain ⟨Φ_inv, _, _, hl, _⟩ := p1bStep3_chart_leftInv_cont chart hchart_eq
        rw [← hl z₁ hz₁, ← hl z₂ hz₂, hEq]
      refine HasInessentialNeighborhood.union
        (hKs_c.image_of_continuousOn (hΦc.mono hKs_W))
        ((r.cap p).isCompact_image.image_of_continuousOn (hΦc.mono (hcap_W p hp))) ?_ (ih hS) hcap_iness
      rw [← hΦi.image_inter hKs_W (hcap_W p hp)]
      have hinter : K_s ∩ (r.cap p).image = (r.cap p).attachingBoundary.support := by
        ext x; constructor
        · rintro ⟨hK, hcp⟩
          by_contra hnb
          have hint : x ∈ (r.cap p).interiorImage := ⟨hcp, hnb⟩
          rcases hK with hs | hcs
          · exact disjoint_left.mp (r.disjointFromSurface rfl p hp) hs hint
          · rcases mem_iUnion₂.mp hcs with ⟨q, hqS, hcq⟩
            by_cases hqb : x ∈ (r.cap q).attachingBoundary.support
            · rw [(r.boundaryMatches rfl ⟨q, hS hqS⟩).framedCircle_image_eq] at hqb
              exact disjoint_left.mp (r.disjointFromSurface rfl p hp)
                (r.surface.outgoingBoundary_subset_interior (⟨q, hS hqS⟩, .first) hqb).1 hint
            · exact disjoint_left.mp (r.disjointCaps rfl (hS hqS) hp (fun h => hpS (h ▸ hqS)))
                ⟨hcq, hqb⟩ hint
        · intro hb
          refine ⟨Or.inl ?_, (r.cap p).attachingBoundary_subset_image hb⟩
          rw [(r.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq] at hb
          exact (r.surface.outgoingBoundary_subset_interior (⟨p, hp⟩, .first) hb).1
      rw [hinter]
      exact (FramedCircle.isPreconnected_image _).image Φ
        (hΦc.mono ((r.cap p).attachingBoundary_subset_image.trans (hcap_W p hp)))

/-- **Intrinsic `π₁`-Nullity of Any Embedded Capped OAI Tower (`p1bStep3_tower_hasInessentialNeighborhood`)**:
If `T : Tower` is admissible, embedded via `(W, Φ, chart)` into open `W' ⊆ M`, and every terminal
circle `Φ ∘ (T.terminalBoundary t).circle` bounds a continuous `ClosedD2 → M` disk in `W'`, then
`Φ '' T.support` admits an open neighborhood `U_in ⊆ Φ '' W ⊆ W'` with `InessentialIn W' U_in`! -/
theorem p1bStep3_tower_hasInessentialNeighborhood
    [ChartedSpace Euc4 M]
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M} {W' : Set M}
    (hWo : IsOpen W) (hVo : IsOpen (Φ '' W)) (hVW' : Φ '' W ⊆ W')
    (hΦc : ContinuousOn Φ W) (chart : (Φ '' W) ≃ₜ W)
    (hchart_eq : ∀ z : W, Φ z.1 = (chart.symm z).1)
    {T : Tower} (hT_adm : T.Admissible) (hT_W : T.support ⊆ W)
    (hTerm : ∀ t : T.Terminal, ∃ F : C(ClosedD2, M),
      range F ⊆ W' ∧ ∀ z : BoundaryS1, F (boundaryS1ToD2 z) =
        Φ ((T.terminalBoundary t).chart (complexToEuc2CLE_A8.symm z.1, 0))) :
    HasInessentialNeighborhood W' (Φ '' T.support) ∧
    TrivialBoundaryTransport W' (Φ ∘ T.attachingBoundary.circle) := by
  classical
  have : LocallyPathConnectedSpace M := p1bStep3_locallyPathConnected_manifold
  have hΦi : InjOn Φ W := fun z₁ hz₁ z₂ hz₂ hEq => by
    obtain ⟨Φ_inv, _, _, hl, _⟩ := p1bStep3_chart_leftInv_cont chart hchart_eq
    rw [← hl z₁ hz₁, ← hl z₂ hz₂, hEq]
  induction T with
  | terminal g =>
    obtain ⟨F, hFW', hFb⟩ := hTerm ()
    let d : ℂ → M := fun z =>
      if hz : z ∈ closedUnitDisk then
        F ⟨complexToEuc2CLE_A8 z, by rw [mem_closedBall_zero_iff, complexToEuc2CLE_A8_norm]; exact mem_closedUnitDisk_iff.mp hz⟩
      else F ⟨0, mem_closedBall_self zero_le_one⟩
    have hdc : ContinuousOn d closedUnitDisk := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : closedUnitDisk.domRestrict d = fun z : closedUnitDisk =>
          F ⟨complexToEuc2CLE_A8 z.1, by rw [mem_closedBall_zero_iff, complexToEuc2CLE_A8_norm]; exact mem_closedUnitDisk_iff.mp z.2⟩ := by
        funext z; change d z.1 = _; dsimp only [d]; exact dite_eq_left z.2
      rw [hEq]
      exact F.continuous.comp ((complexToEuc2CLE_A8.continuous.comp continuous_subtype_val).subtype_mk _)
    have hdm : MapsTo d closedUnitDisk W' := fun z hz => by
      dsimp only [d]; rw [dite_eq_left hz]; exact hFW' (mem_range_self _)
    have hdb : restrictedFamily d = Φ ∘ g.circle := by
      funext u
      have hu : u.1 ∈ closedUnitDisk := circle_mem_closedDisk u
      change d u.1 = Φ (g.chart (u.1, 0))
      dsimp only [d]; rw [dite_eq_left hu]
      let zS : BoundaryS1 := ⟨complexToEuc2CLE_A8 u.1,
        mem_sphere_zero_iff_norm.mpr (by rw [complexToEuc2CLE_A8_norm]; exact unitSphere.unit u)⟩
      have h1 := hFb zS
      simpa [zS, boundaryS1ToD2, ContinuousLinearEquiv.symm_apply_apply, Tower.terminalBoundary] using h1
    have htr : TrivialBoundaryTransport W' (Φ ∘ g.circle) :=
      hdb ▸ TrivialBoundaryTransport.of_disk_restriction hdm hdc
    refine ⟨?_, htr⟩
    rw [Tower.support, g.image_eq_range_circle]
    exact p1bStep3_circle_hasIness hWo hVo hVW' hΦc chart hchart_eq
      g.continuous_circle g.injective_circle (g.image_eq_range_circle ▸ hT_W) htr
  | attach r h ih =>
    have hchild (o : r.Outlet) := ih o (hT_adm.sub o) ((Tower.child_subset h o).trans hT_W)
      (fun u => hTerm ⟨o, u⟩)
    have hr_res := p1bStep3_stage_hasIness hWo hVo hVW' hΦc chart hchart_eq r
      ((Tower.stage h).trans hT_W) (fun o => by
        rw [← (hT_adm.entry o).circle_eq]; exact (hchild o).2)
    refine ⟨?_, hr_res.2⟩
    rw [Tower.support]
    have : Finite r.Outlet := inferInstance
    suffices ∀ S : Set r.Outlet, S.Finite →
        HasInessentialNeighborhood W' (Φ '' (r.support ∪ ⋃ o ∈ S, (h o).support)) by
      have h1 := this univ finite_univ
      simpa using h1
    intro S hSf
    induction S, hSf using Set.Finite.induction_on with
    | empty => simp [hr_res.1]
    | @insert o S hoS hSf ihS =>
      rw [biUnion_insert, union_comm ((h o).support), ← union_assoc, image_union]
      let K_s := r.support ∪ ⋃ o' ∈ S, (h o').support
      have hKs_W : K_s ⊆ W := union_subset ((Tower.stage h).trans hT_W)
        (iUnion₂_subset fun o' _ => (Tower.child_subset h o').trans hT_W)
      have hKs_c : IsCompact K_s := r.compact_support.union
        (hSf.isCompact_biUnion fun o' _ => (h o').compact_support)
      have ho_W : (h o).support ⊆ W := (Tower.child_subset h o).trans hT_W
      refine HasInessentialNeighborhood.union
        (hKs_c.image_of_continuousOn (hΦc.mono hKs_W))
        ((h o).compact_support.image_of_continuousOn (hΦc.mono ho_W)) ?_ ihS (hchild o).1
      rw [← hΦi.image_inter hKs_W ho_W]
      have hinter : K_s ∩ (h o).support = (h o).attachingBoundary.support := by
        ext x; constructor
        · rintro ⟨hK, hxo⟩
          rcases hK with hr | hcs
          · have hmem : x ∈ r.support ∩ (h o).support := ⟨hr, hxo⟩
            rwa [hT_adm.contact o] at hmem
          · rcases mem_iUnion₂.mp hcs with ⟨o', ho'S, hxo'⟩
            have hne : o' ≠ o := fun heq => hoS (heq ▸ ho'S)
            have hsub := hT_adm.sibling_inter_subset (i := o') (j := o) hne ⟨hxo', hxo⟩
            exact hT_adm.contact o ▸ ⟨hsub, hxo⟩
        · intro hb
          have hmem : x ∈ r.support ∩ (h o).support := (hT_adm.contact o).symm ▸ hb
          exact ⟨Or.inl hmem.1, hmem.2⟩
      rw [hinter]
      exact (FramedCircle.isPreconnected_image _).image Φ
        (hΦc.mono ((hT_adm.contact o ▸ inter_subset_right).trans ho_W))

/-- Extract a continuous `ClosedD2 → M` disk fill inside `W'` for ANY `FramedCircle g`
whose `Φ`-image lies in `U_in` with `InessentialIn W' U_in`. -/
theorem p1bStep3_exists_continuousFill_of_inessential
    {W' U_in : Set M} (hiness : InessentialIn W' U_in) (hUW' : U_in ⊆ W')
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hΦc : ContinuousOn Φ W) (g : FramedCircle)
    (hgW : g.support ⊆ W) (hgU : Φ '' g.support ⊆ U_in) :
    ∃ F : C(ClosedD2, M),
      range F ⊆ W' ∧
      ∀ z : BoundaryS1, F (boundaryS1ToD2 z) =
        Φ (g.chart (complexToEuc2CLE_A8.symm z.1, 0)) := by
  have htr : TrivialBoundaryTransport W' (Φ ∘ g.circle) := by
    have hcont : Continuous (Φ ∘ g.circle) :=
      (hΦc.mono (g.image_eq_range_circle ▸ hgW)).comp_continuous g.continuous_circle (fun u => mem_range_self u)
    refine ⟨⟨hcont, fun u => hUW' (hgU (mem_image_of_mem Φ (g.image_eq_range_circle ▸ mem_range_self u)))⟩,
      fun H hH => ?_⟩
    exact hiness H hH ⟨hcont.comp continuous_parametrizeCircle,
      fun t => hgU (mem_image_of_mem Φ (g.image_eq_range_circle ▸ mem_range_self _))⟩ (by simp [circlePath])
  obtain ⟨d, hd⟩ := htr.exists_spanningDisk
  let F : C(ClosedD2, M) :=
    { toFun := fun u => d (complexToEuc2CLE_A8.symm u.1)
      continuous_toFun := hd.continuousOn.comp_continuous
        (complexToEuc2CLE_A8.symm.continuous.comp continuous_subtype_val)
        (fun u => mem_closedUnitDisk_iff.mpr (by rw [complexToEuc2CLE_A8_symm_norm]; exact mem_closedBall_zero_iff.mp u.2)) }
  refine ⟨F, ?_, fun z => ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact hd.mapsTo (mem_closedUnitDisk_iff.mpr (by
      rw [complexToEuc2CLE_A8_symm_norm]; exact mem_closedBall_zero_iff.mp u.2))
  · let u : unitCircle := ⟨complexToEuc2CLE_A8.symm z.1,
      mem_sphere_zero_iff_norm.mpr (by rw [complexToEuc2CLE_A8_symm_norm]; exact mem_sphere_zero_iff_norm.mp z.2)⟩
    exact congrFun hd.boundary_eq u

end IntrinsicPi1Nullity

/-! ## Section 2 — Single-Stage Stage-6 Gauge Twisting (Non-Spin Safe!) -/

section Stage6GaugeTwist

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Precompose a single Stage-6 local chart `(W_st, Φ_st)` by `l4BodyPush_surfaceGauge_openDiffeo`
realizing ANY prescribed integer degree vector `m : ScaledDisk → ℤ` on all `.second` circles of `st`,
fixing `st.support` pointwise and fixing germs near `attachingBoundary` and every `.first` cap! -/
theorem p1bStep3_twist_single_stage6_chart
    (st : TowerStage .partiallyCapped)
    {W_st : Set complexTwoSpace} {Φ_st : complexTwoSpace → M}
    (hWo : IsOpen W_st) (hSuppW : st.support ⊆ W_st)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_st W_st)
    (hΦ_inj : InjOn Φ_st W_st)
    (hΦ_bij : ∀ z ∈ W_st, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_st z) ∘ Φ_st) z))
    (m : ScaledDisk → ℤ) :
    ∃ (W_tw : Set complexTwoSpace) (Φ_tw : complexTwoSpace → M)
      (h : st.surface.sites.ambientSurface → unitCircle) (hh : Continuous h),
      IsOpen W_tw ∧ W_tw ⊆ W_st ∧ st.support ⊆ W_tw ∧
      Φ_tw '' W_tw ⊆ Φ_st '' W_st ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_tw W_tw ∧
      InjOn Φ_tw W_tw ∧
      (∀ z ∈ W_tw, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_tw z) ∘ Φ_tw) z)) ∧
      EqOn Φ_tw Φ_st st.support ∧
      Φ_tw =ᶠ[𝓝ˢ st.surface.attachingBoundary.support] Φ_st ∧
      (∀ p ∈ st.surface.sites.sites, Φ_tw =ᶠ[𝓝ˢ (st.cap p).image] Φ_st) ∧
      (∀ p ∈ st.surface.sites.sites, h ∘ st.surface.sites.generatingCircle p .second =
        l4BodyPush_localizedCirclePow (m p)) ∧
      (∀ p : st.surface.sites.sites,
        (Φ_tw ∘ (st.surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
          (Φ_st ∘ st.surface.chart ∘ swarmNormalGauge h hh ∘
            st.surface.sites.outletChart p.1 .second 1)) := by
  obtain ⟨h, hsm, hgen, hbase, hfirst⟩ := l4BodyPush_stage3_handleGauge st.surface.sites m
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun v => (hsm v).continuousAt
  obtain ⟨W_tw, Ψ, Ψ_inv, hWtw_o, hWtw_sub, hSupp_tw, hΨ_m, _, hLeft, _, hΨ_cd, _, hΨ_bij,
      hΨ_fix, _, hΨ_att, hΨ_cap, hΨ_sec⟩ :=
    l4BodyPush_surfaceGauge_openDiffeo st h hsm hbase hfirst
      hWo isCompact_empty hSuppW (empty_subset _) (empty_disjoint _)
  let Φ_tw : complexTwoSpace → M := Φ_st ∘ Ψ
  have hImg : Φ_tw '' W_tw ⊆ Φ_st '' W_st := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨Ψ z, hWtw_sub (hΨ_m hz), rfl⟩
  have hcd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_tw W_tw :=
    hΦ_cd.comp hΨ_cd.contMDiffOn (fun z hz => hWtw_sub (hΨ_m hz))
  have hinj : InjOn Φ_tw W_tw := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := hΦ_inj (hWtw_sub (hΨ_m hz₁)) (hWtw_sub (hΨ_m hz₂)) hEq
    rw [← hLeft hz₁, ← hLeft hz₂, h1]
  have hbij : ∀ z ∈ W_tw, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_tw z) ∘ Φ_tw) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (Φ_st (Ψ z)) ∘ Φ_st) (Ψ z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ_st (Ψ z))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (Ψ z)
          (hΦ_cd.contMDiffAt (hWo.mem_nhds (hWtw_sub (hΨ_m hz)))))).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ Ψ z := (hΨ_cd.contDiffAt (hWtw_o.mem_nhds hz)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (Φ_st (Ψ z)) ∘ Φ_st) ∘ Ψ) z)
    rw [(hd1.hasFDerivAt.comp z hd2.hasFDerivAt).fderiv]
    exact (hΦ_bij (Ψ z) (hWtw_sub (hΨ_m hz))).comp (hΨ_bij z hz)
  refine ⟨W_tw, Φ_tw, h, hh, hWtw_o, hWtw_sub, subset_union_left.trans hSupp_tw, hImg, hcd, hinj, hbij,
    fun z hz => by dsimp only [Φ_tw, comp_apply]; rw [hΨ_fix z (Or.inl hz)],
    hΨ_att.fun_comp Φ_st, fun p hp => (hΨ_cap p hp).fun_comp Φ_st, hgen,
    fun p => (hΨ_sec hh p).fun_comp Φ_st⟩

end Stage6GaugeTwist

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_tower_hasInessentialNeighborhood
#print axioms Poincare4DModern.Core.p1bStep3_exists_continuousFill_of_inessential
#print axioms Poincare4DModern.Core.p1bStep3_twist_single_stage6_chart
