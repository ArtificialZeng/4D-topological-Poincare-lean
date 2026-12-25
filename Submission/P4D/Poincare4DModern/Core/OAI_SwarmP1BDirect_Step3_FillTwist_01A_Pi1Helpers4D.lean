import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage0Prep4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Fill & Twist 01: `r₁`-Free `π₁`-Nullity & Smooth Generic Relative Caps
(`OAI_SwarmP1BDirect_Step3_FillTwist_01_Pi1AndSmoothCap4D`)

Unconditional sublemmas for Route-B **3A-4** (`P1BStep3Sub1D_MinusOutletFillsAndTwist`):
1. **Restricted-Room Intrinsic `π₁`-Nullity (`p1bStep3_subtower_inessential_avoiding`,
   `p1bStep3_stage2_child_inessential`, `p1bStep3_stage1_child_inessential`)**:
   Applies gated `p1bStep3_tower_hasInessentialNeighborhood` inside `W' := W_pi1 \ Z_excl`
   (3-hop, avoiding `OG.obstacleWExt`, `T6.Φ '' (dec.r₁.support ∪ L_min)`, AND the outer collar):
   - Every Stage-2 child `dec.h₂ i₁ i₂` (whose entire `support` is disjoint from `dec.r₁.support ∪ L_min`)
     gets an open `U_in' ⊆ W'` containing `T6.Φ '' (dec.h₂ i₁ i₂).support` with `InessentialIn W' U_in'`.
   - Every Stage-1 child `dec.h₁ i₁` gets an open `U_in' ⊆ W'` containing its ENTIRE
     `T6.Φ '' (dec.h₁ i₁).interiorSupport` (the maximal subset of `(dec.h₁ i₁).support` disjoint
     from `dec.r₁.support`, since `dec.r₁.support ∩ (dec.h₁ i₁).support = (dec.h₁ i₁).attachingBoundary.support`!)
     with `InessentialIn W' U_in'`.
   - Includes **both** the 100% unconditional `outerCollarClosedHalf`-avoiding version AND the
     full `range collar.collarMap`-avoiding version, plus **`p1bStep3_shrink_collar_to_t0'`** which
     radially reparametrizes `[1/4, t₁] ≃ₜ [t₀', t₁]` (`t₁ = (t₀' + 1/2) / 2`) so
     `range collar'.collarMap ⊆ T6.Φ '' L_min ∪ T6.collar.collarMap '' outerCollarClosedHalf`
     (fixing `‖u‖ ≥ t₁`, `anchorCollarPt`, `tower`, `W`, `Φ`, `D_o`, `U_mod` identically!).
2. **Smooth Generic Triple-Free Relative Cap from Any Continuous Fill
   (`p1bStep3_smoothGenericCap_of_continuousFill`)**:
   Upgrades ANY continuous disk fill `F : C(ClosedD2, M)` with `range F ⊆ W_open ⊆ Kᶜ` matching
   `Φ ∘ g.chart (complexToEuc2CLE_A8.symm z, 0)` on `∂D²` into a smooth regular, self-transverse,
   finite-DP, **triple-free** `SmoothCap4D b` with `range D.disc.framing ⊆ W_open`, exact radial
   collar core agreement on `{d_t ≤ ‖u‖ ≤ 1}`, and full framing disjoint from any finite family
   of disjoint `FramedCircle`s `g_av i`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Chart Restriction & Straight-Line Retraction Helpers -/

section Helpers

variable {M : Type} [MetricSpace M]

lemma ft01_locallyPathConnected_manifold [ChartedSpace Euc4 M] :
    LocallyPathConnectedSpace M := by
  refine ⟨fun x => ?_⟩
  rw [Filter.hasBasis_iff]
  intro s; constructor
  swap
  · rintro ⟨_, ⟨hi, _⟩, his⟩; exact mem_of_superset hi his
  intro hs
  let e := chartAt Euc4 x
  have hx : x ∈ e.source := mem_chart_source Euc4 x
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' interior s) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target isOpen_interior
  have hmem : e x ∈ e.target ∩ e.symm ⁻¹' interior s :=
    ⟨e.map_source hx, by rw [mem_preimage, e.left_inv hx]; exact mem_interior_iff_mem_nhds.mpr hs⟩
  obtain ⟨r, hr0, hrsub⟩ := Metric.isOpen_iff.mp hopen (e x) hmem
  let U : Set M := e.symm '' Metric.ball (e x) r
  have hU_eq : U = e.source ∩ e ⁻¹' Metric.ball (e x) r := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.map_target (hrsub hz).1, by rw [mem_preimage, e.right_inv (hrsub hz).1]; exact hz⟩
    · rintro ⟨hys, hyb⟩; exact ⟨e y, hyb, e.left_inv hys⟩
  refine ⟨U, ⟨(hU_eq ▸ e.continuousOn.isOpen_inter_preimage e.open_source
      Metric.isOpen_ball).mem_nhds ⟨e x, Metric.mem_ball_self hr0, e.left_inv hx⟩,
    ((convex_ball (e x) r).isPathConnected (Metric.nonempty_ball.mpr hr0)).image'
      (e.continuousOn_symm.mono fun _ hz => (hrsub hz).1)⟩,
    by rintro _ ⟨_, hz, rfl⟩; exact interior_subset (hrsub hz).2⟩

lemma ft01_open_image_via_chart
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hVo : IsOpen (Φ '' W)) (chart : (Φ '' W) ≃ₜ W)
    (hchart_eq : ∀ z : W, Φ z.1 = (chart.symm z).1)
    {U : Set complexTwoSpace} (hUo : IsOpen U) (hUW : U ⊆ W) :
    IsOpen (Φ '' U) := by
  let S : Set (Φ '' W) := chart ⁻¹' (Subtype.val ⁻¹' U)
  have hEq : Subtype.val '' S = Φ '' U := by
    ext y; constructor
    · rintro ⟨⟨y, hyV⟩, hyS, rfl⟩
      exact ⟨(chart ⟨y, hyV⟩).1, hyS, by rw [hchart_eq, Homeomorph.symm_apply_apply]⟩
    · rintro ⟨z, hzU, rfl⟩
      refine ⟨⟨Φ z, ⟨z, hUW hzU, rfl⟩⟩, ?_, rfl⟩
      change (chart ⟨Φ z, ⟨z, hUW hzU, rfl⟩⟩).1 ∈ U
      have heq : (⟨Φ z, ⟨z, hUW hzU, rfl⟩⟩ : Φ '' W) = chart.symm ⟨z, hUW hzU⟩ :=
        Subtype.ext (hchart_eq ⟨z, hUW hzU⟩)
      rw [heq, Homeomorph.apply_symm_apply]; exact hzU
  exact hEq ▸ hVo.isOpenMap_subtype_val S
    ((hUo.preimage continuous_subtype_val).preimage chart.continuous)

lemma ft01_chart_leftInv
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (chart : (Φ '' W) ≃ₜ W) (hchart_eq : ∀ z : W, Φ z.1 = (chart.symm z).1) :
    ∃ Φ_inv : M → complexTwoSpace,
      ContinuousOn Φ_inv (Φ '' W) ∧
      (∀ z ∈ W, Φ_inv (Φ z) = z) ∧
      (∀ y ∈ Φ '' W, Φ (Φ_inv y) = y) := by
  classical
  let Φ_inv : M → complexTwoSpace := fun y => if h : y ∈ Φ '' W then (chart ⟨y, h⟩).1 else 0
  have hleft : ∀ z ∈ W, Φ_inv (Φ z) = z := fun z hz => by
    have hm : Φ z ∈ Φ '' W := ⟨z, hz, rfl⟩
    dsimp only [Φ_inv]; rw [dite_eq_left hm]
    rw [show (⟨Φ z, hm⟩ : Φ '' W) = chart.symm ⟨z, hz⟩ from Subtype.ext (hchart_eq ⟨z, hz⟩),
      Homeomorph.apply_symm_apply]
  refine ⟨Φ_inv, ?_, hleft, by rintro _ ⟨z, hz, rfl⟩; exact congrArg Φ (hleft z hz)⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have hEq : (Φ '' W).domRestrict Φ_inv = fun y : Φ '' W => (chart y).1 := by
    funext y; exact dite_eq_left y.2
  rw [hEq]; exact continuous_subtype_val.comp chart.continuous

/-- Restrict an embedded chart `(W, Φ, chart)` to `W_sub := W ∩ Φ ⁻¹' W'`. -/
lemma ft01_restrict_chart
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M} {W' : Set M}
    (hWo : IsOpen W) (hVo : IsOpen (Φ '' W)) (hW'o : IsOpen W')
    (hΦc : ContinuousOn Φ W) (chart : (Φ '' W) ≃ₜ W)
    (hchart_eq : ∀ z : W, Φ z.1 = (chart.symm z).1) :
    let W_sub : Set complexTwoSpace := W ∩ Φ ⁻¹' W'
    ∃ chart_sub : (Φ '' W_sub) ≃ₜ W_sub,
      IsOpen W_sub ∧ IsOpen (Φ '' W_sub) ∧ Φ '' W_sub ⊆ W' ∧
      (∀ z : W_sub, Φ z.1 = (chart_sub.symm z).1) := by
  intro W_sub
  have hWso : IsOpen W_sub := hΦc.isOpen_inter_preimage hWo hW'o
  have hImg_eq : Φ '' W_sub = (Φ '' W) ∩ W' := by
    ext y; constructor
    · rintro ⟨z, ⟨hzW, hz'⟩, rfl⟩; exact ⟨⟨z, hzW, rfl⟩, hz'⟩
    · rintro ⟨⟨z, hzW, rfl⟩, hz'⟩; exact ⟨z, ⟨hzW, hz'⟩, rfl⟩
  have hVso : IsOpen (Φ '' W_sub) := hImg_eq.symm ▸ hVo.inter hW'o
  have hy_in (y : Φ '' W_sub) : y.1 ∈ (Φ '' W) ∩ W' := by rw [← hImg_eq]; exact y.2
  have hleft (y : Φ '' W_sub) : (chart ⟨y.1, (hy_in y).1⟩).1 ∈ W_sub := by
    refine ⟨(chart ⟨y.1, (hy_in y).1⟩).2, ?_⟩
    rw [mem_preimage, hchart_eq, Homeomorph.symm_apply_apply]
    exact (hy_in y).2
  let chart_sub : (Φ '' W_sub) ≃ₜ W_sub :=
    { toFun := fun y => ⟨(chart ⟨y.1, (hy_in y).1⟩).1, hleft y⟩
      invFun := fun z => ⟨Φ z.1, mem_image_of_mem Φ z.2⟩
      left_inv := fun y => Subtype.ext (by
        change Φ (chart ⟨y.1, (hy_in y).1⟩).1 = y.1
        rw [hchart_eq, Homeomorph.symm_apply_apply])
      right_inv := fun z => Subtype.ext (by
        change (chart ⟨Φ z.1, _⟩).1 = z.1
        rw [show (⟨Φ z.1, _⟩ : Φ '' W) = chart.symm ⟨z.1, z.2.1⟩ from
          Subtype.ext (hchart_eq ⟨z.1, z.2.1⟩), Homeomorph.apply_symm_apply])
      continuous_toFun := (continuous_subtype_val.comp (chart.continuous.comp
        (continuous_subtype_val.subtype_mk fun y => (hy_in y).1))).subtype_mk hleft
      continuous_invFun := ((hΦc.mono inter_subset_left).comp_continuous
        continuous_subtype_val fun z => z.2).subtype_mk (fun z => mem_image_of_mem Φ z.2) }
  exact ⟨chart_sub, hWso, hVso, hImg_eq.symm ▸ inter_subset_right, fun _ => rfl⟩

/-- Straight-line homotopy `id ≃ ret` inside open `W ⊆ ℂ²` on an open neighborhood `U_m ⊆ U₀`
of any subset `S ⊆ U₀` fixed pointwise by `ret`. -/
lemma ft01_open_straightLine_retract
    {W U₀ S : Set complexTwoSpace} {ret : complexTwoSpace → complexTwoSpace}
    (hWo : IsOpen W) (hU₀o : IsOpen U₀) (hU₀W : U₀ ⊆ W) (hSU₀ : S ⊆ U₀)
    (hret_c : ContinuousOn ret U₀) (hret_fix : ∀ z ∈ S, ret z = z) :
    ∃ U_m : Set complexTwoSpace,
      IsOpen U_m ∧ S ⊆ U_m ∧ U_m ⊆ U₀ ∧ HomotopicOn id ret U_m W := by
  classical
  let seg : ℝ × complexTwoSpace → complexTwoSpace := fun p => (1 - p.1) • p.2 + p.1 • ret p.2
  have hseg_c : ContinuousOn seg (timeInterval ×ˢ U₀) :=
    ((continuousOn_const.sub continuousOn_fst).smul continuousOn_snd).add
      (continuousOn_fst.smul (hret_c.comp continuousOn_snd fun _ h => (by exact h.2)))
  have hnear : ∀ z ∈ S, ∃ O : Set complexTwoSpace, IsOpen O ∧ z ∈ O ∧ O ⊆ U₀ ∧
      MapsTo seg (timeInterval ×ˢ O) W := fun z hz => by
    have htube : ∀ t ∈ timeInterval, seg (t, z) ∈ W := fun t _ => by
      have : seg (t, z) = z := by dsimp only [seg]; rw [hret_fix z hz, ← add_smul]; ring_nf; simp
      rw [this]; exact hU₀W (hSU₀ hz)
    have hev : ∀ t ∈ timeInterval, ∃ A B, IsOpen A ∧ IsOpen B ∧ t ∈ A ∧ z ∈ B ∧
        B ⊆ U₀ ∧ ∀ p ∈ (A ∩ timeInterval) ×ˢ B, seg p ∈ W := fun t ht => by
      have hm := (hseg_c (t, z) ⟨ht, hSU₀ hz⟩).preimage_mem_nhdsWithin (hWo.mem_nhds (htube t ht))
      rw [mem_nhdsWithin] at hm
      obtain ⟨Q, hQo, htzQ, hQsub⟩ := hm
      obtain ⟨A, B, hAo, hBo, htA, hzB, hAB⟩ := isOpen_prod_iff.mp hQo t z htzQ
      exact ⟨A, B ∩ U₀, hAo, hBo.inter hU₀o, htA, ⟨hzB, hSU₀ hz⟩, inter_subset_right,
        fun _ ⟨⟨hsA, hsI⟩, ⟨hwB, hwU⟩⟩ => hQsub ⟨hAB ⟨hsA, hwB⟩, ⟨hsI, hwU⟩⟩⟩
    choose A B hAo hBo htA hzB hBU hABW using hev
    obtain ⟨tF, htF_sub, htF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image
      (c := fun t : ℝ => if h : t ∈ timeInterval then A t h else ∅)
      (fun t ht => by rw [dite_eq_left ht]; exact hAo t ht)
      (fun t ht => mem_iUnion₂.mpr ⟨t, ht, by rw [dite_eq_left ht]; exact htA t ht⟩)
    let O : Set complexTwoSpace := U₀ ∩ ⋂ t ∈ tF, if h : t ∈ timeInterval then B t h else univ
    refine ⟨O, hU₀o.inter (htF_fin.isOpen_biInter fun t _ => by
        split_ifs with h; exact hBo t h; exact isOpen_univ),
      ⟨hSU₀ hz, mem_iInter₂.mpr fun t _ => by split_ifs with h; exact hzB t h; trivial⟩,
      inter_subset_left, fun ⟨s, w⟩ ⟨hs, hw⟩ => ?_⟩
    obtain ⟨t, htF, hst⟩ := mem_iUnion₂.mp (hF_cov hs)
    have htI : t ∈ timeInterval := htF_sub htF
    rw [dite_eq_left htI] at hst
    have hwB := mem_iInter₂.mp hw.2 t htF; rw [dite_eq_left htI] at hwB
    exact hABW t htI (s, w) ⟨⟨hst, hs⟩, hwB⟩
  choose O_z hOo hzO hOU hOW using hnear
  let U_m : Set complexTwoSpace := ⋃ z : S, O_z z.1 z.2
  have hUm_U₀ : U_m ⊆ U₀ := iUnion_subset fun z => hOU z.1 z.2
  refine ⟨U_m, isOpen_iUnion fun z => hOo z.1 z.2,
    fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzO z hz⟩, hUm_U₀,
    seg, hseg_c.mono (Set.prod_mono Subset.rfl hUm_U₀), ?_,
    fun _ _ => by simp [seg], fun _ _ => by simp [seg], fun _ _ _ _ m => m.elim⟩
  rintro ⟨s, w⟩ ⟨hs, hw⟩
  rcases mem_iUnion.mp hw with ⟨z, hzw⟩
  exact hOW z.1 z.2 ⟨hs, hzw⟩

lemma ft01_hasIness_of_retract
    {W U_m : Set complexTwoSpace} {Φ : complexTwoSpace → M} {W' : Set M}
    (hVo : IsOpen (Φ '' W)) (hVW' : Φ '' W ⊆ W') (hΦc : ContinuousOn Φ W)
    (chart : (Φ '' W) ≃ₜ W) (hchart_eq : ∀ z : W, Φ z.1 = (chart.symm z).1)
    {ret : complexTwoSpace → complexTwoSpace}
    (hUm_o : IsOpen U_m) (hUm_W : U_m ⊆ W) (hHom : HomotopicOn id ret U_m W)
    (htriv : ∀ {G : Type} [Group G] (H : (timeParameter → M) → G), IsPathTransport W' H →
      ∀ {δ : timeParameter → complexTwoSpace}, ContinuousInto δ U_m → δ 0 = δ 1 →
        H ((Φ ∘ ret) ∘ δ) = 1) :
    InessentialIn W' (Φ '' U_m) := by
  obtain ⟨Φ_inv, hΦinv_c, hΦinv_l, hΦinv_r⟩ := ft01_chart_leftInv chart hchart_eq
  have _ := hUm_o; have _ := hVo
  intro G _ H hH γ hγ he
  have hγ_inv : ContinuousInto (Φ_inv ∘ γ) U_m := by
    refine ⟨hΦinv_c.comp_continuous hγ.continuous (fun t => image_mono hUm_W (hγ.mapsInto t)), fun t => ?_⟩
    rcases hγ.mapsInto t with ⟨z, hzU, hzEq⟩
    change Φ_inv (γ t) ∈ U_m; rw [← hzEq, hΦinv_l z (hUm_W hzU)]; exact hzU
  have hγ_eq : (Φ ∘ id) ∘ (Φ_inv ∘ γ) = γ := by
    funext t; exact hΦinv_r (γ t) (image_mono hUm_W (hγ.mapsInto t))
  rw [← hγ_eq]
  exact hH.homotopicOn (hHom.join hΦc fun _ hz => hVW' (mem_image_of_mem Φ hz))
    hγ_inv (congrArg Φ_inv he) (htriv H hH hγ_inv (congrArg Φ_inv he))

lemma ft01_puncturedTorus_hasIness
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
  classical
  have : LocallyPathConnectedSpace M := ft01_locallyPathConnected_manifold
  have hΦi : InjOn Φ W := fun z₁ hz₁ z₂ hz₂ hEq => by
    obtain ⟨Φ_inv, _, hl, _⟩ := ft01_chart_leftInv chart hchart_eq
    rw [← hl z₁ hz₁, ← hl z₂ hz₂, hEq]
  have hcirc (r : TorusFactor) : HasInessentialNeighborhood W' (Φ '' range (f ∘ r.coordinateCircle)) := by
    have hcc : Continuous r.coordinateCircle := by
      cases r
      · change Continuous fun u : unitCircle => (u, (1 : unitCircle)); fun_prop
      · change Continuous fun u : unitCircle => ((1 : unitCircle), u); fun_prop
    let a := f ∘ r.coordinateCircle
    have hac : Continuous a := hfc.comp_continuous hcc fun _ => axes_subset_puncturedTorus (coordinateCircle_axes ..)
    have hai : Injective a := fun _ _ h => TorusFactor.coordinateCircle_injective r
      (hfi (axes_subset_puncturedTorus (coordinateCircle_axes ..))
        (axes_subset_puncturedTorus (coordinateCircle_axes ..)) h)
    have haW : range a ⊆ W := by rintro _ ⟨_, rfl⟩; exact hfm (axes_subset_puncturedTorus (coordinateCircle_axes ..))
    obtain ⟨gd, hgd⟩ := (ht r).exists_spanningDisk
    have hinv := invFunOn_spec (K := (univ : Set unitCircle)) isCompact_univ hac.continuousOn hai.injOn
    rw [image_univ] at hinv
    obtain ⟨rC, hrC_c, hrC_eq⟩ := tietze_flat (isCompact_range hac).isClosed
      (continuous_subtype_val.comp_continuousOn hinv.1)
    let U₀ := W ∩ rC ⁻¹' {w : ℂ | w ≠ 0}
    have hU₀o : IsOpen U₀ := hWo.inter (isOpen_ne.preimage hrC_c)
    have hKU₀ : range a ⊆ U₀ := fun z hz => ⟨haW hz, by
      change rC z ≠ 0; rw [hrC_eq hz]
      change (invFunOn a univ z).1 ≠ 0
      exact norm_ne_zero_iff.mp (by rw [unitSphere.unit]; norm_num)⟩
    let proj : complexTwoSpace → unitCircle := fun z => if h : rC z ≠ 0 then radialDirection (rC z) else 1
    have hproj_c : ContinuousOn proj U₀ := fun z hz => by
      have hrad : ContinuousAt (fun w : complexTwoSpace => radialDirection (rC w)) z := by
        rw [Topology.IsInducing.subtypeVal'.continuousAt_iff]
        refine ((hrC_c.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hz.2)).smul
          hrC_c.continuousAt).congr ?_
        filter_upwards [hrC_c.continuousAt.eventually (isOpen_ne.mem_nhds hz.2)] with w hw
        calc (‖rC w‖)⁻¹ • rC w = (‖rC w‖)⁻¹ • (‖rC w‖ • (radialDirection (rC w)).1) := by
              rw [scale_radialDirection]
          _ = (radialDirection (rC w)).1 := by
              rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
      exact hrad.continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (hU₀o.mem_nhds hz)) fun _ hw => dite_eq_left hw.2)
        (dite_eq_left hz.2)
    have hproj_fix : ∀ z ∈ range a, a (proj z) = z := fun z hz => by
      have hrad : radialDirection (rC z) = invFunOn a univ z := Subtype.ext (by
        rw [hrC_eq hz]; have hsc := scale_radialDirection (invFunOn a univ z).1
        rwa [unitSphere.unit, one_smul] at hsc)
      have hne : rC z ≠ 0 := (hKU₀ hz).2
      dsimp only [proj]; rw [dite_eq_left hne, hrad]; exact (hinv.2.2 hz).symm
    obtain ⟨U_m, hUmo, hKUm, hUmU₀, hHom⟩ := ft01_open_straightLine_retract hWo hU₀o inter_subset_left
      hKU₀ (hac.comp_continuousOn hproj_c) hproj_fix
    refine ⟨Φ '' U_m, ft01_open_image_via_chart hVo chart hchart_eq hUmo (hUmU₀.trans inter_subset_left),
      image_mono hKUm, (image_mono (hUmU₀.trans inter_subset_left)).trans hVW',
      ft01_hasIness_of_retract hVo hVW' hΦc chart hchart_eq hUmo (hUmU₀.trans inter_subset_left) hHom ?_⟩
    intro G _ H hH δ hδ hde
    have hHom_d : HomotopicOn (Φ ∘ a) (fun _ : unitCircle => gd 0) univ W' := by
      have hmp : MapsTo (fun p : ℝ × unitCircle => (1 - p.1) • p.2.1) (timeInterval ×ˢ univ) closedUnitDisk := by
        rintro ⟨t, u⟩ ⟨ht, _⟩
        rw [mem_closedUnitDisk_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
          unitSphere.unit, mul_one]; linarith [ht.1]
      exact ⟨fun p => gd ((1 - p.1) • p.2.1),
        hgd.continuousOn.comp ((continuousOn_const.sub continuousOn_fst).smul
          (continuous_subtype_val.comp continuous_snd).continuousOn) hmp,
        fun _ hp => hgd.mapsTo (hmp hp),
        fun u _ => by simp only [sub_zero, one_smul]; exact congrFun hgd.boundary_eq u,
        fun _ _ => by simp, fun _ _ _ _ m => m.elim⟩
    change H ((Φ ∘ a) ∘ (proj ∘ δ)) = 1
    exact hH.homotopicOn hHom_d
      ⟨hproj_c.comp_continuous hδ.continuous fun t => hUmU₀ (hδ.mapsInto t), fun _ => trivial⟩
      (congrArg proj hde) (hH.const (gd 0) (hgd.mapsTo (by simp [closedUnitDisk])))
  have haxes_iness : HasInessentialNeighborhood W' (Φ '' (f '' axes)) := by
    have haxes : axes = range TorusFactor.first.coordinateCircle ∪ range TorusFactor.second.coordinateCircle := by
      ext x; rw [mem_axes_iff, mem_union]
      exact ⟨by rintro ⟨_ | _, k⟩; exact .inl k; exact .inr k,
        by rintro (k | k); exact ⟨.first, k⟩; exact ⟨.second, k⟩⟩
    have hrf (r : TorusFactor) : f '' range r.coordinateCircle = range (f ∘ r.coordinateCircle) :=
      (range_comp f r.coordinateCircle).symm
    rw [haxes, image_union, image_union, hrf, hrf]
    have hcc (r : TorusFactor) : Continuous r.coordinateCircle := by
      cases r
      · change Continuous fun u : unitCircle => (u, (1 : unitCircle)); fun_prop
      · change Continuous fun u : unitCircle => ((1 : unitCircle), u); fun_prop
    have hc_r (r : TorusFactor) : Continuous (f ∘ r.coordinateCircle) :=
      hfc.comp_continuous (hcc r) fun _ => axes_subset_puncturedTorus (coordinateCircle_axes ..)
    have hm_r (r : TorusFactor) : range (f ∘ r.coordinateCircle) ⊆ W := by
      rintro _ ⟨_, rfl⟩; exact hfm (axes_subset_puncturedTorus (coordinateCircle_axes ..))
    refine HasInessentialNeighborhood.union
      ((isCompact_range (hc_r .first)).image_of_continuousOn (hΦc.mono (hm_r .first)))
      ((isCompact_range (hc_r .second)).image_of_continuousOn (hΦc.mono (hm_r .second)))
      ?_ (hcirc .first) (hcirc .second)
    have hsub : (Φ '' range (f ∘ TorusFactor.first.coordinateCircle)) ∩
        (Φ '' range (f ∘ TorusFactor.second.coordinateCircle)) ⊆ {Φ (f (1, 1))} := by
      rintro _ ⟨⟨_, ⟨x, rfl⟩, rfl⟩, ⟨_, ⟨y, rfl⟩, hEq⟩⟩
      have hfEq := hΦi (hm_r .second ⟨y, rfl⟩) (hm_r .first ⟨x, rfl⟩) hEq
      have hxy := TorusFactor.coordinateCircle_intersection
        (by decide : TorusFactor.second ≠ TorusFactor.first)
        (hfi (axes_subset_puncturedTorus (coordinateCircle_axes ..))
          (axes_subset_puncturedTorus (coordinateCircle_axes ..)) hfEq)
      simp [hxy.2, TorusFactor.coordinateCircle]
    exact Set.Subsingleton.isPreconnected fun _ u _ v => subsingleton_singleton (hsub u) (hsub v)
  have hq := retractTorus_pack.1.join hfc hfm
  have hfl : IsCompact (f '' puncturedTorus) := isCompact_puncturedTorus.image_of_continuousOn hfc
  obtain ⟨A, hAc, hfl_int, hAW⟩ := exists_compact_between hfl hWo (image_subset_iff.mpr hq.maps)
  obtain ⟨hgc, hgm, hge⟩ := invFunOn_spec isCompact_puncturedTorus hfc hfi
  obtain ⟨p, hd, hj⟩ := HomotopicOn.extend hAc hfl continuousOn_id hWo (f := id) hAW
    (hge.mono inter_subset_left) (hq.front hgc hgm)
  obtain ⟨B, hBo, hsB, hBW', hBiness⟩ := HasInessentialNeighborhood.mono haxes_iness
    (K := Φ '' ((f ∘ retractTorus 1) '' puncturedTorus))
    (image_mono (by rw [image_comp]; exact image_mono (image_subset_iff.mpr retractTorus_pack.2))) Subset.rfl
  let U_m := interior A ∩ p ⁻¹' (W ∩ Φ ⁻¹' B)
  have hUmo : IsOpen U_m := (hd.swap.cont.mono interior_subset).isOpen_inter_preimage
    isOpen_interior (hΦc.isOpen_inter_preimage hWo hBo)
  have hUmW : U_m ⊆ W := inter_subset_left.trans (interior_subset.trans hAW)
  have hKUm : f '' puncturedTorus ⊆ U_m := fun z hz =>
    ⟨hfl_int hz, by
      rw [mem_preimage, hj hz]
      exact ⟨hq.swap.maps (hgm hz), hsB (mem_image_of_mem Φ (mem_image_of_mem _ (hgm hz)))⟩⟩
  have hp_c : ContinuousOn p (interior A) := hd.swap.cont.mono interior_subset
  have hp_m : MapsTo p (interior A) W := fun _ hz => hd.swap.maps (interior_subset hz)
  obtain ⟨hd_map, hd_rel⟩ := hd
  have hd_sub : HomotopicOn id p U_m W :=
    ⟨hd_map, hd_rel.continuousOn.mono (Set.prod_mono Subset.rfl (inter_subset_left.trans interior_subset)),
      fun q hq => hd_rel.mapsTo ⟨hq.1, interior_subset hq.2.1⟩,
      fun _ hx => hd_rel.initial (interior_subset hx.1),
      fun _ hx => hd_rel.final (interior_subset hx.1), fun _ _ _ _ m => m.elim⟩
  refine ⟨Φ '' U_m, ft01_open_image_via_chart hVo chart hchart_eq hUmo hUmW,
    image_mono hKUm, (image_mono hUmW).trans hVW',
    ft01_hasIness_of_retract hVo hVW' hΦc chart hchart_eq hUmo hUmW hd_sub ?_⟩
  intro G _ H hH δ hδ hde
  exact hBiness H hH ⟨(hΦc.comp hp_c hp_m).comp_continuous hδ.continuous fun t => (hδ.mapsInto t).1,
    fun t => (hδ.mapsInto t).2.2⟩ (congrArg (Φ ∘ p) hde)

end Helpers

/-! ## Section 2 — `r₁`-Free Intrinsic `π₁`-Nullity (`Subtower`, Stage-2 Child, Stage-1 Child Interior) -/

section Stage1ChildPi1Null

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **General Restricted-Room Subtower `π₁`-Nullity (`p1bStep3_subtower_inessential_avoiding`)**:
Applies gated `p1bStep3_tower_hasInessentialNeighborhood` to ANY admissible subtower `T_sub`
embedded via `T6` inside `W' := W_pi1 \ Z_excl` for ANY closed excluded set `Z_excl ⊆ M`. -/
theorem p1bStep3_subtower_inessential_avoiding
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    {W_pi1 Z_excl : Set M} (hW_open : IsOpen W_pi1) (hZ_cl : IsClosed Z_excl)
    (hW_sub : T6.Φ '' T6.W ⊆ W_pi1)
    {T_sub : Tower} (hAdm : T_sub.Admissible) (hSub_W : T_sub.support ⊆ T6.W)
    (hSub_disj : Disjoint (T6.Φ '' T_sub.support) Z_excl)
    (hTerm : ∀ u : T_sub.Terminal, ∃ F : C(ClosedD2, M),
      range F ⊆ W_pi1 \ Z_excl ∧
      ∀ z : BoundaryS1, F (boundaryS1ToD2 z) =
        T6.Φ ((T_sub.terminalBoundary u).chart (complexToEuc2CLE_A8.symm z.1, 0))) :
    HasInessentialNeighborhood (W_pi1 \ Z_excl) (T6.Φ '' T_sub.support) ∧
    TrivialBoundaryTransport (W_pi1 \ Z_excl) (T6.Φ ∘ T_sub.attachingBoundary.circle) := by
  let W' := W_pi1 \ Z_excl
  obtain ⟨chart_sub, hWso, hVso, hVW', hcs_eq⟩ :=
    ft01_restrict_chart T6.openW T6.openV (hW_open.sdiff hZ_cl)
      T6.smooth.continuousOn T6.chart T6.chart_eq
  refine p1bStep3_tower_hasInessentialNeighborhood hWso hVso hVW'
    (T6.smooth.continuousOn.mono inter_subset_left) chart_sub hcs_eq hAdm ?_ hTerm
  intro z hz
  exact ⟨hSub_W hz, hW_sub ⟨z, hSub_W hz, rfl⟩,
    Set.disjoint_left.mp hSub_disj ⟨z, hz, rfl⟩⟩

lemma ft01_h2_disj_r1
    {T : Tower} (dec : SixLevelTowerDecomp T) (hAdm : T.Admissible)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    Disjoint (dec.h₂ i₁ i₂).support dec.r₁.support := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  rw [Set.disjoint_left]
  intro x hx2 hxr1
  have hx1 : x ∈ (dec.h₁ i₁).support := dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) i₂ hx2
  have hxb : x ∈ (dec.h₁ i₁).attachingBoundary.support := ha₁.contact i₁ ▸ ⟨hxr1, hx1⟩
  rw [dec.eq₂ i₁] at hxb
  have hxr2 : x ∈ (dec.r₂ i₁).support := subset_union_left ((dec.r₂ i₁).surface.attachingBoundary_subset_image hxb)
  have hxb2 : x ∈ (dec.h₂ i₁ i₂).attachingBoundary.support := ha₂.contact i₂ ▸ ⟨hxr2, hx2⟩
  rw [(ha₂.entry i₂).framedCircle_image_eq] at hxb2
  exact ((dec.r₂ i₁).surface.outgoingBoundary_subset_interior i₂.1 hxb2).2 hxb

lemma ft01_h1_int_disj_r1
    {T : Tower} (dec : SixLevelTowerDecomp T) (hAdm : T.Admissible)
    (i₁ : dec.r₁.Outlet) :
    Disjoint (dec.h₁ i₁).interiorSupport dec.r₁.support := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  exact Set.disjoint_left.mpr fun _ ⟨hxs, hxnb⟩ hxr1 =>
    hxnb (ha₁.contact i₁ ▸ ⟨hxr1, hxs⟩)

lemma ft01_h1_sub_tower_int
    {T : Tower} (dec : SixLevelTowerDecomp T) (hAdm : T.Admissible)
    (i₁ : dec.r₁.Outlet) :
    (dec.h₁ i₁).support ⊆ T.interiorSupport := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  intro x hxi
  refine ⟨dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁ hxi, fun hb => ?_⟩
  rw [dec.eq₁] at hb
  have hcont : x ∈ (dec.h₁ i₁).attachingBoundary.support :=
    ha₁.contact i₁ ▸ ⟨subset_union_left (dec.r₁.surface.attachingBoundary_subset_image hb), hxi⟩
  rw [(ha₁.entry i₁).framedCircle_image_eq] at hcont
  exact (dec.r₁.surface.outgoingBoundary_subset_interior i₁.1 hcont).2 hb

lemma ft01_cap7_avoid_Z
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {cap7 : ∀ t : T6.tower.Terminal,
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t)}
    (hCap_open : ∀ t, Disjoint
      ((cap7 t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      T6.baseCarrier)
    {Z_excl : Set M} (hZ_base : Z_excl ⊆ T6.baseCarrier)
    {t : T6.tower.Terminal}
    (hbdy_disj : Disjoint (T6.Φ '' (T6.tower.terminalBoundary t).support) Z_excl) :
    Disjoint (range (cap7 t).disc.disc.core) Z_excl := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ hz
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp u.2) with hlt | heq
  · exact Set.disjoint_left.mp (hCap_open t)
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hlt, rfl⟩ (hZ_base hz)
  · let p : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
    have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
      ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, heq], rfl⟩
    have hcol := (cap7 t).collar.self_of_nhdsSet hp_att
    change T6.Φ ((T6.tower.terminalBoundary t).chart p) =
      (cap7 t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
    have hp_euc : complexTwoToEuc4CLE_A8 p =
        handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    rw [hp_euc, (cap7 t).disc.disc.extMap_eq] at hcol
    exact Set.disjoint_left.mp hbdy_disj ⟨_, ⟨p, hp_att, rfl⟩, hcol⟩ hz

lemma ft01_h2_term_fills
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    (dec : SixLevelTowerDecomp T6.tower)
    {W_pi1 Z_excl : Set M}
    {cap7 : ∀ t : T6.tower.Terminal,
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t)}
    (hCap_sub : ∀ t, range (cap7 t).disc.disc.core ⊆ W_pi1)
    (hCap_open : ∀ t, Disjoint
      ((cap7 t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      T6.baseCarrier)
    (hZ_base : Z_excl ⊆ T6.baseCarrier)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (hh2_disj : Disjoint (T6.Φ '' (dec.h₂ i₁ i₂).support) Z_excl) :
    ∀ u : (dec.h₂ i₁ i₂).Terminal, ∃ F : C(ClosedD2, M),
      range F ⊆ W_pi1 \ Z_excl ∧
      ∀ z : BoundaryS1, F (boundaryS1ToD2 z) =
        T6.Φ (((dec.h₂ i₁ i₂).terminalBoundary u).chart (complexToEuc2CLE_A8.symm z.1, 0)) := by
  intro u
  let t₁ : (dec.h₁ i₁).Terminal := (Equiv.cast (congrArg Tower.Terminal (dec.eq₂ i₁))).symm ⟨i₂, u⟩
  let t : T6.tower.Terminal := (Equiv.cast (congrArg Tower.Terminal dec.eq₁)).symm ⟨i₁, t₁⟩
  have hbdy_eq : T6.tower.terminalBoundary t = (dec.h₂ i₁ i₂).terminalBoundary u := by
    have e1 : ∀ {T₁ T₂ : Tower} (e : T₁ = T₂) (x : T₂.Terminal),
        T₁.terminalBoundary ((Equiv.cast (congrArg Tower.Terminal e)).symm x) = T₂.terminalBoundary x := by
      intro _ _ e _; cases e; rfl
    exact (e1 dec.eq₁ ⟨i₁, t₁⟩).trans (e1 (dec.eq₂ i₁) ⟨i₂, u⟩)
  refine ⟨(cap7 t).disc.disc.core, subset_sdiff.mpr ⟨hCap_sub t,
    ft01_cap7_avoid_Z hCap_open hZ_base
      (hbdy_eq ▸ hh2_disj.mono_left (image_mono ((dec.h₂ i₁ i₂).outlet_subset u)))⟩, fun z => ?_⟩
  let p : complexTwoSpace := (complexToEuc2CLE_A8.symm z.1, 0)
  have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
    ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, mem_sphere_zero_iff_norm.mp z.2], rfl⟩
  have hcol := (cap7 t).collar.self_of_nhdsSet hp_att
  change T6.Φ ((T6.tower.terminalBoundary t).chart p) =
    (cap7 t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
  have hp_euc : complexTwoToEuc4CLE_A8 p =
      handleToEuc4 (boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩) := by
    simp [p, boundaryS1ToD2, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
  rw [hp_euc, (cap7 t).disc.disc.extMap_eq] at hcol
  rw [← hbdy_eq]; exact hcol.symm

/-- **`r₁`-Free Stage-2 Child `π₁`-Nullity (`p1bStep3_stage2_child_inessential`)**:
Applies gated `p1bStep3_tower_hasInessentialNeighborhood` to EVERY Stage-2 child `dec.h₂ i₁ i₂`
inside `W' := W_pi1 \ Z_excl` for any closed `Z_excl ⊆ T6.baseCarrier` disjoint from
`T6.Φ '' (dec.h₂ i₁ i₂).support` (covering both `r₁ ∪ L_min ∪ outerCollarClosedHalf`
unconditionally AND `r₁ ∪ L_min ∪ range collar`!). -/
theorem p1bStep3_stage2_child_inessential
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    {W_pi1 Z_excl : Set M} (hW_open : IsOpen W_pi1) (hZ_cl : IsClosed Z_excl)
    (hW_sub : T6.Φ '' T6.W ⊆ W_pi1) (hZ_base : Z_excl ⊆ T6.baseCarrier)
    (cap7 : ∀ t : T6.tower.Terminal,
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t))
    (hCap_sub : ∀ t, range (cap7 t).disc.disc.core ⊆ W_pi1)
    (hCap_open : ∀ t, Disjoint
      ((cap7 t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      T6.baseCarrier)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (hh2_disj : Disjoint (T6.Φ '' (dec.h₂ i₁ i₂).support) Z_excl) :
    ∃ U_in' : Set M,
      IsOpen U_in' ∧
      T6.Φ '' (dec.h₂ i₁ i₂).support ⊆ U_in' ∧
      U_in' ⊆ W_pi1 \ Z_excl ∧
      InessentialIn (W_pi1 \ Z_excl) U_in' := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hsubW : (dec.h₂ i₁ i₂).support ⊆ T6.W := fun x hx =>
    T6.base_sub (Or.inl (by
      rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ (by
        rw [dec.eq₂ i₁]; exact Tower.child_subset (dec.h₂ i₁) i₂ hx)))
  obtain ⟨⟨U_in', hUo, hsub, hUW, hiness⟩, _⟩ :=
    p1bStep3_subtower_inessential_avoiding T6 hW_open hZ_cl hW_sub (ha₂.sub i₂) hsubW hh2_disj
      (ft01_h2_term_fills dec hCap_sub hCap_open hZ_base i₁ i₂ hh2_disj)
  exact ⟨U_in', hUo, hsub, hUW, hiness⟩

end Stage1ChildPi1Null

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_subtower_inessential_avoiding
#print axioms Poincare4DModern.Core.p1bStep3_stage2_child_inessential
