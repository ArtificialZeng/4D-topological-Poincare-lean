import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_01B_Stage1ChildPi14D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Fill & Twist 01: `r₁`-Free `π₁`-Nullity, Collar Shrink & Smooth Generic Cap
(`OAI_SwarmP1BDirect_Step3_FillTwist_01_Pi1AndSmoothCap4D`)

Top-level entry point for Fill & Twist Part 01 (re-exporting `01A_Pi1Helpers4D` and `01B_Stage1ChildPi14D`):
- `p1bStep3_subtower_inessential_avoiding`, `p1bStep3_stage2_child_inessential` (`01A`)
- `p1bStep3_stage1_child_inessential_avoiding`, `p1bStep3_stage1_child_inessential` (`01B`)
- `p1bStep3_shrink_collar_to_t0'` (radially shrinks `[1/4, t₁] ≃ₜ [t₀', t₁]` so `range collar' ⊆ L_min ∪ outerCollarClosedHalf`)
- `p1bStep3_smoothGenericCap_of_continuousFill` (smooth regular, self-transverse, finite-DP, triple-free `SmoothCap4D b`
  with exact radial collar and full framing in `W_open` avoiding any finite family of disjoint `FramedCircle`s!)
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Stage1ChildPi1Null

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **`range collar`-Avoiding Companion (`p1bStep3_shrink_collar_to_t0'`)**:
Radially reparametrizes `T6.collar` on `[1/4, t₁] ≃ₜ [t₀', t₁]` (`t₁ = (t₀' + 1/2) / 2`), keeping
`‖u‖ ≥ t₁` (hence `outerCollarClosedHalf`, `anchorCollarPt`, `product_eq`, `seam_eq`, `outer_eq`,
`old_inner_far`), `tower`, `W`, `Φ`, `D_o`, `U_mod` **verbatim**, so that
`range collar'.collarMap ⊆ T6.Φ '' L_min ∪ T6.collar.collarMap '' outerCollarClosedHalf`
(hence unconditionally disjoint from every `T6.Φ '' (dec.h₁ i₁).support`!). -/
theorem p1bStep3_shrink_collar_to_t0'
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    {t₀' : ℝ} {L_min : Set complexTwoSpace}
    (ht0_lo : 1 / 4 ≤ t₀') (_ht0_ge : T6.t₀ ≤ t₀') (ht0_lt : t₀' < 1 / 2)
    (hL_cpt : IsCompact L_min) (hL_sub : L_min ⊆ T6.L)
    (hprod : ∀ p : outerCollarAnnulus, t₀' ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 →
      let z := T6.tower.attachingBoundary.chart
        ((2 : ℝ) • oaiEuc2Iso p.1.1.1, T6.R • oaiEuc2Iso p.1.2.1)
      z ∈ L_min ∧ T6.Φ z = T6.collar.collarMap p) :
    ∃ T6' : P1BDirectRerootedSixLevel D H5.U k,
      T6'.tower = T6.tower ∧ T6'.W = T6.W ∧ T6'.Φ = T6.Φ ∧
      T6'.L = L_min ∧ T6'.R = T6.R ∧
      (∀ p : outerCollarAnnulus, (t₀' + 1 / 2) / 2 ≤ ‖(p.1.1 : Euc2)‖ →
        T6'.collar.collarMap p = T6.collar.collarMap p) ∧
      range T6'.collar.collarMap ⊆ range T6.collar.collarMap ∧
      range T6'.collar.collarMap ⊆
        T6.Φ '' L_min ∪ T6.collar.collarMap '' outerCollarClosedHalf ∧
      T6'.baseCarrier ⊆ T6.baseCarrier := by
  let t₁ : ℝ := (t₀' + 1 / 2) / 2
  have ht0_t1 : t₀' < t₁ := by dsimp [t₁]; linarith
  have ht1_half : t₁ < 1 / 2 := by dsimp [t₁]; linarith
  have hq_pos : 0 < t₁ - 1 / 4 := by linarith
  let α : ℝ := (t₁ - t₀') / (t₁ - 1 / 4)
  have hα_pos : 0 < α := div_pos (by linarith) hq_pos
  have hα_le1 : α ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
  let φ : ℝ → ℝ := fun s => if s ≤ t₁ then t₀' + α * (s - 1 / 4) else s
  have hφ_t1 : t₀' + α * (t₁ - 1 / 4) = t₁ := by
    dsimp only [α]; rw [div_mul_cancel₀ _ hq_pos.ne']; ring
  have hφ_cont : Continuous φ := Continuous.if_le (by fun_prop) continuous_id
    continuous_id continuous_const (fun _ h => by rw [h, hφ_t1])
  have hφ_ge_t0 {s : ℝ} (hs : 1 / 4 ≤ s) : t₀' ≤ φ s := by
    dsimp only [φ]; split_ifs with h
    · nlinarith
    · linarith
  have hφ_gt_t0 {s : ℝ} (hs : 1 / 4 < s) : t₀' < φ s := by
    dsimp only [φ]; split_ifs with h
    · nlinarith
    · linarith
  have hφ_le_s {s : ℝ} (hs : s ≤ 1) : φ s ≤ 1 := by
    dsimp only [φ]; split_ifs with h
    · linarith [show α * (s - 1 / 4) ≤ t₁ - t₀' by
        rw [← hφ_t1]; nlinarith [show s - 1 / 4 ≤ t₁ - 1 / 4 by linarith]]
    · exact hs
  have hφ_lt1 {s : ℝ} (hs : s < 1) : φ s < 1 := by
    dsimp only [φ]; split_ifs with h
    · nlinarith [hφ_t1]
    · exact hs
  have hφ_eq_id {s : ℝ} (hs : t₁ ≤ s) : φ s = s := by
    dsimp only [φ]; split_ifs with h
    · rw [le_antisymm h hs, hφ_t1]
    · rfl
  have hφ_inj : InjOn φ (Icc (1 / 4) 1) := by
    intro x _ y _ hEq
    dsimp only [φ] at hEq
    split_ifs at hEq with hx hy hy
    · have : α * (x - y) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hα_pos.ne']
    · exfalso; have : t₀' + α * (x - 1 / 4) ≤ t₁ := by nlinarith [hφ_t1]
      linarith
    · exfalso; have : t₀' + α * (y - 1 / 4) ≤ t₁ := by nlinarith [hφ_t1]
      linarith
    · exact hEq
  let ψ : outerCollarAnnulus → outerCollarAnnulus := fun p =>
    ⟨(⟨(φ ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • (p.1.1 : Euc2), by
      have hp0 : 0 < ‖(p.1.1 : Euc2)‖ := lt_of_lt_of_le (by norm_num) p.2
      rw [mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (div_nonneg (by linarith [hφ_ge_t0 p.2]) hp0.le),
        div_mul_cancel₀ _ hp0.ne']
      exact hφ_le_s (mem_closedBall_zero_iff.mp p.1.1.2)⟩, p.1.2), by
      have hp0 : 0 < ‖(p.1.1 : Euc2)‖ := lt_of_lt_of_le (by norm_num) p.2
      change (1 / 4 : ℝ) ≤ ‖(φ ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • (p.1.1 : Euc2)‖
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [hφ_ge_t0 p.2]) hp0.le),
        div_mul_cancel₀ _ hp0.ne']
      exact ht0_lo.trans (hφ_ge_t0 p.2)⟩
  have hψ_norm (p : outerCollarAnnulus) : ‖((ψ p).1.1 : Euc2)‖ = φ ‖(p.1.1 : Euc2)‖ := by
    have hp0 : 0 < ‖(p.1.1 : Euc2)‖ := lt_of_lt_of_le (by norm_num) p.2
    change ‖(φ ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • (p.1.1 : Euc2)‖ = _
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [hφ_ge_t0 p.2]) hp0.le),
      div_mul_cancel₀ _ hp0.ne']
  have hψ_id {p : outerCollarAnnulus} (hp : t₁ ≤ ‖(p.1.1 : Euc2)‖) : ψ p = p := by
    have hp0 : 0 < ‖(p.1.1 : Euc2)‖ := lt_of_lt_of_le (by norm_num) p.2
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; change (φ ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • (p.1.1 : Euc2) = p.1.1.1
      rw [hφ_eq_id hp, div_self hp0.ne', one_smul]
    · rfl
  have hψ_cont : Continuous ψ := by
    have hn : Continuous fun p : outerCollarAnnulus => ‖(p.1.1 : Euc2)‖ :=
      continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    refine (((hφ_cont.comp hn).div hn fun p =>
        (lt_of_lt_of_le (by norm_num) p.2).ne').smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _
      |>.prodMk (continuous_snd.comp continuous_subtype_val) |>.subtype_mk _
  have hψ_inj : Injective ψ := fun p q hEq => by
    have hn_eq : φ ‖(p.1.1 : Euc2)‖ = φ ‖(q.1.1 : Euc2)‖ := by
      rw [← hψ_norm p, ← hψ_norm q, hEq]
    have hnr : ‖(p.1.1 : Euc2)‖ = ‖(q.1.1 : Euc2)‖ :=
      hφ_inj ⟨p.2, mem_closedBall_zero_iff.mp p.1.1.2⟩ ⟨q.2, mem_closedBall_zero_iff.mp q.1.1.2⟩ hn_eq
    have hc_pos : 0 < φ ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖ :=
      div_pos (by linarith [hφ_ge_t0 p.2]) (lt_of_lt_of_le (by norm_num) p.2)
    have hfst : (φ ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • (p.1.1 : Euc2) =
        (φ ‖(q.1.1 : Euc2)‖ / ‖(q.1.1 : Euc2)‖) • (q.1.1 : Euc2) :=
      congrArg (fun x : outerCollarAnnulus => (x.1.1 : Euc2)) hEq
    rw [← hnr] at hfst
    have hsnd : (ψ p).1.2 = (ψ q).1.2 := congrArg (fun x : outerCollarAnnulus => x.1.2) hEq
    exact Subtype.ext (Prod.ext (Subtype.ext (smul_right_injective Euc2 hc_pos.ne' hfst)) hsnd)
  have _ : CompactSpace outerCollarAnnulus := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
        IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have hψ_emb : Topology.IsEmbedding ψ := hψ_cont.isClosedEmbedding hψ_inj |>.isEmbedding
  let I_int : Set outerCollarAnnulus :=
    {p | (1 / 4 : ℝ) < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}
  let I_sub : Set outerCollarAnnulus :=
    {p | t₀' < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}
  have hψ_img : ψ '' I_int = I_sub := by
    ext q; constructor
    · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨by rw [hψ_norm]; exact hφ_gt_t0 h1, by rw [hψ_norm]; exact hφ_lt1 h2, h3⟩
    · rintro ⟨hq0, hq1, hqv⟩
      let s : ℝ := if ‖(q.1.1 : Euc2)‖ ≤ t₁ then 1 / 4 + (‖(q.1.1 : Euc2)‖ - t₀') / α else ‖(q.1.1 : Euc2)‖
      have hs_gt : 1 / 4 < s := by
        dsimp only [s]; split_ifs with h
        · linarith [div_pos (sub_pos.mpr hq0) hα_pos]
        · linarith
      have hs_lt : s < 1 := by
        dsimp only [s]; split_ifs with h
        · have : (‖(q.1.1 : Euc2)‖ - t₀') / α ≤ t₁ - 1 / 4 := by
            rw [div_le_iff₀ hα_pos]; nlinarith [hφ_t1]
          linarith
        · exact hq1
      have hφs : φ s = ‖(q.1.1 : Euc2)‖ := by
        dsimp only [s]; split_ifs with h
        · have hsle : 1 / 4 + (‖(q.1.1 : Euc2)‖ - t₀') / α ≤ t₁ := by
            have : (‖(q.1.1 : Euc2)‖ - t₀') / α ≤ t₁ - 1 / 4 := by
              rw [div_le_iff₀ hα_pos]; nlinarith [hφ_t1]
            linarith
          dsimp only [φ]; rw [ite_eq_left hsle]; field_simp [hα_pos.ne']; ring
        · exact hφ_eq_id (le_of_not_ge h)
      have hqn0 : 0 < ‖(q.1.1 : Euc2)‖ := by linarith
      let p : outerCollarAnnulus :=
        ⟨(⟨(s / ‖(q.1.1 : Euc2)‖) • (q.1.1 : Euc2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ hqn0.ne']; exact hs_lt.le⟩, q.1.2), by
          change (1 / 4 : ℝ) ≤ ‖(s / ‖(q.1.1 : Euc2)‖) • (q.1.1 : Euc2)‖
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hqn0.ne']; exact hs_gt.le⟩
      have hpn : ‖(p.1.1 : Euc2)‖ = s := by
        change ‖(s / ‖(q.1.1 : Euc2)‖) • (q.1.1 : Euc2)‖ = s
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hqn0.ne']
      refine ⟨p, ⟨hpn.symm ▸ hs_gt, hpn.symm ▸ hs_lt, hqv⟩, ?_⟩
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext
        change (φ ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • ((s / ‖(q.1.1 : Euc2)‖) • (q.1.1 : Euc2)) = q.1.1.1
        rw [hpn, hφs, smul_smul]; field_simp [hqn0.ne', (show (0 : ℝ) < s by linarith).ne']; simp
      · rfl
  let collar' : OuterWhitneyCollar4D T6.innerBoundary (OG.b_W k) :=
    { hK_sub := T6.collar.hK_sub
      collarMap := T6.collar.collarMap ∘ ψ
      isEmbedding := T6.collar.isEmbedding.comp hψ_emb
      isOpen_collarInt := by
        rw [image_comp, hψ_img]
        have hIo : IsOpen I_sub :=
          (isOpen_lt continuous_const (continuous_norm.comp (continuous_subtype_val.comp
            (continuous_fst.comp continuous_subtype_val)))).inter
            ((isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp
              (continuous_fst.comp continuous_subtype_val))) continuous_const).inter
              (isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp
                (continuous_snd.comp continuous_subtype_val))) continuous_const))
        obtain ⟨U_o, hUo_open, hUo_eq⟩ := T6.collar.isEmbedding.isInducing.isOpen_iff.mp hIo
        have hEq : T6.collar.collarMap '' I_sub = (T6.collar.collarMap '' I_int) ∩ U_o := by
          ext y; constructor
          · rintro ⟨p, hp, rfl⟩
            exact ⟨⟨p, ⟨ht0_lo.trans_lt hp.1, hp.2⟩, rfl⟩, by rw [← mem_preimage, hUo_eq]; exact hp⟩
          · rintro ⟨⟨p, _, rfl⟩, hyU⟩
            exact ⟨p, by rwa [← hUo_eq], rfl⟩
        exact hEq ▸ T6.collar.isOpen_collarInt.inter hUo_open
      seam_eq := fun p => by
        change T6.collar.collarMap (ψ _) = _
        rw [hψ_id (by
          change t₁ ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp p.2, mul_one]
          exact ht1_half.le)]
        exact T6.collar.seam_eq p
      outer_eq := fun p => by
        change T6.collar.collarMap (ψ _) = _
        rw [hψ_id (by change t₁ ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)]
        exact T6.collar.outer_eq p
      disjoint_K := T6.collar.disjoint_K.mono_left (range_comp_subset_range ψ T6.collar.collarMap) }
  have hcol_sub_L : range collar'.collarMap ⊆ T6.Φ '' L_min ∪ T6.collar.collarMap '' outerCollarClosedHalf := by
    rintro _ ⟨p, rfl⟩
    have hge : t₀' ≤ ‖((ψ p).1.1 : Euc2)‖ := by rw [hψ_norm]; exact hφ_ge_t0 p.2
    rcases le_or_gt ‖((ψ p).1.1 : Euc2)‖ (1 / 2) with hle | hgt
    · have hp := hprod (ψ p) hge hle
      exact Or.inl ⟨_, hp.1, hp.2⟩
    · exact Or.inr ⟨ψ p, hgt.le, rfl⟩
  let T6' : P1BDirectRerootedSixLevel D H5.U k :=
    { tower := T6.tower, admissible := T6.admissible, levels := T6.levels,
      uncapped_nonempty := T6.uncapped_nonempty, W := T6.W, Φ := T6.Φ, chart := T6.chart,
      openW := T6.openW, openV := T6.openV, chart_eq := T6.chart_eq, smooth := T6.smooth,
      regular := T6.regular, injective := T6.injective, L := L_min, compactL := hL_cpt,
      base_sub := (union_subset_union Subset.rfl hL_sub).trans T6.base_sub,
      image_sub := T6.image_sub, innerBoundary := T6.innerBoundary, collar := collar',
      collar_sub_stage1 := (range_comp_subset_range ψ _).trans T6.collar_sub_stage1,
      R := T6.R, R_pos := T6.R_pos, t₀ := t₁, t₀_lt := ht1_half,
      product_eq := fun p hlo hhi => by
        change _ ∧ T6.Φ _ = T6.collar.collarMap (ψ p)
        rw [hψ_id hlo]; exact hprod p (ht0_t1.le.trans hlo) hhi,
      old_inner_far := fun x hx => by
        rcases T6.old_inner_far hx with ⟨p, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨p, ⟨h1, h2, h3⟩, by change T6.collar.collarMap (ψ p) = _; rw [hψ_id (by linarith)]⟩,
      base_clear := by
        have hEq : collar'.collarMap '' outerCollarClosedHalf =
            T6.collar.collarMap '' outerCollarClosedHalf := by
          ext y; constructor
          · rintro ⟨p, hp, rfl⟩
            exact ⟨p, hp, by change T6.collar.collarMap p = T6.collar.collarMap (ψ p); rw [hψ_id (ht1_half.le.trans hp)]⟩
          · rintro ⟨p, hp, rfl⟩
            exact ⟨p, hp, by change T6.collar.collarMap (ψ p) = T6.collar.collarMap p; rw [hψ_id (ht1_half.le.trans hp)]⟩
        rw [hEq]; exact T6.base_clear,
      D_o := T6.D_o, U_mod := T6.U_mod, D_diffeo := T6.D_diffeo, D_germ := T6.D_germ,
      model_open := T6.model_open, model_disk := T6.model_disk,
      model_avoid := fun t => (T6.model_avoid t).mono_right (union_subset_union Subset.rfl hL_sub),
      model_pair := T6.model_pair }
  refine ⟨T6', rfl, rfl, rfl, rfl, rfl,
    fun p hp => by change T6.collar.collarMap (ψ p) = _; rw [hψ_id hp],
    range_comp_subset_range ψ _, hcol_sub_L,
    union_subset_union (image_mono (union_subset_union Subset.rfl hL_sub))
      (range_comp_subset_range ψ _)⟩

end Stage1ChildPi1Null

/-! ## Section 3 — Smooth Generic Triple-Free Relative Cap from Any Continuous Fill -/

section SmoothGenericCap

set_option maxHeartbeats 800000 in
/-- **Smooth Generic Triple-Free Relative Cap (`p1bStep3_smoothGenericCap_of_continuousFill`)**:
Given ANY continuous disk fill `F : C(ClosedD2, M)` with `range F ⊆ W_open` (`IsOpen W_open`,
`W_open ⊆ Kᶜ`) agreeing on `∂D²` with `Φ ∘ g.chart (complexToEuc2CLE_A8.symm z, 0)`, upgrades `F`
into a smooth regular, self-transverse, finite-DP, **triple-free** `SmoothCap4D b` with:
- full framing inside `W_open` (avoiding `K` AND every `Φ '' (g_av i).support`!),
- exact core agreement `discCoreMap4D D.disc u = Φ (g.chart (complexToEuc2CLE_A8.symm u, 0))`
  on a radial collar `{d_t ≤ ‖u‖ ≤ 1}` (`0 < d_t < 1`),
- all self-double points strictly inside `{‖u‖ < d_t}`, transverse, finite, and triple-free! -/
theorem p1bStep3_smoothGenericCap_of_continuousFill
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K W_open : Set M} (hK : IsClosed K) (hWopen : IsOpen W_open) (hWsubK : W_open ⊆ Kᶜ)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_inj : InjOn Φ W)
    (hΦ_bij : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hΦ_sub : Φ '' W ⊆ W_open)
    (g : FramedCircle) (hgW : g.support ⊆ W)
    (F : C(ClosedD2, M)) (hF_sub : range F ⊆ W_open)
    (hF_bdy : ∀ z : BoundaryS1, F (boundaryS1ToD2 z) =
      Φ (g.chart (complexToEuc2CLE_A8.symm z.1, 0)))
    {ι_av : Type} [Finite ι_av] (g_av : ι_av → FramedCircle)
    (hg_av_W : ∀ i, (g_av i).support ⊆ W)
    (hg_av_disj : ∀ i, Disjoint g.support (g_av i).support) :
    ∃ (b : FramedDiskBoundary M K) (D : SmoothCap4D b) (d_t : ℝ),
      0 < d_t ∧ d_t < 1 ∧
      range D.disc.framing ⊆ W_open ∧
      (∀ u : Euc2, d_t ≤ ‖u‖ → ‖u‖ ≤ 1 →
        discCoreMap4D D.disc u = Φ (g.chart (complexToEuc2CLE_A8.symm u, 0))) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D D.disc u = discCoreMap4D D.disc v → ‖u‖ < d_t ∧ ‖v‖ < d_t) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D D.disc u = discCoreMap4D D.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) u v) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D D.disc u = discCoreMap4D D.disc v →
        discCoreMap4D D.disc u = discCoreMap4D D.disc w → u = v ∨ u = w ∨ v = w) ∧
      (∀ i : ι_av, Disjoint (range D.disc.framing) (Φ '' (g_av i).support)) := by
  classical
  let _ : Fintype ι_av := Fintype.ofFinite ι_av
  let N_av := Fintype.card ι_av
  let eAv : ι_av ≃ Fin N_av := Fintype.equivFin ι_av
  let OtherOutlets : Set M := ⋃ i : ι_av, Φ '' (g_av i).support
  have hOtherClosed : IsClosed OtherOutlets :=
    isClosed_iUnion_of_finite fun i =>
      ((FramedCircle.isCompact_image _).image_of_continuousOn
        (hΦ_cd.continuousOn.mono (hg_av_W i))).isClosed
  obtain ⟨H, hHo, hHcont, hHd⟩ := g.diffeoOn.extends_to_open isCompact_attachingCircle
  let O := W ∩ Φ ⁻¹' (W_open \ OtherOutlets)
  have hO : IsOpen O := hΦ_cd.continuousOn.isOpen_inter_preimage hWo (hWopen.sdiff hOtherClosed)
  let U := H ∩ g.chart ⁻¹' O
  have hU : IsOpen U := hHd.cont.isOpen_inter_preimage hHo hO
  have hUa : attachingCircle ⊆ U := fun z hz => by
    have hb : g.chart z ∈ g.support := mem_image_of_mem _ hz
    refine ⟨hHcont hz, hgW hb, hΦ_sub ⟨_, hgW hb, rfl⟩, ?_⟩
    intro hmem; rcases mem_iUnion.mp hmem with ⟨i, y, hy, heq⟩
    exact Set.disjoint_left.mp (hg_av_disj i) ((hΦ_inj (hg_av_W i hy) (hgW hb) heq) ▸ hb) hy
  have hNear : (fun z : complexTwoSpace => z ∈ U) =ᶠ[𝓝ˢ attachingCircle] (fun _ => True) := by
    filter_upwards [hU.mem_nhdsSet.mpr hUa] with _ hz
    exact propext ⟨fun _ => trivial, fun _ => hz⟩
  obtain ⟨q, s, hq, hq4, hs, _, hbox⟩ := exists_annular_box_of_eventuallyEq_attachingCircle_ST hNear
  let L : Euc2 →L[ℝ] complexTwoSpace := complexToEuc2CLE_A8.symm.toContinuousLinearMap.prod 0
  have hLi : Injective L := fun _ _ he => complexToEuc2CLE_A8.symm.injective (congrArg Prod.fst he)
  let V₀ : Set Euc2 := {u | 1 - q < ‖u‖ ∧ ‖u‖ < 1 + q}
  have hLU : MapsTo L V₀ U := fun u hu => (hbox (L u)
    (by change 1 - q < ‖complexToEuc2CLE_A8.symm u‖; rw [complexToEuc2CLE_A8_symm_norm]; exact hu.1)
    (by change ‖complexToEuc2CLE_A8.symm u‖ < 1 + q; rw [complexToEuc2CLE_A8_symm_norm]; exact hu.2)
    (by change ‖(0 : ℂ)‖ < s; simpa using hs)).mpr trivial
  let raw : Euc2 → M := Φ ∘ g.chart ∘ L
  have hgCD : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, complexTwoSpace)) ∞ g.chart H := fun x hx =>
    (hHd.smoothAt x hx).contDiffAt.contMDiffAt.contMDiffWithinAt
  have hRawCD : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ raw V₀ :=
    hΦ_cd.comp (hgCD.comp L.contDiff.contMDiff.contMDiffOn fun _ hu => (hLU hu).1)
      fun _ hu => (hLU hu).2.1
  have hRawInj : InjOn raw V₀ := fun _ hu _ hv he =>
    hLi (hHd.injOn (hLU hu).1 (hLU hv).1 (hΦ_inj (hLU hu).2.1 (hLU hv).2.1 he))
  have hRawImm (u : Euc2) (hu : u ∈ V₀) : IsManifoldImmersionAt 2 4 raw u := by
    have hx := hLU hu
    have hbc_d : DifferentiableAt ℝ g.chart (L u) :=
      (hHd.smoothAt (L u) hx.1).contDiffAt.differentiableAt (by simp)
    have hder := ((contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
        (mem_chart_source Euc4 _))).comp (g.chart (L u))
        (hΦ_cd.contMDiffAt (hWo.mem_nhds hx.2.1)))).differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hder.comp (L u) hbc_d.hasFDerivAt).comp u L.hasFDerivAt
    change Injective (fderiv ℝ (chartAt Euc4 (Φ (g.chart (L u))) ∘ raw) u)
    rw [show chartAt Euc4 (Φ (g.chart (L u))) ∘ raw =
        ((chartAt Euc4 (Φ (g.chart (L u))) ∘ Φ) ∘ g.chart) ∘ L from rfl, hcomp.fderiv]
    have hbcinj : Injective (fderiv ℝ g.chart (L u)) := by
      rw [← differential_eq_fderiv]; exact (hHd.localDiffeoAt (L u) hx.1).iso.injective
    exact ((hΦ_bij (g.chart (L u)) hx.2.1).injective.comp hbcinj).comp hLi
  let a := 1 - q / 2; let b_r := 1 - q / 3; let c_r := 1 - q / 4
  let d_r := 1 - q / 8; let R_r := 1 + q / 4; let S_r := 1 + q / 2; let T_r := 1 + 3 * q / 4
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a < b_r := by dsimp [a, b_r]; linarith
  have hbc : b_r < c_r := by dsimp [b_r, c_r]; linarith
  have hcd : c_r < d_r := by dsimp [c_r, d_r]; linarith
  have hd : d_r < 1 := by dsimp [d_r]; linarith
  have hR : 1 < R_r := by dsimp [R_r]; linarith
  have hRS : R_r < S_r := by dsimp [R_r, S_r]; linarith
  have hST : S_r < T_r := by dsimp [S_r, T_r]; linarith
  let clip (u : Euc2) := (min 1 (T_r / ‖u‖)) • u
  have hclipEq (u : Euc2) (hu : ‖u‖ ≤ T_r) (hpos : 0 < ‖u‖) : clip u = u := by
    dsimp [clip]; rw [min_eq_left ((le_div_iff₀ hpos).mpr (by simpa using hu)), one_smul]
  have hclipV : MapsTo clip {u : Euc2 | a ≤ ‖u‖} V₀ := fun u hu => by
    have hu0 : 0 < ‖u‖ := ha.trans_le hu
    have hnorm : ‖clip u‖ = min ‖u‖ T_r := by
      dsimp [clip]
      rw [norm_smul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg (by dsimp [T_r]; linarith) hu0.le)),
        min_mul_of_nonneg _ _ hu0.le, one_mul, div_mul_cancel₀ _ hu0.ne']
    change 1 - q < ‖clip u‖ ∧ ‖clip u‖ < 1 + q; rw [hnorm]
    exact ⟨lt_min (by dsimp [a] at hu; linarith) (by dsimp [T_r]; linarith),
      (min_le_right _ _).trans_lt (by dsimp [T_r]; linarith)⟩
  let col := raw ∘ clip
  have hColCont : ContinuousOn col {u : Euc2 | a ≤ ‖u‖} :=
    hRawCD.continuousOn.comp
      ((ContinuousOn.inf continuousOn_const (continuousOn_const.div continuous_norm.continuousOn
        fun _ hu => (ha.trans_le hu).ne')).smul continuousOn_id) hclipV
  have hColEq (u : Euc2) (hu : a ≤ ‖u‖) (hv : ‖u‖ ≤ T_r) : col u = raw u :=
    congrArg raw (hclipEq u hv (ha.trans_le hu))
  have hColCD : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ col {u : Euc2 | a < ‖u‖ ∧ ‖u‖ < S_r} :=
    (hRawCD.mono fun _ hu => ⟨by dsimp [a] at hu; linarith [hu.1], by dsimp [S_r] at hu; linarith [hu.2]⟩).congr
      fun u hu => hColEq u hu.1.le (hu.2.trans hST).le
  have hColImm (u : Euc2) (hu : c_r ≤ ‖u‖) (h1 : ‖u‖ ≤ 1) : IsManifoldImmersionAt 2 4 col u := by
    have he : col =ᶠ[𝓝 u] raw := Filter.eventually_of_mem
      (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
        ⟨(hab.trans hbc).trans_le hu, h1.trans_lt (by dsimp [T_r]; linarith)⟩)
      fun v hv => hColEq v hv.1.le hv.2.le
    unfold IsManifoldImmersionAt
    have he' : chartAt Euc4 (col u) ∘ col =ᶠ[𝓝 u] chartAt Euc4 (raw u) ∘ raw := by
      rw [he.eq_of_nhds]; exact he.fun_comp _
    rw [he'.fderiv_eq]
    exact hRawImm u ⟨by dsimp [c_r] at hu; linarith, h1.trans_lt (by linarith)⟩
  have hColInj : InjOn col {u : Euc2 | c_r ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := fun u hu v hv he => by
    rw [hColEq u ((hab.trans hbc).le.trans hu.1) (hu.2.trans (by dsimp [T_r]; linarith)),
        hColEq v ((hab.trans hbc).le.trans hv.1) (hv.2.trans (by dsimp [T_r]; linarith))] at he
    exact hRawInj ⟨by dsimp [c_r] at hu; linarith [hu.1], hu.2.trans_lt (by linarith)⟩
      ⟨by dsimp [c_r] at hv; linarith [hv.1], hv.2.trans_lt (by linarith)⟩ he
  have hColSub : col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ⊆ W_open \ OtherOutlets := by
    rintro _ ⟨u, hu, rfl⟩; exact (hLU (hclipV hu.1)).2.2
  -- Parameterize `OtherOutlets` as smooth 1D curves on `[0, 2π]`:
  let otherCurve : Fin N_av → Euc 1 → M := fun i s =>
    Φ ((g_av (eAv.symm i)).chart (Complex.exp (((s 0 : ℝ) : ℂ) * Complex.I), 0))
  have hOtherCurve_sm (i : Fin N_av) : ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (otherCurve i) := by
    let bc' := g_av (eAv.symm i)
    obtain ⟨H', _, hH'sub, hH'd⟩ := bc'.diffeoOn.extends_to_open isCompact_attachingCircle
    let γ_c : Euc 1 → complexTwoSpace := fun s => (Complex.exp (((s 0 : ℝ) : ℂ) * Complex.I), 0)
    have hγc_cd : ContDiff ℝ ∞ γ_c :=
      (Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).mul
          contDiff_const)).prodMk contDiff_const
    have hγc_att (s : Euc 1) : γ_c s ∈ attachingCircle :=
      attachingCircle_iff.mpr ⟨Complex.norm_exp_ofReal_mul_I (s 0), rfl⟩
    have hbc'_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, complexTwoSpace)) ∞ bc'.chart H' :=
      fun x hx => (hH'd.smoothAt x hx).contDiffAt.contMDiffAt.contMDiffWithinAt
    exact contMDiffOn_univ.mp (hΦ_cd.comp
      (hbc'_cd.comp hγc_cd.contMDiff.contMDiffOn fun s _ => hH'sub (hγc_att s))
      fun s _ => hg_av_W (eAv.symm i) ⟨_, hγc_att s, rfl⟩)
  let K_angle : Set (Euc 1) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Icc (0 : ℝ) (2 * Real.pi)
  have hKangle_cpt : IsCompact K_angle := by
    have hEq : K_angle = (fun s : ℝ => (WithLp.toLp 2 ![s] : Euc 1)) '' Icc (0 : ℝ) (2 * Real.pi) := by
      ext v; constructor
      · intro hv; exact ⟨v 0, hv, by ext i; fin_cases i; rfl⟩
      · rintro ⟨s, hs, rfl⟩; exact hs
    rw [hEq]
    exact isCompact_Icc.image ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exact continuous_id))
  have hAnn_cpt : IsCompact (col '' {u : Euc2 | c_r ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) :=
    ((isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ hu => mem_closedBall_zero_iff.mpr hu.2).image_of_continuousOn
      (hColCont.mono fun _ hu => (hab.trans hbc).le.trans hu.1)
  obtain ⟨ε_av, hε_av_pos, hε_av_sub⟩ := hAnn_cpt.exists_thickening_subset_open
    hOtherClosed.isOpen_compl fun _ ⟨u, hu, he⟩ =>
      he ▸ (hColSub ⟨u, ⟨(hab.trans hbc).le.trans hu.1, hu.2⟩, rfl⟩).2
  -- Trivial constant control function so `l4Disk_relative_generic_core_with_targets` works on arbitrary `W_open`:
  let r_triv : M → HalfLine := fun _ => ⟨0, le_rfl⟩
  let δ_triv : ControlRadius := ⟨fun _ => 1, continuous_const, fun _ => zero_lt_one⟩
  have hctrl_triv : ∀ S : Set M, HasControlDiameter r_triv δ_triv S := fun _ _ _ _ _ => by
    simp [r_triv, δ_triv]
  obtain ⟨gc, V, hVo, hDV, hgcCD, hgcCol_raw, hgcClose, hgcInW, _, hgcImm, hgcTr, hgcFin, hgcOpen,
      _, _, hgcCrv⟩ :=
    l4Disk_relative_generic_core_with_targets (r := r_triv) continuous_const (δ := δ_triv)
      hWopen.isClosed_compl ha hab hbc hcd hd hR hRS col hColCont hColCD hColImm hColInj F
      (fun z => (hF_bdy z).trans (hColEq z.1 (by rw [mem_sphere_zero_iff_norm.mp z.2]; dsimp [a]; linarith)
        (by rw [mem_sphere_zero_iff_norm.mp z.2]; dsimp [T_r]; linarith)).symm)
      (disjoint_compl_right_iff_subset.mpr (union_subset hF_sub (hColSub.trans sdiff_subset)))
      (hctrl_triv _) (B := 0) (surf := Fin.elim0) (fun i => Fin.elim0 i)
      (P_pts := ∅) finite_empty (C := N_av) (K_c := fun _ => K_angle) (curve := otherCurve)
      (fun _ => hKangle_cpt) hOtherCurve_sm hε_av_pos
  have hgcCol (u : Euc2) (hud : d_r ≤ ‖u‖) (huR : ‖u‖ ≤ R_r) : gc u = raw u :=
    (hgcCol_raw u hud huR).trans
      (hColEq u ((hab.trans (hbc.trans hcd)).le.trans hud) (huR.trans (hRS.trans hST).le))
  have hgc_sub_W : gc '' ClosedD2 ⊆ W_open := disjoint_compl_right_iff_subset.mp hgcInW
  have hgc_avoid_other : Disjoint (gc '' ClosedD2) OtherOutlets := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hmem
    rcases mem_iUnion.mp hmem with ⟨i, y, hy, heqy⟩
    by_cases huc : ‖u‖ ≤ c_r
    · rcases hy with ⟨p, hp, rfl⟩
      rw [attachingCircle_iff] at hp
      let θ₀ := Complex.arg p.1
      let θ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
      have hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        dsimp only [θ]; split_ifs with h0
        · exact ⟨h0, (Complex.arg_le_pi p.1).trans (by linarith [Real.pi_pos])⟩
        · push Not at h0; exact ⟨by linarith [Complex.neg_pi_lt_arg p.1], by linarith⟩
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) = p.1 := by
        have harg := Complex.norm_mul_exp_arg_mul_I p.1
        rw [hp.1, Complex.ofReal_one, one_mul] at harg
        dsimp only [θ, θ₀]; split_ifs
        · exact harg
        · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact harg
      refine hgcCrv (eAv i) u (mem_closedBall_zero_iff.mpr huc) (WithLp.toLp 2 ![θ]) hθ ?_
      rw [← heqy]; simp only [otherCurve, Equiv.symm_apply_apply, Matrix.cons_val_zero]
      have hp_eq : p = (Complex.exp ((θ : ℂ) * Complex.I), 0) := Prod.ext hexp.symm hp.2
      rw [← hp_eq]
    · push Not at huc
      exact hε_av_sub (Metric.mem_thickening_iff.mpr
        ⟨col u, ⟨u, ⟨huc.le, mem_closedBall_zero_iff.mp hu⟩, rfl⟩,
          hgcClose u huc.le (mem_closedBall_zero_iff.mp hu)⟩)
        (mem_iUnion.mpr ⟨i, heqy ▸ ⟨y, hy, rfl⟩⟩)
  -- Upgrade `gc` to `D₀ : SmoothCap4D b` with full framing in `W_open \ OtherOutlets`:
  have hgcColInj : InjOn gc {u : Euc2 | d_r ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := fun u hu v hv hguv => by
    rw [hgcCol u hu.1 (hu.2.trans hR.le), hgcCol v hv.1 (hv.2.trans hR.le)] at hguv
    exact hRawInj ⟨by dsimp [d_r] at hu; linarith [hu.1], hu.2.trans_lt (by linarith)⟩
      ⟨by dsimp [d_r] at hv; linarith [hv.1], hv.2.trans_lt (by linarith)⟩ hguv
  obtain ⟨b, D₀, hD₀_core, hD₀_room, _, _⟩ :=
    l4Disk_smoothCap_of_relative_core (r := r_triv) continuous_const (δ := δ_triv) hK
      hVo hDV (by linarith) hd hgcCD hgcImm hgcColInj hgcOpen
      (subset_compl_iff_disjoint_right.mp (hgc_sub_W.trans hWsubK)) (hctrl_triv _)
      (hWopen.sdiff hOtherClosed) (subset_sdiff.mpr ⟨hgc_sub_W, hgc_avoid_other⟩)
      isOpen_univ (subset_univ _)
  have hD₀_fin : (fab2DP D₀.disc).Finite :=
    (hgcFin.preimage (f := fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))
      fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h))).subset
      fun ⟨u, v⟩ ⟨huv, heq⟩ => ⟨u.2, v.2, fun h => huv (Subtype.ext h),
        (hD₀_core u).symm.trans (heq.trans (hD₀_core v))⟩
  -- Pick `d_t ∈ [d_r, 1)` strictly greater than all double-point norms of `D₀`:
  let dpNorms : Finset ℝ := hD₀_fin.toFinset.image fun p => max ‖p.1.1‖ ‖p.2.1‖
  let R_dp : ℝ := if h : dpNorms.Nonempty then dpNorms.max' h else 0
  have hRdp_lt1 : R_dp < 1 := by
    dsimp only [R_dp]; split_ifs with h
    · refine (Finset.max'_lt_iff dpNorms h).mpr fun s hs => ?_
      rcases Finset.mem_image.mp hs with ⟨⟨u, v⟩, hp, rfl⟩
      rw [Set.Finite.mem_toFinset] at hp
      have ho := hgcOpen u.1 u.2 v.1 v.2 (fun he => hp.1 (Subtype.ext he))
        ((hD₀_core u).symm.trans (hp.2.trans (hD₀_core v)))
      exact max_lt ho.1 ho.2
    · exact zero_lt_one
  let d_t : ℝ := max d_r ((R_dp + 1) / 2)
  have hdt_pos : 0 < d_t := lt_max_of_lt_left (by linarith)
  have hdt_lt1 : d_t < 1 := max_lt hd (by linarith)
  have hD₀_central : ∀ x y : ClosedD2, x ≠ y → D₀.disc.core x = D₀.disc.core y →
      ‖x.1‖ < d_t ∧ ‖y.1‖ < d_t := fun x y hxy hEq => by
    have hm : max ‖x.1‖ ‖y.1‖ ∈ dpNorms :=
      Finset.mem_image.mpr ⟨(x, y), hD₀_fin.mem_toFinset.mpr ⟨hxy, hEq⟩, rfl⟩
    have hle : max ‖x.1‖ ‖y.1‖ ≤ R_dp := by
      dsimp only [R_dp]; rw [dite_eq_left ⟨_, hm⟩]; exact Finset.le_max' dpNorms _ hm
    exact ⟨lt_max_of_lt_right (by linarith [le_max_left ‖x.1‖ ‖y.1‖]),
      lt_max_of_lt_right (by linarith [le_max_right ‖x.1‖ ‖y.1‖])⟩
  have hD₀_sign : ∀ x y : ClosedD2, x ≠ y → D₀.disc.core x = D₀.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D₀.disc) (discCoreMap4D D₀.disc) x.1 y.1 ≠ 0 := by
    intro x y hxy hEq
    have ho := hD₀_central x y hxy hEq
    have hcore_eq : ∀ u ∈ ClosedD2, discCoreMap4D D₀.disc u = gc u := fun u hu => by
      rw [discCoreMap4D_eq_core D₀.disc ⟨u, hu⟩]; exact hD₀_core ⟨u, hu⟩
    have hx_ev : discCoreMap4D D₀.disc =ᶠ[𝓝 x.1] gc := Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (ho.1.trans hdt_lt1)))
      fun w hw => hcore_eq w (ball_subset_closedBall hw)
    have hy_ev : discCoreMap4D D₀.disc =ᶠ[𝓝 y.1] gc := Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (ho.2.trans hdt_lt1)))
      fun w hw => hcore_eq w (ball_subset_closedBall hw)
    have hEq_c : discCoreMap4D D₀.disc x.1 = discCoreMap4D D₀.disc y.1 := by
      rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    refine (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_c).mpr fun _ => ?_
    have htr := hgcTr x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h))
      ((hD₀_core x).symm.trans (hEq.trans (hD₀_core y)))
    have hf1 : fderiv ℝ (chartAt Euc4 (discCoreMap4D D₀.disc x.1) ∘ discCoreMap4D D₀.disc) x.1 =
        fderiv ℝ (chartAt Euc4 (gc x.1) ∘ gc) x.1 := by
      rw [hx_ev.eq_of_nhds]; exact (hx_ev.fun_comp _).fderiv_eq
    have hf2 : fderiv ℝ (chartAt Euc4 (discCoreMap4D D₀.disc x.1) ∘ discCoreMap4D D₀.disc) y.1 =
        fderiv ℝ (chartAt Euc4 (gc x.1) ∘ gc) y.1 := by
      rw [hx_ev.eq_of_nhds]; exact (hy_ev.fun_comp _).fderiv_eq
    dsimp only; rw [hf1, hf2]; exact htr
  -- Eliminate all self-triple points inside `{‖u‖ < d_t}`, preserving `extMap` on `{d_t ≤ ‖u‖}`!
  obtain ⟨D', hD'_sub, _, _, hD'_openB, hD'_ext, hD'_bij, hD'_central, _, _, ⟨e_self, he_self⟩,
      _, hD'_no3, _⟩ :=
    p1bStep3_eliminate_bad_self_dp_extMap orient (mE := 0) (bE := Fin.elim0)
      (fun j => Fin.elim0 j) finite_empty D₀.disc hdt_pos hdt_lt1.le zero_lt_one le_rfl
      D₀.bij_fderiv hD₀_central (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (disjoint_empty _) hD₀_sign (fun j => Fin.elim0 j)
  let D_out : SmoothCap4D b :=
    ⟨D', hD'_bij, D₀.open_disj_bdy.mono_left hD'_openB⟩
  have hD'_room : range D'.framing ⊆ W_open \ OtherOutlets := hD'_sub.trans hD₀_room
  refine ⟨b, D_out, d_t, hdt_pos, hdt_lt1, hD'_room.trans sdiff_subset,
    fun u hud hu1 => ?_, fun u hu v hv hne hEq => ?_, fun u hu v hv hne hEq => ?_, ?_,
    fun u hu v hv w hw h12 h13 => ?_, fun i => ?_⟩
  · change D'.extMap (euc2ProdToEuc4 (u, 0)) = _
    rw [hD'_ext u 0 hud, ← show discCoreMap4D D₀.disc u = D₀.disc.extMap (euc2ProdToEuc4 (u, 0)) from rfl,
      discCoreMap4D_eq_core D₀.disc ⟨u, mem_closedBall_zero_iff.mpr hu1⟩, hD₀_core,
      hgcCol u ((le_max_left _ _).trans hud) (hu1.trans hR.le)]
    rfl
  · exact hD'_central ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h))
      (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
  · have hmem : ((⟨u, hu⟩, ⟨v, hv⟩) : ClosedD2 × ClosedD2) ∈ fab2DP D' :=
      ⟨fun h => hne (congrArg Subtype.val h), by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]⟩
    let q0 := e_self.symm ⟨(⟨u, hu⟩, ⟨v, hv⟩), hmem⟩
    have hsg := he_self q0
    rw [Equiv.apply_symm_apply] at hsg
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp
      (hsg.symm ▸ hD₀_sign q0.1.1 q0.1.2 q0.2.1 q0.2.2)
  · have _ : Finite (fab2DP D₀.disc) := hD₀_fin.to_subtype
    have _ : Finite (fab2DP D') := Finite.of_equiv _ e_self
    exact Set.toFinite (fab2DP D')
  · by_contra hnot; push Not at hnot
    exact hD'_no3 ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
      (fun h => hnot.1 (congrArg Subtype.val h))
      (fun h => hnot.2.1 (congrArg Subtype.val h))
      (fun h => hnot.2.2 (congrArg Subtype.val h))
      (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
      (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
  · exact (disjoint_sdiff_self_left.mono_left hD'_room).mono_right
      (subset_iUnion (fun j : ι_av => Φ '' (g_av j).support) i)

end SmoothGenericCap

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_subtower_inessential_avoiding
#print axioms Poincare4DModern.Core.p1bStep3_stage2_child_inessential
#print axioms Poincare4DModern.Core.p1bStep3_stage1_child_inessential_avoiding
#print axioms Poincare4DModern.Core.p1bStep3_stage1_child_inessential
#print axioms Poincare4DModern.Core.p1bStep3_shrink_collar_to_t0'
#print axioms Poincare4DModern.Core.p1bStep3_smoothGenericCap_of_continuousFill
