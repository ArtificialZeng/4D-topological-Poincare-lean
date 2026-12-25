/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA2A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Slice A3A: Axis-Avoidance & `Σ_p`-Preserving `w 0 > 0` Shift + Drop (`SwFinal_99B_Step1BaseCapPushA3A_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA3A_4D`)

Compact (`≤ 20 KiB`), zero-`SwFinal_99B`-dependency Stage-1 B1 (`#668`/`#675`/`#678`/`#683`) primitives:
1. `s1bpKShiftCore` / `s1bpKShiftTall`: compact boxes in `swFinalGroupA4Usub` containing `K_drop` and
   `L_hi '' closedBall 0 (3/64)`, strictly inside `{1 < ‖snd4 w‖ ∧ |w 3| ≤ 1/2}`.
2. `s1bp_axis_avoid_radius`: pure compactness extraction of `r_ax ∈ (0, min (d_g/16) (1/64))` avoiding
   `{w 1 = c₁ ∧ w 3 = 0}` on `s1bpKShiftCore c₁`.
3. `s1bp_posW0_shift_diffeo`: pure `w 0`-axis shift `Φ_shift` supported in `Φ_ch '' s1bpKShiftTall c₁`,
   fixing `{‖(w 1 - c₁, w 3)‖ ≤ r_ax / 2}` (hence pointwise identity on `Σ_p` and the germ) and shifting
   `w 0` strictly positive (`≥ 1/64`) on the full `|w 0| ≤ 3/64, r_ax ≤ ‖(w 1 - c₁, w 3)‖ ≤ 3/64, 67/64 ≤ w 2 ≤ 45/32` plateau.
4. `s1bp_a3_verticalDrop_diffeo`: fiber-preserving vertical drop `Φ_drop` exporting `w 2 = 11/8 → 5/4 ≤ w' 2`
   and `w 2 ≤ 39/32 ∨ 45/32 ≤ w 2 → w' = w`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Stage1ShiftAndDropHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Compact core box `{|w 0| ≤ 1/8, ‖(w 1 - c₁, w 3)‖ ≤ 3/32, 1 + 1/32 ≤ w 2 ≤ 45/32}`
matching `Step1SigmaGraph4D`'s `Σ_p` characterization. -/
def s1bpKShiftCore (c₁ : ℝ) : Set Euc4 :=
  {w : Euc4 | |w 0| ≤ 1 / 8 ∧ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ 3 / 32 ∧
    1 + 1 / 32 ≤ w 2 ∧ w 2 ≤ 45 / 32}

/-- Compact tall shift support box `{|w 0| ≤ 1/8, ‖(w 1 - c₁, w 3)‖ ≤ 3/32, 1 + 1/32 ≤ w 2 ≤ 91/64}`. -/
def s1bpKShiftTall (c₁ : ℝ) : Set Euc4 :=
  {w : Euc4 | |w 0| ≤ 1 / 8 ∧ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ 3 / 32 ∧
    1 + 1 / 32 ≤ w 2 ∧ w 2 ≤ 91 / 64}

private lemma s1bp_cont_uproj (c₁ : ℝ) :
    Continuous (fun w : Euc4 => WithLp.toLp 2 ![w 1 - c₁, w 3] : Euc4 → Euc 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
    fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.sub continuous_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous)

lemma s1bp_KShiftCore_sub_KShiftTall (c₁ : ℝ) :
    s1bpKShiftCore c₁ ⊆ s1bpKShiftTall c₁ :=
  fun _ hw => ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.trans (by norm_num)⟩

lemma s1bp_isCompact_KShiftTall (c₁ : ℝ) : IsCompact (s1bpKShiftTall c₁) := by
  have hcl : IsClosed (s1bpKShiftTall c₁) :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (s1bp_cont_uproj c₁).norm continuous_const).inter
        ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const)))
  refine (isCompact_closedBall (0 : Euc4) (|c₁| + 4)).of_isClosed_subset hcl fun w hw => ?_
  rw [mem_closedBall_zero_iff]
  have hw1 : |w 1 - c₁| ≤ 3 / 32 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![w 1 - c₁, w 3]) 0).trans hw.2.1
  have hw3 : |w 3| ≤ 3 / 32 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![w 1 - c₁, w 3]) 1).trans hw.2.1
  have hw1a : |w 1| ≤ |c₁| + 3 / 32 := by
    have := abs_add_le (w 1 - c₁) c₁; rw [sub_add_cancel] at this; linarith
  have hsq : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
  have h0s : (w 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 0), hw.1]
  have h1s : (w 1) ^ 2 ≤ (|c₁| + 3 / 32) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 1), abs_nonneg c₁]
  have h2s : (w 2) ^ 2 ≤ (91 / 64 : ℝ) ^ 2 := by nlinarith [hw.2.2.1, hw.2.2.2]
  have h3s : (w 3) ^ 2 ≤ (3 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 3)]
  nlinarith [norm_nonneg w, abs_nonneg c₁]

lemma s1bp_isCompact_KShiftCore (c₁ : ℝ) : IsCompact (s1bpKShiftCore c₁) := by
  have hcl : IsClosed (s1bpKShiftCore c₁) :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (s1bp_cont_uproj c₁).norm continuous_const).inter
        ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const)))
  exact (s1bp_isCompact_KShiftTall c₁).of_isClosed_subset hcl (s1bp_KShiftCore_sub_KShiftTall c₁)

lemma s1bp_KShiftTall_sub_Usub {c₁ : ℝ} (hc1 : |c₁| ≤ 57 / 200) :
    s1bpKShiftTall c₁ ⊆ swFinalGroupA4Usub := fun w hw => by
  have hw1 : |w 1 - c₁| ≤ 3 / 32 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![w 1 - c₁, w 3]) 0).trans hw.2.1
  have hw3 : |w 3| ≤ 3 / 32 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![w 1 - c₁, w 3]) 1).trans hw.2.1
  have hw1a : |w 1| < 11 / 16 := by
    have := abs_add_le (w 1 - c₁) c₁; rw [sub_add_cancel] at this; linarith
  refine ⟨hw.1.trans_lt (by norm_num), hw1a, ?_⟩
  have hsq := s1bp_snd_norm_sq w
  have h3s : (w 3) ^ 2 ≤ (3 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 3)]
  nlinarith [norm_nonneg (euc4SndCLM w), hw.2.2.1, hw.2.2.2]

lemma s1bp_KShiftTall_snd_gt_one {c₁ : ℝ} {w : Euc4} (hw : w ∈ s1bpKShiftTall c₁) :
    1 < ‖euc4SndCLM w‖ ∧ |w 3| ≤ 1 / 2 := by
  have hw3 : |w 3| ≤ 3 / 32 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![w 1 - c₁, w 3]) 1).trans hw.2.1
  have hsq := s1bp_snd_norm_sq w
  exact ⟨by nlinarith [norm_nonneg (euc4SndCLM w), hw.2.2.1, sq_nonneg (w 3)], hw3.trans (by norm_num)⟩

lemma s1bp_Kdrop_sub_KShiftCore (c₁ : ℝ) :
    {w : Euc4 | |w 0| ≤ 1 / 32 ∧ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ 7 / 160 ∧
      39 / 32 ≤ w 2 ∧ w 2 ≤ 45 / 32} ⊆ s1bpKShiftCore c₁ :=
  fun _ hw => ⟨hw.1.trans (by norm_num), hw.2.1.trans (by norm_num), (by norm_num : (1 + 1 / 32 : ℝ) ≤ 39 / 32).trans hw.2.2.1, hw.2.2.2⟩

lemma s1bp_Lhi_closedBall_sub_KShiftCore (c₁ : ℝ) {z : Euc4} (hz : ‖z‖ ≤ 3 / 64) :
    WithLp.toLp 2 ![z 2, c₁ + z 0, 11 / 8 + (1 / 512 : ℝ) * z 3, z 1] ∈ s1bpKShiftCore c₁ := by
  have hc (k : Fin 4) : |z k| ≤ 3 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z k).trans hz
  have hsq : ‖WithLp.toLp 2 ![c₁ + z 0 - c₁, z 1]‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
  have h13 : ‖WithLp.toLp 2 ![c₁ + z 0 - c₁, z 1]‖ ≤ 3 / 64 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 ![c₁ + z 0 - c₁, z 1]), norm_nonneg z, hz]
  have h3b := abs_le.mp (hc 3)
  refine ⟨by change |z 2| ≤ 1 / 8; linarith [hc 2], by simpa using h13.trans (by norm_num), ?_, ?_⟩
  · change 1 + 1 / 32 ≤ 11 / 8 + (1 / 512 : ℝ) * z 3; linarith [h3b.1]
  · change 11 / 8 + (1 / 512 : ℝ) * z 3 ≤ 45 / 32; linarith [h3b.2]

/-- **Theorem 1 (`s1bp_axis_avoid_radius`)**:
Pure compactness extraction of `r_ax ∈ (0, min (d_g/16) (1/64))` avoiding `{w 1 = c₁ ∧ w 3 = 0}`
throughout `s1bpKShiftCore c₁`. -/
theorem s1bp_axis_avoid_radius
    {Φ_ch : Euc4 → M} {c₁ : ℝ} (hc1 : |c₁| ≤ 57 / 200)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_ch swFinalGroupA4Usub)
    {D_0 : Euc 2 → M} (hD_cont : ContinuousOn D_0 (Metric.ball (0 : Euc 2) 1))
    {p₀ : Euc 2} {a_p d_g : ℝ} (hd0 : 0 < d_g) (hSub : Metric.closedBall p₀ a_p ⊆ Metric.ball (0 : Euc 2) 1)
    (hNoAxis : ∀ u' ∈ Metric.closedBall p₀ a_p, d_g ≤ ‖u' - p₀‖ →
      ∀ w ∈ s1bpKShiftCore c₁, D_0 u' = Φ_ch w → ¬(w 1 = c₁ ∧ w 3 = 0)) :
    ∃ r_ax : ℝ, 0 < r_ax ∧ r_ax < min (d_g / 16) (1 / 64) ∧
      ∀ u' ∈ Metric.closedBall p₀ a_p, d_g ≤ ‖u' - p₀‖ →
        ∀ w ∈ s1bpKShiftCore c₁, D_0 u' = Φ_ch w →
          r_ax ≤ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ := by
  let K_u : Set (Euc 2) := Metric.closedBall p₀ a_p ∩ {u' : Euc 2 | d_g ≤ ‖u' - p₀‖}
  have hKu_cpt : IsCompact K_u :=
    (isCompact_closedBall p₀ a_p).inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  let K_pair : Set (Euc 2 × Euc4) := {q ∈ K_u ×ˢ s1bpKShiftCore c₁ | D_0 q.1 = Φ_ch q.2}
  have hKp_cpt : IsCompact K_pair := by
    have hD_c : ContinuousOn (fun q : Euc 2 × Euc4 => D_0 q.1) (K_u ×ˢ s1bpKShiftCore c₁) :=
      (hD_cont.mono (Set.inter_subset_left.trans hSub)).comp continuousOn_fst (fun _ h => (by exact h.1))
    have hΦ_c : ContinuousOn (fun q : Euc 2 × Euc4 => Φ_ch q.2) (K_u ×ˢ s1bpKShiftCore c₁) :=
      (hΦ_cd.continuousOn.mono ((s1bp_KShiftCore_sub_KShiftTall c₁).trans (s1bp_KShiftTall_sub_Usub hc1))).comp
        continuousOn_snd (fun _ h => (by exact h.2))
    have hcl_in : IsClosed {q : K_u ×ˢ s1bpKShiftCore c₁ | D_0 q.1.1 = Φ_ch q.1.2} :=
      isClosed_eq hD_c.domRestrict hΦ_c.domRestrict
    have hKprod : IsCompact (K_u ×ˢ s1bpKShiftCore c₁) := hKu_cpt.prod (s1bp_isCompact_KShiftCore c₁)
    have hEqS : K_pair = Subtype.val '' {q : K_u ×ˢ s1bpKShiftCore c₁ | D_0 q.1.1 = Φ_ch q.1.2} := by
      ext ⟨u', w⟩; simp [K_pair, and_comm]
    rw [hEqS]
    have : CompactSpace (K_u ×ˢ s1bpKShiftCore c₁) := isCompact_iff_compactSpace.mp hKprod
    exact hcl_in.isCompact.image continuous_subtype_val
  let φ : Euc 2 × Euc4 → ℝ := fun q => ‖WithLp.toLp 2 ![q.2 1 - c₁, q.2 3]‖
  have hφ_cont : Continuous φ := ((s1bp_cont_uproj c₁).comp continuous_snd).norm
  have hφ_pos : ∀ q ∈ K_pair, 0 < φ q := by
    rintro ⟨u', w⟩ ⟨⟨⟨hu_cb, hu_ge⟩, hw_kc⟩, hEq⟩
    by_contra hle; push Not at hle
    have hvec : WithLp.toLp 2 ![w 1 - c₁, w 3] = (0 : Euc 2) :=
      norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    exact hNoAxis u' hu_cb hu_ge w hw_kc hEq
      ⟨sub_eq_zero.mp (by simpa using congrArg (fun v : Euc 2 => v 0) hvec),
        by simpa using congrArg (fun v : Euc 2 => v 1) hvec⟩
  have hmin_lt : min (d_g / 32) (1 / 128 : ℝ) < min (d_g / 16) (1 / 64 : ℝ) :=
    lt_min ((min_le_left _ _).trans_lt (by linarith)) ((min_le_right _ _).trans_lt (by norm_num))
  by_cases hne : K_pair.Nonempty
  · obtain ⟨q₀, hq₀, hmin⟩ := hKp_cpt.exists_isMinOn hne hφ_cont.continuousOn
    refine ⟨min (min (d_g / 32) (1 / 128)) (φ q₀),
      lt_min (lt_min (div_pos hd0 (by norm_num)) (by norm_num)) (hφ_pos q₀ hq₀),
      (min_le_left _ _).trans_lt hmin_lt, fun u' hu_cb hu_ge w hw_kc hEq => ?_⟩
    have hmem : (u', w) ∈ K_pair := ⟨⟨⟨hu_cb, hu_ge⟩, hw_kc⟩, hEq⟩
    exact (min_le_right _ _).trans (isMinOn_iff.mp hmin (u', w) hmem)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨min (d_g / 32) (1 / 128), lt_min (div_pos hd0 (by norm_num)) (by norm_num),
      hmin_lt,
      fun u' hu_cb hu_ge w hw_kc hEq => by
        have hm : (u', w) ∈ K_pair := ⟨⟨⟨hu_cb, hu_ge⟩, hw_kc⟩, hEq⟩
        rw [hne] at hm; exact hm.elim⟩

/-- **Theorem 2 (`s1bp_posW0_shift_diffeo`)**:
Pure `w 0`-axis shift `Φ_shift` supported strictly in `Φ_ch '' s1bpKShiftTall c₁`, fixing
`{‖(w 1 - c₁, w 3)‖ ≤ r_ax / 2}` (hence pointwise identity on `Σ_p` and the germ), preserving
`(w 1, w 2, w 3)` everywhere, and shifting `w 0` strictly positive (`≥ 1/64`) on the full
`|w 0| ≤ 3/64, r_ax ≤ ‖(w 1 - c₁, w 3)‖ ≤ 3/64, 67/64 ≤ w 2 ≤ 45/32` plateau. -/
theorem s1bp_posW0_shift_diffeo
    {Φ_ch : Euc4 → M} {c₁ : ℝ} (hc1 : |c₁| ≤ 57 / 200)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_ch swFinalGroupA4Usub)
    (hΦ_bij : ∀ z ∈ swFinalGroupA4Usub,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch z) ∘ Φ_ch) z))
    (hΦ_inj : Set.InjOn Φ_ch swFinalGroupA4Usub)
    {r_ax : ℝ} (hr0 : 0 < r_ax) (hr_lt : r_ax < 1 / 64) :
    ∃ Φ_shift : SmoothDiffeo4D M,
      (∀ y : M, y ∉ Φ_ch '' s1bpKShiftCore c₁ → Φ_shift y = y) ∧
      (∀ w ∈ swFinalGroupA4Usub, ∃ w' ∈ swFinalGroupA4Usub,
        Φ_shift (Φ_ch w) = Φ_ch w' ∧ w' 1 = w 1 ∧ w' 2 = w 2 ∧ w' 3 = w 3 ∧
        (‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ r_ax / 2 → w' = w) ∧
        (|w 0| ≤ 3 / 64 → r_ax ≤ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ →
          ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ 3 / 64 → 67 / 64 ≤ w 2 → w 2 ≤ 179 / 128 →
          1 / 64 ≤ w' 0) ∧
        (w 0 = 0 → ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ 3 / 64 → 67 / 64 ≤ w 2 → w 2 ≤ 179 / 128 →
          0 ≤ w' 0 ∧ (w' 0 = 0 → w' = w))) := by
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let B_tall : Set Euc4 :=
    {w : Euc4 | |w 0| < 15 / 128 ∧ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ < 5 / 64 ∧
      267 / 256 < w 2 ∧ w 2 < 359 / 256}
  have hBt_open : IsOpen B_tall :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (s1bp_cont_uproj c₁).norm continuous_const).inter
        ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const)))
  have hBK : B_tall ⊆ s1bpKShiftCore c₁ := fun _ hw =>
    ⟨hw.1.le.trans (by norm_num), hw.2.1.le.trans (by norm_num),
      (by norm_num : (1 + 1 / 32 : ℝ) ≤ 267 / 256).trans hw.2.2.1.le,
      hw.2.2.2.le.trans (by norm_num)⟩
  have hKU : s1bpKShiftCore c₁ ⊆ swFinalGroupA4Usub :=
    (s1bp_KShiftCore_sub_KShiftTall c₁).trans (s1bp_KShiftTall_sub_Usub hc1)
  let rSq : Euc4 → ℝ := fun w => (w 1 - c₁) ^ 2 + (w 3) ^ 2
  have hrSq_eq (w : Euc4) : rSq w = ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [rSq, Real.norm_eq_abs, sq_abs]
  let f1 : Euc4 → ℝ := fun w => 1 - swBBPushPlateau1D ((r_ax / 2) ^ 2) (r_ax ^ 2) (rSq w)
  let f2 : Euc4 → ℝ := fun w => swBBPushPlateau1D ((3 / 64 : ℝ) ^ 2) ((5 / 64 : ℝ) ^ 2) (rSq w)
  let f3 : Euc4 → ℝ := fun w => swBBPushPlateau1D (45 / 256) (23 / 128) (w 2 - 313 / 256)
  let χ₀ : Euc4 → ℝ := fun w => f1 w * f2 w * f3 w
  have hrSq_cd : ContDiff ℝ ∞ rSq :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.sub contDiff_const).pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2)
  have hχ_cd : ContDiff ℝ ∞ χ₀ :=
    ((contDiff_const.sub ((swBBPushPlateau1D_contDiff _ _).comp hrSq_cd)).mul
      ((swBBPushPlateau1D_contDiff _ _).comp hrSq_cd)).mul
      ((swBBPushPlateau1D_contDiff _ _).comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.sub contDiff_const))
  have hχ_indep (w : Euc4) (t : ℝ) : χ₀ (w + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = χ₀ w := by
    simp [χ₀, f1, f2, f3, rSq, EuclideanSpace.single]
  have hχ_bounds (w : Euc4) : 0 ≤ χ₀ w ∧ χ₀ w ≤ 1 := by
    have h1 := swBBPushPlateau1D_bounds ((r_ax / 2) ^ 2) (r_ax ^ 2) (rSq w)
    have h2 := swBBPushPlateau1D_bounds ((3 / 64 : ℝ) ^ 2) ((5 / 64 : ℝ) ^ 2) (rSq w)
    have h3 := swBBPushPlateau1D_bounds (45 / 256) (23 / 128) (w 2 - 313 / 256)
    have hf1 : 0 ≤ f1 w ∧ f1 w ≤ 1 := ⟨by dsimp [f1]; linarith, by dsimp [f1]; linarith⟩
    have hf2 : 0 ≤ f2 w ∧ f2 w ≤ 1 := h2
    have hf3 : 0 ≤ f3 w ∧ f3 w ≤ 1 := h3
    have h12 : 0 ≤ f1 w * f2 w ∧ f1 w * f2 w ≤ 1 := ⟨mul_nonneg hf1.1 hf2.1, by nlinarith⟩
    exact ⟨mul_nonneg h12.1 hf3.1, by dsimp [χ₀]; nlinarith⟩
  have hχ_bd (w : Euc4) : |χ₀ w| ≤ 1 := by
    rw [abs_of_nonneg (hχ_bounds w).1]; exact (hχ_bounds w).2
  obtain ⟨Φ₀, hΦ₀_cd, hΦ₀_symm, hΦ₀_keep, hΦ₀_fix, hΦ₀_lin⟩ :=
    swBBPush_kStep_coordShift4D (0 : Fin 4) hχ_cd hχ_indep hχ_bd
      (a := 7 / 64) (b := 15 / 128) (by norm_num) (by norm_num) (1 / 16 : ℝ)
  let ψ : SmoothEucDiffeo 4 := ⟨Φ₀.toEquiv, hΦ₀_cd, hΦ₀_symm⟩
  have hψ_fix (w : Euc4) (hw : w ∉ B_tall) : ψ.toEquiv w = w := by
    have hnot : 15 / 128 ≤ |w 0| ∨ 5 / 64 ≤ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ∨
        w 2 ≤ 267 / 256 ∨ 359 / 256 ≤ w 2 := by
      by_contra h; push Not at h; exact hw ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    apply (hΦ₀_fix w _).1
    rcases hnot with h0 | h13 | h2a | h2b
    · exact Or.inr h0
    · left; dsimp only [χ₀, f2]
      have hge : (5 / 64 : ℝ) ^ 2 ≤ |rSq w| := by
        rw [hrSq_eq, abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg (WithLp.toLp 2 ![w 1 - c₁, w 3])]
      rw [swBBPushPlateau1D_zero_of_ge (by positivity) (by norm_num) hge, mul_zero, zero_mul]
    · left; dsimp only [χ₀, f3]
      have hge : 23 / 128 ≤ |w 2 - 313 / 256| := by rw [abs_of_nonpos (by linarith)]; linarith
      rw [swBBPushPlateau1D_zero_of_ge (by norm_num) (by norm_num) hge, mul_zero]
    · left; dsimp only [χ₀, f3]
      have hge : 23 / 128 ≤ |w 2 - 313 / 256| := by rw [abs_of_nonneg (by linarith)]; linarith
      rw [swBBPushPlateau1D_zero_of_ge (by norm_num) (by norm_num) hge, mul_zero]
  obtain ⟨Φ_shift, hΦs_on, hΦs_out, _⟩ := exists_smoothDiffeo4D_of_compact_supported
    hU_open hBt_open (s1bp_isCompact_KShiftCore c₁) hBK hKU
    hΦ_cd hΦ_bij hΦ_inj ψ hψ_fix
  refine ⟨Φ_shift, fun y hy => hΦs_out y fun ⟨z, hzB, hzE⟩ => hy ⟨z, hBK hzB, hzE⟩, fun w hwU => ?_⟩
  have hΦs_eq : Φ_shift (Φ_ch w) = Φ_ch (ψ.toEquiv w) ∧ ψ.toEquiv w ∈ swFinalGroupA4Usub := by
    by_cases hwB : w ∈ B_tall
    · have hψB : ψ.toEquiv w ∈ B_tall := by
        by_contra hnot; exact hnot ((ψ.toEquiv.injective (hψ_fix _ hnot)).symm ▸ hwB)
      exact ⟨hΦs_on w (hBK hwB), hKU (hBK hψB)⟩
    · rw [hψ_fix w hwB]
      exact ⟨hΦs_out _ (by rintro ⟨z, hzB, hEq⟩; exact hwB (hΦ_inj (hKU (hBK hzB)) hwU hEq ▸ hzB)), hwU⟩
  refine ⟨ψ.toEquiv w, hΦs_eq.2, hΦs_eq.1,
    hΦ₀_keep w 1 (by decide), hΦ₀_keep w 2 (by decide), hΦ₀_keep w 3 (by decide), ?_, ?_, ?_⟩
  · intro hsmall
    apply (hΦ₀_fix w (Or.inl ?_)).1
    dsimp only [χ₀, f1]
    have hle : |rSq w| ≤ (r_ax / 2) ^ 2 := by
      rw [hrSq_eq, abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg (WithLp.toLp 2 ![w 1 - c₁, w 3])]
    have hlt : (r_ax / 2) ^ 2 < r_ax ^ 2 := by nlinarith
    rw [swBBPushPlateau1D_one_of_le (by positivity) hlt hle, sub_self, zero_mul, zero_mul]
  · intro hw0 hr_ge hr_le hw2_lo hw2_hi
    have hf1 : f1 w = 1 := by
      dsimp only [f1]
      have hge : r_ax ^ 2 ≤ |rSq w| := by
        rw [hrSq_eq, abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg (WithLp.toLp 2 ![w 1 - c₁, w 3])]
      rw [swBBPushPlateau1D_zero_of_ge (by positivity) (by nlinarith) hge, sub_zero]
    have hf2 : f2 w = 1 := by
      dsimp only [f2]
      have hle : |rSq w| ≤ (3 / 64 : ℝ) ^ 2 := by
        rw [hrSq_eq, abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg (WithLp.toLp 2 ![w 1 - c₁, w 3])]
      exact swBBPushPlateau1D_one_of_le (by positivity) (by norm_num) hle
    have hf3 : f3 w = 1 := by
      dsimp only [f3]
      have hle : |w 2 - 313 / 256| ≤ 45 / 256 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) hle
    have hχ1 : χ₀ w = 1 := by dsimp only [χ₀]; rw [hf1, hf2, hf3]; norm_num
    have hw0_b := abs_le.mp hw0
    have hlin := hΦ₀_lin w (by linarith) (by rw [hχ1, mul_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
    change (Φ₀ w) 0 ≥ 1 / 64; rw [hlin, hχ1]; simp [EuclideanSpace.single]; linarith
  · intro hw0 _ _ _
    obtain ⟨hχ0, hχ1⟩ := hχ_bounds w
    have hlin := hΦ₀_lin w (by rw [hw0, abs_zero]; norm_num) (by
      rw [hw0, zero_add, abs_of_nonneg (mul_nonneg (by norm_num) hχ0)]; nlinarith)
    have h0eq : (ψ.toEquiv w) 0 = (1 / 16 : ℝ) * χ₀ w := by
      change (Φ₀ w) 0 = _; rw [hlin]; simp [EuclideanSpace.single, hw0]
    refine ⟨by rw [h0eq]; positivity, fun hzero => ?_⟩
    have hχz : χ₀ w = 0 := by linarith
    change Φ₀ w = w; rw [hlin, hχz, mul_zero, zero_smul, add_zero]

end Stage1ShiftAndDropHelpers

#print axioms s1bp_axis_avoid_radius
#print axioms s1bp_posW0_shift_diffeo

end Poincare4DModern.Core
