import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01C1_ModelCollectAndNotch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03B_LensSurgeryAndStagePushOut4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3AmbientWhitneyPostcomp4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` — Module R2B_04A: 4D Finger-Slit Push Diffeomorphism Engine (Obstruction 12 Resolver)
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_04A_FingerSlitDiffeo4D`)

Provides the exact compactly-supported 4D smooth diffeomorphism engine that pushes a Stage-2 top cap
along a smooth immersed Whitney disc `W : FramedWhitneyDiscOnCollar4D` past finitely many transverse
interior hits `Q ⊆ parabLensInt2D` with deleted Stage-1 puncture disks `D_punct°(l, j)` (resolving
Obstruction 12 cleanly via global diffeomorphism transport `W.postcompose_supported` and
`SmoothCap4D.mapDiffeoRel`):

1. **`r2b_exists_slanted_upward_segments`**:
   Given finitely many target points `q : Fin N → Euc 2` in `parabLensInt2D` and any finite forbidden
   set `B ⊆ Euc 2` disjoint from `Set.range q`, finds a small slope `|m| < m_max` (`≤ 1/8`) such that
   the `N` slanted upward segments `γ a t = (q a 0 + m * (t - q a 1), t)` (`t ∈ [q a 1, t_top a]`)
   are pairwise disjoint, stay in `parabLensInt2D` for `t < t_top a`, hit `parabLensBdry2D` ONLY at
   their top endpoints `(s_top a, 1 - s_top a ^ 2)` (`|s_top a| < 1`), and avoid all of `B`.
2. **`r2b_single_slit_push_euc4`**:
   Explicit compactly-supported `SmoothEucDiffeo 4` built by iterating the exact-invariant Euler flow
   `V(x, y, z, w) = β_xw(x, w) * β_u(y - m*(z - q 1)) * β_v(z) • (0, -m, -1, 0)`:
   - fixes `x`, `w`, and `u = y - m * (z - q 1)` identically,
   - maps `parabLens2D` strictly into `parabLens2D \ {q}`,
   - never increases `z`, and shifts `y` by at most `2 * |m|` on `parabLens2D` (preserving
     downward-closed vertical corridors `(A_lo, A_hi)`!).
3. **`r2b_finger_slit_clear_finite_hits_one`**:
   Lifts `N` pairwise-disjoint slanted tubes through `W.Ψ_W` via `r2b_injOn_open_nhds_of_compact` and
   `SwarmV5.exists_smoothDiffeo4D_of_compact_supported` to a global `Ψ : SmoothDiffeo4D M` supported
   strictly inside an open subset `U_slit ⊆ W.Ψ_W '' thickening W.r_W parabLens4D` avoiding any
   closed `Z_keep` disjoint from `W.wCore '' ⋃ a, γ a`, clearing `Z_kill` from `Ψ '' (W.wCore '' parabLens2D)`
   while preserving `W.Ψ_W '' thickening W.r_W parabLens4D` and vertical corridors verbatim!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators Classical

/-! ## Section 1: Pairwise-Disjoint Slanted Upward Segments in `parabLens2D` -/

section SlantedUpwardSegments

/-- Slanted upward ray in `Euc 2` with slope `m` starting at `q` parameterized by vertical height `t`. -/
def r2bSlantPt (q : Euc 2) (m t : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![q 0 + m * (t - q 1), t]

lemma r2bSlantPt_continuous (q : Euc 2) (m : ℝ) : Continuous (r2bSlantPt q m) := by
  have hpi : Continuous (fun t : ℝ => fun k : Fin 2 => (![q 0 + m * (t - q 1), t] : Fin 2 → ℝ) k) := by
    refine continuous_pi fun k => ?_; fin_cases k
    · exact continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    · exact continuous_id
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

lemma r2bSlantPt_apply (q : Euc 2) (m t : ℝ) :
    (r2bSlantPt q m t) 0 = q 0 + m * (t - q 1) ∧ (r2bSlantPt q m t) 1 = t :=
  ⟨rfl, rfl⟩

/-- Unique upper-parabola intersection height `t_top ∈ (q 1, 1]` along the slanted ray `r2bSlantPt q m`
for `q ∈ parabLensInt2D` and `|m| < min (1/8) ((1 - |q 0|) / 4)`. -/
lemma r2b_exists_slant_top_height {q : Euc 2} (hq : q ∈ parabLensInt2D)
    {m : ℝ} (hm8 : |m| ≤ 1 / 8) (hmq : |m| < (1 - |q 0|) / 4) :
    ∃ t_top : ℝ,
      q 1 < t_top ∧ t_top ≤ 1 ∧
      t_top = 1 - (q 0 + m * (t_top - q 1)) ^ 2 ∧
      |q 0 + m * (t_top - q 1)| < 1 ∧
      (∀ t ∈ Set.Ico (q 1) t_top, r2bSlantPt q m t ∈ parabLensInt2D) ∧
      (∀ t ∈ Set.Icc (q 1) t_top, r2bSlantPt q m t ∈ parabLens2D) ∧
      (∀ t ∈ Set.Icc (q 1) t_top, |q 0 + m * (t - q 1)| < (1 + |q 0|) / 2) := by
  have hq0_lt : |q 0| < 1 := hq.1
  have hq1_gt : -1 < q 1 := by nlinarith [hq.2.1, sq_nonneg (q 0)]
  have hq1_lt : q 1 < 1 := by nlinarith [hq.2.2, sq_nonneg (q 0)]
  have hbound_x : ∀ t ∈ Set.Icc (q 1) 1, |q 0 + m * (t - q 1)| < (1 + |q 0|) / 2 := fun t ht => by
    have hdt : 0 ≤ t - q 1 := by linarith [ht.1]
    have hdt2 : t - q 1 < 2 := by linarith [ht.2]
    have h1 : |q 0 + m * (t - q 1)| ≤ |q 0| + |m| * (t - q 1) := by
      calc |q 0 + m * (t - q 1)| ≤ |q 0| + |m * (t - q 1)| := abs_add_le _ _
        _ = |q 0| + |m| * (t - q 1) := by rw [abs_mul, abs_of_nonneg hdt]
    have h2 : |m| * (t - q 1) < (1 - |q 0|) / 2 := by
      nlinarith [abs_nonneg m]
    linarith
  let f : ℝ → ℝ := fun t => t + (q 0 + m * (t - q 1)) ^ 2 - 1
  have hf_cont : Continuous f :=
    (continuous_id.add ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).pow 2)).sub
      continuous_const
  have hf_lo : f (q 1) < 0 := by
    dsimp only [f]; rw [sub_self, mul_zero, add_zero]; linarith [hq.2.2]
  have hf_hi : 0 ≤ f 1 := by
    dsimp only [f]; nlinarith [sq_nonneg (q 0 + m * (1 - q 1))]
  have hf_strict : ∀ t₁ t₂ : ℝ, q 1 ≤ t₁ → t₁ < t₂ → t₂ ≤ 1 → f t₁ < f t₂ := fun t₁ t₂ h1 h12 h2 => by
    have hdiff : f t₂ - f t₁ = (t₂ - t₁) * (1 + m * (2 * q 0 + m * ((t₁ - q 1) + (t₂ - q 1)))) := by
      dsimp only [f]; ring
    have hsum : |(t₁ - q 1) + (t₂ - q 1)| ≤ 4 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hin : |2 * q 0 + m * ((t₁ - q 1) + (t₂ - q 1))| ≤ 5 / 2 := by
      calc |2 * q 0 + m * ((t₁ - q 1) + (t₂ - q 1))|
          ≤ |2 * q 0| + |m * ((t₁ - q 1) + (t₂ - q 1))| := abs_add_le _ _
        _ = 2 * |q 0| + |m| * |(t₁ - q 1) + (t₂ - q 1)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * 1 + (1 / 8) * 4 := by
            nlinarith [abs_nonneg m, abs_nonneg ((t₁ - q 1) + (t₂ - q 1))]
        _ = 5 / 2 := by norm_num
    have hprod : |m * (2 * q 0 + m * ((t₁ - q 1) + (t₂ - q 1)))| ≤ 5 / 16 := by
      rw [abs_mul]; nlinarith [abs_nonneg m, abs_nonneg (2 * q 0 + m * ((t₁ - q 1) + (t₂ - q 1)))]
    have hpos : 0 < 1 + m * (2 * q 0 + m * ((t₁ - q 1) + (t₂ - q 1))) := by
      linarith [(abs_le.mp hprod).1]
    nlinarith
  obtain ⟨t_top, ht_mem, hft⟩ :=
    intermediate_value_Icc hq1_lt.le hf_cont.continuousOn ⟨hf_lo.le, hf_hi⟩
  have ht_gt : q 1 < t_top := by
    refine lt_of_le_of_ne ht_mem.1 fun heq => ?_
    rw [← heq] at hft; linarith
  have hgt_low : ∀ t ∈ Set.Icc (q 1) t_top, (q 0 + m * (t - q 1)) ^ 2 - 1 < t := fun t ht => by
    have hdt : 0 ≤ t - q 1 := by linarith [ht.1]
    have hdt2 : t - q 1 ≤ 2 := by linarith [ht.2, ht_mem.2]
    have hdiff : (t - ((q 0 + m * (t - q 1)) ^ 2 - 1)) - (q 1 - (q 0 ^ 2 - 1)) =
        (t - q 1) * (1 - m * (2 * q 0 + m * (t - q 1))) := by ring
    have hin : |2 * q 0 + m * (t - q 1)| ≤ 9 / 4 := by
      calc |2 * q 0 + m * (t - q 1)| ≤ |2 * q 0| + |m * (t - q 1)| := abs_add_le _ _
        _ = 2 * |q 0| + |m| * (t - q 1) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hdt]
        _ ≤ 2 * 1 + (1 / 8) * 2 := by nlinarith [abs_nonneg m]
        _ = 9 / 4 := by norm_num
    have hprod : |m * (2 * q 0 + m * (t - q 1))| ≤ 9 / 32 := by
      rw [abs_mul]; nlinarith [abs_nonneg m, abs_nonneg (2 * q 0 + m * (t - q 1))]
    have hpos : 0 ≤ 1 - m * (2 * q 0 + m * (t - q 1)) := by linarith [(abs_le.mp hprod).2]
    nlinarith [hq.2.1]
  refine ⟨t_top, ht_gt, ht_mem.2, by dsimp only [f] at hft; linarith,
    (hbound_x t_top ht_mem).trans (by linarith), ?_, ?_,
    fun t ht => hbound_x t ⟨ht.1, ht.2.trans ht_mem.2⟩⟩
  · intro t ht
    have hlt_f : f t < 0 := by rw [← hft]; exact hf_strict t t_top ht.1 ht.2 ht_mem.2
    refine ⟨(hbound_x t ⟨ht.1, ht.2.le.trans ht_mem.2⟩).trans (by linarith),
      hgt_low t ⟨ht.1, ht.2.le⟩, ?_⟩
    change t < 1 - (q 0 + m * (t - q 1)) ^ 2
    dsimp only [f] at hlt_f; linarith
  · intro t ht
    have hle_f : f t ≤ 0 := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hft.le
      · exact (by rw [← hft]; exact hf_strict t t_top ht.1 hlt ht_mem.2 : f t < 0).le
    refine ⟨((hbound_x t ⟨ht.1, ht.2.trans ht_mem.2⟩).trans (by linarith)).le,
      (hgt_low t ht).le, ?_⟩
    change t ≤ 1 - (q 0 + m * (t - q 1)) ^ 2
    dsimp only [f] at hle_f; linarith

/-- **Finite Slanted Upward Segment Selector (`r2b_exists_slanted_upward_segments`)**:
Given `N` distinct target points `q : Fin N → Euc 2` in `parabLensInt2D`, a finite forbidden set
`B ⊆ Euc 2` disjoint from `Set.range q`, and `m_max > 0`, chooses a single slope `m` with `|m| < m_max`
and `|m| ≤ 1/8` such that the `N` slanted upward segments `γ_a := r2bSlantPt (q a) m '' Icc (q a 1) (t_top a)`
are pairwise disjoint, avoid `B`, lie in `parabLensInt2D` below `t_top a`, and meet `parabLensBdry2D`
only at their top endpoints `(s_top a, 1 - s_top a ^ 2)` (`|s_top a| < 1`). -/
theorem r2b_exists_slanted_upward_segments
    {N : ℕ} {q : Fin N → Euc 2} (hq_int : ∀ a, q a ∈ parabLensInt2D)
    (hq_inj : Function.Injective q)
    {B : Set (Euc 2)} (hB_fin : B.Finite) (hB_disj : ∀ a, q a ∉ B)
    {m_max : ℝ} (hm_max : 0 < m_max) :
    ∃ (m : ℝ) (t_top : Fin N → ℝ),
      |m| < m_max ∧ |m| ≤ 1 / 8 ∧
      (∀ a, |m| < (1 - |q a 0|) / 4) ∧
      (∀ a, q a 1 < t_top a ∧ t_top a ≤ 1 ∧
        t_top a = 1 - (q a 0 + m * (t_top a - q a 1)) ^ 2 ∧
        |q a 0 + m * (t_top a - q a 1)| < 1) ∧
      (∀ a, ∀ t ∈ Set.Ico (q a 1) (t_top a), r2bSlantPt (q a) m t ∈ parabLensInt2D) ∧
      (∀ a, ∀ t ∈ Set.Icc (q a 1) (t_top a), r2bSlantPt (q a) m t ∈ parabLens2D) ∧
      (Pairwise fun a b : Fin N =>
        Disjoint (r2bSlantPt (q a) m '' Set.Icc (q a 1) (t_top a))
          (r2bSlantPt (q b) m '' Set.Icc (q b 1) (t_top b))) ∧
      (∀ a, Disjoint (r2bSlantPt (q a) m '' Set.Icc (q a 1) (t_top a)) B) := by
  classical
  let S_pts : Finset (Euc 2) := hB_fin.toFinset ∪ Finset.univ.image q
  let badSlopes : Finset ℝ :=
    (Finset.univ ×ˢ S_pts).image (fun ap : Fin N × Euc 2 => (ap.2 0 - q ap.1 0) / (ap.2 1 - q ap.1 1))
  let R_cap : Finset ℝ := insert (min (m_max / 2) (1 / 16))
    (Finset.univ.image (fun a : Fin N => (1 - |q a 0|) / 8))
  let m_hi : ℝ := R_cap.min' (Finset.insert_nonempty _ _)
  have hmhi_pos : 0 < m_hi := by
    dsimp only [m_hi]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact lt_min (half_pos hm_max) (by norm_num)
    · rcases Finset.mem_image.mp hv' with ⟨a, _, rfl⟩
      have h1 : |q a 0| < 1 := (hq_int a).1
      linarith
  have hInf : (Set.Ioo (0 : ℝ) m_hi).Infinite := Set.Ioo_infinite hmhi_pos
  obtain ⟨m, hm_Ioo, hm_not_bad⟩ := (hInf.sdiff badSlopes.finite_toSet).nonempty
  have hm_abs : |m| = m := abs_of_pos hm_Ioo.1
  have hm_lt_max : |m| < m_max := by
    rw [hm_abs]
    have hle : m_hi ≤ min (m_max / 2) (1 / 16) := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    linarith [min_le_left (m_max / 2) (1 / 16), hm_Ioo.2]
  have hm_le8 : |m| ≤ 1 / 8 := by
    rw [hm_abs]
    have hle : m_hi ≤ min (m_max / 2) (1 / 16) := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    linarith [min_le_right (m_max / 2) (1 / 16), hm_Ioo.2]
  have hm_lt_q : ∀ a : Fin N, |m| < (1 - |q a 0|) / 4 := fun a => by
    rw [hm_abs]
    have hle : m_hi ≤ (1 - |q a 0|) / 8 :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩))
    have h1 : |q a 0| < 1 := (hq_int a).1
    linarith [hm_Ioo.2]
  have hEach (a : Fin N) := r2b_exists_slant_top_height (hq_int a) hm_le8 (hm_lt_q a)
  choose t_top ht_gt ht_le1 ht_eq hs_lt hInt hLens _ using hEach
  have hAvoid_line : ∀ (a : Fin N) (p : Euc 2), p ∈ S_pts → p ≠ q a →
      p 0 - m * p 1 ≠ q a 0 - m * q a 1 := by
    intro a p hp hne hEq
    by_cases h1 : p 1 = q a 1
    · have h0 : p 0 = q a 0 := by rw [h1] at hEq; linarith
      exact hne (by ext i; fin_cases i <;> assumption)
    · have hdiv : (p 0 - q a 0) / (p 1 - q a 1) = m := by
        rw [div_eq_iff (sub_ne_zero.mpr h1)]; linarith
      exact hm_not_bad (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(a, p), Finset.mem_product.mpr ⟨Finset.mem_univ a, hp⟩, hdiv⟩))
  refine ⟨m, t_top, hm_lt_max, hm_le8, hm_lt_q, fun a => ⟨ht_gt a, ht_le1 a, ht_eq a, hs_lt a⟩,
    hInt, hLens, ?_, ?_⟩
  · intro a b hab
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, _, rfl⟩ ⟨t₂, _, hEq⟩
    have h0 := congrArg (fun p : Euc 2 => p 0) hEq
    have h1 := congrArg (fun p : Euc 2 => p 1) hEq
    change q b 0 + m * (t₂ - q b 1) = q a 0 + m * (t₁ - q a 1) at h0
    change t₂ = t₁ at h1
    have hline : q b 0 - m * q b 1 = q a 0 - m * q a 1 := by rw [h1] at h0; linarith
    exact hAvoid_line a (q b) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩))
      (fun h => hab (hq_inj h).symm) hline
  · intro a
    rw [Set.disjoint_left]
    rintro _ ⟨t, _, rfl⟩ hpB
    by_cases heq : r2bSlantPt (q a) m t = q a
    · exact hB_disj a (heq ▸ hpB)
    · have hline : (r2bSlantPt (q a) m t) 0 - m * (r2bSlantPt (q a) m t) 1 = q a 0 - m * q a 1 := by
        simp [r2bSlantPt]; ring
      exact hAvoid_line a (r2bSlantPt (q a) m t)
        (Finset.mem_union_left _ (hB_fin.mem_toFinset.mpr hpB)) heq hline

end SlantedUpwardSegments

/-! ## Section 2: Single Slanted-Tube 4D Finger-Slit Push (`SmoothEucDiffeo 4`) -/

section SingleSlitPushEuc4

set_option maxHeartbeats 800000 in
/-- **Single Slanted-Tube 4D Finger-Slit Push (`r2b_single_slit_push_euc4`)**:
Given `q ∈ parabLensInt2D`, slope `|m| ≤ 1/8` with upper intersection `t_top = 1 - (q 0 + m*(t_top - q 1))^2`,
and tube parameters `δ_xw, δ_u, δ_top > 0` with `v_bot_out < q 1` strictly above the lower parabola
across the tube, builds a compactly supported `g : SmoothEucDiffeo 4` supported in
`B_box := {z | z 0^2 + z 3^2 < δ_xw^2 ∧ |u z - q 0| < δ_u ∧ v_bot_out < z 2 ∧ z 2 < t_top + δ_top}`
(where `u z := z 1 - m * (z 2 - q 1)`) such that:
1. `g` fixes `z 0`, `z 3`, and `u z` identically on all of `Euc4`;
2. `g` never increases `z 2` and maps `parabLens2D` strictly into `parabLens2D \ {q}`;
3. On `parabLens2D`, horizontal displacement is `≤ 2 * |m|` and vertical displacement is `≤ 0`! -/
theorem r2b_single_slit_push_euc4
    {q : Euc 2} (hq : q ∈ parabLensInt2D)
    {m t_top : ℝ} (hm8 : |m| ≤ 1 / 8)
    (ht_gt : q 1 < t_top) (ht_le1 : t_top ≤ 1)
    (ht_eq : t_top = 1 - (q 0 + m * (t_top - q 1)) ^ 2)
    {δ_xw δ_u δ_top v_bot_out : ℝ}
    (hδxw : 0 < δ_xw) (hδu : 0 < δ_u) (hδtop : 0 < δ_top)
    (hδtop_le : δ_top ≤ 1)
    (hδu_le : δ_u ≤ δ_top / 32)
    (hvbot_lt : v_bot_out < q 1)
    (hvbot_above : ∀ u v : ℝ, |u - q 0| ≤ δ_u → v_bot_out ≤ v → v ≤ t_top + δ_top →
      (u + m * (v - q 1)) ^ 2 - 1 < v_bot_out ∧ |u + m * (v - q 1)| < 1) :
    let uFn : Euc4 → ℝ := fun z => z 1 - m * (z 2 - q 1)
    let B_box : Set Euc4 :=
      {z : Euc4 | z 0 ^ 2 + z 3 ^ 2 < δ_xw ^ 2 ∧ |uFn z - q 0| < δ_u ∧
        v_bot_out < z 2 ∧ z 2 < t_top + δ_top}
    ∃ g : SmoothEucDiffeo 4,
      (∀ z : Euc4, z ∉ B_box → g.toEquiv z = z) ∧
      (∀ z : Euc4, (g.toEquiv z) 0 = z 0 ∧ (g.toEquiv z) 3 = z 3 ∧ uFn (g.toEquiv z) = uFn z) ∧
      (∀ z : Euc4, (g.toEquiv z) 2 ≤ z 2) ∧
      (∀ p ∈ parabLens2D,
        let z' := g.toEquiv (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])
        let p' : Euc 2 := WithLp.toLp 2 ![z' 1, z' 2]
        z' = WithLp.toLp 2 ![(0 : ℝ), p' 0, p' 1, 0] ∧
        p' ∈ parabLens2D ∧ p' ≠ q ∧
        |p' 0 - p 0| ≤ 2 * |m| ∧ p' 1 ≤ p 1) := by
  intro uFn B_box
  let v_bot_in : ℝ := (v_bot_out + q 1) / 2
  let v_top_in : ℝ := t_top + δ_top / 2
  let v_top_out : ℝ := t_top + δ_top
  have hvbi_gt : v_bot_out < v_bot_in := by dsimp [v_bot_in]; linarith
  have hvbi_lt : v_bot_in < q 1 := by dsimp [v_bot_in]; linarith
  have hvti_gt : v_bot_in < v_top_in := by dsimp [v_bot_in, v_top_in]; linarith
  have hvti_lt : v_top_in < v_top_out := by dsimp [v_top_in, v_top_out]; linarith
  let β_xw : Euc4 → ℝ := fun z =>
    1 - v0Bump1D ((δ_xw / 2) ^ 2) (δ_xw ^ 2) (z 0 ^ 2 + z 3 ^ 2)
  let β_u : Euc4 → ℝ := fun z =>
    v0BumpBox1D (q 0 - δ_u) (q 0 - δ_u / 2) (q 0 + δ_u / 2) (q 0 + δ_u) (uFn z)
  let β_v : Euc4 → ℝ := fun z =>
    v0BumpBox1D v_bot_out v_bot_in v_top_in v_top_out (z 2)
  let β : Euc4 → ℝ := fun z => β_xw z * β_u z * β_v z
  let dir : Euc4 := WithLp.toLp 2 ![(0 : ℝ), -m, -1, 0]
  let V : Euc4 → Euc4 := fun z => β z • dir
  have huFn_cd : ContDiff ℝ ∞ uFn :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.sub
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.sub contDiff_const))
  have hβxw_cd : ContDiff ℝ ∞ β_xw :=
    contDiff_const.sub ((contDiff_v0Bump1D _ _).comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2)))
  have hβu_cd : ContDiff ℝ ∞ β_u := (contDiff_v0BumpBox1D _ _ _ _).comp huFn_cd
  have hβv_cd : ContDiff ℝ ∞ β_v :=
    (contDiff_v0BumpBox1D _ _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hβ_cd : ContDiff ℝ ∞ β := (hβxw_cd.mul hβu_cd).mul hβv_cd
  have hV_cd : ContDiff ℝ ∞ V := hβ_cd.smul contDiff_const
  have hβ_bounds : ∀ z : Euc4, 0 ≤ β z ∧ β z ≤ 1 := fun z => by
    have h1 := v0Bump1D_bounds ((δ_xw / 2) ^ 2) (δ_xw ^ 2) (z 0 ^ 2 + z 3 ^ 2)
    have h2 := v0BumpBox1D_bounds (q 0 - δ_u) (q 0 - δ_u / 2) (q 0 + δ_u / 2) (q 0 + δ_u) (uFn z)
    have h3 := v0BumpBox1D_bounds v_bot_out v_bot_in v_top_in v_top_out (z 2)
    dsimp only [β, β_xw, β_u, β_v]
    have ha : 0 ≤ 1 - v0Bump1D ((δ_xw / 2) ^ 2) (δ_xw ^ 2) (z 0 ^ 2 + z 3 ^ 2) := by linarith
    have hb : 1 - v0Bump1D ((δ_xw / 2) ^ 2) (δ_xw ^ 2) (z 0 ^ 2 + z 3 ^ 2) ≤ 1 := by linarith
    exact ⟨mul_nonneg (mul_nonneg ha h2.1) h3.1, by nlinarith [mul_nonneg ha h2.1]⟩
  have hβ_zero_out : ∀ z : Euc4, z ∉ B_box → β z = 0 := fun z hz => by
    by_cases hxw : z 0 ^ 2 + z 3 ^ 2 < δ_xw ^ 2
    · by_cases hu : |uFn z - q 0| < δ_u
      · by_cases hv1 : v_bot_out < z 2
        · have hv2 : v_top_out ≤ z 2 := not_lt.mp fun h => hz ⟨hxw, hu, hv1, h⟩
          dsimp only [β, β_v]; rw [v0BumpBox1D_zero_right hvti_lt hv2, mul_zero]
        · dsimp only [β, β_v]; rw [v0BumpBox1D_zero_left hvbi_gt (not_lt.mp hv1), mul_zero]
      · have hor : uFn z ≤ q 0 - δ_u ∨ q 0 + δ_u ≤ uFn z := by
          rcases le_abs.mp (not_lt.mp hu) with h1 | h2
          · right; linarith
          · left; linarith
        dsimp only [β, β_u]
        rcases hor with hle | hge
        · rw [v0BumpBox1D_zero_left (by linarith) hle, mul_zero, zero_mul]
        · rw [v0BumpBox1D_zero_right (by linarith) hge, mul_zero, zero_mul]
    · dsimp only [β, β_xw]
      rw [v0Bump1D_one (by nlinarith) (not_lt.mp hxw), sub_self, zero_mul, zero_mul]
  let R_supp : ℝ := 2 * δ_xw + |q 0| + δ_u + 2 * |v_bot_out| + 2 * |v_top_out| + |q 1| + 4
  have hRsupp_pos : 0 < R_supp := by
    dsimp only [R_supp]; linarith [abs_nonneg (q 0), abs_nonneg v_bot_out, abs_nonneg v_top_out, abs_nonneg (q 1)]
  have hV_zero_R : ∀ z : Euc4, R_supp ≤ ‖z‖ → V z = 0 := fun z hz => by
    suffices hnot : z ∉ B_box by dsimp only [V]; rw [hβ_zero_out z hnot, zero_smul]
    intro hB
    have h0 : |z 0| ≤ δ_xw := by
      have : z 0 ^ 2 ≤ δ_xw ^ 2 := by nlinarith [sq_nonneg (z 3), hB.1]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (z 0)]
    have h3 : |z 3| ≤ δ_xw := by
      have : z 3 ^ 2 ≤ δ_xw ^ 2 := by nlinarith [sq_nonneg (z 0), hB.1]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (z 3)]
    have h2 : |z 2| ≤ |v_bot_out| + |v_top_out| := by
      rw [abs_le]; constructor
      · linarith [neg_abs_le v_bot_out, abs_nonneg v_top_out, hB.2.2.1]
      · linarith [le_abs_self v_top_out, abs_nonneg v_bot_out, hB.2.2.2]
    have h1 : |z 1| ≤ |q 0| + δ_u + |v_bot_out| + |v_top_out| + |q 1| := by
      have h1a : |uFn z| ≤ |q 0| + δ_u := by
        have := (abs_sub_abs_le_abs_sub (uFn z) (q 0)).trans hB.2.1.le; linarith
      have h1b : z 1 = uFn z + m * (z 2 - q 1) := by dsimp only [uFn]; ring
      rw [h1b]
      have hm1 : |m * (z 2 - q 1)| ≤ |z 2| + |q 1| := by
        rw [abs_mul]; have hsub := abs_sub (z 2) (q 1); nlinarith [abs_nonneg m, abs_nonneg (z 2 - q 1)]
      exact (abs_add_le _ _).trans (by linarith)
    have hnorm : ‖z‖ ≤ |z 0| + |z 1| + |z 2| + |z 3| := by
      have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
      have hsq2 : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ≤ (|z 0| + |z 1| + |z 2| + |z 3|) ^ 2 := by
        nlinarith only [sq_abs (z 0), sq_abs (z 1), sq_abs (z 2), sq_abs (z 3),
          abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2), abs_nonneg (z 3)]
      nlinarith only [hsq, hsq2, norm_nonneg z, abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2), abs_nonneg (z 3)]
    dsimp only [R_supp] at hz; linarith
  -- Choose a single step size `c > 0` small enough for BOTH `banachContractionDiffeoEuc` and `v_bot_out` invariance:
  obtain ⟨c₀, hc₀_pos, hmk⟩ := v0_exists_compact_step_diffeo V hV_cd hRsupp_pos hV_zero_R
  -- Lipschitz bound on `v ↦ v0BumpBox1D v_bot_out v_bot_in v_top_in v_top_out v` to ensure `v > v_bot_out ⇒ v - c * β > v_bot_out`:
  have hβv_cont_d : Continuous (deriv (v0BumpBox1D v_bot_out v_bot_in v_top_in v_top_out)) :=
    ((contDiff_v0BumpBox1D _ _ _ _).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).continuous_deriv (by simp)
  obtain ⟨vmax, -, hvmax⟩ :=
    (isCompact_Icc (a := v_bot_out) (b := v_top_out)).exists_isMaxOn
      ⟨v_bot_out, le_rfl, by linarith⟩ (hβv_cont_d.abs).continuousOn
  let L_v : ℝ := max 1 |deriv (v0BumpBox1D v_bot_out v_bot_in v_top_in v_top_out) vmax|
  have hLv_pos : 0 < L_v := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hβv_le_lip : ∀ v : ℝ, v_bot_out < v →
      v0BumpBox1D v_bot_out v_bot_in v_top_in v_top_out v ≤ L_v * (v - v_bot_out) := fun v hv => by
    by_cases hhi : v ≤ v_top_out
    · have hmv := exists_deriv_eq_slope (v0BumpBox1D v_bot_out v_bot_in v_top_in v_top_out) hv
        (contDiff_v0BumpBox1D _ _ _ _).continuous.continuousOn
        (fun x _ => ((contDiff_v0BumpBox1D _ _ _ _).differentiable (by simp) x).differentiableWithinAt)
      obtain ⟨ξ, hξ, hξ_eq⟩ := hmv
      rw [v0BumpBox1D_zero_left hvbi_gt le_rfl, sub_zero] at hξ_eq
      have hξ_mem : ξ ∈ Set.Icc v_bot_out v_top_out := ⟨hξ.1.le, hξ.2.le.trans hhi⟩
      have hd_le : |deriv (v0BumpBox1D v_bot_out v_bot_in v_top_in v_top_out) ξ| ≤ L_v :=
        (hvmax hξ_mem).trans (le_max_right _ _)
      have h1 : v0BumpBox1D v_bot_out v_bot_in v_top_in v_top_out v =
          deriv (v0BumpBox1D v_bot_out v_bot_in v_top_in v_top_out) ξ * (v - v_bot_out) := by
        rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hv.ne')]
      rw [h1]
      nlinarith [(abs_le.mp hd_le).2]
    · rw [v0BumpBox1D_zero_right hvti_lt (le_of_not_ge hhi)]
      exact mul_nonneg hLv_pos.le (by linarith)
  let c : ℝ := min c₀ (1 / (2 * L_v))
  have hc_pos : 0 < c := lt_min hc₀_pos (by positivity)
  have hcLv : c * L_v ≤ 1 / 2 := by
    have h1 : c ≤ 1 / (2 * L_v) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L_v)).mp h1
    linarith
  obtain ⟨ψ, hψ⟩ := hmk c hc_pos.le (min_le_left _ _)
  -- Single step algebraic properties:
  have hψ_coords : ∀ z : Euc4,
      (ψ.toEquiv z) 0 = z 0 ∧ (ψ.toEquiv z) 1 = z 1 - c * β z * m ∧
      (ψ.toEquiv z) 2 = z 2 - c * β z ∧ (ψ.toEquiv z) 3 = z 3 := fun z => by
    rw [hψ z]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [V, dir] <;> ring
  have hψ_inv : ∀ z : Euc4,
      (ψ.toEquiv z) 0 = z 0 ∧ (ψ.toEquiv z) 3 = z 3 ∧ uFn (ψ.toEquiv z) = uFn z := fun z => by
    obtain ⟨h0, h1, h2, h3⟩ := hψ_coords z
    refine ⟨h0, h3, ?_⟩
    dsimp only [uFn]; rw [h1, h2]; ring
  have hψ_dec : ∀ z : Euc4, (ψ.toEquiv z) 2 ≤ z 2 := fun z => by
    rw [(hψ_coords z).2.2.1]; nlinarith [(hβ_bounds z).1, hc_pos]
  have hψ_gt_vbot : ∀ z : Euc4, v_bot_out < z 2 → v_bot_out < (ψ.toEquiv z) 2 := fun z hz => by
    rw [(hψ_coords z).2.2.1]
    have hβ_le_bv : β z ≤ v0BumpBox1D v_bot_out v_bot_in v_top_in v_top_out (z 2) := by
      have h1 := v0Bump1D_bounds ((δ_xw / 2) ^ 2) (δ_xw ^ 2) (z 0 ^ 2 + z 3 ^ 2)
      have h2 := v0BumpBox1D_bounds (q 0 - δ_u) (q 0 - δ_u / 2) (q 0 + δ_u / 2) (q 0 + δ_u) (uFn z)
      have h3 := v0BumpBox1D_bounds v_bot_out v_bot_in v_top_in v_top_out (z 2)
      dsimp only [β, β_xw, β_u, β_v]
      have ha : 0 ≤ 1 - v0Bump1D ((δ_xw / 2) ^ 2) (δ_xw ^ 2) (z 0 ^ 2 + z 3 ^ 2) := by linarith
      have hb : 1 - v0Bump1D ((δ_xw / 2) ^ 2) (δ_xw ^ 2) (z 0 ^ 2 + z 3 ^ 2) ≤ 1 := by linarith
      have hprod : (1 - v0Bump1D ((δ_xw / 2) ^ 2) (δ_xw ^ 2) (z 0 ^ 2 + z 3 ^ 2)) *
          v0BumpBox1D (q 0 - δ_u) (q 0 - δ_u / 2) (q 0 + δ_u / 2) (q 0 + δ_u) (uFn z) ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left h3.1 hprod
    have hlip := hβv_le_lip (z 2) hz
    have hcb : c * β z ≤ (1 / 2) * (z 2 - v_bot_out) := by
      calc c * β z ≤ c * (L_v * (z 2 - v_bot_out)) := mul_le_mul_of_nonneg_left (hβ_le_bv.trans hlip) hc_pos.le
        _ = (c * L_v) * (z 2 - v_bot_out) := by ring
        _ ≤ (1 / 2) * (z 2 - v_bot_out) := by nlinarith
    linarith
  have hψ_fix : ∀ z : Euc4, z ∉ B_box → ψ.toEquiv z = z := fun z hz => by
    rw [hψ z]; dsimp only [V]; rw [hβ_zero_out z hz, zero_smul, smul_zero, add_zero]
  -- Choose `N` so `N * c > v_top_in - v_bot_in`:
  obtain ⟨N, hN⟩ := exists_nat_gt ((v_top_in - v_bot_in) / c)
  have hNc : v_top_in - v_bot_in < (N : ℝ) * c := (div_lt_iff₀ hc_pos).mp hN
  let g : SmoothEucDiffeo 4 := v0_diffeo_iterate ψ N
  have hIter_inv : ∀ k (z : Euc4),
      ((ψ.toEquiv)^[k] z) 0 = z 0 ∧ ((ψ.toEquiv)^[k] z) 3 = z 3 ∧ uFn ((ψ.toEquiv)^[k] z) = uFn z := by
    intro k z; induction k with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have h := hψ_inv ((ψ.toEquiv)^[j] z)
      exact ⟨h.1.trans ih.1, h.2.1.trans ih.2.1, h.2.2.trans ih.2.2⟩
  have hIter_dec : ∀ k (z : Euc4), ((ψ.toEquiv)^[k] z) 2 ≤ z 2 := by
    intro k z; induction k with
    | zero => exact le_rfl
    | succ j ih => rw [Function.iterate_succ_apply']; exact (hψ_dec _).trans ih
  have hIter_vbot : ∀ k (z : Euc4), v_bot_out < z 2 → v_bot_out < ((ψ.toEquiv)^[k] z) 2 := by
    intro k z hz; induction k with
    | zero => exact hz
    | succ j ih => rw [Function.iterate_succ_apply']; exact hψ_gt_vbot _ ih
  -- Plateau downward progress for `z 0 = 0, z 3 = 0, |uFn z - q 0| ≤ δ_u / 2, z 2 ≤ v_top_in`:
  have hIter_plateau : ∀ k (z : Euc4),
      z 0 = 0 → z 3 = 0 → |uFn z - q 0| ≤ δ_u / 2 → z 2 ≤ v_top_in →
      ((ψ.toEquiv)^[k] z) 2 < v_bot_in ∨ ((ψ.toEquiv)^[k] z) 2 ≤ z 2 - (k : ℝ) * c := by
    intro k z h0 h3 hu hv
    induction k with
    | zero => right; simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hlt | hle
      · exact Or.inl ((hψ_dec _).trans_lt hlt)
      · by_cases hlt' : ((ψ.toEquiv)^[j] z) 2 < v_bot_in
        · exact Or.inl ((hψ_dec _).trans_lt hlt')
        · push Not at hlt'
          have hinv := hIter_inv j z
          have hβ1 : β ((ψ.toEquiv)^[j] z) = 1 := by
            dsimp only [β, β_xw, β_u, β_v]
            rw [hinv.1, hinv.2.1, hinv.2.2, h0, h3]
            have h1 : v0Bump1D ((δ_xw / 2) ^ 2) (δ_xw ^ 2) ((0 : ℝ) ^ 2 + 0 ^ 2) = 0 :=
              v0Bump1D_zero (by nlinarith) (by nlinarith)
            have h2 : v0BumpBox1D (q 0 - δ_u) (q 0 - δ_u / 2) (q 0 + δ_u / 2) (q 0 + δ_u) (uFn z) = 1 :=
              v0BumpBox1D_one (by linarith) (by linarith) (by linarith [(abs_le.mp hu).1]) (by linarith [(abs_le.mp hu).2])
            have h3' : v0BumpBox1D v_bot_out v_bot_in v_top_in v_top_out (((ψ.toEquiv)^[j] z) 2) = 1 :=
              v0BumpBox1D_one hvbi_gt hvti_lt hlt' ((hIter_dec j z).trans hv)
            rw [h1, h2, h3']; ring
          right
          rw [(hψ_coords _).2.2.1, hβ1, mul_one]
          push_cast; linarith
  -- Upper bound on `p 1` for any `p ∈ parabLens2D` with `|uFn (0, p 0, p 1, 0) - q 0| ≤ δ_u`:
  have hLens_top_le : ∀ p ∈ parabLens2D, |p 0 - m * (p 1 - q 1) - q 0| ≤ δ_u → p 1 ≤ v_top_in := by
    intro p hp hu
    by_contra hgt; push Not at hgt
    set u := p 0 - m * (p 1 - q 1)
    have hp0_eq : p 0 = u + m * (p 1 - q 1) := by dsimp only [u]; ring
    have hp1_le1 : p 1 ≤ 1 := by nlinarith [hp.2.2, sq_nonneg (p 0)]
    have hq1_gt : -1 < q 1 := by nlinarith [hq.2.1, sq_nonneg (q 0)]
    have hdt_pos : 0 < p 1 - t_top := by dsimp only [v_top_in] at hgt; linarith
    have hf_step : (p 1 + (q 0 + m * (p 1 - q 1)) ^ 2 - 1) -
        (t_top + (q 0 + m * (t_top - q 1)) ^ 2 - 1) =
        (p 1 - t_top) * (1 + m * (2 * q 0 + m * ((t_top - q 1) + (p 1 - q 1)))) := by ring
    have hsum : |(t_top - q 1) + (p 1 - q 1)| ≤ 4 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hin : |2 * q 0 + m * ((t_top - q 1) + (p 1 - q 1))| ≤ 5 / 2 := by
      calc |2 * q 0 + m * ((t_top - q 1) + (p 1 - q 1))|
          ≤ |2 * q 0| + |m * ((t_top - q 1) + (p 1 - q 1))| := abs_add_le _ _
        _ = 2 * |q 0| + |m| * |(t_top - q 1) + (p 1 - q 1)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * 1 + (1 / 8) * 4 := by nlinarith [hq.1, abs_nonneg m, abs_nonneg ((t_top - q 1) + (p 1 - q 1))]
        _ = 5 / 2 := by norm_num
    have hprod : |m * (2 * q 0 + m * ((t_top - q 1) + (p 1 - q 1)))| ≤ 5 / 16 := by
      rw [abs_mul]; nlinarith [abs_nonneg m, abs_nonneg (2 * q 0 + m * ((t_top - q 1) + (p 1 - q 1)))]
    have hslope : 1 / 2 ≤ 1 + m * (2 * q 0 + m * ((t_top - q 1) + (p 1 - q 1))) := by
      linarith [(abs_le.mp hprod).1]
    have hfq_ge : δ_top / 4 < p 1 + (q 0 + m * (p 1 - q 1)) ^ 2 - 1 := by
      have h0 : t_top + (q 0 + m * (t_top - q 1)) ^ 2 - 1 = 0 := by linarith
      rw [h0, sub_zero] at hf_step
      dsimp only [v_top_in] at hgt
      nlinarith
    -- Compare `(u + m*(p 1 - q 1))^2` with `(q 0 + m*(p 1 - q 1))^2`:
    have hsq_diff : |(u + m * (p 1 - q 1)) ^ 2 - (q 0 + m * (p 1 - q 1)) ^ 2| ≤ 4 * δ_u := by
      have hfac : (u + m * (p 1 - q 1)) ^ 2 - (q 0 + m * (p 1 - q 1)) ^ 2 =
          (u - q 0) * (p 0 + (q 0 + m * (p 1 - q 1))) := by rw [hp0_eq]; ring
      rw [hfac, abs_mul]
      have hdp_nn : 0 ≤ p 1 - q 1 := by dsimp only [v_top_in] at hgt; linarith only [hgt, ht_gt, hδtop]
      have hp1_le : p 1 ≤ 1 := by nlinarith only [hp.2.2, sq_nonneg (p 0)]
      have hq1_ge : -1 ≤ q 1 := by nlinarith only [hq.2.1, sq_nonneg (q 0)]
      have hqm : |q 0 + m * (p 1 - q 1)| ≤ 3 / 2 := by
        calc |q 0 + m * (p 1 - q 1)| ≤ |q 0| + |m * (p 1 - q 1)| := abs_add_le _ _
          _ = |q 0| + |m| * (p 1 - q 1) := by rw [abs_mul, abs_of_nonneg hdp_nn]
          _ ≤ 1 + (1 / 8) * 2 := by nlinarith only [hq.1, hm8, hp1_le, hq1_ge, hdp_nn, abs_nonneg m]
          _ ≤ 3 / 2 := by norm_num
      have hsum4 : |p 0 + (q 0 + m * (p 1 - q 1))| ≤ 4 :=
        (abs_add_le _ _).trans (by linarith only [hp.1, hqm])
      nlinarith only [hu, hsum4, abs_nonneg (u - q 0), abs_nonneg (p 0 + (q 0 + m * (p 1 - q 1)))]
    have hfp : p 1 + p 0 ^ 2 - 1 ≤ 0 := by linarith [hp.2.2]
    rw [hp0_eq] at hfp
    linarith [(abs_le.mp hsq_diff).1]
  refine ⟨g, fun z hz => v0_diffeo_iterate_fix ψ N (hψ_fix z hz),
    fun z => by rw [v0_diffeo_iterate_apply]; exact hIter_inv N z,
    fun z => by rw [v0_diffeo_iterate_apply]; exact hIter_dec N z, ?_⟩
  intro p hp
  let z : Euc4 := WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]
  let z' : Euc4 := g.toEquiv z
  let p' : Euc 2 := WithLp.toLp 2 ![z' 1, z' 2]
  have hinv := show z' 0 = 0 ∧ z' 3 = 0 ∧ uFn z' = uFn z by
    have h := hIter_inv N z; simpa [g, v0_diffeo_iterate_apply, z, z'] using h
  have hdec : z' 2 ≤ p 1 := by
    have h := hIter_dec N z; simpa [g, v0_diffeo_iterate_apply, z, z'] using h
  have hz'_eq : z' = WithLp.toLp 2 ![(0 : ℝ), p' 0, p' 1, 0] := by
    ext i; fin_cases i
    · exact hinv.1
    · rfl
    · rfl
    · exact hinv.2.1
  have hp'0_eq : p' 0 - p 0 = -m * (p 1 - p' 1) := by
    have hu := hinv.2.2
    change p' 0 - m * (p' 1 - q 1) = p 0 - m * (p 1 - q 1) at hu
    linarith
  -- Check `p' ∈ parabLens2D`:
  have hp'_lens : p' ∈ parabLens2D := by
    by_cases hzB : z ∈ B_box
    · have hv_gt : v_bot_out < p' 1 := by
        have h := hIter_vbot N z hzB.2.2.1
        simpa [g, v0_diffeo_iterate_apply, z, z', p'] using h
      have hv_le : p' 1 ≤ t_top + δ_top := hdec.trans hzB.2.2.2.le
      have hu_eq : uFn z' = uFn z := hinv.2.2
      have habs_u : |uFn z' - q 0| ≤ δ_u := by rw [hu_eq]; exact hzB.2.1.le
      have hcoord1 : p' 0 = uFn z' + m * (p' 1 - q 1) := by
        change z' 1 = z' 1 - m * (z' 2 - q 1) + m * (z' 2 - q 1); ring
      have habove := hvbot_above (uFn z') (p' 1) habs_u hv_gt.le hv_le
      rw [← hcoord1] at habove
      have hΔ_nn : 0 ≤ p 1 - p' 1 := sub_nonneg.mpr hdec
      have hΔ_le2 : p 1 - p' 1 ≤ 2 := by
        have hp1_le : p 1 ≤ 1 := by nlinarith only [hp.2.2, sq_nonneg (p 0)]
        have hp'1_ge : -1 ≤ p' 1 := by nlinarith only [habove.1, hv_gt, sq_nonneg (p' 0)]
        linarith only [hp1_le, hp'1_ge]
      have hupper : p' 1 ≤ 1 - p' 0 ^ 2 := by
        set Δ := p 1 - p' 1
        have hp'0_rew : p' 0 = p 0 - m * Δ := by dsimp only [Δ]; linarith only [hp'0_eq]
        have hident : (1 - p' 0 ^ 2) - p' 1 = (1 - p 0 ^ 2 - p 1) + Δ * (1 + 2 * m * p 0 - m ^ 2 * Δ) := by
          rw [hp'0_rew]; dsimp only [Δ]; ring
        have h2mp : |2 * m * p 0| ≤ 1 / 4 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          nlinarith only [hm8, hp.1, abs_nonneg m, abs_nonneg (p 0)]
        have hm2 : m ^ 2 * Δ ≤ 1 / 32 := by
          have hm_sq : m ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hm8, abs_nonneg m]
          nlinarith only [hm_sq, hΔ_nn, hΔ_le2, sq_nonneg m]
        have hpos : 0 ≤ 1 + 2 * m * p 0 - m ^ 2 * Δ := by linarith only [(abs_le.mp h2mp).1, hm2]
        nlinarith only [hident, hp.2.2, hΔ_nn, hpos]
      exact ⟨habove.2.le, by linarith only [habove.1, hv_gt], hupper⟩
    · have hfix : z' = z := v0_diffeo_iterate_fix ψ N (hψ_fix z hzB)
      have hp'_eq : p' = p := by ext i; fin_cases i <;> [simpa [p', z] using congrArg (fun w : Euc4 => w 1) hfix;
        simpa [p', z] using congrArg (fun w : Euc4 => w 2) hfix]
      rwa [hp'_eq]
  -- Check `p' ≠ q`:
  have hp'_ne_q : p' ≠ q := by
    intro hEq
    have hu_z : uFn z = q 0 := by
      rw [← hinv.2.2]
      change p' 0 - m * (p' 1 - q 1) = q 0
      rw [hEq]; ring
    have hu_le : |uFn z - q 0| ≤ δ_u / 2 := by rw [hu_z, sub_self, abs_zero]; positivity
    have hv_le : z 2 ≤ v_top_in :=
      hLens_top_le p hp (by simpa [uFn, z] using hu_le.trans (by linarith))
    have hprog := hIter_plateau N z rfl rfl hu_le hv_le
    have hp'1_eq : ((ψ.toEquiv)^[N] z) 2 = q 1 := by
      rw [← v0_diffeo_iterate_apply]
      change z' 2 = q 1
      simpa [p'] using congrArg (fun w : Euc 2 => w 1) hEq
    rcases hprog with hlt | hle
    · rw [hp'1_eq] at hlt; linarith only [hlt, hvbi_lt]
    · rw [hp'1_eq] at hle; linarith only [hle, hv_le, hNc, hvbi_lt]
  -- Check `|p' 0 - p 0| ≤ 2 * |m|`:
  have hhoriz : |p' 0 - p 0| ≤ 2 * |m| := by
    rw [hp'0_eq, abs_mul, abs_neg]
    have hΔ_nn : 0 ≤ p 1 - p' 1 := sub_nonneg.mpr hdec
    have hΔ_le2 : p 1 - p' 1 ≤ 2 := by
      have h1 : p 1 ≤ 1 := by nlinarith only [hp.2.2, sq_nonneg (p 0)]
      have h2 : -1 ≤ p' 1 := by nlinarith only [hp'_lens.2.1, sq_nonneg (p' 0)]
      linarith only [h1, h2]
    rw [abs_of_nonneg hΔ_nn]; nlinarith only [hΔ_nn, hΔ_le2, abs_nonneg m]
  exact ⟨hz'_eq, hp'_lens, hp'_ne_q, hhoriz, hdec⟩

end SingleSlitPushEuc4

/-! ## Section 3: Lifting Multi-Slit Push Through `W.Ψ_W` to Global `SmoothDiffeo4D M` -/

section MultiSlitLift

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma r2b_04a_embed_cont :
    Continuous (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) := by
  have hpi : Continuous (fun p : Euc 2 => fun k : Fin 4 => (![(0 : ℝ), p 0, p 1, 0] : Fin 4 → ℝ) k) := by
    refine continuous_pi fun k => ?_; fin_cases k
    · exact continuous_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    · exact continuous_const
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp hpi

private lemma r2b_04a_dist_embed (p₁ p₂ : Euc 2) :
    dist (WithLp.toLp 2 ![(0 : ℝ), p₁ 0, p₁ 1, 0] : Euc4)
      (WithLp.toLp 2 ![(0 : ℝ), p₂ 0, p₂ 1, 0] : Euc4) = dist p₁ p₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), p₁ 0, p₁ 1, 0] : Euc4) -
      WithLp.toLp 2 ![(0 : ℝ), p₂ 0, p₂ 1, 0]‖ ^ 2 = ‖p₁ - p₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp
  nlinarith [norm_nonneg ((WithLp.toLp 2 ![(0 : ℝ), p₁ 0, p₁ 1, 0] : Euc4) -
    WithLp.toLp 2 ![(0 : ℝ), p₂ 0, p₂ 1, 0]), norm_nonneg (p₁ - p₂)]

set_option maxHeartbeats 1200000 in
/-- **Finite-Hits 4D Finger-Slit Cleaner for One Framed Whitney Disc (`r2b_finger_slit_clear_finite_hits_one`)**:
Given a framed Whitney disc `W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ_c Φ_col`, a closed target
set `Z_kill` meeting `W.wCore '' parabLens2D` only at finitely many interior non-double points
`Q ⊆ parabLensInt2D`, a finite extra forbidden 2D set `B_extra` disjoint from `Q`, a closed set
`Z_keep` disjoint from `W.wCore` off `B_extra` on `parabLensInt2D ∪ openTopArc`, and horizontal
corridor tolerance `δ_horiz > 0`, constructs an open support `U_slit ⊆ W.Ψ_W '' thickening W.r_W parabLens4D`
disjoint from `Z_keep` and a global `Ψ : SmoothDiffeo4D M` fixing `M \ U_slit` such that:
1. `Disjoint (Ψ '' (W.wCore '' parabLens2D)) Z_kill`,
2. `∀ p ∈ parabLens2D, ∃ p' ∈ parabLens2D, Ψ (W.wCore p) = W.wCore p' ∧ |p' 0 - p 0| < δ_horiz ∧ p' 1 ≤ p 1`! -/
theorem r2b_finger_slit_clear_finite_hits_one
    {r : M → HalfLine} {δW : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ_c Φ_col)
    {Z_kill : Set M}
    (hKill_fin : {p ∈ parabLens2D | W.wCore p ∈ Z_kill}.Finite)
    (hKill_int : ∀ p ∈ parabLens2D, W.wCore p ∈ Z_kill → p ∈ parabLensInt2D)
    (hKill_no_dp : ∀ p ∈ parabLens2D, W.wCore p ∈ Z_kill →
      ∀ p' ∈ parabLens2D, p' ≠ p → W.wCore p' ≠ W.wCore p)
    {B_extra : Set (Euc 2)} (hBextra_fin : B_extra.Finite)
    (hBextra_disj : ∀ p ∈ parabLens2D, W.wCore p ∈ Z_kill → p ∉ B_extra)
    {Z_keep : Set M} (hZkeep_cl : IsClosed Z_keep)
    (hZkeep_disj : ∀ p ∈ parabLens2D,
      (p ∈ parabLensInt2D ∨ (|p 0| < 1 ∧ p 1 = 1 - p 0 ^ 2)) → p ∉ B_extra → W.wCore p ∉ Z_keep)
    {δ_horiz : ℝ} (hδhoriz : 0 < δ_horiz) :
    ∃ (U_slit : Set M) (Ψ : SmoothDiffeo4D M),
      IsOpen U_slit ∧
      U_slit ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      Disjoint U_slit Z_keep ∧
      (∀ x : M, x ∉ U_slit → Ψ x = x) ∧
      MapsTo Ψ U_slit U_slit ∧
      Disjoint (Ψ '' (W.wCore '' parabLens2D)) Z_kill ∧
      (∀ p ∈ parabLens2D, ∃ p' ∈ parabLens2D,
        Ψ (W.wCore p) = W.wCore p' ∧ |p' 0 - p 0| < δ_horiz ∧ p' 1 ≤ p 1) := by
  classical
  let Q : Set (Euc 2) := {p ∈ parabLens2D | W.wCore p ∈ Z_kill}
  -- Empty-`Q` fast path:
  by_cases hQ_empty : Q = ∅
  · refine ⟨∅, SmoothDiffeo4D.refl M, isOpen_empty, empty_subset _, empty_disjoint _,
      fun _ _ => rfl, mapsTo_empty _ _, ?_, fun p hp => ⟨p, hp, rfl, by simpa using hδhoriz, le_rfl⟩⟩
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hK
    have hmem : p ∈ Q := ⟨hp, hK⟩
    rw [hQ_empty] at hmem; exact hmem
  -- Enumerate finite `Q` as `q : Fin N → Euc 2`:
  let Q_fs : Finset (Euc 2) := hKill_fin.toFinset
  let N : ℕ := Fintype.card Q_fs
  let eQ : Fin N ≃ Q_fs := (Fintype.equivFin Q_fs).symm
  let q : Fin N → Euc 2 := fun a => (eQ a).1
  have hq_mem : ∀ a : Fin N, q a ∈ Q := fun a => hKill_fin.mem_toFinset.mp (eQ a).2
  have hq_inj : Function.Injective q := fun a b h => eQ.injective (Subtype.ext h)
  have hq_range : Set.range q = Q := by
    ext p; constructor
    · rintro ⟨a, rfl⟩; exact hq_mem a
    · intro hp; exact ⟨eQ.symm ⟨p, hKill_fin.mem_toFinset.mpr hp⟩, by simp [q]⟩
  have hq_int : ∀ a : Fin N, q a ∈ parabLensInt2D := fun a => hKill_int _ (hq_mem a).1 (hq_mem a).2
  -- Build finite forbidden set `B := B_extra ∪ DP_set` (avoiding all self-double points of `W.wCore`!):
  let DP_set : Set (Euc 2) := Prod.fst '' {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
    pq.1 ≠ pq.2 ∧ W.wCore pq.1 = W.wCore pq.2}
  have hDP_fin : DP_set.Finite := W.core_finite_dp.image Prod.fst
  let B : Set (Euc 2) := B_extra ∪ DP_set
  have hB_fin : B.Finite := hBextra_fin.union hDP_fin
  have hB_disj : ∀ a : Fin N, q a ∉ B := fun a hmem => by
    rcases hmem with h1 | ⟨⟨p₁, p₂⟩, ⟨_, hp₂, hne, hEq⟩, rfl⟩
    · exact hBextra_disj (q a) (hq_mem a).1 (hq_mem a).2 h1
    · exact hKill_no_dp (q a) (hq_mem a).1 (hq_mem a).2 p₂ hp₂ hne.symm hEq.symm
  -- Step 1: Select pairwise-disjoint slanted upward segments avoiding `B` with tiny slope `m`:
  let M_caps : Finset ℝ := insert (δ_horiz / 2)
    (Finset.univ.image fun a : Fin N => min ((q a 1 - (q a 0 ^ 2 - 1)) / 64) ((1 - |q a 0|) / 8))
  let m_max_eff : ℝ := M_caps.min' (Finset.insert_nonempty _ _)
  have hmmax_pos : 0 < m_max_eff := by
    dsimp only [m_max_eff]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact half_pos hδhoriz
    · rcases Finset.mem_image.mp hv' with ⟨a, _, rfl⟩
      exact lt_min (by linarith [(hq_int a).2.1]) (by linarith [(hq_int a).1])
  have hmmax_le_h : m_max_eff ≤ δ_horiz / 2 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hmmax_le_low : ∀ a : Fin N, m_max_eff ≤ (q a 1 - (q a 0 ^ 2 - 1)) / 64 := fun a =>
    (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩))).trans
      (min_le_left _ _)
  have hmmax_le_x : ∀ a : Fin N, m_max_eff ≤ (1 - |q a 0|) / 8 := fun a =>
    (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩))).trans
      (min_le_right _ _)
  obtain ⟨m, t_top, hm_lt, hm8, _, ht_props, hInt_seg, hLens_seg, hSeg_pw, hSeg_B⟩ :=
    r2b_exists_slanted_upward_segments hq_int hq_inj hB_fin hB_disj hmmax_pos
  have hm_lt_horiz : |m| < δ_horiz / 2 := lt_of_lt_of_le hm_lt hmmax_le_h
  let γ2D (a : Fin N) : Set (Euc 2) := r2bSlantPt (q a) m '' Set.Icc (q a 1) (t_top a)
  let emb : Euc 2 → Euc4 := fun p => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]
  let K4 (a : Fin N) : Set Euc4 := emb '' γ2D a
  let K_all : Set Euc4 := ⋃ a : Fin N, K4 a
  have hγ2D_cpt (a : Fin N) : IsCompact (γ2D a) := isCompact_Icc.image (r2bSlantPt_continuous (q a) m)
  have hK4_cpt (a : Fin N) : IsCompact (K4 a) := (hγ2D_cpt a).image r2b_04a_embed_cont
  have hKall_cpt : IsCompact K_all := isCompact_iUnion hK4_cpt
  have hKall_sub : K_all ⊆ Metric.thickening W.r_W parabLens4D := by
    rintro _ ⟨_, ⟨a, rfl⟩, p, hp, rfl⟩
    rcases hp with ⟨t, ht, rfl⟩
    exact Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hLens_seg a t ht⟩
  -- Every point `p ∈ ⋃ a, γ2D a` is NOT a self-double point of `W.wCore`!
  have hSeg_no_dp : ∀ (a : Fin N), ∀ p ∈ γ2D a, ∀ p' ∈ parabLens2D, p' ≠ p → W.wCore p' ≠ W.wCore p := by
    intro a p hp p' hp' hne hEq
    exact Set.disjoint_left.mp (hSeg_B a) hp (Or.inr ⟨(p, p'), ⟨by
      rcases hp with ⟨t, ht, rfl⟩; exact hLens_seg a t ht, hp', hne.symm, hEq.symm⟩, rfl⟩)
  have hΨW_inj_Kall : Set.InjOn W.Ψ_W K_all := by
    rintro _ ⟨_, ⟨a, rfl⟩, p₁, hp₁, rfl⟩ _ ⟨_, ⟨b, rfl⟩, p₂, hp₂, rfl⟩ hEq
    have hp₁L : p₁ ∈ parabLens2D := by rcases hp₁ with ⟨t, ht, rfl⟩; exact hLens_seg a t ht
    have hp₂L : p₂ ∈ parabLens2D := by rcases hp₂ with ⟨t, ht, rfl⟩; exact hLens_seg b t ht
    by_cases h12 : p₁ = p₂
    · rw [h12]
    · exact False.elim (hSeg_no_dp a p₁ hp₁ p₂ hp₂L (Ne.symm h12) hEq.symm)
  -- Step 2: Open local injectivity radius `r_inj > 0` of `W.Ψ_W` around `K_all`:
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj_on⟩ :=
    r2b_injOn_open_nhds_of_compact Metric.isOpen_thickening hKall_cpt hKall_sub
      W.contMDiffOn_Ψ W.bij_fderiv_Ψ hΨW_inj_Kall
  -- Step 3: Compact far complement `C_far` of `parabLens2D` so `W.wCore '' C_far` avoids `W.Ψ_W '' K_all`:
  let C_far : Set (Euc 2) := parabLens2D \ (emb ⁻¹' Metric.thickening (r_inj / 2) K_all)
  have hCfar_cpt : IsCompact C_far :=
    isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter (Metric.isOpen_thickening.preimage r2b_04a_embed_cont).isClosed_compl)
      Set.sdiff_subset
  have hWcore_cont : ContinuousOn W.wCore parabLens2D :=
    W.contMDiffOn_Ψ.continuousOn.comp r2b_04a_embed_cont.continuousOn fun p hp =>
      Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hp⟩
  let Z_tot : Set M := Z_keep ∪ W.wCore '' C_far
  have hZtot_cl : IsClosed Z_tot :=
    hZkeep_cl.union (hCfar_cpt.image_of_continuousOn (hWcore_cont.mono Set.sdiff_subset)).isClosed
  have hKall_disj_Ztot : K_all ⊆ W.Ψ_W ⁻¹' Z_totᶜ := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩ (hZK | ⟨p', hp'C, hEq⟩)
    · have hpt_mem : r2bSlantPt (q a) m t ∈ parabLensInt2D ∨
          (|(r2bSlantPt (q a) m t) 0| < 1 ∧ (r2bSlantPt (q a) m t) 1 = 1 - (r2bSlantPt (q a) m t) 0 ^ 2) := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · right; exact ⟨(ht_props a).2.2.2, (ht_props a).2.2.1⟩
        · left; exact hInt_seg a t ⟨ht.1, hlt⟩
      have hnotB : r2bSlantPt (q a) m t ∉ B_extra := fun h =>
        Set.disjoint_left.mp (hSeg_B a) ⟨t, ht, rfl⟩ (Or.inl h)
      exact hZkeep_disj _ (hLens_seg a t ht) hpt_mem hnotB hZK
    · have hp'_ne : p' ≠ r2bSlantPt (q a) m t := by
        rintro rfl
        exact hp'C.2 (Metric.self_subset_thickening (half_pos hrinj0) K_all
          (Set.mem_iUnion.mpr ⟨a, r2bSlantPt (q a) m t, ⟨t, ht, rfl⟩, rfl⟩))
      exact hSeg_no_dp a _ ⟨t, ht, rfl⟩ p' hp'C.1 hp'_ne hEq
  have hOpen_compl : IsOpen (Metric.thickening W.r_W parabLens4D ∩ W.Ψ_W ⁻¹' Z_totᶜ) :=
    W.contMDiffOn_Ψ.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hZtot_cl.isOpen_compl
  obtain ⟨r_keep, hrkeep0, hrkeep_sub⟩ :=
    hKall_cpt.exists_thickening_subset_open hOpen_compl (fun z hz => ⟨hKall_sub hz, hKall_disj_Ztot hz⟩)
  -- Pairwise separation radius `r_pair` between distinct `K4 a, K4 b`:
  have hPair_r : ∀ a : Fin N, ∃ r_a : ℝ, 0 < r_a ∧
      ∀ b : Fin N, b ≠ a → Disjoint (Metric.thickening r_a (K4 a)) (Metric.thickening r_a (K4 b)) := by
    intro a
    let K_other : Set Euc4 := ⋃ b : {b : Fin N // b ≠ a}, K4 b.1
    have hKo_cl : IsClosed K_other := isClosed_iUnion_of_finite fun b => (hK4_cpt b.1).isClosed
    have hKa_sub : K4 a ⊆ K_otherᶜ := by
      rintro _ ⟨p, hp, rfl⟩ hmem
      rcases Set.mem_iUnion.mp hmem with ⟨⟨b, hba⟩, p', hp', hEq⟩
      have hp_eq : p = p' := by
        ext i; fin_cases i
        · exact congrArg (fun z : Euc4 => z 1) hEq.symm
        · exact congrArg (fun z : Euc4 => z 2) hEq.symm
      exact Set.disjoint_left.mp (hSeg_pw hba.symm) hp (hp_eq ▸ hp')
    obtain ⟨r_a, hra0, hra_sub⟩ := (hK4_cpt a).exists_thickening_subset_open hKo_cl.isOpen_compl hKa_sub
    refine ⟨r_a / 2, half_pos hra0, fun b hba => ?_⟩
    rw [Set.disjoint_left]
    intro z hza hzb
    obtain ⟨y₁, hy₁, hd₁⟩ := Metric.mem_thickening_iff.mp hza
    obtain ⟨y₂, hy₂, hd₂⟩ := Metric.mem_thickening_iff.mp hzb
    have htri : dist y₂ y₁ < r_a := lt_of_le_of_lt (dist_triangle y₂ z y₁) (by rw [dist_comm y₂ z]; linarith only [hd₁, hd₂])
    exact hra_sub (Metric.mem_thickening_iff.mpr ⟨y₁, hy₁, htri⟩)
      (Set.mem_iUnion.mpr ⟨⟨b, hba⟩, hy₂⟩)
  choose r_pair hrpair0 hrpair_disj using hPair_r
  let R_all : Finset ℝ := insert (min (min (r_inj / 2) r_keep) (1 / 2)) (Finset.univ.image r_pair)
  let r_safe : ℝ := R_all.min' (Finset.insert_nonempty _ _)
  have hrsafe0 : 0 < r_safe := by
    dsimp only [r_safe]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact lt_min (lt_min (half_pos hrinj0) hrkeep0) (by norm_num)
    · rcases Finset.mem_image.mp hv' with ⟨a, _, rfl⟩; exact hrpair0 a
  have hrsafe_inj : r_safe ≤ r_inj / 2 :=
    (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrsafe_keep : r_safe ≤ r_keep :=
    (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrsafe_pair : ∀ a : Fin N, r_safe ≤ r_pair a := fun a =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩))
  -- Step 4: Build each slanted-tube diffeomorphism `Ψ_a : SmoothDiffeo4D M` inside `thickening r_safe (K4 a)`:
  have hEach_lift : ∀ a : Fin N,
      ∃ (B_a : Set Euc4) (Ψ_a : SmoothDiffeo4D M),
        IsOpen B_a ∧
        B_a ⊆ Metric.thickening r_safe (K4 a) ∧
        emb (q a) ∈ B_a ∧
        (∀ x : M, x ∉ W.Ψ_W '' B_a → Ψ_a x = x) ∧
        MapsTo Ψ_a (W.Ψ_W '' B_a) (W.Ψ_W '' B_a) ∧
        (∀ p ∈ parabLens2D, emb p ∈ B_a →
          ∃ p' ∈ parabLens2D, emb p' ∈ B_a ∧
            Ψ_a (W.wCore p) = W.wCore p' ∧ p' ≠ q a ∧
            |p' 0 - p 0| ≤ 2 * |m| ∧ p' 1 ≤ p 1) := by
    intro a
    set hlow := q a 1 - (q a 0 ^ 2 - 1)
    have hlow_pos : 0 < hlow := by dsimp only [hlow]; linarith [(hq_int a).2.1]
    have hqx_pos : 0 < 1 - |q a 0| := by linarith [(hq_int a).1]
    have hm_low : |m| < hlow / 64 := lt_of_lt_of_le hm_lt (hmmax_le_low a)
    have hm_x : |m| < (1 - |q a 0|) / 8 := lt_of_lt_of_le hm_lt (hmmax_le_x a)
    let d_bot : ℝ := min (min (hlow / 4) (r_safe / 8)) (1 / 16)
    have hdbot0 : 0 < d_bot := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
    let v_bot_out : ℝ := q a 1 - d_bot
    have hvbot_lt : v_bot_out < q a 1 := by dsimp [v_bot_out]; linarith
    let δ_top : ℝ := min (r_safe / 8) 1
    have hδtop0 : 0 < δ_top := lt_min (by positivity) zero_lt_one
    have hδtop_le1 : δ_top ≤ 1 := min_le_right _ _
    let δ_u : ℝ := min (δ_top / 32) (min (hlow / 64) (min ((1 - |q a 0|) / 8) (r_safe / 8)))
    have hδu0 : 0 < δ_u := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    let δ_xw : ℝ := r_safe / 8
    have hδxw0 : 0 < δ_xw := by positivity
    have hδu_top : δ_u ≤ δ_top / 32 := min_le_left _ _
    have hδu_low : δ_u ≤ hlow / 64 := (min_le_right _ _).trans (min_le_left _ _)
    have hδu_x : δ_u ≤ (1 - |q a 0|) / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδu_safe : δ_u ≤ r_safe / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hdbot_low : d_bot ≤ hlow / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hdbot_safe : d_bot ≤ r_safe / 8 := (min_le_left _ _).trans (min_le_right _ _)
    have hdbot_16 : d_bot ≤ 1 / 16 := min_le_right _ _
    have hδtop_safe : δ_top ≤ r_safe / 8 := min_le_left _ _
    have hvbot_above : ∀ u v : ℝ, |u - q a 0| ≤ δ_u → v_bot_out ≤ v → v ≤ t_top a + δ_top →
        (u + m * (v - q a 1)) ^ 2 - 1 < v_bot_out ∧ |u + m * (v - q a 1)| < 1 := by
      intro u v hu hv1 hv2
      have hq1_gt : -1 < q a 1 := by nlinarith [(hq_int a).2.1, sq_nonneg (q a 0)]
      have hv_abs : |v - q a 1| ≤ 3 := by
        rw [abs_le]; constructor <;> linarith [(ht_props a).2.1, hδtop_le1]
      have hdiff_abs : |(u + m * (v - q a 1)) - q a 0| ≤ δ_u + 3 * |m| := by
        have hrew : (u + m * (v - q a 1)) - q a 0 = (u - q a 0) + m * (v - q a 1) := by ring
        rw [hrew]
        calc |(u - q a 0) + m * (v - q a 1)| ≤ |u - q a 0| + |m * (v - q a 1)| := abs_add_le _ _
          _ = |u - q a 0| + |m| * |v - q a 1| := by rw [abs_mul]
          _ ≤ δ_u + 3 * |m| := by nlinarith [abs_nonneg m]
      have hbd1 : |u + m * (v - q a 1)| < 1 := by
        have htri : |u + m * (v - q a 1)| ≤ |q a 0| + |(u + m * (v - q a 1)) - q a 0| := by
          have := abs_add_le (q a 0) ((u + m * (v - q a 1)) - q a 0); rwa [add_sub_cancel] at this
        linarith
      have hsq_diff : |(u + m * (v - q a 1)) ^ 2 - q a 0 ^ 2| ≤ 2 * (δ_u + 3 * |m|) := by
        have hfac : (u + m * (v - q a 1)) ^ 2 - q a 0 ^ 2 =
            ((u + m * (v - q a 1)) - q a 0) * ((u + m * (v - q a 1)) + q a 0) := by ring
        rw [hfac, abs_mul]
        have hsum2 : |(u + m * (v - q a 1)) + q a 0| ≤ 2 :=
          (abs_add_le _ _).trans (by linarith [(hq_int a).1])
        nlinarith [abs_nonneg ((u + m * (v - q a 1)) - q a 0), abs_nonneg ((u + m * (v - q a 1)) + q a 0)]
      exact ⟨by linarith [(abs_le.mp hsq_diff).2], hbd1⟩
    let uFn : Euc4 → ℝ := fun z => z 1 - m * (z 2 - q a 1)
    let B_a : Set Euc4 :=
      {z : Euc4 | z 0 ^ 2 + z 3 ^ 2 < δ_xw ^ 2 ∧ |uFn z - q a 0| < δ_u ∧
        v_bot_out < z 2 ∧ z 2 < t_top a + δ_top}
    let K_a : Set Euc4 :=
      {z : Euc4 | z 0 ^ 2 + z 3 ^ 2 ≤ δ_xw ^ 2 ∧ |uFn z - q a 0| ≤ δ_u ∧
        v_bot_out ≤ z 2 ∧ z 2 ≤ t_top a + δ_top}
    have huFn_cont : Continuous uFn :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.sub
        (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.sub continuous_const))
    have hBa_open : IsOpen B_a :=
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.pow 2)) continuous_const).inter <|
        (isOpen_lt (huFn_cont.sub continuous_const).abs continuous_const).inter <|
          (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter
            (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const)
    have hBK : B_a ⊆ K_a := fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
    have hKa_sub_safe : K_a ⊆ Metric.thickening r_safe (K4 a) := by
      intro z hz
      let t_cl : ℝ := min (t_top a) (max (q a 1) (z 2))
      have htcl_mem : t_cl ∈ Set.Icc (q a 1) (t_top a) :=
        ⟨le_min (ht_props a).1.le (le_max_left _ _), min_le_left _ _⟩
      let y0 : Euc4 := emb (r2bSlantPt (q a) m t_cl)
      have hy0_mem : y0 ∈ K4 a := ⟨r2bSlantPt (q a) m t_cl, ⟨t_cl, htcl_mem, rfl⟩, rfl⟩
      refine Metric.mem_thickening_iff.mpr ⟨y0, hy0_mem, ?_⟩
      rw [dist_eq_norm]
      have hdt : |z 2 - t_cl| ≤ max d_bot δ_top := by
        dsimp only [t_cl]
        rw [abs_le]
        by_cases h1 : z 2 < q a 1
        · rw [max_eq_left h1.le, min_eq_right (ht_props a).1.le]
          constructor <;> linarith [le_max_left d_bot δ_top, hz.2.2.1]
        · push Not at h1
          rw [max_eq_right h1]
          by_cases h2 : z 2 ≤ t_top a
          · rw [min_eq_right h2, sub_self]; constructor <;> linarith [le_max_left d_bot δ_top]
          · push Not at h2
            rw [min_eq_left h2.le]
            constructor <;> linarith [le_max_right d_bot δ_top, hz.2.2.2]
      have hdt_le : |z 2 - t_cl| ≤ r_safe / 8 := hdt.trans (max_le hdbot_safe hδtop_safe)
      have hz1_diff : |z 1 - y0 1| ≤ δ_u + |m| * |z 2 - t_cl| := by
        have hrew : z 1 - y0 1 = (uFn z - q a 0) + m * (z 2 - t_cl) := by
          dsimp only [uFn, y0, emb, r2bSlantPt]; simp; ring
        rw [hrew]
        calc |(uFn z - q a 0) + m * (z 2 - t_cl)|
            ≤ |uFn z - q a 0| + |m * (z 2 - t_cl)| := abs_add_le _ _
          _ = |uFn z - q a 0| + |m| * |z 2 - t_cl| := by rw [abs_mul]
          _ ≤ δ_u + |m| * |z 2 - t_cl| := by linarith [hz.2.1]
      have hz1_le : |z 1 - y0 1| ≤ r_safe / 4 := by
        nlinarith only [hz1_diff, hdt_le, hm8, hδu_safe, hrsafe0, abs_nonneg m, abs_nonneg (z 2 - t_cl)]
      have hsq : ‖z - y0‖ ^ 2 = z 0 ^ 2 + (z 1 - y0 1) ^ 2 + (z 2 - t_cl) ^ 2 + z 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [y0, emb, r2bSlantPt, Real.norm_eq_abs, sq_abs]
      have h1sq : (z 1 - y0 1) ^ 2 ≤ (r_safe / 4) ^ 2 := by
        rw [← sq_abs]; nlinarith only [hz1_le, abs_nonneg (z 1 - y0 1)]
      have h2sq : (z 2 - t_cl) ^ 2 ≤ (r_safe / 8) ^ 2 := by
        rw [← sq_abs]; nlinarith only [hdt_le, abs_nonneg (z 2 - t_cl)]
      have htot : ‖z - y0‖ ^ 2 < r_safe ^ 2 := by
        have hxw_sq : z 0 ^ 2 + z 3 ^ 2 ≤ (r_safe / 8) ^ 2 := hz.1
        rw [hsq]; nlinarith only [hxw_sq, h1sq, h2sq, hrsafe0]
      nlinarith only [htot, norm_nonneg (z - y0), hrsafe0]
    have hKa_cpt : IsCompact K_a := by
      have hcl : IsClosed K_a :=
        (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.pow 2).add
            ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.pow 2)) continuous_const).inter <|
          (isClosed_le (huFn_cont.sub continuous_const).abs continuous_const).inter <|
            (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter
              (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const)
      exact (hK4_cpt a).cthickening.of_isClosed_subset hcl
        (hKa_sub_safe.trans (Metric.thickening_subset_cthickening _ _))
    obtain ⟨g, hg_out, hg_inv, hg_dec, hg_lens⟩ :=
      r2b_single_slit_push_euc4 (hq_int a) hm8 (ht_props a).1 (ht_props a).2.1 (ht_props a).2.2.1
        hδxw0 hδu0 hδtop0 hδtop_le1 hδu_top hvbot_lt hvbot_above
    have hKa_sub_inj : K_a ⊆ Metric.thickening r_inj K_all :=
      hKa_sub_safe.trans ((Metric.thickening_mono (by linarith [hrsafe_inj] : r_safe ≤ r_inj) _).trans
        (Metric.thickening_subset_of_subset _ (Set.subset_iUnion K4 a)))
    obtain ⟨Ψ_a, hΨa_K, hΨa_out, hΨa_maps⟩ :=
      SwarmV5.exists_smoothDiffeo4D_of_compact_supported Metric.isOpen_thickening hBa_open hKa_cpt hBK
        hKa_sub_inj (W.contMDiffOn_Ψ.mono hrinj_sub) (fun z hz => W.bij_fderiv_Ψ z (hrinj_sub hz))
        hrinj_on g hg_out
    have hqa_Ba : emb (q a) ∈ B_a := by
      refine ⟨by simp [emb]; positivity, ?_, by simp [emb, hvbot_lt], by simp [emb]; linarith [(ht_props a).1, hδtop0]⟩
      change |q a 0 - m * (q a 1 - q a 1) - q a 0| < δ_u
      simpa using hδu0
    refine ⟨B_a, Ψ_a, hBa_open, hBK.trans hKa_sub_safe, hqa_Ba, hΨa_out, hΨa_maps, ?_⟩
    intro p hp hpB
    obtain ⟨hz'_eq, hp'_lens, hp'_ne, hhoriz, hdec⟩ := hg_lens p hp
    let z' := g.toEquiv (emb p)
    let p' : Euc 2 := WithLp.toLp 2 ![z' 1, z' 2]
    have hz'_eq' : z' = emb p' := hz'_eq
    have hz'_Ba : z' ∈ B_a := by
      by_contra hnot
      have hfix := hg_out z' hnot
      exact hnot (by rw [g.toEquiv.injective hfix]; exact hpB)
    refine ⟨p', hp'_lens, hz'_eq' ▸ hz'_Ba, ?_, hp'_ne, hhoriz, hdec⟩
    change Ψ_a (W.Ψ_W (emb p)) = W.Ψ_W (emb p')
    rw [hΨa_K (emb p) (hBK hpB), ← hz'_eq']
  choose B_a Ψ_a hBa_open hBa_safe hqa_Ba hΨa_out hΨa_maps hΨa_lens using hEach_lift
  -- Step 5: Compose the `N` pairwise-disjointly-supported diffeomorphisms `Ψ_0 ∘ ... ∘ Ψ_{N-1}`!
  have hBa_sub_inj (a : Fin N) : B_a a ⊆ Metric.thickening r_inj K_all :=
    (hBa_safe a).trans ((Metric.thickening_mono (by linarith [hrsafe_inj] : r_safe ≤ r_inj) _).trans
      (Metric.thickening_subset_of_subset _ (Set.subset_iUnion K4 a)))
  have hBa_sub_keep (a : Fin N) : B_a a ⊆ Metric.thickening r_keep K_all :=
    (hBa_safe a).trans ((Metric.thickening_mono hrsafe_keep _).trans
      (Metric.thickening_subset_of_subset _ (Set.subset_iUnion K4 a)))
  have hBa_pw : Pairwise fun a b : Fin N => Disjoint (B_a a) (B_a b) := fun a b hab =>
    (hrpair_disj a b hab.symm).mono
      ((hBa_safe a).trans (Metric.thickening_mono (hrsafe_pair a) _))
      ((hBa_safe b).trans (Metric.thickening_mono (hrsafe_pair a) _))
  have hImgBa_pw : Pairwise fun a b : Fin N => Disjoint (W.Ψ_W '' B_a a) (W.Ψ_W '' B_a b) := by
    intro a b hab
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hz12 : z₁ = z₂ := hrinj_on (hBa_sub_inj a hz₁) (hBa_sub_inj b hz₂) hEq.symm
    exact Set.disjoint_left.mp (hBa_pw hab) hz₁ (hz12 ▸ hz₂)
  let U_a (a : Fin N) : Set M := W.Ψ_W '' B_a a
  have hUa_open (a : Fin N) : IsOpen (U_a a) :=
    r2b_open_image_of_local_diffeo Metric.isOpen_thickening (hBa_open a) (hBa_sub_inj a)
      (W.contMDiffOn_Ψ.mono hrinj_sub) (fun z hz => W.bij_fderiv_Ψ z (hrinj_sub hz))
  let U_slit : Set M := ⋃ a : Fin N, U_a a
  have hUslit_open : IsOpen U_slit := isOpen_iUnion hUa_open
  have hUslit_sub_W : U_slit ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D := by
    rintro _ ⟨_, ⟨a, rfl⟩, z, hz, rfl⟩
    exact ⟨z, hrinj_sub (hBa_sub_inj a hz), rfl⟩
  have hUslit_disj_Ztot : Disjoint U_slit Z_tot := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨a, rfl⟩, z, hz, rfl⟩ hZ
    exact (hrkeep_sub (hBa_sub_keep a hz)).2 hZ
  -- Recursive composition of `Ψ_a` over `k ≤ N`:
  let compD : ∀ k : ℕ, k ≤ N → SmoothDiffeo4D M := fun k hk => by
    induction k with
    | zero => exact SmoothDiffeo4D.refl M
    | succ j ih => exact (ih (Nat.le_of_succ_le hk)).trans (Ψ_a ⟨j, hk⟩)
  have hComp_prop : ∀ (k : ℕ) (hk : k ≤ N),
      (∀ x : M, (∀ a : Fin N, a.1 < k → x ∉ U_a a) → (compD k hk) x = x) ∧
      (∀ a : Fin N, a.1 < k → ∀ x ∈ U_a a, (compD k hk) x = Ψ_a a x) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fun _ _ => rfl, fun a ha => (Nat.not_lt_zero _ ha).elim⟩
    | succ j ih =>
      obtain ⟨hfix_j, hact_j⟩ := ih (Nat.le_of_succ_le hk)
      constructor
      · intro x hx
        change Ψ_a ⟨j, hk⟩ ((compD j (Nat.le_of_succ_le hk)) x) = x
        rw [hfix_j x (fun a ha => hx a (Nat.lt_succ_of_lt ha))]
        exact hΨa_out ⟨j, hk⟩ x (hx ⟨j, hk⟩ (Nat.lt_succ_self j))
      · intro a ha x hx
        change Ψ_a ⟨j, hk⟩ ((compD j (Nat.le_of_succ_le hk)) x) = Ψ_a a x
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
        · rw [hact_j a hlt x hx]
          have hne : a ≠ ⟨j, hk⟩ := fun h => hlt.ne (congrArg Fin.val h)
          have hnot_j : Ψ_a a x ∉ U_a ⟨j, hk⟩ :=
            Set.disjoint_left.mp (hImgBa_pw hne) (hΨa_maps a hx)
          exact hΨa_out ⟨j, hk⟩ _ hnot_j
        · have ha_eq : a = ⟨j, hk⟩ := Fin.ext heq
          subst ha_eq
          rw [hfix_j x (fun b hb =>
            Set.disjoint_left.mp (hImgBa_pw (show b ≠ ⟨j, hk⟩ from fun h => hb.ne (congrArg Fin.val h))).symm hx)]
  let Ψ : SmoothDiffeo4D M := compD N le_rfl
  have hΨ_fix : ∀ x : M, x ∉ U_slit → Ψ x = x := fun x hx =>
    (hComp_prop N le_rfl).1 x fun a _ hmem => hx (Set.mem_iUnion.mpr ⟨a, hmem⟩)
  have hΨ_act : ∀ a : Fin N, ∀ x ∈ U_a a, Ψ x = Ψ_a a x := fun a x hx =>
    (hComp_prop N le_rfl).2 a a.2 x hx
  have hΨ_maps : MapsTo Ψ U_slit U_slit := fun x hx => by
    rcases Set.mem_iUnion.mp hx with ⟨a, ha⟩
    rw [hΨ_act a x ha]
    exact Set.mem_iUnion.mpr ⟨a, hΨa_maps a ha⟩
  -- Verify core image + `Z_kill` clearance + horizontal/vertical corridor bounds!
  have hCore_prop : ∀ p ∈ parabLens2D, ∃ p' ∈ parabLens2D,
      Ψ (W.wCore p) = W.wCore p' ∧ p' ∉ Q ∧ |p' 0 - p 0| < δ_horiz ∧ p' 1 ≤ p 1 := by
    intro p hp
    by_cases hmemU : W.wCore p ∈ U_slit
    · rcases Set.mem_iUnion.mp hmemU with ⟨a, z, hzB, hEq⟩
      -- Since `W.wCore p ∈ U_slit` and `U_slit` is disjoint from `W.wCore '' C_far`, `emb p ∈ thickening (r_inj/2) K_all`!
      have hp_near : emb p ∈ Metric.thickening (r_inj / 2) K_all := by
        by_contra hnot
        have hp_far : p ∈ C_far := ⟨hp, hnot⟩
        exact Set.disjoint_left.mp hUslit_disj_Ztot hmemU (Or.inr ⟨p, hp_far, rfl⟩)
      have hz_eq : z = emb p := hrinj_on (hBa_sub_inj a hzB)
        (Metric.thickening_mono (by linarith [hrinj0] : r_inj / 2 ≤ r_inj) K_all hp_near) hEq
      have hp_Ba : emb p ∈ B_a a := hz_eq ▸ hzB
      obtain ⟨p', hp'_lens, hp'_Ba, hΨa_eq, hp'_ne, hhoriz, hdec⟩ := hΨa_lens a p hp hp_Ba
      refine ⟨p', hp'_lens, (hΨ_act a (W.wCore p) ⟨z, hzB, hEq⟩).trans hΨa_eq, ?_,
        lt_of_le_of_lt hhoriz (by linarith), hdec⟩
      intro hp'Q
      rw [← hq_range] at hp'Q
      rcases hp'Q with ⟨b, hb⟩
      by_cases hab : b = a
      · subst hab; exact hp'_ne hb.symm
      · exact Set.disjoint_left.mp (hBa_pw hab) (hb ▸ hqa_Ba b) hp'_Ba
    · refine ⟨p, hp, hΨ_fix _ hmemU, ?_, by simpa using hδhoriz, le_rfl⟩
      intro hpQ
      rw [← hq_range] at hpQ
      rcases hpQ with ⟨a, rfl⟩
      exact hmemU (Set.mem_iUnion.mpr ⟨a, emb (q a), hqa_Ba a, rfl⟩)
  refine ⟨U_slit, Ψ, hUslit_open, hUslit_sub_W, hUslit_disj_Ztot.mono_right Set.subset_union_left,
    hΨ_fix, hΨ_maps, ?_, fun p hp => ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hKill
    obtain ⟨p', hp'_lens, hEq, hp'_notQ, _, _⟩ := hCore_prop p hp
    rw [hEq] at hKill
    exact hp'_notQ ⟨hp'_lens, hKill⟩
  · obtain ⟨p', hp'_lens, hEq, _, hhoriz, hdec⟩ := hCore_prop p hp
    exact ⟨p', hp'_lens, hEq, hhoriz, hdec⟩

end MultiSlitLift

#print axioms r2b_exists_slanted_upward_segments
#print axioms r2b_single_slit_push_euc4
#print axioms r2b_finger_slit_clear_finite_hits_one

end Poincare4DModern.Core

