import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05J_PreCancelEqualize
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05I_SurvivorLeveling

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #6 Final Seal — Four-Level to Exact Leveled Survivors (`05J_FourLevelToLeveled`)

Given `F4 : W2SwarmFourLevelSurvivors5D T` whose ONLY critical heights are the exact four levels
`2` (`I₂_old`, index 2), `2.46` (`I₃_surv`, index 3), `2.54` (`I₂_surv`, index 2), and
`3` (`I₃_old`, index 3), levels all surviving critical points to exact heights `2` and `3`:

1. **Stage A** (`w2_swarm_05j_sep_escape_past_level_5d` on `(2.465, 2.48, 2.52, 2.535)`, `k_hi = 2`):
   Separates ascending `S¹` of `I₃_surv` (at `2.46`) from descending `S¹` of `I₂_surv` (at `2.54`),
   giving clean forward escape of `S¹_asc(I₃_surv)` to `2.70`.
2. **Stage B** (`w2_swarm_05j_sep_escape_past_level_5d` on `(2.65, 2.70, 2.90, 2.95)`, `k_hi = 3`):
   Separates ascending `S¹` of `I₃_surv` from descending `S²` of `I₃_old` (at `3`), giving clean
   forward escape of `S¹_asc(I₃_surv)` all the way to `3.15`.
3. **Stage C** (`w2_swarm_05j_equi_up_shift_5d`):
   Moves every `I₃_surv` UP from `2.46` to exact height `3` (leaving `Y₂` unchanged), making
   `(2, 2.54)` completely critical-free.
4. **Stage D** (in reflected coordinates `(5 - g₃, Y₂.neg)`):
   Applies `w2_swarm_05j_sep_escape_past_level_5d` on `(2.55, 2.60, 2.90, 2.95)` (`k_hi = 3`) to
   separate ascending `S¹` of `I₂_surv` (at reflected `2.46`) from descending `S²` of `I₂_old`
   (at reflected `3`), then `w2_swarm_05j_equi_up_shift_5d` to move every `I₂_surv` to reflected
   height `3` (original height `2`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

/-! ## Section 1 — Compact Radial Slabs & Nonempty Level Sets on `CappedInterior U` -/

section InteriorLevelHelpers

omit [SecondCountableTopology P] in
lemma w2_swarm_05j_radial_slabs_of_ends_5d
    (T : WallTrappedSelfIndexedStructure hU D eU δ)
    {f : CappedInterior U → ℝ} (hf : Continuous f)
    (hends : ∀ x : CappedInterior U, T.F_self x.1 ≤ 0.45 ∨ 4.55 ≤ T.F_self x.1 → f x = T.F_self x.1) :
    ∀ a b s : ℝ, -(1 / 2 : ℝ) < a → b < 11 / 2 →
      IsCompact {x : CappedInterior U | a ≤ f x ∧ f x ≤ b ∧ T.r_sm x.1 ≤ s} := by
  intro a b s ha hb
  let F := T.F_self ∘ (Subtype.val : CappedInterior U → CappedCylinder U)
  let r := T.r_sm ∘ (Subtype.val : CappedInterior U → CappedCylinder U)
  let l := min a (0.45 : ℝ)
  let u := max b (4.55 : ℝ)
  have hl : -(1 / 2 : ℝ) < l := lt_min ha (by norm_num)
  have hu : u < 11 / 2 := max_lt hb (by norm_num)
  have hK : ∀ t, IsCompact {z | l ≤ F z ∧ F z ≤ u ∧ r z ≤ t} := fun t => by
    convert T.toBoundedSpread.compact_int_band_sublevel t l u hl hu using 1
    ext z; simp only [Set.mem_ofPred_eq, F, r, Function.comp_apply]; tauto
  exact w2_swarm_compact_radial_slabs_of_band_edit hf T.r_sm_smooth_int.continuous hK
    (fun x hx => hends x (hx.imp (fun h => h.le.trans (min_le_right _ _))
      (fun h => (le_max_right _ _).trans h.le)))
    a b s (min_le_left _ _) (le_max_left _ _)

omit [SecondCountableTopology P] in
lemma w2_swarm_05j_exists_level_pt_5d
    (T : WallTrappedSelfIndexedStructure hU D eU δ)
    {f : CappedInterior U → ℝ} (hf : Continuous f)
    (hends : ∀ x : CappedInterior U, T.F_self x.1 ≤ 0.45 ∨ 4.55 ≤ T.F_self x.1 → f x = T.F_self x.1)
    {c : ℝ} (hc_lo : -(1 / 2 : ℝ) < c) (hc_hi : c < 11 / 2) :
    ∃ x : CappedInterior U, f x = c := by
  let f_ext : CappedCylinder U → ℝ := fun w =>
    if hw : w ∈ CappedInterior U then f ⟨w, hw⟩ else T.F_self w
  have hint_iff : ∀ w : CappedCylinder U, w ∈ CappedInterior U ↔ -(1 / 2 : ℝ) < T.F_self w ∧ T.F_self w < 11 / 2 :=
    fun w => ⟨fun hw => T.F_self_int_bounds ⟨w, hw⟩, fun h => T.toBoundedSpread.mem_cappedInterior_of_F_Ioo h.1 h.2⟩
  have hint_open : IsOpen (CappedInterior U) := by
    have hEq : CappedInterior U = {w : CappedCylinder U | -(1 / 2 : ℝ) < T.F_self w ∧ T.F_self w < 11 / 2} :=
      Set.ext hint_iff
    rw [hEq]
    exact (isOpen_lt continuous_const T.F_self_continuous).inter (isOpen_lt T.F_self_continuous continuous_const)
  have hfext_cont : Continuous f_ext := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w ∈ CappedInterior U
    · have hcont_sub : ContinuousAt (fun z : CappedInterior U => f z) ⟨w, hw⟩ := hf.continuousAt
      have hev : f_ext =ᶠ[𝓝 w] fun z => if hz : z ∈ CappedInterior U then f ⟨z, hz⟩ else T.F_self z :=
        Filter.EventuallyEq.rfl
      -- Lift continuity on the open set `CappedInterior U`:
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hnb : (Subtype.val : CappedInterior U → CappedCylinder U) '' (f ⁻¹' Metric.ball (f ⟨w, hw⟩) ε) ∈ 𝓝 w := by
        have ho : IsOpen (f ⁻¹' Metric.ball (f ⟨w, hw⟩) ε) := Metric.isOpen_ball.preimage hf
        have hopen_img : IsOpen ((Subtype.val : CappedInterior U → CappedCylinder U) '' (f ⁻¹' Metric.ball (f ⟨w, hw⟩) ε)) :=
          Topology.IsOpenEmbedding.isOpenMap hint_open.isOpenEmbedding_subtypeVal _ ho
        exact hopen_img.mem_nhds ⟨⟨w, hw⟩, Metric.mem_ball_self hε, rfl⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnb
      refine ⟨r, hr_pos, fun z hz => ?_⟩
      obtain ⟨z', hz', rfl⟩ := hr_sub hz
      dsimp only [f_ext]
      rw [dite_eq_left z'.2, dite_eq_left hw]
      exact hz'
    · have hF_out : T.F_self w < 0.45 ∨ 4.55 < T.F_self w := by
        by_contra h
        push Not at h
        exact hw ((hint_iff w).mpr ⟨by linarith [h.1], by linarith [h.2]⟩)
      have ho : IsOpen {z : CappedCylinder U | T.F_self z < 0.45 ∨ 4.55 < T.F_self z} :=
        (isOpen_lt T.F_self_continuous continuous_const).union (isOpen_lt continuous_const T.F_self_continuous)
      have hev : f_ext =ᶠ[𝓝 w] T.F_self :=
        Filter.eventually_of_mem (ho.mem_nhds hF_out) fun z hz => by
          dsimp only [f_ext]; split_ifs with hz_int
          · exact hends ⟨z, hz_int⟩ (hz.imp le_of_lt le_of_lt)
          · rfl
      exact T.F_self_continuous.continuousAt.congr hev.symm
  let u := eU.symm 0
  let γ : Path (cappedBottom U u.1) (cappedTop U u) :=
    { toFun := fun t => ⟨(u.1, t), Or.inr u.2⟩
      continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk (fun _ => Or.inr u.2)
      source' := rfl
      target' := rfl }
  let h : unitInterval → ℝ := f_ext ∘ γ
  have hh_cont : Continuous h := hfext_cont.comp γ.continuous
  have h0 : h 0 = -(1 / 2 : ℝ) := by
    change f_ext (cappedBottom U u.1) = -(1 / 2 : ℝ)
    have hnot : cappedBottom U u.1 ∉ CappedInterior U := fun hin => by
      have h1 := (hint_iff _).mp hin; rw [T.F_self_bot] at h1; linarith
    dsimp only [f_ext]; rw [dite_eq_right hnot]; exact T.F_self_bot _
  have h1 : h 1 = (11 / 2 : ℝ) := by
    change f_ext (cappedTop U u) = (11 / 2 : ℝ)
    have hnot : cappedTop U u ∉ CappedInterior U := fun hin => by
      have h1 := (hint_iff _).mp hin; rw [T.F_self_top] at h1; linarith
    dsimp only [f_ext]; rw [dite_eq_right hnot]; exact T.F_self_top _
  have hc_mem : c ∈ Set.range h :=
    (isPreconnected_range hh_cont).ordConnected.out ⟨0, h0⟩ ⟨1, h1⟩ ⟨hc_lo.le, hc_hi.le⟩
  obtain ⟨t, ht⟩ := hc_mem
  have hγ_int : γ t ∈ CappedInterior U := by
    by_contra hnot
    have hF_eq : T.F_self (γ t) = c := by
      change f_ext (γ t) = c at ht; dsimp only [f_ext] at ht; rwa [dite_eq_right hnot] at ht
    exact hnot ((hint_iff _).mpr ⟨by rw [hF_eq]; exact hc_lo, by rw [hF_eq]; exact hc_hi⟩)
  refine ⟨⟨γ t, hγ_int⟩, ?_⟩
  change f_ext (γ t) = c at ht; dsimp only [f_ext] at ht; rwa [dite_eq_left hγ_int] at ht

end InteriorLevelHelpers

/-! ## Section 2 — Four-Stage Global Leveling (`2, 2.46, 2.54, 3` → `2, 3`) -/

section FourLevelToLeveled

private lemma morseQuad_3_w2EmbedAsc3 (w : Euc 2) :
    morseQuad 3 5 (w2EmbedAsc3 w) = ‖w‖ ^ 2 := by
  unfold morseQuad w2EmbedAsc3
  simp only [Finset.sum_filter, Fin.sum_univ_five, mkEuc5_zero, mkEuc5_one, mkEuc5_two,
    mkEuc5_three, mkEuc5_four]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  norm_num

set_option maxHeartbeats 2400000 in
/-- **Four-Level Survivor Leveling (`w2_swarm_05j_level_four_level_5d`)**:
Takes ANY `F4 : W2SwarmFourLevelSurvivors5D T` (critical heights `2, 2.46, 2.54, 3` with adapted
germs) and produces a completely leveled `B : W2SwarmUnleveledSurvivors5D T` whose EVERY critical
point has exact height `2` (index 2 germ) or exact height `3` (index 3 germ)! -/
theorem w2_swarm_05j_level_four_level_5d
    (T : WallTrappedSelfIndexedStructure hU D eU δ)
    (F4 : W2SwarmFourLevelSurvivors5D T) :
    ∃ B : W2SwarmUnleveledSurvivors5D T,
      ∀ p : CappedInterior U, IsCriticalPt 5 B.g p →
        (B.g p = 2 ∧ W2SwarmAdaptedGerm5D B.g B.Y p 2) ∨
        (B.g p = 3 ∧ W2SwarmAdaptedGerm5D B.g B.Y p 3) := by
  classical
  let g := F4.g
  let Y := F4.Y
  let L := F4.R
  let r : CappedInterior U → ℝ := T.r_sm ∘ Subtype.val
  have hr_cont : Continuous r := T.r_sm_continuous.comp continuous_subtype_val
  have hKg : ∀ a b s : ℝ, -(1 / 2 : ℝ) < a → b < 11 / 2 →
      IsCompact {x : CappedInterior U | a ≤ g x ∧ g x ≤ b ∧ r x ≤ s} :=
    w2_swarm_05j_radial_slabs_of_ends_5d T F4.hg.continuous fun x hx => (F4.hends x hx).1
  have hfin_crit : ∀ s : ℝ, {x : CappedInterior U | IsCriticalPt 5 g x ∧ r x ≤ s}.Finite := fun s => by
    have hK := hKg 1 4 s (by norm_num) (by norm_num)
    refine (criticalPoints_inter_compact_finite (F4.hg.of_le (by norm_num)) hK
      (F4.hm.mono (Set.subset_univ _))).subset fun x hx => ?_
    have hc : (1 : ℝ) ≤ g x ∧ g x ≤ 4 := by
      dsimp only [g]
      rcases F4.hcharts x hx.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases h with h | h <;> (rw [h]; norm_num)
    exact ⟨⟨hc.1, hc.2, hx.2⟩, hx.1⟩
  have hgb_le : ∀ x : CappedInterior U, -(1 / 2 : ℝ) ≤ g x ∧ g x ≤ 11 / 2 := fun x =>
    ⟨(F4.hb x).1.le, (F4.hb x).2.le⟩
  -- Define the four critical-level index sets:
  let I₃_surv := {x : CappedInterior U // IsCriticalPt 5 g x ∧ g x = 2.46}
  let I₂_surv := {x : CappedInterior U // IsCriticalPt 5 g x ∧ g x = 2.54}
  let I₃_old  := {x : CappedInterior U // IsCriticalPt 5 g x ∧ g x = 3}
  let I₂_old  := {x : CappedInterior U // IsCriticalPt 5 g x ∧ g x = 2}
  have hfin_sub : ∀ (c : ℝ) (s : ℝ), {i : {x : CappedInterior U // IsCriticalPt 5 g x ∧ g x = c} | r i.1 ≤ s}.Finite :=
    fun c s => (hfin_crit s).preimage (Subtype.val_injective.injOn) |>.subset fun i hi => ⟨i.2.1, hi⟩
  -- Extract adapted index-3 charts and small local ascending 1-spheres for `I₃_surv`:
  have hI3_germ : ∀ i : I₃_surv, W2SwarmEscapeGerm5D g Y i.1 3 := fun i => by
    rcases F4.hcharts i.1 i.2.1 with ⟨h, _⟩ | ⟨_, hg⟩
    · rcases h with h | h <;> linarith [i.2.2]
    · exact hg
  have hI2s_germ : ∀ j : I₂_surv, W2SwarmEscapeGerm5D g Y j.1 2 := fun j => by
    rcases F4.hcharts j.1 j.2.1 with ⟨_, hg⟩ | ⟨h, _⟩
    · exact hg
    · rcases h with h | h <;> linarith [j.2.2]
  have hI3o_germ : ∀ j : I₃_old, W2SwarmEscapeGerm5D g Y j.1 3 := fun j => by
    rcases F4.hcharts j.1 j.2.1 with ⟨h, _⟩ | ⟨_, hg⟩
    · rcases h with h | h <;> linarith [j.2.2]
    · exact hg
  have hI2o_germ : ∀ j : I₂_old, W2SwarmEscapeGerm5D g Y j.1 2 := fun j => by
    rcases F4.hcharts j.1 j.2.1 with ⟨_, hg⟩ | ⟨h, _⟩
    · exact hg
    · rcases h with h | h <;> linarith [j.2.2]
  have hI3_chart : ∀ i : I₃_surv, ∃ (φ : OpenPartialHomeomorph (CappedInterior U) Euc5) (r_m r_lo : ℝ),
      φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U) ∧
      i.1 ∈ φ.source ∧ φ i.1 = 0 ∧ 0 < r_m ∧ Metric.closedBall (0 : Euc5) r_m ⊆ φ.target ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) r_m, g (φ.symm z) = 2.46 + morseQuad 3 5 z) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) r_m, chartVec φ Y.toFun z = morseGrad2 3 z) ∧
      0 < r_lo ∧ 2 * r_lo < r_m ∧ r_lo ^ 2 < 0.005 ∧ r_m ^ 2 ≤ 0.01 ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) r_lo, |r (φ.symm z) - r i.1| ≤ 1) := by
    intro i
    obtain ⟨φ, r_m, hφ_ma, hsrc, h0, hrm_pos, hcb, hφ_F, hφ_X⟩ := hI3_germ i
    have h0t : (0 : Euc5) ∈ φ.target := hcb (Metric.mem_closedBall_self hrm_pos.le)
    have hsymm0 : φ.symm 0 = i.1 := by rw [← h0, φ.left_inv hsrc]
    have hcont : ContinuousAt (fun z => r (φ.symm z)) 0 :=
      hr_cont.continuousAt.comp (φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds h0t))
    obtain ⟨ρ_r, hρr_pos, hρr_ball⟩ := Metric.mem_nhds_iff.mp
      (hcont.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))))
    let r_m' : ℝ := min r_m 0.1
    have hrm'_pos : 0 < r_m' := lt_min hrm_pos (by norm_num)
    have hrm'_le : r_m' ≤ r_m := min_le_left _ _
    have hrm'_sq : r_m' ^ 2 ≤ 0.01 := by have h1 : r_m' ≤ 0.1 := min_le_right _ _; nlinarith
    let r_lo : ℝ := min (r_m' / 4) (min 0.05 (ρ_r / 2))
    have hrlo_pos : 0 < r_lo := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
    have hrlo_rm : r_lo ≤ r_m' / 4 := min_le_left _ _
    have hrlo_05 : r_lo ≤ 0.05 := (min_le_right _ _).trans (min_le_left _ _)
    have hrlo_ρ : r_lo < ρ_r := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hρr_pos)
    refine ⟨φ, r_m', r_lo, hφ_ma, hsrc, h0, hrm'_pos, (Metric.closedBall_subset_closedBall hrm'_le).trans hcb,
      fun z hz => by rw [← i.2.2]; exact hφ_F z (Metric.closedBall_subset_closedBall hrm'_le hz),
      fun z hz => hφ_X z (Metric.closedBall_subset_closedBall hrm'_le hz),
      hrlo_pos, by linarith, by nlinarith, hrm'_sq, fun z hz => ?_⟩
    have hdist : dist (r (φ.symm z)) (r (φ.symm 0)) < 1 := hρr_ball (Metric.closedBall_subset_ball hrlo_ρ hz)
    rw [Real.dist_eq, hsymm0] at hdist; exact hdist.le
  choose φ₃ r_m3 r_lo3 hφ3_ma hφ3_src hφ3_0 hrm3_pos hcb3 hφ3_F hφ3_X hrlo3_pos hrlo3_lt hrlo3_sq
    hrm3_sq hrlo3_rad using hI3_chart
  let S_asc3 : I₃_surv → Euc 2 → CappedInterior U := fun i w => (φ₃ i).symm (w2EmbedAsc3 w)
  have hS3_sm : ∀ i, ∃ U_s : Set (Euc 2), IsOpen U_s ∧ Metric.sphere (0 : Euc 2) (r_lo3 i) ⊆ U_s ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc5)) ∞ (S_asc3 i) U_s := fun i => by
    refine ⟨Metric.ball (0 : Euc 2) (r_m3 i), Metric.isOpen_ball, fun w hw => ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right, hw]; linarith [hrlo3_lt i, hrlo3_pos i]
    · exact (contMDiffOn_symm_of_mem_maximalAtlas (hφ3_ma i)).comp contDiff_w2EmbedAsc3.contMDiff.contMDiffOn
        fun w hw => hcb3 i (Metric.ball_subset_closedBall (by
          rw [Metric.mem_ball, dist_zero_right, norm_w2EmbedAsc3]
          simpa [Metric.mem_ball, dist_zero_right] using hw))
  have hS3_fin : ∀ s : ℝ, {i : I₃_surv | ∃ w ∈ Metric.sphere (0 : Euc 2) (r_lo3 i), r (S_asc3 i w) ≤ s}.Finite := fun s =>
    (hfin_sub 2.46 (s + 1)).subset fun i ⟨w, hw, hrw⟩ => by
      have hcb_w : w2EmbedAsc3 w ∈ Metric.closedBall (0 : Euc5) (r_lo3 i) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_w2EmbedAsc3]
        rw [Metric.mem_sphere, dist_zero_right] at hw; exact hw.le
      have hrad := hrlo3_rad i _ hcb_w
      change r i.1 ≤ s + 1; linarith [(abs_le.mp hrad).1]
  have hS3_g : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo3 i), g (S_asc3 i w) = 2.46 + (r_lo3 i) ^ 2 := by
    intro i w hw
    have hwn : ‖w‖ = r_lo3 i := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hcb_w : w2EmbedAsc3 w ∈ Metric.closedBall (0 : Euc5) (r_m3 i) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_w2EmbedAsc3, hwn]; linarith [hrlo3_lt i, hrlo3_pos i]
    dsimp only [S_asc3]; rw [hφ3_F i _ hcb_w, morseQuad_3_w2EmbedAsc3, hwn]
  -- Initial regular escape of `S_asc3` from `2.46 + r_lo3^2` to `2.48` (critical-free!):
  have hS3_esc_248 : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo3 i),
      ∃ y : CappedInterior U, g y = 2.48 ∧
        W2SwarmTransit5D Y {z | (2.46 : ℝ) ≤ g z ∧ g z ≤ 2.48 ∧ ¬ IsCriticalPt 5 g z} (S_asc3 i w) y := by
    intro i w hw
    have hgw := hS3_g i w hw
    exact w2_swarm_05j_regular_hit_transit_5d F4.hg F4.hnn F4.hpos F4.hR F4.hspread
      (a_lo := 2.46) (b_hi := 2.48) (x₀ := S_asc3 i w)
      (by linarith [sq_pos_of_pos (hrlo3_pos i)]) (by linarith [hrlo3_sq i])
      (hKg 2.46 2.48 _ (by norm_num) (by norm_num))
      fun x h1 h2 _ hc => by
        rcases F4.hcharts x hc with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases h with h | h <;> linarith [sq_pos_of_pos (hrlo3_pos i)]
  -- =====================================================================================
  -- STAGE A: Separate `I₃_surv` (at 2.46) from `I₂_surv` (at 2.54) on `(2.465, 2.48, 2.52, 2.535)`!
  -- =====================================================================================
  obtain ⟨Y₁, L₁, hL₁_nn, hY₁_lie, hY₁_out, hY₁_spread, hS3_esc_270⟩ :=
    w2_swarm_05j_sep_escape_past_level_5d F4.hg hr_cont hgb_le
      (F_min := -(1 / 2)) (F_max := 11 / 2)
      (a_slab := 2.46) (a_lo := 2.465) (c₁ := 2.48) (c₂ := 2.52) (b_hi := 2.535) (c_hi := 2.54) (b_slab := 2.70)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      F4.hnn F4.hpos F4.hR F4.hspread
      (fun s => hKg 2.46 2.70 s (by norm_num) (by norm_num))
      (fun x h1 h2 hc => by rcases F4.hcharts x hc with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases h with h | h <;> linarith)
      (w2_swarm_05j_exists_level_pt_5d T F4.hg.continuous (fun x hx => (F4.hends x hx).1) (by norm_num) (by norm_num))
      (k_hi := 2) (Or.inl rfl) (Subtype.val : I₂_surv → CappedInterior U)
      (fun x h1 h2 hc => by
        rcases F4.hcharts x hc with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases h with h | h
        · linarith
        · exact ⟨⟨x, hc, h⟩, rfl⟩
        · linarith
        · linarith)
      (fun j => j.2.2) hI2s_germ (hfin_sub 2.54) hrlo3_pos hS3_sm hS3_fin hS3_esc_248
  -- =====================================================================================
  -- STAGE B: Separate `I₃_surv` from `I₃_old` (at 3) on `(2.65, 2.70, 2.90, 2.95)`!
  -- =====================================================================================
  have hY₁_nn : ∀ x, 0 ≤ Y₁.lieDeriv g x := fun x => by rw [hY₁_lie]; exact F4.hnn x
  have hY₁_pos : ∀ x, 0 < Y₁.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x := fun x => by rw [hY₁_lie]; exact F4.hpos x
  have hI3o_germ1 : ∀ j : I₃_old, W2SwarmEscapeGerm5D g Y₁ j.1 3 := fun j =>
    w2_swarm_escape_germ_congr_5d (hI3o_germ j) Filter.EventuallyEq.rfl
      (Filter.eventually_of_mem ((isOpen_lt continuous_const F4.hg.continuous).mem_nhds
        (by change (2.52 : ℝ) < g j.1; rw [j.2.2]; norm_num)) fun x hx =>
          hY₁_out x fun h => by have hx' : (2.52 : ℝ) < g x := hx; linarith [h.2])
  obtain ⟨Y₂, L₂, hL₂_nn, hY₂_lie, hY₂_out, hY₂_spread, hS3_esc_315⟩ :=
    w2_swarm_05j_sep_escape_past_level_5d F4.hg hr_cont hgb_le
      (F_min := -(1 / 2)) (F_max := 11 / 2)
      (a_slab := 2.46) (a_lo := 2.65) (c₁ := 2.70) (c₂ := 2.90) (b_hi := 2.95) (c_hi := 3) (b_slab := 3.15)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hY₁_nn hY₁_pos hL₁_nn hY₁_spread
      (fun s => hKg 2.46 3.15 s (by norm_num) (by norm_num))
      (fun x h1 h2 hc => by rcases F4.hcharts x hc with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases h with h | h <;> linarith)
      (w2_swarm_05j_exists_level_pt_5d T F4.hg.continuous (fun x hx => (F4.hends x hx).1) (by norm_num) (by norm_num))
      (k_hi := 3) (Or.inr rfl) (Subtype.val : I₃_old → CappedInterior U)
      (fun x h1 h2 hc => by
        rcases F4.hcharts x hc with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases h with h | h
        · linarith
        · linarith
        · exact ⟨⟨x, hc, h⟩, rfl⟩
        · linarith)
      (fun j => j.2.2) hI3o_germ1 (hfin_sub 3) hrlo3_pos hS3_sm hS3_fin hS3_esc_270
  have hY₂_lie_g : ∀ x, Y₂.lieDeriv g x = Y.lieDeriv g x := fun x => (hY₂_lie x).trans (hY₁_lie x)
  have hY₂_nn : ∀ x, 0 ≤ Y₂.lieDeriv g x := fun x => by rw [hY₂_lie_g]; exact F4.hnn x
  have hY₂_pos : ∀ x, 0 < Y₂.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x := fun x => by rw [hY₂_lie_g]; exact F4.hpos x
  have hY₂_eq_Y : ∀ x, g x ∉ Set.Ioo (2.48 : ℝ) 2.52 → g x ∉ Set.Ioo (2.70 : ℝ) 2.90 → Y₂.toFun x = Y.toFun x :=
    fun x h1 h2 => (hY₂_out x h2).trans (hY₁_out x h1)
  have hφ3_Y₂ : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m3 i), chartVec (φ₃ i) Y₂.toFun z = morseGrad2 3 z := by
    intro i z hz
    have hgz : g ((φ₃ i).symm z) ≤ 2.47 := by
      rw [hφ3_F i z hz, w2MorseQuad_eq_pos_sub_neg]
      have hpos_le : w2MorsePosSq 3 z ≤ ‖z‖ ^ 2 := by linarith [w2NormSq_eq_neg_add_pos 3 z, w2MorseNegSq_nonneg 3 z]
      have hzn : ‖z‖ ≤ r_m3 i := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hsq : ‖z‖ ^ 2 ≤ (r_m3 i) ^ 2 := by nlinarith [norm_nonneg z, hrm3_pos i]
      linarith [w2MorseNegSq_nonneg 3 z, hrm3_sq i]
    unfold chartVec
    rw [hY₂_eq_Y _ (fun h => by linarith [h.1]) (fun h => by linarith [h.1])]
    exact hφ3_X i z hz
  -- =====================================================================================
  -- STAGE C: Move ALL `I₃_surv` UP from `2.46` to exact height `3` (with `Y₂` unchanged)!
  -- =====================================================================================
  obtain ⟨g₃, hg₃_sm, hg₃_morse, hg₃_out, hg₃_bd, hg₃_p, hg₃_evp, hg₃_crit, hg₃_evother, hg₃_nn, hg₃_pos⟩ :=
    w2_swarm_05j_equi_up_shift_5d F4.hg F4.hm hr_cont hY₂_nn hY₂_pos hL₂_nn hY₂_spread
      (a_lo := 2.40) (c_src := 2.46) (c_tgt := 3) (b_tube := 3.10) (b_ext := 3.15)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun s => hKg 2.40 3.15 s (by norm_num) (by norm_num))
      (Subtype.val : I₃_surv → CappedInterior U) Subtype.val_injective (fun i => i.2.1) (fun i => i.2.2)
      (hfin_sub 2.46) φ₃ r_m3 r_lo3 hφ3_ma hφ3_src hφ3_0 hrm3_pos hcb3 hφ3_F hφ3_Y₂
      hrlo3_pos hrlo3_lt (fun i => by linarith [hrlo3_sq i]) (fun i => by linarith [hrlo3_sq i]) hS3_esc_315
  have hg₃_bounds : ∀ x, -(1 / 2 : ℝ) < g₃ x ∧ g₃ x < 11 / 2 := fun x =>
    ⟨lt_of_lt_of_le (lt_min (F4.hb x).1 (by norm_num)) (hg₃_bd x).1,
     lt_of_le_of_lt (hg₃_bd x).2 (max_lt (F4.hb x).2 (by norm_num))⟩
  have hg₃_ends : ∀ x, T.F_self x.1 ≤ 0.45 ∨ 4.55 ≤ T.F_self x.1 → g₃ x = T.F_self x.1 ∧ Y₂.toFun x = T.X_self.toFun x := by
    intro x hx
    have h1 := F4.hends x hx
    have h2 : g x < 2.40 ∨ 3.15 < g x := by dsimp only [g]; rw [h1.1]; exact hx.imp (fun h => by linarith) (fun h => by linarith)
    refine ⟨(hg₃_out x h2).trans h1.1, ?_⟩
    rw [hY₂_eq_Y x (fun h => by rcases h2 with hl | hu <;> linarith [h.1, h.2])
      (fun h => by rcases h2 with hl | hu <;> linarith [h.1, h.2])]
    exact h1.2
  have hKg₃ : ∀ a b s : ℝ, -(1 / 2 : ℝ) < a → b < 11 / 2 →
      IsCompact {x : CappedInterior U | a ≤ g₃ x ∧ g₃ x ≤ b ∧ r x ≤ s} :=
    w2_swarm_05j_radial_slabs_of_ends_5d T hg₃_sm.continuous fun x hx => (hg₃_ends x hx).1
  have hg₃_charts : ∀ x, IsCriticalPt 5 g₃ x →
      ((g₃ x = 2 ∨ g₃ x = 2.54) ∧ W2SwarmEscapeGerm5D g₃ Y₂ x 2) ∨
      (g₃ x = 3 ∧ W2SwarmEscapeGerm5D g₃ Y₂ x 3) := by
    intro x hx
    have hxc : IsCriticalPt 5 g x := (hg₃_crit x).mp hx
    have hY₂_ev : Y₂.toFun =ᶠ[𝓝 x] Y.toFun := by
      have ho : IsOpen {z : CappedInterior U | g z < 2.48 ∨ (2.52 < g z ∧ g z < 2.70) ∨ 2.90 < g z} :=
        (isOpen_lt F4.hg.continuous continuous_const).union
          (((isOpen_lt continuous_const F4.hg.continuous).inter (isOpen_lt F4.hg.continuous continuous_const)).union
            (isOpen_lt continuous_const F4.hg.continuous))
      have hmem : g x < 2.48 ∨ (2.52 < g x ∧ g x < 2.70) ∨ 2.90 < g x := by
        dsimp only [g]
        rcases F4.hcharts x hxc with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases h with h | h <;> rw [h]
        · left; norm_num
        · right; left; norm_num
        · right; right; norm_num
        · left; norm_num
      exact Filter.eventually_of_mem (ho.mem_nhds hmem) fun z hz =>
        hY₂_eq_Y z (fun h => by rcases hz with h1 | ⟨h1, h2⟩ | h1 <;> linarith [h.1, h.2])
          (fun h => by rcases hz with h1 | ⟨h1, h2⟩ | h1 <;> linarith [h.1, h.2])
    rcases F4.hcharts x hxc with ⟨h, hgm⟩ | ⟨h, hgm⟩
    · have hne : ∀ i : I₃_surv, x ≠ i.1 := fun i heq => by
        rw [heq] at h; rcases h with h | h <;> linarith [i.2.2]
      have hev := hg₃_evother x hxc hne
      left
      exact ⟨by rw [hev.eq_of_nhds]; exact h, w2_swarm_escape_germ_congr_5d hgm hev hY₂_ev⟩
    · rcases h with h3 | h246
      · have hne : ∀ i : I₃_surv, x ≠ i.1 := fun i heq => by rw [heq] at h3; linarith [i.2.2]
        have hev := hg₃_evother x hxc hne
        right
        exact ⟨by rw [hev.eq_of_nhds]; exact h3, w2_swarm_escape_germ_congr_5d hgm hev hY₂_ev⟩
      · let i : I₃_surv := ⟨x, hxc, h246⟩
        right
        exact ⟨hg₃_p i, w2_swarm_escape_germ_shift_5d hgm (hg₃_evp i) hY₂_ev⟩
  -- =====================================================================================
  -- STAGE D: Reflect `(5 - g₃, Y₂.neg)`, separate `I₂_surv` (at 2.46) from `I₂_old` (at 3),
  -- and shift ALL `I₂_surv` UP to reflected height `3` (= original height `2`)!
  -- =====================================================================================
  let g₃r : CappedInterior U → ℝ := fun x => 5 - g₃ x
  let Y₂r : SmoothVectorField 5 (CappedInterior U) := Y₂.neg
  have hg₃r_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g₃r := contMDiff_const.sub hg₃_sm
  have hg₃r_morse : IsMorse 5 g₃r := (w2_swarm_escape_reflect_crit_and_morse_5d hg₃_sm 5).2 hg₃_morse
  have hY₂r_nn : ∀ x, 0 ≤ Y₂r.lieDeriv g₃r x := fun x => by
    rw [w2_swarm_escape_reflect_lieDeriv_5d hg₃_sm]; exact hg₃_nn x
  have hY₂r_pos : ∀ x, 0 < Y₂r.lieDeriv g₃r x ↔ ¬ IsCriticalPt 5 g₃r x := fun x => by
    rw [w2_swarm_escape_reflect_lieDeriv_5d hg₃_sm, (w2_swarm_escape_reflect_crit_and_morse_5d hg₃_sm 5).1]
    exact hg₃_pos x
  have hY₂r_spread := w2_swarm_escape_neg_spread_5d hY₂_spread
  have hKg₃r : ∀ a b s : ℝ, -(1 / 2 : ℝ) < a → b < 11 / 2 →
      IsCompact {x : CappedInterior U | a ≤ g₃r x ∧ g₃r x ≤ b ∧ r x ≤ s} := fun a b s ha hb => by
    convert hKg₃ (5 - b) (5 - a) s (by linarith) (by linarith) using 1
    ext x; simp only [Set.mem_ofPred_eq, g₃r]; constructor <;> intro h <;> exact ⟨by linarith, by linarith, h.2.2⟩
  have hg₃r_bounds : ∀ x, -(1 / 2 : ℝ) ≤ g₃r x ∧ g₃r x ≤ 11 / 2 := fun x =>
    ⟨by dsimp [g₃r]; linarith [(hg₃_bounds x).2], by dsimp [g₃r]; linarith [(hg₃_bounds x).1]⟩
  have hg₃r_charts : ∀ x, IsCriticalPt 5 g₃r x →
      ((g₃r x = 3 ∨ g₃r x = 2.46) ∧ W2SwarmEscapeGerm5D g₃r Y₂r x 3) ∨
      (g₃r x = 2 ∧ W2SwarmEscapeGerm5D g₃r Y₂r x 2) := fun x hx => by
    have hxc : IsCriticalPt 5 g₃ x := ((w2_swarm_escape_reflect_crit_and_morse_5d hg₃_sm 5).1 x).mp hx
    rcases hg₃_charts x hxc with ⟨h, hgm⟩ | ⟨h, hgm⟩
    · left
      exact ⟨h.imp (fun h2 => by dsimp [g₃r]; linarith) (fun h254 => by dsimp [g₃r]; linarith),
        w2_swarm_escape_germ_reverse_2_to_3_5d 5 hgm⟩
    · right
      exact ⟨by dsimp [g₃r]; linarith, w2_swarm_escape_germ_reverse_3_to_2_5d 5 hgm⟩
  let J_surv := {x : CappedInterior U // IsCriticalPt 5 g₃r x ∧ g₃r x = 2.46}
  let J_old  := {x : CappedInterior U // IsCriticalPt 5 g₃r x ∧ g₃r x = 3}
  have hfin_r : ∀ (c : ℝ) (s : ℝ), {i : {x : CappedInterior U // IsCriticalPt 5 g₃r x ∧ g₃r x = c} | r i.1 ≤ s}.Finite :=
    fun c s => (hfin_crit s).preimage (Subtype.val_injective.injOn) |>.subset fun i hi =>
      ⟨(hg₃_crit i.1).mp (((w2_swarm_escape_reflect_crit_and_morse_5d hg₃_sm 5).1 i.1).mp i.2.1), hi⟩
  have hJs_germ : ∀ i : J_surv, W2SwarmEscapeGerm5D g₃r Y₂r i.1 3 := fun i => by
    rcases hg₃r_charts i.1 i.2.1 with ⟨_, hgm⟩ | ⟨h2, _⟩
    · exact hgm
    · linarith [i.2.2]
  have hJo_germ : ∀ j : J_old, W2SwarmEscapeGerm5D g₃r Y₂r j.1 3 := fun j => by
    rcases hg₃r_charts j.1 j.2.1 with ⟨_, hgm⟩ | ⟨h2, _⟩
    · exact hgm
    · linarith [j.2.2]
  have hJs_chart : ∀ i : J_surv, ∃ (φ : OpenPartialHomeomorph (CappedInterior U) Euc5) (r_m r_lo : ℝ),
      φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U) ∧
      i.1 ∈ φ.source ∧ φ i.1 = 0 ∧ 0 < r_m ∧ Metric.closedBall (0 : Euc5) r_m ⊆ φ.target ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) r_m, g₃r (φ.symm z) = 2.46 + morseQuad 3 5 z) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) r_m, chartVec φ Y₂r.toFun z = morseGrad2 3 z) ∧
      0 < r_lo ∧ 2 * r_lo < r_m ∧ r_lo ^ 2 < 0.005 ∧ r_m ^ 2 ≤ 0.01 ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) r_lo, |r (φ.symm z) - r i.1| ≤ 1) := by
    intro i
    obtain ⟨φ, r_m, hφ_ma, hsrc, h0, hrm_pos, hcb, hφ_F, hφ_X⟩ := hJs_germ i
    have h0t : (0 : Euc5) ∈ φ.target := hcb (Metric.mem_closedBall_self hrm_pos.le)
    have hsymm0 : φ.symm 0 = i.1 := by rw [← h0, φ.left_inv hsrc]
    have hcont : ContinuousAt (fun z => r (φ.symm z)) 0 :=
      hr_cont.continuousAt.comp (φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds h0t))
    obtain ⟨ρ_r, hρr_pos, hρr_ball⟩ := Metric.mem_nhds_iff.mp
      (hcont.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))))
    let r_m' : ℝ := min r_m 0.1
    have hrm'_pos : 0 < r_m' := lt_min hrm_pos (by norm_num)
    have hrm'_le : r_m' ≤ r_m := min_le_left _ _
    have hrm'_sq : r_m' ^ 2 ≤ 0.01 := by have h1 : r_m' ≤ 0.1 := min_le_right _ _; nlinarith
    let r_lo : ℝ := min (r_m' / 4) (min 0.05 (ρ_r / 2))
    have hrlo_pos : 0 < r_lo := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
    have hrlo_rm : r_lo ≤ r_m' / 4 := min_le_left _ _
    have hrlo_05 : r_lo ≤ 0.05 := (min_le_right _ _).trans (min_le_left _ _)
    have hrlo_ρ : r_lo < ρ_r := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hρr_pos)
    refine ⟨φ, r_m', r_lo, hφ_ma, hsrc, h0, hrm'_pos, (Metric.closedBall_subset_closedBall hrm'_le).trans hcb,
      fun z hz => by rw [← i.2.2]; exact hφ_F z (Metric.closedBall_subset_closedBall hrm'_le hz),
      fun z hz => hφ_X z (Metric.closedBall_subset_closedBall hrm'_le hz),
      hrlo_pos, by linarith, by nlinarith, hrm'_sq, fun z hz => ?_⟩
    have hdist : dist (r (φ.symm z)) (r (φ.symm 0)) < 1 := hρr_ball (Metric.closedBall_subset_ball hrlo_ρ hz)
    rw [Real.dist_eq, hsymm0] at hdist; exact hdist.le
  choose φD r_mD r_loD hφD_ma hφD_src hφD_0 hrmD_pos hcbD hφD_F hφD_X hrloD_pos hrloD_lt hrloD_sq
    hrmD_sq hrloD_rad using hJs_chart
  let S_ascD : J_surv → Euc 2 → CappedInterior U := fun i w => (φD i).symm (w2EmbedAsc3 w)
  have hSD_sm : ∀ i, ∃ U_s : Set (Euc 2), IsOpen U_s ∧ Metric.sphere (0 : Euc 2) (r_loD i) ⊆ U_s ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc5)) ∞ (S_ascD i) U_s := fun i => by
    refine ⟨Metric.ball (0 : Euc 2) (r_mD i), Metric.isOpen_ball, fun w hw => ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right, hw]; linarith [hrloD_lt i, hrloD_pos i]
    · exact (contMDiffOn_symm_of_mem_maximalAtlas (hφD_ma i)).comp contDiff_w2EmbedAsc3.contMDiff.contMDiffOn
        fun w hw => hcbD i (Metric.ball_subset_closedBall (by
          rw [Metric.mem_ball, dist_zero_right, norm_w2EmbedAsc3]
          simpa [Metric.mem_ball, dist_zero_right] using hw))
  have hSD_fin : ∀ s : ℝ, {i : J_surv | ∃ w ∈ Metric.sphere (0 : Euc 2) (r_loD i), r (S_ascD i w) ≤ s}.Finite := fun s =>
    (hfin_r 2.46 (s + 1)).subset fun i ⟨w, hw, hrw⟩ => by
      have hcb_w : w2EmbedAsc3 w ∈ Metric.closedBall (0 : Euc5) (r_loD i) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_w2EmbedAsc3]
        rw [Metric.mem_sphere, dist_zero_right] at hw; exact hw.le
      have hrad := hrloD_rad i _ hcb_w
      change r i.1 ≤ s + 1; linarith [(abs_le.mp hrad).1]
  have hSD_g : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_loD i), g₃r (S_ascD i w) = 2.46 + (r_loD i) ^ 2 := by
    intro i w hw
    have hwn : ‖w‖ = r_loD i := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hcb_w : w2EmbedAsc3 w ∈ Metric.closedBall (0 : Euc5) (r_mD i) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_w2EmbedAsc3, hwn]; linarith [hrloD_lt i, hrloD_pos i]
    dsimp only [S_ascD]; rw [hφD_F i _ hcb_w, morseQuad_3_w2EmbedAsc3, hwn]
  have hSD_esc_260 : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_loD i),
      ∃ y : CappedInterior U, g₃r y = 2.60 ∧
        W2SwarmTransit5D Y₂r {z | (2.46 : ℝ) ≤ g₃r z ∧ g₃r z ≤ 2.60 ∧ ¬ IsCriticalPt 5 g₃r z} (S_ascD i w) y := by
    intro i w hw
    have hgw := hSD_g i w hw
    exact w2_swarm_05j_regular_hit_transit_5d hg₃r_sm hY₂r_nn hY₂r_pos hL₂_nn hY₂r_spread
      (a_lo := 2.46) (b_hi := 2.60) (x₀ := S_ascD i w)
      (by linarith [sq_pos_of_pos (hrloD_pos i)]) (by linarith [hrloD_sq i])
      (hKg₃r 2.46 2.60 _ (by norm_num) (by norm_num))
      fun x h1 h2 _ hc => by
        rcases hg₃r_charts x hc with ⟨h, _⟩ | ⟨h, _⟩
        · rcases h with h | h <;> linarith [sq_pos_of_pos (hrloD_pos i)]
        · linarith [sq_pos_of_pos (hrloD_pos i)]
  have hex_mid_D : ∃ x₀ : CappedInterior U, g₃r x₀ = (2.60 + 2.90) / 2 := by
    obtain ⟨x₀, hx₀⟩ := w2_swarm_05j_exists_level_pt_5d T hg₃_sm.continuous (fun x hx => (hg₃_ends x hx).1)
      (c := 5 - (2.60 + 2.90) / 2) (by norm_num) (by norm_num)
    exact ⟨x₀, by dsimp [g₃r]; linarith⟩
  -- Stage D1: Separate `J_surv` (at reflected 2.46) from `J_old` (at reflected 3) on `(2.55, 2.60, 2.90, 2.95)`!
  obtain ⟨Y₃r, L₃, hL₃_nn, hY₃r_lie, hY₃r_out, hY₃r_spread, hSD_esc_315⟩ :=
    w2_swarm_05j_sep_escape_past_level_5d hg₃r_sm hr_cont hg₃r_bounds
      (F_min := -(1 / 2)) (F_max := 11 / 2)
      (a_slab := 2.46) (a_lo := 2.55) (c₁ := 2.60) (c₂ := 2.90) (b_hi := 2.95) (c_hi := 3) (b_slab := 3.15)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hY₂r_nn hY₂r_pos hL₂_nn hY₂r_spread
      (fun s => hKg₃r 2.46 3.15 s (by norm_num) (by norm_num))
      (fun x h1 h2 hc => by
        rcases hg₃r_charts x hc with ⟨h, _⟩ | ⟨h, _⟩
        · rcases h with h | h <;> linarith
        · linarith)
      hex_mid_D (k_hi := 3) (Or.inr rfl) (Subtype.val : J_old → CappedInterior U)
      (fun x h1 h2 hc => by
        rcases hg₃r_charts x hc with ⟨h, _⟩ | ⟨h, _⟩
        · rcases h with h3 | h246
          · exact ⟨⟨x, hc, h3⟩, rfl⟩
          · linarith
        · linarith)
      (fun j => j.2.2) hJo_germ (hfin_r 3) hrloD_pos hSD_sm hSD_fin hSD_esc_260
  have hY₃r_nn : ∀ x, 0 ≤ Y₃r.lieDeriv g₃r x := fun x => by rw [hY₃r_lie]; exact hY₂r_nn x
  have hY₃r_pos : ∀ x, 0 < Y₃r.lieDeriv g₃r x ↔ ¬ IsCriticalPt 5 g₃r x := fun x => by rw [hY₃r_lie]; exact hY₂r_pos x
  have hφD_Y₃r : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_mD i), chartVec (φD i) Y₃r.toFun z = morseGrad2 3 z := by
    intro i z hz
    have hgz : g₃r ((φD i).symm z) ≤ 2.47 := by
      rw [hφD_F i z hz, w2MorseQuad_eq_pos_sub_neg]
      have hpos_le : w2MorsePosSq 3 z ≤ ‖z‖ ^ 2 := by linarith [w2NormSq_eq_neg_add_pos 3 z, w2MorseNegSq_nonneg 3 z]
      have hzn : ‖z‖ ≤ r_mD i := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hsq : ‖z‖ ^ 2 ≤ (r_mD i) ^ 2 := by nlinarith [norm_nonneg z, hrmD_pos i]
      linarith [w2MorseNegSq_nonneg 3 z, hrmD_sq i]
    unfold chartVec
    rw [hY₃r_out _ (fun h => by linarith [h.1])]
    exact hφD_X i z hz
  -- Stage D2: Shift ALL `J_surv` UP from `2.46` to exact reflected height `3` (= original height `2`)!
  obtain ⟨g₄r, hg₄r_sm, hg₄r_morse, hg₄r_out, hg₄r_bd, hg₄r_p, hg₄r_evp, hg₄r_crit, hg₄r_evother,
    hg₄r_nn, hg₄r_pos⟩ :=
    w2_swarm_05j_equi_up_shift_5d hg₃r_sm hg₃r_morse hr_cont hY₃r_nn hY₃r_pos hL₃_nn hY₃r_spread
      (a_lo := 2.40) (c_src := 2.46) (c_tgt := 3) (b_tube := 3.10) (b_ext := 3.15)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun s => hKg₃r 2.40 3.15 s (by norm_num) (by norm_num))
      (Subtype.val : J_surv → CappedInterior U) Subtype.val_injective (fun i => i.2.1) (fun i => i.2.2)
      (hfin_r 2.46) φD r_mD r_loD hφD_ma hφD_src hφD_0 hrmD_pos hcbD hφD_F hφD_Y₃r
      hrloD_pos hrloD_lt (fun i => by linarith [hrloD_sq i]) (fun i => by linarith [hrloD_sq i]) hSD_esc_315
  -- Reflect back to original coordinates: `g_fin := 5 - g₄r`, `Y_fin := Y₃r.neg`!
  let g_fin : CappedInterior U → ℝ := fun x => 5 - g₄r x
  let Y_fin : SmoothVectorField 5 (CappedInterior U) := Y₃r.neg
  have hgfin_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g_fin := contMDiff_const.sub hg₄r_sm
  have hgfin_morse : IsMorse 5 g_fin := (w2_swarm_escape_reflect_crit_and_morse_5d hg₄r_sm 5).2 hg₄r_morse
  have hgfin_bounds : ∀ x, -(1 / 2 : ℝ) < g_fin x ∧ g_fin x < 11 / 2 := fun x => by
    have hlo : -(1 / 2 : ℝ) < g₃r x := by dsimp [g₃r]; linarith [(hg₃_bounds x).2]
    have hhi : g₃r x < 11 / 2 := by dsimp [g₃r]; linarith [(hg₃_bounds x).1]
    have h1 := hg₄r_bd x
    dsimp [g_fin]
    exact ⟨by linarith [h1.2, max_lt hhi (by norm_num : (3.15 : ℝ) < 11 / 2)],
           by linarith [h1.1, lt_min hlo (by norm_num : -(1 / 2 : ℝ) < 2.40)]⟩
  have hYfin_nn : ∀ x, 0 ≤ Y_fin.lieDeriv g_fin x := fun x => by
    rw [w2_swarm_escape_reflect_lieDeriv_5d hg₄r_sm]; exact hg₄r_nn x
  have hYfin_pos : ∀ x, 0 < Y_fin.lieDeriv g_fin x ↔ ¬ IsCriticalPt 5 g_fin x := fun x => by
    rw [w2_swarm_escape_reflect_lieDeriv_5d hg₄r_sm, (w2_swarm_escape_reflect_crit_and_morse_5d hg₄r_sm 5).1]
    exact hg₄r_pos x
  have hYfin_ends : ∀ x, T.F_self x.1 ≤ 0.45 ∨ 4.55 ≤ T.F_self x.1 →
      g_fin x = T.F_self x.1 ∧ Y_fin.toFun x = T.X_self.toFun x := by
    intro x hx
    have h1 := hg₃_ends x hx
    have hg₃r_out_x : g₃r x < 2.40 ∨ 3.15 < g₃r x := by
      dsimp [g₃r]; rw [h1.1]; exact hx.symm.imp (fun h => by linarith) (fun h => by linarith)
    constructor
    · dsimp [g_fin]; rw [hg₄r_out x hg₃r_out_x]; dsimp [g₃r]; rw [h1.1]; ring
    · change (-1 : ℝ) • Y₃r.toFun x = T.X_self.toFun x
      rw [hY₃r_out x fun h => by rcases hg₃r_out_x with hl | hu <;> linarith [h.1, h.2]]
      change (-1 : ℝ) • ((-1 : ℝ) • Y₂.toFun x) = T.X_self.toFun x
      rw [smul_smul]; norm_num; exact h1.2
  have hExact : ∀ p : CappedInterior U, IsCriticalPt 5 g_fin p →
      (g_fin p = 2 ∧ W2SwarmAdaptedGerm5D g_fin Y_fin p 2) ∨
      (g_fin p = 3 ∧ W2SwarmAdaptedGerm5D g_fin Y_fin p 3) := by
    intro p hp
    have hpr : IsCriticalPt 5 g₄r p := ((w2_swarm_escape_reflect_crit_and_morse_5d hg₄r_sm 5).1 p).mp hp
    have hp3r : IsCriticalPt 5 g₃r p := (hg₄r_crit p).mp hpr
    have hY₃r_ev : Y₃r.toFun =ᶠ[𝓝 p] Y₂r.toFun := by
      have ho : IsOpen {z : CappedInterior U | g₃r z < 2.60 ∨ 2.90 < g₃r z} :=
        (isOpen_lt hg₃r_sm.continuous continuous_const).union (isOpen_lt continuous_const hg₃r_sm.continuous)
      have hmem : g₃r p < 2.60 ∨ 2.90 < g₃r p := by
        rcases hg₃r_charts p hp3r with ⟨h, _⟩ | ⟨h, _⟩
        · rcases h with h3 | h246
          · right; linarith
          · left; linarith
        · left; linarith
      exact Filter.eventually_of_mem (ho.mem_nhds hmem) fun z hz =>
        hY₃r_out z fun h => by rcases hz with hl | hu <;> linarith [h.1, h.2]
    rcases hg₃r_charts p hp3r with ⟨h, hgm⟩ | ⟨h2, hgm⟩
    · rcases h with h3 | h246
      · have hne : ∀ i : J_surv, p ≠ i.1 := fun i heq => by rw [heq] at h3; linarith [i.2.2]
        have hev := hg₄r_evother p hp3r hne
        left
        refine ⟨by dsimp [g_fin]; rw [hev.eq_of_nhds, h3]; norm_num, ?_⟩
        exact w2_swarm_escape_germ_reverse_3_to_2_5d 5 (w2_swarm_escape_germ_congr_5d hgm hev hY₃r_ev)
      · let i : J_surv := ⟨p, hp3r, h246⟩
        left
        refine ⟨by dsimp [g_fin]; rw [hg₄r_p i]; norm_num, ?_⟩
        exact w2_swarm_escape_germ_reverse_3_to_2_5d 5 (w2_swarm_escape_germ_shift_5d hgm (hg₄r_evp i) hY₃r_ev)
    · have hne : ∀ i : J_surv, p ≠ i.1 := fun i heq => by rw [heq] at h2; linarith [i.2.2]
      have hev := hg₄r_evother p hp3r hne
      right
      refine ⟨by dsimp [g_fin]; rw [hev.eq_of_nhds, h2]; norm_num, ?_⟩
      exact w2_swarm_escape_germ_reverse_2_to_3_5d 5 (w2_swarm_escape_germ_congr_5d hgm hev hY₃r_ev)
  let B : W2SwarmUnleveledSurvivors5D T :=
    ⟨g_fin, Y_fin, L₃, hL₃_nn, hgfin_sm, hgfin_morse, hgfin_bounds, hYfin_nn, hYfin_pos,
      w2_swarm_escape_neg_spread_5d hY₃r_spread, hYfin_ends,
      fun x hx => (hExact x hx).imp (fun h => ⟨Or.inl h.1, h.2⟩) (fun h => ⟨Or.inl h.1, h.2⟩)⟩
  exact ⟨B, hExact⟩

end FourLevelToLeveled

#print axioms w2_swarm_05j_level_four_level_5d

end Poincare4DModern.Outer
