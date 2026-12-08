import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_03A_Pass2AGuardAndBox4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_33_ConvexGuardExact4D

/-!
# Frontier #3 `Sub2.4` Trimmed/Narrow-Shell Track — Module 04B: Limit Radial Box & Compactness Shrinking
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_04B_BoxAndGuardPrep4D`)

Identifies the limit Clifford radial box `sub24CliffordRadBox cliffR0 0 (1 / 256) {sub24TrimDirE}`
with `cdx24P2QuarterModel '' cdx24P2ConvexQuarterGuard`, and proves compactness shrinking
(`sub24Trim_exists_radBox_avoid_closed`) placing `K_0` inside `interior (B_box)` while keeping
`B_out` disjoint from any closed set `Z` disjoint from `K_0`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section ModelBoxHelpers

def sub24TrimDirE : Euc4 := WithLp.toLp 2 ![(1 : ℝ), 0, 1, 0]

abbrev sub24TrimRadBox (η : ℝ) : Set Euc4 :=
  sub24CliffordRadBox (cliffR0 + η) (-η) (1 / 256 + η) (Metric.closedBall sub24TrimDirE η)

abbrev sub24TrimRadBoxOut (η : ℝ) : Set Euc4 :=
  sub24CliffordRadBoxOut η (-η) (1 / 256 + η) (Metric.closedBall sub24TrimDirE η)

/-- Exact identification of the limit Clifford radial box with `cdx24P2ConvexQuarterGuard`. -/
lemma sub24Trim_K0_model_eq_quarterGuard :
    sub24CliffordRadBox cliffR0 0 (1 / 256) {sub24TrimDirE} =
      cdx24P2QuarterModel '' cdx24P2ConvexQuarterGuard := by
  ext z; constructor
  · intro hz
    have hz_rho : cliffRhoSq z ≤ cliffR0 ^ 2 := hz.1
    have hz_lo : 0 ≤ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ := hz.2.1
    have hz_hi : ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ 1 / 256 := hz.2.2.1
    have hz_dir : cliffDirPair z = sub24TrimDirE := Set.mem_singleton_iff.mp hz.2.2.2
    obtain ⟨hb1, hb2⟩ := sub24_cliffRhoSq_coord_bounds cliffR0_pos.le hz_rho
    have hFpos : 0 < ‖euc4FstCLM z‖ := by linarith [(abs_le.mp hb1).1, cliffR0_lt_16]
    have hSpos : 0 < ‖euc4SndCLM z‖ := by linarith [(abs_le.mp hb2).1, cliffR0_lt_16]
    have h0 : ‖euc4FstCLM z‖⁻¹ * z 0 = 1 := by
      simpa [cliffDirPair, sub24TrimDirE, euc2ProdToEuc4, euc4FstCLM, euc4ToEuc2Prod, mkEuc2] using
        congrArg (fun w : Euc4 => w 0) hz_dir
    have h1 : ‖euc4FstCLM z‖⁻¹ * z 1 = 0 := by
      simpa [cliffDirPair, sub24TrimDirE, euc2ProdToEuc4, euc4FstCLM, euc4ToEuc2Prod, mkEuc2] using
        congrArg (fun w : Euc4 => w 1) hz_dir
    have h2 : ‖euc4SndCLM z‖⁻¹ * z 2 = 1 := by
      simpa [cliffDirPair, sub24TrimDirE, euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod, mkEuc2] using
        congrArg (fun w : Euc4 => w 2) hz_dir
    have h3 : ‖euc4SndCLM z‖⁻¹ * z 3 = 0 := by
      simpa [cliffDirPair, sub24TrimDirE, euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod, mkEuc2] using
        congrArg (fun w : Euc4 => w 3) hz_dir
    have hz0 : z 0 = ‖euc4FstCLM z‖ := by
      have := congrArg (‖euc4FstCLM z‖ * ·) h0
      rw [← mul_assoc, mul_inv_cancel₀ hFpos.ne', one_mul, mul_one] at this; exact this
    have hz1 : z 1 = 0 := (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hFpos.ne')
    have hz2 : z 2 = ‖euc4SndCLM z‖ := by
      have := congrArg (‖euc4SndCLM z‖ * ·) h2
      rw [← mul_assoc, mul_inv_cancel₀ hSpos.ne', one_mul, mul_one] at this; exact this
    have hz3 : z 3 = 0 := (mul_eq_zero.mp h3).resolve_left (inv_ne_zero hSpos.ne')
    let u : Euc 2 := WithLp.toLp 2 ![20 * (‖euc4FstCLM z‖ - 1), 20 * (‖euc4SndCLM z‖ - 1)]
    refine ⟨u, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [euc2_norm_sq_expand]; simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [cliffRhoSq, cliffR0_sq] at hz_rho; nlinarith
    · simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    · simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    · ext i; fin_cases i
      · simp [cdx24P2QuarterModel, u, hz0]
      · simp [cdx24P2QuarterModel, hz1]
      · simp [cdx24P2QuarterModel, u, hz2]
      · simp [cdx24P2QuarterModel, hz3]
  · rintro ⟨u, hu, rfl⟩
    have hu2 : ‖u‖ < 2 := by nlinarith [hu.1, norm_nonneg u]
    obtain ⟨hF, hS⟩ := cdx24P2_quarterModel_norms hu2
    have hsq : u 0 ^ 2 + u 1 ^ 2 ≤ (25 / 128 : ℝ) := by
      have h := hu.1; rwa [euc2_norm_sq_expand] at h
    have hu0 : |u 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt hu2
    have hu1 : |u 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt hu2
    have hFpos : 0 < 1 + (1 / 20 : ℝ) * u 0 := by linarith [(abs_le.mp hu0.le).1]
    have hSpos : 0 < 1 + (1 / 20 : ℝ) * u 1 := by linarith [(abs_le.mp hu1.le).1]
    refine ⟨?_, ?_, ?_, Set.mem_singleton_iff.mpr ?_⟩
    · rw [cliffRhoSq, hF, hS, cliffR0_sq]; nlinarith
    · rw [hF, hS]; linarith [hu.2.1]
    · rw [hF, hS]; linarith [hu.2.2]
    · ext i; fin_cases i
      · change ‖euc4FstCLM (cdx24P2QuarterModel u)‖⁻¹ * (1 + (1 / 20 : ℝ) * u 0) = 1
        rw [hF]; exact inv_mul_cancel₀ hFpos.ne'
      · simp [cliffDirPair, sub24TrimDirE, euc2ProdToEuc4, euc4FstCLM, euc4ToEuc2Prod, mkEuc2, cdx24P2QuarterModel]
      · change ‖euc4SndCLM (cdx24P2QuarterModel u)‖⁻¹ * (1 + (1 / 20 : ℝ) * u 1) = 1
        rw [hS]; exact inv_mul_cancel₀ hSpos.ne'
      · simp [cliffDirPair, sub24TrimDirE, euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod, mkEuc2, cdx24P2QuarterModel]

/-- Compactness shrinking: if `C.scaledEmbed '' K0_model` avoids closed `Z`, there exists `η_box > 0`
making `C.scaledEmbed '' sub24TrimRadBoxOut η_box` disjoint from `Z` while placing
`C.scaledEmbed '' K0_model` strictly inside `interior (C.scaledEmbed '' sub24TrimRadBox η_box)`. -/
lemma sub24Trim_exists_radBox_avoid_closed
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR4 : 4 * C.scale < C.radius)
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hK0_disj : Disjoint (C.scaledEmbed '' sub24CliffordRadBox cliffR0 0 (1 / 256) {sub24TrimDirE}) Z) :
    ∃ η_box : ℝ, 0 < η_box ∧ cliffR0 + 2 * η_box ≤ 1 / 16 ∧
      Disjoint (C.scaledEmbed '' sub24TrimRadBoxOut η_box) Z ∧
      C.scaledEmbed '' sub24CliffordRadBox cliffR0 0 (1 / 256) {sub24TrimDirE} ⊆
        interior (C.scaledEmbed '' sub24TrimRadBox η_box) := by
  let c0 : ℝ := (1 / 16 - cliffR0) / 4
  have hc0 : 0 < c0 := by dsimp only [c0]; linarith [cliffR0_lt_16]
  let η : ℕ → ℝ := fun n => c0 / ((n : ℝ) + 1)
  have hη_pos : ∀ n, 0 < η n := fun n => div_pos hc0 (by positivity)
  have hη_le : ∀ n, η n ≤ c0 := fun n =>
    div_le_self hc0.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hη_anti : Antitone η := fun m n hmn =>
    div_le_div_of_nonneg_left hc0.le (by positivity) (by gcongr)
  have hη_16 : ∀ n, cliffR0 + 2 * η n ≤ 1 / 16 := fun n => by
    have := hη_le n; dsimp only [c0] at this; linarith [cliffR0_lt_16]
  have hlam_le3 : ∀ n, (cliffR0 + 2 * η n) / cliffR0 ≤ 3 := fun n => by
    rw [div_le_iff₀ cliffR0_pos]
    have hsq : (1 / 16 : ℝ) ^ 2 < (3 * cliffR0) ^ 2 := by rw [mul_pow, cliffR0_sq]; norm_num
    have h3 : (1 / 16 : ℝ) < 3 * cliffR0 := by nlinarith [cliffR0_pos]
    linarith [hη_16 n]
  have hrmax_le4 : ∀ n, (cliffR0 + 2 * η n) / cliffR0 * (cliffR0 + η n) ≤ 1 / 4 := fun n => by
    have h1 : cliffR0 + η n ≤ 1 / 16 := by linarith [hη_16 n, hη_pos n]
    nlinarith [hlam_le3 n, cliffR0_pos, hη_pos n]
  let F : ℕ → Set Euc4 := fun n => sub24TrimRadBoxOut (η n)
  have hF_cpt : ∀ n, IsCompact (F n) := fun n =>
    isCompact_sub24CliffordRadBox (by positivity [cliffR0_pos, hη_pos n]) (hrmax_le4 n)
      Metric.isClosed_closedBall
  have hF_sub4 : ∀ n, F n ⊆ Metric.ball (0 : Euc4) 4 := fun n _ hz =>
    Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (sub24_cliffordRadBox_subset_ball2 (by positivity [cliffR0_pos, hη_pos n]) (hrmax_le4 n) hz)
  have hF_anti : Antitone F := fun m n hmn z hz => by
    have hηmn : η n ≤ η m := hη_anti hmn
    have hlam_le : (cliffR0 + 2 * η n) / cliffR0 ≤ (cliffR0 + 2 * η m) / cliffR0 :=
      div_le_div_of_nonneg_right (by linarith) cliffR0_pos.le
    have hlam_n_pos : 0 < (cliffR0 + 2 * η n) / cliffR0 := div_pos (by linarith [cliffR0_pos, hη_pos n]) cliffR0_pos
    have hlam_m_pos : 0 < (cliffR0 + 2 * η m) / cliffR0 := div_pos (by linarith [cliffR0_pos, hη_pos m]) cliffR0_pos
    refine ⟨hz.1.trans ?_, ?_, ?_, Metric.closedBall_subset_closedBall hηmn hz.2.2.2⟩
    · have hprod : (cliffR0 + 2 * η n) / cliffR0 * (cliffR0 + η n) ≤
          (cliffR0 + 2 * η m) / cliffR0 * (cliffR0 + η m) :=
        mul_le_mul hlam_le (by linarith) (by positivity [cliffR0_pos, hη_pos n]) hlam_m_pos.le
      nlinarith [mul_nonneg hlam_n_pos.le (by positivity [cliffR0_pos, hη_pos n] : 0 ≤ cliffR0 + η n)]
    · have h1 : (cliffR0 + 2 * η m) / cliffR0 * (-(η m)) ≤ (cliffR0 + 2 * η n) / cliffR0 * (-(η n)) := by
        nlinarith [hlam_le, hηmn, hlam_n_pos, hlam_m_pos, hη_pos n, hη_pos m]
      exact h1.trans hz.2.1
    · have h2 : (cliffR0 + 2 * η n) / cliffR0 * (1 / 256 + η n) ≤
          (cliffR0 + 2 * η m) / cliffR0 * (1 / 256 + η m) :=
        mul_le_mul hlam_le (by linarith) (by linarith [hη_pos n]) hlam_m_pos.le
      exact hz.2.2.1.trans h2
  let U4 : Set Euc4 := Metric.ball (0 : Euc4) 4 ∩ C.scaledEmbed ⁻¹' Zᶜ
  have hU4_open : IsOpen U4 :=
    ((C.scaledEmbed_continuousOn hR4.le).mono Metric.ball_subset_closedBall).isOpen_inter_preimage
      Metric.isOpen_ball hZ_cl.isOpen_compl
  have hexN : ∃ N : ℕ, F N ⊆ U4 := by
    by_contra hnot; push Not at hnot
    have hne : ∀ n, (F n ∩ U4ᶜ).Nonempty := fun n => by
      obtain ⟨z, hzF, hzU⟩ := Set.not_subset.mp (hnot n); exact ⟨z, hzF, hzU⟩
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => F n ∩ U4ᶜ) (fun n => Set.inter_subset_inter_left _ (hF_anti (Nat.le_succ n)))
      hne (hF_cpt 0 |>.inter_right hU4_open.isClosed_compl)
      (fun n => (hF_cpt n).isClosed.inter hU4_open.isClosed_compl)
    have hzF : ∀ n, z ∈ F n := fun n => (Set.mem_iInter.mp hz n).1
    have hzNotU : z ∉ U4 := (Set.mem_iInter.mp hz 0).2
    have hη_t : Tendsto η atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => c0 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat c0).comp (tendsto_add_atTop_nat 1)
      simpa only [η, Nat.cast_add, Nat.cast_one] using h1
    have hlam_t : Tendsto (fun n => (cliffR0 + 2 * η n) / cliffR0) atTop (𝓝 1) := by
      have h : Tendsto (fun n => (cliffR0 + 2 * η n) / cliffR0) atTop (𝓝 ((cliffR0 + 2 * 0) / cliffR0)) :=
        ((tendsto_const_nhds (x := cliffR0)).add ((tendsto_const_nhds (x := (2 : ℝ))).mul hη_t)).div_const cliffR0
      simpa [div_self cliffR0_pos.ne'] using h
    have hrho_le : cliffRhoSq z ≤ cliffR0 ^ 2 := by
      have hlim : Tendsto (fun n => ((cliffR0 + 2 * η n) / cliffR0 * (cliffR0 + η n)) ^ 2) atTop (𝓝 (cliffR0 ^ 2)) := by
        have h := (hlam_t.mul ((tendsto_const_nhds (x := cliffR0)).add hη_t)).pow 2
        simpa using h
      exact ge_of_tendsto hlim (Eventually.of_forall fun n => (hzF n).1)
    have hlo_ge : (0 : ℝ) ≤ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ := by
      have hlim : Tendsto (fun n => (cliffR0 + 2 * η n) / cliffR0 * (-(η n))) atTop (𝓝 0) := by
        simpa using hlam_t.mul hη_t.neg
      exact le_of_tendsto hlim (Eventually.of_forall fun n => (hzF n).2.1)
    have hhi_le : ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ 1 / 256 := by
      have hlim : Tendsto (fun n => (cliffR0 + 2 * η n) / cliffR0 * (1 / 256 + η n)) atTop (𝓝 (1 / 256)) := by
        simpa using hlam_t.mul ((tendsto_const_nhds (x := (1 / 256 : ℝ))).add hη_t)
      exact ge_of_tendsto hlim (Eventually.of_forall fun n => (hzF n).2.2.1)
    have hdir_eq : cliffDirPair z = sub24TrimDirE := by
      have hd0 : dist (cliffDirPair z) sub24TrimDirE ≤ 0 :=
        ge_of_tendsto hη_t (Eventually.of_forall fun n => Metric.mem_closedBall.mp (hzF n).2.2.2)
      exact dist_le_zero.mp hd0
    have hzK0 : z ∈ sub24CliffordRadBox cliffR0 0 (1 / 256) {sub24TrimDirE} :=
      ⟨hrho_le, hlo_ge, hhi_le, Set.mem_singleton_iff.mpr hdir_eq⟩
    exact hzNotU ⟨hF_sub4 0 (hzF 0), fun hZ => Set.disjoint_left.mp hK0_disj ⟨z, hzK0, rfl⟩ hZ⟩
  obtain ⟨N, hFN⟩ := hexN
  let η_box := η N
  have hη0 : 0 < η_box := hη_pos N
  have hη16 : cliffR0 + 2 * η_box ≤ 1 / 16 := hη_16 N
  refine ⟨η_box, hη0, hη16, Set.disjoint_left.mpr (by rintro _ ⟨z, hz, rfl⟩ hZ; exact (hFN hz).2 hZ), ?_⟩
  let V_open : Set Euc4 :=
    {z : Euc4 | cliffRhoSq z < (cliffR0 + η_box) ^ 2} ∩
    {z : Euc4 | -η_box < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ∧ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < 1 / 256 + η_box} ∩
    cliffDirPair ⁻¹' Metric.ball sub24TrimDirE η_box
  have hV_nz : ∀ z ∈ {z : Euc4 | cliffRhoSq z < (cliffR0 + η_box) ^ 2}, euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0 := by
    intro z hz
    obtain ⟨h1, h2⟩ := sub24_cliffRhoSq_coord_bounds (by linarith [cliffR0_pos]) hz.le
    exact ⟨norm_pos_iff.mp (by linarith [(abs_le.mp h1).1]), norm_pos_iff.mp (by linarith [(abs_le.mp h2).1])⟩
  have hV_open : IsOpen V_open := by
    have h1 : IsOpen ({z : Euc4 | cliffRhoSq z < (cliffR0 + η_box) ^ 2} ∩
        cliffDirPair ⁻¹' Metric.ball sub24TrimDirE η_box) :=
      (continuousOn_cliffDirPair.mono hV_nz).isOpen_inter_preimage
        (isOpen_lt continuous_cliffRhoSq continuous_const) Metric.isOpen_ball
    have h2 : IsOpen {z : Euc4 | -η_box < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ∧
        ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < 1 / 256 + η_box} :=
      (isOpen_lt continuous_const (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm)).inter
        (isOpen_lt (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm) continuous_const)
    have hEq : V_open = ({z : Euc4 | cliffRhoSq z < (cliffR0 + η_box) ^ 2} ∩
        cliffDirPair ⁻¹' Metric.ball sub24TrimDirE η_box) ∩
        {z : Euc4 | -η_box < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ∧
          ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < 1 / 256 + η_box} := by ext z; simp [V_open]; tauto
    rw [hEq]; exact h1.inter h2
  have hV_sub_box : V_open ⊆ sub24TrimRadBox η_box := fun _ hz =>
    ⟨hz.1.1.le, hz.1.2.1.le, hz.1.2.2.le, Metric.ball_subset_closedBall hz.2⟩
  have hV_sub4 : V_open ⊆ Metric.ball (0 : Euc4) 4 := fun _ hz =>
    Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (sub24_cliffordRadBox_subset_ball2 (by linarith [cliffR0_pos]) (by linarith) (hV_sub_box hz))
  have hK0_V : sub24CliffordRadBox cliffR0 0 (1 / 256) {sub24TrimDirE} ⊆ V_open := fun z hz => by
    refine ⟨⟨lt_of_le_of_lt hz.1 (by nlinarith [cliffR0_pos, hη0]),
      by linarith [hz.2.1], by linarith [hz.2.2.1]⟩, ?_⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff.mp hz.2.2.2]; exact Metric.mem_ball_self hη0
  exact (Set.image_mono hK0_V).trans
    (interior_maximal (Set.image_mono hV_sub_box) (isOpen_scaledEmbed_image hR4 hV_open hV_sub4))

end ModelBoxHelpers

#print axioms sub24Trim_K0_model_eq_quarterGuard
#print axioms sub24Trim_exists_radBox_avoid_closed

end Poincare4DModern.Core
