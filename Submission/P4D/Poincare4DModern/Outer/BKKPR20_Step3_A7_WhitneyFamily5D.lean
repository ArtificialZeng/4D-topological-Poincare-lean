import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_CollarSystem5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_WhitneyDiscInCompl5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A7 Module 4b: Inductive Pairwise-Transverse Whitney Disc Family in `M_mid \ S`

Given a `DualCollarSystem_A7` on `(F, G)` (where `F = A₀.belt`, `G = T'` parallel pushoffs of
`A₀.att`) and the locally finite embedded family `T = A₀.att` (`⋃ j, range (T j).core ⊆ Obs_avoid`),
constructs by strong recursion on countable `CS.χ` a family of shrunk collar radii `ρ_c' m ≤ CS.ρ_c m`
and interior-disjoint framed Whitney discs `W m : FramedWhitneyDiscOnCollar4D r δ_W ∅ (ρ_c' m) (CS.Φ_col m)`
satisfying:
1. `Disjoint ((W m).wCore '' parabLensInt2D) (⋃ i, Set.range (F i).core)` (100% exact).
2. Every `W m` meets every `T j` ONLY transversely at finitely many interior points `p ∈ parabLensInt2D`.
3. `{p ∈ parabLens2D | p 1 < 1 - p 0 ^ 2 ∧ (W m).wCore p ∈ ⋃ j', Set.range (G j').core}` is finite.
4. Distinct `W m₁, W m₂` (`m₁ ≠ m₂`) meet ONLY transversely at finitely many interior points,
   disjoint from `⋃ j, Set.range (T j).core` and disjoint from `dp(W m₁) ∪ dp(W m₂)`.
5. Uniform `r`-diameter `≤ C_W` on `(W m).Ψ_W '' thickening (W m).r_W parabLens4D` and
   `LocallyFinite (fun m => (W m).Ψ_W '' thickening (W m).r_W parabLens4D)`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContinuousMap ContDiff Manifold BigOperators RealInnerProductSpace Classical

/-! ## Part 1 — Smooth Covers of Whitney Cores, Whitney Boundaries, and Annular Spheres -/

section SmoothCovers

private lemma euc2_core_to_euc4_cd_A7 :
    ContDiff ℝ ∞ (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) := by
  have hpi : ContDiff ℝ ∞ (fun p : Euc 2 => fun k : Fin 4 => (![(0 : ℝ), p 0, p 1, 0] : Fin 4 → ℝ) k) := by
    rw [contDiff_pi]; intro k; fin_cases k
    · exact contDiff_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · exact contDiff_const
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

/-- Cover `parabLens2D` by finitely many global `C^∞` maps `s k : Euc 2 → M` agreeing on
`closedBall 0 1` with `w ↦ W.wCore (c k + rad k • w)`. -/
lemma exists_smooth_cover_whitney_core_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col) :
    ∃ (N : ℕ) (c : Fin N → Euc 2) (rad : Fin N → ℝ) (s : Fin N → Euc 2 → M),
      (∀ k, 0 < rad k) ∧
      (∀ k, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (s k)) ∧
      (∀ k, ∀ w ∈ Metric.closedBall (0 : Euc 2) 1, s k w = W.wCore (c k + rad k • w)) ∧
      parabLens2D ⊆ ⋃ k : Fin N, Metric.ball (c k) (rad k) := by
  classical
  let U2 : Set (Euc 2) := (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) ⁻¹'
    Metric.thickening W.r_W parabLens4D
  have hU2_open : IsOpen U2 := Metric.isOpen_thickening.preimage euc2_core_to_euc4_cd_A7.continuous
  have hK_sub : ∀ p ∈ parabLens2D, p ∈ U2 := fun p hp =>
    Metric.self_subset_thickening W.hrW_pos parabLens4D ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩
  have hpt : ∀ p ∈ parabLens2D, ∃ rad > 0, Metric.ball p (2 * rad) ⊆ U2 := fun p hp => by
    obtain ⟨δ, hδ0, hδsub⟩ := Metric.isOpen_iff.mp hU2_open p (hK_sub p hp)
    exact ⟨δ / 2, half_pos hδ0, by simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hδsub⟩
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := isCompact_parabLens2D.elim_finite_subcover_image
    (c := fun p : Euc 2 => if h : p ∈ parabLens2D then Metric.ball p (hpt p h).choose else ∅)
    (fun p hp => by rw [dite_eq_left hp]; exact Metric.isOpen_ball)
    (fun p hp => mem_iUnion₂.mpr ⟨p, hp, by rw [dite_eq_left hp]; exact Metric.mem_ball_self (hpt p hp).choose_spec.1⟩)
  let tf : Finset (Euc 2) := ht_fin.toFinset
  let N := tf.card
  let e : Fin N ≃ tf := (Fintype.equivFinOfCardEq (Fintype.card_coe tf)).symm
  let c : Fin N → Euc 2 := fun k => (e k).1
  have hc_K : ∀ k : Fin N, c k ∈ parabLens2D := fun k => ht_sub (ht_fin.mem_toFinset.mp (e k).2)
  let rad : Fin N → ℝ := fun k => (hpt (c k) (hc_K k)).choose
  have hrad_pos : ∀ k, 0 < rad k := fun k => (hpt (c k) (hc_K k)).choose_spec.1
  have hrad_sub : ∀ k, Metric.ball (c k) (2 * rad k) ⊆ U2 := fun k => (hpt (c k) (hc_K k)).choose_spec.2
  let s : Fin N → Euc 2 → M := fun k w => W.wCore (c k + rad k • smoothClamp2DUnit w)
  refine ⟨N, c, rad, s, hrad_pos, fun k => ?_, fun k w hw => ?_, ?_⟩
  · have haff : ContDiff ℝ ∞ (fun w : Euc 2 => c k + rad k • smoothClamp2DUnit w) :=
      contDiff_const.add (smoothClamp2DUnit_contDiff.const_smul (rad k))
    have h4 : ContDiff ℝ ∞ (fun w : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ),
        (c k + rad k • smoothClamp2DUnit w) 0, (c k + rad k • smoothClamp2DUnit w) 1, 0] : Euc4)) :=
      euc2_core_to_euc4_cd_A7.comp haff
    refine W.contMDiffOn_Ψ.comp_contMDiff h4.contMDiff fun w => hrad_sub k ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hrad_pos k)]
    have hlt := smoothClamp2DUnit_norm_lt_two w
    nlinarith [hrad_pos k]
  · dsimp only [s]; rw [smoothClamp2DUnit_eq_self (mem_closedBall_zero_iff.mp hw)]
  · intro p hp
    rcases mem_iUnion₂.mp (ht_cov hp) with ⟨q, hqt, hpq⟩
    rw [dite_eq_left (ht_sub hqt)] at hpq
    exact mem_iUnion.mpr ⟨e.symm ⟨q, ht_fin.mem_toFinset.mpr hqt⟩, by simpa [c, rad] using hpq⟩

/-- Transfer `IsManifoldTransverseAt 4` from an affine rescaled cover patch `w ↦ W.wCore (c + rad • w)`
at `w ∈ ball 0 1` to `W.wCore` at `p = c + rad • w`. -/
lemma isManifoldTransverseAt_whitney_of_patch_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    {f : Euc 2 → M} {p_f c : Euc 2} {rad : ℝ} (hrad : 0 < rad)
    {s : Euc 2 → M} (hs_eq : ∀ w ∈ Metric.closedBall (0 : Euc 2) 1, s w = W.wCore (c + rad • w))
    {q : Euc 2} (hq_L : q ∈ parabLens2D) (hq_ball : q ∈ Metric.ball c rad)
    (htr : IsManifoldTransverseAt 4 f s p_f (rad⁻¹ • (q - c))) :
    IsManifoldTransverseAt 4 f W.wCore p_f q := by
  intro hEq
  let w : Euc 2 := rad⁻¹ • (q - c)
  have hw_lt1 : ‖w‖ < 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrad, inv_mul_lt_iff₀ hrad, mul_one]
    simpa [Metric.mem_ball, dist_eq_norm] using hq_ball
  have hcw : c + rad • w = q := by
    dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hrad.ne', one_smul, add_sub_cancel]
  have hEq_s : f p_f = s w := by rw [hs_eq w (mem_closedBall_zero_iff.mpr hw_lt1.le), hcw]; exact hEq
  have hspan := htr hEq_s
  let e := chartAt Euc4 (f p_f)
  have hev : (e ∘ s) =ᶠ[𝓝 w] ((e ∘ W.wCore) ∘ fun z : Euc 2 => c + rad • z) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw_lt1)] with z hz
    dsimp only [Function.comp_apply]
    rw [hs_eq z (mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hz).le)]
  have hW_diff : DifferentiableAt ℝ (e ∘ W.wCore) q := by
    have hz_th : (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) ∈ Metric.thickening W.r_W parabLens4D :=
      Metric.self_subset_thickening W.hrW_pos parabLens4D ⟨rfl, rfl, hq_L.1, hq_L.2.1, hq_L.2.2⟩
    have hsm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore q :=
      (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds hz_th)).comp q
        euc2_core_to_euc4_cd_A7.contMDiff.contMDiffAt
    have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (W.wCore q) := by
      rw [← hEq]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    exact (contMDiffAt_iff_contDiffAt.mp (hc.comp q hsm)).differentiableAt (by simp)
  have haff_fd : HasFDerivAt (fun z : Euc 2 => c + rad • z) (rad • ContinuousLinearMap.id ℝ (Euc 2)) w :=
    ((hasFDerivAt_id (𝕜 := ℝ) w).const_smul rad).const_add c
  have hW_fd : HasFDerivAt (e ∘ W.wCore) (fderiv ℝ (e ∘ W.wCore) q) (c + rad • w) := by
    rw [hcw]; exact hW_diff.hasFDerivAt
  have hrng : LinearMap.range (fderiv ℝ (e ∘ s) w).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ W.wCore) q).toLinearMap := by
    rw [hev.fderiv_eq, (hW_fd.comp w haff_fd).fderiv]
    ext y; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨rad • v, rfl⟩
    · rintro ⟨v, rfl⟩; exact ⟨rad⁻¹ • v, by rw [smul_smul, mul_inv_cancel₀ hrad.ne', one_smul]⟩
  change LinearMap.range (fderiv ℝ (e ∘ f) p_f).toLinearMap ⊔ LinearMap.range (fderiv ℝ (e ∘ W.wCore) q).toLinearMap = ⊤
  rw [← hrng]; exact hspan

/-- Cover `Φ_col '' parabLensBdry4D` by finitely many global `C^∞` 1D curves `curve : Fin C → Euc 1 → M`
evaluated on compact `K_c = {t : Euc 1 | t 0 ∈ Icc (-1) 1}` whose images on `K_c` lie inside
`Φ_col '' parabLensBdry4D`. -/
lemma exists_smooth_curves_whitney_bdry_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4) {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D)) :
    ∃ (C : ℕ) (K_c : Fin C → Set (Euc 1)) (curve : Fin C → Euc 1 → M),
      (∀ c, IsCompact (K_c c)) ∧
      (∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c)) ∧
      Φ_col '' parabLensBdry4D = ⋃ c : Fin C, curve c '' K_c c := by
  let N : ℕ := Nat.ceil (8 / ρ_c) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let rad : ℝ := 1 / (N : ℝ)
  have hrad_pos : 0 < rad := div_pos one_pos hN_pos
  have hrad_lt : rad < ρ_c / 8 := by
    have h1 : 8 / ρ_c < (N : ℝ) := by
      dsimp only [N]; push_cast; linarith [Nat.le_ceil (8 / ρ_c)]
    have h2 : (8 / ρ_c) * rad < (N : ℝ) * rad := mul_lt_mul_of_pos_right h1 hrad_pos
    have hNrad : (N : ℝ) * rad = 1 := mul_one_div_cancel hN_pos.ne'
    rw [hNrad] at h2
    have h3 := mul_lt_mul_of_pos_right h2 (show 0 < ρ_c / 8 by positivity)
    have h4 : (8 / ρ_c) * rad * (ρ_c / 8) = rad := by field_simp [hρc0.ne']
    linarith [h3, h4]
  let a : Fin N → ℝ := fun k => -1 + (2 * (k.1 : ℝ) + 1) / (N : ℝ)
  let clamp1 : Euc 1 → ℝ := fun t => (smoothClamp2DUnit (WithLp.toLp 2 ![t 0, (0 : ℝ)])) 0
  have hclamp1_cd : ContDiff ℝ ∞ clamp1 := by
    have h1 : ContDiff ℝ ∞ (fun t : Euc 1 => (WithLp.toLp 2 ![t 0, (0 : ℝ)] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
        · exact contDiff_const)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (smoothClamp2DUnit_contDiff.comp h1)
  have hclamp1_lt2 : ∀ t : Euc 1, |clamp1 t| < 2 := fun t => by
    have h1 : |clamp1 t| ≤ ‖smoothClamp2DUnit (WithLp.toLp 2 ![t 0, (0 : ℝ)])‖ := by
      simpa [Real.norm_eq_abs, clamp1] using PiLp.norm_apply_le (smoothClamp2DUnit (WithLp.toLp 2 ![t 0, (0 : ℝ)])) (0 : Fin 2)
    exact h1.trans_lt (smoothClamp2DUnit_norm_lt_two _)
  have hclamp1_id : ∀ t : Euc 1, |t 0| ≤ 1 → clamp1 t = t 0 := fun t ht => by
    have hn : ‖(WithLp.toLp 2 ![t 0, (0 : ℝ)] : Euc 2)‖ ≤ 1 := by
      have hsq : ‖(WithLp.toLp 2 ![t 0, (0 : ℝ)] : Euc 2)‖ ^ 2 = t 0 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h1 : t 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (t 0)]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![t 0, (0 : ℝ)] : Euc 2)]
    dsimp only [clamp1]
    rw [smoothClamp2DUnit_eq_self hn]; rfl
  let seg : Fin N → Euc 1 → ℝ := fun k t => a k + rad * clamp1 t
  have hseg_cd (k : Fin N) : ContDiff ℝ ∞ (seg k) := contDiff_const.add (contDiff_const.mul hclamp1_cd)
  have hseg_abs_lt (k : Fin N) (t : Euc 1) : |seg k t| < 1 + rad := by
    have ha_abs : |a k| ≤ 1 - rad := by
      dsimp only [a, rad]
      have hk1 : (k.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.2
      have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor
      · have h1 : 1 / (N : ℝ) ≤ (2 * (k.1 : ℝ) + 1) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hN_pos.le
        linarith
      · have h2 : (2 * (k.1 : ℝ) + 1) / (N : ℝ) ≤ 2 - 1 / (N : ℝ) := by
          rw [show (2 : ℝ) - 1 / (N : ℝ) = (2 * (N : ℝ) - 1) / (N : ℝ) by field_simp [hN_pos.ne']]
          exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
        linarith
    have h1 : |rad * clamp1 t| < 2 * rad := by
      rw [abs_mul, abs_of_pos hrad_pos]; linarith [mul_lt_mul_of_pos_left (hclamp1_lt2 t) hrad_pos]
    exact (abs_add_le (a k) (rad * clamp1 t)).trans_lt (by linarith)
  have hth_F (s : ℝ) (hs : |s| < 1 + rad) : parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)]) ∈ Metric.thickening ρ_c parabLensBdry4D := by
    let s₀ : ℝ := max (-1) (min 1 s)
    have hs₀ : |s₀| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hdiff : |s - s₀| ≤ rad := by
      rcases le_total s (-1) with h1 | h1
      · have : s₀ = -1 := by dsimp [s₀]; rw [min_eq_right (by linarith), max_eq_left h1]
        rw [this]; rw [abs_le]; constructor <;> linarith [(abs_lt.mp hs).1]
      · rcases le_total 1 s with h2 | h2
        · have : s₀ = 1 := by dsimp [s₀]; rw [min_eq_left h2, max_eq_right (by norm_num)]
          rw [this]; rw [abs_le]; constructor <;> linarith [(abs_lt.mp hs).2]
        · have : s₀ = s := by dsimp [s₀]; rw [min_eq_right h2, max_eq_right h1]
          rw [this, sub_self, abs_zero]; exact hrad_pos.le
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), s₀, s₀ ^ 2 - 1, 0], ⟨rfl, rfl, hs₀, Or.inl rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)]) - WithLp.toLp 2 ![(0 : ℝ), s₀, s₀ ^ 2 - 1, 0]‖ ^ 2 =
        (s - s₀) ^ 2 + (s ^ 2 - s₀ ^ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [parabSheetF, Real.norm_eq_abs, sq_abs]
    have hsum : |s + s₀| ≤ 3 := (abs_add_le s s₀).trans (by linarith [hs, hs₀, hrad_lt, hρc1])
    have hsqd : |s ^ 2 - s₀ ^ 2| ≤ 3 * rad := by
      rw [show s ^ 2 - s₀ ^ 2 = (s + s₀) * (s - s₀) by ring, abs_mul]
      exact mul_le_mul hsum hdiff (abs_nonneg _) (by norm_num)
    have h1 : (s - s₀) ^ 2 ≤ rad ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (s - s₀), hdiff, hrad_pos]
    have h2 : (s ^ 2 - s₀ ^ 2) ^ 2 ≤ (3 * rad) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (s ^ 2 - s₀ ^ 2), hsqd, hrad_pos]
    have h3 : (s - s₀) ^ 2 + (s ^ 2 - s₀ ^ 2) ^ 2 < ρ_c ^ 2 := by nlinarith [h1, h2, hrad_lt, hrad_pos, hρc0]
    nlinarith [hsq, h3, norm_nonneg (parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)]) - WithLp.toLp 2 ![(0 : ℝ), s₀, s₀ ^ 2 - 1, 0]), hρc0]
  have hth_G (s : ℝ) (hs : |s| < 1 + rad) : parabSheetG (WithLp.toLp 2 ![(0 : ℝ), s]) ∈ Metric.thickening ρ_c parabLensBdry4D := by
    let s₀ : ℝ := max (-1) (min 1 s)
    have hs₀ : |s₀| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hdiff : |s - s₀| ≤ rad := by
      rcases le_total s (-1) with h1 | h1
      · have : s₀ = -1 := by dsimp [s₀]; rw [min_eq_right (by linarith), max_eq_left h1]
        rw [this]; rw [abs_le]; constructor <;> linarith [(abs_lt.mp hs).1]
      · rcases le_total 1 s with h2 | h2
        · have : s₀ = 1 := by dsimp [s₀]; rw [min_eq_left h2, max_eq_right (by norm_num)]
          rw [this]; rw [abs_le]; constructor <;> linarith [(abs_lt.mp hs).2]
        · have : s₀ = s := by dsimp [s₀]; rw [min_eq_right h2, max_eq_right h1]
          rw [this, sub_self, abs_zero]; exact hrad_pos.le
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), s₀, 1 - s₀ ^ 2, 0], ⟨rfl, rfl, hs₀, Or.inr rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖parabSheetG (WithLp.toLp 2 ![(0 : ℝ), s]) - WithLp.toLp 2 ![(0 : ℝ), s₀, 1 - s₀ ^ 2, 0]‖ ^ 2 =
        (s - s₀) ^ 2 + (s ^ 2 - s₀ ^ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [PiLp.sub_apply, parabSheetG, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_self,
        Real.norm_eq_abs, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, add_zero, sq_abs]
      ring
    have hsum : |s + s₀| ≤ 3 := (abs_add_le s s₀).trans (by linarith [hs, hs₀, hrad_lt, hρc1])
    have hsqd : |s ^ 2 - s₀ ^ 2| ≤ 3 * rad := by
      rw [show s ^ 2 - s₀ ^ 2 = (s + s₀) * (s - s₀) by ring, abs_mul]
      exact mul_le_mul hsum hdiff (abs_nonneg _) (by norm_num)
    have h1 : (s - s₀) ^ 2 ≤ rad ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (s - s₀), hdiff, hrad_pos]
    have h2 : (s ^ 2 - s₀ ^ 2) ^ 2 ≤ (3 * rad) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (s ^ 2 - s₀ ^ 2), hsqd, hrad_pos]
    have h3 : (s - s₀) ^ 2 + (s ^ 2 - s₀ ^ 2) ^ 2 < ρ_c ^ 2 := by nlinarith [h1, h2, hrad_lt, hrad_pos, hρc0]
    nlinarith [hsq, h3, norm_nonneg (parabSheetG (WithLp.toLp 2 ![(0 : ℝ), s]) - WithLp.toLp 2 ![(0 : ℝ), s₀, 1 - s₀ ^ 2, 0]), hρc0]
  let K0 : Set (Euc 1) := Metric.closedBall (0 : Euc 1) 1
  have hK0_cpt : IsCompact K0 := isCompact_closedBall _ _
  have hK0_iff : ∀ t : Euc 1, t ∈ K0 ↔ |t 0| ≤ 1 := fun t => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖t‖ = |t 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [h1]
  let curve : Fin (2 * N) → Euc 1 → M := fun c t =>
    if h : c.1 < N then Φ_col (parabSheetF (WithLp.toLp 2 ![seg ⟨c.1, h⟩ t, (0 : ℝ)]))
    else Φ_col (parabSheetG (WithLp.toLp 2 ![(0 : ℝ), seg ⟨c.1 - N, by omega⟩ t]))
  refine ⟨2 * N, fun _ => K0, curve, fun _ => hK0_cpt, fun c => ?_, ?_⟩
  · dsimp only [curve]; split_ifs with h
    · have h4 : ContDiff ℝ ∞ (fun t : Euc 1 => parabSheetF (WithLp.toLp 2 ![seg ⟨c.1, h⟩ t, (0 : ℝ)])) :=
        parabSheetF_contDiff.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
          fin_cases i; exact hseg_cd _; exact contDiff_const))
      exact hΦ_sm.comp_contMDiff h4.contMDiff fun t => hth_F _ (hseg_abs_lt _ t)
    · have h4 : ContDiff ℝ ∞ (fun t : Euc 1 => parabSheetG (WithLp.toLp 2 ![(0 : ℝ), seg ⟨c.1 - N, by omega⟩ t])) :=
        parabSheetG_contDiff.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
          fin_cases i; exact contDiff_const; exact hseg_cd _))
      exact hΦ_sm.comp_contMDiff h4.contMDiff fun t => hth_G _ (hseg_abs_lt _ t)
  · ext w; constructor
    · rintro ⟨z, ⟨hz0, hz3, hz1, hz2⟩, rfl⟩
      have hs_Icc : z 1 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hz1
      -- Find `k : Fin N` with `z 1 ∈ [a k - rad, a k + rad]`!
      let idxNat : ℕ := min (N - 1) ⌊(z 1 + 1) * (N : ℝ) / 2⌋₊
      have hidx_lt : idxNat < N := lt_of_le_of_lt (min_le_left _ _) (by omega)
      let k : Fin N := ⟨idxNat, hidx_lt⟩
      have hs_in : |z 1 - a k| ≤ rad := by
        have hu_nn : 0 ≤ (z 1 + 1) * (N : ℝ) / 2 := by nlinarith [hs_Icc.1, hN_pos]
        have hu_le : (z 1 + 1) * (N : ℝ) / 2 ≤ (N : ℝ) := by nlinarith [hs_Icc.2, hN_pos]
        have hfl_le : (k.1 : ℝ) ≤ (z 1 + 1) * (N : ℝ) / 2 := by
          dsimp only [k, idxNat]
          rcases le_total (N - 1) ⌊(z 1 + 1) * (N : ℝ) / 2⌋₊ with hle | hle
          · rw [min_eq_left hle]
            exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hu_nn)
          · rw [min_eq_right hle]; exact Nat.floor_le hu_nn
        have hfl_ge : (z 1 + 1) * (N : ℝ) / 2 ≤ (k.1 : ℝ) + 1 := by
          dsimp only [k, idxNat]
          rcases le_total (N - 1) ⌊(z 1 + 1) * (N : ℝ) / 2⌋₊ with hle | hle
          · rw [min_eq_left hle]
            have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
            linarith
          · rw [min_eq_right hle]; exact (Nat.lt_floor_add_one _).le
        have hmul : (z 1 - a k) * (N : ℝ) = 2 * ((z 1 + 1) * (N : ℝ) / 2) - (2 * (k.1 : ℝ) + 1) := by
          dsimp only [a]; field_simp [hN_pos.ne']; ring
        have habs : |(z 1 - a k) * (N : ℝ)| ≤ 1 := by
          rw [hmul, abs_le]; constructor <;> linarith
        rw [abs_mul, abs_of_pos hN_pos] at habs
        dsimp only [rad]; rwa [le_div_iff₀ hN_pos]
      let t : Euc 1 := WithLp.toLp 2 ![(z 1 - a k) / rad]
      have ht_K0 : t ∈ K0 := (hK0_iff t).mpr (by
        change |(z 1 - a k) / rad| ≤ 1
        rw [abs_div, abs_of_pos hrad_pos, div_le_one hrad_pos]; exact hs_in)
      have hseg_t : seg k t = z 1 := by
        dsimp only [seg]; rw [hclamp1_id t ((hK0_iff t).mp ht_K0)]
        change a k + rad * ((z 1 - a k) / rad) = z 1
        rw [mul_div_cancel₀ _ hrad_pos.ne']; ring
      rcases hz2 with hbot | htop
      · refine mem_iUnion.mpr ⟨⟨k.1, by omega⟩, t, ht_K0, ?_⟩
        dsimp only [curve]; rw [dite_eq_left k.2, hseg_t]
        congr 1; ext i; fin_cases i <;> simp [parabSheetF, hz0, hz3, hbot]
      · refine mem_iUnion.mpr ⟨⟨N + k.1, by have := k.2; omega⟩, t, ht_K0, ?_⟩
        dsimp only [curve]; rw [dite_eq_right (by omega : ¬ (N + k.1 < N))]
        have hsub : (⟨N + k.1 - N, by rw [Nat.add_sub_cancel_left]; exact k.2⟩ : Fin N) = k :=
          Fin.ext (Nat.add_sub_cancel_left N k.1)
        rw [hsub, hseg_t]
        congr 1; ext i; fin_cases i <;> simp [parabSheetG, hz0, hz3, htop]
    · rintro hw
      rcases mem_iUnion.mp hw with ⟨c, t, htK, rfl⟩
      have ht1 : |t 0| ≤ 1 := (hK0_iff t).mp htK
      have hseg_abs : ∀ k : Fin N, |seg k t| ≤ 1 := fun k => by
        dsimp only [seg]; rw [hclamp1_id t ht1]
        have hk1 : (k.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.2
        have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
        have htI := abs_le.mp ht1
        dsimp only [a, rad]
        rw [abs_le]; constructor
        · have : (2 * (k.1 : ℝ) + 1) / (N : ℝ) + 1 / (N : ℝ) * t 0 ≥ 0 := by
            rw [show (2 * (k.1 : ℝ) + 1) / (N : ℝ) + 1 / (N : ℝ) * t 0 = (2 * (k.1 : ℝ) + 1 + t 0) / (N : ℝ) by ring]
            exact div_nonneg (by linarith) hN_pos.le
          linarith
        · have : (2 * (k.1 : ℝ) + 1) / (N : ℝ) + 1 / (N : ℝ) * t 0 ≤ 2 := by
            rw [show (2 * (k.1 : ℝ) + 1) / (N : ℝ) + 1 / (N : ℝ) * t 0 = (2 * (k.1 : ℝ) + 1 + t 0) / (N : ℝ) by ring,
              div_le_iff₀ hN_pos]
            linarith
          linarith
      dsimp only [curve]; split_ifs with h
      · exact ⟨_, ⟨rfl, rfl, hseg_abs ⟨c.1, h⟩, Or.inl rfl⟩, rfl⟩
      · exact ⟨_, ⟨rfl, rfl, hseg_abs ⟨c.1 - N, by omega⟩, Or.inr rfl⟩, rfl⟩

/-- Two-hemisphere global smooth cover of an `AnnularCInfFramedSphere`. -/
def annularSphereTwoHemi_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (S : AnnularCInfFramedSphere M ∅) (b : Bool) (u : Euc 2) : M :=
  if b then S.extMap (sphereS2HemispherePlus u, (0 : Euc 2))
  else S.extMap (sphereS2HemisphereMinusOriented u, (0 : Euc 2))

lemma annularSphereTwoHemi_A7_contMDiff
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (S : AnnularCInfFramedSphere M ∅) (b : Bool) :
    ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (annularSphereTwoHemi_A7 S b) := by
  cases b
  · have hminus_sm : ContDiff ℝ ∞ sphereS2HemisphereMinusOriented := by
      unfold sphereS2HemisphereMinusOriented
      refine contDiff_sphereS2HemisphereMinus.comp ?_
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
    exact S.contMDiffOn_extMap.comp_contMDiff
      (hminus_sm.prodMk (contDiff_const (c := (0 : Euc 2)))).contMDiff fun u =>
        mem_annularSphereDomain_of_sphere ⟨_, sphereS2HemisphereMinus_mem_sphere _⟩ 0
  · exact S.contMDiffOn_extMap.comp_contMDiff
      (contDiff_sphereS2HemispherePlus.prodMk (contDiff_const (c := (0 : Euc 2)))).contMDiff fun u =>
        mem_annularSphereDomain_of_sphere ⟨_, sphereS2HemispherePlus_mem_sphere u⟩ 0

lemma annularSphereTwoHemi_A7_eq_localCore
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (S : AnnularCInfFramedSphere M ∅) (θ : SphereS2) :
    sphereLocalCoord4D θ ∈ Metric.closedBall (0 : Euc 2) 1 ∧
    annularSphereTwoHemi_A7 S (decide (0 ≤ θ.1 2)) = annularSphereLocalCoreMap4D S θ := by
  have hsq : θ.1 0 ^ 2 + θ.1 1 ^ 2 + θ.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp θ.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  constructor
  · rw [mem_closedBall_zero_iff]
    by_cases hz : 0 ≤ θ.1 2
    · have hpos : 0 < 1 + θ.1 2 := by linarith
      have hn2 : ‖sphereLocalCoord4D θ‖ ^ 2 = (1 - θ.1 2) / (1 + θ.1 2) := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [sphereLocalCoord4D, hz, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        field_simp [hpos.ne']; nlinarith
      have hle1 : ‖sphereLocalCoord4D θ‖ ^ 2 ≤ 1 := by rw [hn2, div_le_one hpos]; linarith
      nlinarith [norm_nonneg (sphereLocalCoord4D θ)]
    · push Not at hz
      have hpos : 0 < 1 - θ.1 2 := by linarith
      have hn2 : ‖sphereLocalCoord4D θ‖ ^ 2 = (1 + θ.1 2) / (1 - θ.1 2) := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [sphereLocalCoord4D, not_le.mpr hz, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq]
        field_simp [hpos.ne']; nlinarith
      have hle1 : ‖sphereLocalCoord4D θ‖ ^ 2 ≤ 1 := by rw [hn2, div_le_one hpos]; linarith
      nlinarith [norm_nonneg (sphereLocalCoord4D θ)]
  · funext u
    by_cases hz : 0 ≤ θ.1 2
    · simp [annularSphereTwoHemi_A7, annularSphereLocalCoreMap4D, annularLocalCoreMap4D, sphereLocalParam4D, hz]
    · simp [annularSphereTwoHemi_A7, annularSphereLocalCoreMap4D, annularLocalCoreMap4D, sphereLocalParam4D, hz]

/-- On a `DualCollarSystem_A7`, shrink `ρ_c' ≤ CS.ρ_c m` so `CS.Φ_col m '' thickening ρ_c' parabLensBdry4D`
meets `Set.range (G (CS.pairY m)).core` ONLY on `CS.Φ_col m '' range parabSheetG` (hence its interior
`parabLensInt4D ∩ thickening ρ_c' parabLensBdry4D` is 100% disjoint from `Set.range (G (CS.pairY m)).core`)! -/
lemma exists_shrunk_collar_Gtop_exclusivity_A7
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {ι κ : Type} {perm : ι ≃ κ}
    {F : ι → AnnularCInfFramedSphere M ∅} {G : κ → AnnularCInfFramedSphere M ∅}
    {Obs_avoid : Set M} {r : M → HalfLine} {C_sph : ℝ}
    (CS : DualCollarSystem_A7 orient perm F G Obs_avoid r C_sph)
    (hG_inj : ∀ j, Function.Injective (G j).core)
    (hF_G_avoid_int : ∀ m (s : ℝ), -1 < s → s < 1 →
      CS.Φ_col m (parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)])) ∉ Set.range (G (CS.pairY m)).core)
    (m : CS.χ) :
    ∃ ρ_G > 0, ρ_G ≤ CS.ρ_c m ∧
      (∀ z ∈ Metric.thickening ρ_G parabLensBdry4D,
        CS.Φ_col m z ∈ Set.range (G (CS.pairY m)).core → ∃ q : Euc 2, z = parabSheetG q) ∧
      Disjoint (CS.Φ_col m '' (parabLensInt4D ∩ Metric.thickening ρ_G parabLensBdry4D))
        (Set.range (G (CS.pairY m)).core) := by
  classical
  let δ_G : ℝ := min (CS.ρ_c m / 4) (CS.r_patch m)
  have hδG_pos : 0 < δ_G := lt_min (by linarith [CS.hρc_pos m]) (CS.hrpatch m)
  let B_in : Set (Euc 2) := {q : Euc 2 | |q 0| < δ_G ∧ |q 1| < 1 + δ_G}
  have hBin_open : IsOpen B_in :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
  let Ψ_G : Euc 2 → SphereS2 := fun q =>
    ⟨sphereReflectTo (CS.p_G m) (sphereS2HemispherePlus (CS.φ_G m q)),
      sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩
  have hΨG_open : IsOpen (Ψ_G '' B_in) := by
    let invS : SphereS2 → Euc 2 := fun y => (CS.φ_G m).symm (sphereUPlusVec (sphereReflectTo (CS.p_G m) y.1))
    have hV_open : IsOpen {y : SphereS2 | -(1 : ℝ) < (sphereReflectTo (CS.p_G m) y.1) 2} :=
      isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((continuous_sphereReflectTo (CS.p_G m)).comp continuous_subtype_val))
    have hinv_cont : ContinuousOn invS {y : SphereS2 | -(1 : ℝ) < (sphereReflectTo (CS.p_G m) y.1) 2} :=
      (CS.hφG_inv_cd m).continuous.comp_continuousOn <|
        sphereUPlusVec_contDiffOn.continuousOn.comp
          ((continuous_sphereReflectTo (CS.p_G m)).comp continuous_subtype_val).continuousOn
          (fun y hy => by have hy' : -(1 : ℝ) < (sphereReflectTo (CS.p_G m) y.1) 2 := hy; change 1 + _ ≠ 0; linarith)
    have hEq_im : Ψ_G '' B_in = {y : SphereS2 | -(1 : ℝ) < (sphereReflectTo (CS.p_G m) y.1) 2} ∩ invS ⁻¹' B_in := by
      ext y; constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨?_, ?_⟩
        · change -(1 : ℝ) < (sphereReflectTo (CS.p_G m) (sphereReflectTo (CS.p_G m) (sphereS2HemispherePlus _))) 2
          rw [sphereReflectTo_involutive]; exact hemispherePlus_coord2_gt_neg_one _
        · change (CS.φ_G m).symm (sphereUPlusVec (sphereReflectTo (CS.p_G m) (sphereReflectTo (CS.p_G m) (sphereS2HemispherePlus _)))) ∈ B_in
          rw [sphereReflectTo_involutive, sphereUPlusVec_hemispherePlus, (CS.φ_G m).symm_apply_apply]; exact hq
      · rintro ⟨hyV, hyB⟩
        refine ⟨invS y, hyB, Subtype.ext ?_⟩
        let z : SphereS2 := ⟨sphereReflectTo (CS.p_G m) y.1, sphereReflectTo_mem_sphere _ y.2⟩
        have hz2 : -(1 : ℝ) < z.1 2 := hyV
        change sphereReflectTo (CS.p_G m) (sphereS2HemispherePlus ((CS.φ_G m) ((CS.φ_G m).symm (sphereUPlusVec z.1)))) = y.1
        rw [(CS.φ_G m).apply_symm_apply, sphereUPlusVec_eq_sphereUPlus z, sphereS2HemispherePlus_uPlus hz2,
          sphereReflectTo_involutive]
    rw [hEq_im]; exact hinv_cont.isOpen_inter_preimage hV_open hBin_open
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hKout_cpt : IsCompact ((G (CS.pairY m)).core '' (Ψ_G '' B_in)ᶜ) :=
    (hΨG_open.isClosed_compl.isCompact).image (G (CS.pairY m)).core.continuous
  have hbdry_sub : parabLensBdry4D ⊆ Metric.thickening (CS.ρ_c m) parabLensBdry4D ∩
      (CS.Φ_col m) ⁻¹' ((G (CS.pairY m)).core '' (Ψ_G '' B_in)ᶜ)ᶜ := by
    intro z hz
    refine ⟨Metric.self_subset_thickening (CS.hρc_pos m) _ hz, ?_⟩
    rintro ⟨y, hy_out, hyEq⟩
    rcases hz with ⟨hz0, hz3, hz1, hbot | htop⟩
    · by_cases h1 : |z 1| = 1
      · have hz20 : z 2 = 0 := by rw [← sq_abs (z 1), h1] at hbot; norm_num at hbot; exact hbot
        have hGmatch := CS.hΦ_G_match m 0 (z 1) (by linarith [hδG_pos]) (by rw [abs_zero]; exact hδG_pos)
        have hzeq : z = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), z 1]) := by
          ext i; fin_cases i
          · exact hz0
          · rfl
          · change z 2 = 1 - z 1 ^ 2; rw [hz20, ← sq_abs (z 1), h1]; norm_num
          · exact hz3
        rw [hzeq, ← hGmatch] at hyEq
        have hy_eq := hG_inj (CS.pairY m) hyEq
        apply hy_out; rw [hy_eq]
        exact ⟨WithLp.toLp 2 ![(0 : ℝ), z 1], ⟨by change |(0 : ℝ)| < δ_G; rw [abs_zero]; exact hδG_pos, by change |z 1| < 1 + δ_G; linarith⟩, rfl⟩
      · have hlt : |z 1| < 1 := lt_of_le_of_ne hz1 h1
        have hzeq : z = parabSheetF (WithLp.toLp 2 ![z 1, (0 : ℝ)]) := by
          ext i; fin_cases i <;> simp [parabSheetF, hz0, hz3, hbot]
        rw [hzeq] at hyEq
        exact hF_G_avoid_int m (z 1) (abs_lt.mp hlt).1 (abs_lt.mp hlt).2 ⟨y, hyEq⟩
    · have hGmatch := CS.hΦ_G_match m 0 (z 1) (by linarith [hδG_pos]) (by rw [abs_zero]; exact hδG_pos)
      have hzeq : z = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), z 1]) := by
        ext i; fin_cases i <;> simp [parabSheetG, hz0, hz3, htop]
      rw [hzeq, ← hGmatch] at hyEq
      have hy_eq := hG_inj (CS.pairY m) hyEq
      apply hy_out; rw [hy_eq]
      exact ⟨WithLp.toLp 2 ![(0 : ℝ), z 1], ⟨by change |(0 : ℝ)| < δ_G; rw [abs_zero]; exact hδG_pos, by change |z 1| < 1 + δ_G; linarith⟩, rfl⟩
  have hpre_open : IsOpen (Metric.thickening (CS.ρ_c m) parabLensBdry4D ∩
      (CS.Φ_col m) ⁻¹' ((G (CS.pairY m)).core '' (Ψ_G '' B_in)ᶜ)ᶜ) :=
    (CS.hΦ_sm m).continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hKout_cpt.isClosed.isOpen_compl
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open hpre_open hbdry_sub
  let ρ_G : ℝ := min ρ₁ (CS.ρ_c m)
  have hρG_pos : 0 < ρ_G := lt_min hρ₁_pos (CS.hρc_pos m)
  have hρG_le : ρ_G ≤ CS.ρ_c m := min_le_right _ _
  have hG_excl : ∀ z ∈ Metric.thickening ρ_G parabLensBdry4D,
      CS.Φ_col m z ∈ Set.range (G (CS.pairY m)).core → ∃ q : Euc 2, z = parabSheetG q := by
    intro z hz ⟨y, hyEq⟩
    have hz1 : z ∈ Metric.thickening ρ₁ parabLensBdry4D := Metric.thickening_mono (min_le_left _ _) _ hz
    have hy_in : y ∈ Ψ_G '' B_in := by
      by_contra hnot
      exact (hρ₁_sub hz1).2 ⟨y, hnot, hyEq⟩
    rcases hy_in with ⟨q, hqB, rfl⟩
    have hq0 : |q 0| < δ_G := hqB.1
    have hq1 : |q 1| ≤ 1 + δ_G := hqB.2.le
    have hmatch := CS.hΦ_G_match m (q 0) (q 1) hq1 hq0
    have hq_eq : WithLp.toLp 2 ![q 0, q 1] = q := by ext i; fin_cases i <;> rfl
    rw [hq_eq] at hmatch
    have hG_in_th : parabSheetG q ∈ Metric.thickening (CS.ρ_c m) parabLensBdry4D := by
      let s₀ : ℝ := max (-1) (min 1 (q 1))
      have hs₀ : |s₀| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hdiff : |q 1 - s₀| ≤ CS.ρ_c m / 4 := by
        have hq1' : |q 1| ≤ 1 + CS.ρ_c m / 4 := hq1.trans (by linarith [min_le_left (CS.ρ_c m / 4) (CS.r_patch m)])
        rcases le_total (q 1) (-1) with h1 | h1
        · have : s₀ = -1 := by dsimp [s₀]; rw [min_eq_right (by linarith), max_eq_left h1]
          rw [this, abs_le]; constructor <;> linarith [(abs_le.mp hq1').1]
        · rcases le_total 1 (q 1) with h2 | h2
          · have : s₀ = 1 := by dsimp [s₀]; rw [min_eq_left h2, max_eq_right (by norm_num)]
            rw [this, abs_le]; constructor <;> linarith [(abs_le.mp hq1').2]
          · have : s₀ = q 1 := by dsimp [s₀]; rw [min_eq_right h2, max_eq_right h1]
            rw [this, sub_self, abs_zero]; linarith [CS.hρc_pos m]
      refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), s₀, 1 - s₀ ^ 2, 0], ⟨rfl, rfl, hs₀, Or.inr rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖parabSheetG q - WithLp.toLp 2 ![(0 : ℝ), s₀, 1 - s₀ ^ 2, 0]‖ ^ 2 =
          q 0 ^ 2 + (q 1 - s₀) ^ 2 + (q 1 ^ 2 - s₀ ^ 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, parabSheetG, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_zero,
          sub_self, Real.norm_eq_abs, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, sq_abs]
        ring
      have hq0' : |q 0| < CS.ρ_c m / 4 := lt_of_lt_of_le hq0 (min_le_left _ _)
      have hsum : |q 1 + s₀| ≤ 3 := (abs_add_le (q 1) s₀).trans (by linarith [hq1, hs₀, min_le_left (CS.ρ_c m / 4) (CS.r_patch m), CS.hρc_lt m])
      have hsqd : |q 1 ^ 2 - s₀ ^ 2| ≤ 3 * (CS.ρ_c m / 4) := by
        rw [show q 1 ^ 2 - s₀ ^ 2 = (q 1 + s₀) * (q 1 - s₀) by ring, abs_mul]
        exact mul_le_mul hsum hdiff (abs_nonneg _) (by norm_num)
      have ha : q 0 ^ 2 ≤ (CS.ρ_c m / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0), hq0', CS.hρc_pos m]
      have hb : (q 1 - s₀) ^ 2 ≤ (CS.ρ_c m / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1 - s₀), hdiff, CS.hρc_pos m]
      have hc : (q 1 ^ 2 - s₀ ^ 2) ^ 2 ≤ (3 * (CS.ρ_c m / 4)) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1 ^ 2 - s₀ ^ 2), hsqd, CS.hρc_pos m]
      have hlt : q 0 ^ 2 + (q 1 - s₀) ^ 2 + (q 1 ^ 2 - s₀ ^ 2) ^ 2 < CS.ρ_c m ^ 2 := by nlinarith [ha, hb, hc, CS.hρc_pos m]
      nlinarith [hsq, hlt, norm_nonneg (parabSheetG q - WithLp.toLp 2 ![(0 : ℝ), s₀, 1 - s₀ ^ 2, 0]), CS.hρc_pos m]
    exact ⟨q, CS.hΦ_inj m (Metric.thickening_mono hρG_le _ hz) hG_in_th (hyEq.symm.trans hmatch)⟩
  refine ⟨ρ_G, hρG_pos, hρG_le, hG_excl, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨z, ⟨hzInt, hzTh⟩, rfl⟩ hmem
  obtain ⟨q, rfl⟩ := hG_excl z hzTh hmem
  have hlt : (parabSheetG q) 2 < 1 - (parabSheetG q) 1 ^ 2 := hzInt.2.2.2.2
  simp [parabSheetG] at hlt

end SmoothCovers

/-! ## Part 2 — Inductive Pairwise-Transverse Whitney Disc Family -/

section InductiveWhitneyFamily

/-- Bundled inductive Whitney disc family over `CS : DualCollarSystem_A7` with exact interior
disjointness from `F`, pairwise transversality and finiteness against `T`, `G`, and distinct
`W m'`, plus uniform `r`-control and local finiteness. -/
structure InductiveWhitneyFamily_A7
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {ι κ : Type} {perm : ι ≃ κ}
    {F : ι → AnnularCInfFramedSphere M ∅} {G : κ → AnnularCInfFramedSphere M ∅}
    {Obs_avoid : Set M} {r : M → HalfLine} {C_sph : ℝ}
    (CS : DualCollarSystem_A7 orient perm F G Obs_avoid r C_sph)
    (T : κ → AnnularCInfFramedSphere M ∅) (δ_W : ControlRadius) (C_W : ℝ) where
  ρ_c' : CS.χ → ℝ
  hρc'_pos : ∀ m, 0 < ρ_c' m
  hρc'_le : ∀ m, ρ_c' m ≤ CS.ρ_c m
  W : ∀ m : CS.χ, FramedWhitneyDiscOnCollar4D r δ_W ∅ (ρ_c' m) (CS.Φ_col m)
  hW_int_disj_F : ∀ m i, Disjoint ((W m).wCore '' parabLensInt2D) (Set.range (F i).core)
  hW_T_int : ∀ m j p u, p ∈ parabLens2D → (W m).wCore p = (T j).core u → p ∈ parabLensInt2D
  hW_T_trans : ∀ m j p u, p ∈ parabLens2D →
    IsManifoldTransverseAt 4 (W m).wCore (annularSphereLocalCoreMap4D (T j) u) p (sphereLocalCoord4D u)
  hW_T_fin : ∀ m j, {pu : Euc 2 × SphereS2 | pu.1 ∈ parabLens2D ∧ (W m).wCore pu.1 = (T j).core pu.2}.Finite
  hW_G_below_fin : ∀ m, {p : Euc 2 | p ∈ parabLens2D ∧ p 1 < 1 - p 0 ^ 2 ∧
    (W m).wCore p ∈ ⋃ j', Set.range (G j').core}.Finite
  hW_cross_fin : ∀ m₁ m₂, m₁ ≠ m₂ →
    {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ (W m₁).wCore pq.1 = (W m₂).wCore pq.2}.Finite
  hW_cross_disj_T : ∀ m₁ m₂, m₁ ≠ m₂ → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
    (W m₁).wCore p = (W m₂).wCore q → (W m₁).wCore p ∉ ⋃ j, Set.range (T j).core
  hW_diam : ∀ m, ∀ z ∈ (W m).Ψ_W '' Metric.thickening (W m).r_W parabLens4D,
    dist (r z) (r ((F (CS.pairX m)).core (CS.x m true))) ≤ C_W
  hW_lf : LocallyFinite (fun m => (W m).Ψ_W '' Metric.thickening (W m).r_W parabLens4D)

private lemma isCompact_closedBall_halfLine_A7 (t₀ : HalfLine) (R : ℝ) :
    IsCompact (Metric.closedBall t₀ R) := by
  have hsub : Subtype.val '' Metric.closedBall t₀ R ⊆ Set.Icc (t₀.1 - R) (t₀.1 + R) := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 : |t.1 - t₀.1| ≤ R := by
      simpa only [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq] using ht
    exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
  have hcl : IsClosed (Subtype.val '' Metric.closedBall t₀ R) :=
    isClosed_Ici.isClosedEmbedding_subtypeVal.isClosedMap _ Metric.isClosed_closedBall
  exact Topology.IsInducing.subtypeVal'.isCompact_iff.mpr (isCompact_Icc.of_isClosed_subset hcl hsub)

private structure WhitneyDiscAt_A7
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {ι κ : Type} {perm : ι ≃ κ}
    {F : ι → AnnularCInfFramedSphere M ∅} {G : κ → AnnularCInfFramedSphere M ∅}
    {Obs_avoid : Set M} {r : M → HalfLine} {C_sph : ℝ}
    (CS : DualCollarSystem_A7 orient perm F G Obs_avoid r C_sph)
    (T : κ → AnnularCInfFramedSphere M ∅)
    (eχ : CS.χ → ℕ) (ρ_G : CS.χ → ℝ) (δ_W : ControlRadius) (C_W : ℝ) (m : CS.χ) where
  ρ : ℝ
  hρ_pos : 0 < ρ
  hρ_le : ρ ≤ ρ_G m
  W : FramedWhitneyDiscOnCollar4D r δ_W ∅ ρ (CS.Φ_col m)
  hdisj_F : Disjoint (W.wCore '' parabLensInt2D) (⋃ i, Set.range (F i).core)
  hT_int : ∀ j p u, p ∈ parabLens2D → W.wCore p = (T j).core u → p ∈ parabLensInt2D
  hT_trans : ∀ j p u, p ∈ parabLens2D →
    IsManifoldTransverseAt 4 W.wCore (annularSphereLocalCoreMap4D (T j) u) p (sphereLocalCoord4D u)
  hT_fin : ∀ j, {pu : Euc 2 × SphereS2 | pu.1 ∈ parabLens2D ∧ W.wCore pu.1 = (T j).core pu.2}.Finite
  hG_below_fin : {p : Euc 2 | p ∈ parabLens2D ∧ p 1 < 1 - p 0 ^ 2 ∧
    W.wCore p ∈ ⋃ j', Set.range (G j').core}.Finite
  hfut : ∀ m' : CS.χ, eχ m < eχ m' → Disjoint (W.wCore '' parabLens2D) (CS.Φ_col m' '' parabLensBdry4D)
  hdiam : ∀ z ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D,
    dist (r z) (r ((F (CS.pairX m)).core (CS.x m true))) ≤ C_W

private structure WhitneyPrefix_A7
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {ι κ : Type} {perm : ι ≃ κ}
    {F : ι → AnnularCInfFramedSphere M ∅} {G : κ → AnnularCInfFramedSphere M ∅}
    {Obs_avoid : Set M} {r : M → HalfLine} {C_sph : ℝ}
    (CS : DualCollarSystem_A7 orient perm F G Obs_avoid r C_sph)
    (T : κ → AnnularCInfFramedSphere M ∅)
    (eχ : CS.χ → ℕ) (optM : ℕ → Option CS.χ) (ρ_G : CS.χ → ℝ)
    (δ_W : ControlRadius) (C_W : ℝ) (n : ℕ) where
  disc : ∀ k : Fin n, ∀ m : CS.χ, optM k.1 = some m → WhitneyDiscAt_A7 CS T eχ ρ_G δ_W C_W m
  hcross_fin : ∀ (k₁ k₂ : Fin n), k₁.1 < k₂.1 → ∀ (m₁ m₂ : CS.χ)
    (hm₁ : optM k₁.1 = some m₁) (hm₂ : optM k₂.1 = some m₂),
    {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
      (disc k₁ m₁ hm₁).W.wCore pq.1 = (disc k₂ m₂ hm₂).W.wCore pq.2}.Finite
  hcross_disj_T : ∀ (k₁ k₂ : Fin n), k₁.1 < k₂.1 → ∀ (m₁ m₂ : CS.χ)
    (hm₁ : optM k₁.1 = some m₁) (hm₂ : optM k₂.1 = some m₂),
    ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      (disc k₁ m₁ hm₁).W.wCore p = (disc k₂ m₂ hm₂).W.wCore q →
      (disc k₁ m₁ hm₁).W.wCore p ∉ ⋃ j, Set.range (T j).core

private lemma exists_next_whitney_disc_A7
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {ι κ : Type} {perm : ι ≃ κ}
    {F : ι → AnnularCInfFramedSphere M ∅} {G : κ → AnnularCInfFramedSphere M ∅}
    {Obs_avoid : Set M} {r : M → HalfLine} {C_sph : ℝ}
    (CS : DualCollarSystem_A7 orient perm F G Obs_avoid r C_sph)
    (T : κ → AnnularCInfFramedSphere M ∅)
    (hr_prop : IsProperMap r) (hCsph_nn : 0 ≤ C_sph)
    (hF_lf : LocallyFinite (fun i => Set.range (F i).core))
    (hG_lf : LocallyFinite (fun j => Set.range (G j).core))
    (hT_lf : LocallyFinite (fun j => Set.range (T j).core))
    (hT_sub_obs : (⋃ j, Set.range (T j).core) ⊆ Obs_avoid)
    (hF_G_avoid_int : ∀ m (s : ℝ), -1 < s → s < 1 →
      CS.Φ_col m (parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)])) ∉ Set.range (G (CS.pairY m)).core)
    {c_loop c_fill c_1 c_W_rad : ℝ}
    (hc_loop : 0 < c_loop) (hc_fill : 0 < c_fill) (hc_1 : 0 < c_1) (hc_W_rad : 0 < c_W_rad)
    (hloop_eq : c_loop = 4 * C_sph + 3) (hloop_le : c_loop ≤ c_fill)
    (hc1_eq : c_1 = 8 * c_fill) (hcW_eq : c_W_rad = 8 * c_1)
    (h1c : IsDeltaEtaOneConnected (fun x : {y : M // y ∉ ⋃ i, Set.range (F i).core} => r x.1)
      (ControlRadius.const c_loop hc_loop) (ControlRadius.const c_fill hc_fill))
    (eχ : CS.χ → ℕ)
    (ρ_G : CS.χ → ℝ)
    (hρG_spec : ∀ m, 0 < ρ_G m ∧ ρ_G m ≤ CS.ρ_c m ∧
      (∀ z ∈ Metric.thickening (ρ_G m) parabLensBdry4D,
        CS.Φ_col m z ∈ Set.range (G (CS.pairY m)).core → ∃ q : Euc 2, z = parabSheetG q) ∧
      Disjoint (CS.Φ_col m '' (parabLensInt4D ∩ Metric.thickening (ρ_G m) parabLensBdry4D))
        (Set.range (G (CS.pairY m)).core))
    (m_n : CS.χ)
    {PrevIdx : Type} [Fintype PrevIdx]
    (prevM : PrevIdx → CS.χ)
    (hprev_lt : ∀ k : PrevIdx, eχ (prevM k) < eχ m_n)
    (prevD : ∀ k : PrevIdx, WhitneyDiscAt_A7 CS T eχ ρ_G
      (ControlRadius.const c_W_rad hc_W_rad) (c_W_rad + 2 * C_sph + 1) (prevM k)) :
    ∃ Dn : WhitneyDiscAt_A7 CS T eχ ρ_G (ControlRadius.const c_W_rad hc_W_rad) (c_W_rad + 2 * C_sph + 1) m_n,
      ∀ k : PrevIdx,
        {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
          (prevD k).W.wCore pq.1 = Dn.W.wCore pq.2}.Finite ∧
        (∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
          (prevD k).W.wCore p = Dn.W.wCore q → (prevD k).W.wCore p ∉ ⋃ j, Set.range (T j).core) := by
  classical
  let δ_loop : ControlRadius := ControlRadius.const c_loop hc_loop
  let δ_fill : ControlRadius := ControlRadius.const c_fill hc_fill
  let δ_1 : ControlRadius := ControlRadius.const c_1 hc_1
  let δ_W : ControlRadius := ControlRadius.const c_W_rad hc_W_rad
  let C_W : ℝ := c_W_rad + 2 * C_sph + 1
  let F_all : Set M := ⋃ i, Set.range (F i).core
  let G_all : Set M := ⋃ j, Set.range (G j).core
  let T_all : Set M := ⋃ j, Set.range (T j).core
  have hFall_cl : IsClosed F_all := hF_lf.isClosed_iUnion fun i => (isCompact_annular_core_A7 (F i)).isClosed
  let anchor : M := (F (CS.pairX m_n)).core (CS.x m_n true)
  let B_win : Set M := r ⁻¹' Metric.closedBall (r anchor) C_W
  have hBwin_cpt : IsCompact B_win := hr_prop.isCompact_preimage (isCompact_closedBall_halfLine_A7 (r anchor) C_W)
  have hPrevW_cpt (k : PrevIdx) : IsCompact ((prevD k).W.wCore '' parabLens2D) :=
    isCompact_parabLens2D.image_of_continuousOn
      ((prevD k).W.contMDiffOn_Ψ.continuousOn.comp euc2_core_to_euc4_cd_A7.continuous.continuousOn
        fun p hp => Metric.self_subset_thickening (prevD k).W.hrW_pos parabLens4D ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩)
  let PrevW_all : Set M := ⋃ k : PrevIdx, (prevD k).W.wCore '' parabLens2D
  have hPrevW_cl : IsClosed PrevW_all := isClosed_iUnion_of_finite fun k => (hPrevW_cpt k).isClosed
  have hPrevW_disj_bdry : Disjoint PrevW_all (CS.Φ_col m_n '' parabLensBdry4D) := by
    rw [Set.disjoint_left]
    rintro w hw hbdry
    rcases mem_iUnion.mp hw with ⟨k, hwk⟩
    exact Set.disjoint_left.mp ((prevD k).hfut m_n (hprev_lt k)) hwk hbdry
  have hbdry_pre_open : IsOpen (Metric.thickening (ρ_G m_n) parabLensBdry4D ∩ (CS.Φ_col m_n) ⁻¹' PrevW_allᶜ) :=
    ((CS.hΦ_sm m_n).mono (Metric.thickening_mono ((hρG_spec m_n).2.1) _)).continuousOn.isOpen_inter_preimage
      Metric.isOpen_thickening hPrevW_cl.isOpen_compl
  have hbdry_sub_pre : parabLensBdry4D ⊆ Metric.thickening (ρ_G m_n) parabLensBdry4D ∩ (CS.Φ_col m_n) ⁻¹' PrevW_allᶜ :=
    fun z hz => ⟨Metric.self_subset_thickening (hρG_spec m_n).1 _ hz,
      fun hmem => Set.disjoint_left.mp hPrevW_disj_bdry hmem ⟨z, hz, rfl⟩⟩
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open hbdry_pre_open hbdry_sub_pre
  let ρ_c' : ℝ := min ρ₁ (ρ_G m_n)
  have hρc'_pos : 0 < ρ_c' := lt_min hρ₁_pos (hρG_spec m_n).1
  have hρc'_le_G : ρ_c' ≤ ρ_G m_n := min_le_right _ _
  have hρc'_le : ρ_c' ≤ CS.ρ_c m_n := hρc'_le_G.trans (hρG_spec m_n).2.1
  have hρc'_lt : ρ_c' < 1 / 4 := lt_of_le_of_lt hρc'_le (CS.hρc_lt m_n)
  have hth_disj_PrevW : Disjoint (CS.Φ_col m_n '' Metric.thickening ρ_c' parabLensBdry4D) PrevW_all := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    exact (hρ₁_sub (Metric.thickening_mono (min_le_left _ _) _ hz)).2 hmem
  -- Finite sets meeting `B_win`: `T_near`, `G_near`, `Fut_near`!
  have hTnear_fin : {j : κ | (Set.range (T j).core ∩ B_win).Nonempty}.Finite :=
    hT_lf.finite_nonempty_inter_compact hBwin_cpt
  have hGnear_fin : {j : κ | (Set.range (G j).core ∩ B_win).Nonempty}.Finite :=
    hG_lf.finite_nonempty_inter_compact hBwin_cpt
  have hFut_fin : {m' : CS.χ | eχ m_n < eχ m' ∧ (CS.Φ_col m' '' parabLensBdry4D ∩ B_win).Nonempty}.Finite := by
    refine (CS.hU_lf.finite_nonempty_inter_compact hBwin_cpt).subset ?_
    rintro m' ⟨_, y, ⟨z, hz, rfl⟩, hyB⟩
    exact ⟨CS.Φ_col m' z, subset_closure (CS.hΦ_U m' ⟨z, Metric.self_subset_thickening (CS.hρc_pos m') _ hz, rfl⟩), hyB⟩
  let T_fin : Finset κ := hTnear_fin.toFinset
  let G_fin : Finset κ := hGnear_fin.toFinset
  let Fut_fin : Finset CS.χ := hFut_fin.toFinset
  -- Smooth `surf` list: 2 hemispheres per `T_fin`, 2 hemispheres per `G_fin`, finite smooth cover per `PrevIdx`!
  have hcov_ex (k : PrevIdx) := exists_smooth_cover_whitney_core_A7 (prevD k).W
  let N_cov (k : PrevIdx) : ℕ := Classical.choose (hcov_ex k)
  let c_cov (k : PrevIdx) : Fin (N_cov k) → Euc 2 := Classical.choose (Classical.choose_spec (hcov_ex k))
  let r_cov (k : PrevIdx) : Fin (N_cov k) → ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hcov_ex k)))
  let s_cov (k : PrevIdx) : Fin (N_cov k) → Euc 2 → M :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcov_ex k))))
  have hcov_spec (k : PrevIdx) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcov_ex k))))
  let SurfIdx := (T_fin × Bool) ⊕ (G_fin × Bool) ⊕ (Σ k : PrevIdx, Fin (N_cov k))
  let B : ℕ := Fintype.card SurfIdx
  let eSurf : Fin B ≃ SurfIdx := (Fintype.equivFin SurfIdx).symm
  let surf : Fin B → Euc 2 → M := fun j =>
    match eSurf j with
    | Sum.inl ⟨jT, b⟩ => annularSphereTwoHemi_A7 (T jT.1) b
    | Sum.inr (Sum.inl ⟨jG, b⟩) => annularSphereTwoHemi_A7 (G jG.1) b
    | Sum.inr (Sum.inr ⟨k, a⟩) => s_cov k a
  have hsurf_sm : ∀ j : Fin B, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j) := fun j => by
    dsimp only [surf]
    rcases eSurf j with ⟨jT, b⟩ | (⟨jG, b⟩ | ⟨k, a⟩)
    · exact annularSphereTwoHemi_A7_contMDiff _ _
    · exact annularSphereTwoHemi_A7_contMDiff _ _
    · exact (hcov_spec k).2.1 a
  -- Finite `P_pts`: all earlier `prevW k ∩ T_fin`!
  let P_WT (k : PrevIdx) (j : T_fin) : Set M :=
    (fun pu : Euc 2 × SphereS2 => (prevD k).W.wCore pu.1) ''
      {pu : Euc 2 × SphereS2 | pu.1 ∈ parabLens2D ∧ (prevD k).W.wCore pu.1 = (T j.1).core pu.2}
  let P_pts : Set M := ⋃ k : PrevIdx, ⋃ j : T_fin, P_WT k j
  have hP_fin : P_pts.Finite :=
    Set.finite_iUnion fun k => Set.finite_iUnion fun j => ((prevD k).hT_fin j.1).image _
  -- Smooth 1D `curve` list covering all `CS.Φ_col m' '' parabLensBdry4D` for `m' ∈ Fut_fin`!
  have hcurv_ex (m' : Fut_fin) := exists_smooth_curves_whitney_bdry_A7 (CS.hρc_pos m'.1) (CS.hρc_lt m'.1) (CS.hΦ_sm m'.1)
  let N_curv (m' : Fut_fin) : ℕ := Classical.choose (hcurv_ex m')
  let K_curv (m' : Fut_fin) : Fin (N_curv m') → Set (Euc 1) := Classical.choose (Classical.choose_spec (hcurv_ex m'))
  let f_curv (m' : Fut_fin) : Fin (N_curv m') → Euc 1 → M :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hcurv_ex m')))
  have hcurv_spec (m' : Fut_fin) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcurv_ex m')))
  let CurvIdx := Σ m' : Fut_fin, Fin (N_curv m')
  let C_num : ℕ := Fintype.card CurvIdx
  let eCurv : Fin C_num ≃ CurvIdx := (Fintype.equivFin CurvIdx).symm
  let K_c : Fin C_num → Set (Euc 1) := fun c => K_curv (eCurv c).1 (eCurv c).2
  let curve : Fin C_num → Euc 1 → M := fun c => f_curv (eCurv c).1 (eCurv c).2
  have hKc_cpt : ∀ c, IsCompact (K_c c) := fun c => (hcurv_spec (eCurv c).1).1 (eCurv c).2
  have hcurve_sm : ∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c) := fun c => (hcurv_spec (eCurv c).1).2.1 (eCurv c).2
  -- Closed `K_band`: `PrevW_all ∪ T_fin_cores ∪ G_fin_cores ∪ Fut_fin_bdries`!
  let K_band : Set M :=
    PrevW_all ∪ (⋃ j : T_fin, Set.range (T j.1).core) ∪ (⋃ j : G_fin, Set.range (G j.1).core) ∪
      (⋃ m' : Fut_fin, CS.Φ_col m'.1 '' parabLensBdry4D)
  have hKband_cl : IsClosed K_band := by
    have h1 : IsClosed (⋃ j : T_fin, Set.range (T j.1).core) :=
      isClosed_iUnion_of_finite fun j => (isCompact_annular_core_A7 (T j.1)).isClosed
    have h2 : IsClosed (⋃ j : G_fin, Set.range (G j.1).core) :=
      isClosed_iUnion_of_finite fun j => (isCompact_annular_core_A7 (G j.1)).isClosed
    have h3 : IsClosed (⋃ m' : Fut_fin, CS.Φ_col m'.1 '' parabLensBdry4D) :=
      isClosed_iUnion_of_finite fun m' =>
        (isCompact_parabLensBdry4D.image_of_continuousOn
          ((CS.hΦ_sm m'.1).continuousOn.mono fun z hz => Metric.self_subset_thickening (CS.hρc_pos m'.1) _ hz)).isClosed
    exact ((hPrevW_cl.union h1).union h2).union h3
  have hKband_disj : Disjoint (CS.Φ_col m_n '' (parabLensInt4D ∩ Metric.thickening ρ_c' parabLensBdry4D)) K_band := by
    rw [Set.disjoint_left]
    rintro w ⟨z, ⟨hzInt, hzTh⟩, rfl⟩ (((hP | hT) | hG) | hFut)
    · exact Set.disjoint_left.mp hth_disj_PrevW ⟨z, hzTh, rfl⟩ hP
    · rcases mem_iUnion.mp hT with ⟨j, hj⟩
      have hwU : CS.Φ_col m_n z ∈ closure (CS.U_col m_n) := subset_closure <|
        CS.hΦ_U m_n ⟨z, Metric.thickening_mono hρc'_le _ hzTh, rfl⟩
      exact Set.disjoint_left.mp (CS.hU_disj_obs m_n) hwU (hT_sub_obs (mem_iUnion.mpr ⟨j.1, hj⟩))
    · rcases mem_iUnion.mp hG with ⟨j, hj⟩
      by_cases hjY : j.1 = CS.pairY m_n
      · rw [hjY] at hj
        exact Set.disjoint_left.mp (hρG_spec m_n).2.2.2
          ⟨z, ⟨hzInt, Metric.thickening_mono hρc'_le_G _ hzTh⟩, rfl⟩ hj
      · have hwU : CS.Φ_col m_n z ∈ closure (CS.U_col m_n) := subset_closure <|
          CS.hΦ_U m_n ⟨z, Metric.thickening_mono hρc'_le _ hzTh, rfl⟩
        exact Set.disjoint_left.mp (CS.hU_disj_otherG m_n j.1 hjY) hwU hj
    · rcases mem_iUnion.mp hFut with ⟨m', z', hz', hEq⟩
      have hne : m'.1 ≠ m_n := fun h => by
        have hlt : eχ m_n < eχ m'.1 := (hFut_fin.mem_toFinset.mp m'.2).1
        rw [h] at hlt; exact lt_irrefl _ hlt
      have h1 : CS.Φ_col m_n z ∈ closure (CS.U_col m_n) := subset_closure <|
        CS.hΦ_U m_n ⟨z, Metric.thickening_mono hρc'_le _ hzTh, rfl⟩
      have h2 : CS.Φ_col m_n z ∈ closure (CS.U_col m'.1) := subset_closure <| by
        rw [← hEq]; exact CS.hΦ_U m'.1 ⟨z', Metric.self_subset_thickening (CS.hρc_pos m'.1) _ hz', rfl⟩
      exact Set.disjoint_left.mp (CS.hU_pw hne.symm) h1 h2
  -- Collar hypotheses for `exists_framed_whitney_disc_on_collar_int_disj_4d_A7`!
  have hth_sub_c : Metric.thickening ρ_c' parabLensBdry4D ⊆ Metric.thickening (CS.ρ_c m_n) parabLensBdry4D :=
    Metric.thickening_mono hρc'_le _
  have hΦ_small : HasControlDiameter r δ_loop (CS.Φ_col m_n '' Metric.thickening ρ_c' parabLensBdry4D) := by
    rintro x ⟨z₁, hz₁, rfl⟩ y ⟨z₂, hz₂, rfl⟩
    have h1 := CS.hU_diam m_n _ (subset_closure (CS.hΦ_U m_n ⟨z₁, hth_sub_c hz₁, rfl⟩))
    have h2 := CS.hU_diam m_n _ (subset_closure (CS.hΦ_U m_n ⟨z₂, hth_sub_c hz₂, rfl⟩))
    have htri := dist_triangle (r (CS.Φ_col m_n z₁)) (r anchor) (r (CS.Φ_col m_n z₂))
    rw [dist_comm (r anchor)] at htri
    change dist _ _ < c_loop
    linarith
  have hΦ_int_disj_Fall : Disjoint (CS.Φ_col m_n '' (parabLensInt4D ∩ Metric.thickening ρ_c' parabLensBdry4D)) F_all := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hzInt, hzTh⟩, rfl⟩ hF
    rcases mem_iUnion.mp hF with ⟨i', hi'⟩
    by_cases hiX : i' = CS.pairX m_n
    · rw [hiX] at hi'
      exact Set.disjoint_left.mp (CS.hΦ_int_disj m_n) ⟨z, ⟨hzInt, hth_sub_c hzTh⟩, rfl⟩ hi'
    · exact Set.disjoint_left.mp (CS.hU_disj_otherF m_n i' hiX)
        (subset_closure (CS.hΦ_U m_n ⟨z, hth_sub_c hzTh, rfl⟩)) hi'
  have hΦ_top_disj_Fall : Disjoint (CS.Φ_col m_n '' {z ∈ Metric.thickening ρ_c' parabLensBdry4D | |z 1| < 1 / 2 ∧ 0 < z 2}) F_all := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hzTh, h1, h2⟩, rfl⟩ hF
    rcases mem_iUnion.mp hF with ⟨i', hi'⟩
    by_cases hiX : i' = CS.pairX m_n
    · rw [hiX] at hi'
      exact Set.disjoint_left.mp (CS.hΦ_top_disj m_n) ⟨z, ⟨hth_sub_c hzTh, h1, h2⟩, rfl⟩ hi'
    · exact Set.disjoint_left.mp (CS.hU_disj_otherF m_n i' hiX)
        (subset_closure (CS.hΦ_U m_n ⟨z, hth_sub_c hzTh, rfl⟩)) hi'
  -- Build `W_n`!
  have hδ1_eq : δ_1 = ControlRadius.const (8 * c_fill) (by positivity) := by
    dsimp only [δ_1]; congr 1
  have hδW_eq : δ_W = ControlRadius.const (8 * c_1) (by positivity) := by
    dsimp only [δ_W]; congr 1
  have hchain1 : ∀ t, δ_fill.toFun t ≤ (chainControlRadius δ_1 2 (by norm_num)).toFun t := fun t => by
    rw [hδ1_eq]; exact constControlRadius_chain_le_A7 hc_fill t
  have hchain2 : ∀ t, δ_1.toFun t ≤ (chainControlRadius δ_W 2 (by norm_num)).toFun t := fun t => by
    rw [hδW_eq]; exact constControlRadius_chain_le_A7 hc_1 t
  obtain ⟨W_n, r₁, hr1_gt, hr1_lt, hWn_disj_F, hWn_surf, hWn_noP, hWn_noCurv, hWn_band, hWn_out_th⟩ :=
    exists_framed_whitney_disc_on_collar_int_disj_4d_A7 (δ_1 := δ_1) (δ_W := δ_W) hr_prop.continuous
      (fun _ => hloop_le) hchain1 hchain2
      hFall_cl h1c hρc'_pos hρc'_lt
      ((CS.hΦ_sm m_n).mono hth_sub_c) ((CS.hΦ_inj m_n).mono hth_sub_c)
      (fun z hz => CS.hΦ_bij m_n z (hth_sub_c hz))
      hΦ_small hΦ_int_disj_Fall hΦ_top_disj_Fall
      hsurf_sm hP_fin hKc_cpt hcurve_sm hKband_cl hKband_disj
  -- Window bound `≤ C_W`!
  have hWn_diam : ∀ z ∈ W_n.Ψ_W '' Metric.thickening W_n.r_W parabLens4D, dist (r z) (r anchor) ≤ C_W := by
    intro z hz
    have hp1_bdry : (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] : Euc4) ∈ parabLensBdry4D :=
      ⟨rfl, rfl, by norm_num, Or.inl (by norm_num)⟩
    have hw1_mem : W_n.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) ∈ W_n.Ψ_W '' Metric.thickening W_n.r_W parabLens4D :=
      ⟨_, Metric.self_subset_thickening W_n.hrW_pos parabLens4D ⟨rfl, rfl, by norm_num, by norm_num, by norm_num⟩, rfl⟩
    have hw1_eq : W_n.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) = CS.Φ_col m_n (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) := by
      rw [W_n.eq_topTwist_near_bdry _ (Metric.self_subset_thickening W_n.hrtop_pos _ hp1_bdry),
        topTwistDiffeo_fixes_parabLensBdry4D W_n.m hp1_bdry]
    have h1 : dist (r z) (r (W_n.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]))) < c_W_rad := W_n.small z hz _ hw1_mem
    have h2 : dist (r (W_n.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]))) (r anchor) ≤ 2 * C_sph + 1 := by
      rw [hw1_eq]
      exact (CS.hU_diam m_n _ (subset_closure (CS.hΦ_U m_n ⟨_, Metric.self_subset_thickening (CS.hρc_pos m_n) _ hp1_bdry, rfl⟩))).le
    have htri := dist_triangle (r z) (r (W_n.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]))) (r anchor)
    dsimp only [C_W]; linarith
  have hWn_core_in_Bwin : ∀ p ∈ parabLens2D, W_n.wCore p ∈ B_win := fun p hp =>
    hWn_diam _ ⟨_, Metric.self_subset_thickening W_n.hrW_pos parabLens4D ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩, rfl⟩
  have h3way : ∀ p ∈ parabLens2D,
      (p ∈ lensInnerMap W_n.ε '' Metric.closedBall (0 : Euc 2) r₁) ∨
      (∃ u : Euc 2, r₁ ≤ ‖u‖ ∧ ‖u‖ ≤ 1 - W_n.ε ^ 2 / 8 ∧ p = lensInnerMap W_n.ε u) ∨
      (p ∉ lensInnerMap W_n.ε '' Metric.ball (0 : Euc 2) (1 - W_n.ε ^ 2 / 8)) := fun p _ => by
    by_cases h8 : p ∈ lensInnerMap W_n.ε '' Metric.ball (0 : Euc 2) (1 - W_n.ε ^ 2 / 8)
    · rcases h8 with ⟨u, hu, rfl⟩
      have hu_lt : ‖u‖ < 1 - W_n.ε ^ 2 / 8 := mem_ball_zero_iff.mp hu
      by_cases hr : ‖u‖ ≤ r₁
      · exact Or.inl ⟨u, mem_closedBall_zero_iff.mpr hr, rfl⟩
      · exact Or.inr (Or.inl ⟨u, (not_le.mp hr).le, hu_lt.le, rfl⟩)
    · exact Or.inr (Or.inr h8)
  have hε1 : W_n.ε < 1 / 8 := lt_of_le_of_lt (W_n.hε_le.trans (min_le_right _ _)) (by norm_num)
  have hU2_n_open : IsOpen ((fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) ⁻¹'
      Metric.thickening W_n.r_W parabLens4D) :=
    Metric.isOpen_thickening.preimage euc2_core_to_euc4_cd_A7.continuous
  have hWn_core_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W_n.wCore
      ((fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) ⁻¹'
        Metric.thickening W_n.r_W parabLens4D) :=
    W_n.contMDiffOn_Ψ.comp euc2_core_to_euc4_cd_A7.contMDiff.contMDiffOn fun _ hz => hz
  have hparab_sub_U2n : parabLens2D ⊆ (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) ⁻¹'
      Metric.thickening W_n.r_W parabLens4D := fun p hp =>
    Metric.self_subset_thickening W_n.hrW_pos parabLens4D ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩
  have hKin_r1_cpt : IsCompact (lensInnerMap W_n.ε '' Metric.closedBall (0 : Euc 2) r₁) := by
    have hε_sq : 0 < W_n.ε ^ 2 := sq_pos_of_pos W_n.hε_pos
    refine (isCompact_closedBall (0 : Euc 2) r₁).image_of_continuousOn
      ((lensInnerMap_contDiffOn W_n.hε_pos).continuousOn.mono fun u hu => ?_)
    have hu1 : ‖u‖ < 1 := by have := mem_closedBall_zero_iff.mp hu; linarith [hr1_lt, hε_sq]
    have hu0 : |u 0| < 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 2) : |u 0| ≤ ‖u‖).trans_lt hu1
    change u 0 ^ 2 < 1 + W_n.ε ^ 2
    rw [← sq_abs (u 0)]; nlinarith [abs_nonneg (u 0), hε_sq]
  have hKin_r1_int : lensInnerMap W_n.ε '' Metric.closedBall (0 : Euc 2) r₁ ⊆ parabLensInt2D := by
    rintro _ ⟨u, hu, rfl⟩
    have hε_sq : 0 < W_n.ε ^ 2 := sq_pos_of_pos W_n.hε_pos
    exact lensInnerMap_mem_intLens W_n.hε_pos (by linarith [hε1])
      (mem_closedBall_zero_iff.mpr (by have := mem_closedBall_zero_iff.mp hu; linarith [hr1_lt, hε_sq]))
  -- (a) `W_n` vs `T j`
  have hWn_T_in_r1 : ∀ j p u, p ∈ parabLens2D → W_n.wCore p = (T j).core u →
      p ∈ lensInnerMap W_n.ε '' Metric.closedBall (0 : Euc 2) r₁ ∧ j ∈ T_fin := by
    intro j p u hp hEq
    have hjT : j ∈ T_fin := hTnear_fin.mem_toFinset.mpr ⟨W_n.wCore p, ⟨u, hEq.symm⟩, hWn_core_in_Bwin p hp⟩
    refine ⟨?_, hjT⟩
    rcases h3way p hp with h1 | ⟨v, hv1, hv2, rfl⟩ | h3
    · exact h1
    · exfalso
      exact hWn_band v hv1 hv2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, hjT⟩, ⟨u, hEq.symm⟩⟩))))
    · exfalso
      have hct : W_n.wCore p = CS.Φ_col m_n (collarTwistMap W_n.m W_n.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
        W_n.core_outer_eq_collarTwist p hp h3
      rw [hct] at hEq
      have hwU : CS.Φ_col m_n (collarTwistMap W_n.m W_n.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∈ closure (CS.U_col m_n) :=
        subset_closure <| CS.hΦ_U m_n ⟨_, hth_sub_c (hWn_out_th p hp h3), rfl⟩
      exact Set.disjoint_left.mp (CS.hU_disj_obs m_n) hwU (hT_sub_obs (mem_iUnion.mpr ⟨j, ⟨u, hEq.symm⟩⟩))
  have hWn_T_int : ∀ j p u, p ∈ parabLens2D → W_n.wCore p = (T j).core u → p ∈ parabLensInt2D :=
    fun j p u hp hEq => hKin_r1_int (hWn_T_in_r1 j p u hp hEq).1
  have hWn_T_trans : ∀ j p u, p ∈ parabLens2D →
      IsManifoldTransverseAt 4 W_n.wCore (annularSphereLocalCoreMap4D (T j) u) p (sphereLocalCoord4D u) := by
    intro j p u hp hEq
    have hEq_core : W_n.wCore p = (T j).core u := by
      simpa [annularSphereLocalCoreMap4D, annularLocalCoreMap4D_apply_coord] using hEq
    obtain ⟨hp_r1, hjT⟩ := hWn_T_in_r1 j p u hp hEq_core
    obtain ⟨hu_cb, hhemi_eq⟩ := annularSphereTwoHemi_A7_eq_localCore (T j) u
    let jSurf : Fin B := eSurf.symm (Sum.inl ⟨⟨j, hjT⟩, decide (0 ≤ u.1 2)⟩)
    have htr := hWn_surf jSurf p hp_r1 (sphereLocalCoord4D u) hu_cb
    have hsurf_eq : surf jSurf = annularSphereLocalCoreMap4D (T j) u := by
      dsimp only [surf, jSurf]; rw [eSurf.apply_symm_apply]; exact hhemi_eq
    rw [hsurf_eq] at htr; exact htr hEq
  have hWn_T_fin : ∀ j, {pu : Euc 2 × SphereS2 | pu.1 ∈ parabLens2D ∧ W_n.wCore pu.1 = (T j).core pu.2}.Finite := by
    intro j
    by_cases hjT : j ∈ T_fin
    · have hfin_b : ∀ b : Bool, {pq : Euc 2 × Euc 2 | pq.1 ∈ lensInnerMap W_n.ε '' Metric.closedBall (0 : Euc 2) r₁ ∧
          pq.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ W_n.wCore pq.1 = annularSphereTwoHemi_A7 (T j) b pq.2}.Finite := fun b => by
        let jSurf : Fin B := eSurf.symm (Sum.inl ⟨⟨j, hjT⟩, b⟩)
        have hsurf_eq : surf jSurf = annularSphereTwoHemi_A7 (T j) b := by
          dsimp only [surf, jSurf]; rw [eSurf.apply_symm_apply]
        exact finite_manifold_transverse_intersections (show 2 + 2 = 4 by omega)
          hKin_r1_cpt hU2_n_open ((hKin_r1_int.trans parabLensInt2D_subset_parabLens2D).trans hparab_sub_U2n) hWn_core_sm
          (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (fun _ _ => mem_univ _)
          (annularSphereTwoHemi_A7_contMDiff (T j) b).contMDiffOn
          (fun p hp y hy => by rw [← hsurf_eq]; exact hWn_surf jSurf p hp y hy)
      let mapB (b : Bool) (pq : Euc 2 × Euc 2) : Euc 2 × SphereS2 :=
        (pq.1, if b then ⟨sphereS2HemispherePlus pq.2, sphereS2HemispherePlus_mem_sphere _⟩
          else ⟨sphereS2HemisphereMinusOriented pq.2, sphereS2HemisphereMinus_mem_sphere _⟩)
      refine (((hfin_b true).image (mapB true)).union ((hfin_b false).image (mapB false))).subset ?_
      rintro ⟨p, u⟩ ⟨hpL, hEq⟩
      obtain ⟨hp_r1, _⟩ := hWn_T_in_r1 j p u hpL hEq
      obtain ⟨hu_cb, hhemi_eq⟩ := annularSphereTwoHemi_A7_eq_localCore (T j) u
      have hEq' : W_n.wCore p = annularSphereTwoHemi_A7 (T j) (decide (0 ≤ u.1 2)) (sphereLocalCoord4D u) := by
        rw [hhemi_eq]; simpa [annularSphereLocalCoreMap4D, annularLocalCoreMap4D_apply_coord] using hEq
      have hu_eq : (mapB (decide (0 ≤ u.1 2)) (p, sphereLocalCoord4D u)) = (p, u) := by
        refine Prod.ext rfl (Subtype.ext ?_)
        have hc := sphereLocalParam4D_apply_coord u
        unfold sphereLocalParam4D at hc
        by_cases hz : 0 ≤ u.1 2 <;> simp [mapB, hz] at hc ⊢ <;> exact hc
      by_cases hz : 0 ≤ u.1 2
      · left; exact ⟨(p, sphereLocalCoord4D u), ⟨hp_r1, hu_cb, by simpa [hz] using hEq'⟩, by simpa [hz] using hu_eq⟩
      · right; exact ⟨(p, sphereLocalCoord4D u), ⟨hp_r1, hu_cb, by simpa [hz] using hEq'⟩, by simpa [hz] using hu_eq⟩
    · have hemp : {pu : Euc 2 × SphereS2 | pu.1 ∈ parabLens2D ∧ W_n.wCore pu.1 = (T j).core pu.2} = ∅ := by
        ext ⟨p, u⟩; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hpL, hEq⟩; exact hjT (hWn_T_in_r1 j p u hpL hEq).2
      rw [hemp]; exact Set.finite_empty
  -- (b) `{p ∈ parabLens2D | p 1 < 1 - p 0 ^ 2 ∧ W_n.wCore p ∈ G_all}` is finite!
  have hWn_G_below_fin : {p : Euc 2 | p ∈ parabLens2D ∧ p 1 < 1 - p 0 ^ 2 ∧ W_n.wCore p ∈ G_all}.Finite := by
    let S_in : Set (Euc 2) := ⋃ j : G_fin, ⋃ b : Bool, Prod.fst ''
      {pq : Euc 2 × Euc 2 | pq.1 ∈ lensInnerMap W_n.ε '' Metric.closedBall (0 : Euc 2) r₁ ∧
        pq.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ W_n.wCore pq.1 = annularSphereTwoHemi_A7 (G j.1) b pq.2}
    have hSin_fin : S_in.Finite := Set.finite_iUnion fun j => Set.finite_iUnion fun b => by
      let jSurf : Fin B := eSurf.symm (Sum.inr (Sum.inl ⟨j, b⟩))
      have hsurf_eq : surf jSurf = annularSphereTwoHemi_A7 (G j.1) b := by
        dsimp only [surf, jSurf]; rw [eSurf.apply_symm_apply]
      exact (finite_manifold_transverse_intersections (show 2 + 2 = 4 by omega)
        hKin_r1_cpt hU2_n_open ((hKin_r1_int.trans parabLensInt2D_subset_parabLens2D).trans hparab_sub_U2n) hWn_core_sm
        (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (fun _ _ => mem_univ _)
        (annularSphereTwoHemi_A7_contMDiff (G j.1) b).contMDiffOn
        (fun p hp y hy => by rw [← hsurf_eq]; exact hWn_surf jSurf p hp y hy)).image Prod.fst
    let S_slots : Set (Euc 2) := Set.range fun k : Fin W_n.m.natAbs =>
      let s := -(1 / 4 : ℝ) + ((k.1 : ℝ) + 1 / 2) / (2 * (W_n.m.natAbs : ℝ))
      WithLp.toLp 2 ![s, 1 - s ^ 2 - W_n.lam_box]
    have hSslots_fin : S_slots.Finite := Set.finite_range _
    refine (hSin_fin.union hSslots_fin).subset ?_
    rintro p ⟨hpL, hp_lt, hpG⟩
    rcases mem_iUnion.mp hpG with ⟨j, u, huEq⟩
    have hjG : j ∈ G_fin := hGnear_fin.mem_toFinset.mpr ⟨W_n.wCore p, ⟨u, huEq⟩, hWn_core_in_Bwin p hpL⟩
    rcases h3way p hpL with hp_r1 | ⟨v, hv1, hv2, rfl⟩ | h3
    · left
      obtain ⟨hu_cb, hhemi_eq⟩ := annularSphereTwoHemi_A7_eq_localCore (G j) u
      refine mem_iUnion.mpr ⟨⟨j, hjG⟩, mem_iUnion.mpr ⟨decide (0 ≤ u.1 2), (p, sphereLocalCoord4D u), ⟨hp_r1, hu_cb, ?_⟩, rfl⟩⟩
      rw [hhemi_eq]; simpa [annularSphereLocalCoreMap4D, annularLocalCoreMap4D_apply_coord] using huEq.symm
    · exfalso
      exact hWn_band v hv1 hv2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, hjG⟩, ⟨u, huEq⟩⟩)))
    · right
      have hct : W_n.wCore p = CS.Φ_col m_n (collarTwistMap W_n.m W_n.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
        W_n.core_outer_eq_collarTwist p hpL h3
      rw [hct] at huEq
      have hct_th : collarTwistMap W_n.m W_n.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈
          Metric.thickening ρ_c' parabLensBdry4D := hWn_out_th p hpL h3
      have hjY : j = CS.pairY m_n := by
        by_contra hne
        exact Set.disjoint_left.mp (CS.hU_disj_otherG m_n j hne)
          (subset_closure (CS.hΦ_U m_n ⟨_, hth_sub_c hct_th, rfl⟩)) ⟨u, huEq⟩
      subst hjY
      have hp_int : p ∈ parabLensInt2D := by
        refine ⟨?_, ?_, hp_lt⟩
        · by_contra hge
          have h1 : |p 0| = 1 := le_antisymm hpL.1 (not_lt.mp hge)
          have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, h1]; norm_num
          linarith [hpL.2.1, hp_lt]
        · by_contra hle
          have hbot : p 1 = p 0 ^ 2 - 1 := le_antisymm (not_lt.mp hle) hpL.2.1
          have hp0_lt1 : |p 0| < 1 := by
            by_contra hge; have h1 : |p 0| = 1 := le_antisymm hpL.1 (not_lt.mp hge)
            have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, h1]; norm_num
            linarith [hp_lt, hbot, hsq]
          have hct_id : collarTwistMap W_n.m W_n.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) =
              parabSheetF (WithLp.toLp 2 ![p 0, (0 : ℝ)]) := by
            have hp1_le0 : p 1 ≤ 0 := by rw [hbot, ← sq_abs (p 0)]; nlinarith [abs_nonneg (p 0), hp0_lt1]
            unfold collarTwistMap; rw [ite_eq_right (not_lt.mpr (by simpa using hp1_le0))]
            ext i; fin_cases i <;> simp [parabSheetF, hbot]
          rw [hct_id] at huEq
          exact hF_G_avoid_int m_n (p 0) (abs_lt.mp hp0_lt1).1 (abs_lt.mp hp0_lt1).2 ⟨u, huEq⟩
      obtain ⟨q, hqEq⟩ := (hρG_spec m_n).2.2.1 _ (Metric.thickening_mono hρc'_le_G _ hct_th) ⟨u, huEq⟩
      have hslots := (collarTwistMap_core_meet_sheets W_n.m W_n.hlam_pos W_n.hlam_lt hp_int.1 hp_int.2.1 hp_int.2.2).2.mp ⟨q, hqEq⟩
      rcases hslots with ⟨k, hks, hky⟩
      refine ⟨k, ?_⟩
      ext i; fin_cases i <;> simp [hks, hky]
  -- (c) `W_n` avoids all future `CS.Φ_col m' '' parabLensBdry4D`!
  have hWn_fut : ∀ m' : CS.χ, eχ m_n < eχ m' → Disjoint (W_n.wCore '' parabLens2D) (CS.Φ_col m' '' parabLensBdry4D) := by
    intro m' hm'
    rw [Set.disjoint_left]
    rintro _ ⟨p, hpL, rfl⟩ ⟨z', hz', hEq⟩
    have hm'_fut : m' ∈ Fut_fin := hFut_fin.mem_toFinset.mpr
      ⟨hm', W_n.wCore p, ⟨z', hz', hEq⟩, hWn_core_in_Bwin p hpL⟩
    rcases h3way p hpL with hp_r1 | ⟨v, hv1, hv2, rfl⟩ | h3
    · have hmem_curv : CS.Φ_col m' z' ∈ ⋃ c : Fin (N_curv ⟨m', hm'_fut⟩),
          f_curv ⟨m', hm'_fut⟩ c '' K_curv ⟨m', hm'_fut⟩ c := by
        rw [← (hcurv_spec ⟨m', hm'_fut⟩).2.2]; exact ⟨z', hz', rfl⟩
      rcases mem_iUnion.mp hmem_curv with ⟨c, t, htK, htEq⟩
      let cIdx : Fin C_num := eCurv.symm ⟨⟨m', hm'_fut⟩, c⟩
      have hKeq : K_c cIdx = K_curv ⟨m', hm'_fut⟩ c := by dsimp [K_c, cIdx]; rw [eCurv.apply_symm_apply]
      have hfeq : curve cIdx = f_curv ⟨m', hm'_fut⟩ c := by dsimp [curve, cIdx]; rw [eCurv.apply_symm_apply]
      exact hWn_noCurv cIdx p hp_r1 t (hKeq.symm ▸ htK) (by rw [hfeq]; exact hEq.symm.trans htEq.symm)
    · exact hWn_band v hv1 hv2 (Or.inr (mem_iUnion.mpr ⟨⟨m', hm'_fut⟩, ⟨z', hz', hEq⟩⟩))
    · have hct : W_n.wCore p = CS.Φ_col m_n (collarTwistMap W_n.m W_n.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
        W_n.core_outer_eq_collarTwist p hpL h3
      rw [hct] at hEq
      have hne : m_n ≠ m' := fun h => by rw [h] at hm'; exact lt_irrefl _ hm'
      have h1 := subset_closure (CS.hΦ_U m_n ⟨_, hth_sub_c (hWn_out_th p hpL h3), rfl⟩)
      have h2 := subset_closure (CS.hΦ_U m' ⟨z', Metric.self_subset_thickening (CS.hρc_pos m') _ hz', rfl⟩)
      exact Set.disjoint_left.mp (CS.hU_pw hne) h1 (hEq ▸ h2)
  -- (d) `W_n` vs every earlier `prevD k`!
  have hWn_prev_in_r1 : ∀ (k : PrevIdx) (p q : Euc 2), p ∈ parabLens2D → q ∈ parabLens2D →
      W_n.wCore p = (prevD k).W.wCore q → p ∈ lensInnerMap W_n.ε '' Metric.closedBall (0 : Euc 2) r₁ := by
    intro k p q hpL hqL hEq
    have hPrevMem : W_n.wCore p ∈ PrevW_all := mem_iUnion.mpr ⟨k, q, hqL, hEq.symm⟩
    rcases h3way p hpL with hp_r1 | ⟨v, hv1, hv2, rfl⟩ | h3
    · exact hp_r1
    · exact False.elim (hWn_band v hv1 hv2 (Or.inl (Or.inl (Or.inl hPrevMem))))
    · have hct : W_n.wCore p = CS.Φ_col m_n (collarTwistMap W_n.m W_n.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
        W_n.core_outer_eq_collarTwist p hpL h3
      rw [hct] at hPrevMem
      exact False.elim (Set.disjoint_left.mp hth_disj_PrevW ⟨_, hWn_out_th p hpL h3, rfl⟩ hPrevMem)
  refine ⟨⟨ρ_c', hρc'_pos, hρc'_le_G, W_n, hWn_disj_F, hWn_T_int, hWn_T_trans, hWn_T_fin,
      hWn_G_below_fin, hWn_fut, hWn_diam⟩, fun k => ?_⟩
  have htr_k : ∀ q ∈ lensInnerMap W_n.ε '' Metric.closedBall (0 : Euc 2) r₁, ∀ p ∈ parabLens2D,
      IsManifoldTransverseAt 4 W_n.wCore (prevD k).W.wCore q p := by
    intro q hq_r1 p hpL
    rcases mem_iUnion.mp ((hcov_spec k).2.2.2 hpL) with ⟨a, ha_ball⟩
    let jSurf : Fin B := eSurf.symm (Sum.inr (Sum.inr ⟨k, a⟩))
    have hsurf_eq : surf jSurf = s_cov k a := by dsimp only [surf, jSurf]; rw [eSurf.apply_symm_apply]
    have hw_cb : (r_cov k a)⁻¹ • (p - c_cov k a) ∈ Metric.closedBall (0 : Euc 2) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ((hcov_spec k).1 a),
        inv_mul_le_iff₀ ((hcov_spec k).1 a), mul_one]
      exact (by simpa [Metric.mem_ball, dist_eq_norm] using ha_ball : ‖p - c_cov k a‖ < r_cov k a).le
    have htr := hWn_surf jSurf q hq_r1 ((r_cov k a)⁻¹ • (p - c_cov k a)) hw_cb
    rw [hsurf_eq] at htr
    exact isManifoldTransverseAt_whitney_of_patch_A7 (prevD k).W ((hcov_spec k).1 a) ((hcov_spec k).2.2.1 a)
      hpL ha_ball htr
  have hfin_k : {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ (prevD k).W.wCore pq.1 = W_n.wCore pq.2}.Finite := by
    have hU2_k_open : IsOpen ((fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) ⁻¹'
        Metric.thickening (prevD k).W.r_W parabLens4D) :=
      Metric.isOpen_thickening.preimage euc2_core_to_euc4_cd_A7.continuous
    have hWk_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (prevD k).W.wCore
        ((fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) ⁻¹'
          Metric.thickening (prevD k).W.r_W parabLens4D) :=
      (prevD k).W.contMDiffOn_Ψ.comp euc2_core_to_euc4_cd_A7.contMDiff.contMDiffOn fun _ hz => hz
    have hfin_sw := finite_manifold_transverse_intersections (show 2 + 2 = 4 by omega)
      hKin_r1_cpt hU2_n_open ((hKin_r1_int.trans parabLensInt2D_subset_parabLens2D).trans hparab_sub_U2n) hWn_core_sm
      isCompact_parabLens2D hU2_k_open
      (fun p hp => Metric.self_subset_thickening (prevD k).W.hrW_pos parabLens4D ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩)
      hWk_sm htr_k
    refine (hfin_sw.image Prod.swap).subset ?_
    rintro ⟨p, q⟩ ⟨hpL, hqL, hEq⟩
    exact ⟨(q, p), ⟨hWn_prev_in_r1 k q p hqL hpL hEq.symm, hpL, hEq.symm⟩, rfl⟩
  refine ⟨hfin_k, fun p hpL q hqL hEq hT => ?_⟩
  rcases mem_iUnion.mp hT with ⟨j, u, huEq⟩
  have hjT : j ∈ T_fin := hTnear_fin.mem_toFinset.mpr ⟨W_n.wCore q, ⟨u, huEq.trans hEq⟩, hWn_core_in_Bwin q hqL⟩
  have hq_r1 := hWn_prev_in_r1 k q p hqL hpL hEq.symm
  exact hWn_noP q hq_r1 (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨⟨j, hjT⟩, (p, u), ⟨hpL, huEq.symm⟩, hEq⟩⟩)

/-- Constructs `InductiveWhitneyFamily_A7` by strong recursion over `eχ : CS.χ ↪ ℕ`. -/
theorem exists_inductive_whitney_family_A7
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {ι κ : Type} {perm : ι ≃ κ}
    {F : ι → AnnularCInfFramedSphere M ∅} {G : κ → AnnularCInfFramedSphere M ∅}
    {Obs_avoid : Set M} {r : M → HalfLine} {C_sph : ℝ}
    (CS : DualCollarSystem_A7 orient perm F G Obs_avoid r C_sph)
    (T : κ → AnnularCInfFramedSphere M ∅)
    (hr_prop : IsProperMap r) (hCsph_nn : 0 ≤ C_sph)
    (hF_lf : LocallyFinite (fun i => Set.range (F i).core))
    (hG_lf : LocallyFinite (fun j => Set.range (G j).core))
    (hT_lf : LocallyFinite (fun j => Set.range (T j).core))
    (hG_inj : ∀ j, Function.Injective (G j).core)
    (hT_sub_obs : (⋃ j, Set.range (T j).core) ⊆ Obs_avoid)
    (hF_G_avoid_int : ∀ m (s : ℝ), -1 < s → s < 1 →
      CS.Φ_col m (parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)])) ∉ Set.range (G (CS.pairY m)).core)
    {C_fill : ℝ} (hCfill_nn : 0 ≤ C_fill)
    (hfill_complF : ∀ γ : C(BoundaryS1, M), (∀ z : BoundaryS1, γ z ∉ ⋃ i, Set.range (F i).core) →
      ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = γ z) ∧
        (∀ u : ClosedD2, D u ∉ ⋃ i, Set.range (F i).core) ∧
        (∀ u : ClosedD2, ∃ z : BoundaryS1, dist (r (D u)) (r (γ z)) ≤ C_fill)) :
    let c_loop : ℝ := 4 * C_sph + 3
    let c_fill : ℝ := 2 * C_fill + c_loop
    let c_W_rad : ℝ := 8 * (8 * c_fill)
    let δ_W : ControlRadius := ControlRadius.const c_W_rad (by dsimp [c_W_rad, c_fill, c_loop]; positivity)
    Nonempty (InductiveWhitneyFamily_A7 CS T δ_W (c_W_rad + 2 * C_sph + 1)) := by
  classical
  let c_loop : ℝ := 4 * C_sph + 3
  have hc_loop : 0 < c_loop := by dsimp [c_loop]; linarith
  let c_fill : ℝ := 2 * C_fill + c_loop
  have hc_fill : 0 < c_fill := by dsimp [c_fill]; linarith
  let c_1 : ℝ := 8 * c_fill
  have hc_1 : 0 < c_1 := by dsimp [c_1]; positivity
  let c_W_rad : ℝ := 8 * c_1
  have hc_W_rad : 0 < c_W_rad := by dsimp [c_W_rad]; positivity
  let δ_loop : ControlRadius := ControlRadius.const c_loop hc_loop
  let δ_fill : ControlRadius := ControlRadius.const c_fill hc_fill
  let δ_W : ControlRadius := ControlRadius.const c_W_rad hc_W_rad
  let C_W : ℝ := c_W_rad + 2 * C_sph + 1
  have h1c : IsDeltaEtaOneConnected (fun x : {y : M // y ∉ ⋃ i, Set.range (F i).core} => r x.1) δ_loop δ_fill :=
    isDeltaEtaOneConnected_of_const_fill_A7 hCfill_nn hc_loop hc_fill le_rfl hfill_complF
  have hρG_ex (m : CS.χ) := exists_shrunk_collar_Gtop_exclusivity_A7 CS hG_inj hF_G_avoid_int m
  let ρ_G (m : CS.χ) : ℝ := Classical.choose (hρG_ex m)
  have hρG_spec (m : CS.χ) := Classical.choose_spec (hρG_ex m)
  have : Countable CS.χ := CS.hχ_cnt
  obtain ⟨eχ, heχ_inj⟩ := Countable.exists_injective_nat CS.χ
  let optM (n : ℕ) : Option CS.χ := if h : ∃ m : CS.χ, eχ m = n then some h.choose else none
  have hoptM_some : ∀ m : CS.χ, optM (eχ m) = some m := fun m => by
    have hex : ∃ m' : CS.χ, eχ m' = eχ m := ⟨m, rfl⟩
    dsimp only [optM]; rw [dite_eq_left hex]; exact congrArg some (heχ_inj hex.choose_spec)
  have hoptM_eq : ∀ {n : ℕ} {m : CS.χ}, optM n = some m → eχ m = n := fun {n m} h => by
    dsimp only [optM] at h
    by_cases hex : ∃ m' : CS.χ, eχ m' = n
    · rw [dite_eq_left hex] at h
      have hm : hex.choose = m := Option.some.inj h
      rw [← hm]; exact hex.choose_spec
    · rw [dite_eq_right hex] at h; cases h
  -- Single-step extension `WhitneyPrefix_A7 n → WhitneyPrefix_A7 (n + 1)`
  have hstep : ∀ (n : ℕ) (P : WhitneyPrefix_A7 CS T eχ optM ρ_G δ_W C_W n),
      ∃ P' : WhitneyPrefix_A7 CS T eχ optM ρ_G δ_W C_W (n + 1),
        ∀ (k : Fin n) (m : CS.χ) (hm : optM k.1 = some m), P'.disc k.castSucc m hm = P.disc k m hm := by
    intro n P
    cases hopt : optM n with
    | none =>
      let disc' : ∀ k : Fin (n + 1), ∀ m : CS.χ, optM k.1 = some m → WhitneyDiscAt_A7 CS T eχ ρ_G δ_W C_W m :=
        fun k m hm => Fin.lastCases (fun hm' => by simp [hopt] at hm') (fun k' hm' => P.disc k' m hm') k hm
      have hdisc'_cast : ∀ (k : Fin n) (m : CS.χ) (hm : optM k.1 = some m), disc' k.castSucc m hm = P.disc k m hm :=
        fun k m hm => by simp [disc']
      have hdisc'_lt : ∀ (k : Fin (n + 1)) (hk : k.1 < n) (m : CS.χ) (hm : optM k.1 = some m),
          disc' k m hm = P.disc ⟨k.1, hk⟩ m hm := fun k hk m hm => by
        cases k using Fin.lastCases with
        | last => exact False.elim (lt_irrefl n hk)
        | cast k' => exact hdisc'_cast k' m hm
      refine ⟨{
        disc := disc'
        hcross_fin := fun k₁ k₂ h12 m₁ m₂ hm₁ hm₂ => by
          have hk₂ : k₂.1 < n := by
            by_contra hge; have := k₂.2; have heq : k₂.1 = n := by omega
            rw [heq, hopt] at hm₂; exact Option.some_ne_none m₂ hm₂.symm
          have hk₁ : k₁.1 < n := lt_trans h12 hk₂
          rw [hdisc'_lt k₁ hk₁ m₁ hm₁, hdisc'_lt k₂ hk₂ m₂ hm₂]
          exact P.hcross_fin ⟨k₁.1, hk₁⟩ ⟨k₂.1, hk₂⟩ h12 m₁ m₂ hm₁ hm₂
        hcross_disj_T := fun k₁ k₂ h12 m₁ m₂ hm₁ hm₂ => by
          have hk₂ : k₂.1 < n := by
            by_contra hge; have := k₂.2; have heq : k₂.1 = n := by omega
            rw [heq, hopt] at hm₂; exact Option.some_ne_none m₂ hm₂.symm
          have hk₁ : k₁.1 < n := lt_trans h12 hk₂
          rw [hdisc'_lt k₁ hk₁ m₁ hm₁, hdisc'_lt k₂ hk₂ m₂ hm₂]
          exact P.hcross_disj_T ⟨k₁.1, hk₁⟩ ⟨k₂.1, hk₂⟩ h12 m₁ m₂ hm₁ hm₂ }, hdisc'_cast⟩
    | some m_n =>
      have hm_n_idx : eχ m_n = n := hoptM_eq hopt
      let PrevIdx := {k : Fin n // (optM k.1).isSome}
      let prevM (k : PrevIdx) : CS.χ := Option.get (optM k.1.1) k.2
      have hprev_eq (k : PrevIdx) : optM k.1.1 = some (prevM k) := (Option.some_get k.2).symm
      have hprev_lt (k : PrevIdx) : eχ (prevM k) < eχ m_n := by rw [hoptM_eq (hprev_eq k), hm_n_idx]; exact k.1.2
      let prevD (k : PrevIdx) := P.disc k.1 (prevM k) (hprev_eq k)
      obtain ⟨Dn, hDn_prev⟩ :=
        exists_next_whitney_disc_A7 CS T hr_prop hCsph_nn hF_lf hG_lf hT_lf hT_sub_obs hF_G_avoid_int
          hc_loop hc_fill hc_1 hc_W_rad rfl (by dsimp [c_fill]; linarith) rfl rfl h1c eχ ρ_G hρG_spec
          m_n prevM hprev_lt prevD
      have hprev_core_eq : ∀ (k : Fin n) (m : CS.χ) (hm : optM k.1 = some m),
          ∃ pk : PrevIdx, (P.disc k m hm).W.wCore = (prevD pk).W.wCore := by
        intro k m hm
        let pk : PrevIdx := ⟨k, by simp [hm]⟩
        have hpm : prevM pk = m := by dsimp [prevM, pk]; rw [Option.get_of_eq_some _ hm]
        refine ⟨pk, ?_⟩
        dsimp only [prevD]
        have h1 : ∀ (m' : CS.χ) (hm' : optM k.1 = some m'), m' = m → (P.disc k m hm).W.wCore = (P.disc k m' hm').W.wCore := by
          intro m' hm' hEq; subst hEq; rfl
        exact h1 (prevM pk) (hprev_eq pk) hpm
      let disc' : ∀ k : Fin (n + 1), ∀ m : CS.χ, optM k.1 = some m → WhitneyDiscAt_A7 CS T eχ ρ_G δ_W C_W m :=
        fun k m hm => Fin.lastCases (fun hm' => by
          have hmeq : m = m_n := Option.some.inj (hm'.symm.trans hopt); subst hmeq; exact Dn)
          (fun k' hm' => P.disc k' m hm') k hm
      have hdisc'_cast : ∀ (k : Fin n) (m : CS.χ) (hm : optM k.1 = some m), disc' k.castSucc m hm = P.disc k m hm :=
        fun k m hm => by simp [disc']
      have hdisc'_lt : ∀ (k : Fin (n + 1)) (hk : k.1 < n) (m : CS.χ) (hm : optM k.1 = some m),
          disc' k m hm = P.disc ⟨k.1, hk⟩ m hm := fun k hk m hm => by
        cases k using Fin.lastCases with
        | last => exact False.elim (lt_irrefl n hk)
        | cast k' => exact hdisc'_cast k' m hm
      have hdisc'_last : ∀ (hm : optM (Fin.last n).1 = some m_n), disc' (Fin.last n) m_n hm = Dn :=
        fun hm => by simp [disc']
      refine ⟨{
        disc := disc'
        hcross_fin := fun k₁ k₂ h12 m₁ m₂ hm₁ hm₂ => by
          by_cases hk₂ : k₂.1 < n
          · have hk₁ : k₁.1 < n := lt_trans h12 hk₂
            rw [hdisc'_lt k₁ hk₁ m₁ hm₁, hdisc'_lt k₂ hk₂ m₂ hm₂]
            exact P.hcross_fin ⟨k₁.1, hk₁⟩ ⟨k₂.1, hk₂⟩ h12 m₁ m₂ hm₁ hm₂
          · have hk₂_val : k₂.1 = n := by have := k₂.2; omega
            have hk₂_eq : k₂ = Fin.last n := Fin.ext (by simp [hk₂_val])
            have hk₁ : k₁.1 < n := by omega
            subst hk₂_eq
            have hm₂_eq : m₂ = m_n := Option.some.inj (hm₂.symm.trans hopt)
            subst hm₂_eq
            obtain ⟨pk, hpk_eq⟩ := hprev_core_eq ⟨k₁.1, hk₁⟩ m₁ hm₁
            rw [hdisc'_lt k₁ hk₁ m₁ hm₁, hdisc'_last hm₂, hpk_eq]
            exact (hDn_prev pk).1
        hcross_disj_T := fun k₁ k₂ h12 m₁ m₂ hm₁ hm₂ => by
          by_cases hk₂ : k₂.1 < n
          · have hk₁ : k₁.1 < n := lt_trans h12 hk₂
            rw [hdisc'_lt k₁ hk₁ m₁ hm₁, hdisc'_lt k₂ hk₂ m₂ hm₂]
            exact P.hcross_disj_T ⟨k₁.1, hk₁⟩ ⟨k₂.1, hk₂⟩ h12 m₁ m₂ hm₁ hm₂
          · have hk₂_val : k₂.1 = n := by have := k₂.2; omega
            have hk₂_eq : k₂ = Fin.last n := Fin.ext (by simp [hk₂_val])
            have hk₁ : k₁.1 < n := by omega
            subst hk₂_eq
            have hm₂_eq : m₂ = m_n := Option.some.inj (hm₂.symm.trans hopt)
            subst hm₂_eq
            obtain ⟨pk, hpk_eq⟩ := hprev_core_eq ⟨k₁.1, hk₁⟩ m₁ hm₁
            rw [hdisc'_lt k₁ hk₁ m₁ hm₁, hdisc'_last hm₂, hpk_eq]
            exact (hDn_prev pk).2 }, hdisc'_cast⟩
  let Fseq : ∀ n : ℕ, WhitneyPrefix_A7 CS T eχ optM ρ_G δ_W C_W n :=
    Nat.rec ⟨fun k => k.elim0, fun k₁ => k₁.elim0, fun k₁ => k₁.elim0⟩ (fun n Pn => Classical.choose (hstep n Pn))
  have hFseq_coh : ∀ (n : ℕ) (k : Fin n) (m : CS.χ) (hm : optM k.1 = some m),
      (Fseq (n + 1)).disc k.castSucc m hm = (Fseq n).disc k m hm := fun n =>
    Classical.choose_spec (hstep n (Fseq n))
  have hFseq_le : ∀ {a b : ℕ} (hab : a ≤ b) (j : ℕ) (hj : j < a) (m : CS.χ) (hm : optM j = some m),
      (Fseq b).disc ⟨j, lt_of_lt_of_le hj hab⟩ m hm = (Fseq a).disc ⟨j, hj⟩ m hm := by
    intro a b hab
    induction hab with
    | refl => intro j hj m hm; rfl
    | @step b' hab' ih =>
      intro j hj m hm
      exact (hFseq_coh b' ⟨j, lt_of_lt_of_le hj hab'⟩ m hm).trans (ih j hj m hm)
  let D_final (m : CS.χ) := (Fseq (eχ m + 1)).disc (Fin.last (eχ m)) m (hoptM_some m)
  have hD_final_eq : ∀ {b : ℕ} (m : CS.χ) (hb : eχ m < b),
      (Fseq b).disc ⟨eχ m, hb⟩ m (hoptM_some m) = D_final m := fun {b} m hb =>
    hFseq_le (Nat.succ_le_of_lt hb) (eχ m) (Nat.lt_succ_self _) m (hoptM_some m)
  have hW_lf : LocallyFinite (fun m => (D_final m).W.Ψ_W '' Metric.thickening (D_final m).W.r_W parabLens4D) :=
    locallyFinite_of_proper_bound_A7 hr_prop CS.hU_lf hc_W_rad.le fun m z hz => by
      have hp1_bdry : (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] : Euc4) ∈ parabLensBdry4D :=
        ⟨rfl, rfl, by norm_num, Or.inl (by norm_num)⟩
      have hw1_mem : (D_final m).W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) ∈
          (D_final m).W.Ψ_W '' Metric.thickening (D_final m).W.r_W parabLens4D :=
        ⟨_, Metric.self_subset_thickening (D_final m).W.hrW_pos parabLens4D ⟨rfl, rfl, by norm_num, by norm_num, by norm_num⟩, rfl⟩
      have hw1_eq : (D_final m).W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) =
          CS.Φ_col m (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) := by
        rw [(D_final m).W.eq_topTwist_near_bdry _ (Metric.self_subset_thickening (D_final m).W.hrtop_pos _ hp1_bdry),
          topTwistDiffeo_fixes_parabLensBdry4D (D_final m).W.m hp1_bdry]
      refine ⟨CS.Φ_col m (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]),
        subset_closure (CS.hΦ_U m ⟨_, Metric.self_subset_thickening (CS.hρc_pos m) _ hp1_bdry, rfl⟩), ?_⟩
      rw [← hw1_eq]
      exact ((D_final m).W.small z hz _ hw1_mem).le
  exact ⟨{
    ρ_c' := fun m => (D_final m).ρ
    hρc'_pos := fun m => (D_final m).hρ_pos
    hρc'_le := fun m => (D_final m).hρ_le.trans (hρG_spec m).2.1
    W := fun m => (D_final m).W
    hW_int_disj_F := fun m i => Disjoint.mono_right (subset_iUnion (fun i' => Set.range (F i').core) i) (D_final m).hdisj_F
    hW_T_int := fun m => (D_final m).hT_int
    hW_T_trans := fun m => (D_final m).hT_trans
    hW_T_fin := fun m => (D_final m).hT_fin
    hW_G_below_fin := fun m => (D_final m).hG_below_fin
    hW_cross_fin := fun m₁ m₂ hne => by
      rcases lt_or_gt_of_ne (fun h => hne (heχ_inj h)) with hlt | hgt
      · have h1 := (Fseq (eχ m₂ + 1)).hcross_fin ⟨eχ m₁, Nat.lt_succ_of_lt hlt⟩ (Fin.last (eχ m₂)) hlt m₁ m₂ (hoptM_some m₁) (hoptM_some m₂)
        rw [hD_final_eq m₁ (Nat.lt_succ_of_lt hlt)] at h1
        exact h1
      · have h1 := (Fseq (eχ m₁ + 1)).hcross_fin ⟨eχ m₂, Nat.lt_succ_of_lt hgt⟩ (Fin.last (eχ m₁)) hgt m₂ m₁ (hoptM_some m₂) (hoptM_some m₁)
        rw [hD_final_eq m₂ (Nat.lt_succ_of_lt hgt)] at h1
        refine (h1.image Prod.swap).subset ?_
        rintro ⟨p, q⟩ ⟨hp, hq, hEq⟩; exact ⟨(q, p), ⟨hq, hp, hEq.symm⟩, rfl⟩
    hW_cross_disj_T := fun m₁ m₂ hne p hp q hq hEq => by
      rcases lt_or_gt_of_ne (fun h => hne (heχ_inj h)) with hlt | hgt
      · have h1 := (Fseq (eχ m₂ + 1)).hcross_disj_T ⟨eχ m₁, Nat.lt_succ_of_lt hlt⟩ (Fin.last (eχ m₂)) hlt m₁ m₂ (hoptM_some m₁) (hoptM_some m₂)
        rw [hD_final_eq m₁ (Nat.lt_succ_of_lt hlt)] at h1
        exact h1 p hp q hq hEq
      · have h1 := (Fseq (eχ m₁ + 1)).hcross_disj_T ⟨eχ m₂, Nat.lt_succ_of_lt hgt⟩ (Fin.last (eχ m₁)) hgt m₂ m₁ (hoptM_some m₂) (hoptM_some m₁)
        rw [hD_final_eq m₂ (Nat.lt_succ_of_lt hgt)] at h1
        rw [hEq]; exact h1 q hq p hp hEq.symm
    hW_diam := fun m => (D_final m).hdiam
    hW_lf := hW_lf }⟩

end InductiveWhitneyFamily

#print axioms exists_smooth_cover_whitney_core_A7
#print axioms exists_smooth_curves_whitney_bdry_A7
#print axioms exists_shrunk_collar_Gtop_exclusivity_A7
#print axioms exists_inductive_whitney_family_A7

end Poincare4DModern.Outer
