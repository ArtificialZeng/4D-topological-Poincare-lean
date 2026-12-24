import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2A_ShellAndSmoothHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step D — Module 03D1B: `C⁰`-Close `(c, L)`-Shell Re-Smoothing & Radial `SmoothCap4D` Compression
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03D1B_C0CloseShellResmooth4D`)

Exports two clean, standalone engines for Step D (`03D2B` / `03D2C`):
1. **`v6attack_resmooth_tubed_whitney_band_margin_shell_c0`**:
   Upgrades `03D2A`'s `v6attack_resmooth_tubed_whitney_band_margin_shell` (`c = 9/20, L = 1/12` or
   any `2 * c + c * L ≤ 1`) with arbitrary `δ_C0 > 0` and literal pointwise `C⁰`-closeness
   `∀ p ∈ parabLens2D, dist (W.wCore p) (f_core p) < δ_C0` — transferring Step C's height-cut
   separation (`#55`) directly to `W.wCore` with zero extra hypotheses on `f_core`!
2. **`v6attack_radial_compress_euc2`** & **`v6attack_radial_compress_cap_4d`**:
   Explicit `C^∞` radial diffeomorphism `φ_R : Euc 2 ≃_∞ Euc 2` (fixing `{‖x‖ ≥ (1 + R)/2}` and
   acting as `(1 / (4 * R)) • id` on `closedBall 0 R`) + induced `SmoothCap4D b` reparameterization
   pulling ALL hits in `closedBall 0 R` strictly inside `ball 0 (1 / 2)` while preserving
   `Set.range framing`, `Set.range core`, `doublePoints.Finite`, and `manifoldTransverseSign4D`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace unitInterval
open Set Filter Topology
open Poincare4DModern.DiffTop Poincare4DModern.Outer

namespace Poincare4DModern.Core

section C0CloseShellResmooth

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma v6_euc2_core_to_euc4_contDiff :
    ContDiff ℝ ∞ (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) := by
  have hpi : ContDiff ℝ ∞ (fun p : Euc 2 => fun k : Fin 4 => (![(0 : ℝ), p 0, p 1, 0] : Fin 4 → ℝ) k) := by
    rw [contDiff_pi]; intro k; fin_cases k
    · exact contDiff_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · exact contDiff_const
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

private lemma v6_parabLensBdry2D_sub {q : Euc 2} (hq : q ∈ parabLensBdry2D) : q ∈ parabLens2D := by
  have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0), hq.1]
  refine ⟨hq.1, ?_, ?_⟩
  · rcases hq.2 with h | h <;> linarith
  · rcases hq.2 with h | h <;> linarith

private lemma v6_dist_euc2_core_to_euc4 (p q : Euc 2) :
    dist (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) =
      dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) - WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]‖ ^ 2 =
      ‖p - q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp
  nlinarith [norm_nonneg ((WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) - WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]),
    norm_nonneg (p - q)]

set_option maxHeartbeats 800000 in
/-- **Pointwise `C⁰`-Close Parametric `(c, L)`-Shell Band-Margin Tight Re-Smoothing**:
Upgrades `v6attack_resmooth_tubed_whitney_band_margin_shell` (`03D2A`) with literal pointwise
`∀ p ∈ parabLens2D, dist (W.wCore p) (f_core p) < δ_C0`! -/
theorem v6attack_resmooth_tubed_whitney_band_margin_shell_c0
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {K_full : Set M} (hK_full : IsClosed K_full)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_full)
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {f_core : Euc 2 → M}
    (hf_cont : ContinuousOn f_core parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f_core '' parabLens2D) K_full)
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < c * η_r2W (r p₀))
    {δ_C0 : ℝ} (hδC0 : 0 < δ_C0)
    {Q : Set M} (hQ_closed : IsClosed Q)
    (hQ_col_clear : ∀ p ∈ parabLensInt2D,
      (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4) ∈ Metric.thickening ρ_c parabLensBdry4D →
      Φ_col (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]) ∉ Q)
    {B_pr : ℕ} {surf : Fin B_pr → Euc 2 → M}
    (hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {C_pr : ℕ} {K_c : Fin C_pr → Set (Euc 1)} {curve : Fin C_pr → Euc 1 → M}
    (hKc_cpt : ∀ c_idx, IsCompact (K_c c_idx))
    (hcurve_sm : ∀ c_idx, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c_idx)) :
    ∃ (W : FramedWhitneyDiscOnCollar4D r η_r2W K_full ρ_c Φ_col) (τ : ℝ),
      (∀ y ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D,
        dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
      1 - W.ε ^ 2 / 4 < τ ∧ τ < 1 - W.ε ^ 2 / 8 ∧
      34 * W.lam_box < (3 / 4 : ℝ) * W.ε ∧ 81 * W.lam_box < ρ_c / 8 ∧
      (∀ j : Fin B_pr, ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ,
        ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore (surf j) p u) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ, W.wCore p ∉ P_pts) ∧
      (∀ c_idx : Fin C_pr, ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ,
        ∀ s ∈ K_c c_idx, W.wCore p ≠ curve c_idx s) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8),
        p ∉ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ → W.wCore p ∉ Q) ∧
      (∀ p ∈ parabLens2D, p ∉ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) →
        collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]) ∈
          Metric.thickening ρ_c parabLensBdry4D) ∧
      (∀ p ∈ parabLens2D, dist (W.wCore p) (f_core p) < δ_C0) := by
  classical
  -- Step 1: Extract uniform continuity moduli on compact `parabLens2D`, `ClosedD2`, `cthickening (ρ_c/2) parabLensBdry4D`.
  have hf_uc := isCompact_parabLens2D.uniformContinuousOn_of_continuous hf_cont
  obtain ⟨η_f, hηf0, hηf⟩ := Metric.uniformContinuousOn_iff.mp hf_uc (δ_C0 / 6) (by positivity)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hparam_uc := CompactSpace.uniformContinuous_of_continuous close3LensFillParam_continuous
  obtain ⟨η_u, hηu0, hηu⟩ := Metric.uniformContinuous_iff.mp hparam_uc (η_f / 2) (by positivity)
  let K_cth : Set Euc4 := Metric.cthickening (ρ_c / 2) parabLensBdry4D
  have hKcth_sub : K_cth ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.cthickening_subset_thickening' (by positivity) (by linarith) parabLensBdry4D
  have hKcth_cpt : IsCompact K_cth := isCompact_parabLensBdry4D.cthickening
  have hΦ_uc := hKcth_cpt.uniformContinuousOn_of_continuous (hΦ_sm.continuousOn.mono hKcth_sub)
  obtain ⟨η_Φ, hηΦ0, hηΦ⟩ := Metric.uniformContinuousOn_iff.mp hΦ_uc (δ_C0 / 6) (by positivity)
  -- Step 2: Choose tiny `ε`, `r_s`, `lam_max` from these moduli.
  let ε : ℝ := min (min (ρ_c / 64) (1 / 32)) (min (min (η_f / 64) (η_Φ / 64)) (η_u / 8))
  have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by norm_num))
    (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  have hε_le : ε ≤ min (ρ_c / 64) (1 / 32) := min_le_left _ _
  have hε_rho : ε ≤ ρ_c / 64 := hε_le.trans (min_le_left _ _)
  have hε_32 : ε ≤ 1 / 32 := hε_le.trans (min_le_right _ _)
  have hε_ηf : ε ≤ η_f / 64 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_ηΦ : ε ≤ η_Φ / 64 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_ηu : ε ≤ η_u / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let r_s : ℝ := max (1 / 2 : ℝ) (1 - min (η_u / 4) (1 / 4))
  have hrs_ge : (1 / 2 : ℝ) ≤ r_s := le_max_left _ _
  have hrs0 : 0 < r_s := by linarith
  have hrs1 : r_s < 1 := max_lt (by norm_num) (by linarith [lt_min (by positivity : 0 < η_u / 4) (by norm_num : (0 : ℝ) < 1 / 4)])
  have h1mrs_le : 1 - r_s ≤ η_u / 4 := by
    have : 1 - min (η_u / 4) (1 / 4) ≤ r_s := le_max_right _ _
    have hml : min (η_u / 4) (1 / 4) ≤ η_u / 4 := min_le_left _ _
    linarith
  let lam_max : ℝ := min (η_Φ / 200) (ρ_c / 1024)
  have hlam_max0 : 0 < lam_max := lt_min (by positivity) (by positivity)
  -- Step 3: Build `D_bdry`, thin boundary homotopy `H_hom`, and split-radius `D_in`.
  let R : ℝ := η_r2W (r p₀)
  have hR_pos : 0 < R := η_r2W.pos (r p₀)
  let D_diam : ℝ := 2 * c * R
  have hD_pos : 0 < D_diam := by positivity
  let K_shell : Set M := {y : M | c * R ≤ dist (r p₀) (r y)}
  have hKtot_cl : IsClosed (K_full ∪ K_shell) :=
    hK_full.union (isClosed_le continuous_const (continuous_const.dist hr))
  let D_bdry : C(ClosedD2, M) :=
    ⟨fun w => f_core (close3LensFillParam w),
      hf_cont.comp_continuous close3LensFillParam_continuous close3LensFillParam_mem⟩
  have hDbdry_bdy : ∀ z : BoundaryS1, D_bdry (boundaryS1ToD2 z) =
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), close3ParabLensBdryParam z 0, close3ParabLensBdryParam z 1, 0]) := fun z => by
    change f_core (close3LensFillParam (boundaryS1ToD2 z)) = _
    rw [close3LensFillParam_boundary z]
    exact hf_bdry _ (close3ParabLensBdryParam_mem z)
  have hDbdry_sub : Set.range D_bdry ⊆ f_core '' parabLens2D := by
    rintro _ ⟨w, rfl⟩; exact ⟨close3LensFillParam w, close3LensFillParam_mem w, rfl⟩
  have hDbdry_shell : ∀ y ∈ Set.range D_bdry, dist (r p₀) (r y) < c * R := by
    intro y hy; rcases hDbdry_sub hy with ⟨p, hp, rfl⟩; exact hf_shell p hp
  have hDbdry_disj : Disjoint (Set.range D_bdry) (K_full ∪ K_shell) := by
    rw [Set.disjoint_left]; intro y hy hK
    rcases hK with hKf | hKs
    · exact Set.disjoint_left.mp hf_disj (hDbdry_sub hy) hKf
    · exact not_lt_of_ge hKs (hDbdry_shell y hy)
  have hΦ_disj_tot : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_full ∪ K_shell) := by
    rw [Set.disjoint_left]; intro y hy hK
    rcases hK with hKf | hKs
    · exact Set.disjoint_left.mp hΦ_disj hy hKf
    · exact not_lt_of_ge hKs (hΦ_shell y hy)
  let r_cut : ℝ := 1 - ε ^ 2 / 2
  have hrcut_pos : 0 < r_cut := by dsimp [r_cut]; nlinarith [hε0, hε_32]
  have hrcut_gt_half : (1 / 2 : ℝ) < r_cut := by dsimp [r_cut]; nlinarith [hε0, hε_32]
  let q_in : BoundaryS1 → Euc 2 := fun z => lensInnerMap ε (r_cut • (z.1 : Euc 2))
  have hqin_cont : Continuous q_in := by
    have hsc : Continuous (fun z : BoundaryS1 => r_cut • (z.1 : Euc 2)) :=
      (continuous_const : Continuous fun _ : BoundaryS1 => r_cut).smul continuous_subtype_val
    refine (lensInnerMap_contDiffOn hε0).continuousOn.comp_continuous hsc fun z => ?_
    have hn : ‖r_cut • (z.1 : Euc 2)‖ = r_cut := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrcut_pos, norm_eq_one_of_boundaryS1 z, mul_one]
    have h0 : |(r_cut • (z.1 : Euc 2)) 0| ≤ r_cut :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r_cut • (z.1 : Euc 2)) (0 : Fin 2)) hn.le
    change (r_cut • (z.1 : Euc 2)) 0 ^ 2 < 1 + ε ^ 2
    rw [← sq_abs]
    have h0_lt1 : |(r_cut • (z.1 : Euc 2)) 0| < 1 := lt_of_le_of_lt h0 (by dsimp [r_cut]; nlinarith [hε0])
    nlinarith only [h0_lt1, abs_nonneg ((r_cut • (z.1 : Euc 2)) 0), hε0]
  let h2d : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (1 - (p.1 : ℝ)) • q_in p.2 + (p.1 : ℝ) • close3ParabLensBdryParam p.2
  have hh2d_cont : Continuous h2d :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hqin_cont.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (close3ParabLensBdryParam_continuous.comp continuous_snd))
  let h4d : unitInterval × BoundaryS1 → Euc4 := fun p =>
    WithLp.toLp 2 ![(0 : ℝ), h2d p 0, h2d p 1, 0]
  have hh4d_dist_qb : ∀ p : unitInterval × BoundaryS1,
      dist (h4d p) (WithLp.toLp 2 ![(0 : ℝ), close3ParabLensBdryParam p.2 0, close3ParabLensBdryParam p.2 1, 0]) <
        16 * ε := fun p => by
    rw [v6_dist_euc2_core_to_euc4, dist_eq_norm]
    have hsub : h2d p - close3ParabLensBdryParam p.2 = (1 - (p.1 : ℝ)) • (q_in p.2 - close3ParabLensBdryParam p.2) := by
      dsimp only [h2d]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.1.2.2)]
    have hlt := close3_dist_lensInnerMap_bdryParam_lt hε0 hε_32 p.2
    rw [dist_eq_norm] at hlt
    have h1mt : 1 - (p.1 : ℝ) ≤ 1 := by linarith [p.1.2.1]
    have h1 := mul_le_mul_of_nonneg_right h1mt (norm_nonneg (q_in p.2 - close3ParabLensBdryParam p.2))
    rw [one_mul] at h1
    linarith [h1, hlt, hε0]
  have hh4d_mem_cth : ∀ p : unitInterval × BoundaryS1, h4d p ∈ K_cth := fun p => by
    have hqb := close3ParabLensBdryParam_mem p.2
    refine Metric.thickening_subset_cthickening (ρ_c / 2) parabLensBdry4D ?_
    exact Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), close3ParabLensBdryParam p.2 0,
      close3ParabLensBdryParam p.2 1, 0], ⟨rfl, rfl, hqb.1, hqb.2⟩,
      lt_of_lt_of_le (hh4d_dist_qb p) (by linarith [hε_rho])⟩
  have hh4d_mem : ∀ p : unitInterval × BoundaryS1, h4d p ∈ Metric.thickening ρ_c parabLensBdry4D :=
    fun p => hKcth_sub (hh4d_mem_cth p)
  let H_hom : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => Φ_col (h4d p), hΦ_sm.continuousOn.comp_continuous
      (v6_euc2_core_to_euc4_contDiff.continuous.comp hh2d_cont) hh4d_mem⟩
  let γ_cut : C(BoundaryS1, M) :=
    ⟨fun z => H_hom (0, z), H_hom.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hH0 : ∀ z : BoundaryS1, H_hom (0, z) = γ_cut z := fun _ => rfl
  have hH1 : ∀ z : BoundaryS1, H_hom (1, z) = D_bdry (boundaryS1ToD2 z) := fun z => by
    rw [hDbdry_bdy z]; change Φ_col (h4d (1, z)) = _
    congr 1; ext i; fin_cases i <;> simp [h4d, h2d]
  obtain ⟨D_in, hDin_bdy0, hDin_le_rs, hDin_ge_rs, hDin_cases⟩ :=
    v6attack_glue_disc_and_boundary_homotopy_thin hrs0 hrs1 D_bdry γ_cut H_hom hH0 hH1
  have hDin_bdy : ∀ z : BoundaryS1, D_in (boundaryS1ToD2 z) =
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε ((1 - ε ^ 2 / 2) • (z.1 : Euc 2)) 0,
        lensInnerMap ε ((1 - ε ^ 2 / 2) • (z.1 : Euc 2)) 1, 0]) := fun z => by
    rw [hDin_bdy0 z]; change Φ_col (h4d (0, z)) = _
    congr 1; ext i; fin_cases i <;> simp [h4d, h2d, q_in, r_cut]
  have hH_sub_col : Set.range H_hom ⊆ Φ_col '' Metric.thickening ρ_c parabLensBdry4D := by
    rintro _ ⟨p, rfl⟩; exact ⟨h4d p, hh4d_mem p, rfl⟩
  have hDin_disj : Disjoint (Set.range D_in) (K_full ∪ K_shell) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hK
    rcases hDin_cases w with hD | hH
    · exact Set.disjoint_left.mp hDbdry_disj hD hK
    · exact Set.disjoint_left.mp hΦ_disj_tot (hH_sub_col hH) hK
  -- Step 4: Constant control radii and call `v6attack_close3_framed_whitney_disc_band_margin_of_cut_fill_c0`!
  let δ₀_c := r2bConstRadius D_diam hD_pos
  let δ₁_c := r2bConstRadius (8 * D_diam) (by positivity)
  let δ₂_c := r2bConstRadius (64 * D_diam) (by positivity)
  let δ₃_c := r2bConstRadius (512 * D_diam) (by positivity)
  have hshell_diam : ∀ {S : Set M},
      (∀ y ∈ S, dist (r p₀) (r y) < c * R) → HasControlDiameter r δ₀_c S := by
    intro S hS x hx y hy
    have htri := dist_triangle (r x) (r p₀) (r y)
    rw [dist_comm (r x) (r p₀)] at htri
    change dist (r x) (r y) < D_diam
    dsimp only [D_diam]; linarith [hS x hx, hS y hy]
  have hDin_shell : ∀ y ∈ Set.range D_in, dist (r p₀) (r y) < c * R := by
    rintro _ ⟨w, rfl⟩
    rcases hDin_cases w with hD | hH
    · exact hDbdry_shell _ hD
    · exact hΦ_shell _ (hH_sub_col hH)
  have h12 : ∀ t, δ₀_c t ≤ chainControlRadius δ₁_c 2 (by omega) t := fun t => by
    simpa [δ₀_c, δ₁_c, r2bConstRadius] using (r2bConstRadius_chain2_eq D_diam hD_pos t).ge
  have h23 : ∀ t, δ₁_c t ≤ chainControlRadius δ₂_c 2 (by omega) t := fun t => by
    have h := r2bConstRadius_chain2_eq (8 * D_diam) (by positivity) t
    have heq : 8 * (8 * D_diam) = 64 * D_diam := by ring
    simpa [δ₁_c, δ₂_c, r2bConstRadius, heq] using h.ge
  obtain ⟨W_raw, τ, hτ4, hτ8, hlam_eps, hlam_rho, hW_surf, hW_pts, hW_cur, hW_band, hW_outer,
      hW_eps_eq, hW_lam_le, hW_c0⟩ :=
    v6attack_close3_framed_whitney_disc_band_margin_of_cut_fill_c0 hr (fun _ => le_rfl) h12 h23
      hKtot_cl hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij (hshell_diam hΦ_shell) hΦ_disj_tot
      hε0 hε_le hlam_max0 (by positivity : 0 < δ_C0 / 2)
      hQ_closed hQ_col_clear hsurf_sm hP_fin hKc_cpt hcurve_sm
      D_in hDin_bdy hDin_disj (hshell_diam hDin_shell)
  have hW_in_shell : ∀ y ∈ W_raw.Ψ_W '' Metric.thickening W_raw.r_W parabLens4D,
      dist (r p₀) (r y) < c * R := fun y hy => by
    by_contra hge; push Not at hge
    exact Set.disjoint_left.mp W_raw.disj_K hy (Or.inr hge)
  -- Step 5: Verify `∀ p ∈ parabLens2D, dist (W_raw.wCore p) (f_core p) < δ_C0`!
  have hW_close_all : ∀ p ∈ parabLens2D, dist (W_raw.wCore p) (f_core p) < δ_C0 := by
    intro p hp
    by_cases hp_in : p ∈ lensInnerMap ε '' Metric.closedBall (0 : Euc 2) 1
    · rcases hp_in with ⟨u, hu, rfl⟩
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      have hL_param : dist (lensInnerMap ε u) (close3LensFillParam ⟨u, hu⟩) < η_f / 2 :=
        lt_of_le_of_lt (v6attack_lensInnerMap_dist_close3LensFillParam hε0 (by linarith) hu) (by linarith [hε_ηf])
      by_cases hle : ‖u‖ ≤ r_cut
      · let w : ClosedD2 := ⟨(1 / r_cut) • u, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hrcut_pos),
            one_div_mul_eq_div]
          exact (div_le_one hrcut_pos).mpr hle⟩
        have hstep1 : dist (W_raw.wCore (lensInnerMap ε u)) (D_in w) < δ_C0 / 2 :=
          (hW_c0 u hu).1 hle
        have hdist_wu : dist w.1 u ≤ ε ^ 2 / 2 := by
          rw [dist_eq_norm]
          have hsub : w.1 - u = (1 / r_cut - 1) • u := by dsimp only [w]; module
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
            have : (1 : ℝ) ≤ 1 / r_cut := (one_le_div hrcut_pos).mpr (by dsimp [r_cut]; nlinarith [hε0])
            linarith)]
          have h1 : (1 / r_cut - 1) * ‖u‖ ≤ (1 / r_cut - 1) * r_cut :=
            mul_le_mul_of_nonneg_left hle (by
              have : (1 : ℝ) ≤ 1 / r_cut := (one_le_div hrcut_pos).mpr (by dsimp [r_cut]; nlinarith [hε0])
              linarith)
          have h2 : (1 / r_cut - 1) * r_cut = 1 - r_cut := by field_simp [hrcut_pos.ne']
          rw [h2] at h1; dsimp [r_cut] at h1; linarith
        by_cases hws : ‖(w.1 : Euc 2)‖ ≤ r_s
        · let v : ClosedD2 := ⟨(1 / r_s) • w.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hrs0),
              one_div_mul_eq_div]
            exact (div_le_one hrs0).mpr hws⟩
          have hDin_eq : D_in w = f_core (close3LensFillParam v) := hDin_le_rs w hws
          have hdist_vw : dist v.1 w.1 ≤ η_u / 2 := by
            rw [dist_eq_norm]
            have hsub : v.1 - w.1 = (1 / r_s - 1) • w.1 := by dsimp only [v]; module
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
              have : (1 : ℝ) ≤ 1 / r_s := (one_le_div hrs0).mpr hrs1.le
              linarith)]
            have h1 : (1 / r_s - 1) * ‖w.1‖ ≤ (1 / r_s - 1) * r_s :=
              mul_le_mul_of_nonneg_left hws (by
                have : (1 : ℝ) ≤ 1 / r_s := (one_le_div hrs0).mpr hrs1.le
                linarith)
            have h2 : (1 / r_s - 1) * r_s = 1 - r_s := by field_simp [hrs0.ne']
            linarith [h1, h2, h1mrs_le]
          have hdist_vu : dist v (⟨u, hu⟩ : ClosedD2) < η_u := by
            change dist v.1 u < η_u
            have htri := dist_triangle v.1 w.1 u
            have hε2 : ε ^ 2 / 2 < η_u / 4 := by nlinarith [hε0, hε_32, hε_ηu]
            linarith
          have hparam_d : dist (close3LensFillParam v) (close3LensFillParam ⟨u, hu⟩) < η_f / 2 := hηu hdist_vu
          have hdom_d : dist (close3LensFillParam v) (lensInnerMap ε u) < η_f := by
            have htri := dist_triangle (close3LensFillParam v) (close3LensFillParam ⟨u, hu⟩) (lensInnerMap ε u)
            rw [dist_comm (close3LensFillParam ⟨u, hu⟩)] at htri
            linarith
          have hstep2 : dist (D_in w) (f_core (lensInnerMap ε u)) < δ_C0 / 6 := by
            rw [hDin_eq]
            exact hηf (close3LensFillParam v) (close3LensFillParam_mem v) (lensInnerMap ε u) hp hdom_d
          linarith [dist_triangle (W_raw.wCore (lensInnerMap ε u)) (D_in w) (f_core (lensInnerMap ε u))]
        · push Not at hws
          obtain ⟨t, ht_eq⟩ := hDin_ge_rs w hws.le
          let z : BoundaryS1 := ⟨‖(w.1 : Euc 2)‖⁻¹ • w.1, by
            have hpos : 0 < ‖(w.1 : Euc 2)‖ := lt_trans hrs0 hws
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩
          let qb : Euc 2 := close3ParabLensBdryParam z
          let qb4 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), qb 0, qb 1, 0]
          have hqb_mem : qb ∈ parabLensBdry2D := close3ParabLensBdryParam_mem z
          have hqb4_cth : qb4 ∈ K_cth :=
            Metric.thickening_subset_cthickening (ρ_c / 2) parabLensBdry4D
              (Metric.self_subset_thickening (by positivity) _ ⟨rfl, rfl, hqb_mem.1, hqb_mem.2⟩)
          have hd_Φ : dist (D_in w) (Φ_col qb4) < δ_C0 / 6 := by
            rw [ht_eq]
            exact hηΦ (h4d (t, z)) (hh4d_mem_cth (t, z)) qb4 hqb4_cth
              (lt_of_lt_of_le (hh4d_dist_qb (t, z)) (by linarith [hε_ηΦ]))
          have hΦ_qb : Φ_col qb4 = f_core qb := (hf_bdry qb hqb_mem).symm
          have hdist_zw : dist z.1 w.1 < η_u / 4 := by
            rw [dist_eq_norm]
            have hpos : 0 < ‖(w.1 : Euc 2)‖ := lt_trans hrs0 hws
            have hw1 : ‖(w.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
            have hsub : z.1 - w.1 = (‖(w.1 : Euc 2)‖⁻¹ - 1) • w.1 := by dsimp only [z]; module
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
              have : (1 : ℝ) ≤ ‖(w.1 : Euc 2)‖⁻¹ := one_le_inv₀ hpos |>.mpr hw1
              linarith)]
            have hmul : (‖(w.1 : Euc 2)‖⁻¹ - 1) * ‖(w.1 : Euc 2)‖ = 1 - ‖(w.1 : Euc 2)‖ := by
              field_simp [hpos.ne']
            rw [hmul]; linarith
          have hdist_zu : dist (boundaryS1ToD2 z) (⟨u, hu⟩ : ClosedD2) < η_u := by
            change dist z.1 u < η_u
            have htri := dist_triangle z.1 w.1 u
            have hε2 : ε ^ 2 / 2 < η_u / 4 := by nlinarith [hε0, hε_32, hε_ηu]
            linarith
          have hparam_d : dist qb (close3LensFillParam ⟨u, hu⟩) < η_f / 2 := by
            have hqeq : qb = close3LensFillParam (boundaryS1ToD2 z) := (close3LensFillParam_boundary z).symm
            rw [hqeq]; exact hηu hdist_zu
          have hdom_d : dist qb (lensInnerMap ε u) < η_f := by
            have htri := dist_triangle qb (close3LensFillParam ⟨u, hu⟩) (lensInnerMap ε u)
            rw [dist_comm (close3LensFillParam ⟨u, hu⟩)] at htri
            linarith
          have hd_f : dist (Φ_col qb4) (f_core (lensInnerMap ε u)) < δ_C0 / 6 := by
            rw [hΦ_qb]
            exact hηf qb (v6_parabLensBdry2D_sub hqb_mem) (lensInnerMap ε u) hp hdom_d
          have htri1 := dist_triangle (W_raw.wCore (lensInnerMap ε u)) (D_in w) (f_core (lensInnerMap ε u))
          have htri2 := dist_triangle (D_in w) (Φ_col qb4) (f_core (lensInnerMap ε u))
          linarith
      · push Not at hle
        have hstep1 : dist (W_raw.wCore (lensInnerMap ε u))
            (Φ_col (WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0])) < δ_C0 / 2 :=
          (hW_c0 u hu).2 hle.le
        have hout : lensInnerMap ε u ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2) := by
          rintro ⟨v, hv, hEq⟩
          have hdom_of : ∀ x : Euc 2, ‖x‖ ≤ 1 → x 0 ^ 2 < 1 + ε ^ 2 ∧ ((1 - ε) * x 0) ^ 2 < 1 := fun x hx => by
            have hx0 : |x 0| ≤ 1 :=
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2) : |x 0| ≤ ‖x‖).trans hx
            refine ⟨by rw [← sq_abs (x 0)]; nlinarith [abs_nonneg (x 0), hε0], ?_⟩
            have h1 : |(1 - ε) * x 0| < 1 := by
              rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)]; nlinarith [hε0, hε_32]
            rw [← sq_abs]; nlinarith [abs_nonneg ((1 - ε) * x 0)]
          have hv1 : ‖v‖ ≤ 1 := (mem_ball_zero_iff.mp hv).le.trans (by nlinarith [hε0])
          have hvu := lensInnerMap_injOn hε0 (by linarith) (hdom_of v hv1) (hdom_of u hu1) hEq
          have : ‖u‖ < 1 - ε ^ 2 := by rw [← hvu]; exact mem_ball_zero_iff.mp hv
          dsimp [r_cut] at hle; nlinarith [sq_pos_of_pos hε0]
        obtain ⟨qb, hqb, hdist_qb⟩ := lensInnerMap_compl_close_bdry hε0 (by linarith) hp hout
        let p4 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), lensInnerMap ε u 0, lensInnerMap ε u 1, 0]
        let qb4 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), qb 0, qb 1, 0]
        have hd4 : dist p4 qb4 ≤ 15 * ε := by rw [v6_dist_euc2_core_to_euc4]; exact hdist_qb
        have hp4_cth : p4 ∈ K_cth :=
          Metric.thickening_subset_cthickening (ρ_c / 2) parabLensBdry4D
            (Metric.mem_thickening_iff.mpr ⟨qb4, ⟨rfl, rfl, hqb.1, hqb.2⟩,
              lt_of_le_of_lt hd4 (by linarith [hε_rho, hρc0])⟩)
        have hqb4_cth : qb4 ∈ K_cth :=
          Metric.thickening_subset_cthickening (ρ_c / 2) parabLensBdry4D
            (Metric.self_subset_thickening (by positivity) _ ⟨rfl, rfl, hqb.1, hqb.2⟩)
        have hd_Φ : dist (Φ_col p4) (Φ_col qb4) < δ_C0 / 6 :=
          hηΦ p4 hp4_cth qb4 hqb4_cth (lt_of_le_of_lt hd4 (by linarith [hε_ηΦ, hηΦ0]))
        have hd_f : dist (Φ_col qb4) (f_core (lensInnerMap ε u)) < δ_C0 / 6 := by
          rw [← hf_bdry qb hqb]
          exact hηf qb (v6_parabLensBdry2D_sub hqb) (lensInnerMap ε u) hp
            (by rw [dist_comm]; exact lt_of_le_of_lt hdist_qb (by linarith [hε_ηf, hηf0]))
        have htri1 := dist_triangle (W_raw.wCore (lensInnerMap ε u)) (Φ_col p4) (f_core (lensInnerMap ε u))
        have htri2 := dist_triangle (Φ_col p4) (Φ_col qb4) (f_core (lensInnerMap ε u))
        linarith
    · -- Case B: `p ∉ lensInnerMap ε '' closedBall 0 1` (outer collar, where `W_raw.wCore = Φ_col ∘ collarTwistMap`)!
      have hp_not8 : p ∉ lensInnerMap W_raw.ε '' Metric.ball (0 : Euc 2) (1 - W_raw.ε ^ 2 / 8) := by
        rw [hW_eps_eq]
        exact fun h => hp_in (Set.image_mono (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by nlinarith [hε0]))) h)
      have hwCore_eq : W_raw.wCore p =
          Φ_col (collarTwistMap W_raw.m W_raw.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
        W_raw.core_outer_eq_collarTwist p hp hp_not8
      have hout : p ∉ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2) := fun h =>
        hp_in (Set.image_mono (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by nlinarith [hε0]))) h)
      obtain ⟨qb, hqb, hdist_qb⟩ := lensInnerMap_compl_close_bdry hε0 (by linarith) hp hout
      let p4 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]
      let ct4 : Euc4 := collarTwistMap W_raw.m W_raw.lam_box p4
      let qb4 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), qb 0, qb 1, 0]
      have hd_ct_p : dist ct4 p4 ≤ 81 * W_raw.lam_box :=
        v6attack_collarTwistMap_core_dist_le_all W_raw.m W_raw.hlam_pos hp
      have hd_p_qb : dist p4 qb4 ≤ 15 * ε := by rw [v6_dist_euc2_core_to_euc4]; exact hdist_qb
      have hlam_ηΦ : 81 * W_raw.lam_box < η_Φ / 2 := by
        have h1 : W_raw.lam_box ≤ η_Φ / 200 := hW_lam_le.trans (min_le_left _ _)
        linarith
      have hd_ct_qb : dist ct4 qb4 < η_Φ := by
        have htri := dist_triangle ct4 p4 qb4
        linarith [hε_ηΦ, hηΦ0]
      have hct4_cth : ct4 ∈ K_cth :=
        Metric.thickening_subset_cthickening (ρ_c / 2) parabLensBdry4D
          (Metric.mem_thickening_iff.mpr ⟨qb4, ⟨rfl, rfl, hqb.1, hqb.2⟩,
            lt_of_le_of_lt (dist_triangle ct4 p4 qb4) (by linarith [hlam_rho, hε_rho, hρc0])⟩)
      have hqb4_cth : qb4 ∈ K_cth :=
        Metric.thickening_subset_cthickening (ρ_c / 2) parabLensBdry4D
          (Metric.self_subset_thickening (by positivity) _ ⟨rfl, rfl, hqb.1, hqb.2⟩)
      have hd_Φ : dist (W_raw.wCore p) (Φ_col qb4) < δ_C0 / 6 := by
        rw [hwCore_eq]; exact hηΦ ct4 hct4_cth qb4 hqb4_cth hd_ct_qb
      have hd_f : dist (Φ_col qb4) (f_core p) < δ_C0 / 6 := by
        rw [← hf_bdry qb hqb]
        exact hηf qb (v6_parabLensBdry2D_sub hqb) p hp
          (by rw [dist_comm]; exact lt_of_le_of_lt hdist_qb (by linarith [hε_ηf, hηf0]))
      linarith [dist_triangle (W_raw.wCore p) (Φ_col qb4) (f_core p)]
  exact ⟨r2b_repackage_whitney_disc W_raw subset_union_left
      (v6attack_hasControlDiameter_of_shell_lip hc hL hcL hη_lip hW_in_shell),
    τ, hW_in_shell, hτ4, hτ8, hlam_eps, hlam_rho, hW_surf, hW_pts, hW_cur, hW_band, hW_outer,
    hW_close_all⟩

end C0CloseShellResmooth

section RadialCapCompress

/-- Explicit `C^∞` radial compression diffeomorphism `φ : Euc 2 ≃_∞ Euc 2` for any `R ∈ (1/2, 1)`:
- fixes `{‖x‖ ≥ (1 + R) / 2}` pointwise,
- acts as pure linear scaling `(1 / (4 * R)) • x` on `closedBall 0 R` (pulling it into `closedBall 0 (1/4)`),
- preserves `ClosedD2` (`‖x‖ ≤ 1`), `OpenD2` (`‖x‖ < 1`), and `BoundaryS1` (`‖x‖ = 1`),
- has globally bijective `fderiv` with strictly positive inner product (`det > 0` everywhere)! -/
theorem v6attack_radial_compress_euc2 {R : ℝ} (hR_gt : (1 / 2 : ℝ) < R) (hR_lt : R < 1) :
    ∃ (φ ψ : Euc 2 → Euc 2),
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      (∀ x, ψ (φ x) = x) ∧ (∀ y, φ (ψ y) = y) ∧
      (∀ x, Function.Bijective (fderiv ℝ φ x)) ∧
      (∀ y, Function.Bijective (fderiv ℝ ψ y)) ∧
      (∀ x, (1 + R) / 2 ≤ ‖x‖ → φ x = x) ∧
      (∀ y, (1 + R) / 2 ≤ ‖y‖ → ψ y = y) ∧
      (∀ x, ‖x‖ ≤ R → φ x = (1 / (4 * R)) • x) ∧
      (∀ y, ‖y‖ ≤ 1 / 4 → ψ y = (4 * R) • y) ∧
      (∀ x, ‖φ x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧
      (∀ x, ‖φ x‖ < 1 ↔ ‖x‖ < 1) ∧
      (∀ y, ‖ψ y‖ ≤ 1 ↔ ‖y‖ ≤ 1) ∧
      (∀ y, ‖ψ y‖ < 1 ↔ ‖y‖ < 1) ∧
      (∀ y, ‖ψ y‖ ≤ R → ‖y‖ < 1 / 2) := by
  let M_r : ℝ := (1 + R) / 2
  have hR_pos : 0 < R := by linarith
  have hRM : R < M_r := by dsimp [M_r]; linarith
  have hM1 : M_r < 1 := by dsimp [M_r]; linarith
  have hdiff_pos : 0 < M_r ^ 2 - R ^ 2 := by nlinarith
  let c_s : ℝ := 1 - 1 / (4 * R)
  have hcs0 : 0 < c_s := by
    dsimp [c_s]; have : 1 / (4 * R) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have h1mcs : 0 < 1 - c_s := by dsimp [c_s]; rw [sub_sub_cancel]; positivity
  let b : ℝ → ℝ := fun s => 1 - Real.smoothTransition ((s - R ^ 2) / (M_r ^ 2 - R ^ 2))
  have hb_cd : ContDiff ℝ ∞ b :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (M_r ^ 2 - R ^ 2)))
  have hb_anti : Antitone b := fun s₁ s₂ h12 => by
    dsimp only [b]
    have hst := Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right h12 (R ^ 2)) hdiff_pos.le)
    linarith
  have hb_nonneg : ∀ s, 0 ≤ b s := fun s => by
    dsimp only [b]; linarith [Real.smoothTransition.le_one (x := (s - R ^ 2) / (M_r ^ 2 - R ^ 2))]
  have hb_le1 : ∀ s, b s ≤ 1 := fun s => by
    dsimp only [b]; linarith [Real.smoothTransition.nonneg (x := (s - R ^ 2) / (M_r ^ 2 - R ^ 2))]
  have hb_one : ∀ s, s ≤ R ^ 2 → b s = 1 := fun s hs => by
    dsimp only [b]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hdiff_pos.le), sub_zero]
  have hb_zero : ∀ s, M_r ^ 2 ≤ s → b s = 0 := fun s hs => by
    dsimp only [b]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hdiff_pos).mpr (by linarith)), sub_self]
  let α : ℝ → ℝ := fun s => 1 - c_s * b s
  have hα_cd : ContDiff ℝ ∞ α := contDiff_const.sub (contDiff_const.mul hb_cd)
  have hα_ge : ∀ s, 1 - c_s ≤ α s := fun s => by dsimp [α]; nlinarith [hb_le1 s, hcs0]
  have hα_pos : ∀ s, 0 < α s := fun s => lt_of_lt_of_le h1mcs (hα_ge s)
  have hα_le1 : ∀ s, α s ≤ 1 := fun s => by dsimp [α]; nlinarith [hb_nonneg s, hcs0]
  have hα_mono : Monotone α := fun s₁ s₂ h12 => by
    dsimp only [α]; nlinarith [hb_anti h12, hcs0]
  have hα_deriv_nn : ∀ s, 0 ≤ deriv α s := fun s =>
    hα_mono.deriv_nonneg
  let φ : Euc 2 → Euc 2 := fun x => α (‖x‖ ^ 2) • x
  have hnormSq_cd : ContDiff ℝ ∞ (fun x : Euc 2 => ‖x‖ ^ 2) := by
    have hEq : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x : Euc 2 => inner ℝ x x := by
      funext x; exact (real_inner_self_eq_norm_sq x).symm
    rw [hEq]; exact contDiff_id.inner ℝ contDiff_id
  have hφ_cd : ContDiff ℝ ∞ φ := (hα_cd.comp hnormSq_cd).smul contDiff_id
  have hφ_norm : ∀ x, ‖φ x‖ = α (‖x‖ ^ 2) * ‖x‖ := fun x => by
    dsimp only [φ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hα_pos _)]
  -- Scalar radial map `g r = α (r²) * r`: strictly increasing, continuous, `g 0 = 0`, `g r = r` for `r ≥ M_r`!
  let g : ℝ → ℝ := fun r => α (r ^ 2) * r
  have hg_cont : Continuous g := (hα_cd.continuous.comp (continuous_pow 2)).mul continuous_id
  have hg_strict : StrictMonoOn g (Set.Ici (0 : ℝ)) := fun r₁ hr₁ r₂ hr₂ h12 => by
    have hα12 : α (r₁ ^ 2) ≤ α (r₂ ^ 2) := hα_mono (by nlinarith [hr₁.out, hr₂.out])
    have h1 : α (r₁ ^ 2) * r₁ < α (r₁ ^ 2) * r₂ := mul_lt_mul_of_pos_left h12 (hα_pos _)
    have h2 : α (r₁ ^ 2) * r₂ ≤ α (r₂ ^ 2) * r₂ := mul_le_mul_of_nonneg_right hα12 hr₂.out
    linarith
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_ge_M : ∀ r, M_r ≤ r → g r = r := fun r hr => by
    dsimp only [g, α]; rw [hb_zero (r ^ 2) (by nlinarith [hR_pos, hRM]), mul_zero, sub_zero, one_mul]
  have hφ_bij_fun : Function.Bijective φ := by
    constructor
    · intro x₁ x₂ hEq
      have hn : g ‖x₁‖ = g ‖x₂‖ := by
        simpa only [g, ← hφ_norm] using congrArg norm hEq
      have hneq : ‖x₁‖ = ‖x₂‖ :=
        hg_strict.injOn (Set.mem_Ici.mpr (norm_nonneg x₁)) (Set.mem_Ici.mpr (norm_nonneg x₂)) hn
      dsimp only [φ] at hEq
      rw [hneq] at hEq
      exact smul_right_injective (Euc 2) (hα_pos (‖x₂‖ ^ 2)).ne' hEq
    · intro y
      by_cases hy0 : y = 0
      · subst hy0; exact ⟨0, by simp [φ]⟩
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        let R_hi : ℝ := max M_r ‖y‖
        have hRhi_ge : M_r ≤ R_hi := le_max_left _ _
        have hRhi_y : ‖y‖ ≤ g R_hi := by rw [hg_ge_M R_hi hRhi_ge]; exact le_max_right _ _
        have hmem : ‖y‖ ∈ Set.Icc (g 0) (g R_hi) := ⟨by rw [hg_zero]; exact hy_pos.le, hRhi_y⟩
        obtain ⟨r₀, hr₀_mem, hgr₀⟩ := intermediate_value_Icc (by linarith [hR_pos, hRM, hRhi_ge])
          hg_cont.continuousOn hmem
        have hr₀_pos : 0 < r₀ := by
          by_contra hle; push Not at hle
          have hr₀0 : r₀ = 0 := le_antisymm hle hr₀_mem.1
          rw [hr₀0, hg_zero] at hgr₀; linarith
        let x : Euc 2 := (r₀ / ‖y‖) • y
        have hx_norm : ‖x‖ = r₀ := by
          dsimp only [x]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr₀_pos hy_pos), div_mul_cancel₀ _ hy_pos.ne']
        refine ⟨x, ?_⟩
        dsimp only [φ, x]
        rw [hx_norm, smul_smul]
        have hcoeff : α (r₀ ^ 2) * (r₀ / ‖y‖) = 1 := by
          have : α (r₀ ^ 2) * r₀ = ‖y‖ := hgr₀
          field_simp [hy_pos.ne']; linarith
        rw [hcoeff, one_smul]
  have hφ_fderiv_bij : ∀ x : Euc 2, Function.Bijective (fderiv ℝ φ x) := fun x => by
    have hd_nsq : HasFDerivAt (fun z : Euc 2 => ‖z‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ x) x := by
      have h1 := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
      dsimp only [id_eq] at h1
      have hEq : (fun z : Euc 2 => ‖z‖ ^ 2) = fun z : Euc 2 => inner ℝ z z := by
        funext z; exact (real_inner_self_eq_norm_sq z).symm
      rw [hEq]
      have hlin : fderivInnerCLM ℝ (x, x) ∘L (ContinuousLinearMap.id ℝ (Euc 2)).prod (ContinuousLinearMap.id ℝ (Euc 2)) =
          (2 : ℝ) • innerSL ℝ x := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
          fderivInnerCLM_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, real_inner_comm]
        ring
      rwa [hlin] at h1
    have hd_α : HasFDerivAt (fun z : Euc 2 => α (‖z‖ ^ 2))
        ((deriv α (‖x‖ ^ 2) * 2) • innerSL ℝ x) x := by
      have h1 := (hα_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp x hd_nsq
      have hlin : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv α (‖x‖ ^ 2))).comp ((2 : ℝ) • innerSL ℝ x) =
          (deriv α (‖x‖ ^ 2) * 2) • innerSL ℝ x := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.one_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
        ring
      have h1' : HasFDerivAt (fun z : Euc 2 => α (‖z‖ ^ 2))
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv α (‖x‖ ^ 2))).comp ((2 : ℝ) • innerSL ℝ x)) x := h1
      rwa [hlin] at h1'
    have hd_φ : HasFDerivAt φ
        (α (‖x‖ ^ 2) • ContinuousLinearMap.id ℝ (Euc 2) +
          (((deriv α (‖x‖ ^ 2) * 2) • innerSL ℝ x).smulRight x)) x :=
      hd_α.smul (hasFDerivAt_id (𝕜 := ℝ) x)
    have hfd_apply : ∀ v : Euc 2, fderiv ℝ φ x v =
        (2 * deriv α (‖x‖ ^ 2) * inner ℝ x v) • x + α (‖x‖ ^ 2) • v := fun v => by
      rw [hd_φ.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
      rw [add_comm]
      congr 1; congr 1; ring
    have hinj : Function.Injective (fderiv ℝ φ x) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h0 : inner ℝ (fderiv ℝ φ x v) v = 0 := by rw [hv, inner_zero_left]
      rw [hfd_apply v, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at h0
      have hterm1 : 0 ≤ 2 * deriv α (‖x‖ ^ 2) * (inner ℝ x v) ^ 2 := by
        have hda := hα_deriv_nn (‖x‖ ^ 2); positivity
      have hterm2 : 0 ≤ α (‖x‖ ^ 2) * ‖v‖ ^ 2 := by
        have ha := hα_pos (‖x‖ ^ 2); positivity
      have hcomm : inner ℝ x v * inner ℝ x v = (inner ℝ x v) ^ 2 := (sq _).symm
      have hvn : ‖v‖ ^ 2 = 0 := by
        have ha := hα_pos (‖x‖ ^ 2)
        nlinarith [hterm1, hterm2, hcomm]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hvn)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let eφ : Euc 2 ≃ Euc 2 := Equiv.ofBijective φ hφ_bij_fun
  let ψ : Euc 2 → Euc 2 := eφ.symm
  have hψφ : ∀ x, ψ (φ x) = x := eφ.symm_apply_apply
  have hφψ : ∀ y, φ (ψ y) = y := eφ.apply_symm_apply
  -- `ψ` is globally `ContDiff ℝ ∞` by the Inverse Function Theorem at every `x = ψ y`!
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x := ψ y
    let L : Euc 2 ≃L[ℝ] Euc 2 :=
      (LinearEquiv.ofBijective (fderiv ℝ φ x).toLinearMap (hφ_fderiv_bij x)).toContinuousLinearEquiv
    have hfd : HasFDerivAt φ (L : Euc 2 →L[ℝ] Euc 2) x := by
      have hEq : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ φ x := ContinuousLinearMap.ext fun _ => rfl
      rw [hEq]; exact (hφ_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    let ph := hφ_cd.contDiffAt.toOpenPartialHomeomorph φ hfd (by simp)
    have hph_cd : ContDiffAt ℝ ∞ ph.symm (φ x) :=
      ContDiffAt.to_localInverse (hφ_cd.contDiffAt) hfd (by simp)
    have hph_eq : ph.symm =ᶠ[𝓝 y] ψ := by
      have hopen : IsOpen ph.target := ph.open_target
      have hy_tgt : y ∈ ph.target := by
        rw [← hφψ y]; exact ph.map_source (hφ_cd.contDiffAt.mem_toOpenPartialHomeomorph_source hfd (by simp))
      refine Filter.eventually_of_mem (hopen.mem_nhds hy_tgt) fun z hz => ?_
      have h1 : φ (ph.symm z) = z := by
        have := ph.right_inv hz
        rwa [hφ_cd.contDiffAt.toOpenPartialHomeomorph_coe hfd (by simp)] at this
      exact (hφ_bij_fun.1 (h1.trans (hφψ z).symm))
    have hph_cd' : ContDiffAt ℝ ∞ ph.symm y := by rwa [show φ x = y from hφψ y] at hph_cd
    exact hph_cd'.congr_of_eventuallyEq hph_eq.symm
  have hψ_fderiv_bij : ∀ y : Euc 2, Function.Bijective (fderiv ℝ ψ y) := fun y => by
    have hd1 : DifferentiableAt ℝ φ (ψ y) := hφ_cd.differentiable (by simp) (ψ y)
    have hd2 : DifferentiableAt ℝ ψ y := hψ_cd.differentiable (by simp) y
    have hcomp : (fderiv ℝ φ (ψ y)).comp (fderiv ℝ ψ y) = ContinuousLinearMap.id ℝ (Euc 2) := by
      have h1 := (hd1.hasFDerivAt.comp y hd2.hasFDerivAt).fderiv
      have h2 : φ ∘ ψ = id := funext hφψ
      rw [h2, fderiv_id] at h1; exact h1.symm
    have hcomp2 : (fderiv ℝ ψ y).comp (fderiv ℝ φ (ψ y)) = ContinuousLinearMap.id ℝ (Euc 2) := by
      have hd2' : DifferentiableAt ℝ ψ (φ (ψ y)) := by rw [hφψ y]; exact hd2
      have h1 := (hd2'.hasFDerivAt.comp (ψ y) hd1.hasFDerivAt).fderiv
      have h2 : ψ ∘ φ = id := funext hψφ
      rw [h2, fderiv_id, hφψ y] at h1; exact h1.symm
    refine ⟨fun a b hab => ?_, fun w => ⟨fderiv ℝ φ (ψ y) w, ?_⟩⟩
    · have ha := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hcomp
      have hb := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, ← hb, hab]
    · have hw := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L w) hcomp2
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hw
  have hφ_out : ∀ x, M_r ≤ ‖x‖ → φ x = x := fun x hx => by
    dsimp only [φ, α]; rw [hb_zero (‖x‖ ^ 2) (by nlinarith [hR_pos, hRM]), mul_zero, sub_zero, one_smul]
  have hψ_out : ∀ y, M_r ≤ ‖y‖ → ψ y = y := fun y hy =>
    hφ_bij_fun.1 ((hφψ y).trans (hφ_out y hy).symm)
  have hφ_in : ∀ x, ‖x‖ ≤ R → φ x = (1 / (4 * R)) • x := fun x hx => by
    dsimp only [φ, α, c_s]
    rw [hb_one (‖x‖ ^ 2) (by nlinarith [norm_nonneg x, hR_pos])]; ring_nf
  have hψ_in : ∀ y, ‖y‖ ≤ 1 / 4 → ψ y = (4 * R) • y := fun y hy => by
    apply hφ_bij_fun.1; rw [hφψ y]
    have hn : ‖(4 * R) • y‖ ≤ R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]; nlinarith [hR_pos]
    rw [hφ_in _ hn, smul_smul]; field_simp [hR_pos.ne']; rw [one_smul]
  have hφ_le1 : ∀ x, ‖φ x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := fun x => by
    rw [hφ_norm x]; constructor
    · intro hle; by_contra hgt; push Not at hgt
      have hM : M_r ≤ ‖x‖ := by linarith
      have : α (‖x‖ ^ 2) = 1 := by dsimp [α]; rw [hb_zero (‖x‖ ^ 2) (by nlinarith [hR_pos, hRM]), mul_zero, sub_zero]
      rw [this, one_mul] at hle; linarith
    · intro hle; calc α (‖x‖ ^ 2) * ‖x‖ ≤ 1 * 1 := mul_le_mul (hα_le1 _) hle (norm_nonneg x) zero_le_one
        _ = 1 := one_mul 1
  have hφ_lt1 : ∀ x, ‖φ x‖ < 1 ↔ ‖x‖ < 1 := fun x => by
    rw [hφ_norm x]; constructor
    · intro hlt; by_contra hge; push Not at hge
      have hM : M_r ≤ ‖x‖ := by linarith
      have : α (‖x‖ ^ 2) = 1 := by dsimp [α]; rw [hb_zero (‖x‖ ^ 2) (by nlinarith [hR_pos, hRM]), mul_zero, sub_zero]
      rw [this, one_mul] at hlt; linarith
    · intro hlt
      calc α (‖x‖ ^ 2) * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hα_le1 _) (norm_nonneg x)
        _ = ‖x‖ := one_mul _
        _ < 1 := hlt
  refine ⟨φ, ψ, hφ_cd, hψ_cd, hψφ, hφψ, hφ_fderiv_bij, hψ_fderiv_bij, hφ_out, hψ_out, hφ_in, hψ_in,
    hφ_le1, hφ_lt1,
    fun y => by simpa [hφψ y] using (hφ_le1 (ψ y)).symm,
    fun y => by simpa [hφψ y] using (hφ_lt1 (ψ y)).symm,
    fun y hy => by
      have h1 : y = (1 / (4 * R)) • ψ y := by rw [← hφ_in (ψ y) hy, hφψ y]
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h2 : 1 / (4 * R) * ‖ψ y‖ ≤ 1 / (4 * R) * R := mul_le_mul_of_nonneg_left hy (by positivity)
      have h3 : 1 / (4 * R) * R = 1 / 4 := by field_simp [hR_pos.ne']
      linarith⟩

/-- Positive scalar precomposition preserves `manifoldTransverseSign4D` identically! -/
lemma v6attack_manifoldTransverseSign4D_scale_left
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {f₁ f₂ : Euc 2 → M} {g : Euc 2 → Euc 2} {y x₂ : Euc 2} {c_sc : ℝ} (hc_sc : 0 < c_sc)
    (hg_ev : g =ᶠ[𝓝 y] fun z => c_sc • z)
    (hf₁_diff : DifferentiableAt ℝ (chartAt Euc4 (f₁ (g y)) ∘ f₁) (g y)) :
    manifoldTransverseSign4D orient (f₁ ∘ g) f₂ y x₂ =
      manifoldTransverseSign4D orient f₁ f₂ (g y) x₂ := by
  unfold manifoldTransverseSign4D transverseSign
  dsimp only [Function.comp_apply]
  set e := chartAt Euc4 (f₁ (g y))
  have hcomp_ev : (e ∘ f₁ ∘ g) =ᶠ[𝓝 y] (fun z => (e ∘ f₁) (c_sc • z)) :=
    hg_ev.mono fun z hz => by simp [Function.comp_apply, hz]
  have hgy : g y = c_sc • y := hg_ev.self_of_nhds
  have hd_sc : HasFDerivAt (fun z : Euc 2 => c_sc • z) (c_sc • ContinuousLinearMap.id ℝ (Euc 2)) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).const_smul c_sc
  have hd_comp : HasFDerivAt (fun z : Euc 2 => (e ∘ f₁) (c_sc • z))
      ((fderiv ℝ (e ∘ f₁) (g y)).comp (c_sc • ContinuousLinearMap.id ℝ (Euc 2))) y := by
    have h1 : HasFDerivAt (e ∘ f₁) (fderiv ℝ (e ∘ f₁) (g y)) (c_sc • y) := by
      rw [← hgy]; exact hf₁_diff.hasFDerivAt
    exact h1.comp y hd_sc
  have hfd_eq : fderiv ℝ (e ∘ f₁ ∘ g) y = c_sc • fderiv ℝ (e ∘ f₁) (g y) := by
    rw [hcomp_ev.fderiv_eq, hd_comp.fderiv]
    ext v; simp
  let D_sc : Euc4 →ₗ[ℝ] Euc4 :=
    { toFun := fun z => WithLp.toLp 2 ![c_sc * z 0, c_sc * z 1, z 2, z 3]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [mul_left_comm] }
  have hT_eq : (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ f₁ ∘ g) (e ∘ f₂) y x₂).toLinearMap =
      (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ f₁) (e ∘ f₂) (g y) x₂).toLinearMap.comp D_sc := by
    ext z
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, transverseDiffMap,
      add_apply, ContinuousLinearMap.comp_apply, hfd_eq, FunLike.coe_smul, Pi.smul_apply]
    have h1 : projLeft (show 2 + 2 = 4 by norm_num) (D_sc z) = c_sc • projLeft (show 2 + 2 = 4 by norm_num) z := by
      ext i; fin_cases i <;> simp [projLeft, prodEucEquiv, D_sc]
    have h2 : projRight (show 2 + 2 = 4 by norm_num) (D_sc z) = projRight (show 2 + 2 = 4 by norm_num) z := by
      ext i; fin_cases i <;> simp [projRight, prodEucEquiv, D_sc]
    rw [h1, h2, map_smul]
  have hdet_D : LinearMap.det D_sc = c_sc ^ 2 := by
    let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B]
    have hM : LinearMap.toMatrix B B D_sc = Matrix.diagonal (![c_sc, c_sc, (1 : ℝ), 1] : Fin 4 → ℝ) := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      have hBj : B j = EuclideanSpace.single j (1 : ℝ) := by
        ext k; simp [B, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      rw [hBj]
      fin_cases i <;> fin_cases j <;> simp [B, D_sc, Matrix.diagonal, EuclideanSpace.single]
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]; simp; ring
  have hdet_eq : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ f₁ ∘ g) (e ∘ f₂) y x₂).toLinearMap =
      LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ f₁) (e ∘ f₂) (g y) x₂).toLinearMap * c_sc ^ 2 := by
    rw [hT_eq, LinearMap.det_comp, hdet_D]
  have hc2 : 0 < c_sc ^ 2 := sq_pos_of_pos hc_sc
  rw [hdet_eq]
  set d := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ f₁) (e ∘ f₂) (g y) x₂).toLinearMap
  have hpos_iff : 0 < d * c_sc ^ 2 ↔ 0 < d := mul_pos_iff_of_pos_right hc2
  have hneg_iff : d * c_sc ^ 2 < 0 ↔ d < 0 := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  by_cases h1 : 0 < d
  · rw [ite_eq_left (hpos_iff.mpr h1), ite_eq_left h1]
  · rw [ite_eq_right (mt hpos_iff.mp h1), ite_eq_right h1]
    by_cases h2 : d < 0
    · rw [ite_eq_left (hneg_iff.mpr h2), ite_eq_left h2]
    · rw [ite_eq_right (mt hneg_iff.mp h2), ite_eq_right h2]

/-- Reparameterize any `SmoothCap4D b` by the radial compression `ψ` (`v6attack_radial_compress_euc2`),
preserving `Set.range framing`, `Set.range core`, `open_disj_bdy`, `doublePoints.Finite`, and
`manifoldTransverseSign4D` on `ball 0 (1/4)`, while pulling every core point in `closedBall 0 R`
strictly inside `ball 0 (1 / 2)`! -/
theorem v6attack_radial_compress_cap_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {R : ℝ} (hR_gt : (1 / 2 : ℝ) < R) (hR_lt : R < 1) :
    ∃ (C' : SmoothCap4D b) (φ_h : Euc 2 ≃ₜ Euc 2),
      ContDiff ℝ ∞ φ_h ∧ ContDiff ℝ ∞ φ_h.symm ∧
      (∀ x, ‖x‖ ≤ R → φ_h x = (1 / (4 * R)) • x) ∧
      (∀ y, ‖y‖ ≤ 1 / 4 → φ_h.symm y = (4 * R) • y) ∧
      (∀ y, ‖φ_h.symm y‖ ≤ R → ‖y‖ < 1 / 2) ∧
      (∀ x, ‖φ_h x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧
      (∀ y, ‖φ_h.symm y‖ ≤ 1 ↔ ‖y‖ ≤ 1) ∧
      (∀ y, Function.Bijective (fderiv ℝ φ_h.symm y)) ∧
      discCoreMap4D C'.disc = discCoreMap4D C.disc ∘ φ_h.symm ∧
      Set.range C'.disc.framing = Set.range C.disc.framing ∧
      Set.range C'.disc.core = Set.range C.disc.core ∧
      (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} =
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      (C.disc.doublePoints.Finite → C'.disc.doublePoints.Finite) ∧
      (∀ (orient : SmoothOrientation4D M) (f₂ : Euc 2 → M) (y x₂ : Euc 2), ‖y‖ < 1 / 4 →
        manifoldTransverseSign4D orient (discCoreMap4D C'.disc) f₂ y x₂ =
          manifoldTransverseSign4D orient (discCoreMap4D C.disc) f₂ (φ_h.symm y) x₂) := by
  obtain ⟨φ, ψ, hφ_cd, hψ_cd, hψφ, hφψ, hφ_bij, hψ_bij, hφ_out, hψ_out, hφ_in, hψ_in,
      hφ_le1, hφ_lt1, hψ_le1, hψ_lt1, hψ_pull⟩ :=
    v6attack_radial_compress_euc2 hR_gt hR_lt
  let φ_h : Euc 2 ≃ₜ Euc 2 :=
    { toFun := φ
      invFun := ψ
      left_inv := hψφ
      right_inv := hφψ
      continuous_toFun := hφ_cd.continuous
      continuous_invFun := hψ_cd.continuous }
  let T : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (ψ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let T_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (φ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hT_cd : ContDiff ℝ ∞ T :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((hψ_cd.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
        (contDiff_snd.comp euc4ToEuc2Prod_contDiff))
  have hTinv_cd : ContDiff ℝ ∞ T_inv :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((hφ_cd.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
        (contDiff_snd.comp euc4ToEuc2Prod_contDiff))
  have hTinvT : ∀ z, T_inv (T z) = z := fun z => by
    dsimp only [T, T_inv]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hφψ, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hTTinv : ∀ z, T (T_inv z) = z := fun z => by
    dsimp only [T, T_inv]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hψφ, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hT_fderiv_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ T z) := fun z => by
    have hd1 := hT_cd.differentiable (by simp) z
    have hd2 := hTinv_cd.differentiable (by simp) (T z)
    have hcomp1 : (fderiv ℝ T_inv (T z)).comp (fderiv ℝ T z) = ContinuousLinearMap.id ℝ Euc4 := by
      have h1 := (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv
      have h2 : T_inv ∘ T = id := funext hTinvT
      rw [h2, fderiv_id] at h1; exact h1.symm
    have hcomp2 : (fderiv ℝ T z).comp (fderiv ℝ T_inv (T z)) = ContinuousLinearMap.id ℝ Euc4 := by
      have hd1' : DifferentiableAt ℝ T (T_inv (T z)) := by rw [hTinvT]; exact hd1
      have h1 := (hd1'.hasFDerivAt.comp (T z) hd2.hasFDerivAt).fderiv
      have h2 : T ∘ T_inv = id := funext hTTinv
      rw [h2, fderiv_id, hTinvT] at h1; exact h1.symm
    refine ⟨fun a b hab => ?_, fun w => ⟨fderiv ℝ T_inv (T z) w, ?_⟩⟩
    · have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp1
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, ← hb, hab]
    · have hw := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) hcomp2
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hw
  let mapD : ClosedD2 ≃ₜ ClosedD2 :=
    { toFun := fun u => ⟨ψ u.1, mem_closedBall_zero_iff.mpr ((hψ_le1 u.1).mpr (mem_closedBall_zero_iff.mp u.2))⟩
      invFun := fun u => ⟨φ u.1, mem_closedBall_zero_iff.mpr ((hφ_le1 u.1).mpr (mem_closedBall_zero_iff.mp u.2))⟩
      left_inv := fun u => Subtype.ext (hφψ u.1)
      right_inv := fun u => Subtype.ext (hψφ u.1)
      continuous_toFun := Continuous.subtype_mk (hψ_cd.continuous.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (hφ_cd.continuous.comp continuous_subtype_val) _ }
  let mapH : StandardHandle ≃ₜ StandardHandle := mapD.prodCongr (Homeomorph.refl ClosedD2)
  have hmapH_euc4 : ∀ p : StandardHandle, handleToEuc4 (mapH p) = T (handleToEuc4 p) := fun p => by
    change euc2ProdToEuc4 (ψ p.1.1, p.2.1) = T (euc2ProdToEuc4 (p.1.1, p.2.1))
    dsimp only [T]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hmapH_att : ∀ p : attachingRegion, mapH p.1 = p.1 := fun p => by
    have hn : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    apply Prod.ext
    · apply Subtype.ext; change ψ p.1.1.1 = p.1.1.1
      exact hψ_out p.1.1.1 (by rw [hn]; linarith)
    · rfl
  let framing' : C(StandardHandle, M) := C.disc.framing.comp ⟨mapH, mapH.continuous⟩
  let extMap' : Euc4 → M := C.disc.extMap ∘ T
  have hextMap'_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extMap' :=
    C.disc.contMDiff_extMap.comp hT_cd.contMDiff
  have hextMap'_eq : ∀ p : StandardHandle, extMap' (handleToEuc4 p) = framing' p := fun p => by
    change C.disc.extMap (T (handleToEuc4 p)) = C.disc.framing (mapH p)
    rw [← hmapH_euc4 p, C.disc.extMap_eq]
  have hrange_fr : Set.range framing' = Set.range C.disc.framing := by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨mapH p, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨mapH.symm p, by change C.disc.framing (mapH (mapH.symm p)) = _; simp⟩
  let disc' : CInfFramedDisc b :=
    { framing := framing'
      agrees_boundary := fun p => by
        change C.disc.framing (mapH p.1) = b.map p
        rw [hmapH_att p]; exact C.disc.agrees_boundary p
      disjoint_K := by rw [hrange_fr]; exact C.disc.disjoint_K
      locally_injective := fun p => by
        obtain ⟨U, hU_nhds, hU_inj⟩ := C.disc.locally_injective (mapH p)
        refine ⟨mapH ⁻¹' U, mapH.continuous.continuousAt.preimage_mem_nhds hU_nhds, ?_⟩
        intro a ha b hb hEq
        exact mapH.injective (hU_inj ha hb hEq)
      extMap := extMap'
      contMDiff_extMap := hextMap'_sm
      extMap_eq := hextMap'_eq }
  have hbij' : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (disc'.extMap (handleToEuc4 p)) ∘ disc'.extMap) (handleToEuc4 p)) := fun p => by
    have hEq_pt : disc'.extMap (handleToEuc4 p) = C.disc.extMap (handleToEuc4 (mapH p)) := by
      change C.disc.extMap (T (handleToEuc4 p)) = _; rw [hmapH_euc4 p]
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 (mapH p))) ∘ C.disc.extMap)
        (T (handleToEuc4 p)) := by
      rw [← hmapH_euc4 p]
      have hcm := (contMDiffAt_iff.mp (C.disc.contMDiff_extMap.contMDiffAt (x := handleToEuc4 (mapH p)))).2
      have hcd : ContDiffAt ℝ ∞ (chartAt Euc4 (C.disc.extMap (handleToEuc4 (mapH p))) ∘ C.disc.extMap)
          (handleToEuc4 (mapH p)) := by
        simpa [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, contDiffWithinAt_univ] using hcm
      exact hcd.differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ T (handleToEuc4 p) := hT_cd.differentiable (by simp) _
    have hchain : fderiv ℝ (chartAt Euc4 (disc'.extMap (handleToEuc4 p)) ∘ disc'.extMap) (handleToEuc4 p) =
        (fderiv ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 (mapH p))) ∘ C.disc.extMap)
          (handleToEuc4 (mapH p))).comp (fderiv ℝ T (handleToEuc4 p)) := by
      change fderiv ℝ ((chartAt Euc4 (disc'.extMap (handleToEuc4 p)) ∘ C.disc.extMap) ∘ T) (handleToEuc4 p) = _
      rw [hEq_pt]
      have h1 := (hd1.hasFDerivAt.comp (handleToEuc4 p) hd2.hasFDerivAt).fderiv
      rw [← hmapH_euc4 p] at h1; exact h1
    rw [hchain]
    exact (C.bij_fderiv (mapH p)).comp (hT_fderiv_bij (handleToEuc4 p))
  have hopen_eq : disc'.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} =
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
    ext y; constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mapH p, by simpa [OpenD2, mem_ball_zero_iff, mapH, mapD] using (hψ_lt1 p.1.1).mpr (mem_ball_zero_iff.mp hp), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨mapH.symm p, ?_, by change C.disc.framing (mapH (mapH.symm p)) = _; simp⟩
      simpa [OpenD2, mem_ball_zero_iff, mapH, mapD] using (hφ_lt1 p.1.1).mpr (mem_ball_zero_iff.mp hp)
  let C' : SmoothCap4D b := ⟨disc', hbij', by rw [hopen_eq]; exact C.open_disj_bdy⟩
  have hcore_map : discCoreMap4D C'.disc = discCoreMap4D C.disc ∘ φ_h.symm := by
    funext y
    change C.disc.extMap (T (euc2ProdToEuc4 (y, (0 : Euc 2)))) =
      C.disc.extMap (euc2ProdToEuc4 (ψ y, (0 : Euc 2)))
    dsimp only [T]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hrange_core : Set.range C'.disc.core = Set.range C.disc.core := by
    ext y; constructor
    · rintro ⟨u, rfl⟩; exact ⟨mapD u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨mapD.symm u, by change C.disc.core (mapD (mapD.symm u)) = _; simp⟩
  have hdp_fin : C.disc.doublePoints.Finite → C'.disc.doublePoints.Finite := fun hfin => by
    refine (hfin.image (Prod.map mapD.symm mapD.symm)).subset ?_
    rintro ⟨u, v⟩ ⟨hne, hEq⟩
    refine ⟨(mapD u, mapD v), ⟨fun h => hne (mapD.injective h), hEq⟩, ?_⟩
    simp
  have hsign : ∀ (orient : SmoothOrientation4D M) (f₂ : Euc 2 → M) (y x₂ : Euc 2), ‖y‖ < 1 / 4 →
      manifoldTransverseSign4D orient (discCoreMap4D C'.disc) f₂ y x₂ =
        manifoldTransverseSign4D orient (discCoreMap4D C.disc) f₂ (φ_h.symm y) x₂ := by
    intro orient f₂ y x₂ hy
    rw [hcore_map]
    have hev : (φ_h.symm : Euc 2 → Euc 2) =ᶠ[𝓝 y] fun z => (4 * R) • z :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy))
        fun z hz => hψ_in z (mem_ball_zero_iff.mp hz).le
    have hcd_core : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C.disc) :=
      C.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hdiff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D C.disc (φ_h.symm y)) ∘ discCoreMap4D C.disc)
        (φ_h.symm y) := by
      have hcm := (contMDiffAt_iff.mp (hcd_core.contMDiffAt (x := φ_h.symm y))).2
      have hcd : ContDiffAt ℝ ∞ (chartAt Euc4 (discCoreMap4D C.disc (φ_h.symm y)) ∘ discCoreMap4D C.disc)
          (φ_h.symm y) := by
        simpa [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, contDiffWithinAt_univ] using hcm
      exact hcd.differentiableAt (by simp)
    exact v6attack_manifoldTransverseSign4D_scale_left orient (by linarith) hev hdiff
  exact ⟨C', φ_h, hφ_cd, hψ_cd, hφ_in, hψ_in, hψ_pull, hφ_le1, hψ_le1, hψ_bij,
    hcore_map, hrange_fr, hrange_core, hopen_eq, hdp_fin, hsign⟩

end RadialCapCompress

#print axioms v6attack_resmooth_tubed_whitney_band_margin_shell_c0
#print axioms v6attack_radial_compress_euc2
#print axioms v6attack_radial_compress_cap_4d

end Poincare4DModern.Core
