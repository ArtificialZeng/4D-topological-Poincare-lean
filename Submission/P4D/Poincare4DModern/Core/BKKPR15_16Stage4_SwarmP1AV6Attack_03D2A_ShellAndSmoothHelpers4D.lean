import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D1_BandMarginFromFill4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04G_OuterCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B1_CrossGeneric4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanRebase4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step D — Module 03D2A: Parametric `(c, L)`-Shell Band-Margin Re-Smoothing & Smooth Cover / Twist-Slot Helpers

Provides the clean geometric building blocks for Step D (`03D2B` / `03D2C`):
1. **`v6attack_hasControlDiameter_of_shell_lip`** & **`v6attack_resmooth_tubed_whitney_band_margin_shell`**:
   Upgrades `03D1`'s `3/10`-shell band-margin re-smoothing to arbitrary `(c, L)` with
   `0 < c`, `0 ≤ L`, `2 * c + c * L ≤ 1` (in particular **`c = 9/20, L = 1/12`** for
   `extra05_r2WhitRadius = chainControlRadius (extra05_topCapRadius η_fill) 3`, where
   `2 * (9/20) + (9/20) * (1/12) = 15/16 ≤ 1`!).
2. **`v6attack_isCompact_closedShell`** & **`v6attack_locallyFinite_closedShell_of_collar_lf`**:
   Automatically deduces compactness and local finiteness of closed `c`-shells around `p₀ i`
   from `IsProperMap r` and collar local finiteness.
3. **`v6attack_smooth_lens_cover`**:
   Covers compact `parabLens2D` of any `FramedWhitneyDiscOnCollar4D` by finitely many globally
   `ContMDiff ∞` maps `Euc 2 → M` agreeing affinely with `W.wCore` on `closedBall 0 1`, enabling
   earlier Whitney discs `W j` to be fed directly into `surf` of `03D1`.
4. **`v6attack_outer_twist_slot_generic`**:
   Generic outer-collar twist-slot transversality and hit characterization for `collarTwistMap`
   on `parabSheetG` matching `discCoreMap4D D_G ∘ φ_G`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ShellAndBandMargin

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma v6attack_chain3_lipschitz_twelfth (ε : ControlRadius) (x y : HalfLine) :
    |chainControlRadius ε 3 (by omega) x - chainControlRadius ε 3 (by omega) y| ≤
      (1 / 12 : ℝ) * dist x y := by
  have h := chainControlRadius_lipschitz ε (N := 3) (by omega) x y
  norm_num at h
  exact h

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Any set inside the open `c * η (r p₀)` shell around `p₀` has literal
`HasControlDiameter r η S` whenever `η` is `L`-Lipschitz and `2 * c + c * L ≤ 1`. -/
theorem v6attack_hasControlDiameter_of_shell_lip
    {r : M → HalfLine} {η : ControlRadius} {c L : ℝ}
    (_hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η x - η y| ≤ L * dist x y)
    {p₀ : M} {S : Set M}
    (hS : ∀ y ∈ S, dist (r p₀) (r y) < c * η (r p₀)) :
    HasControlDiameter r η S := by
  intro x hx y hy
  have hx' := hS x hx
  have hy' := hS y hy
  have hR : 0 < η (r p₀) := η.pos (r p₀)
  have htri : dist (r x) (r y) < 2 * c * η (r p₀) := by
    have h1 := dist_triangle (r x) (r p₀) (r y)
    rw [dist_comm (r x) (r p₀)] at h1
    linarith
  have hlip := (abs_le.mp (hη_lip (r p₀) (r x))).2
  have hLbound : L * dist (r p₀) (r x) ≤ L * (c * η (r p₀)) :=
    mul_le_mul_of_nonneg_left hx'.le hL
  have hηx : (1 - c * L) * η (r p₀) ≤ η (r x) := by nlinarith
  have hcmp : 2 * c * η (r p₀) ≤ (1 - c * L) * η (r p₀) := by nlinarith
  linarith

/-- **Parametric `(c, L)`-Shell Band-Margin Tight Re-Smoothing**:
Upgrades `v6attack_resmooth_tubed_whitney_band_margin_tight` (`03D1`) from `3/10` (`1`-Lipschitz)
to any `(c, L)` with `0 < c`, `0 ≤ L`, `2 * c + c * L ≤ 1` (in particular `c = 9/20, L = 1/12`!). -/
theorem v6attack_resmooth_tubed_whitney_band_margin_shell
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
          Metric.thickening ρ_c parabLensBdry4D) := by
  let R : ℝ := η_r2W (r p₀)
  have hR_pos : 0 < R := η_r2W.pos (r p₀)
  let D_diam : ℝ := 2 * c * R
  have hD_pos : 0 < D_diam := by positivity
  let K_shell : Set M := {y : M | c * R ≤ dist (r p₀) (r y)}
  have hKtot_cl : IsClosed (K_full ∪ K_shell) :=
    hK_full.union (isClosed_le continuous_const (continuous_const.dist hr))
  obtain ⟨D_bdry, hDbdry_bdy, hDbdry_sub⟩ := close3_lens_to_bdry_fill hf_cont hf_bdry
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
  have h12 : ∀ t, δ₀_c t ≤ chainControlRadius δ₁_c 2 (by omega) t := fun t => by
    simpa [δ₀_c, δ₁_c, r2bConstRadius] using (r2bConstRadius_chain2_eq D_diam hD_pos t).ge
  have h23 : ∀ t, δ₁_c t ≤ chainControlRadius δ₂_c 2 (by omega) t := fun t => by
    have h := r2bConstRadius_chain2_eq (8 * D_diam) (by positivity) t
    have heq : 8 * (8 * D_diam) = 64 * D_diam := by ring
    simpa [δ₁_c, δ₂_c, r2bConstRadius, heq] using h.ge
  have h34 : ∀ t, δ₂_c t ≤ chainControlRadius δ₃_c 2 (by omega) t := fun t => by
    have h := r2bConstRadius_chain2_eq (64 * D_diam) (by positivity) t
    have heq : 8 * (64 * D_diam) = 512 * D_diam := by ring
    simpa [δ₂_c, δ₃_c, r2bConstRadius, heq] using h.ge
  obtain ⟨W_raw, τ, hτ4, hτ8, hlam_eps, hlam_rho, hW_surf, hW_pts, hW_cur, hW_band, hW_outer⟩ :=
    v6attack_close3_framed_whitney_disc_band_margin_of_bdry_fill hr (fun _ => le_rfl) h12
      (fun t => (h12 t).trans (chainControlRadius_le_self _ (by omega) t)) h23 h34
      hKtot_cl hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
      (hshell_diam hΦ_shell) hΦ_disj_tot hQ_closed hQ_col_clear
      hsurf_sm hP_fin hKc_cpt hcurve_sm D_bdry hDbdry_bdy hDbdry_disj (hshell_diam hDbdry_shell)
  have hW_in_shell : ∀ y ∈ W_raw.Ψ_W '' Metric.thickening W_raw.r_W parabLens4D,
      dist (r p₀) (r y) < c * R := fun y hy => by
    by_contra hge; push Not at hge
    exact Set.disjoint_left.mp W_raw.disj_K hy (Or.inr hge)
  exact ⟨r2b_repackage_whitney_disc W_raw subset_union_left
      (v6attack_hasControlDiameter_of_shell_lip hc hL hcL hη_lip hW_in_shell),
    τ, hW_in_shell, hτ4, hτ8, hlam_eps, hlam_rho, hW_surf, hW_pts, hW_cur, hW_band, hW_outer⟩

end ShellAndBandMargin

section ShellLocalFiniteness

variable {M : Type} [MetricSpace M]

lemma v6attack_isCompact_closedBall_halfLine (t : HalfLine) (R : ℝ) :
    IsCompact (Metric.closedBall t R) := by
  have hsub : ((↑) : HalfLine → ℝ) '' Metric.closedBall t R =
      Set.Ici (0 : ℝ) ∩ Metric.closedBall (t : ℝ) R := by
    ext x; constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.2, hs⟩
    · rintro ⟨hx0, hxB⟩
      exact ⟨⟨x, hx0⟩, hxB, rfl⟩
  have himg : IsCompact (((↑) : HalfLine → ℝ) '' Metric.closedBall t R) := by
    rw [hsub]
    exact (isCompact_closedBall (t : ℝ) R).inter_left isClosed_Ici
  exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr himg

lemma v6attack_isCompact_closedShell
    {r : M → HalfLine} (hr_proper : IsProperMap r)
    (η : ControlRadius) (c : ℝ) (p₀ : M) :
    IsCompact {y : M | dist (r p₀) (r y) ≤ c * η (r p₀)} := by
  have heq : {y : M | dist (r p₀) (r y) ≤ c * η (r p₀)} =
      r ⁻¹' Metric.closedBall (r p₀) (c * η (r p₀)) := by
    ext y; simp [Metric.mem_closedBall, dist_comm]
  rw [heq]
  exact hr_proper.isCompact_preimage (v6attack_isCompact_closedBall_halfLine _ _)

/-- Automatic compactness & local finiteness of closed `c`-shells around `p₀ i`
from `IsProperMap r`, `L`-Lipschitz `η` (`c * L < 1`), and any locally finite witness `A i`
meeting each closed `c`-shell. -/
theorem v6attack_locallyFinite_closedShell_of_collar_lf
    {r : M → HalfLine} (hr_proper : IsProperMap r)
    {η : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : c * L < 1)
    (hη_lip : ∀ x y : HalfLine, |η x - η y| ≤ L * dist x y)
    {Idx : Type} {A : Idx → Set M} (hA_lf : LocallyFinite A)
    {p₀ : Idx → M}
    (hA_ne : ∀ i : Idx, ∃ y ∈ A i, dist (r (p₀ i)) (r y) ≤ c * η (r (p₀ i))) :
    LocallyFinite (fun i : Idx => {y : M | dist (r (p₀ i)) (r y) ≤ c * η (r (p₀ i))}) := by
  intro x
  let U : Set M := r ⁻¹' Metric.ball (r x) 1
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage hr_proper.continuous
  have hxU : x ∈ U := by simp [U]
  have hJ_cpt : IsCompact (Metric.closedBall (r x) 1) :=
    v6attack_isCompact_closedBall_halfLine (r x) 1
  obtain ⟨M₀, hM₀⟩ := (hJ_cpt.image η.continuous_toFun).isBounded.subset_closedBall (0 : ℝ)
  let M₁ : ℝ := max M₀ 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hη_le : ∀ t ∈ Metric.closedBall (r x) 1, η t ≤ M₁ := fun t ht => by
    have hm := hM₀ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (η.pos t).le] at hm
    exact hm.trans (le_max_left _ _)
  have hden_pos : 0 < 1 - c * L := by linarith
  let B₁ : ℝ := c * M₁ / (1 - c * L)
  let B₃ : ℝ := 1 + B₁ + c * (M₁ + L * B₁)
  let K_big : Set M := r ⁻¹' Metric.closedBall (r x) B₃
  have hKbig_cpt : IsCompact K_big :=
    hr_proper.isCompact_preimage (v6attack_isCompact_closedBall_halfLine (r x) B₃)
  have hfin_big : {i : Idx | (A i ∩ K_big).Nonempty}.Finite :=
    hA_lf.finite_nonempty_inter_compact hKbig_cpt
  refine ⟨U, hU_open.mem_nhds hxU, hfin_big.subset fun i hi => ?_⟩
  rcases hi with ⟨y, hyS, hyU⟩
  have hry_ball : r y ∈ Metric.closedBall (r x) 1 := Metric.ball_subset_closedBall hyU
  have hηy : η (r y) ≤ M₁ := hη_le (r y) hry_ball
  have hlip := (abs_le.mp (hη_lip (r (p₀ i)) (r y))).2
  have hηp : η (r (p₀ i)) ≤ η (r y) + L * dist (r (p₀ i)) (r y) := by linarith
  have hdist_py : dist (r (p₀ i)) (r y) ≤ B₁ := by
    have h1 : (1 - c * L) * dist (r (p₀ i)) (r y) ≤ c * M₁ := by
      have hyS' : dist (r (p₀ i)) (r y) ≤ c * η (r (p₀ i)) := hyS
      nlinarith [hc, hL, hyS', hηp, hηy]
    exact (le_div_iff₀ hden_pos).mpr (by linarith)
  have hηp_le : η (r (p₀ i)) ≤ M₁ + L * B₁ := by nlinarith
  obtain ⟨z, hzA, hzp⟩ := hA_ne i
  refine ⟨z, hzA, ?_⟩
  change dist (r z) (r x) ≤ B₃
  have h1 := dist_triangle (r z) (r (p₀ i)) (r x)
  have h2 := dist_triangle (r (p₀ i)) (r y) (r x)
  rw [dist_comm (r z) (r (p₀ i))] at h1
  have hyx : dist (r y) (r x) ≤ 1 := Metric.mem_closedBall.mp hry_ball
  dsimp only [B₃]
  nlinarith

end ShellLocalFiniteness

section BumpAffine2D

/-- Smooth radial cutoff `g_{c, rad}(u) = c + (rad * χ(‖u‖²)) • u` equal to `c + rad • u` on
`‖u‖ ≤ 1` and mapping all of `Euc 2` into `ball c (2 * rad)`. -/
def v6attackBumpAffine2D (c : Euc 2) (rad : ℝ) (u : Euc 2) : Euc 2 :=
  c + (rad * (1 - Real.smoothTransition (‖u‖ ^ 2 - 1))) • u

lemma v6attackBumpAffine2D_contDiff (c : Euc 2) (rad : ℝ) :
    ContDiff ℝ ∞ (v6attackBumpAffine2D c rad) := by
  have hnsq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := by
    have heq : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 := by
      funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hχ : ContDiff ℝ ∞ (fun u : Euc 2 => rad * (1 - Real.smoothTransition (‖u‖ ^ 2 - 1))) :=
    contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp (hnsq.sub contDiff_const)))
  exact contDiff_const.add (hχ.smul contDiff_id)

lemma v6attackBumpAffine2D_eq_affine {c : Euc 2} {rad : ℝ} {u : Euc 2} (hu : ‖u‖ ≤ 1) :
    v6attackBumpAffine2D c rad u = c + rad • u := by
  unfold v6attackBumpAffine2D
  have hle : ‖u‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg u]
  rw [Real.smoothTransition.zero_of_nonpos hle]; simp

lemma v6attackBumpAffine2D_mem_ball {c : Euc 2} {rad : ℝ} (hrad : 0 < rad) (u : Euc 2) :
    v6attackBumpAffine2D c rad u ∈ Metric.ball c (2 * rad) := by
  rw [Metric.mem_ball, dist_eq_norm]
  unfold v6attackBumpAffine2D
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have h0 := Real.smoothTransition.nonneg (‖u‖ ^ 2 - 1)
  have h1 := Real.smoothTransition.le_one (‖u‖ ^ 2 - 1)
  by_cases h2 : 2 ≤ ‖u‖ ^ 2
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    simp; linarith
  · push Not at h2
    have hnonneg : 0 ≤ rad * (1 - Real.smoothTransition (‖u‖ ^ 2 - 1)) := by nlinarith
    rw [abs_of_nonneg hnonneg]
    have hnu : ‖u‖ < 2 := by nlinarith [norm_nonneg u]
    have hle1 : rad * (1 - Real.smoothTransition (‖u‖ ^ 2 - 1)) ≤ rad := by nlinarith
    have hmul : rad * (1 - Real.smoothTransition (‖u‖ ^ 2 - 1)) * ‖u‖ ≤ rad * ‖u‖ :=
      mul_le_mul_of_nonneg_right hle1 (norm_nonneg u)
    nlinarith [hrad, hnu, hmul]

end BumpAffine2D

section SmoothLensCoverAndTwistSlot

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Finite globally-`C^∞` cover of `parabLens2D` for an existing `FramedWhitneyDiscOnCollar4D`:
each `surf a : Euc 2 → M` is globally `ContMDiff ∞`, equals `W.wCore (c a + rad a • u)` on
`closedBall 0 1`, and the open balls `ball (c a) (rad a / 2)` cover `parabLens2D`. -/
theorem v6attack_smooth_lens_cover
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col) :
    ∃ (N : ℕ) (c : Fin N → Euc 2) (rad : Fin N → ℝ) (surf : Fin N → Euc 2 → M),
      (∀ a, 0 < rad a) ∧
      (∀ a, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf a)) ∧
      (∀ a (u : Euc 2), ‖u‖ ≤ 1 → surf a u = W.wCore (c a + rad a • u)) ∧
      (parabLens2D ⊆ ⋃ a : Fin N, Metric.ball (c a) (rad a / 2)) ∧
      (∀ (f : Euc 2 → M) (p : Euc 2),
        (∀ a : Fin N, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 f (surf a) p u) →
        ∀ q ∈ parabLens2D, IsManifoldTransverseAt 4 f W.wCore p q) := by
  classical
  let rad₀ : ℝ := W.r_W / 4
  have hrad₀ : 0 < rad₀ := by positivity [W.hrW_pos]
  obtain ⟨t_set, ht_sub, ht_fin, ht_cov⟩ :=
    isCompact_parabLens2D.elim_finite_subcover_image
      (c := fun x : Euc 2 => Metric.ball x (rad₀ / 2))
      (fun x _ => Metric.isOpen_ball)
      (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self (half_pos hrad₀)))
  let t_fin : Finset (Euc 2) := ht_fin.toFinset
  have ht_sub' : ∀ x ∈ t_fin, x ∈ parabLens2D := fun x hx => ht_sub (ht_fin.mem_toFinset.mp hx)
  let e : Fin t_fin.card ≃ {x // x ∈ t_fin} := t_fin.equivFin.symm
  let c : Fin t_fin.card → Euc 2 := fun a => (e a).1
  let rad : Fin t_fin.card → ℝ := fun _ => rad₀
  let inc : Euc 2 → Euc4 := fun q => WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]
  have hinc_cd : ContDiff ℝ ∞ inc := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k
    · exact contDiff_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · exact contDiff_const
  have hball_th : ∀ a (q : Euc 2), q ∈ Metric.ball (c a) (2 * rad a) →
      inc q ∈ Metric.thickening W.r_W parabLens4D := fun a q hq => by
    have hca : c a ∈ parabLens2D := ht_sub' (e a).1 (e a).2
    refine Metric.mem_thickening_iff.mpr ⟨inc (c a), ⟨rfl, rfl, hca⟩, ?_⟩
    have hdist : dist (inc q) (inc (c a)) = dist q (c a) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖inc q - inc (c a)‖ ^ 2 = ‖q - c a‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [inc, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (inc q - inc (c a)), norm_nonneg (q - c a)]
    rw [hdist]
    have hq' : dist q (c a) < 2 * rad₀ := Metric.mem_ball.mp hq
    dsimp only [rad₀] at hq'; linarith [W.hrW_pos]
  let surf : Fin t_fin.card → Euc 2 → M := fun a u => W.wCore (v6attackBumpAffine2D (c a) (rad a) u)
  refine ⟨t_fin.card, c, rad, surf, fun _ => hrad₀, ?_, ?_, ?_, ?_⟩
  · intro a u
    have hmem : inc (v6attackBumpAffine2D (c a) (rad a) u) ∈ Metric.thickening W.r_W parabLens4D :=
      hball_th a _ (v6attackBumpAffine2D_mem_ball hrad₀ u)
    have hΨ := W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds hmem)
    exact hΨ.comp u (hinc_cd.comp (v6attackBumpAffine2D_contDiff (c a) (rad a))).contMDiff.contMDiffAt
  · intro a u hu
    dsimp only [surf]
    rw [v6attackBumpAffine2D_eq_affine hu]
  · intro q hq
    obtain ⟨x, hx, hqx⟩ := Set.mem_iUnion₂.mp (ht_cov hq)
    refine Set.mem_iUnion.mpr ⟨e.symm ⟨x, ht_fin.mem_toFinset.mpr hx⟩, ?_⟩
    simpa [c, rad] using hqx
  · intro f p htr q hq
    obtain ⟨x, hx, hqx⟩ := Set.mem_iUnion₂.mp (ht_cov hq)
    let a : Fin t_fin.card := e.symm ⟨x, ht_fin.mem_toFinset.mpr hx⟩
    have hca : c a = x := by simp [c, a]
    let u : Euc 2 := rad₀⁻¹ • (q - c a)
    have hu_lt : ‖u‖ < 1 / 2 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrad₀.le)]
      have hdist : ‖q - c a‖ < rad₀ / 2 := by
        rw [hca]; simpa [Metric.mem_ball, dist_eq_norm] using hqx
      rw [inv_mul_lt_iff₀ hrad₀]; linarith
    have hu_cb : u ∈ Metric.closedBall (0 : Euc 2) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have htr_a := htr a u hu_cb
    let aff : Euc 2 → Euc 2 := fun v => c a + rad₀ • v
    have haff_u : aff u = q := by
      dsimp only [aff, u]
      rw [smul_smul, mul_inv_cancel₀ hrad₀.ne', one_smul, add_sub_cancel]
    have hsurf_ev : surf a =ᶠ[𝓝 u] W.wCore ∘ aff := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show u ∈ Metric.ball (0 : Euc 2) 1 by
        rw [Metric.mem_ball, dist_zero_right]; linarith)] with v hv
      have hv1 : ‖v‖ ≤ 1 := by
        have := Metric.mem_ball.mp hv; rw [dist_zero_right] at this; exact this.le
      change W.wCore (v6attackBumpAffine2D (c a) rad₀ v) = W.wCore (aff v)
      rw [v6attackBumpAffine2D_eq_affine hv1]
    have hfd : HasFDerivAt aff (rad₀ • ContinuousLinearMap.id ℝ (Euc 2)) u :=
      ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul rad₀).const_add (c a)
    have haff_diff : DifferentiableAt ℝ aff u := hfd.differentiableAt
    have haff_bij : Function.Bijective (fderiv ℝ aff u) := by
      rw [hfd.fderiv]
      constructor
      · intro v₁ v₂ hEq
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] at hEq
        exact smul_right_injective (Euc 2) hrad₀.ne' hEq
      · intro w
        exact ⟨rad₀⁻¹ • w, by
          simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
            smul_smul, mul_inv_cancel₀ hrad₀.ne', one_smul]⟩
    have hW_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore q := by
      have hmem : inc q ∈ Metric.thickening W.r_W parabLens4D :=
        Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hq⟩
      exact (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds hmem)).comp q
        hinc_cd.contMDiff.contMDiffAt
    exact stage3_transverse_transfer_right haff_u haff_diff haff_bij hW_sm hsurf_ev htr_a

private lemma v6attack_slotCenter_lt {m : ℤ} (j : Fin m.natAbs) :
    |-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ))| < 1 / 4 := by
  have hn : 0 < (m.natAbs : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hbound : (j.1 : ℝ) + 1 ≤ (m.natAbs : ℝ) := by exact_mod_cast j.isLt
  have hp : 0 < ((j.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)) := by positivity
  have hq : ((j.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * (m.natAbs : ℝ))]
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma v6attack_slot_outer_open {ε lam c : ℝ}
    (hε : 0 < ε) (hεlt : ε < 1 / 4) (hlam : lam < (3 / 4 : ℝ) * ε) (hc : |c| < 1 / 4) :
    (WithLp.toLp 2 ![c, 1 - c ^ 2 - lam] : Euc 2) ∉
      lensInnerMap ε '' Metric.closedBall (0 : Euc 2) 1 := by
  rintro ⟨u, hu, he⟩
  have hcoord : (lensInnerMap ε u) 0 = c := congrArg (fun p : Euc 2 => p 0) he
  have hmargin := lensInnerMap_top_margin hε hεlt hu (by rw [hcoord]; linarith)
  have hsecond : (lensInnerMap ε u) 1 = 1 - c ^ 2 - lam := congrArg (fun p : Euc 2 => p 1) he
  rw [hcoord, hsecond] at hmargin
  linarith

private lemma v6attack_lensInner_closedImage_compact {ε : ℝ} (hε : 0 < ε) :
    IsCompact (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) 1) := by
  refine (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
    ((lensInnerMap_contDiffOn hε).continuousOn.mono ?_)
  intro u hu
  have h0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 2)
  have hb : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
  change u 0 ^ 2 < 1 + ε ^ 2
  rw [← sq_abs]
  nlinarith [abs_nonneg (u 0), sq_pos_of_pos hε]

/-- **Generic Outer-Collar Twist-Slot Transversality (`v6attack_outer_twist_slot_generic`)**:
At each of the `|W.m|` explicit boundary-twist slots `p_j = (c_j, 1 - c_j² - W.lam_box)`
on `parabSheetG`, `W.wCore` hits `D_G.core (φ_G (W.lam_box, c_j))` transversely! -/
theorem v6attack_outer_twist_slot_generic
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill K_G : Set M}
    {b_G : FramedDiskBoundary M K_G} (D_G : CInfFramedDisc b_G)
    {ρ_c δ_strip : ℝ} {Φ_col : Euc4 → M} {φ_G : Euc 2 ≃ₜ Euc 2}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hφG_cd : ContDiff ℝ ∞ φ_G) (hφG_inv : ContDiff ℝ ∞ φ_G.symm)
    (hδs0 : 0 < δ_strip) (hδs_lt : δ_strip < ρ_c / 4)
    (hlam_δ : W.lam_box < δ_strip)
    (hlam_ε : 34 * W.lam_box < (3 / 4 : ℝ) * W.ε)
    (hlam_ρ : 81 * W.lam_box < ρ_c / 8)
    (hφG_ball : φ_G '' {p : Euc 2 | |p 0| ≤ δ_strip ∧ |p 1| ≤ 1 + δ_strip} ⊆
      Metric.ball (0 : Euc 2) (1 / 2))
    (hΦ_sheetG : ∀ t s : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) =
        discCoreMap4D D_G (φ_G (WithLp.toLp 2 ![t, s])))
    (j : Fin W.m.natAbs) :
    let c := -(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ))
    let p : Euc 2 := WithLp.toLp 2 ![c, 1 - c ^ 2 - W.lam_box]
    let q : Euc 2 := WithLp.toLp 2 ![W.lam_box, c]
    let y : Euc 2 := φ_G q
    p ∈ parabLensInt2D ∧
    ‖y‖ < 1 / 2 ∧
    W.wCore p = D_G.core ⟨y, ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) (by
      exact hφG_ball ⟨q, ⟨by change |W.lam_box| ≤ δ_strip; rw [abs_of_pos W.hlam_pos]; exact hlam_δ.le,
        by change |c| ≤ 1 + δ_strip; linarith [v6attack_slotCenter_lt j]⟩, rfl⟩))⟩ ∧
    IsManifoldTransverseAt 4 W.wCore (discCoreMap4D D_G) p y := by
  intro c p q y
  have hc : |c| < 1 / 4 := v6attack_slotCenter_lt j
  have hc2 : c ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg c]
  have hlam0 := W.hlam_pos
  have hlam1 := W.hlam_lt
  have hlamε' : W.lam_box < (3 / 4 : ℝ) * W.ε := by linarith
  have hlamρ' : W.lam_box < ρ_c / 4 := by linarith
  have hεlt : W.ε < 1 / 4 := by linarith [W.hε_le.trans (min_le_right _ _)]
  have hp : p ∈ parabLensInt2D :=
    ⟨by change |c| < 1; linarith, by change c ^ 2 - 1 < 1 - c ^ 2 - W.lam_box; linarith,
      by change 1 - c ^ 2 - W.lam_box < 1 - c ^ 2; linarith⟩
  have hpout := v6attack_slot_outer_open W.hε_pos hεlt hlamε' hc
  have hy_half : y ∈ Metric.ball (0 : Euc 2) (1 / 2) :=
    hφG_ball ⟨q, ⟨by change |W.lam_box| ≤ δ_strip; rw [abs_of_pos hlam0]; exact hlam_δ.le,
      by change |c| ≤ 1 + δ_strip; linarith⟩, rfl⟩
  have hy_norm : ‖y‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy_half
  let f : Euc 2 → Euc4 := fun v => collarTwistMap W.m W.lam_box (swarmW04LensLift v)
  let g : Euc 2 → Euc4 := parabSheetG
  obtain ⟨hfg, htr_model⟩ := collarTwistMap_core_transverse_parabSheetG W.m W.hlam_pos W.hlam_lt j
  have heqmodel : f p = g q := hfg
  let z_p : Euc4 := swarmW04LensLift p
  let z_q : Euc4 := WithLp.toLp 2 ![(0 : ℝ), c, 1 - c ^ 2, 0]
  have hq_bdry : z_q ∈ parabLensBdry4D := ⟨rfl, rfl, by change |c| ≤ 1; linarith, Or.inr rfl⟩
  have hp_thick : z_p ∈ Metric.thickening ρ_c parabLensBdry4D := by
    refine Metric.mem_thickening_iff.mpr ⟨z_q, hq_bdry, ?_⟩
    have hsq : dist z_p z_q ^ 2 = W.lam_box ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [z_p, z_q, p, swarmW04LensLift, Real.norm_eq_abs, sq_abs]
    nlinarith [show 0 ≤ dist z_p z_q from dist_nonneg, hlamρ']
  have hg_thick : g q ∈ Metric.thickening ρ_c parabLensBdry4D := by
    refine Metric.mem_thickening_iff.mpr ⟨z_q, hq_bdry, ?_⟩
    have hsq : dist (g q) z_q ^ 2 = W.lam_box ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [g, z_q, q, parabSheetG, Real.norm_eq_abs, sq_abs]
    nlinarith [show 0 ≤ dist (g q) z_q from dist_nonneg, hlamρ']
  have hf_thick : f p ∈ Metric.thickening ρ_c parabLensBdry4D := heqmodel.symm ▸ hg_thick
  let V : Set Euc4 := Metric.thickening ρ_c parabLensBdry4D ∩
    {z | -(W.lam_box / 8) < 1 - z 1 ^ 2 - z 2}
  have hVopen : IsOpen V :=
    Metric.isOpen_thickening.inter (isOpen_lt continuous_const
      ((continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.pow 2)).sub
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous))
  have hzV : z_p ∈ V := ⟨hp_thick, by change -(W.lam_box / 8) < 1 - c ^ 2 - (1 - c ^ 2 - W.lam_box); linarith⟩
  have hct_sm : ContDiffOn ℝ ∞ (collarTwistMap W.m W.lam_box) V :=
    (collarTwistMap_contDiffOn W.m W.hlam_pos hρc1).mono (fun _ hz => ⟨hz.1, fun _ _ => hz.2⟩)
  have hf_sm : DifferentiableAt ℝ f p := by
    have hh : ContDiffAt ℝ ∞ (collarTwistMap W.m W.lam_box) z_p :=
      hct_sm.contDiffAt (hVopen.mem_nhds hzV)
    exact (hh.comp p swarmW04_contDiff_lensLift.contDiffAt).differentiableAt (by simp)
  have hW_ev : W.wCore =ᶠ[𝓝 p] Φ_col ∘ f := by
    let A0 := lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) 1
    have hA0 : IsCompact A0 := v6attack_lensInner_closedImage_compact W.hε_pos
    have hopen : IsOpen (parabLensInt2D ∩ A0ᶜ) :=
      isOpen_parabLensInt2D.inter hA0.isClosed.isOpen_compl
    filter_upwards [hopen.mem_nhds ⟨hp, hpout⟩] with t ht
    exact W.core_outer_eq_collarTwist t (parabLensInt2D_subset_parabLens2D ht.1)
      (fun h => ht.2 (Set.image_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by nlinarith [sq_nonneg W.ε]))) h))
  let β_strip : Euc 2 → M := fun v => discCoreMap4D D_G (φ_G v)
  have hG_ev : β_strip =ᶠ[𝓝 q] Φ_col ∘ g := by
    let R : Set (Euc 2) := {v | |v 1| < 1 + δ_strip ∧ |v 0| < δ_strip}
    have hR : IsOpen R :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const)
    have hqR : q ∈ R := ⟨by change |c| < 1 + δ_strip; linarith,
      by change |W.lam_box| < δ_strip; rwa [abs_of_pos hlam0]⟩
    filter_upwards [hR.mem_nhds hqR] with v hv
    have hv' : (WithLp.toLp 2 ![v 0, v 1] : Euc 2) = v := by ext i; fin_cases i <;> rfl
    have he := hΦ_sheetG (v 0) (v 1) hv.1.le hv.2.le
    rw [hv'] at he
    exact he.symm
  have htr_strip : IsManifoldTransverseAt 4 W.wCore β_strip p q :=
    stage3_model_transverse_transport heqmodel
      (hΦ_sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hf_thick))
      (hΦ_bij _ hf_thick) hf_sm (parabSheetG_contDiff.differentiable (by simp) q)
      hW_ev hG_ev htr_model
  have hφG_bij : Function.Bijective (fderiv ℝ φ_G q) := by
    have hL : (φ_G.symm : Euc 2 → Euc 2) ∘ (φ_G : Euc 2 → Euc 2) = id := funext φ_G.symm_apply_apply
    have hR : (φ_G : Euc 2 → Euc 2) ∘ (φ_G.symm : Euc 2 → Euc 2) = id := funext φ_G.apply_symm_apply
    have hd1 := hφG_cd.differentiable (by simp) q
    have hd2 := hφG_inv.differentiable (by simp) (φ_G q)
    have hcomp1 := (hd2.hasFDerivAt.comp q hd1.hasFDerivAt).fderiv
    rw [hL, fderiv_id] at hcomp1
    have hcomp2 := ((hφG_cd.differentiable (by simp) (φ_G.symm (φ_G q))).hasFDerivAt.comp (φ_G q)
      hd2.hasFDerivAt).fderiv
    rw [hR, fderiv_id] at hcomp2
    rw [φ_G.symm_apply_apply] at hcomp2
    exact ⟨fun a b hEq => by
        have ha := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T a) hcomp1
        have hb := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T b) hcomp1
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
        rw [ha, hb, hEq],
      fun w => ⟨fderiv ℝ φ_G.symm (φ_G q) w, by
        have hw := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T w) hcomp2
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hw.symm⟩⟩
  have htr_disc : IsManifoldTransverseAt 4 W.wCore (discCoreMap4D D_G) p y :=
    stage3_transverse_transfer_right (h := φ_G) rfl
      (hφG_cd.differentiable (by simp) q) hφG_bij
      (swarmW03_contMDiff_discCoreMap4D _).contMDiffAt
      (Filter.Eventually.of_forall fun _ => rfl) htr_strip
  have hhit : W.wCore p = D_G.core ⟨y, ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hy_half)⟩ := by
    have h1 : W.wCore p = Φ_col (f p) := hW_ev.self_of_nhds
    have h2 : β_strip q = Φ_col (g q) := hG_ev.self_of_nhds
    rw [h1, heqmodel, ← h2]
    exact discCoreMap4D_eq_core _ ⟨y, ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hy_half)⟩
  exact ⟨hp, hy_norm, hhit, htr_disc⟩

end SmoothLensCoverAndTwistSlot

#print axioms v6attack_hasControlDiameter_of_shell_lip
#print axioms v6attack_resmooth_tubed_whitney_band_margin_shell
#print axioms v6attack_locallyFinite_closedShell_of_collar_lf
#print axioms v6attack_smooth_lens_cover
#print axioms v6attack_outer_twist_slot_generic

end Poincare4DModern.Core
