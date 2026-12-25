import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_FingerIsotopyBase5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A7 Module 3c: Fig. 15.9 Ambient `GlobalIsotopy` Push-Off on a Framed Whitney Disc

Upgrades `Core.exists_fig15_9_diffeo_on_whitney_4d` so it returns a genuine `GlobalIsotopy M`
(`F_q`, compactly supported in `K_supp`, smooth in both directions at `t = 1`) rather than
only its time-1 diffeomorphism `Ψ_q`.
-/

noncomputable section

open Metric Set Filter Topology
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

namespace Poincare4DModern.Outer

/-- **Simultaneous Pairwise-Disjoint Guiding Slopes in `parabLens2D`**:
Given finitely many distinct interior points `p : Fin r → Euc 2` in `parabLensInt2D \ Z` (`Z` finite),
chooses ONE common tilt `λ` (`c a := λ * (p a 1 - (p a 0 ^ 2 - 1))`) so that ALL guiding arcs
`τ ↦ parabGuidingArcDiffeo (p a 0) (p a 1) (c a) (0, τ)` (`τ ∈ [0, 1]`) stay in `parabLens2D`
(strictly in `parabLensInt2D` for `τ > 0`), avoid `Z`, and are **100% PAIRWISE DISJOINT**! -/
theorem exists_disjoint_guiding_slopes_in_parabLens_A7 {r : ℕ}
    (p : Fin r → Euc 2) (hp : ∀ a, p a ∈ parabLensInt2D) (hp_inj : Function.Injective p)
    {Z : Set (Euc 2)} (hZ : Z.Finite) (hp_Z : ∀ a, p a ∉ Z) :
    ∃ c : Fin r → ℝ,
      (∀ a, |p a 0 + c a| < 1) ∧
      (∀ a, ∀ τ ∈ Set.Icc (0 : ℝ) 1, parabGuidingArcDiffeo (p a 0) (p a 1) (c a) (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ parabLens2D) ∧
      (∀ a, ∀ τ ∈ Set.Ioc (0 : ℝ) 1, parabGuidingArcDiffeo (p a 0) (p a 1) (c a) (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ parabLensInt2D) ∧
      (∀ a, ∀ τ ∈ Set.Icc (0 : ℝ) 1, parabGuidingArcDiffeo (p a 0) (p a 1) (c a) (WithLp.toLp 2 ![(0 : ℝ), τ]) ∉ Z) ∧
      (∀ a b, a ≠ b → ∀ τ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ τ₂ ∈ Set.Icc (0 : ℝ) 1,
        parabGuidingArcDiffeo (p a 0) (p a 1) (c a) (WithLp.toLp 2 ![(0 : ℝ), τ₁]) ≠
        parabGuidingArcDiffeo (p b 0) (p b 1) (c b) (WithLp.toLp 2 ![(0 : ℝ), τ₂])) := by
  classical
  let L : Fin r → ℝ := fun a => p a 1 - (p a 0 ^ 2 - 1)
  have hL_pos : ∀ a, 0 < L a := fun a => by linarith [(hp a).2.1]
  have hgap_pos : ∀ a, 0 < 2 * (1 - p a 0 ^ 2) - L a := fun a => by dsimp [L]; linarith [(hp a).2.2]
  have hx_gap : ∀ a, 0 < 1 - |p a 0| := fun a => by linarith [(hp a).1]
  let δ_of : Fin r → ℝ := fun a =>
    min ((1 - |p a 0|) / (2 * L a)) ((2 * (1 - p a 0 ^ 2) - L a) / (8 * L a))
  have hδ_of_pos : ∀ a, 0 < δ_of a := fun a =>
    lt_min (div_pos (hx_gap a) (by linarith [hL_pos a])) (div_pos (hgap_pos a) (by linarith [hL_pos a]))
  -- Handle `r = 0` cleanly first!
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  · have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hr0⟩, Finset.mem_univ _⟩
    let δ₀ : ℝ := Finset.univ.inf' hne δ_of
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hne).mpr fun a _ => hδ_of_pos a
    have hδ₀_le : ∀ a, δ₀ ≤ δ_of a := fun a => Finset.inf'_le δ_of (Finset.mem_univ a)
    let P_all : Set (Euc 2) := Set.range p ∪ Z
    have hPall_fin : P_all.Finite := (Set.finite_range p).union hZ
    let Bad : Set ℝ :=
      (fun uv : Euc 2 × Euc 2 =>
        -(uv.1 0 - uv.2 0) / ((uv.1 1 - (uv.1 0 ^ 2 - 1)) - (uv.2 1 - (uv.2 0 ^ 2 - 1)))) '' (P_all ×ˢ P_all)
    have hBad_fin : Bad.Finite := (hPall_fin.prod hPall_fin).image _
    obtain ⟨lam, hlam_Ioo, hlam_notBad⟩ := ((Set.Ioo_infinite (show -δ₀ < δ₀ by linarith)).sdiff hBad_fin).nonempty
    have hlam_abs : |lam| < δ₀ := abs_lt.mpr hlam_Ioo
    let Φ : Euc 2 → ℝ := fun u => u 0 + lam * (u 1 - (u 0 ^ 2 - 1))
    have hΦ_inj : Set.InjOn Φ P_all := by
      intro u hu v hv hEq
      by_contra hne_uv
      let dh : ℝ := (u 1 - (u 0 ^ 2 - 1)) - (v 1 - (v 0 ^ 2 - 1))
      by_cases hdh : dh = 0
      · have hhu : u 1 - (u 0 ^ 2 - 1) = v 1 - (v 0 ^ 2 - 1) := by dsimp only [dh] at hdh; linarith
        have h0 : u 0 = v 0 := by dsimp only [Φ] at hEq; rw [hhu] at hEq; linarith
        have h1 : u 1 = v 1 := by rw [h0] at hhu; linarith
        exact hne_uv (by ext k; fin_cases k <;> assumption)
      · apply hlam_notBad
        refine ⟨(u, v), ⟨hu, hv⟩, ?_⟩
        dsimp only [Φ] at hEq
        have hmul : lam * dh = -(u 0 - v 0) := by dsimp only [dh]; linarith
        exact eq_div_of_mul_eq hdh hmul |>.symm
    let c : Fin r → ℝ := fun a => lam * L a
    have hΦ_arc : ∀ a (τ : ℝ),
        Φ (parabGuidingArcDiffeo (p a 0) (p a 1) (c a) (WithLp.toLp 2 ![(0 : ℝ), τ])) = Φ (p a) := fun a τ => by
      dsimp only [Φ, parabGuidingArcDiffeo, c, L]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, add_zero]
      ring
    have hs_lt1 : ∀ a, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        |(parabGuidingArcDiffeo (p a 0) (p a 1) (c a) (WithLp.toLp 2 ![(0 : ℝ), τ])) 0| < 1 := by
      intro a τ hτ
      have h1 : |lam| * L a < (1 - |p a 0|) / 2 := by
        have hle := (hδ₀_le a).trans (min_le_left _ _)
        have hlt : |lam| < (1 - |p a 0|) / (2 * L a) := lt_of_lt_of_le hlam_abs hle
        have := (lt_div_iff₀ (show 0 < 2 * L a by linarith [hL_pos a])).mp hlt
        linarith
      have h1t : |1 - τ| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      change |p a 0 + lam * L a * (1 - τ) + 0| < 1
      rw [add_zero]
      have htri := abs_add_le (p a 0) (lam * L a * (1 - τ))
      have hmul : |lam * L a * (1 - τ)| ≤ |lam| * L a := by
        rw [abs_mul, abs_mul, abs_of_pos (hL_pos a)]
        nlinarith [mul_nonneg (abs_nonneg lam) (hL_pos a).le, h1t]
      linarith [hx_gap a]
    have hy_lt : ∀ a, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        (parabGuidingArcDiffeo (p a 0) (p a 1) (c a) (WithLp.toLp 2 ![(0 : ℝ), τ])) 1 <
          1 - (parabGuidingArcDiffeo (p a 0) (p a 1) (c a) (WithLp.toLp 2 ![(0 : ℝ), τ])) 0 ^ 2 := by
      intro a τ hτ
      let s := (parabGuidingArcDiffeo (p a 0) (p a 1) (c a) (WithLp.toLp 2 ![(0 : ℝ), τ])) 0
      have hs1 : |s| < 1 := hs_lt1 a τ hτ
      have hp1 : |p a 0| < 1 := (hp a).1
      have hdiff : |s - p a 0| ≤ |lam| * L a := by
        have h1t : |1 - τ| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        have hseq : s - p a 0 = lam * L a * (1 - τ) := by
          dsimp only [s, parabGuidingArcDiffeo, c]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          ring
        rw [hseq, abs_mul, abs_mul, abs_of_pos (hL_pos a)]
        nlinarith [mul_nonneg (abs_nonneg lam) (hL_pos a).le, h1t]
      have hsq : |s ^ 2 - p a 0 ^ 2| ≤ 2 * (|lam| * L a) := by
        rw [show s ^ 2 - p a 0 ^ 2 = (s - p a 0) * (s + p a 0) by ring, abs_mul]
        have hsum : |s + p a 0| ≤ 2 := (abs_add_le s (p a 0)).trans (by linarith)
        nlinarith [abs_nonneg (s - p a 0), abs_nonneg (s + p a 0)]
      have h2 : 8 * (|lam| * L a) < 2 * (1 - p a 0 ^ 2) - L a := by
        have hle := (hδ₀_le a).trans (min_le_right _ _)
        have hlt : |lam| < (2 * (1 - p a 0 ^ 2) - L a) / (8 * L a) := lt_of_lt_of_le hlam_abs hle
        have := (lt_div_iff₀ (show 0 < 8 * L a by linarith [hL_pos a])).mp hlt
        linarith
      change s ^ 2 - 1 + τ * L a < 1 - s ^ 2
      have hτL : τ * L a ≤ L a := by nlinarith [hτ.2, hL_pos a]
      have hsq_le : s ^ 2 - p a 0 ^ 2 ≤ 2 * (|lam| * L a) := (abs_le.mp hsq).2
      linarith [mul_nonneg (abs_nonneg lam) (hL_pos a).le]
    refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩
    · intro a
      have h := hs_lt1 a 0 ⟨le_rfl, zero_le_one⟩
      simpa [parabGuidingArcDiffeo] using h
    · intro a τ hτ
      refine ⟨(hs_lt1 a τ hτ).le, ?_, (hy_lt a τ hτ).le⟩
      simp only [parabGuidingArcDiffeo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linarith [mul_nonneg hτ.1 (hL_pos a).le]
    · intro a τ hτ
      refine ⟨hs_lt1 a τ ⟨hτ.1.le, hτ.2⟩, ?_, hy_lt a τ ⟨hτ.1.le, hτ.2⟩⟩
      simp only [parabGuidingArcDiffeo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linarith [mul_pos hτ.1 (hL_pos a)]
    · intro a τ _ hmemZ
      have h1 : Φ (p a) = Φ (parabGuidingArcDiffeo (p a 0) (p a 1) (c a) (WithLp.toLp 2 ![(0 : ℝ), τ])) :=
        (hΦ_arc a τ).symm
      have heq := hΦ_inj (Or.inl ⟨a, rfl⟩) (Or.inr hmemZ) h1
      exact hp_Z a (heq ▸ hmemZ)
    · intro a b hab τ₁ _ τ₂ _ hEq
      have h1 : Φ (p a) = Φ (p b) := by rw [← hΦ_arc a τ₁, ← hΦ_arc b τ₂, hEq]
      exact hab (hp_inj (hΦ_inj (Or.inl ⟨a, rfl⟩) (Or.inl ⟨b, rfl⟩) h1))

private structure Fig15_9ModelSetup_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : WhitneyDiscCore_A7 ρ_c Φ_col)
    (p_q : Euc 2) (f_S : Euc 2 → M) (u_q : Euc 2)
    (K_avoid U_nbhd : Set M) (r_u0 : ℝ) (extraAvoid : ℝ → Set M) where
  c : ℝ
  hsc_lt1 : |p_q 0 + c| < 1
  r_u : ℝ
  r_v : ℝ
  r_v1 : ℝ
  ρ_inj : ℝ
  ρ_good : ℝ
  ρ_str : ℝ
  s_len : ℝ
  σ : ℝ
  r_h : ℝ
  hru_pos : 0 < r_u
  hru_le : r_u ≤ r_u0
  hrv_pos : 0 < r_v
  hrv1_pos : 0 < r_v1
  hrv1_le : r_v1 ≤ r_v
  hρinj_pos : 0 < ρ_inj
  hρgood_pos : 0 < ρ_good
  hρgood_le_inj : ρ_good ≤ ρ_inj
  hρstr_pos : 0 < ρ_str
  hρstr_le_rv1 : ρ_str ≤ r_v1 / 4
  hslen_pos : 0 < s_len
  hσ_pos : 0 < σ
  h40σ_str : 40 * σ ≤ ρ_str
  h40σ_rtop : 40 * σ < W.r_top / 16
  h40σ_s : 40 * σ < 1 - |p_q 0 + c|
  h40σ_rh : 40 * σ ≤ r_h
  e_arc : OpenPartialHomeomorph M Euc4
  hearc_symm : ∀ z ∈ Metric.thickening ρ_inj ((fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1),
    e_arc.symm z = W.Ψ_W (fig15_9ArcMap4D (p_q 0) (p_q 1) c z)
  hearc_apply : ∀ z ∈ Metric.thickening ρ_inj ((fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1),
    e_arc (W.Ψ_W (fig15_9ArcMap4D (p_q 0) (p_q 1) c z)) = z
  hρinj_inj : Set.InjOn (W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c)
    (Metric.thickening ρ_inj ((fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1))
  u_inv : Euc 2 → Euc 2
  huinv_cd : ContDiffOn ℝ ∞ u_inv (Metric.ball (0 : Euc 2) r_v)
  huinv_right : ∀ v ∈ Metric.ball (0 : Euc 2) r_v,
    WithLp.toLp 2 ![e_arc (f_S (u_inv v)) 1, e_arc (f_S (u_inv v)) 3] = v
  huinv_left : ∀ u ∈ Metric.closedBall u_q r_u,
    WithLp.toLp 2 ![e_arc (f_S u) 1, e_arc (f_S u) 3] ∈ Metric.ball (0 : Euc 2) r_v →
    u_inv (WithLp.toLp 2 ![e_arc (f_S u) 1, e_arc (f_S u) 3]) = u
  hrh_maps : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_h, u_inv v ∈ Metric.ball u_q (r_u / 2)
  hdet_ne : ∀ v ∈ Metric.ball (0 : Euc 2) r_v, LinearMap.det (fderiv ℝ u_inv v).toLinearMap ≠ 0
  hdet_const : ∀ v₁ ∈ Metric.ball (0 : Euc 2) r_v, ∀ v₂ ∈ Metric.ball (0 : Euc 2) r_v,
    (0 < LinearMap.det (fderiv ℝ u_inv v₁).toLinearMap ↔
      0 < LinearMap.det (fderiv ℝ u_inv v₂).toLinearMap)
  gt₀ : Euc 2 → ℝ
  gt₂ : Euc 2 → ℝ
  hgt₀_eq : ∀ v : Euc 2, ‖v‖ ≤ ρ_str → gt₀ v = e_arc (f_S (u_inv v)) 0
  hgt₂_eq : ∀ v : Euc 2, ‖v‖ ≤ ρ_str → gt₂ v = e_arc (f_S (u_inv v)) 2 - 1
  hgt₀_zero : gt₀ (WithLp.toLp 2 ![(0 : ℝ), 0]) = 0
  hgt₂_zero : gt₂ (WithLp.toLp 2 ![(0 : ℝ), 0]) = 0
  hderiv_small : ∀ (t : ℝ) (v : Euc 2), |deriv fig15_9CutZ2 t * gt₂ v| ≤ 1 / 2
  hEmodel_maps : ∀ z ∈ Metric.closedBall (0 : Euc4) 40,
    fig15_9Straighten4D gt₀ gt₂ (fig15_9Scale4D σ s_len z) ∈
      Metric.thickening ρ_good ((fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1)
  hEq_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
    ((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len))
    (Metric.ball (0 : Euc4) 40)
  hEq_inj : Set.InjOn
    ((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len))
    (Metric.ball (0 : Euc4) 40)
  hEq_bij : ∀ z ∈ Metric.ball (0 : Euc4) 40,
    let E_q := (W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)
    Function.Bijective (fderiv ℝ (chartAt Euc4 (E_q z) ∘ E_q) z)
  Φ15 : Euc4 ≃ₜ Euc4
  hΦ15_supp : ∀ z : Euc4, z ∉ Metric.closedBall (0 : Euc4) 36 → Φ15 z = z ∧ Φ15.symm z = z
  hΦ15_sheet : ∀ x₁ x₃ : ℝ,
    Φ15 (WithLp.toLp 2 ![(0 : ℝ), x₁, 1, x₃]) =
      WithLp.toLp 2 ![(0 : ℝ), x₁, 1 - 2 * Real.smoothTransition (1 - (x₁ ^ 2 + x₃ ^ 2)), x₃]
  hΦ15_disj : Disjoint (Φ15 '' {z : Euc4 | z 0 = 0 ∧ z 2 = 1}) {z : Euc4 | z 1 = 0 ∧ 0 ≤ z 2 ∧ z 3 = 0}
  hΦ15_inter : (Φ15 '' {z : Euc4 | z 0 = 0 ∧ z 2 = 1}) ∩ {z : Euc4 | z 2 = 0 ∧ z 3 = 0} =
    {WithLp.toLp 2 ![(0 : ℝ), fingerRoot, 0, 0], WithLp.toLp 2 ![(0 : ℝ), -fingerRoot, 0, 0]}
  F_q : GlobalIsotopy M
  hFq_out : ∀ t : unitInterval, ∀ y : M,
    y ∉ ((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)) ''
      Metric.closedBall (0 : Euc4) 36 → F_q.homeo t y = y ∧ (F_q.homeo t).symm y = y
  Ψ_q : M ≃ₜ M
  hFq_one : F_q.homeo 1 = Ψ_q
  hΨq_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q
  hΨq_symm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q.symm
  hΨq_on : ∀ z ∈ Metric.closedBall (0 : Euc4) 38,
    let E_q := (W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)
    Ψ_q (E_q z) = E_q (Φ15 z)
  hΨq_out : ∀ y : M,
    y ∉ ((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)) ''
      Metric.closedBall (0 : Euc4) 36 → Ψ_q y = y ∧ Ψ_q.symm y = y
  hKsupp_cpt : IsCompact
    (((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)) ''
      Metric.closedBall (0 : Euc4) 36)
  hKsupp_U :
    ((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)) ''
      Metric.closedBall (0 : Euc4) 36 ⊆ U_nbhd
  hKsupp_disj_avoid : Disjoint
    (((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)) ''
      Metric.closedBall (0 : Euc4) 36) K_avoid
  hKsupp_disj_extra : Disjoint
    (((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)) ''
      Metric.closedBall (0 : Euc4) 36) (extraAvoid r_u)
  hKsupp_sub_W :
    ((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘ (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)) ''
      Metric.closedBall (0 : Euc4) 36 ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D
  hKsupp_no_Wfar : ∀ y ∈ ((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘
      (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)) '' Metric.closedBall (0 : Euc4) 36,
    ∀ p ∈ parabLens2D, W.wCore p = y →
      WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] ∈ fig15_9ArcMap4D (p_q 0) (p_q 1) c ''
        Metric.thickening ρ_inj ((fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1)
  hKsupp_no_Ffar : ∀ y ∈ ((W.Ψ_W ∘ fig15_9ArcMap4D (p_q 0) (p_q 1) c) ∘
      (fig15_9Straighten4D gt₀ gt₂ ∘ fig15_9Scale4D σ s_len)) '' Metric.closedBall (0 : Euc4) 36,
    ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      Φ_col (parabSheetF q) = y →
      parabSheetF q ∈ fig15_9ArcMap4D (p_q 0) (p_q 1) c ''
        Metric.thickening ρ_inj ((fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1)
  hfu_cl_src : ∀ u ∈ Metric.closedBall u_q r_u, f_S u ∈ e_arc.source
  hfu_hits_W_only_uq : ∀ u ∈ Metric.closedBall u_q r_u, ∀ p ∈ parabLens2D, f_S u = W.wCore p → u = u_q
  hF_eq_Ψ : ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 → Φ_col (parabSheetF q) = W.Ψ_W (parabSheetF q)
  hF_in_thW : ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
    parabSheetF q ∈ Metric.thickening W.r_W parabLens4D
  hEraw_ztop : W.Ψ_W (fig15_9ArcMap4D (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0])) = W.wCore p_q

set_option maxHeartbeats 1200000 in
private theorem exists_fig15_9_model_setup_with_slope_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : WhitneyDiscCore_A7 ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D)
    (hpq_nodp : ∀ p ∈ parabLens2D, p ≠ p_q → W.wCore p ≠ W.wCore p_q)
    {f_S : Euc 2 → M} (hfS_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_S) {u_q : Euc 2}
    (hEq : W.wCore p_q = f_S u_q)
    (htr : IsManifoldTransverseAt 4 W.wCore f_S p_q u_q)
    (c : ℝ) (hsc_lt1 : |p_q 0 + c| < 1)
    (hβ_lens : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ parabLens2D)
    (hβ_int : ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
      parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ parabLensInt2D)
    (hβ_nodp : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ parabLens2D,
      p ≠ parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) →
      W.wCore p ≠ W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])))
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hK_disj_arc : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_avoid)
    (hF_disj_arc : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) ≠ Φ_col (parabSheetF q))
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hU_cov_arc : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) ∈ U_nbhd)
    {r_u0 : ℝ} (hru0 : 0 < r_u0)
    (extraAvoid : ℝ → Set M) (hExtra_cl : ∀ r > 0, IsClosed (extraAvoid r))
    (hExtra_disj_arc : ∀ r > 0, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ extraAvoid r) :
    Nonempty (Fig15_9ModelSetup_A7 W p_q f_S u_q K_avoid U_nbhd r_u0 extraAvoid) := by
  classical
  have hL_pos : 0 < p_q 1 - (p_q 0 ^ 2 - 1) := by linarith [hpq.2.1]
  let T_arc4 : Euc4 → Euc4 := fig15_9ArcMap4D (p_q 0) (p_q 1) c
  let T_arc4Inv : Euc4 → Euc4 := fig15_9ArcMap4DInv (p_q 0) (p_q 1) c
  let E_raw : Euc4 → M := W.Ψ_W ∘ T_arc4
  let U_raw : Set Euc4 := T_arc4 ⁻¹' Metric.thickening W.r_W parabLens4D
  have hUraw_open : IsOpen U_raw :=
    Metric.isOpen_thickening.preimage (fig15_9ArcMap4D_contDiff (p_q 0) (p_q 1) c).continuous
  let K_seg : Set Euc4 := (fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1
  have hKseg_cpt : IsCompact K_seg :=
    isCompact_Icc.image (by
      have h1 : ContDiff ℝ ∞ (fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) := by
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
        fin_cases k <;> [exact contDiff_const; exact contDiff_const; exact contDiff_id; exact contDiff_const]
      exact h1.continuous)
  have hT_seg_eq : ∀ τ : ℝ, T_arc4 (WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) =
      WithLp.toLp 2 ![(0 : ℝ), (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) 0,
        (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) 1, 0] := fun τ => by
    ext k; fin_cases k <;> simp [T_arc4, fig15_9ArcMap4D]
  have hKseg_sub : K_seg ⊆ U_raw := by
    rintro _ ⟨τ, hτ, rfl⟩
    change T_arc4 (WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) ∈ Metric.thickening W.r_W parabLens4D
    rw [hT_seg_eq τ]
    refine Metric.self_subset_thickening W.hrW_pos parabLens4D ?_
    exact ⟨by simp, by simp, (hβ_lens τ hτ).1, (hβ_lens τ hτ).2.1, (hβ_lens τ hτ).2.2⟩
  have hEraw_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_raw U_raw :=
    W.contMDiffOn_Ψ.comp (fig15_9ArcMap4D_contDiff (p_q 0) (p_q 1) c).contMDiff.contMDiffOn fun _ hz => hz
  have hEraw_bij : ∀ z ∈ U_raw, Function.Bijective (fderiv ℝ (chartAt Euc4 (E_raw z) ∘ E_raw) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (W.Ψ_W (T_arc4 z)) ∘ W.Ψ_W) (T_arc4 z) := by
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (W.Ψ_W (T_arc4 z))) (W.Ψ_W (T_arc4 z)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ (W.contMDiffOn_Ψ.contMDiffAt
        (Metric.isOpen_thickening.mem_nhds hz)))).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ T_arc4 z := (fig15_9ArcMap4D_contDiff (p_q 0) (p_q 1) c).differentiable (by simp) z
    have hcomp : fderiv ℝ (chartAt Euc4 (E_raw z) ∘ E_raw) z =
        (fderiv ℝ (chartAt Euc4 (W.Ψ_W (T_arc4 z)) ∘ W.Ψ_W) (T_arc4 z)).comp (fderiv ℝ T_arc4 z) :=
      (hd1.hasFDerivAt.comp z hd2.hasFDerivAt).fderiv
    rw [hcomp]
    exact (W.bij_fderiv_Ψ (T_arc4 z) hz).comp (fig15_9ArcMap4D_bijective_fderiv hL_pos c z)
  have hEraw_inj_seg : Set.InjOn E_raw K_seg := by
    rintro _ ⟨τ₁, hτ₁, rfl⟩ _ ⟨τ₂, hτ₂, rfl⟩ hEq12
    have hW12 : W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ₁])) =
        W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ₂])) := by
      simpa [E_raw, WhitneyDiscCore_A7.wCore, hT_seg_eq] using hEq12
    have hp_eq : parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ₁]) =
        parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ₂]) := by
      by_contra hne
      exact hβ_nodp τ₁ hτ₁ _ (hβ_lens τ₂ hτ₂) (Ne.symm hne) hW12.symm
    have h1 := congrArg (parabGuidingArcDiffeoInv (p_q 0) (p_q 1) c) hp_eq
    rw [parabGuidingArcDiffeo_left_inv hL_pos c, parabGuidingArcDiffeo_left_inv hL_pos c] at h1
    have hτ_eq : τ₁ = τ₂ := congrArg (fun v : Euc 2 => v 1) h1
    rw [hτ_eq]
  -- Step 2: Build maximal-atlas chart `e_arc` on `E_raw '' thickening ρ_inj K_seg`!
  obtain ⟨ρ_inj, hρinj_pos, hρinj_sub, hρinj_inj⟩ :=
    exists_thickening_injOn_of_compact_injOn_immersion hUraw_open hKseg_cpt hKseg_sub hEraw_sm hEraw_bij hEraw_inj_seg
  obtain ⟨e_arc, hearc_max, hearc_src, hearc_tgt, hearc_symm, hearc_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_thickening
      (hEraw_sm.mono hρinj_sub) hρinj_inj (fun z hz => hEraw_bij z (hρinj_sub hz))
  -- Step 3: Pull `f_S` into `e_arc` near `u_q` and extract local `(1, 3)` graph `u_inv`!
  let z_top : Euc4 := WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0]
  have hztop_seg : z_top ∈ K_seg := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hztop_th : z_top ∈ Metric.thickening ρ_inj K_seg := Metric.self_subset_thickening hρinj_pos K_seg hztop_seg
  have hEraw_ztop : E_raw z_top = W.wCore p_q := by
    change W.Ψ_W (T_arc4 z_top) = W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p_q 0, p_q 1, 0])
    rw [hT_seg_eq 1]; congr 1; ext k; fin_cases k <;> simp [parabGuidingArcDiffeo]
  have hfuq_src : f_S u_q ∈ e_arc.source := by
    rw [hearc_src, ← hEq, ← hEraw_ztop]; exact ⟨z_top, hztop_th, rfl⟩
  let S_loc : Euc 2 → Euc4 := e_arc ∘ f_S
  let U_S : Set (Euc 2) := f_S ⁻¹' e_arc.source
  have hUS_open : IsOpen U_S := e_arc.open_source.preimage hfS_sm.continuous
  have huq_US : u_q ∈ U_S := hfuq_src
  have hSloc_cd_on : ContDiffOn ℝ ∞ S_loc U_S := contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_of_mem_maximalAtlas hearc_max).comp hfS_sm.contMDiffOn fun _ hu => hu
  have hSloc_cd : ContDiffAt ℝ ∞ S_loc u_q := hSloc_cd_on.contDiffAt (hUS_open.mem_nhds huq_US)
  have hSloc_uq : S_loc u_q = z_top := by
    change e_arc (f_S u_q) = z_top; rw [← hEq, ← hEraw_ztop]; exact hearc_apply z_top hztop_th
  let T_2d : Euc 2 → Euc 2 := parabGuidingArcDiffeo (p_q 0) (p_q 1) c
  have hT2d_01 : T_2d (WithLp.toLp 2 ![(0 : ℝ), 1]) = p_q := by ext k; fin_cases k <;> simp [T_2d, parabGuidingArcDiffeo]
  have hW_sm_pq : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore p_q := by
    have h1 : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
      refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)).contMDiff
      fin_cases k
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      · exact contDiff_const
    exact (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds
      (Metric.self_subset_thickening W.hrW_pos parabLens4D
        ⟨by simp, by simp, hpq.1.le, hpq.2.1.le, hpq.2.2.le⟩))).comp p_q h1.contMDiffAt
  have htr_arc := transverse_in_chart_of_IsManifoldTransverseAt hW_sm_pq hfS_sm.contMDiffAt hEq htr
    hearc_max (hEq ▸ hfuq_src) hT2d_01 (parabGuidingArcDiffeo_contDiff (p_q 0) (p_q 1) c).contDiffAt
    (parabGuidingArcDiffeo_bijective_fderiv hL_pos c (WithLp.toLp 2 ![(0 : ℝ), 1]))
  have hW_arc_ev : (e_arc ∘ W.wCore ∘ T_2d) =ᶠ[𝓝 (WithLp.toLp 2 ![(0 : ℝ), 1])]
      (fun w : Euc 2 => WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]) := by
    have hcont : Continuous (fun w : Euc 2 => WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]) := by
      have hcd : ContDiff ℝ ∞ (fun w : Euc 2 => WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]) := by
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
        fin_cases k
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact contDiff_const
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        · exact contDiff_const
      exact hcd.continuous
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (by simpa [z_top] using Metric.isOpen_thickening.mem_nhds hztop_th)] with w hw
    have hEq_w : W.wCore (T_2d w) = E_raw (WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]) := by
      change W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), (T_2d w) 0, (T_2d w) 1, 0]) =
        W.Ψ_W (T_arc4 (WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]))
      rfl
    change e_arc (W.wCore (T_2d w)) = WithLp.toLp 2 ![w 0, (0 : ℝ), w 1, 0]
    rw [hEq_w, hearc_apply _ hw]
  rw [hW_arc_ev.fderiv_eq] at htr_arc
  let π₁₃ : Euc 2 → Euc 2 := fun u => WithLp.toLp 2 ![S_loc u 1, S_loc u 3]
  have hπ₁₃_cd_on : ContDiffOn ℝ ∞ π₁₃ U_S := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp_contDiffOn hSloc_cd_on)
    have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp_contDiffOn hSloc_cd_on)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun k => by fin_cases k; exact h1; exact h3)
  have hπ₁₃_zero : π₁₃ u_q = 0 := by ext i; fin_cases i <;> simp [π₁₃, hSloc_uq, z_top]
  have hπ₁₃_bij : Function.Bijective (fderiv ℝ π₁₃ u_q) :=
    bijective_proj13_of_transverse_02 (hSloc_cd.differentiableAt (by simp)) htr_arc
  obtain ⟨r_u1, r_v, u_inv, hru1_pos, hru1_le, hrv_pos, huinv_cd, huinv_0, huinv_maps, huinv_right,
    huinv_left, hπ13_inj, hdet_ne, hdet_const⟩ :=
    exists_local_inverse_2d_with_const_det_sign hru0 hUS_open huq_US hπ₁₃_cd_on hπ₁₃_zero hπ₁₃_bij
  -- Shrink `r_u` so `f_S '' closedBall u_q r_u ⊆ e_arc.source` and meets `W.wCore '' parabLens2D` ONLY at `u_q`!
  let K_Wfar : Set (Euc 2) := parabLens2D ∩ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ⁻¹'
    (T_arc4 '' Metric.thickening ρ_inj K_seg)ᶜ
  have hT_th_open : IsOpen (T_arc4 '' Metric.thickening ρ_inj K_seg) := by
    have hEq_im : T_arc4 '' Metric.thickening ρ_inj K_seg = T_arc4Inv ⁻¹' Metric.thickening ρ_inj K_seg := by
      ext x; constructor
      · rintro ⟨z, hz, rfl⟩; simpa [T_arc4, T_arc4Inv, fig15_9ArcMap4D_left_inv hL_pos c] using hz
      · intro hx; exact ⟨T_arc4Inv x, hx, fig15_9ArcMap4D_right_inv hL_pos c x⟩
    rw [hEq_im]; exact Metric.isOpen_thickening.preimage (fig15_9ArcMap4DInv_contDiff (p_q 0) (p_q 1) c).continuous
  have hKWfar_cpt : IsCompact K_Wfar := isCompact_parabLens2D.of_isClosed_subset
    (isCompact_parabLens2D.isClosed.inter (hT_th_open.isClosed_compl.preimage (by
      have h1 : ContDiff ℝ ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
        fin_cases k
        · exact contDiff_const
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        · exact contDiff_const
      exact h1.continuous))) Set.inter_subset_left
  have hWcore_cont : ContinuousOn W.wCore parabLens2D :=
    W.contMDiffOn_Ψ.continuousOn.comp (by
      have h1 : ContDiff ℝ ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
        fin_cases k
        · exact contDiff_const
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        · exact contDiff_const
      exact h1.continuous.continuousOn) fun p hp =>
        Metric.self_subset_thickening W.hrW_pos parabLens4D ⟨by simp, by simp, hp.1, hp.2.1, hp.2.2⟩
  have hKWfar_img_cl : IsClosed (W.wCore '' K_Wfar) :=
    (hKWfar_cpt.image_of_continuousOn (hWcore_cont.mono Set.inter_subset_left)).isClosed
  have hfuq_not_far : f_S u_q ∉ W.wCore '' K_Wfar := by
    rintro ⟨p, ⟨hpL, hpFar⟩, hWeq⟩
    have hpeq : p = p_q := by
      by_contra hne; exact hpq_nodp p hpL hne (hWeq.trans hEq.symm)
    subst hpeq
    apply hpFar
    refine ⟨z_top, hztop_th, ?_⟩
    rw [hT_seg_eq 1]; ext k; fin_cases k <;> simp [parabGuidingArcDiffeo]
  obtain ⟨r_u2, hru2_pos, hru2_sub⟩ := Metric.mem_nhds_iff.mp
    (hfS_sm.continuous.continuousAt.preimage_mem_nhds
      ((e_arc.open_source.inter hKWfar_img_cl.isOpen_compl).mem_nhds ⟨hfuq_src, hfuq_not_far⟩))
  let r_u : ℝ := min r_u1 (r_u2 / 2)
  have hru_pos : 0 < r_u := lt_min hru1_pos (half_pos hru2_pos)
  have hru_le1 : r_u ≤ r_u1 := min_le_left _ _
  have hru_le : r_u ≤ r_u0 := hru_le1.trans hru1_le
  have hfu_cl_good : ∀ u ∈ Metric.closedBall u_q r_u, f_S u ∈ e_arc.source ∧ f_S u ∉ W.wCore '' K_Wfar := fun u hu =>
    hru2_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hru2_pos))))
  have hfu_hits_W_only_uq : ∀ u ∈ Metric.closedBall u_q r_u, ∀ p ∈ parabLens2D, f_S u = W.wCore p → u = u_q := by
    intro u hu p hpL hWeq
    have hp_in : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] ∈ T_arc4 '' Metric.thickening ρ_inj K_seg := by
      by_contra hnot; exact (hfu_cl_good u hu).2 ⟨p, ⟨hpL, hnot⟩, hWeq.symm⟩
    rcases hp_in with ⟨z, hz_th, hz_eq⟩
    have hz1 : z 1 = 0 := by have := congrArg (fun x : Euc4 => x 3) hz_eq; simpa [T_arc4, fig15_9ArcMap4D] using this
    have hz3 : z 3 = 0 := by have := congrArg (fun x : Euc4 => x 0) hz_eq; simpa [T_arc4, fig15_9ArcMap4D] using this
    have hS_eq : S_loc u = z := by
      change e_arc (f_S u) = z; rw [hWeq]
      have hWp : W.wCore p = E_raw z := by
        change W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = W.Ψ_W (T_arc4 z); rw [hz_eq]
      rw [hWp, hearc_apply z hz_th]
    have hπ_eq : π₁₃ u = π₁₃ u_q := by
      rw [hπ₁₃_zero]; ext i; fin_cases i <;> simp [π₁₃, hS_eq, hz1, hz3]
    exact hπ13_inj (Metric.closedBall_subset_closedBall hru_le1 hu) (Metric.mem_closedBall_self hru1_pos.le) hπ_eq
  -- Step 4: Build straightening diffeo `H_str` (`fig15_9Straighten4D gt₀ gt₂`)!
  let g₀_loc : Euc 2 → ℝ := fun v => S_loc (u_inv v) 0
  let g₂_loc : Euc 2 → ℝ := fun v => S_loc (u_inv v) 2 - 1
  have hSloc_cd_ball : ∃ r_v1 > 0, r_v1 ≤ r_v ∧
      ContDiffOn ℝ ∞ g₀_loc (Metric.ball (0 : Euc 2) r_v1) ∧
      ContDiffOn ℝ ∞ g₂_loc (Metric.ball (0 : Euc 2) r_v1) := by
    have huinv_cont0 : ContinuousAt u_inv 0 :=
      huinv_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrv_pos))
    obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.mem_nhds_iff.mp
      (huinv_cont0.preimage_mem_nhds (by rw [huinv_0]; exact hUS_open.mem_nhds huq_US))
    let r_v1 : ℝ := min r_v r1
    have hrv1_pos : 0 < r_v1 := lt_min hrv_pos hr1_pos
    have hcomp_S : ContDiffOn ℝ ∞ (S_loc ∘ u_inv) (Metric.ball (0 : Euc 2) r_v1) :=
      hSloc_cd_on.comp (huinv_cd.mono (Metric.ball_subset_ball (min_le_left _ _)))
        fun v hv => hr1_sub (Metric.ball_subset_ball (min_le_right _ _) hv)
    exact ⟨r_v1, hrv1_pos, min_le_left _ _,
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp_contDiffOn hcomp_S,
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp_contDiffOn hcomp_S).sub contDiffOn_const⟩
  obtain ⟨r_v1, hrv1_pos, hrv1_le, hg0_cd, hg2_cd⟩ := hSloc_cd_ball
  have hg0_zero : g₀_loc 0 = 0 := by simp [g₀_loc, huinv_0, hSloc_uq, z_top]
  have hg2_zero : g₂_loc 0 = 0 := by simp [g₂_loc, huinv_0, hSloc_uq, z_top]
  obtain ⟨M_tr, hMtr_pos, hMtr_bd⟩ := exists_bound_deriv_smoothTransition
  -- Choose `ρ_good ≤ ρ_inj` so `E_raw '' thickening ρ_good K_seg` is inside `U_nbhd`, avoids `K_avoid`,
  -- avoids `W.wCore '' K_Wfar`, and avoids `(Φ_col ∘ parabSheetF) '' K_Ffar`!
  let K_Ffar : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + W.r_top / 8 ∧ |q 1| ≤ W.r_top / 8 ∧
    parabSheetF q ∉ T_arc4 '' Metric.thickening ρ_inj K_seg}
  have hKFfar_cpt : IsCompact K_Ffar := by
    let B_F : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + W.r_top / 8 ∧ |q 1| ≤ W.r_top / 8}
    have hBF_cpt : IsCompact B_F := (isCompact_closedBall (0 : Euc 2) (2 + W.r_top)).of_isClosed_subset
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
      (fun q hq => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have h0 : q 0 ^ 2 ≤ (1 + W.r_top / 8) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0), W.hrtop_pos]) hq.1
        have h1 : q 1 ^ 2 ≤ (W.r_top / 8) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 1), W.hrtop_pos]) hq.2
        nlinarith [norm_nonneg q, W.hrtop_pos])
    refine hBF_cpt.of_isClosed_subset
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const).inter
          (hT_th_open.isClosed_compl.preimage parabSheetF_contDiff.continuous)))
      (fun q hq => ⟨hq.1, hq.2.1⟩)
  have hF_in_th : ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      parabSheetF q ∈ Metric.thickening W.r_top parabLensBdry4D := fun q hq0 hq1 => by
    let s_cl : ℝ := max (-1) (min 1 (q 0))
    have hscl_abs : |s_cl| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hscl_diff : |q 0 - s_cl| ≤ W.r_top / 8 := by
      rcases abs_le.mp hq0 with ⟨hlo, hhi⟩
      by_cases h1 : q 0 ≤ -1
      · have : s_cl = -1 := by dsimp [s_cl]; rw [min_eq_right (by linarith), max_eq_left h1]
        rw [this, abs_of_nonpos (by linarith)]; linarith
      · by_cases h2 : 1 ≤ q 0
        · have : s_cl = 1 := by dsimp [s_cl]; rw [min_eq_left h2, max_eq_right (by norm_num)]
          rw [this, abs_of_nonneg (by linarith)]; linarith
        · push Not at h1 h2
          have : s_cl = q 0 := by dsimp [s_cl]; rw [min_eq_right h2.le, max_eq_right h1.le]
          rw [this, sub_self, abs_zero]; linarith [W.hrtop_pos]
    have hbdry_mem : WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0] ∈ parabLensBdry4D :=
      ⟨rfl, rfl, hscl_abs, Or.inl rfl⟩
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0], hbdry_mem, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖parabSheetF q - WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0]‖ ^ 2 =
        (q 0 - s_cl) ^ 2 + (q 0 ^ 2 - s_cl ^ 2) ^ 2 + q 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [parabSheetF, Real.norm_eq_abs, sq_abs]
    have hsum_le : |q 0 + s_cl| ≤ 3 := by
      have : W.r_top < 1 := by linarith [W.hrtop_le, W.hrW_lt, hρc1]
      exact (abs_add_le (q 0) s_cl).trans (by linarith [hq0, hscl_abs])
    have hsq_diff : |q 0 ^ 2 - s_cl ^ 2| ≤ 3 * (W.r_top / 8) := by
      rw [show q 0 ^ 2 - s_cl ^ 2 = (q 0 + s_cl) * (q 0 - s_cl) by ring, abs_mul]
      exact mul_le_mul hsum_le hscl_diff (abs_nonneg _) (by norm_num)
    have h1 : (q 0 - s_cl) ^ 2 ≤ (W.r_top / 8) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0 - s_cl), W.hrtop_pos]) hscl_diff
    have h2 : (q 0 ^ 2 - s_cl ^ 2) ^ 2 ≤ (3 * (W.r_top / 8)) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0 ^ 2 - s_cl ^ 2), W.hrtop_pos]) hsq_diff
    have h3 : q 1 ^ 2 ≤ (W.r_top / 8) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 1), W.hrtop_pos]) hq1
    nlinarith [norm_nonneg (parabSheetF q - WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0]), W.hrtop_pos]
  have hbdry_sub_lens : parabLensBdry4D ⊆ parabLens4D := fun x hx =>
    ⟨hx.1, hx.2.1, hx.2.2.1,
      hx.2.2.2.elim (fun h => h.symm.le) (fun h => by rw [h]; nlinarith [sq_abs (x 1), abs_nonneg (x 1), hx.2.2.1]),
      hx.2.2.2.elim (fun h => by rw [h]; nlinarith [sq_abs (x 1), abs_nonneg (x 1), hx.2.2.1]) (fun h => h.le)⟩
  have hF_in_thW : ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      parabSheetF q ∈ Metric.thickening W.r_W parabLens4D := fun q hq0 hq1 =>
    Metric.thickening_mono W.hrtop_le _ (Metric.thickening_subset_of_subset W.r_top hbdry_sub_lens
      (hF_in_th q hq0 hq1))
  have hF_eq_Ψ : ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      Φ_col (parabSheetF q) = W.Ψ_W (parabSheetF q) := fun q hq0 hq1 => by
    rw [W.eq_topTwist_near_bdry _ (hF_in_th q hq0 hq1)]
    congr 1
    have hq_eq : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    rw [hq_eq]; exact (topTwistDiffeo_fixes_parabSheetF W.m (q 0) (q 1)).symm
  have hKFfar_img_cl : IsClosed ((Φ_col ∘ parabSheetF) '' K_Ffar) := by
    have hcont : ContinuousOn (Φ_col ∘ parabSheetF) K_Ffar := by
      have hEq_on : Set.EqOn (Φ_col ∘ parabSheetF) (W.Ψ_W ∘ parabSheetF) K_Ffar := fun q hq => hF_eq_Ψ q hq.1 hq.2.1
      exact (W.contMDiffOn_Ψ.continuousOn.comp parabSheetF_contDiff.continuous.continuousOn
        fun q hq => hF_in_thW q (by exact hq.1) (by exact hq.2.1)).congr hEq_on
    exact (hKFfar_cpt.image_of_continuousOn hcont).isClosed
  let U_goodM : Set M := U_nbhd ∩ K_avoidᶜ ∩ (extraAvoid r_u)ᶜ ∩ (W.wCore '' K_Wfar)ᶜ ∩ ((Φ_col ∘ parabSheetF) '' K_Ffar)ᶜ
  have hUgoodM_open : IsOpen U_goodM :=
    (((hU_open.inter hK_cl.isOpen_compl).inter (hExtra_cl r_u hru_pos).isOpen_compl).inter
      hKWfar_img_cl.isOpen_compl).inter hKFfar_img_cl.isOpen_compl
  have hKseg_in_UgoodM : K_seg ⊆ U_raw ∩ E_raw ⁻¹' U_goodM := by
    rintro _ ⟨τ, hτ, rfl⟩
    refine ⟨hKseg_sub ⟨τ, hτ, rfl⟩, ?_⟩
    have hE_eq : E_raw (WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) =
        W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) := by
      change W.Ψ_W (T_arc4 (WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0])) = _
      rw [hT_seg_eq τ]; rfl
    rw [Set.mem_preimage, hE_eq]
    refine ⟨⟨⟨⟨hU_cov_arc τ hτ, hK_disj_arc τ hτ⟩, hExtra_disj_arc r_u hru_pos τ hτ⟩, ?_⟩, ?_⟩
    · rintro ⟨p, ⟨hpL, hpFar⟩, hWeq⟩
      have hp_eq : p = parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) := by
        by_contra hne
        exact hβ_nodp τ hτ p hpL hne hWeq
      apply hpFar
      refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0], Metric.self_subset_thickening hρinj_pos K_seg ⟨τ, hτ, rfl⟩, ?_⟩
      rw [hT_seg_eq τ, ← hp_eq]
    · rintro ⟨q, ⟨hq0, hq1, hqFar⟩, hFeq⟩
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
      · have hW0 : W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), 0])) =
            Φ_col (parabSheetF (WithLp.toLp 2 ![p_q 0 + c, (0 : ℝ)])) := by
          have h0_eq : WithLp.toLp 2 ![(0 : ℝ),
              (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), 0])) 0,
              (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), 0])) 1, 0] =
              parabSheetF (WithLp.toLp 2 ![p_q 0 + c, (0 : ℝ)]) := by
            ext k; fin_cases k <;> simp [parabGuidingArcDiffeo, parabSheetF]
          change W.Ψ_W _ = _; rw [h0_eq]
          exact (hF_eq_Ψ (WithLp.toLp 2 ![p_q 0 + c, (0 : ℝ)]) (by simpa using hsc_lt1.le.trans (by linarith [W.hrtop_pos]))
            (by simpa using div_nonneg W.hrtop_pos.le (by norm_num : (0 : ℝ) ≤ 8))).symm
        have hth1 : parabSheetF q ∈ Metric.thickening ρ_c parabLensBdry4D :=
          Metric.thickening_mono (W.hrtop_le.trans (W.hrW_lt.le.trans (by linarith))) _ (hF_in_th q hq0 hq1)
        have hth2 : parabSheetF (WithLp.toLp 2 ![p_q 0 + c, (0 : ℝ)]) ∈ Metric.thickening ρ_c parabLensBdry4D :=
          Metric.self_subset_thickening hρc0 parabLensBdry4D ⟨rfl, rfl, by simpa [parabSheetF] using hsc_lt1.le, Or.inl (by simp [parabSheetF])⟩
        have hpeq : parabSheetF q = parabSheetF (WithLp.toLp 2 ![p_q 0 + c, (0 : ℝ)]) :=
          hΦ_inj hth1 hth2 (hFeq.trans hW0)
        apply hqFar
        refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 0, 0], Metric.self_subset_thickening hρinj_pos K_seg ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
        rw [hT_seg_eq 0, hpeq]; ext k; fin_cases k <;> simp [parabGuidingArcDiffeo, parabSheetF]
      · exact hF_disj_arc τ ⟨hτ_pos, hτ.2⟩ q hq0 hq1 hFeq.symm
  obtain ⟨ρ_good0, hρg0_pos, hρg0_sub⟩ := hKseg_cpt.exists_thickening_subset_open
    (hEraw_sm.continuousOn.isOpen_inter_preimage hUraw_open hUgoodM_open) hKseg_in_UgoodM
  let ρ_good : ℝ := min ρ_inj ρ_good0
  have hρgood_pos : 0 < ρ_good := lt_min hρinj_pos hρg0_pos
  have hρgood_le_inj : ρ_good ≤ ρ_inj := min_le_left _ _
  have hρgood_sub_good : Metric.thickening ρ_good K_seg ⊆ U_raw ∩ E_raw ⁻¹' U_goodM :=
    (Metric.thickening_mono (min_le_right _ _) K_seg).trans hρg0_sub
  -- Choose `ρ_str > 0` so `g₀_loc, g₂_loc` are tiny on `closedBall 0 (2 * ρ_str)`!
  have hg02_small : ∀ᶠ v in 𝓝 (0 : Euc 2), |g₀_loc v| < ρ_good / 8 ∧ |g₂_loc v| < min (ρ_good / 8) (1 / (8 * M_tr)) := by
    have hc0 : ContinuousAt g₀_loc 0 := hg0_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrv1_pos))
    have hc2 : ContinuousAt g₂_loc 0 := hg2_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrv1_pos))
    have h1 := (Metric.tendsto_nhds.mp hc0.tendsto) (ρ_good / 8) (by positivity)
    have h2 := (Metric.tendsto_nhds.mp hc2.tendsto) (min (ρ_good / 8) (1 / (8 * M_tr))) (lt_min (by positivity) (by positivity))
    filter_upwards [h1, h2] with v hv1 hv2
    simpa [Real.dist_eq, hg0_zero, hg2_zero] using And.intro hv1 hv2
  obtain ⟨ρ_str0, hρstr0_pos, hρstr0_prop⟩ := Metric.mem_nhds_iff.mp hg02_small
  let ρ_str : ℝ := min (r_v1 / 4) (ρ_str0 / 4)
  have hρstr_pos : 0 < ρ_str := lt_min (by positivity) (by positivity)
  have hclamp_in_ball : ∀ v : Euc 2, smoothClamp2DR ρ_str v ∈ Metric.ball (0 : Euc 2) (min r_v1 ρ_str0) := fun v => by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 := smoothClamp2DR_norm_lt hρstr_pos v
    have h2 : ρ_str ≤ r_v1 / 4 := min_le_left _ _
    have h3 : ρ_str ≤ ρ_str0 / 4 := min_le_right _ _
    exact lt_min (by linarith) (by linarith)
  let gt₀ : Euc 2 → ℝ := fun v => g₀_loc (smoothClamp2DR ρ_str v)
  let gt₂ : Euc 2 → ℝ := fun v => g₂_loc (smoothClamp2DR ρ_str v)
  have hgt₀_cd : ContDiff ℝ ∞ gt₀ :=
    hg0_cd.comp_contDiff (smoothClamp2DR_contDiff ρ_str) fun v => Metric.ball_subset_ball (min_le_left _ _) (hclamp_in_ball v)
  have hgt₂_cd : ContDiff ℝ ∞ gt₂ :=
    hg2_cd.comp_contDiff (smoothClamp2DR_contDiff ρ_str) fun v => Metric.ball_subset_ball (min_le_left _ _) (hclamp_in_ball v)
  have hgt_bd : ∀ v : Euc 2, |gt₀ v| < ρ_good / 8 ∧ |gt₂ v| < min (ρ_good / 8) (1 / (8 * M_tr)) := fun v =>
    hρstr0_prop (Metric.ball_subset_ball (min_le_right _ _) (hclamp_in_ball v))
  have hderiv_small : ∀ (t : ℝ) (v : Euc 2), |deriv fig15_9CutZ2 t * gt₂ v| ≤ 1 / 2 := fun t v => by
    rw [abs_mul, fig15_9CutZ2_deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : |deriv Real.smoothTransition (4 * t - 2)| ≤ M_tr := hMtr_bd _
    have h2 : |gt₂ v| ≤ 1 / (8 * M_tr) := (hgt_bd v).2.le.trans (min_le_right _ _)
    calc 4 * |deriv Real.smoothTransition (4 * t - 2)| * |gt₂ v|
        ≤ 4 * M_tr * (1 / (8 * M_tr)) := by gcongr
      _ = 1 / 2 := by field_simp [hMtr_pos.ne']; ring
  let H_str : Euc4 → Euc4 := fig15_9Straighten4D gt₀ gt₂
  obtain ⟨hHstr_inj, hHstr_bij⟩ := fig15_9Straighten4D_injective_and_bijective_fderiv hgt₀_cd hgt₂_cd hderiv_small
  -- Step 5: Pick `s_len, σ > 0` so `E_q := E_raw ∘ H_str ∘ fig15_9Scale4D σ s_len` embeds `ball 0 40` into `E_raw '' thickening ρ_good K_seg`!
  let s_len : ℝ := min (ρ_good / 8) (1 / 8)
  have hslen_pos : 0 < s_len := lt_min (by positivity) (by norm_num)
  have huinv_half : ∃ r_h > 0, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_h, u_inv v ∈ Metric.ball u_q (r_u / 2) := by
    have hc : ContinuousAt u_inv 0 := huinv_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrv_pos))
    obtain ⟨rh, hrh_pos, hrh_sub⟩ := Metric.mem_nhds_iff.mp
      (hc.preimage_mem_nhds (by rw [huinv_0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hru_pos))))
    exact ⟨rh / 2, half_pos hrh_pos, fun v hv => hrh_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hv) (half_lt_self hrh_pos)))⟩
  obtain ⟨r_h, hrh_pos, hrh_maps⟩ := huinv_half
  let σ : ℝ := min (ρ_str / 64) (min (ρ_good / 512) (min (W.r_top / 1024) (min ((1 - |p_q 0 + c|) / 128) (r_h / 64))))
  have hσ_pos : 0 < σ :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by linarith [W.hrtop_pos])
      (lt_min (by linarith [hsc_lt1]) (by positivity))))
  have h40σ_str : 40 * σ ≤ ρ_str := by have : σ ≤ ρ_str / 64 := min_le_left _ _; linarith
  have h40σ_good : 40 * σ < ρ_good / 8 := by
    have : σ ≤ ρ_good / 512 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have h40σ_rtop : 40 * σ < W.r_top / 16 := by
    have : σ ≤ W.r_top / 1024 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith [W.hrtop_pos]
  have h40σ_s : 40 * σ < 1 - |p_q 0 + c| := by
    have : σ ≤ (1 - |p_q 0 + c|) / 128 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith [hsc_lt1]
  have h40σ_rh : 40 * σ ≤ r_h := by
    have : σ ≤ r_h / 64 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  let M_scale : Euc4 → Euc4 := fig15_9Scale4D σ s_len
  let E_model : Euc4 → Euc4 := H_str ∘ M_scale
  let E_q : Euc4 → M := E_raw ∘ E_model
  obtain ⟨hMsc_inj, hMsc_bij⟩ := fig15_9Scale4D_injective_and_bijective_fderiv hσ_pos hslen_pos
  have hEmodel_cd : ContDiff ℝ ∞ E_model :=
    (fig15_9Straighten4D_contDiff hgt₀_cd hgt₂_cd).comp (fig15_9Scale4D_contDiff hslen_pos)
  have hEmodel_inj : Function.Injective E_model := hHstr_inj.comp hMsc_inj
  have hEmodel_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ E_model z) := fun z => by
    have hcomp := (((fig15_9Straighten4D_contDiff hgt₀_cd hgt₂_cd).differentiable (by simp) (M_scale z)).hasFDerivAt.comp z
      ((fig15_9Scale4D_contDiff (σ := σ) hslen_pos).differentiable (by simp) z).hasFDerivAt).fderiv
    dsimp only [E_model, H_str, M_scale]
    rw [hcomp]; exact (hHstr_bij _).comp (hMsc_bij z)
  have hEmodel_maps : ∀ z ∈ Metric.closedBall (0 : Euc4) 40, E_model z ∈ Metric.thickening ρ_good K_seg := fun z hz => by
    have hzn : ‖z‖ ≤ 40 := mem_closedBall_zero_iff.mp hz
    have hcoord : ∀ k : Fin 4, |z k| ≤ 40 := fun k => by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le z k).trans hzn
    let t_str := fig15_9Stretch s_len (z 2)
    have ht_bds := fig15_9Stretch_bounds hslen_pos (z 2)
    let τ_cl : ℝ := max 0 (min 1 t_str)
    have hτ_Icc : τ_cl ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have ht_diff : |t_str - τ_cl| ≤ s_len / 2 := by
      by_cases h0 : t_str ≤ 0
      · have : τ_cl = 0 := by dsimp [τ_cl]; rw [min_eq_right (by linarith), max_eq_left h0]
        rw [this, sub_zero, abs_of_nonpos h0]; linarith [ht_bds.1]
      · by_cases h1 : 1 ≤ t_str
        · have : τ_cl = 1 := by dsimp [τ_cl]; rw [min_eq_left h1, max_eq_right zero_le_one]
          rw [this, abs_of_nonneg (by linarith)]; linarith [ht_bds.2]
        · push Not at h0 h1
          have : τ_cl = t_str := by dsimp [τ_cl]; rw [min_eq_right h1.le, max_eq_right h0.le]
          rw [this, sub_self, abs_zero]; linarith [hslen_pos]
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), 0, τ_cl, 0], ⟨τ_cl, hτ_Icc, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    let v13 : Euc 2 := WithLp.toLp 2 ![σ * z 1, σ * z 3]
    have hcut_bds : |fig15_9CutZ2 t_str| ≤ 1 := by
      dsimp only [fig15_9CutZ2]
      exact abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg (4 * t_str - 2)], Real.smoothTransition.le_one _⟩
    have hc0 : |(E_model z) 0| < ρ_good / 4 := by
      change |σ * z 0 + fig15_9CutZ2 t_str * gt₀ v13| < ρ_good / 4
      calc |σ * z 0 + fig15_9CutZ2 t_str * gt₀ v13|
          ≤ |σ * z 0| + |fig15_9CutZ2 t_str * gt₀ v13| := abs_add_le _ _
        _ = σ * |z 0| + |fig15_9CutZ2 t_str| * |gt₀ v13| := by rw [abs_mul, abs_of_pos hσ_pos, abs_mul]
        _ ≤ σ * 40 + 1 * |gt₀ v13| := by gcongr; exact hcoord 0
        _ < ρ_good / 8 + ρ_good / 8 := by linarith [(hgt_bd v13).1, h40σ_good]
        _ = ρ_good / 4 := by ring
    have hc1 : |(E_model z) 1| < ρ_good / 4 := by
      change |σ * z 1| < ρ_good / 4
      rw [abs_mul, abs_of_pos hσ_pos]
      calc σ * |z 1| ≤ σ * 40 := by gcongr; exact hcoord 1
        _ < ρ_good / 8 := by linarith [h40σ_good]
        _ < ρ_good / 4 := by linarith [hρgood_pos]
    have hc2 : |(E_model z) 2 - τ_cl| < ρ_good / 4 := by
      change |t_str + fig15_9CutZ2 t_str * gt₂ v13 - τ_cl| < ρ_good / 4
      have hre : t_str + fig15_9CutZ2 t_str * gt₂ v13 - τ_cl = (t_str - τ_cl) + fig15_9CutZ2 t_str * gt₂ v13 := by ring
      rw [hre]
      calc |(t_str - τ_cl) + fig15_9CutZ2 t_str * gt₂ v13|
          ≤ |t_str - τ_cl| + |fig15_9CutZ2 t_str| * |gt₂ v13| := (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ s_len / 2 + 1 * |gt₂ v13| := by gcongr
        _ < ρ_good / 16 + ρ_good / 8 := by
            have hs1 : s_len ≤ ρ_good / 8 := min_le_left _ _
            have hg2 : |gt₂ v13| < ρ_good / 8 := lt_of_lt_of_le (hgt_bd v13).2 (min_le_left _ _)
            linarith
        _ < ρ_good / 4 := by linarith [hρgood_pos]
    have hc3 : |(E_model z) 3| < ρ_good / 4 := by
      change |σ * z 3| < ρ_good / 4
      rw [abs_mul, abs_of_pos hσ_pos]
      calc σ * |z 3| ≤ σ * 40 := by gcongr; exact hcoord 3
        _ < ρ_good / 8 := by linarith [h40σ_good]
        _ < ρ_good / 4 := by linarith [hρgood_pos]
    have hsq : ‖E_model z - WithLp.toLp 2 ![(0 : ℝ), 0, τ_cl, 0]‖ ^ 2 =
        (E_model z) 0 ^ 2 + (E_model z) 1 ^ 2 + ((E_model z) 2 - τ_cl) ^ 2 + (E_model z) 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
    have h0sq : (E_model z) 0 ^ 2 < (ρ_good / 4) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg ((E_model z) 0), hc0]
    have h1sq : (E_model z) 1 ^ 2 < (ρ_good / 4) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg ((E_model z) 1), hc1]
    have h2sq : ((E_model z) 2 - τ_cl) ^ 2 < (ρ_good / 4) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg ((E_model z) 2 - τ_cl), hc2]
    have h3sq : (E_model z) 3 ^ 2 < (ρ_good / 4) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg ((E_model z) 3), hc3]
    nlinarith only [norm_nonneg (E_model z - WithLp.toLp 2 ![(0 : ℝ), 0, τ_cl, 0]), hρgood_pos, hsq, h0sq, h1sq, h2sq, h3sq]
  -- Step 6: Lift `fig15_9_diffeo_4d` along `E_q` on `ball 0 40` via `lift_diffeo_along_embedding_4d`!
  have hEq_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_q (Metric.ball (0 : Euc4) 40) :=
    (hEraw_sm.mono hρinj_sub).comp hEmodel_cd.contMDiff.contMDiffOn fun z hz =>
      Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps z (Metric.ball_subset_closedBall hz))
  have hEq_inj : Set.InjOn E_q (Metric.ball (0 : Euc4) 40) := fun z₁ hz₁ z₂ hz₂ hEq12 =>
    hEmodel_inj (hρinj_inj (Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps z₁ (Metric.ball_subset_closedBall hz₁)))
      (Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps z₂ (Metric.ball_subset_closedBall hz₂))) hEq12)
  have hEq_bij : ∀ z ∈ Metric.ball (0 : Euc4) 40, Function.Bijective (fderiv ℝ (chartAt Euc4 (E_q z) ∘ E_q) z) := fun z hz => by
    have hz_raw : E_model z ∈ U_raw := hρinj_sub (Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps z (Metric.ball_subset_closedBall hz)))
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (E_raw (E_model z)) ∘ E_raw) (E_model z) := by
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (E_raw (E_model z))) (E_raw (E_model z)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ (hEraw_sm.contMDiffAt (hUraw_open.mem_nhds hz_raw)))).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ E_model z := hEmodel_cd.differentiable (by simp) z
    have hcomp : fderiv ℝ (chartAt Euc4 (E_q z) ∘ E_q) z =
        (fderiv ℝ (chartAt Euc4 (E_raw (E_model z)) ∘ E_raw) (E_model z)).comp (fderiv ℝ E_model z) :=
      (hd1.hasFDerivAt.comp z hd2.hasFDerivAt).fderiv
    rw [hcomp]
    exact (hEraw_bij (E_model z) hz_raw).comp (hEmodel_bij z)
  obtain ⟨Φ15, hΦ15_eq, hΦ15_cd, hΦ15_symm_cd, hΦ15_supp, hΦ15_sheet, hΦ15_disj, hΦ15_inter⟩ := fig15_9_diffeo_4d
  have hA1_eq : ∀ z, fig15_9ShearAmbientIsotopy_A7.homeo 1 z = Φ15 z := fun z =>
    (fig15_9Shear4D_t_one_A7 z).trans (hΦ15_eq z).symm
  have hA1_symm_eq : ∀ z, (fig15_9ShearAmbientIsotopy_A7.homeo 1).symm z = Φ15.symm z := fun z => by
    apply Φ15.injective; rw [Φ15.apply_symm_apply, ← hA1_eq, (fig15_9ShearAmbientIsotopy_A7.homeo 1).apply_symm_apply]
  obtain ⟨F_q, hFq1_sm, hFq1_symm_sm, hFq_on, hFq_out⟩ :=
    lift_isotopy_along_embedding_4d_A7 Metric.isOpen_ball (by norm_num : (0 : ℝ) < 36) (by norm_num : (36 : ℝ) < 38)
      (Metric.closedBall_subset_ball (by norm_num)) hEq_sm hEq_inj hEq_bij
      fig15_9ShearAmbientIsotopy_A7 (fun t z hz => fig15_9Shear4D_t_eq_self_outside_A7 t hz)
      (by convert hΦ15_cd using 1; exact funext hA1_eq)
      (by convert hΦ15_symm_cd using 1; exact funext hA1_symm_eq)
  let Ψ_q : M ≃ₜ M := F_q.homeo 1
  have hΨq_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q := hFq1_sm
  have hΨq_symm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q.symm := hFq1_symm_sm
  have hΨq_on : ∀ z ∈ Metric.closedBall (0 : Euc4) 38, Ψ_q (E_q z) = E_q (Φ15 z) := fun z hz => by
    simpa [Ψ_q, hA1_eq] using hFq_on 1 z hz
  have hΨq_out : ∀ y, y ∉ E_q '' Metric.closedBall (0 : Euc4) 36 → Ψ_q y = y ∧ Ψ_q.symm y = y :=
    fun y hy => hFq_out 1 y hy
  let K_supp : Set M := E_q '' Metric.closedBall (0 : Euc4) 36
  have hKsupp_cpt : IsCompact K_supp :=
    (isCompact_closedBall (0 : Euc4) 36).image_of_continuousOn
      (hEq_sm.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))
  have hKsupp_sub_good : K_supp ⊆ U_goodM := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hρgood_sub_good (hEmodel_maps z (Metric.closedBall_subset_closedBall (by norm_num) hz))).2
  have hKsupp_sub_W : K_supp ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨T_arc4 (E_model z), (hρgood_sub_good (hEmodel_maps z (Metric.closedBall_subset_closedBall (by norm_num) hz))).1, rfl⟩
  have hcl0 : smoothClamp2DR ρ_str 0 = 0 := smoothClamp2DR_eq_self hρstr_pos (by rw [norm_zero]; exact hρstr_pos.le)
  have h0_eq : WithLp.toLp 2 ![(0 : ℝ), 0] = (0 : Euc 2) := by ext i; fin_cases i <;> rfl
  exact ⟨{
    c := c
    hsc_lt1 := hsc_lt1
    r_u := r_u
    r_v := r_v
    r_v1 := r_v1
    ρ_inj := ρ_inj
    ρ_good := ρ_good
    ρ_str := ρ_str
    s_len := s_len
    σ := σ
    r_h := r_h
    hru_pos := hru_pos
    hru_le := hru_le
    hrv_pos := hrv_pos
    hrv1_pos := hrv1_pos
    hrv1_le := hrv1_le
    hρinj_pos := hρinj_pos
    hρgood_pos := hρgood_pos
    hρgood_le_inj := hρgood_le_inj
    hρstr_pos := hρstr_pos
    hρstr_le_rv1 := min_le_left _ _
    hslen_pos := hslen_pos
    hσ_pos := hσ_pos
    h40σ_str := h40σ_str
    h40σ_rtop := h40σ_rtop
    h40σ_s := h40σ_s
    h40σ_rh := h40σ_rh
    e_arc := e_arc
    hearc_symm := hearc_symm
    hearc_apply := hearc_apply
    hρinj_inj := hρinj_inj
    u_inv := u_inv
    huinv_cd := huinv_cd
    huinv_right := huinv_right
    huinv_left := fun u hu hv => huinv_left u (Metric.closedBall_subset_closedBall hru_le1 hu) hv
    hrh_maps := hrh_maps
    hdet_ne := hdet_ne
    hdet_const := hdet_const
    gt₀ := gt₀
    gt₂ := gt₂
    hgt₀_eq := fun v hv => by dsimp only [gt₀, g₀_loc, S_loc]; rw [smoothClamp2DR_eq_self hρstr_pos hv]; rfl
    hgt₂_eq := fun v hv => by dsimp only [gt₂, g₂_loc, S_loc]; rw [smoothClamp2DR_eq_self hρstr_pos hv]; rfl
    hgt₀_zero := by dsimp only [gt₀]; rw [h0_eq, hcl0, hg0_zero]
    hgt₂_zero := by dsimp only [gt₂]; rw [h0_eq, hcl0, hg2_zero]
    hderiv_small := hderiv_small
    hEmodel_maps := hEmodel_maps
    hEq_sm := hEq_sm
    hEq_inj := hEq_inj
    hEq_bij := hEq_bij
    Φ15 := Φ15
    hΦ15_supp := hΦ15_supp
    hΦ15_sheet := hΦ15_sheet
    hΦ15_disj := hΦ15_disj
    hΦ15_inter := hΦ15_inter
    F_q := F_q
    hFq_out := hFq_out
    Ψ_q := Ψ_q
    hFq_one := rfl
    hΨq_sm := hΨq_sm
    hΨq_symm_sm := hΨq_symm_sm
    hΨq_on := hΨq_on
    hΨq_out := hΨq_out
    hKsupp_cpt := hKsupp_cpt
    hKsupp_U := fun y hy => (hKsupp_sub_good hy).1.1.1.1
    hKsupp_disj_avoid := Set.disjoint_left.mpr fun y hy => (hKsupp_sub_good hy).1.1.1.2
    hKsupp_disj_extra := Set.disjoint_left.mpr fun y hy => (hKsupp_sub_good hy).1.1.2
    hKsupp_sub_W := hKsupp_sub_W
    hKsupp_no_Wfar := fun y hy p hpL hWeq => by
      by_contra hnot; exact (hKsupp_sub_good hy).1.2 ⟨p, ⟨hpL, hnot⟩, hWeq⟩
    hKsupp_no_Ffar := fun y hy q hq0 hq1 hFeq => by
      by_contra hnot; exact (hKsupp_sub_good hy).2 ⟨q, ⟨hq0, hq1, hnot⟩, hFeq⟩
    hfu_cl_src := fun u hu => (hfu_cl_good u hu).1
    hfu_hits_W_only_uq := hfu_hits_W_only_uq
    hF_eq_Ψ := hF_eq_Ψ
    hF_in_thW := hF_in_thW
    hEraw_ztop := hEraw_ztop }⟩

set_option maxHeartbeats 1200000 in
/-- Strengthened version of `exists_fig15_9_isotopy_on_whitney_with_slope_4d_A7` additionally
avoiding a radius-dependent closed obstacle `extraAvoid r_u`. -/
theorem exists_fig15_9_isotopy_on_whitney_with_slope_extra_4d_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : WhitneyDiscCore_A7 ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D)
    (hpq_nodp : ∀ p ∈ parabLens2D, p ≠ p_q → W.wCore p ≠ W.wCore p_q)
    {f_S : Euc 2 → M} (hfS_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_S) {u_q : Euc 2}
    (hEq : W.wCore p_q = f_S u_q)
    (htr : IsManifoldTransverseAt 4 W.wCore f_S p_q u_q)
    (c : ℝ) (hsc_lt1 : |p_q 0 + c| < 1)
    (hβ_lens : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ parabLens2D)
    (hβ_int : ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
      parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ parabLensInt2D)
    (hβ_nodp : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ parabLens2D,
      p ≠ parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) →
      W.wCore p ≠ W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])))
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hK_disj_arc : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_avoid)
    (hF_disj_arc : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) ≠ Φ_col (parabSheetF q))
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hU_cov_arc : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) ∈ U_nbhd)
    {r_u0 : ℝ} (hru0 : 0 < r_u0)
    (extraAvoid : ℝ → Set M) (hExtra_cl : ∀ r > 0, IsClosed (extraAvoid r))
    (hExtra_disj_arc : ∀ r > 0, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ extraAvoid r) :
    ∃ (r_u : ℝ) (F_q : GlobalIsotopy M) (K_supp : Set M) (u_pos u_neg q_pos q_neg : Euc 2),
      let Ψ_q := F_q.homeo 1
      0 < r_u ∧ r_u ≤ r_u0 ∧
      (∀ t : unitInterval, ∀ y, y ∉ K_supp → F_q.homeo t y = y ∧ (F_q.homeo t).symm y = y) ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q.symm ∧
      IsCompact K_supp ∧ K_supp ⊆ U_nbhd ∧ Disjoint K_supp K_avoid ∧ Disjoint K_supp (extraAvoid r_u) ∧
      K_supp ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      (∀ y, y ∉ K_supp → Ψ_q y = y ∧ Ψ_q.symm y = y) ∧
      (∀ u ∈ Metric.closedBall u_q r_u, f_S u ∈ K_supp → u ∈ Metric.ball u_q (r_u / 2)) ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ p ∈ parabLens2D, Ψ_q (f_S u) ≠ W.wCore p) ∧
      u_pos ∈ Metric.ball u_q (r_u / 2) ∧ u_neg ∈ Metric.ball u_q (r_u / 2) ∧ u_pos ≠ u_neg ∧
      |q_pos 0| < 1 ∧ |q_neg 0| < 1 ∧ |q_pos 1| < W.r_top / 16 ∧ |q_neg 1| < W.r_top / 16 ∧ q_pos ≠ q_neg ∧
      Ψ_q (f_S u_pos) = Φ_col (parabSheetF q_pos) ∧
      Ψ_q (f_S u_neg) = Φ_col (parabSheetF q_neg) ∧
      Ψ_q (f_S u_pos) ∈ K_supp ∧ Ψ_q (f_S u_neg) ∈ K_supp ∧
      manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos ≠ 0 ∧
      manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos =
        -manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_neg q_neg ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
        Ψ_q (f_S u) = Φ_col (parabSheetF q) → Ψ_q (f_S u) ∈ K_supp →
        (u = u_pos ∧ q = q_pos) ∨ (u = u_neg ∧ q = q_neg)) := by
  classical
  obtain ⟨⟨c, hsc_lt1, r_u, r_v, r_v1, ρ_inj, ρ_good, ρ_str, s_len, σ, r_h,
    hru_pos, hru_le, hrv_pos, hrv1_pos, hrv1_le, hρinj_pos, hρgood_pos, hρgood_le_inj,
    hρstr_pos, hρstr_le_rv1, hslen_pos, hσ_pos, h40σ_str, h40σ_rtop, h40σ_s, h40σ_rh,
    e_arc, hearc_symm, hearc_apply, hρinj_inj,
    u_inv, huinv_cd, huinv_right, huinv_left, hrh_maps, hdet_ne, hdet_const,
    gt₀, gt₂, hgt₀_eq, hgt₂_eq, hgt₀_zero, hgt₂_zero, hderiv_small,
    hEmodel_maps, hEq_sm, hEq_inj, hEq_bij,
    Φ15, hΦ15_supp, hΦ15_sheet, hΦ15_disj, hΦ15_inter,
    F_q, hFq_out, Ψ_q, hFq_one, hΨq_sm, hΨq_symm_sm, hΨq_on, hΨq_out,
    hKsupp_cpt, hKsupp_U, hKsupp_disj_avoid, hKsupp_disj_extra, hKsupp_sub_W, hKsupp_no_Wfar, hKsupp_no_Ffar,
    hfu_cl_src, hfu_hits_W_only_uq, hF_eq_Ψ, hF_in_thW, hEraw_ztop⟩⟩ :=
    exists_fig15_9_model_setup_with_slope_A7 W hρc0 hρc1 hΦ_inj hpq hpq_nodp hfS_sm hEq htr
      c hsc_lt1 hβ_lens hβ_int hβ_nodp hK_cl hK_disj_arc hF_disj_arc hU_open hU_cov_arc hru0
      extraAvoid hExtra_cl hExtra_disj_arc
  have hL_pos : 0 < p_q 1 - (p_q 0 ^ 2 - 1) := by linarith only [hpq.2.1]
  let K_seg : Set Euc4 := (fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1
  let z_top : Euc4 := WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0]
  let T_arc4 : Euc4 → Euc4 := fig15_9ArcMap4D (p_q 0) (p_q 1) c
  let T_arc4Inv : Euc4 → Euc4 := fig15_9ArcMap4DInv (p_q 0) (p_q 1) c
  let E_raw : Euc4 → M := W.Ψ_W ∘ T_arc4
  let S_loc : Euc 2 → Euc4 := e_arc ∘ f_S
  let π₁₃ : Euc 2 → Euc 2 := fun u => WithLp.toLp 2 ![S_loc u 1, S_loc u 3]
  let H_str : Euc4 → Euc4 := fig15_9Straighten4D gt₀ gt₂
  let M_scale : Euc4 → Euc4 := fig15_9Scale4D σ s_len
  let E_model : Euc4 → Euc4 := H_str ∘ M_scale
  let E_q : Euc4 → M := E_raw ∘ E_model
  let K_supp : Set M := E_q '' Metric.closedBall (0 : Euc4) 36
  -- Step 7: Characterize `f_S u ∈ K_supp` for `u ∈ closedBall u_q r_u`!
  have hfS_on_Ksupp : ∀ u ∈ Metric.closedBall u_q r_u, ∀ z ∈ Metric.closedBall (0 : Euc4) 36,
      f_S u = E_q z → z 0 = 0 ∧ z 2 = 1 ∧ u = u_inv (WithLp.toLp 2 ![σ * z 1, σ * z 3]) := by
    intro u hu z hz hfeq
    have hz40 : z ∈ Metric.closedBall (0 : Euc4) 40 := Metric.closedBall_subset_closedBall (by norm_num) hz
    have hEm_inj : E_model z ∈ Metric.thickening ρ_inj K_seg := Metric.thickening_mono hρgood_le_inj K_seg (hEmodel_maps z hz40)
    have hSloc_eq : S_loc u = E_model z := by
      change e_arc (f_S u) = E_model z; rw [hfeq]; exact hearc_apply (E_model z) hEm_inj
    have hv13_norm : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ≤ 40 * σ := by
      have hzn : ‖z‖ ≤ 40 := mem_closedBall_zero_iff.mp hz40
      have hsq : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ σ ^ 2 * ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        have h1 : (σ * z 1) ^ 2 + (σ * z 3) ^ 2 = σ ^ 2 * (z 1 ^ 2 + z 3 ^ 2) := by ring
        rw [h1]; nlinarith only [sq_nonneg (z 0), sq_nonneg (z 2), sq_nonneg σ]
      have hz2 : ‖z‖ ^ 2 ≤ 40 ^ 2 := by nlinarith only [norm_nonneg z, hzn]
      have hsq2 : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ (40 * σ) ^ 2 :=
        calc ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ σ ^ 2 * ‖z‖ ^ 2 := hsq
          _ ≤ σ ^ 2 * 40 ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg σ)
          _ = (40 * σ) ^ 2 := by ring
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![σ * z 1, σ * z 3]), hσ_pos, hsq2]
    have hv13_ball : WithLp.toLp 2 ![σ * z 1, σ * z 3] ∈ Metric.ball (0 : Euc 2) r_v := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith only [hv13_norm, h40σ_str, hρstr_le_rv1, hrv1_le, hrv1_pos]
    have hπu_eq : π₁₃ u = WithLp.toLp 2 ![σ * z 1, σ * z 3] := by
      ext i; fin_cases i <;> simp [π₁₃, hSloc_eq, E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D]
    have hu_eq : u = u_inv (WithLp.toLp 2 ![σ * z 1, σ * z 3]) := by
      have hπ_eq' : WithLp.toLp 2 ![e_arc (f_S u) 1, e_arc (f_S u) 3] = WithLp.toLp 2 ![σ * z 1, σ * z 3] := hπu_eq
      rw [← hπ_eq']; exact (huinv_left u hu (hπ_eq' ▸ hv13_ball)).symm
    have h2_eq : 1 + gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3]) =
        fig15_9Stretch s_len (z 2) + fig15_9CutZ2 (fig15_9Stretch s_len (z 2)) * gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3]) := by
      have h := congrArg (fun w : Euc4 => w 2) hSloc_eq
      have hL : S_loc u 2 = 1 + gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3]) := by
        rw [hu_eq, hgt₂_eq _ (hv13_norm.trans h40σ_str)]; change _ = 1 + (S_loc _ 2 - 1); ring
      simpa [hL, E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D] using h
    have hstr_one : fig15_9Stretch s_len (z 2) = 1 := by
      have hmono : StrictMono (fun t : ℝ => t + fig15_9CutZ2 t * gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3])) := by
        refine strictMono_of_deriv_pos fun t => ?_
        have hd : HasDerivAt (fun τ : ℝ => τ + fig15_9CutZ2 τ * gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3]))
            (1 + deriv fig15_9CutZ2 t * gt₂ (WithLp.toLp 2 ![σ * z 1, σ * z 3])) t :=
          (hasDerivAt_id t).fun_add (((fig15_9CutZ2_contDiff.differentiable (by simp) t).hasDerivAt).mul_const _)
        rw [hd.deriv]; linarith only [(abs_le.mp (hderiv_small t (WithLp.toLp 2 ![σ * z 1, σ * z 3]))).1]
      apply hmono.injective
      dsimp only
      rw [fig15_9CutZ2_one (t := 1) (by norm_num), one_mul]; exact h2_eq.symm
    have hz2_eq : z 2 = 1 := (fig15_9Stretch_strictMono hslen_pos).injective (hstr_one.trans (fig15_9Stretch_one hslen_pos).symm)
    have hz0_eq : z 0 = 0 := by
      have h := congrArg (fun w : Euc4 => w 0) hSloc_eq
      have hL : S_loc u 0 = gt₀ (WithLp.toLp 2 ![σ * z 1, σ * z 3]) := by
        rw [hu_eq, hgt₀_eq _ (hv13_norm.trans h40σ_str)]; rfl
      simp only [hL, E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, hz2_eq, fig15_9Stretch_one hslen_pos, fig15_9CutZ2_one (t := 1) (by norm_num), one_mul] at h
      have : σ * z 0 = 0 := by linarith only [h]
      exact (mul_eq_zero.mp this).resolve_left hσ_pos.ne'
    exact ⟨hz0_eq, hz2_eq, hu_eq⟩
  have hKsupp_in_half : ∀ u ∈ Metric.closedBall u_q r_u, f_S u ∈ K_supp → u ∈ Metric.ball u_q (r_u / 2) := by
    rintro u hu ⟨z, hz, hfeq⟩
    obtain ⟨_, _, rfl⟩ := hfS_on_Ksupp u hu z hz hfeq.symm
    refine hrh_maps _ (mem_closedBall_zero_iff.mpr ?_)
    have hzn : ‖z‖ ≤ 36 := mem_closedBall_zero_iff.mp hz
    have hsq : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ σ ^ 2 * ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      have h1 : (σ * z 1) ^ 2 + (σ * z 3) ^ 2 = σ ^ 2 * (z 1 ^ 2 + z 3 ^ 2) := by ring
      rw [h1]; nlinarith only [sq_nonneg (z 0), sq_nonneg (z 2), sq_nonneg σ]
    have hz2 : ‖z‖ ^ 2 ≤ 40 ^ 2 := by nlinarith only [norm_nonneg z, hzn]
    have hsq2 : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ (40 * σ) ^ 2 :=
      calc ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ^ 2 ≤ σ ^ 2 * ‖z‖ ^ 2 := hsq
        _ ≤ σ ^ 2 * 40 ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg σ)
        _ = (40 * σ) ^ 2 := by ring
    have hle40 : ‖WithLp.toLp 2 ![σ * z 1, σ * z 3]‖ ≤ 40 * σ := by
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![σ * z 1, σ * z 3]), hσ_pos, hsq2]
    exact hle40.trans h40σ_rh
  -- Step 8: Show `Ψ_q (f_S u) ≠ W.wCore p` for all `u ∈ closedBall u_q r_u, p ∈ parabLens2D`!
  have hdisj_W : ∀ u ∈ Metric.closedBall u_q r_u, ∀ p ∈ parabLens2D, Ψ_q (f_S u) ≠ W.wCore p := by
    intro u hu p hpL hWeq
    by_cases hfuK : f_S u ∈ K_supp
    · rcases hfuK with ⟨z, hz, hfeq⟩
      obtain ⟨hz0, hz2, _⟩ := hfS_on_Ksupp u hu z hz hfeq.symm
      have hΨ_val : Ψ_q (f_S u) = E_q (Φ15 z) := by
        rw [← hfeq]; exact hΨq_on z (Metric.closedBall_subset_closedBall (by norm_num) hz)
      have hΦz_36 : Φ15 z ∈ Metric.closedBall (0 : Euc4) 36 := by
        by_contra hnot
        have := (hΦ15_supp (Φ15 z) hnot).2; rw [Φ15.symm_apply_apply] at this; exact hnot (this ▸ hz)
      have hWp_in_K : W.wCore p ∈ K_supp := by rw [← hWeq, hΨ_val]; exact ⟨Φ15 z, hΦz_36, rfl⟩
      have hp_not_far : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] ∈ T_arc4 '' Metric.thickening ρ_inj K_seg :=
        hKsupp_no_Wfar (W.wCore p) hWp_in_K p hpL rfl
      rcases hp_not_far with ⟨w, hw_th, hw_eq⟩
      have hw_Eraw : W.wCore p = E_raw w := by
        change W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = W.Ψ_W (T_arc4 w); rw [hw_eq]
      have hEm_eq_w : E_model (Φ15 z) = w :=
        hρinj_inj (Metric.thickening_mono hρgood_le_inj K_seg
          (hEmodel_maps (Φ15 z) (Metric.closedBall_subset_closedBall (by norm_num) hΦz_36))) hw_th
          (hΨ_val.symm.trans (hWeq.trans hw_Eraw))
      have hw1 : w 1 = 0 := by have := congrArg (fun x : Euc4 => x 3) hw_eq; simpa [T_arc4, fig15_9ArcMap4D] using this
      have hw3 : w 3 = 0 := by have := congrArg (fun x : Euc4 => x 0) hw_eq; simpa [T_arc4, fig15_9ArcMap4D] using this
      have hΦ1 : (Φ15 z) 1 = 0 := by
        have h := congrArg (fun x : Euc4 => x 1) hEm_eq_w
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          WithLp.ofLp_toLp, Matrix.cons_val_one, hw1] at h
        exact (mul_eq_zero.mp h).resolve_left hσ_pos.ne'
      have hΦ3 : (Φ15 z) 3 = 0 := by
        have h := congrArg (fun x : Euc4 => x 3) hEm_eq_w
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          WithLp.ofLp_toLp, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, hw3] at h
        exact (mul_eq_zero.mp h).resolve_left hσ_pos.ne'
      have hw2_nonneg : 0 ≤ w 2 := by
        have hinv := congrArg T_arc4Inv hw_eq
        dsimp only [T_arc4Inv, T_arc4] at hinv
        rw [fig15_9ArcMap4D_left_inv hL_pos c] at hinv
        have h2 := congrArg (fun x : Euc4 => x 2) hinv
        simp only [fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
        rw [h2]; exact div_nonneg (by linarith only [hpL.2.1]) hL_pos.le
      have hΦ2_nonneg : 0 ≤ (Φ15 z) 2 := by
        have h2 := congrArg (fun x : Euc4 => x 2) hEm_eq_w
        have hg2_0 : gt₂ (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3]) = 0 := by
          rw [hΦ1, hΦ3, mul_zero]; exact hgt₂_zero
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.tail_cons, Matrix.head_cons] at h2
        rw [hg2_0, mul_zero, add_zero] at h2
        rw [← h2] at hw2_nonneg
        exact (fig15_9Stretch_nonneg_iff hslen_pos _).mp hw2_nonneg
      exact Set.disjoint_left.mp hΦ15_disj ⟨z, ⟨hz0, hz2⟩, rfl⟩ ⟨hΦ1, hΦ2_nonneg, hΦ3⟩
    · rw [(hΨq_out (f_S u) hfuK).1] at hWeq
      have hu_eq : u = u_q := hfu_hits_W_only_uq u hu p hpL hWeq
      subst hu_eq
      apply hfuK
      refine ⟨z_top, by rw [mem_closedBall_zero_iff]; norm_num [z_top, EuclideanSpace.norm_eq, Fin.sum_univ_four], ?_⟩
      rw [← hEq, ← hEraw_ztop]
      change E_raw (E_model z_top) = E_raw z_top
      congr 1
      ext k; fin_cases k <;> simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        fig15_9Stretch_one hslen_pos, fig15_9CutZ2_one (t := 1) (by norm_num), z_top, hgt₀_zero, hgt₂_zero]
  -- Step 9: Exact 2 opposite-sign transverse intersections with `Φ_col ∘ parabSheetF`!
  let u_pos : Euc 2 := u_inv (WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)])
  let u_neg : Euc 2 := u_inv (WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)])
  let q_pos : Euc 2 := WithLp.toLp 2 ![p_q 0 + c, σ * fingerRoot]
  let q_neg : Euc 2 := WithLp.toLp 2 ![p_q 0 + c, -(σ * fingerRoot)]
  have hfr_lt1 : fingerRoot < 1 := by
    have hsq := fingerRoot_sq; nlinarith [fingerRoot_pos]
  have hfS_u_sgn : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      let z_s : Euc4 := WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 1, 0]
      let u_s : Euc 2 := u_inv (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)])
      let q_s : Euc 2 := WithLp.toLp 2 ![p_q 0 + c, σ * (sgn * fingerRoot)]
      u_s ∈ Metric.ball u_q (r_u / 2) ∧
      z_s ∈ Metric.closedBall (0 : Euc4) 36 ∧
      f_S u_s = E_q z_s ∧
      Ψ_q (f_S u_s) = Φ_col (parabSheetF q_s) ∧
      Ψ_q (f_S u_s) ∈ K_supp := by
    intro sgn hsgn z_s u_s q_s
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hvs_norm : ‖WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)]‖ ≤ 40 * σ := by
      have hsq : ‖WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)]‖ ^ 2 = (σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        rw [mul_pow, mul_pow, hs2, one_mul, mul_pow]
      have hsq2 : ‖WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)]‖ ^ 2 ≤ (40 * σ) ^ 2 := by
        rw [hsq]
        have hle1 : σ * fingerRoot ≤ 40 * σ := by nlinarith only [hσ_pos, hfr_lt1]
        exact sq_le_sq' (by nlinarith only [hσ_pos, fingerRoot_pos]) hle1
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)]), hσ_pos, hsq2]
    have hus_ball : u_s ∈ Metric.ball u_q (r_u / 2) :=
      hrh_maps _ (mem_closedBall_zero_iff.mpr (hvs_norm.trans h40σ_rh))
    have hzs_36 : z_s ∈ Metric.closedBall (0 : Euc4) 36 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z_s‖ ^ 2 = 3 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [z_s, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
      nlinarith only [norm_nonneg z_s, hsq]
    have hvs_rv : WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) r_v := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith only [hvs_norm, h40σ_str, hρstr_le_rv1, hrv1_le, hrv1_pos]
    have hEm_zs : E_model z_s = S_loc u_s := by
      have hgt0_s := hgt₀_eq _ (hvs_norm.trans h40σ_str)
      have hgt2_s := hgt₂_eq _ (hvs_norm.trans h40σ_str)
      have hright := huinv_right _ hvs_rv
      have h1_eq : S_loc u_s 1 = σ * (sgn * fingerRoot) := congrArg (fun w : Euc 2 => w 0) hright
      have h3_eq : S_loc u_s 3 = 0 := congrArg (fun w : Euc 2 => w 1) hright
      ext k; fin_cases k
      · change (E_model z_s) 0 = S_loc u_s 0
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          z_s, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, fig15_9Stretch_one hslen_pos,
          fig15_9CutZ2_one (t := 1) (by norm_num), one_mul]
        rw [hgt0_s]; rfl
      · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, z_s, h1_eq]
      · change (E_model z_s) 2 = S_loc u_s 2
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          z_s, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, fig15_9Stretch_one hslen_pos,
          fig15_9CutZ2_one (t := 1) (by norm_num), one_mul]
        rw [hgt2_s]; change 1 + (S_loc u_s 2 - 1) = S_loc u_s 2; ring
      · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, z_s, h3_eq]
    have hfS_eq : f_S u_s = E_q z_s := by
      have hus_cl : u_s ∈ Metric.closedBall u_q r_u := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hru_pos]) hus_ball)
      calc f_S u_s = e_arc.symm (S_loc u_s) := (e_arc.left_inv (hfu_cl_src u_s hus_cl)).symm
        _ = e_arc.symm (E_model z_s) := by rw [hEm_zs]
        _ = E_raw (E_model z_s) := hearc_symm _ (Metric.thickening_mono hρgood_le_inj K_seg
            (hEmodel_maps z_s (Metric.closedBall_subset_closedBall (by norm_num) hzs_36)))
    have hΦzs : Φ15 z_s = WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0] := by
      rw [hΦ15_sheet (sgn * fingerRoot) 0]
      ext k; fin_cases k
      · rfl
      · rfl
      · have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have harg : 1 - ((sgn * fingerRoot) ^ 2 + (0 : ℝ) ^ 2) = 1 / 2 := by
          rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, harg,
          smoothTransition_half]; norm_num
      · rfl
    have hΦzs_36 : Φ15 z_s ∈ Metric.closedBall (0 : Euc4) 36 := by
      rw [hΦzs, mem_closedBall_zero_iff]
      have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0]‖ ^ 2 = 1 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0]), hsq]
    have hEq_Φzs : E_q (Φ15 z_s) = Φ_col (parabSheetF q_s) := by
      rw [hΦzs]
      have hT_eq : T_arc4 (E_model (WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0])) = parabSheetF q_s := by
        ext k; fin_cases k <;> simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          fig15_9Stretch_zero hslen_pos, fig15_9CutZ2_zero (t := 0) (by norm_num), T_arc4, fig15_9ArcMap4D,
          parabGuidingArcDiffeo, parabSheetF, q_s]
      change W.Ψ_W (T_arc4 (E_model (WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0]))) = Φ_col (parabSheetF q_s)
      rw [hT_eq]
      have hqs0 : |q_s 0| ≤ 1 + W.r_top / 8 := by change |p_q 0 + c| ≤ 1 + W.r_top / 8; linarith only [hsc_lt1, W.hrtop_pos]
      have hqs1 : |q_s 1| ≤ W.r_top / 8 := by
        change |σ * (sgn * fingerRoot)| ≤ W.r_top / 8
        rw [abs_mul, abs_mul, abs_of_pos hσ_pos, hsgn_abs, one_mul, abs_of_pos fingerRoot_pos]
        nlinarith only [h40σ_rtop, hfr_lt1, hσ_pos, W.hrtop_pos]
      exact (hF_eq_Ψ q_s hqs0 hqs1).symm
    have hΨ_eq : Ψ_q (f_S u_s) = E_q (Φ15 z_s) := by
      rw [hfS_eq]; exact hΨq_on z_s (Metric.closedBall_subset_closedBall (by norm_num) hzs_36)
    exact ⟨hus_ball, hzs_36, hfS_eq, hΨ_eq.trans hEq_Φzs, hΨ_eq ▸ ⟨Φ15 z_s, hΦzs_36, rfl⟩⟩
  have hpos_d := hfS_u_sgn 1 (Or.inl rfl)
  have hneg_d := hfS_u_sgn (-1) (Or.inr rfl)
  have hu_pos_eq : u_inv (WithLp.toLp 2 ![σ * (1 * fingerRoot), (0 : ℝ)]) = u_pos := by simp [u_pos]
  have hu_neg_eq : u_inv (WithLp.toLp 2 ![σ * (-1 * fingerRoot), (0 : ℝ)]) = u_neg := by simp [u_neg]
  have hq_pos_eq : WithLp.toLp 2 ![p_q 0 + c, σ * (1 * fingerRoot)] = q_pos := by simp [q_pos]
  have hq_neg_eq : WithLp.toLp 2 ![p_q 0 + c, σ * (-1 * fingerRoot)] = q_neg := by simp [q_neg]
  rw [hu_pos_eq, hq_pos_eq] at hpos_d
  rw [hu_neg_eq, hq_neg_eq] at hneg_d
  have hupos_ne : u_pos ≠ u_neg := by
    intro hEq_u
    have h1 : WithLp.toLp 2 ![e_arc (f_S u_pos) 1, e_arc (f_S u_pos) 3] =
        WithLp.toLp 2 ![e_arc (f_S u_neg) 1, e_arc (f_S u_neg) 3] := congrArg π₁₃ hEq_u
    have hv_p : WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) r_v := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]‖ ^ 2 = (σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hsq2 : ‖WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]‖ ^ 2 ≤ (40 * σ) ^ 2 := by
        rw [hsq]; exact sq_le_sq' (by nlinarith only [hσ_pos, fingerRoot_pos]) (by nlinarith only [hσ_pos, hfr_lt1])
      have hn : ‖WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]‖ ≤ 40 * σ := by
        nlinarith only [norm_nonneg (WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]), hσ_pos, hsq2]
      linarith only [hn, h40σ_str, hρstr_le_rv1, hrv1_le, hrv1_pos]
    have hv_n : WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) r_v := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]‖ ^ 2 = (σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs, neg_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hsq2 : ‖WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]‖ ^ 2 ≤ (40 * σ) ^ 2 := by
        rw [hsq]; exact sq_le_sq' (by nlinarith only [hσ_pos, fingerRoot_pos]) (by nlinarith only [hσ_pos, hfr_lt1])
      have hn : ‖WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]‖ ≤ 40 * σ := by
        nlinarith only [norm_nonneg (WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]), hσ_pos, hsq2]
      linarith only [hn, h40σ_str, hρstr_le_rv1, hrv1_le, hrv1_pos]
    rw [huinv_right _ hv_p, huinv_right _ hv_n] at h1
    have h0 := congrArg (fun w : Euc 2 => w 0) h1
    change σ * fingerRoot = -(σ * fingerRoot) at h0
    linarith only [h0, mul_pos hσ_pos fingerRoot_pos]
  have hqpos_ne : q_pos ≠ q_neg := fun h => by
    have h1 := congrArg (fun w : Euc 2 => w 1) h
    change σ * fingerRoot = -(σ * fingerRoot) at h1
    linarith only [h1, mul_pos hσ_pos fingerRoot_pos]
  -- Step 10: Opposite `manifoldTransverseSign4D` via chart `e_Eq` on connected `ball 0 40`!
  obtain ⟨e_Eq, heEq_max, heEq_src, heEq_tgt, heEq_symm, heEq_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_ball hEq_sm hEq_inj hEq_bij
  have hcs_eq : orient.chartSign e_Eq (Ψ_q (f_S u_pos)) = orient.chartSign e_Eq (Ψ_q (f_S u_neg)) := by
    have hS_conn : IsPreconnected (E_q '' Metric.ball (0 : Euc4) 40) :=
      (convex_ball (0 : Euc4) 40).isPreconnected.image E_q hEq_sm.continuousOn
    have hsub_src : K_supp ⊆ E_q '' Metric.ball (0 : Euc4) 40 :=
      Set.image_mono (Metric.closedBall_subset_ball (by norm_num))
    exact orient_chartSign_const_of_isPreconnected orient heEq_max hS_conn (by rw [heEq_src])
      (hsub_src hpos_d.2.2.2.2) (hsub_src hneg_d.2.2.2.2)
  have hsign_sgn : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      let u_s : Euc 2 := u_inv (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)])
      let q_s : Euc 2 := WithLp.toLp 2 ![p_q 0 + c, σ * (sgn * fingerRoot)]
      manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_s q_s =
        orient.chartSign e_Eq (Ψ_q (f_S u_s)) *
        (if 0 < LinearMap.det (fderiv ℝ u_inv (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap then (1 : ℤ) else -1) *
        (if sgn = 1 then (1 : ℤ) else -1) := by
    intro sgn hsgn u_s q_s
    have hsd := hfS_u_sgn sgn hsgn
    have hu_in_src : Ψ_q (f_S u_s) ∈ e_Eq.source := by
      rw [heEq_src]; exact Set.image_mono (Metric.closedBall_subset_ball (by norm_num)) hsd.2.2.2.2
    have hF_sm_qs : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Φ_col ∘ parabSheetF) q_s := by
      have hqs0 : |q_s 0| < 1 + W.r_top / 8 := by change |p_q 0 + c| < 1 + W.r_top / 8; linarith only [hsc_lt1, W.hrtop_pos]
      have hqs1 : |q_s 1| < W.r_top / 8 := by
        have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        change |σ * (sgn * fingerRoot)| < W.r_top / 8
        rw [abs_mul, abs_mul, abs_of_pos hσ_pos, hs1, one_mul, abs_of_pos fingerRoot_pos]
        nlinarith only [h40σ_rtop, hfr_lt1, hσ_pos, W.hrtop_pos]
      have hopenF : IsOpen {q : Euc 2 | |q 0| < 1 + W.r_top / 8 ∧ |q 1| < W.r_top / 8} :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
      have hΨF_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (W.Ψ_W ∘ parabSheetF) q_s :=
        (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds
          (hF_in_thW q_s hqs0.le hqs1.le))).comp q_s parabSheetF_contDiff.contMDiff.contMDiffAt
      exact hΨF_at.congr_of_eventuallyEq (Filter.eventually_of_mem (hopenF.mem_nhds ⟨hqs0, hqs1⟩)
        fun q hq => hF_eq_Ψ q hq.1.le hq.2.le)
    rw [manifoldTransverseSign4D_eq_of_chart orient (hΨq_sm.comp hfS_sm).contMDiffAt hF_sm_qs hsd.2.2.2.1 heEq_max hu_in_src]
    -- Reparametrize left by `T_L p := u_inv (σ • p)` and right by `T_R q := (p_q 0 + c + σ q 0, σ q 1)`!
    let pS : Euc 2 := WithLp.toLp 2 ![sgn * fingerRoot, (0 : ℝ)]
    let pF : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot]
    let T_L : Euc 2 → Euc 2 := fun p => u_inv (σ • p)
    let T_R : Euc 2 → Euc 2 := fun q => WithLp.toLp 2 ![p_q 0 + c + σ * q 0, σ * q 1]
    have hTL_pS : T_L pS = u_s := by
      dsimp only [T_L, u_s, pS]; congr 1; ext i; fin_cases i <;> simp
    have hTR_pF : T_R pF = q_s := by ext i; fin_cases i <;> simp [T_R, pF, q_s]
    have hσpS_ball : σ • pS ∈ Metric.ball (0 : Euc 2) r_v := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]
      have hsq : ‖pS‖ ^ 2 = 1 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [pS, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs]
        rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
      have hpS_lt : ‖pS‖ < 1 := by nlinarith only [norm_nonneg pS, hsq]
      nlinarith only [hpS_lt, h40σ_str, hρstr_le_rv1, hrv1_le, hrv1_pos, hσ_pos]
    have hσpS_eq : σ • pS = WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)] := by
      ext i; fin_cases i <;> simp [pS]
    have hTL_diff : DifferentiableAt ℝ T_L pS :=
      ((huinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hσpS_ball)).differentiableAt (by simp)).comp pS
        (differentiableAt_id.const_smul σ)
    have hdet_TL : LinearMap.det (fderiv ℝ T_L pS).toLinearMap =
        σ ^ 2 * LinearMap.det (fderiv ℝ u_inv (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap := by
      have hfd : fderiv ℝ T_L pS = (fderiv ℝ u_inv (σ • pS)).comp (σ • ContinuousLinearMap.id ℝ (Euc 2)) := by
        have h1 := ((huinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hσpS_ball)).differentiableAt (by simp)).hasFDerivAt
        have h2 : HasFDerivAt (fun p : Euc 2 => σ • p) (σ • ContinuousLinearMap.id ℝ (Euc 2)) pS :=
          (hasFDerivAt_id pS).const_smul σ
        exact (h1.comp pS h2).fderiv
      rw [hfd]
      change LinearMap.det ((fderiv ℝ u_inv (σ • pS)).toLinearMap.comp (σ • ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap) = _
      rw [LinearMap.det_comp, hσpS_eq]
      have hdet_smul : LinearMap.det (σ • ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap = σ ^ 2 := by
        change LinearMap.det (σ • (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2)) = σ ^ 2
        rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]; ring
      rw [hdet_smul, mul_comm]
    have hdet_TL_ne : LinearMap.det (fderiv ℝ T_L pS).toLinearMap ≠ 0 := by
      rw [hdet_TL]; exact mul_ne_zero (pow_ne_zero 2 hσ_pos.ne') (hdet_ne _ (hσpS_eq ▸ hσpS_ball))
    have hdet_TL_pos_iff : (0 < LinearMap.det (fderiv ℝ T_L pS).toLinearMap) ↔
        (0 < LinearMap.det (fderiv ℝ u_inv (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap) := by
      rw [hdet_TL, mul_pos_iff_of_pos_left (sq_pos_of_pos hσ_pos)]
    have hTR_cd : ContDiff ℝ ∞ T_R := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hdet_TR : LinearMap.det (fderiv ℝ T_R pF).toLinearMap = σ ^ 2 := by
      have hfd : fderiv ℝ T_R pF = σ • ContinuousLinearMap.id ℝ (Euc 2) := by
        have hEq_TR : T_R = fun q => WithLp.toLp 2 ![p_q 0 + c, (0 : ℝ)] + σ • q := by
          funext q; ext k; fin_cases k <;> simp [T_R]
        rw [hEq_TR]
        have h1 : HasFDerivAt (fun q : Euc 2 => WithLp.toLp 2 ![p_q 0 + c, (0 : ℝ)] + σ • q)
            (0 + σ • ContinuousLinearMap.id ℝ (Euc 2)) pF :=
          (hasFDerivAt_const (𝕜 := ℝ) (WithLp.toLp 2 ![p_q 0 + c, (0 : ℝ)]) pF).fun_add ((hasFDerivAt_id (𝕜 := ℝ) pF).const_smul σ)
        rw [h1.fderiv, zero_add]
      rw [hfd]; change LinearMap.det (σ • (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2)) = σ ^ 2
      rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]; ring
    have hdet_TR_pos : 0 < LinearMap.det (fderiv ℝ T_R pF).toLinearMap := by rw [hdet_TR]; positivity
    have hL_diff : DifferentiableAt ℝ (e_Eq ∘ (Ψ_q ∘ f_S)) (T_L pS) := by
      rw [hTL_pS]
      exact (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas heEq_max).contMDiffAt
        (e_Eq.open_source.mem_nhds hu_in_src)).comp u_s (hΨq_sm.comp hfS_sm).contMDiffAt)).differentiableAt (by simp)
    have hR_diff : DifferentiableAt ℝ (e_Eq ∘ (Φ_col ∘ parabSheetF)) (T_R pF) := by
      rw [hTR_pF]
      have hqs_src : (Φ_col ∘ parabSheetF) q_s ∈ e_Eq.source := by
        change Φ_col (parabSheetF q_s) ∈ e_Eq.source
        rw [← hsd.2.2.2.1]; exact hu_in_src
      exact (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas heEq_max).contMDiffAt
        (e_Eq.open_source.mem_nhds hqs_src)).comp q_s hF_sm_qs)).differentiableAt (by simp)
    -- Show `(e_Eq ∘ Ψ_q ∘ f_S) ∘ T_L =ᶠ[𝓝 pS] sheetS` and `(e_Eq ∘ Φ_col ∘ parabSheetF) ∘ T_R =ᶠ[𝓝 pF] sheetF`!
    let sheetS : Euc 2 → Euc4 := fun p =>
      WithLp.toLp 2 ![(0 : ℝ), p 0, 1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2)), p 1]
    let sheetF : Euc 2 → Euc4 := fun q => WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0]
    have hL_ev : ((e_Eq ∘ (Ψ_q ∘ f_S)) ∘ T_L) =ᶠ[𝓝 pS] sheetS := by
      have hpS_lt2 : ‖pS‖ < 2 := by
        have hsq : ‖pS‖ ^ 2 = 1 / 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          simp only [pS, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Real.norm_eq_abs, sq_abs]
          rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
        nlinarith only [norm_nonneg pS, hsq]
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hpS_lt2))] with p hp
      have hpn : ‖p‖ < 2 := by rwa [Metric.mem_ball, dist_zero_right] at hp
      have hσp_le : ‖σ • p‖ ≤ 40 * σ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]; nlinarith only [hσ_pos, hpn]
      have hσp_rv : σ • p ∈ Metric.ball (0 : Euc 2) r_v := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith only [hσp_le, h40σ_str, hρstr_le_rv1, hrv1_le, hrv1_pos]
      have hzp_38 : WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1] ∈ Metric.closedBall (0 : Euc4) 38 := by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]‖ ^ 2 = 1 + ‖p‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]; ring
        nlinarith only [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]), norm_nonneg p, hpn, hsq]
      have hEm_p : E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]) = S_loc (T_L p) := by
        have hgt0_p := hgt₀_eq (σ • p) (hσp_le.trans h40σ_str)
        have hgt2_p := hgt₂_eq (σ • p) (hσp_le.trans h40σ_str)
        have hright := huinv_right (σ • p) hσp_rv
        have h1_eq : S_loc (T_L p) 1 = σ * p 0 := congrArg (fun w : Euc 2 => w 0) hright
        have h3_eq : S_loc (T_L p) 3 = σ * p 1 := congrArg (fun w : Euc 2 => w 1) hright
        have hv13_eq : WithLp.toLp 2 ![σ * p 0, σ * p 1] = σ • p := by ext i; fin_cases i <;> simp
        ext k; fin_cases k
        · change (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) 0 = S_loc (T_L p) 0
          simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
            WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, fig15_9Stretch_one hslen_pos,
            fig15_9CutZ2_one (t := 1) (by norm_num), one_mul, hv13_eq]
          rw [hgt0_p]; rfl
        · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, h1_eq]
        · change (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) 2 = S_loc (T_L p) 2
          simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
            WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, fig15_9Stretch_one hslen_pos,
            fig15_9CutZ2_one (t := 1) (by norm_num), one_mul, hv13_eq]
          rw [hgt2_p]; change 1 + (S_loc (T_L p) 2 - 1) = S_loc (T_L p) 2; ring
        · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, h3_eq]
      have hTL_in_cl : T_L p ∈ Metric.closedBall u_q r_u :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hru_pos])
          (hrh_maps (σ • p) (mem_closedBall_zero_iff.mpr (hσp_le.trans h40σ_rh))))
      have hfS_p : f_S (T_L p) = E_q (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]) := by
        calc f_S (T_L p) = e_arc.symm (S_loc (T_L p)) := (e_arc.left_inv (hfu_cl_src (T_L p) hTL_in_cl)).symm
          _ = e_arc.symm (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) := by rw [hEm_p]
          _ = E_raw (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) :=
              hearc_symm _ (Metric.thickening_mono hρgood_le_inj K_seg
                (hEmodel_maps _ (Metric.closedBall_subset_closedBall (by norm_num) hzp_38)))
      have hΦp_ball40 : sheetS p ∈ Metric.ball (0 : Euc4) 40 := by
        rw [Metric.mem_ball, dist_zero_right]
        have hst : |1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))| ≤ 1 := abs_le.mpr
          ⟨by linarith only [Real.smoothTransition.le_one (1 - (p 0 ^ 2 + p 1 ^ 2))],
           by linarith only [Real.smoothTransition.nonneg (1 - (p 0 ^ 2 + p 1 ^ 2))]⟩
        have hsq : ‖sheetS p‖ ^ 2 = ‖p‖ ^ 2 + (1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [sheetS, Real.norm_eq_abs, sq_abs]; ring
        have hst2 : (1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith only [abs_nonneg (1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))), hst]
        nlinarith only [norm_nonneg (sheetS p), norm_nonneg p, hpn, hsq, hst2]
      change e_Eq (Ψ_q (f_S (T_L p))) = sheetS p
      rw [hfS_p, hΨq_on _ hzp_38, hΦ15_sheet (p 0) (p 1)]
      exact heEq_apply (sheetS p) hΦp_ball40
    have hR_ev : ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) =ᶠ[𝓝 pF] sheetF := by
      have hpF_lt2 : ‖pF‖ < 2 := by
        have hsq : ‖pF‖ ^ 2 = 1 / 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          simp only [pF, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Real.norm_eq_abs, sq_abs]
          rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
        nlinarith only [norm_nonneg pF, hsq]
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hpF_lt2))] with q hq
      have hqn : ‖q‖ < 2 := by rwa [Metric.mem_ball, dist_zero_right] at hq
      have hq0 : |q 0| < 2 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q 0).trans_lt hqn
      have hq1 : |q 1| < 2 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q 1).trans_lt hqn
      have hTR0 : |(T_R q) 0| ≤ 1 + W.r_top / 8 := by
        change |p_q 0 + c + σ * q 0| ≤ 1 + W.r_top / 8
        calc |p_q 0 + c + σ * q 0| ≤ |p_q 0 + c| + |σ * q 0| := abs_add_le _ _
          _ = |p_q 0 + c| + σ * |q 0| := by rw [abs_mul, abs_of_pos hσ_pos]
          _ ≤ |p_q 0 + c| + 2 * σ := by nlinarith only [hσ_pos, hq0]
          _ ≤ 1 + W.r_top / 8 := by linarith only [h40σ_s, hσ_pos, W.hrtop_pos]
      have hTR1 : |(T_R q) 1| ≤ W.r_top / 8 := by
        change |σ * q 1| ≤ W.r_top / 8
        rw [abs_mul, abs_of_pos hσ_pos]
        nlinarith only [h40σ_rtop, hq1, hσ_pos, W.hrtop_pos]
      have hEq_q : Φ_col (parabSheetF (T_R q)) = E_q (sheetF q) := by
        rw [hF_eq_Ψ (T_R q) hTR0 hTR1]
        change W.Ψ_W (parabSheetF (T_R q)) = W.Ψ_W (T_arc4 (E_model (sheetF q)))
        congr 1; ext k; fin_cases k <;> simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          fig15_9Stretch_zero hslen_pos, fig15_9CutZ2_zero (t := 0) (by norm_num), T_arc4, fig15_9ArcMap4D,
          parabGuidingArcDiffeo, parabSheetF, T_R, sheetF]
      have hshF_40 : sheetF q ∈ Metric.ball (0 : Euc4) 40 := by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖sheetF q‖ ^ 2 = ‖q‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [sheetF, Real.norm_eq_abs, sq_abs]
        nlinarith only [norm_nonneg (sheetF q), norm_nonneg q, hqn, hsq]
      change e_Eq (Φ_col (parabSheetF (T_R q))) = sheetF q
      rw [hEq_q]; exact heEq_apply (sheetF q) hshF_40
    have hts_sheet : transverseSign (show 2 + 2 = 4 by norm_num)
        ((e_Eq ∘ (Ψ_q ∘ f_S)) ∘ T_L) ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) pS pF =
        if sgn = 1 then (1 : ℤ) else -1 := by
      have hcongr : transverseDiffMap (show 2 + 2 = 4 by norm_num)
          ((e_Eq ∘ (Ψ_q ∘ f_S)) ∘ T_L) ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) pS pF =
          transverseDiffMap (show 2 + 2 = 4 by norm_num) sheetS sheetF pS pF := by
        ext v; simp [transverseDiffMap, hL_ev.fderiv_eq, hR_ev.fderiv_eq]
      have hEq_ts : transverseSign (show 2 + 2 = 4 by norm_num)
          ((e_Eq ∘ (Ψ_q ∘ f_S)) ∘ T_L) ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) pS pF =
          transverseSign (show 2 + 2 = 4 by norm_num) sheetS sheetF pS pF := by
        unfold transverseSign; rw [hcongr]
      rw [hEq_ts]; exact transverseSign_fig15_9_sheets sgn hsgn
    have h1 := transverseSign_comp_left_eq (f₁ := e_Eq ∘ (Ψ_q ∘ f_S))
      (f₂ := (e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) (T := T_L) (x₁ := pS) (x₂ := pF) hL_diff hTL_diff hdet_TL_ne
    have h2 := transverseSign_comp_right_eq (f₁ := e_Eq ∘ (Ψ_q ∘ f_S))
      (f₂ := e_Eq ∘ (Φ_col ∘ parabSheetF)) (T := T_R) (x₁ := T_L pS) (x₂ := pF) hR_diff (hTR_cd.differentiable (by simp) pF) hdet_TR_pos.ne'
    rw [h1, h2, if_pos hdet_TR_pos, one_mul, hTL_pS, hTR_pF] at hts_sheet
    simp only [hdet_TL_pos_iff] at hts_sheet
    set eps : ℤ := if 0 < LinearMap.det (fderiv ℝ u_inv (WithLp.toLp 2 ![σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap then 1 else -1
    have heps_sq : eps * eps = 1 := by dsimp [eps]; split_ifs <;> norm_num
    have hts_solve : transverseSign (show 2 + 2 = 4 by norm_num) (e_Eq ∘ (Ψ_q ∘ f_S)) (e_Eq ∘ (Φ_col ∘ parabSheetF)) u_s q_s =
        eps * (if sgn = 1 then (1 : ℤ) else -1) := by
      calc transverseSign (show 2 + 2 = 4 by norm_num) (e_Eq ∘ (Ψ_q ∘ f_S)) (e_Eq ∘ (Φ_col ∘ parabSheetF)) u_s q_s
          = (eps * eps) * transverseSign (show 2 + 2 = 4 by norm_num) (e_Eq ∘ (Ψ_q ∘ f_S)) (e_Eq ∘ (Φ_col ∘ parabSheetF)) u_s q_s := by rw [heps_sq, one_mul]
        _ = eps * (eps * transverseSign (show 2 + 2 = 4 by norm_num) (e_Eq ∘ (Ψ_q ∘ f_S)) (e_Eq ∘ (Φ_col ∘ parabSheetF)) u_s q_s) := by ring
        _ = eps * (if sgn = 1 then (1 : ℤ) else -1) := by rw [hts_sheet]
    rw [hts_solve]; dsimp only [eps, u_s, Function.comp_apply]; ring
  have hsign_pos := hsign_sgn 1 (Or.inl rfl)
  have hsign_neg := hsign_sgn (-1) (Or.inr rfl)
  have hvp_arg : WithLp.toLp 2 ![σ * (1 * fingerRoot), (0 : ℝ)] = WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)] := by
    ext i; fin_cases i <;> simp
  have hvn_arg : WithLp.toLp 2 ![σ * (-1 * fingerRoot), (0 : ℝ)] = WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)] := by
    ext i; fin_cases i <;> simp
  dsimp only at hsign_pos hsign_neg
  rw [hu_pos_eq, hq_pos_eq, hvp_arg, if_pos rfl] at hsign_pos
  rw [hu_neg_eq, hq_neg_eq, hvn_arg] at hsign_neg
  have hdet_same : (0 < LinearMap.det (fderiv ℝ u_inv (WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)])).toLinearMap) ↔
      (0 < LinearMap.det (fderiv ℝ u_inv (WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)])).toLinearMap) := by
    refine hdet_const _ ?_ _ ?_
    · rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]‖ ^ 2 = (σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hsq2 : ‖WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]‖ ^ 2 ≤ (40 * σ) ^ 2 := by
        rw [hsq]; exact sq_le_sq' (by nlinarith only [hσ_pos, fingerRoot_pos]) (by nlinarith only [hσ_pos, hfr_lt1])
      have hn : ‖WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]‖ ≤ 40 * σ :=
        by nlinarith only [norm_nonneg (WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)]), hσ_pos, hsq2]
      linarith only [hn, h40σ_str, hρstr_le_rv1, hrv1_le, hrv1_pos]
    · rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]‖ ^ 2 = (σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs, neg_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hsq2 : ‖WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]‖ ^ 2 ≤ (40 * σ) ^ 2 := by
        rw [hsq]; exact sq_le_sq' (by nlinarith only [hσ_pos, fingerRoot_pos]) (by nlinarith only [hσ_pos, hfr_lt1])
      have hn : ‖WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]‖ ≤ 40 * σ :=
        by nlinarith only [norm_nonneg (WithLp.toLp 2 ![-(σ * fingerRoot), (0 : ℝ)]), hσ_pos, hsq2]
      linarith only [hn, h40σ_str, hρstr_le_rv1, hrv1_le, hrv1_pos]
  have hsign_pos_ne : manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos ≠ 0 := by
    rw [hsign_pos]
    have hcs_ne : orient.chartSign e_Eq (Ψ_q (f_S u_pos)) ≠ 0 := by
      rcases orient.chartSign_eq_pm_one e_Eq heEq_max _
        (by rw [heEq_src]; exact Set.image_mono (Metric.closedBall_subset_ball (by norm_num)) hpos_d.2.2.2.2) with h | h <;> simp [h]
    have he_ne : (if 0 < LinearMap.det (fderiv ℝ u_inv (WithLp.toLp 2 ![σ * fingerRoot, (0 : ℝ)])).toLinearMap then (1 : ℤ) else -1) ≠ 0 := by
      split_ifs <;> norm_num
    exact mul_ne_zero (mul_ne_zero hcs_ne he_ne) one_ne_zero
  have hsign_opp : manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos =
      -manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_neg q_neg := by
    rw [hsign_pos, hsign_neg, ← hcs_eq]
    simp only [← hdet_same]
    have hneg1 : ¬ ((-1 : ℝ) = 1) := by norm_num
    rw [if_neg hneg1]; ring
  -- Step 11: Uniqueness of `(u_pos, q_pos)` and `(u_neg, q_neg)` inside `K_supp`!
  have huniq_F : ∀ u ∈ Metric.closedBall u_q r_u, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      Ψ_q (f_S u) = Φ_col (parabSheetF q) → Ψ_q (f_S u) ∈ K_supp →
      (u = u_pos ∧ q = q_pos) ∨ (u = u_neg ∧ q = q_neg) := by
    intro u hu q hq0 hq1 hFeq hInK
    have hfu_in_K : f_S u ∈ K_supp := by
      by_contra hnot
      rw [(hΨq_out (f_S u) hnot).1] at hInK; exact hnot hInK
    rcases hfu_in_K with ⟨z, hz, hfeq⟩
    obtain ⟨hz0, hz2, hu_eq⟩ := hfS_on_Ksupp u hu z hz hfeq.symm
    have hΨ_val : Ψ_q (f_S u) = E_q (Φ15 z) := by
      rw [← hfeq]; exact hΨq_on z (Metric.closedBall_subset_closedBall (by norm_num) hz)
    have hΦz_36 : Φ15 z ∈ Metric.closedBall (0 : Euc4) 36 := by
      by_contra hnot
      have := (hΦ15_supp (Φ15 z) hnot).2; rw [Φ15.symm_apply_apply] at this; exact hnot (this ▸ hz)
    have hq_not_far : parabSheetF q ∈ T_arc4 '' Metric.thickening ρ_inj K_seg :=
      hKsupp_no_Ffar _ (hFeq ▸ hInK) q hq0 hq1 rfl
    rcases hq_not_far with ⟨w, hw_th, hw_eq⟩
    have hF_Eraw : Φ_col (parabSheetF q) = E_raw w := by
      rw [hF_eq_Ψ q hq0 hq1]; change W.Ψ_W (parabSheetF q) = W.Ψ_W (T_arc4 w); rw [hw_eq]
    have hEm_eq_w : E_model (Φ15 z) = w :=
      hρinj_inj (Metric.thickening_mono hρgood_le_inj K_seg
        (hEmodel_maps (Φ15 z) (Metric.closedBall_subset_closedBall (by norm_num) hΦz_36))) hw_th
        (hΨ_val.symm.trans (hFeq.trans hF_Eraw))
    have hw_inv : w = T_arc4Inv (parabSheetF q) := by
      have := congrArg T_arc4Inv hw_eq
      dsimp only [T_arc4Inv, T_arc4] at this
      rw [fig15_9ArcMap4D_left_inv hL_pos c] at this; exact this
    have hw2 : w 2 = 0 := by
      rw [hw_inv]; simp [T_arc4Inv, fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv, parabSheetF]
    have hw3 : w 3 = 0 := by
      rw [hw_inv]; simp [T_arc4Inv, fig15_9ArcMap4DInv, parabSheetF]
    have hΦ3 : (Φ15 z) 3 = 0 := by
      have h := congrArg (fun x : Euc4 => x 3) hEm_eq_w
      simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        WithLp.ofLp_toLp, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, hw3] at h
      exact (mul_eq_zero.mp h).resolve_left hσ_pos.ne'
    have hΦ2 : (Φ15 z) 2 = 0 := by
      have h := congrArg (fun x : Euc4 => x 2) hEm_eq_w
      have hstr0 : fig15_9Stretch s_len ((Φ15 z) 2) = 0 := by
        have hmono : StrictMono (fun t : ℝ => t + fig15_9CutZ2 t * gt₂ (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3])) := by
          refine strictMono_of_deriv_pos fun t => ?_
          have hd : HasDerivAt (fun τ : ℝ => τ + fig15_9CutZ2 τ * gt₂ (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3]))
              (1 + deriv fig15_9CutZ2 t * gt₂ (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3])) t :=
            (hasDerivAt_id t).fun_add (((fig15_9CutZ2_contDiff.differentiable (by simp) t).hasDerivAt).mul_const _)
          rw [hd.deriv]; linarith only [(abs_le.mp (hderiv_small t (WithLp.toLp 2 ![σ * (Φ15 z) 1, σ * (Φ15 z) 3]))).1]
        apply hmono.injective
        dsimp only
        rw [fig15_9CutZ2_zero (t := 0) (by norm_num), zero_mul, add_zero, ← hw2]
        simpa [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D] using h
      exact (fig15_9Stretch_strictMono hslen_pos).injective (hstr0.trans (fig15_9Stretch_zero hslen_pos).symm)
    have hΦz_mem : Φ15 z ∈ ({WithLp.toLp 2 ![(0 : ℝ), fingerRoot, 0, 0], WithLp.toLp 2 ![(0 : ℝ), -fingerRoot, 0, 0]} : Set Euc4) := by
      rw [← hΦ15_inter]; exact ⟨⟨z, ⟨hz0, hz2⟩, rfl⟩, ⟨hΦ2, hΦ3⟩⟩
    have hz_coord1 : z 1 = (Φ15 z) 1 ∧ z 3 = (Φ15 z) 3 := by
      have h := hΦ15_sheet (z 1) (z 3)
      have hz_eq : z = WithLp.toLp 2 ![(0 : ℝ), z 1, 1, z 3] := by ext k; fin_cases k <;> simp [hz0, hz2]
      rw [hz_eq, h]; simp
    have hq_from_Φ : q = WithLp.toLp 2 ![p_q 0 + c + σ * (Φ15 z) 0, σ * (Φ15 z) 1] := by
      have h0 := congrArg (fun x : Euc4 => x 0) hEm_eq_w
      have h1 := congrArg (fun x : Euc4 => x 1) hEm_eq_w
      rw [hw_inv] at h0 h1
      simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        hΦ2, fig15_9Stretch_zero hslen_pos, fig15_9CutZ2_zero (t := 0) (by norm_num), zero_mul, add_zero,
        T_arc4Inv, fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv, parabSheetF, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, sub_self, zero_div, sub_zero, mul_one] at h0 h1
      ext k; fin_cases k
      · change q 0 = p_q 0 + c + σ * (Φ15 z) 0; linarith only [h0]
      · change q 1 = σ * (Φ15 z) 1; linarith only [h1]
    rcases hΦz_mem with hpos_eq | hneg_eq
    · left
      have hz1 : z 1 = fingerRoot := by rw [hz_coord1.1, hpos_eq]; rfl
      have hz3 : z 3 = 0 := by rw [hz_coord1.2, hpos_eq]; rfl
      constructor
      · rw [hu_eq, hz1, hz3, mul_zero]
      · rw [hq_from_Φ, hpos_eq]; ext k; fin_cases k <;> simp [q_pos]
    · right
      have hz1 : z 1 = -fingerRoot := by rw [hz_coord1.1, hneg_eq]; rfl
      have hz3 : z 3 = 0 := by rw [hz_coord1.2, hneg_eq]; rfl
      constructor
      · rw [hu_eq, hz1, hz3, mul_zero, mul_neg]
      · rw [hq_from_Φ, hneg_eq]; ext k; fin_cases k <;> simp [q_neg]
  subst hFq_one
  refine ⟨r_u, F_q, K_supp, u_pos, u_neg, q_pos, q_neg, hru_pos, hru_le, hFq_out, hΨq_sm, hΨq_symm_sm,
    hKsupp_cpt, hKsupp_U, hKsupp_disj_avoid, hKsupp_disj_extra, hKsupp_sub_W,
    hΨq_out, hKsupp_in_half, hdisj_W,
    hpos_d.1, hneg_d.1, hupos_ne,
    by change |p_q 0 + c| < 1; exact hsc_lt1, by change |p_q 0 + c| < 1; exact hsc_lt1,
    by change |σ * fingerRoot| < W.r_top / 16
       rw [abs_mul, abs_of_pos hσ_pos, abs_of_pos fingerRoot_pos]
       nlinarith only [h40σ_rtop, hfr_lt1, hσ_pos],
    by change |-(σ * fingerRoot)| < W.r_top / 16
       rw [abs_neg, abs_mul, abs_of_pos hσ_pos, abs_of_pos fingerRoot_pos]
       nlinarith only [h40σ_rtop, hfr_lt1, hσ_pos],
    hqpos_ne, hpos_d.2.2.2.1, hneg_d.2.2.2.1, hpos_d.2.2.2.2, hneg_d.2.2.2.2,
    hsign_pos_ne, hsign_opp, huniq_F⟩

theorem exists_fig15_9_isotopy_on_whitney_with_slope_4d_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : WhitneyDiscCore_A7 ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D)
    (hpq_nodp : ∀ p ∈ parabLens2D, p ≠ p_q → W.wCore p ≠ W.wCore p_q)
    {f_S : Euc 2 → M} (hfS_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_S) {u_q : Euc 2}
    (hEq : W.wCore p_q = f_S u_q)
    (htr : IsManifoldTransverseAt 4 W.wCore f_S p_q u_q)
    (c : ℝ) (hsc_lt1 : |p_q 0 + c| < 1)
    (hβ_lens : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ parabLens2D)
    (hβ_int : ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
      parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ parabLensInt2D)
    (hβ_nodp : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ parabLens2D,
      p ≠ parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) →
      W.wCore p ≠ W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])))
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hK_disj_arc : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_avoid)
    (hF_disj_arc : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) ≠ Φ_col (parabSheetF q))
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hU_cov_arc : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      W.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) ∈ U_nbhd)
    {r_u0 : ℝ} (hru0 : 0 < r_u0) :
    ∃ (r_u : ℝ) (F_q : GlobalIsotopy M) (K_supp : Set M) (u_pos u_neg q_pos q_neg : Euc 2),
      let Ψ_q := F_q.homeo 1
      0 < r_u ∧ r_u ≤ r_u0 ∧
      (∀ t : unitInterval, ∀ y, y ∉ K_supp → F_q.homeo t y = y ∧ (F_q.homeo t).symm y = y) ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q.symm ∧
      IsCompact K_supp ∧ K_supp ⊆ U_nbhd ∧ Disjoint K_supp K_avoid ∧
      K_supp ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      (∀ y, y ∉ K_supp → Ψ_q y = y ∧ Ψ_q.symm y = y) ∧
      (∀ u ∈ Metric.closedBall u_q r_u, f_S u ∈ K_supp → u ∈ Metric.ball u_q (r_u / 2)) ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ p ∈ parabLens2D, Ψ_q (f_S u) ≠ W.wCore p) ∧
      u_pos ∈ Metric.ball u_q (r_u / 2) ∧ u_neg ∈ Metric.ball u_q (r_u / 2) ∧ u_pos ≠ u_neg ∧
      |q_pos 0| < 1 ∧ |q_neg 0| < 1 ∧ |q_pos 1| < W.r_top / 16 ∧ |q_neg 1| < W.r_top / 16 ∧ q_pos ≠ q_neg ∧
      Ψ_q (f_S u_pos) = Φ_col (parabSheetF q_pos) ∧
      Ψ_q (f_S u_neg) = Φ_col (parabSheetF q_neg) ∧
      Ψ_q (f_S u_pos) ∈ K_supp ∧ Ψ_q (f_S u_neg) ∈ K_supp ∧
      manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos ≠ 0 ∧
      manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos =
        -manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_neg q_neg ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
        Ψ_q (f_S u) = Φ_col (parabSheetF q) → Ψ_q (f_S u) ∈ K_supp →
        (u = u_pos ∧ q = q_pos) ∨ (u = u_neg ∧ q = q_neg)) := by
  obtain ⟨r_u, F_q, K_supp, u_pos, u_neg, q_pos, q_neg, h1, h2, h3, h4, h5, h6, h7, h8, _, hrest⟩ :=
    exists_fig15_9_isotopy_on_whitney_with_slope_extra_4d_A7 W hρc0 hρc1 hΦ_inj orient hpq hpq_nodp
      hfS_sm hEq htr c hsc_lt1 hβ_lens hβ_int hβ_nodp hK_cl hK_disj_arc hF_disj_arc hU_open hU_cov_arc hru0
      (fun _ => ∅) (fun _ _ => isClosed_empty) (fun _ _ _ _ => Set.notMem_empty _)
  exact ⟨r_u, F_q, K_supp, u_pos, u_neg, q_pos, q_neg, h1, h2, h3, h4, h5, h6, h7, h8, hrest⟩

#print axioms exists_disjoint_guiding_slopes_in_parabLens_A7
#print axioms exists_fig15_9_isotopy_on_whitney_with_slope_extra_4d_A7
#print axioms exists_fig15_9_isotopy_on_whitney_with_slope_4d_A7

end Poincare4DModern.Outer
