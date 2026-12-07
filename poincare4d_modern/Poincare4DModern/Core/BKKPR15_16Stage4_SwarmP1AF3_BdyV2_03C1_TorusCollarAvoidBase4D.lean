import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_03A_SeamRadialStrip4D

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace Classical
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop

namespace Poincare4DModern.Core

section TorusCollarAvoidBase

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 2400000 in
/-- **Reusable Global Punctured-Torus Normal-Collar Clearance (`bdyV2_torus_collar_avoids_base`)**:
Given `F` (retained base on `K_ret = A_ret × D²`) and `G` (punctured torus on `modelPuncturedTorus4D`)
gluing along `u_c + δ_c • α` ↔ `torusPuncturedBdry`, produces a UNIFORM `ε₀ > 0` such that for ALL
`0 < s ≤ ε₀`, ALL `(θ, φ) ∈ torusPunctured2D`, and ALL `w ∈ BoundaryS1`,
`torusThickMap θ.1 φ.1 ((1 + s) • w.1) ∈ UG` AND
`G (torusThickMap θ.1 φ.1 ((1 + s) • w.1)) ∉ F '' K_ret ∪ G '' modelPuncturedTorus4D`!
Reusable identically for BOTH Stage 1 AND Stage 2! -/
theorem bdyV2_torus_collar_avoids_base
    {F G : Euc4 → M} {UF UG : Set Euc4}
    (hUF_open : IsOpen UF) (hUG_open : IsOpen UG)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {A_ret : Set (Euc 2)} (hAret_cpt : IsCompact A_ret)
    (hF_dom : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ UF)
    (hF_inj : Set.InjOn F (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)))
    (hG_dom : modelPuncturedTorus4D ⊆ UG)
    (hG_inj : Set.InjOn G modelPuncturedTorus4D)
    {u_c : Euc 2} {δ_c : ℝ} (hδc0 : 0 < δ_c)
    {seamParam : BoundaryS1 ≃ₜ torusPuncturedBdry}
    (hglue : ∀ (α : BoundaryS1) (v : ClosedD2),
      u_c + δ_c • α.1 ∈ A_ret ∧
      F (euc2ProdToEuc4 (u_c + δ_c • α.1, v.1)) =
        G (torusThickMap (seamParam α).1.1.1 (seamParam α).1.2.1 v.1))
    (hAret_ge : ∀ u ∈ A_ret, δ_c ≤ ‖u - u_c‖)
    (hAret_local : ∀ α : BoundaryS1, ∃ r_loc > 0,
      ∀ u : Euc 2, dist u (u_c + δ_c • α.1) < r_loc → δ_c ≤ ‖u - u_c‖ → u ∈ A_ret)
    (hinter : ∀ (θ φ : BoundaryS1) (v : ClosedD2),
      (θ, φ) ∈ torusPunctured2D → (θ, φ) ∉ torusPuncturedBdry →
      G (torusThickMap θ.1 φ.1 v.1) ∉ F '' (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ s : ℝ, 0 < s → s ≤ ε₀ →
        ∀ (θ φ : BoundaryS1), (θ, φ) ∈ torusPunctured2D → ∀ w : BoundaryS1,
          torusThickMap θ.1 φ.1 ((1 + s) • w.1) ∈ UG ∧
          G (torusThickMap θ.1 φ.1 ((1 + s) • w.1)) ∉
            F '' (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) ∪ G '' modelPuncturedTorus4D := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hMod_cpt : IsCompact modelPuncturedTorus4D := by
    have hP_cl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hP_cl.isCompact.prod isCompact_univ).image
      (s32c_torusThickMap_continuous.comp
        ((((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_F, hrF0, hrF_sub, hrF_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUF_open hKret_cpt hF_dom hF_cd hF_bij hF_inj
  obtain ⟨r_G, hrG0, hrG_sub, hrG_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUG_open hMod_cpt hG_dom hG_cd hG_bij hG_inj
  let V_F : Set Euc4 := Metric.thickening r_F K_ret
  let V_G : Set Euc4 := Metric.thickening r_G modelPuncturedTorus4D
  -- Helper: elementary `arcsin` radial projection from any `(θ, φ) ∈ torusPunctured2D` with `q ≤ 1/4` onto `torusPuncturedBdry`!
  have hproj_seam : ∀ (θ φ : BoundaryS1), (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ 1 / 4 →
      ∃ (θ_p φ_p : BoundaryS1) (t : ℝ),
        (θ_p, φ_p) ∈ torusPuncturedBdry ∧ 0 ≤ t ∧ t ≤ 1 ∧
        (1 / 16 : ℝ) * t ≤ (‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2) - 1 / 16 ∧
        ‖θ.1 - θ_p.1‖ ≤ t ∧ ‖φ.1 - φ_p.1‖ ≤ t := by
    intro θ φ hmem hq_le
    have hθ_sq : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq θ.1; rw [norm_eq_one_of_boundaryS1 θ, one_pow, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hφ_sq : φ.1 0 ^ 2 + φ.1 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq φ.1; rw [norm_eq_one_of_boundaryS1 φ, one_pow, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hθ_d : ‖θ.1 - torusBaseE0‖ ^ 2 = 2 - 2 * θ.1 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
        Real.norm_eq_abs, sq_abs]; nlinarith
    have hφ_d : ‖φ.1 - torusBaseE0‖ ^ 2 = 2 - 2 * φ.1 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
        Real.norm_eq_abs, sq_abs]; nlinarith
    have hθ0_ge : 7 / 8 ≤ θ.1 0 := by nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
    have hφ0_ge : 7 / 8 ≤ φ.1 0 := by nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]
    have hθ1_bd : |θ.1 1| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have hφ1_bd : |φ.1 1| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> nlinarith
    let α : ℝ := Real.arcsin (θ.1 1)
    let β : ℝ := Real.arcsin (φ.1 1)
    have hα_bd : |α| ≤ 1 := by
      have h1 : |Real.arcsin (θ.1 1)| ≤ Real.pi / 6 := by
        have hlo : -(1 / 2 : ℝ) ≤ θ.1 1 := (abs_le.mp hθ1_bd).1
        have hhi : θ.1 1 ≤ 1 / 2 := (abs_le.mp hθ1_bd).2
        rw [abs_le]
        have hsin6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
          rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
        constructor
        · have := Real.arcsin_le_arcsin hlo
          rw [Real.arcsin_neg, hsin6] at this; exact this
        · exact (Real.arcsin_le_arcsin hhi).trans hsin6.le
      exact h1.trans (by linarith [Real.pi_lt_four])
    have hβ_bd : |β| ≤ 1 := by
      have h1 : |Real.arcsin (φ.1 1)| ≤ Real.pi / 6 := by
        have hlo : -(1 / 2 : ℝ) ≤ φ.1 1 := (abs_le.mp hφ1_bd).1
        have hhi : φ.1 1 ≤ 1 / 2 := (abs_le.mp hφ1_bd).2
        rw [abs_le]
        have hsin6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
          rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
        constructor
        · have := Real.arcsin_le_arcsin hlo
          rw [Real.arcsin_neg, hsin6] at this; exact this
        · exact (Real.arcsin_le_arcsin hhi).trans hsin6.le
      exact h1.trans (by linarith [Real.pi_lt_four])
    have huc_α : r2bUnitCircle α = θ := by
      apply Subtype.ext; ext i; fin_cases i
      · change Real.cos α * 1 - Real.sin α * 0 = θ.1 0
        rw [mul_one, mul_zero, sub_zero, Real.cos_arcsin]
        have : 1 - θ.1 1 ^ 2 = θ.1 0 ^ 2 := by linarith
        rw [this, Real.sqrt_sq (by linarith)]
      · change Real.sin α * 1 + Real.cos α * 0 = θ.1 1
        rw [mul_one, mul_zero, add_zero, Real.sin_arcsin (by linarith [(abs_le.mp hθ1_bd).1]) (by linarith [(abs_le.mp hθ1_bd).2])]
    have huc_β : r2bUnitCircle β = φ := by
      apply Subtype.ext; ext i; fin_cases i
      · change Real.cos β * 1 - Real.sin β * 0 = φ.1 0
        rw [mul_one, mul_zero, sub_zero, Real.cos_arcsin]
        have : 1 - φ.1 1 ^ 2 = φ.1 0 ^ 2 := by linarith
        rw [this, Real.sqrt_sq (by linarith)]
      · change Real.sin β * 1 + Real.cos β * 0 = φ.1 1
        rw [mul_one, mul_zero, add_zero, Real.sin_arcsin (by linarith [(abs_le.mp hφ1_bd).1]) (by linarith [(abs_le.mp hφ1_bd).2])]
    have huc_dist : ∀ t : ℝ, ‖(r2bUnitCircle t : Euc 2) - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos t := fun t => by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [r2bUnitCircle, torusBaseE0, Real.norm_eq_abs]
      linear_combination Real.cos_sq_add_sin_sq t
    let g : ℝ → ℝ := fun lam => (2 - 2 * Real.cos (lam * α)) + (2 - 2 * Real.cos (lam * β))
    have hg_c : Continuous g := by fun_prop
    have hg0 : g 0 = 0 := by simp [g]
    have hg1 : g 1 = ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
      have h1 := huc_dist α
      have h2 := huc_dist β
      rw [huc_α] at h1; rw [huc_β] at h2
      dsimp only [g]; rw [one_mul, one_mul, ← h1, ← h2]
    have hmem_ivt : (1 / 16 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨by rw [hg0]; norm_num, by rw [hg1]; exact hmem⟩
    obtain ⟨lam₀, ⟨hlam0, hlam1⟩, hglam0⟩ := intermediate_value_Icc zero_le_one hg_c.continuousOn hmem_ivt
    let θ_p : BoundaryS1 := r2bUnitCircle (lam₀ * α)
    let φ_p : BoundaryS1 := r2bUnitCircle (lam₀ * β)
    have hp_seam : (θ_p, φ_p) ∈ torusPuncturedBdry := by
      change ‖(r2bUnitCircle (lam₀ * α) : Euc 2) - torusBaseE0‖ ^ 2 +
        ‖(r2bUnitCircle (lam₀ * β) : Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16
      rw [huc_dist, huc_dist]; exact hglam0
    -- Auxiliary inequalities on `|x| ≤ 1`: `1 - cos x ≤ x²/2` and `x * sin x ≥ x²/2`:
    have hcos_ub : ∀ x : ℝ, 1 - Real.cos x ≤ x ^ 2 / 2 := fun x => by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := x); linarith
    have hsin_lb : ∀ x : ℝ, |x| ≤ 1 → x ^ 2 / 2 ≤ x * Real.sin x := fun x hx => by
      have hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y / 2 ≤ Real.sin y := fun y hy0 hy1 => by
        by_cases h0 : y = 0
        · subst h0; simp
        · have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm h0)
          obtain ⟨c, ⟨hc0, hcy⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => Real.sin u - u / 2)
            (fun u => Real.cos u - 1 / 2) hypos
            (by fun_prop) (fun u _ => (Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).div_const 2))
          have hcos_gt : 1 / 2 ≤ Real.cos c := by
            have h1 := Real.one_sub_sq_div_two_le_cos (x := c)
            have hc1 : c ≤ 1 := hcy.le.trans hy1
            nlinarith
          simp only [Real.sin_zero, zero_div, sub_zero] at hslope
          have : 0 ≤ (Real.sin y - y / 2) / y := hslope ▸ sub_nonneg.mpr hcos_gt
          have := mul_nonneg this hy0
          rw [div_mul_cancel₀ _ hypos.ne'] at this; linarith
      rcases le_total 0 x with hx0 | hx0
      · have h1 := hnonneg x hx0 (by rwa [abs_of_nonneg hx0] at hx); nlinarith
      · have h1 := hnonneg (-x) (by linarith) (by rwa [abs_of_nonpos hx0] at hx)
        rw [Real.sin_neg] at h1; nlinarith
    have hlam_sq : 1 / 16 ≤ lam₀ * (α ^ 2 + β ^ 2) := by
      have h1 := hcos_ub (lam₀ * α)
      have h2 := hcos_ub (lam₀ * β)
      have h3 : (lam₀ * α) ^ 2 + (lam₀ * β) ^ 2 ≥ 1 / 16 := by dsimp only [g] at hglam0; linarith
      have : (lam₀ * α) ^ 2 + (lam₀ * β) ^ 2 = lam₀ ^ 2 * (α ^ 2 + β ^ 2) := by ring
      rw [this] at h3
      have hlam_sq_le : lam₀ ^ 2 ≤ lam₀ := by nlinarith
      exact h3.trans (mul_le_mul_of_nonneg_right hlam_sq_le (add_nonneg (sq_nonneg α) (sq_nonneg β)))
    have hg_lb : (1 / 16 : ℝ) * (1 - lam₀) ≤ g 1 - g lam₀ := by
      by_cases heq : lam₀ = 1
      · subst heq; simp
      · have hlt : lam₀ < 1 := lt_of_le_of_ne hlam1 heq
        obtain ⟨c, ⟨hc0, hc1⟩, hslope⟩ := exists_hasDerivAt_eq_slope g
          (fun lam => 2 * α * Real.sin (lam * α) + 2 * β * Real.sin (lam * β)) hlt hg_c.continuousOn
          (fun lam _ => by
            have h1 := (hasDerivAt_const lam (2 : ℝ)).sub
              (((Real.hasDerivAt_cos (lam * α)).comp lam ((hasDerivAt_id lam).mul_const α)).const_mul 2)
            have h2 := (hasDerivAt_const lam (2 : ℝ)).sub
              (((Real.hasDerivAt_cos (lam * β)).comp lam ((hasDerivAt_id lam).mul_const β)).const_mul 2)
            convert h1.add h2 using 1; ring)
        have hcα : |c * α| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (hlam0.trans hc0.le)]
          exact (mul_le_of_le_one_left (abs_nonneg α) hc1.le).trans hα_bd
        have hcβ : |c * β| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (hlam0.trans hc0.le)]
          exact (mul_le_of_le_one_left (abs_nonneg β) hc1.le).trans hβ_bd
        have hsα := hsin_lb (c * α) hcα
        have hsβ := hsin_lb (c * β) hcβ
        have hderiv_ge : 1 / 16 ≤ 2 * α * Real.sin (c * α) + 2 * β * Real.sin (c * β) := by
          have hcpos : 0 < c := lt_of_le_of_lt hlam0 hc0
          have hmul : c * (2 * α * Real.sin (c * α) + 2 * β * Real.sin (c * β)) ≥ c ^ 2 * (α ^ 2 + β ^ 2) := by
            have : c * (2 * α * Real.sin (c * α) + 2 * β * Real.sin (c * β)) =
                2 * ((c * α) * Real.sin (c * α)) + 2 * ((c * β) * Real.sin (c * β)) := by ring
            rw [this]; nlinarith
          have hdiv : c * (α ^ 2 + β ^ 2) ≤ 2 * α * Real.sin (c * α) + 2 * β * Real.sin (c * β) := by
            nlinarith [sq_nonneg α, sq_nonneg β]
          have : lam₀ * (α ^ 2 + β ^ 2) ≤ c * (α ^ 2 + β ^ 2) :=
            mul_le_mul_of_nonneg_right hc0.le (by positivity)
          linarith
        have hval : g 1 - g lam₀ = (2 * α * Real.sin (c * α) + 2 * β * Real.sin (c * β)) * (1 - lam₀) := by
          rw [← hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        rw [hval]; exact mul_le_mul_of_nonneg_right hderiv_ge (by linarith)
    -- `r2bUnitCircle` is 1-Lipschitz (`‖(cos u, sin u) - (cos v, sin v)‖ ≤ |u - v|`):
    have huc_lip : ∀ u v : ℝ, ‖(r2bUnitCircle u : Euc 2) - (r2bUnitCircle v : Euc 2)‖ ≤ |u - v| := fun u v => by
      have hsq : ‖(r2bUnitCircle u : Euc 2) - (r2bUnitCircle v : Euc 2)‖ ^ 2 = 2 - 2 * Real.cos (u - v) := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, r2bUnitCircle, rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_one, mul_zero, sub_zero, add_zero, Real.norm_eq_abs, sq_abs]
        rw [Real.cos_sub]
        nlinarith [Real.cos_sq_add_sin_sq u, Real.cos_sq_add_sin_sq v]
      have h1 := hcos_ub (u - v)
      have h2 : ‖(r2bUnitCircle u : Euc 2) - (r2bUnitCircle v : Euc 2)‖ ^ 2 ≤ |u - v| ^ 2 := by
        rw [hsq, sq_abs]; linarith
      nlinarith [norm_nonneg ((r2bUnitCircle u : Euc 2) - (r2bUnitCircle v : Euc 2)), abs_nonneg (u - v)]
    refine ⟨θ_p, φ_p, 1 - lam₀, hp_seam, by linarith, by linarith, ?_, ?_, ?_⟩
    · rw [← hg1, ← hglam0]; exact hg_lb
    · rw [← huc_α]
      refine (huc_lip α (lam₀ * α)).trans ?_
      rw [show α - lam₀ * α = (1 - lam₀) * α by ring, abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) hα_bd
    · rw [← huc_β]
      refine (huc_lip β (lam₀ * β)).trans ?_
      rw [show β - lam₀ * β = (1 - lam₀) * β by ring, abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) hβ_bd
  -- Piece 1: local neighborhood around every seam point `((θ_s, φ_s), w₀) ∈ torusPuncturedBdry × BoundaryS1`:
  have hloc_seam : ∀ (p₀ : (BoundaryS1 × BoundaryS1) × BoundaryS1), p₀.1 ∈ torusPuncturedBdry →
      ∃ (r_p ε_p : ℝ), 0 < r_p ∧ 0 < ε_p ∧
        ∀ (p : (BoundaryS1 × BoundaryS1) × BoundaryS1), dist p p₀ < r_p → p.1 ∈ torusPunctured2D →
          ∀ s : ℝ, 0 < s → s ≤ ε_p →
            torusThickMap p.1.1.1 p.1.2.1 ((1 + s) • p.2.1) ∈ V_G ∧
            G (torusThickMap p.1.1.1 p.1.2.1 ((1 + s) • p.2.1)) ∉ F '' K_ret := by
    intro ⟨⟨θ_s, φ_s⟩, w₀⟩ hseam
    let α₀ : BoundaryS1 := seamParam.symm ⟨(θ_s, φ_s), hseam⟩
    have hsp0 : seamParam α₀ = ⟨(θ_s, φ_s), hseam⟩ := seamParam.apply_symm_apply _
    let e_rad : Euc 2 := α₀.1
    let e_tan : Euc 2 := rotAngle2D (Real.pi / 2) e_rad
    let u_s : Euc 2 := u_c + δ_c • e_rad
    let zF₀ : Euc4 := euc2ProdToEuc4 (u_s, w₀.1)
    let zG₀ : Euc4 := torusThickMap θ_s.1 φ_s.1 w₀.1
    have hgl₀ : u_s ∈ A_ret ∧ F zF₀ = G zG₀ := by
      have h := hglue α₀ (boundaryS1ToD2 w₀)
      rw [hsp0] at h; exact h
    have hzF₀_K : zF₀ ∈ K_ret := ⟨(u_s, w₀.1), ⟨hgl₀.1, sphere_subset_closedBall w₀.2⟩, rfl⟩
    have hzF₀_UF : zF₀ ∈ UF := hF_dom hzF₀_K
    have hzG₀_M : zG₀ ∈ modelPuncturedTorus4D := ⟨((θ_s, φ_s), boundaryS1ToD2 w₀), ⟨le_of_eq hseam.symm, trivial⟩, rfl⟩
    have hzG₀_UG : zG₀ ∈ UG := hG_dom hzG₀_M
    have hw₀0 : -4 < w₀.1 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₀.1 (0 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w₀).le
      linarith [(abs_le.mp this).1]
    have hw₀1 : -4 < w₀.1 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₀.1 (1 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w₀).le
      linarith [(abs_le.mp this).1]
    have hzG₀_dom : zG₀ ∈ r2bTorusUnpackDom := (r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1).1
    let e := chartAt Euc4 (G zG₀)
    have hG0_src : G zG₀ ∈ e.source := mem_chart_source Euc4 (G zG₀)
    have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
    have hfG_cd : ContDiffAt ℝ ∞ (e ∘ G) zG₀ := contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds hG0_src)).comp zG₀ (hG_cd.contMDiffAt (hUG_open.mem_nhds hzG₀_UG)))
    have hfF_cd : ContDiffAt ℝ ∞ (e ∘ F) zF₀ := contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds (hgl₀.2.symm ▸ hG0_src))).comp zF₀ (hF_cd.contMDiffAt (hUF_open.mem_nhds hzF₀_UF)))
    let LG : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ G) zG₀).toLinearMap (hG_bij zG₀ hzG₀_UG)).toContinuousLinearEquiv
    let LF : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F) zF₀).toLinearMap (by simpa [e, hgl₀.2] using hF_bij zF₀ hzF₀_UF)).toContinuousLinearEquiv
    have hLG_st : HasStrictFDerivAt (e ∘ G) (LG : Euc4 →L[ℝ] Euc4) zG₀ := by
      have : (LG : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ G) zG₀ := by ext v; rfl
      rw [this]; exact hfG_cd.hasStrictFDerivAt (by simp)
    have hLF_st : HasStrictFDerivAt (e ∘ F) (LF : Euc4 →L[ℝ] Euc4) zF₀ := by
      have : (LF : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F) zF₀ := by ext v; rfl
      rw [this]; exact hfF_cd.hasStrictFDerivAt (by simp)
    let phG := hfG_cd.toOpenPartialHomeomorph (e ∘ G) hLG_st.hasFDerivAt (by simp)
    let phF := hfF_cd.toOpenPartialHomeomorph (e ∘ F) hLF_st.hasFDerivAt (by simp)
    have hzG₀_ph : zG₀ ∈ phG.source := hfG_cd.mem_toOpenPartialHomeomorph_source hLG_st.hasFDerivAt (by simp)
    have hzF₀_ph : zF₀ ∈ phF.source := hfF_cd.mem_toOpenPartialHomeomorph_source hLF_st.hasFDerivAt (by simp)
    let Φ : Euc4 → Euc4 := fun z => phG.symm (e (F z))
    let Ψ : Euc4 → Euc4 := fun z => phF.symm (e (G z))
    have hΦ_cd : ContDiffAt ℝ ∞ Φ zF₀ :=
      ((by rw [hgl₀.2]; exact hfG_cd.to_localInverse hLG_st.hasFDerivAt (by simp) :
        ContDiffAt ℝ ∞ phG.symm (e (F zF₀)))).comp zF₀ hfF_cd
    have hΨ_cd : ContDiffAt ℝ ∞ Ψ zG₀ :=
      ((by rw [← hgl₀.2]; exact hfF_cd.to_localInverse hLF_st.hasFDerivAt (by simp) :
        ContDiffAt ℝ ∞ phF.symm (e (G zG₀)))).comp zG₀ hfG_cd
    have hΦ0 : Φ zF₀ = zG₀ := by dsimp only [Φ]; rw [hgl₀.2]; exact phG.left_inv hzG₀_ph
    have hΨ0 : Ψ zG₀ = zF₀ := by dsimp only [Ψ]; rw [← hgl₀.2]; exact phF.left_inv hzF₀_ph
    have hΦ_bij : Function.Bijective (fderiv ℝ Φ zF₀) := by
      have hfd_F : Function.Bijective (fderiv ℝ (e ∘ F) zF₀) := by simpa [e, hgl₀.2] using hF_bij zF₀ hzF₀_UF
      have hev : ((e ∘ G) ∘ Φ) =ᶠ[𝓝 zF₀] (e ∘ F) := by
        filter_upwards [hfF_cd.continuousAt.preimage_mem_nhds
          (phG.open_target.mem_nhds (by change e (F zF₀) ∈ phG.target; rw [hgl₀.2]; exact phG.map_source hzG₀_ph))] with z hz
        exact phG.right_inv hz
      have hcomp : (LG : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ Φ zF₀) = fderiv ℝ (e ∘ F) zF₀ := by
        rw [← hev.fderiv_eq]
        exact (((hΦ0.symm ▸ hLG_st.hasFDerivAt).comp zF₀ (hΦ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv).symm
      have hEq : fderiv ℝ Φ zF₀ = (LG.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ F) zF₀) := by
        apply ContinuousLinearMap.ext; intro v
        simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => LG.symm (L v)) hcomp
      rw [hEq]; exact LG.symm.bijective.comp hfd_F
    have hΦ_ev : ∀ᶠ z in 𝓝 zF₀, z ∈ UF ∧ Φ z ∈ V_G ∧ G (Φ z) = F z := by
      have h1 : ∀ᶠ z in 𝓝 zF₀, z ∈ UF := hUF_open.mem_nhds hzF₀_UF
      have h2 : ∀ᶠ z in 𝓝 zF₀, F z ∈ e.source :=
        (hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds hzF₀_UF)).preimage_mem_nhds
          (e.open_source.mem_nhds (hgl₀.2.symm ▸ hG0_src))
      have h3 : ∀ᶠ z in 𝓝 zF₀, e (F z) ∈ phG.target :=
        hfF_cd.continuousAt.preimage_mem_nhds (phG.open_target.mem_nhds (by change e (F zF₀) ∈ phG.target; rw [hgl₀.2]; exact phG.map_source hzG₀_ph))
      have h4 : ∀ᶠ z in 𝓝 zF₀, Φ z ∈ V_G :=
        hΦ_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds
          (hΦ0.symm ▸ Metric.self_subset_thickening hrG0 _ hzG₀_M))
      have h5 : ∀ᶠ z in 𝓝 zF₀, G (Φ z) ∈ e.source :=
        ((hG_cd.continuousOn.continuousAt (hUG_open.mem_nhds (hΦ0.symm ▸ hzG₀_UG))).comp hΦ_cd.continuousAt).preimage_mem_nhds
          (e.open_source.mem_nhds (by change G (Φ zF₀) ∈ e.source; rw [hΦ0]; exact hG0_src))
      filter_upwards [h1, h2, h3, h4, h5] with z h1z h2z h3z h4z h5z
      exact ⟨h1z, h4z, e.injOn h5z h2z (phG.right_inv h3z)⟩
    have hΨ_ev : ∀ᶠ z in 𝓝 zG₀, z ∈ V_G ∧ z ∈ r2bTorusUnpackDom ∧ Ψ z ∈ V_F ∧ F (Ψ z) = G z ∧ Φ (Ψ z) = z := by
      have h1 : ∀ᶠ z in 𝓝 zG₀, z ∈ V_G := Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hrG0 _ hzG₀_M)
      have h2 : ∀ᶠ z in 𝓝 zG₀, z ∈ r2bTorusUnpackDom := r2bTorusUnpackDom_isOpen.mem_nhds hzG₀_dom
      have h3 : ∀ᶠ z in 𝓝 zG₀, Ψ z ∈ V_F :=
        hΨ_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds
          (hΨ0.symm ▸ Metric.self_subset_thickening hrF0 _ hzF₀_K))
      have h4 : ∀ᶠ z in 𝓝 zG₀, G z ∈ e.source :=
        (hG_cd.continuousOn.continuousAt (hUG_open.mem_nhds hzG₀_UG)).preimage_mem_nhds (e.open_source.mem_nhds hG0_src)
      have h5 : ∀ᶠ z in 𝓝 zG₀, e (G z) ∈ phF.target :=
        hfG_cd.continuousAt.preimage_mem_nhds (phF.open_target.mem_nhds (by change e (G zG₀) ∈ phF.target; rw [← hgl₀.2]; exact phF.map_source hzF₀_ph))
      have h6 : ∀ᶠ z in 𝓝 zG₀, F (Ψ z) ∈ e.source :=
        ((hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds (hΨ0.symm ▸ hzF₀_UF))).comp hΨ_cd.continuousAt).preimage_mem_nhds
          (e.open_source.mem_nhds (by change F (Ψ zG₀) ∈ e.source; rw [hΨ0, hgl₀.2]; exact hG0_src))
      have h7 : ∀ᶠ z in 𝓝 zG₀, Φ (Ψ z) ∈ V_G ∧ G (Φ (Ψ z)) = F (Ψ z) :=
        hΨ_cd.continuousAt.preimage_mem_nhds (hΨ0.symm ▸ hΦ_ev.mono fun _ h => ⟨h.2.1, h.2.2⟩)
      filter_upwards [h1, h2, h3, h4, h5, h6, h7] with z h1z h2z h3z h4z h5z h6z h7z
      have hFG : F (Ψ z) = G z := e.injOn h6z h4z (phF.right_inv h5z)
      exact ⟨h1z, h2z, h3z, hFG, hrG_inj h7z.1 h1z (h7z.2.trans hFG)⟩
    have hQ_cdG : ContDiffAt ℝ ∞ r2bTorusQ zG₀ := by
      have hth_cd : ContDiffAt ℝ ∞ r2bTorusUnpackTheta zG₀ := by
        unfold r2bTorusUnpackTheta
        exact ((euc4FstCLM.contDiff.contDiffAt.norm ℝ hzG₀_dom.1).inv (norm_ne_zero_iff.mpr hzG₀_dom.1)).smul
          euc4FstCLM.contDiff.contDiffAt
      have hph_cd : ContDiffAt ℝ ∞ r2bTorusUnpackPhi zG₀ := by
        unfold r2bTorusUnpackPhi
        exact ((euc4SndCLM.contDiff.contDiffAt.norm ℝ hzG₀_dom.2).inv (norm_ne_zero_iff.mpr hzG₀_dom.2)).smul
          euc4SndCLM.contDiff.contDiffAt
      exact ((contDiff_norm_sq ℝ).contDiffAt.comp _ (hth_cd.sub contDiffAt_const)).add
        ((contDiff_norm_sq ℝ).contDiffAt.comp _ (hph_cd.sub contDiffAt_const))
    let qF : Euc4 → ℝ := r2bTorusQ ∘ Φ
    let dF0 : Euc4 → ℝ := fun z => ‖euc4FstCLM z - u_c‖ ^ 2
    let dF : Euc4 → ℝ := dF0 ∘ Ψ
    let nF : Euc4 → ℝ := fun z => ‖euc4SndCLM (Ψ z)‖ ^ 2
    have hqF_cd : ContDiffAt ℝ ∞ qF zF₀ := (hΦ0.symm ▸ hQ_cdG).comp zF₀ hΦ_cd
    have hdF0_cd : ContDiffAt ℝ ∞ dF0 zF₀ :=
      (contDiff_norm_sq ℝ).contDiffAt.comp _ (euc4FstCLM.contDiff.contDiffAt.sub contDiffAt_const)
    have hdF_cd : ContDiffAt ℝ ∞ dF zG₀ := (hΨ0.symm ▸ hdF0_cd).comp zG₀ hΨ_cd
    have hnF_cd : ContDiffAt ℝ ∞ nF zG₀ :=
      (contDiff_norm_sq ℝ).contDiffAt.comp zG₀ (euc4SndCLM.contDiff.contDiffAt.comp zG₀ hΨ_cd)
    -- Show `fderiv ℝ dF zG₀ = (-a') • fderiv ℝ r2bTorusQ zG₀` with `a' > 0`!
    have hΦ_seam : ∀ᶠ z in 𝓝 zF₀, ∀ (α : BoundaryS1) (v : ClosedD2),
        z = euc2ProdToEuc4 (u_c + δ_c • α.1, v.1) →
        Φ z = torusThickMap (seamParam α).1.1.1 (seamParam α).1.2.1 v.1 := by
      filter_upwards [hΦ_ev] with z hz α v hEq
      have hFG : G (Φ z) = G (torusThickMap (seamParam α).1.1.1 (seamParam α).1.2.1 v.1) :=
        hz.2.2.trans (hEq ▸ (hglue α v).2)
      have hM : torusThickMap (seamParam α).1.1.1 (seamParam α).1.2.1 v.1 ∈ modelPuncturedTorus4D :=
        ⟨((seamParam α).1, v), ⟨le_of_eq (seamParam α).2.symm, trivial⟩, rfl⟩
      exact hrG_inj hz.2.1 (Metric.self_subset_thickening hrG0 _ hM) hFG
    let w_perp : Euc 2 := rotAngle2D (Real.pi / 2) w₀.1
    have hdqF_w0 : fderiv ℝ qF zF₀ (euc2ProdToEuc4 (0, w₀.1)) = 0 := by
      let γ : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u_s, (1 - r) • w₀.1)
      have hγ0 : γ 0 = zF₀ := by simp [γ, zF₀]
      have hγ_hd : HasDerivAt γ (-euc2ProdToEuc4 (0, w₀.1)) 0 := by
        have h1 : HasDerivAt (fun r : ℝ => (u_s, (1 - r) • w₀.1)) (0, -w₀.1) 0 :=
          (hasDerivAt_const (0 : ℝ) u_s).prodMk
            (((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).smul_const w₀.1 |>.congr_deriv (by simp))
        have h2 : HasDerivAt γ (euc2ProdToEuc4 (0, -w₀.1)) 0 :=
          euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
        exact h2.congr_deriv (by ext i; fin_cases i <;> simp [euc2ProdToEuc4])
      have hev : (qF ∘ γ) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (1 / 16 : ℝ) := by
        have htend : Filter.Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 zF₀) :=
          hγ0 ▸ (hγ_hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        have hm := htend.eventually hΦ_seam
        filter_upwards [hm, Ioo_mem_nhdsGT zero_lt_one] with r hr ⟨hr0, hr1⟩
        have hvn : ‖(1 - r) • w₀.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; linarith
        let vc : ClosedD2 := ⟨(1 - r) • w₀.1, mem_closedBall_zero_iff.mpr hvn⟩
        have hΦr := hr α₀ vc rfl; rw [hsp0] at hΦr
        have hv0 : -4 < vc.1 0 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (0 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
        have hv1 : -4 < vc.1 1 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (1 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
        obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hv0 hv1
        change r2bTorusQ (Φ (γ r)) = 1 / 16; rw [hΦr]; simp only [r2bTorusQ, hθ, hφ]; exact hseam
      have hqFf : HasFDerivAt qF (fderiv ℝ qF zF₀) (γ 0) := by rw [hγ0]; exact (hqF_cd.differentiableAt (by simp)).hasFDerivAt
      have hd1 : HasDerivWithinAt (qF ∘ γ) (fderiv ℝ qF zF₀ (-euc2ProdToEuc4 (0, w₀.1))) (Set.Ioi 0) 0 :=
        (hqFf.comp_hasDerivAt 0 hγ_hd).hasDerivWithinAt
      have hd2 := (hasDerivWithinAt_const 0 (Set.Ioi 0) (1 / 16 : ℝ)).congr_of_eventuallyEq hev (by
        change r2bTorusQ (Φ (γ 0)) = 1 / 16; rw [hγ0, hΦ0]
        obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1
        dsimp only [zG₀]; simp only [r2bTorusQ, hθ, hφ]; exact hseam)
      have heq := (hd1.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans (hd2.derivWithin (uniqueDiffWithinAt_Ioi 0))
      rw [map_neg] at heq; linarith
    have hdqF_wperp : fderiv ℝ qF zF₀ (euc2ProdToEuc4 (0, w_perp)) = 0 := by
      let γ : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u_s, rotAngle2D r w₀.1)
      have hγ0 : γ 0 = zF₀ := by simp [γ, zF₀, rotAngle2D_zero]
      have hγ_hd : HasDerivAt γ (euc2ProdToEuc4 (0, w_perp)) 0 := by
        have hrot_hd : HasDerivAt (fun r : ℝ => rotAngle2D r w₀.1) w_perp 0 := by
          have hpi : HasDerivAt (fun r : ℝ => fun i : Fin 2 => (rotAngle2D r w₀.1) i) (fun i => w_perp i) 0 := by
            refine hasDerivAt_pi.mpr fun i => ?_; fin_cases i
            · exact (((Real.hasDerivAt_cos 0).mul_const (w₀.1 0)).sub ((Real.hasDerivAt_sin 0).mul_const (w₀.1 1))).congr_deriv
                (by simp [w_perp, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two])
            · exact (((Real.hasDerivAt_sin 0).mul_const (w₀.1 0)).add ((Real.hasDerivAt_cos 0).mul_const (w₀.1 1))).congr_deriv
                (by simp [w_perp, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two])
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpi
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) u_s).prodMk hrot_hd)
      have hev : (qF ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 / 16 : ℝ) := by
        filter_upwards [hγ_hd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hΦ_seam)] with r hr
        have hvn : ‖rotAngle2D r w₀.1‖ = 1 := by rw [norm_rotAngle2D, norm_eq_one_of_boundaryS1]
        let vc : ClosedD2 := ⟨rotAngle2D r w₀.1, mem_closedBall_zero_iff.mpr hvn.le⟩
        have hΦr := hr α₀ vc rfl; rw [hsp0] at hΦr
        have hv0 : -4 < vc.1 0 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (0 : Fin 2)).trans hvn.le; linarith [(abs_le.mp this).1]
        have hv1 : -4 < vc.1 1 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (1 : Fin 2)).trans hvn.le; linarith [(abs_le.mp this).1]
        obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hv0 hv1
        change r2bTorusQ (Φ (γ r)) = 1 / 16; rw [hΦr]; simp only [r2bTorusQ, hθ, hφ]; exact hseam
      have hqFf : HasFDerivAt qF (fderiv ℝ qF zF₀) (γ 0) := by rw [hγ0]; exact (hqF_cd.differentiableAt (by simp)).hasFDerivAt
      exact (hqFf.comp_hasDerivAt 0 hγ_hd).unique ((hasDerivAt_const (0 : ℝ) (1 / 16 : ℝ)).congr_of_eventuallyEq hev)
    have hdqF_etan : fderiv ℝ qF zF₀ (euc2ProdToEuc4 (e_tan, 0)) = 0 := by
      let γ : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u_c + δ_c • rotAngle2D r e_rad, w₀.1)
      have hγ0 : γ 0 = zF₀ := by simp [γ, zF₀, u_s, rotAngle2D_zero]
      have hγ_hd : HasDerivAt γ (euc2ProdToEuc4 (δ_c • e_tan, 0)) 0 := by
        have hrot_hd : HasDerivAt (fun r : ℝ => rotAngle2D r e_rad) e_tan 0 := by
          have hpi : HasDerivAt (fun r : ℝ => fun i : Fin 2 => (rotAngle2D r e_rad) i) (fun i => e_tan i) 0 := by
            refine hasDerivAt_pi.mpr fun i => ?_; fin_cases i
            · exact (((Real.hasDerivAt_cos 0).mul_const (e_rad 0)).sub ((Real.hasDerivAt_sin 0).mul_const (e_rad 1))).congr_deriv
                (by simp [e_tan, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two])
            · exact (((Real.hasDerivAt_sin 0).mul_const (e_rad 0)).add ((Real.hasDerivAt_cos 0).mul_const (e_rad 1))).congr_deriv
                (by simp [e_tan, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two])
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpi
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (((hrot_hd.const_smul δ_c).const_add u_c).prodMk (hasDerivAt_const (0 : ℝ) w₀.1))
      have hev : (qF ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 / 16 : ℝ) := by
        filter_upwards [hγ_hd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hΦ_seam)] with r hr
        let αr : BoundaryS1 := ⟨rotAngle2D r e_rad, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1 α₀]⟩
        have hΦr : Φ (γ r) = torusThickMap (seamParam αr).1.1.1 (seamParam αr).1.2.1 w₀.1 := hr αr (boundaryS1ToD2 w₀) rfl
        obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := (seamParam αr).1.1) (φ := (seamParam αr).1.2) hw₀0 hw₀1
        change r2bTorusQ (Φ (γ r)) = 1 / 16; rw [hΦr]; simp only [r2bTorusQ, hθ, hφ]; exact (seamParam αr).2
      have hqFf : HasFDerivAt qF (fderiv ℝ qF zF₀) (γ 0) := by rw [hγ0]; exact (hqF_cd.differentiableAt (by simp)).hasFDerivAt
      have h0 := (hqFf.comp_hasDerivAt 0 hγ_hd).unique ((hasDerivAt_const (0 : ℝ) (1 / 16 : ℝ)).congr_of_eventuallyEq hev)
      have hsm : euc2ProdToEuc4 (δ_c • e_tan, (0 : Euc 2)) = δ_c • euc2ProdToEuc4 (e_tan, 0) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsm, map_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hδc0.ne'
    have hspan2 : ∀ (u : Euc 2), ‖u‖ = 1 → ∀ x : Euc 2,
        x = (inner ℝ x u) • u + (inner ℝ x (rotAngle2D (Real.pi / 2) u)) • rotAngle2D (Real.pi / 2) u := fun u hu x => by
      have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu, one_pow] at this
        simpa [Real.norm_eq_abs, sq_abs] using this.symm
      ext i; fin_cases i
      · simp [PiLp.inner_apply, Fin.sum_univ_two, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two]
        linear_combination -x.ofLp 0 * hsq
      · simp [PiLp.inner_apply, Fin.sum_univ_two, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two]
        linear_combination -x.ofLp 1 * hsq
    have herad_norm : ‖e_rad‖ = 1 := norm_eq_one_of_boundaryS1 α₀
    let a_q : ℝ := -(fderiv ℝ qF zF₀ (euc2ProdToEuc4 (e_rad, 0)))
    have haq_ne : a_q ≠ 0 := by
      intro h0
      have hq0 : fderiv ℝ qF zF₀ (euc2ProdToEuc4 (e_rad, 0)) = 0 := by dsimp only [a_q] at h0; linarith
      have hq_zero : fderiv ℝ qF zF₀ = 0 := by
        ext z
        have hd : z = inner ℝ (euc4ToEuc2Prod z).1 e_rad • euc2ProdToEuc4 (e_rad, 0) +
            inner ℝ (euc4ToEuc2Prod z).1 e_tan • euc2ProdToEuc4 (e_tan, 0) +
            inner ℝ (euc4ToEuc2Prod z).2 w₀.1 • euc2ProdToEuc4 (0, w₀.1) +
            inner ℝ (euc4ToEuc2Prod z).2 w_perp • euc2ProdToEuc4 (0, w_perp) := by
          conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, hspan2 e_rad herad_norm (euc4ToEuc2Prod z).1,
            hspan2 w₀.1 (norm_eq_one_of_boundaryS1 w₀) (euc4ToEuc2Prod z).2]
          ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring
        conv_lhs => rw [hd]
        simp only [map_add, map_smul, hq0, hdqF_etan, hdqF_w0, hdqF_wperp, smul_zero, add_zero]
      have hchain : fderiv ℝ qF zF₀ = (fderiv ℝ r2bTorusQ zG₀).comp (fderiv ℝ Φ zF₀) :=
        ((hΦ0.symm ▸ (hQ_cdG.differentiableAt (by simp)).hasFDerivAt).comp zF₀
          (hΦ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hchain] at hq_zero
      apply bdyV2_r2bTorusQ_fderiv_ne_zero hseam
      ext v; obtain ⟨u, rfl⟩ := hΦ_bij.2 v
      exact congrArg (fun L : Euc4 →L[ℝ] ℝ => L u) hq_zero
    -- Exact proportionality `fderiv ℝ dF0 zF₀ = (-(2 * δ_c / a_q)) • fderiv ℝ qF zF₀`!
    let a_pr : ℝ := 2 * δ_c / a_q
    have hdF0_eq_qF : fderiv ℝ dF0 zF₀ = (-a_pr) • fderiv ℝ qF zF₀ := by
      have hdF0_eval : ∀ z : Euc4, fderiv ℝ dF0 zF₀ z = 2 * δ_c * inner ℝ (euc4ToEuc2Prod z).1 e_rad := by
        intro z
        have h1 : HasFDerivAt dF0
            ((2 : ℝ) • ((innerSL ℝ (u_s - u_c)).comp euc4FstCLM)) zF₀ := by
          have hn : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ (u_s - u_c)) (u_s - u_c) := by
            simpa [two_smul] using hasFDerivAt_norm_sq (𝕜 := ℝ) (u_s - u_c)
          have hsub : HasFDerivAt (fun y : Euc4 => euc4FstCLM y - u_c) euc4FstCLM zF₀ := by
            simpa using euc4FstCLM.hasFDerivAt.sub (hasFDerivAt_const u_c zF₀)
          have hpt : euc4FstCLM zF₀ - u_c = u_s - u_c := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w₀.1))).1 - u_c = u_s - u_c
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          convert hn.comp zF₀ (hpt.symm ▸ hsub) using 1; ext v; simp
        rw [h1.fderiv]; simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, smul_eq_mul]
        have hus : u_s - u_c = δ_c • e_rad := by dsimp only [u_s]; abel
        rw [hus, real_inner_comm, real_inner_smul_right]; ring
      ext z
      have hd : z = inner ℝ (euc4ToEuc2Prod z).1 e_rad • euc2ProdToEuc4 (e_rad, 0) +
          inner ℝ (euc4ToEuc2Prod z).1 e_tan • euc2ProdToEuc4 (e_tan, 0) +
          inner ℝ (euc4ToEuc2Prod z).2 w₀.1 • euc2ProdToEuc4 (0, w₀.1) +
          inner ℝ (euc4ToEuc2Prod z).2 w_perp • euc2ProdToEuc4 (0, w_perp) := by
        conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, hspan2 e_rad herad_norm (euc4ToEuc2Prod z).1,
          hspan2 w₀.1 (norm_eq_one_of_boundaryS1 w₀) (euc4ToEuc2Prod z).2]
        ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul, hdF0_eval z]
      conv_rhs => rw [hd]
      simp only [map_add, map_smul, hdqF_etan, hdqF_w0, hdqF_wperp, smul_zero, add_zero, smul_eq_mul]
      have : fderiv ℝ qF zF₀ (euc2ProdToEuc4 (e_rad, 0)) = -a_q := by dsimp only [a_q]; ring
      rw [this]; dsimp only [a_pr]; field_simp [haq_ne]
    have hdF_eq_qG : fderiv ℝ dF zG₀ = (-a_pr) • fderiv ℝ r2bTorusQ zG₀ := by
      have h1 : fderiv ℝ dF zG₀ = (fderiv ℝ dF0 zF₀).comp (fderiv ℝ Ψ zG₀) :=
        ((hΨ0.symm ▸ (hdF0_cd.differentiableAt (by simp)).hasFDerivAt).comp zG₀
          (hΨ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      have h2 : fderiv ℝ r2bTorusQ zG₀ = (fderiv ℝ qF zF₀).comp (fderiv ℝ Ψ zG₀) := by
        have hev : (qF ∘ Ψ) =ᶠ[𝓝 zG₀] r2bTorusQ := hΨ_ev.mono fun z hz => by
          change r2bTorusQ (Φ (Ψ z)) = r2bTorusQ z; rw [hz.2.2.2.2]
        rw [← hev.fderiv_eq]
        exact ((hΨ0.symm ▸ (hqF_cd.differentiableAt (by simp)).hasFDerivAt).comp zG₀
          (hΨ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [h1, hdF0_eq_qF, ContinuousLinearMap.smul_comp, ← h2]
    -- Compute `dnF (v_tor w₀) = 2` and show `a_pr > 0` strictly!
    let v_tor_at : BoundaryS1 → BoundaryS1 → Euc 2 → Euc4 := fun θ φ v =>
      euc2ProdToEuc4 (((1 / 4 : ℝ) * v 0) • θ.1, ((1 / 4 : ℝ) * v 1) • φ.1)
    have hdnF_v0 : fderiv ℝ nF zG₀ (v_tor_at θ_s φ_s w₀.1) = 2 := by
      let γ : ℝ → Euc4 := fun r => torusThickMap θ_s.1 φ_s.1 ((1 - r) • w₀.1)
      have hγ0 : γ 0 = zG₀ := by simp [γ, zG₀]
      have hγ_hd : HasDerivAt γ (-v_tor_at θ_s φ_s w₀.1) 0 := by
        have hfun : γ = fun r => zG₀ + (-r) • v_tor_at θ_s φ_s w₀.1 := by
          funext r; ext i; fin_cases i <;> simp [γ, zG₀, torusThickMap, v_tor_at, euc2ProdToEuc4] <;> ring
        rw [hfun]
        exact ((((hasDerivAt_id (0 : ℝ)).neg).smul_const (v_tor_at θ_s φ_s w₀.1)).const_add zG₀).congr_deriv (by simp)
      have hev : (nF ∘ γ) =ᶠ[𝓝[>] (0 : ℝ)] fun r => (1 - r) ^ 2 := by
        have htend : Filter.Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 zG₀) :=
          hγ0 ▸ (hγ_hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        have hm := htend.eventually hΨ_ev
        filter_upwards [hm, Ioo_mem_nhdsGT zero_lt_one] with r hr ⟨hr0, hr1⟩
        have hvn : ‖(1 - r) • w₀.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; linarith
        let vc : ClosedD2 := ⟨(1 - r) • w₀.1, mem_closedBall_zero_iff.mpr hvn⟩
        have hgl := hglue α₀ vc; rw [hsp0] at hgl
        have hΨeq : Ψ (γ r) = euc2ProdToEuc4 (u_s, vc.1) :=
          hrF_inj hr.2.2.1 (Metric.self_subset_thickening hrF0 _ ⟨(u_s, vc.1), ⟨hgl.1, vc.2⟩, rfl⟩)
            (hr.2.2.2.1.trans hgl.2.symm)
        change ‖euc4SndCLM (Ψ (γ r))‖ ^ 2 = (1 - r) ^ 2
        rw [hΨeq]; change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, vc.1))).2‖ ^ 2 = (1 - r) ^ 2
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        change ‖(1 - r) • w₀.1‖ ^ 2 = (1 - r) ^ 2
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]
      have hnFf : HasFDerivAt nF (fderiv ℝ nF zG₀) (γ 0) := by rw [hγ0]; exact (hnF_cd.differentiableAt (by simp)).hasFDerivAt
      have hd1 : HasDerivWithinAt (nF ∘ γ) (fderiv ℝ nF zG₀ (-v_tor_at θ_s φ_s w₀.1)) (Set.Ioi 0) 0 :=
        (hnFf.comp_hasDerivAt 0 hγ_hd).hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun r : ℝ => (1 - r) ^ 2) (-2) (Set.Ioi 0) 0 :=
        ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).pow 2).congr_deriv (by norm_num)).hasDerivWithinAt
      have h0eq : (nF ∘ γ) 0 = (1 - (0 : ℝ)) ^ 2 := by
        change ‖euc4SndCLM (Ψ (γ 0))‖ ^ 2 = (1 - (0 : ℝ)) ^ 2
        rw [hγ0, hΨ0]; change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w₀.1))).2‖ ^ 2 = (1 - (0 : ℝ)) ^ 2
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_eq_one_of_boundaryS1 w₀]; norm_num
      have heq := (hd1.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
        ((hd2.congr_of_eventuallyEq hev h0eq).derivWithin (uniqueDiffWithinAt_Ioi 0))
      rw [map_neg] at heq; linarith
    have hapr_pos : 0 < a_pr := by
      -- Pick a curve `γ_M(r)` in `torusPuncturedInt2D` with `d/dr q(γ_M r) > 0` and `nF(γ_M r) < 1`:
      have hθφ_ne : θ_s.1 1 ≠ 0 ∨ φ_s.1 1 ≠ 0 := by
        by_contra hboth; push Not at hboth
        have hθ0 : θ_s.1 0 ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq θ_s.1; rw [norm_eq_one_of_boundaryS1 θ_s, one_pow, Fin.sum_univ_two, hboth.1] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        have hφ0 : φ_s.1 0 ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq φ_s.1; rw [norm_eq_one_of_boundaryS1 φ_s, one_pow, Fin.sum_univ_two, hboth.2] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        have hQ : ‖θ_s.1 - torusBaseE0‖ ^ 2 + ‖φ_s.1 - torusBaseE0‖ ^ 2 = 1 / 16 := hseam
        have hd1 : ‖θ_s.1 - torusBaseE0‖ ^ 2 = (θ_s.1 0 - 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusBaseE0, hboth.1, Real.norm_eq_abs, sq_abs]
        have hd2 : ‖φ_s.1 - torusBaseE0‖ ^ 2 = (φ_s.1 0 - 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusBaseE0, hboth.2, Real.norm_eq_abs, sq_abs]
        rw [hd1, hd2] at hQ
        rcases sq_eq_one_iff.mp hθ0 with h | h <;> rcases sq_eq_one_iff.mp hφ0 with h' | h' <;>
          rw [h, h'] at hQ <;> norm_num at hQ
      -- Prove `0 ≤ a_pr` from a single curve `γM` moving into `torusPuncturedInt2D` with `nF < 1`:
      obtain ⟨r_loc, hrloc0, hrloc⟩ := hAret_local α₀
      have hfrom_curve : ∀ (γM : ℝ → Euc4) (v_M : Euc4) (c_q : ℝ),
          0 < c_q → γM 0 = zG₀ → HasDerivAt γM v_M 0 →
          fderiv ℝ r2bTorusQ zG₀ v_M = c_q →
          (∀ᶠ r in 𝓝[>] (0 : ℝ), G (γM r) ∉ F '' K_ret ∧ nF (γM r) < 1) → 0 ≤ a_pr := by
        intro γM v_M c_q hcq0 hγ0 hγ_hd hq_val hev_bad
        have hdF_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), dF (γM r) < δ_c ^ 2 := by
          have htend : Filter.Tendsto γM (𝓝[>] (0 : ℝ)) (𝓝 zG₀) :=
            hγ0 ▸ (hγ_hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          have hm := htend.eventually hΨ_ev
          have hloc_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), dist (euc4FstCLM (Ψ (γM r))) u_s < r_loc := by
            have hca : ContinuousAt (fun r => euc4FstCLM (Ψ (γM r))) 0 :=
              (euc4FstCLM.continuous.continuousAt.comp (hγ0.symm ▸ hΨ_cd.continuousAt)).comp hγ_hd.continuousAt
            have hval0 : euc4FstCLM (Ψ (γM 0)) = u_s := by
              rw [hγ0, hΨ0]; change (euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w₀.1))).1 = u_s
              rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have ht2 : Filter.Tendsto (fun r => euc4FstCLM (Ψ (γM r))) (𝓝[>] (0 : ℝ)) (𝓝 u_s) :=
              hval0 ▸ (hca.tendsto.mono_left nhdsWithin_le_nhds)
            exact ht2.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrloc0))
          filter_upwards [hm, hev_bad, hloc_ev] with r hr ⟨hnotF, hnF_lt⟩ hdist_u
          by_contra hge; push Not at hge
          have hdu_ge : δ_c ≤ ‖euc4FstCLM (Ψ (γM r)) - u_c‖ := by
            nlinarith [norm_nonneg (euc4FstCLM (Ψ (γM r)) - u_c)]
          have hu_A : euc4FstCLM (Ψ (γM r)) ∈ A_ret := hrloc _ hdist_u hdu_ge
          have hv_D : ‖euc4SndCLM (Ψ (γM r))‖ ≤ 1 := by
            dsimp only [nF] at hnF_lt; nlinarith [norm_nonneg (euc4SndCLM (Ψ (γM r)))]
          refine hnotF ⟨Ψ (γM r), ?_, hr.2.2.2.1⟩
          refine ⟨(euc4FstCLM (Ψ (γM r)), euc4SndCLM (Ψ (γM r))), ⟨hu_A, mem_closedBall_zero_iff.mpr hv_D⟩, ?_⟩
          exact euc2ProdToEuc4_euc4ToEuc2Prod (Ψ (γM r))
        have hdF_hd : HasDerivAt (dF ∘ γM) (-a_pr * c_q) 0 := by
          have hdFf : HasFDerivAt dF (fderiv ℝ dF zG₀) (γM 0) := by rw [hγ0]; exact (hdF_cd.differentiableAt (by simp)).hasFDerivAt
          have hc : HasDerivAt (dF ∘ γM) (fderiv ℝ dF zG₀ v_M) 0 := hdFf.comp_hasDerivAt 0 hγ_hd
          rw [hdF_eq_qG, ContinuousLinearMap.smul_apply, smul_eq_mul, hq_val] at hc; exact hc
        by_contra hneg; push Not at hneg
        have ho := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hdF_hd)) (show 0 < (-a_pr * c_q) / 2 by nlinarith)
        obtain ⟨r, hr, hdr, hr0⟩ := ((ho.filter_mono nhdsWithin_le_nhds).and (hdF_lt.and (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r))).exists
        have hd0 : dF (γM 0) = δ_c ^ 2 := by
          dsimp only [dF, dF0]; rw [hγ0, hΨ0]
          change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w₀.1))).1 - u_c‖ ^ 2 = δ_c ^ 2
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, show u_s - u_c = δ_c • e_rad by dsimp only [u_s]; abel,
            norm_smul, Real.norm_of_nonneg hδc0.le, herad_norm, mul_one]
        have hr0' : (0 : ℝ) < r := hr0
        simp only [Function.comp_apply, hd0, sub_zero, Real.norm_eq_abs, abs_of_pos hr0', smul_eq_mul] at hr
        have := (abs_le.mp hr).1
        nlinarith
      have hnorm_sub_rot : ∀ (u : Euc 2), ‖u‖ = 1 → ∀ t : ℝ,
          ‖rotAngle2D t u - torusBaseE0‖ ^ 2 = 2 - 2 * (Real.cos t * u 0 - Real.sin t * u 1) := fun u hu t => by
        have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow, Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
          Real.norm_eq_abs, sq_abs]
        nlinarith [Real.cos_sq_add_sin_sq t]
      have hapr_nn : 0 ≤ a_pr := by
        rcases hθφ_ne with hθ1 | hφ1
        · let σ : ℝ := if 0 < θ_s.1 1 then 1 else -1
          have hστ : 0 < σ * θ_s.1 1 := by
            dsimp only [σ]; split_ifs with h
            · linarith
            · have : θ_s.1 1 < 0 := lt_of_le_of_ne (not_lt.mp h) hθ1; linarith
          let v_rot : Euc4 := euc2ProdToEuc4
            (((1 + (1 / 4 : ℝ) * w₀.1 0) * σ) • rotAngle2D (Real.pi / 2) θ_s.1, 0)
          let M_sl : ℝ := |fderiv ℝ nF zG₀ v_rot| + 2
          let γM : ℝ → Euc4 := fun r => torusThickMap (rotAngle2D (σ * r) θ_s.1) φ_s.1 ((1 - M_sl * r) • w₀.1)
          have hγ0 : γM 0 = zG₀ := by simp [γM, zG₀, rotAngle2D_zero]
          have hγ_hd : HasDerivAt γM (v_rot + (-M_sl) • v_tor_at θ_s φ_s w₀.1) 0 := by
            have hrot : HasDerivAt (fun r : ℝ => rotAngle2D (σ * r) θ_s.1) (σ • rotAngle2D (Real.pi / 2) θ_s.1) 0 := by
              have hpi : HasDerivAt (fun r : ℝ => fun i : Fin 2 => (rotAngle2D (σ * r) θ_s.1) i)
                  (fun i => (σ • rotAngle2D (Real.pi / 2) θ_s.1) i) 0 := by
                refine hasDerivAt_pi.mpr fun i => ?_; fin_cases i
                · have h1 := (((Real.hasDerivAt_cos 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (θ_s.1 0)).sub
                    (((Real.hasDerivAt_sin 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (θ_s.1 1))
                  convert h1 using 1 <;> simp [rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two] <;> ring
                · have h1 := (((Real.hasDerivAt_sin 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (θ_s.1 0)).add
                    (((Real.hasDerivAt_cos 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (θ_s.1 1))
                  convert h1 using 1 <;> simp [rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two] <;> ring
              exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hpi
            have hsc0 : HasDerivAt (fun r : ℝ => 1 + (1 / 4 : ℝ) * ((1 - M_sl * r) * w₀.1 0))
                (-(1 / 4 : ℝ) * M_sl * w₀.1 0) 0 := by
              have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
                ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul M_sl)).mul_const (w₀.1 0)).const_mul (1 / 4 : ℝ))
              convert this using 1; ring
            have hsc1 : HasDerivAt (fun r : ℝ => 1 + (1 / 4 : ℝ) * ((1 - M_sl * r) * w₀.1 1))
                (-(1 / 4 : ℝ) * M_sl * w₀.1 1) 0 := by
              have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
                ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul M_sl)).mul_const (w₀.1 1)).const_mul (1 / 4 : ℝ))
              convert this using 1; ring
            have hp1 := hsc0.smul hrot
            have hp2 := hsc1.smul_const φ_s.1
            have hcomb := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (hp1.prodMk hp2)
            convert hcomb using 1
            · funext r; simp [γM, torusThickMap]
            · ext i; fin_cases i <;> simp [v_rot, v_tor_at, euc2ProdToEuc4, rotAngle2D_zero] <;> ring
          have hqM_hd : HasDerivAt (r2bTorusQ ∘ γM) (2 * σ * θ_s.1 1) 0 := by
            have hev_q : (r2bTorusQ ∘ γM) =ᶠ[𝓝 (0 : ℝ)]
                fun r => (2 - 2 * (Real.cos (σ * r) * θ_s.1 0 - Real.sin (σ * r) * θ_s.1 1)) +
                  ‖φ_s.1 - torusBaseE0‖ ^ 2 := by
              have hMpos : 0 < M_sl := by positivity
              filter_upwards [Ioo_mem_nhds (show -(1 / M_sl) < 0 by positivity) (show (0 : ℝ) < 1 / M_sl by positivity)] with r ⟨hr1, hr2⟩
              have hvn : ‖(1 - M_sl * r) • w₀.1‖ ≤ 2 := by
                have h1 : |M_sl * r| < 1 := by
                  rw [abs_mul, abs_of_pos hMpos]; rw [abs_lt]; constructor
                  · have := (lt_div_iff₀' hMpos).mp hr1; linarith
                  · have := (lt_div_iff₀' hMpos).mp hr2; linarith
                rw [norm_smul, norm_eq_one_of_boundaryS1 w₀, mul_one, Real.norm_eq_abs, abs_le]
                constructor <;> linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2]
              have hv0 : -4 < ((1 - M_sl * r) • w₀.1) 0 := by
                have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 - M_sl * r) • w₀.1) (0 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
              have hv1 : -4 < ((1 - M_sl * r) • w₀.1) 1 := by
                have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 - M_sl * r) • w₀.1) (1 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
              let θr : BoundaryS1 := ⟨rotAngle2D (σ * r) θ_s.1, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
              obtain ⟨_, _, hθ_e, hφ_e⟩ := r2bTorusUnpack_torusThickMap (θ := θr) (φ := φ_s) hv0 hv1
              change r2bTorusQ (torusThickMap θr.1 φ_s.1 ((1 - M_sl * r) • w₀.1)) = _
              simp only [r2bTorusQ, hθ_e, hφ_e]
              rw [hnorm_sub_rot θ_s.1 (norm_eq_one_of_boundaryS1 θ_s) (σ * r)]
            have hd := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub
              (((((Real.hasDerivAt_cos 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (θ_s.1 0)).sub
                (((Real.hasDerivAt_sin 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (θ_s.1 1))).const_mul 2)).add
              (hasDerivAt_const (0 : ℝ) (‖φ_s.1 - torusBaseE0‖ ^ 2))
            have hd' : HasDerivAt (fun r => (2 - 2 * (Real.cos (σ * r) * θ_s.1 0 - Real.sin (σ * r) * θ_s.1 1)) +
                ‖φ_s.1 - torusBaseE0‖ ^ 2) (2 * σ * θ_s.1 1) 0 := by
              convert hd using 1; simp; ring
            exact hd'.congr_of_eventuallyEq hev_q
          have hq_val : fderiv ℝ r2bTorusQ zG₀ (v_rot + (-M_sl) • v_tor_at θ_s φ_s w₀.1) = 2 * σ * θ_s.1 1 := by
            have hQf : HasFDerivAt r2bTorusQ (fderiv ℝ r2bTorusQ zG₀) (γM 0) := by rw [hγ0]; exact (hQ_cdG.differentiableAt (by simp)).hasFDerivAt
            exact (hQf.comp_hasDerivAt 0 hγ_hd).unique hqM_hd
          refine hfrom_curve γM _ (2 * σ * θ_s.1 1) (by nlinarith) hγ0 hγ_hd hq_val ?_
          have hnM_hd : HasDerivAt (nF ∘ γM) (fderiv ℝ nF zG₀ v_rot - 2 * M_sl) 0 := by
            have hnFf : HasFDerivAt nF (fderiv ℝ nF zG₀) (γM 0) := by rw [hγ0]; exact (hnF_cd.differentiableAt (by simp)).hasFDerivAt
            have hc : HasDerivAt (nF ∘ γM) (fderiv ℝ nF zG₀ (v_rot + (-M_sl) • v_tor_at θ_s φ_s w₀.1)) 0 := hnFf.comp_hasDerivAt 0 hγ_hd
            rw [map_add, map_smul, hdnF_v0, smul_eq_mul] at hc; exact hc.congr_deriv (by ring)
          have hnM_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), nF (γM r) < 1 := by
            have hsn : fderiv ℝ nF zG₀ v_rot - 2 * M_sl < 0 := by dsimp only [M_sl]; linarith [le_abs_self (fderiv ℝ nF zG₀ v_rot), abs_nonneg (fderiv ℝ nF zG₀ v_rot)]
            have ho := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hnM_hd)) (show 0 < -(fderiv ℝ nF zG₀ v_rot - 2 * M_sl) / 2 by linarith)
            filter_upwards [ho.filter_mono nhdsWithin_le_nhds, (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r)] with r hr hr0
            have hn0 : nF (γM 0) = 1 := by
              dsimp only [nF]; rw [hγ0, hΨ0]
              change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w₀.1))).2‖ ^ 2 = 1
              rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_eq_one_of_boundaryS1 w₀]; norm_num
            have hr0' : (0 : ℝ) < r := hr0
            simp only [Function.comp_apply, hn0, sub_zero, Real.norm_eq_abs, abs_of_pos hr0', smul_eq_mul] at hr
            nlinarith [(abs_le.mp hr).2]
          have hqM_gt : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 / 16 < r2bTorusQ (γM r) := by
            have ho := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hqM_hd)) (show 0 < σ * θ_s.1 1 by linarith)
            filter_upwards [ho.filter_mono nhdsWithin_le_nhds, (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r)] with r hr hr0
            have hq0 : r2bTorusQ (γM 0) = 1 / 16 := by
              rw [hγ0]; obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1
              dsimp only [zG₀]; simp only [r2bTorusQ, hθ, hφ]; exact hseam
            have hr0' : (0 : ℝ) < r := hr0
            simp only [Function.comp_apply, hq0, sub_zero, Real.norm_eq_abs, abs_of_pos hr0', smul_eq_mul] at hr
            nlinarith [(abs_le.mp hr).1]
          have hMpos : 0 < M_sl := by positivity
          filter_upwards [hqM_gt, hnM_lt, Ioo_mem_nhdsGT (inv_pos.mpr hMpos)] with r hqr hnr ⟨hr0, hr1⟩
          refine ⟨?_, hnr⟩
          have hMr_lt : M_sl * r < 1 := (mul_lt_mul_of_pos_left hr1 hMpos).trans_eq (mul_inv_cancel₀ hMpos.ne')
          let vc : ClosedD2 := ⟨(1 - M_sl * r) • w₀.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; nlinarith)⟩
          let θr : BoundaryS1 := ⟨rotAngle2D (σ * r) θ_s.1, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
          have hv0 : -4 < vc.1 0 := by
            have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp vc.2); linarith [(abs_le.mp this).1]
          have hv1 : -4 < vc.1 1 := by
            have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp vc.2); linarith [(abs_le.mp this).1]
          obtain ⟨_, _, hθ_e, hφ_e⟩ := r2bTorusUnpack_torusThickMap (θ := θr) (φ := φ_s) hv0 hv1
          have hq_gt' : (1 / 16 : ℝ) < ‖θr.1 - torusBaseE0‖ ^ 2 + ‖φ_s.1 - torusBaseE0‖ ^ 2 := by
            simpa [γM, r2bTorusQ, hθ_e, hφ_e, vc, θr] using hqr
          exact hinter θr φ_s vc hq_gt'.le (ne_of_gt hq_gt')
        · let σ : ℝ := if 0 < φ_s.1 1 then 1 else -1
          have hσφ : 0 < σ * φ_s.1 1 := by
            dsimp only [σ]; split_ifs with h
            · linarith
            · have : φ_s.1 1 < 0 := lt_of_le_of_ne (not_lt.mp h) hφ1; linarith
          let v_rot : Euc4 := euc2ProdToEuc4
            (0, ((1 + (1 / 4 : ℝ) * w₀.1 1) * σ) • rotAngle2D (Real.pi / 2) φ_s.1)
          let M_sl : ℝ := |fderiv ℝ nF zG₀ v_rot| + 2
          let γM : ℝ → Euc4 := fun r => torusThickMap θ_s.1 (rotAngle2D (σ * r) φ_s.1) ((1 - M_sl * r) • w₀.1)
          have hγ0 : γM 0 = zG₀ := by simp [γM, zG₀, rotAngle2D_zero]
          have hγ_hd : HasDerivAt γM (v_rot + (-M_sl) • v_tor_at θ_s φ_s w₀.1) 0 := by
            have hrot : HasDerivAt (fun r : ℝ => rotAngle2D (σ * r) φ_s.1) (σ • rotAngle2D (Real.pi / 2) φ_s.1) 0 := by
              have hpi : HasDerivAt (fun r : ℝ => fun i : Fin 2 => (rotAngle2D (σ * r) φ_s.1) i)
                  (fun i => (σ • rotAngle2D (Real.pi / 2) φ_s.1) i) 0 := by
                refine hasDerivAt_pi.mpr fun i => ?_; fin_cases i
                · have h1 := (((Real.hasDerivAt_cos 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (φ_s.1 0)).sub
                    (((Real.hasDerivAt_sin 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (φ_s.1 1))
                  convert h1 using 1 <;> simp [rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two] <;> ring
                · have h1 := (((Real.hasDerivAt_sin 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (φ_s.1 0)).add
                    (((Real.hasDerivAt_cos 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (φ_s.1 1))
                  convert h1 using 1 <;> simp [rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two] <;> ring
              exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hpi
            have hsc0 : HasDerivAt (fun r : ℝ => 1 + (1 / 4 : ℝ) * ((1 - M_sl * r) * w₀.1 0))
                (-(1 / 4 : ℝ) * M_sl * w₀.1 0) 0 := by
              have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
                ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul M_sl)).mul_const (w₀.1 0)).const_mul (1 / 4 : ℝ))
              convert this using 1; ring
            have hsc1 : HasDerivAt (fun r : ℝ => 1 + (1 / 4 : ℝ) * ((1 - M_sl * r) * w₀.1 1))
                (-(1 / 4 : ℝ) * M_sl * w₀.1 1) 0 := by
              have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
                ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul M_sl)).mul_const (w₀.1 1)).const_mul (1 / 4 : ℝ))
              convert this using 1; ring
            have hp1 := hsc0.smul_const θ_s.1
            have hp2 := hsc1.smul hrot
            have hcomb := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (hp1.prodMk hp2)
            convert hcomb using 1
            · funext r; simp [γM, torusThickMap]
            · ext i; fin_cases i <;> simp [v_rot, v_tor_at, euc2ProdToEuc4, rotAngle2D_zero] <;> ring
          have hqM_hd : HasDerivAt (r2bTorusQ ∘ γM) (2 * σ * φ_s.1 1) 0 := by
            have hev_q : (r2bTorusQ ∘ γM) =ᶠ[𝓝 (0 : ℝ)]
                fun r => ‖θ_s.1 - torusBaseE0‖ ^ 2 +
                  (2 - 2 * (Real.cos (σ * r) * φ_s.1 0 - Real.sin (σ * r) * φ_s.1 1)) := by
              have hMpos : 0 < M_sl := by positivity
              filter_upwards [Ioo_mem_nhds (show -(1 / M_sl) < 0 by positivity) (show (0 : ℝ) < 1 / M_sl by positivity)] with r ⟨hr1, hr2⟩
              have hvn : ‖(1 - M_sl * r) • w₀.1‖ ≤ 2 := by
                have h1 : |M_sl * r| < 1 := by
                  rw [abs_mul, abs_of_pos hMpos]; rw [abs_lt]; constructor
                  · have := (lt_div_iff₀' hMpos).mp hr1; linarith
                  · have := (lt_div_iff₀' hMpos).mp hr2; linarith
                rw [norm_smul, norm_eq_one_of_boundaryS1 w₀, mul_one, Real.norm_eq_abs, abs_le]
                constructor <;> linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2]
              have hv0 : -4 < ((1 - M_sl * r) • w₀.1) 0 := by
                have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 - M_sl * r) • w₀.1) (0 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
              have hv1 : -4 < ((1 - M_sl * r) • w₀.1) 1 := by
                have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 - M_sl * r) • w₀.1) (1 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
              let φr : BoundaryS1 := ⟨rotAngle2D (σ * r) φ_s.1, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
              obtain ⟨_, _, hθ_e, hφ_e⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φr) hv0 hv1
              change r2bTorusQ (torusThickMap θ_s.1 φr.1 ((1 - M_sl * r) • w₀.1)) = _
              simp only [r2bTorusQ, hθ_e, hφ_e]
              rw [hnorm_sub_rot φ_s.1 (norm_eq_one_of_boundaryS1 φ_s) (σ * r)]
            have hd := (hasDerivAt_const (0 : ℝ) (‖θ_s.1 - torusBaseE0‖ ^ 2)).add
              ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub
                (((((Real.hasDerivAt_cos 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (φ_s.1 0)).sub
                  (((Real.hasDerivAt_sin 0).comp 0 ((hasDerivAt_id 0).const_mul σ)).mul_const (φ_s.1 1))).const_mul 2))
            have hd' : HasDerivAt (fun r => ‖θ_s.1 - torusBaseE0‖ ^ 2 +
                (2 - 2 * (Real.cos (σ * r) * φ_s.1 0 - Real.sin (σ * r) * φ_s.1 1))) (2 * σ * φ_s.1 1) 0 := by
              convert hd using 1; simp; ring
            exact hd'.congr_of_eventuallyEq hev_q
          have hq_val : fderiv ℝ r2bTorusQ zG₀ (v_rot + (-M_sl) • v_tor_at θ_s φ_s w₀.1) = 2 * σ * φ_s.1 1 := by
            have hQf : HasFDerivAt r2bTorusQ (fderiv ℝ r2bTorusQ zG₀) (γM 0) := by rw [hγ0]; exact (hQ_cdG.differentiableAt (by simp)).hasFDerivAt
            exact (hQf.comp_hasDerivAt 0 hγ_hd).unique hqM_hd
          refine hfrom_curve γM _ (2 * σ * φ_s.1 1) (by nlinarith) hγ0 hγ_hd hq_val ?_
          have hnM_hd : HasDerivAt (nF ∘ γM) (fderiv ℝ nF zG₀ v_rot - 2 * M_sl) 0 := by
            have hnFf : HasFDerivAt nF (fderiv ℝ nF zG₀) (γM 0) := by rw [hγ0]; exact (hnF_cd.differentiableAt (by simp)).hasFDerivAt
            have hc : HasDerivAt (nF ∘ γM) (fderiv ℝ nF zG₀ (v_rot + (-M_sl) • v_tor_at θ_s φ_s w₀.1)) 0 := hnFf.comp_hasDerivAt 0 hγ_hd
            rw [map_add, map_smul, hdnF_v0, smul_eq_mul] at hc; exact hc.congr_deriv (by ring)
          have hnM_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), nF (γM r) < 1 := by
            have hsn : fderiv ℝ nF zG₀ v_rot - 2 * M_sl < 0 := by dsimp only [M_sl]; linarith [le_abs_self (fderiv ℝ nF zG₀ v_rot), abs_nonneg (fderiv ℝ nF zG₀ v_rot)]
            have ho := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hnM_hd)) (show 0 < -(fderiv ℝ nF zG₀ v_rot - 2 * M_sl) / 2 by linarith)
            filter_upwards [ho.filter_mono nhdsWithin_le_nhds, (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r)] with r hr hr0
            have hn0 : nF (γM 0) = 1 := by
              dsimp only [nF]; rw [hγ0, hΨ0]
              change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w₀.1))).2‖ ^ 2 = 1
              rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_eq_one_of_boundaryS1 w₀]; norm_num
            have hr0' : (0 : ℝ) < r := hr0
            simp only [Function.comp_apply, hn0, sub_zero, Real.norm_eq_abs, abs_of_pos hr0', smul_eq_mul] at hr
            nlinarith [(abs_le.mp hr).2]
          have hqM_gt : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 / 16 < r2bTorusQ (γM r) := by
            have ho := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hqM_hd)) (show 0 < σ * φ_s.1 1 by linarith)
            filter_upwards [ho.filter_mono nhdsWithin_le_nhds, (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r)] with r hr hr0
            have hq0 : r2bTorusQ (γM 0) = 1 / 16 := by
              rw [hγ0]; obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1
              dsimp only [zG₀]; simp only [r2bTorusQ, hθ, hφ]; exact hseam
            have hr0' : (0 : ℝ) < r := hr0
            simp only [Function.comp_apply, hq0, sub_zero, Real.norm_eq_abs, abs_of_pos hr0', smul_eq_mul] at hr
            nlinarith [(abs_le.mp hr).1]
          have hMpos : 0 < M_sl := by positivity
          filter_upwards [hqM_gt, hnM_lt, Ioo_mem_nhdsGT (inv_pos.mpr hMpos)] with r hqr hnr ⟨hr0, hr1⟩
          refine ⟨?_, hnr⟩
          have hMr_lt : M_sl * r < 1 := (mul_lt_mul_of_pos_left hr1 hMpos).trans_eq (mul_inv_cancel₀ hMpos.ne')
          let vc : ClosedD2 := ⟨(1 - M_sl * r) • w₀.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; nlinarith)⟩
          let φr : BoundaryS1 := ⟨rotAngle2D (σ * r) φ_s.1, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
          have hv0 : -4 < vc.1 0 := by
            have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp vc.2); linarith [(abs_le.mp this).1]
          have hv1 : -4 < vc.1 1 := by
            have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp vc.2); linarith [(abs_le.mp this).1]
          obtain ⟨_, _, hθ_e, hφ_e⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φr) hv0 hv1
          have hq_gt' : (1 / 16 : ℝ) < ‖θ_s.1 - torusBaseE0‖ ^ 2 + ‖φr.1 - torusBaseE0‖ ^ 2 := by
            simpa [γM, r2bTorusQ, hθ_e, hφ_e, vc, φr] using hqr
          exact hinter θ_s φr vc hq_gt'.le (ne_of_gt hq_gt')
      have hapr_ne : a_pr ≠ 0 := div_ne_zero (by positivity) haq_ne
      exact lt_of_le_of_ne hapr_nn hapr_ne.symm
    -- Now apply `HasStrictFDerivAt` to `dF`, `nF`, `r2bTorusQ` at `zG₀` + `hproj_seam`!
    let B_sl : ℝ := 4 * ‖fderiv ℝ nF zG₀‖ + 1
    have hBpos : 0 < B_sl := by positivity
    let η_err : ℝ := min (1 / 20) (a_pr / (128 * (a_pr + 1) * (4 + B_sl + 1)))
    have hη_pos : 0 < η_err := lt_min (by norm_num) (by positivity)
    have hη_20 : η_err ≤ 1 / 20 := min_le_left _ _
    have hη_a : η_err ≤ a_pr / (128 * (a_pr + 1) * (4 + B_sl + 1)) := min_le_right _ _
    have hdF_o := (Asymptotics.isLittleO_iff.mp (hdF_cd.hasStrictFDerivAt (by simp)).isLittleO) hη_pos
    have hnF_o := (Asymptotics.isLittleO_iff.mp (hnF_cd.hasStrictFDerivAt (by simp)).isLittleO) hη_pos
    have hQ_o := (Asymptotics.isLittleO_iff.mp (hQ_cdG.hasStrictFDerivAt (by simp)).isLittleO) hη_pos
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hdF_o hnF_o hQ_o
    obtain ⟨pd1, hpd1, pd2, hpd2, hdF_pair⟩ := hdF_o
    obtain ⟨pn1, hpn1, pn2, hpn2, hnF_pair⟩ := hnF_o
    obtain ⟨pq1, hpq1, pq2, hpq2, hQ_pair⟩ := hQ_o
    obtain ⟨r_b, hrb0, hrb_sub⟩ := Metric.mem_nhds_iff.mp
      (hΨ_ev.and (hpd1.and (hpd2.and (hpn1.and (hpn2.and (hpq1.and hpq2))))))
    have hc_dnF : Continuous (fun p : (BoundaryS1 × BoundaryS1) × BoundaryS1 =>
        fderiv ℝ nF zG₀ (v_tor_at p.1.1 p.1.2 p.2.1)) :=
      (fderiv ℝ nF zG₀).continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        (((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd))).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
          ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd))).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))
    have hc_Q : Continuous (fun p : (BoundaryS1 × BoundaryS1) × BoundaryS1 =>
        ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2) :=
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub continuous_const).norm.pow 2)
    have hO_p : IsOpen {p : (BoundaryS1 × BoundaryS1) × BoundaryS1 |
        (3 / 2 : ℝ) < fderiv ℝ nF zG₀ (v_tor_at p.1.1 p.1.2 p.2.1) ∧
        ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 < 1 / 4} :=
      (isOpen_lt continuous_const hc_dnF).inter (isOpen_lt hc_Q continuous_const)
    have hp0_O : ((θ_s, φ_s), w₀) ∈ {p : (BoundaryS1 × BoundaryS1) × BoundaryS1 |
        (3 / 2 : ℝ) < fderiv ℝ nF zG₀ (v_tor_at p.1.1 p.1.2 p.2.1) ∧
        ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 < 1 / 4} :=
      ⟨by linarith [hdnF_v0], by change ‖θ_s.1 - torusBaseE0‖ ^ 2 + ‖φ_s.1 - torusBaseE0‖ ^ 2 < 1 / 4; linarith [hseam]⟩
    obtain ⟨r_p1, hrp10, hrp1_sub⟩ := Metric.isOpen_iff.mp hO_p ((θ_s, φ_s), w₀) hp0_O
    -- Also bound `dist (torusThickMap θ φ w) zG₀ < r_b / 4` and `q(θ, φ) - 1/16 < r_b / 64` near `((θ_s, φ_s), w₀)`:
    have hO_p2 : IsOpen {p : (BoundaryS1 × BoundaryS1) × BoundaryS1 |
        dist (torusThickMap p.1.1.1 p.1.2.1 p.2.1) zG₀ < r_b / 4 ∧
        ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 - 1 / 16 < r_b / 256} :=
      (isOpen_lt ((s32c_torusThickMap_continuous.comp
        ((((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
            (continuous_subtype_val.comp continuous_snd)))).dist continuous_const) continuous_const).inter
        (isOpen_lt (hc_Q.sub continuous_const) continuous_const)
    have hp0_O2 : ((θ_s, φ_s), w₀) ∈ {p : (BoundaryS1 × BoundaryS1) × BoundaryS1 |
        dist (torusThickMap p.1.1.1 p.1.2.1 p.2.1) zG₀ < r_b / 4 ∧
        ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 - 1 / 16 < r_b / 256} :=
      ⟨by simp [zG₀]; positivity, by
        change ‖θ_s.1 - torusBaseE0‖ ^ 2 + ‖φ_s.1 - torusBaseE0‖ ^ 2 - 1 / 16 < r_b / 256
        rw [show ‖θ_s.1 - torusBaseE0‖ ^ 2 + ‖φ_s.1 - torusBaseE0‖ ^ 2 = 1 / 16 from hseam]; simp; positivity⟩
    obtain ⟨r_p2, hrp20, hrp2_sub⟩ := Metric.isOpen_iff.mp hO_p2 ((θ_s, φ_s), w₀) hp0_O2
    let r_p : ℝ := min r_p1 r_p2
    let ε_p : ℝ := min (r_b / 4) (1 / 2)
    refine ⟨r_p, ε_p, lt_min hrp10 hrp20, lt_min (by positivity) (by norm_num),
      fun ⟨⟨θ, φ⟩, w⟩ hdist hp_mem s hs0 hs_le => ?_⟩
    have hO1 := hrp1_sub (hdist.trans_le (min_le_left _ _))
    have hO2 := hrp2_sub (hdist.trans_le (min_le_right _ _))
    obtain ⟨θ_p, φ_p, t, hp_seam, ht0, ht1, hq_lb, hdθ, hdφ⟩ := hproj_seam θ φ hp_mem hO1.2.le
    let z_p : Euc4 := torusThickMap θ_p.1 φ_p.1 w.1
    let z_1 : Euc4 := torusThickMap θ.1 φ.1 w.1
    let z_2 : Euc4 := torusThickMap θ.1 φ.1 ((1 + s) • w.1)
    have hz1_zp : ‖z_1 - z_p‖ ≤ 4 * t := by
      have hw0' : |1 + (1 / 4 : ℝ) * w.1 0| ≤ 2 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (0 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le
        rw [abs_le]; constructor <;> linarith [(abs_le.mp this).1, (abs_le.mp this).2]
      have hw1' : |1 + (1 / 4 : ℝ) * w.1 1| ≤ 2 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (1 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le
        rw [abs_le]; constructor <;> linarith [(abs_le.mp this).1, (abs_le.mp this).2]
      have hsq : ‖z_1 - z_p‖ ^ 2 = (1 + (1 / 4 : ℝ) * w.1 0) ^ 2 * ‖θ.1 - θ_p.1‖ ^ 2 +
          (1 + (1 / 4 : ℝ) * w.1 1) ^ 2 * ‖φ.1 - φ_p.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [z_1, z_p, torusThickMap, euc2ProdToEuc4, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]; ring
      have h0s : (1 + (1 / 4 : ℝ) * w.1 0) ^ 2 ≤ 4 := by nlinarith [(abs_le.mp hw0').1, (abs_le.mp hw0').2]
      have h1s : (1 + (1 / 4 : ℝ) * w.1 1) ^ 2 ≤ 4 := by nlinarith [(abs_le.mp hw1').1, (abs_le.mp hw1').2]
      nlinarith [norm_nonneg (z_1 - z_p), norm_nonneg (θ.1 - θ_p.1), norm_nonneg (φ.1 - φ_p.1)]
    have hz2_z1 : z_2 - z_1 = s • v_tor_at θ φ w.1 := by
      ext i; fin_cases i <;> simp [z_2, z_1, torusThickMap, v_tor_at, euc2ProdToEuc4] <;> ring
    have hz2_z1_n : ‖z_2 - z_1‖ = (1 / 4 : ℝ) * s := by
      rw [hz2_z1, norm_smul, Real.norm_of_nonneg hs0.le]
      have hsq : ‖v_tor_at θ φ w.1‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
        have hθ1 := EuclideanSpace.norm_sq_eq θ.1
        have hφ1 := EuclideanSpace.norm_sq_eq φ.1
        have hw1 := EuclideanSpace.norm_sq_eq w.1
        rw [norm_eq_one_of_boundaryS1 θ, one_pow, Fin.sum_univ_two] at hθ1
        rw [norm_eq_one_of_boundaryS1 φ, one_pow, Fin.sum_univ_two] at hφ1
        rw [norm_eq_one_of_boundaryS1 w, one_pow, Fin.sum_univ_two] at hw1
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [v_tor_at, euc2ProdToEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs] at hθ1 hφ1 hw1 ⊢
        nlinarith
      nlinarith [norm_nonneg (v_tor_at θ φ w.1)]
    have hz2_zp_n : ‖z_2 - z_p‖ ≤ 4 * t + s := by
      have : z_2 - z_p = (z_2 - z_1) + (z_1 - z_p) := by abel
      rw [this]; calc ‖(z_2 - z_1) + (z_1 - z_p)‖ ≤ ‖z_2 - z_1‖ + ‖z_1 - z_p‖ := norm_add_le _ _
        _ ≤ 4 * t + s := by linarith
    have ht_sm : t < r_b / 16 := by linarith [hq_lb, hO2.2]
    have hdist_zp : dist z_p zG₀ < r_b := by
      have htri := dist_triangle z_p z_1 zG₀
      rw [dist_eq_norm, norm_sub_rev] at htri
      linarith [hO2.1]
    have hdist_z2 : dist z_2 zG₀ < r_b := by
      have htri := dist_triangle z_2 z_1 zG₀
      rw [dist_eq_norm] at htri
      linarith [hO2.1, hs_le.trans (min_le_left _ _)]
    have hpr_zp := hrb_sub hdist_zp
    have hpr_z2 := hrb_sub hdist_z2
    refine ⟨hpr_z2.1.1, fun hmem_F => ?_⟩
    rcases hmem_F with ⟨z_r, hzr_K, hEq_r⟩
    have hΨ2 : Ψ z_2 = z_r :=
      hrF_inj hpr_z2.1.2.2.1 (Metric.self_subset_thickening hrF0 _ hzr_K) (hpr_z2.1.2.2.2.1.trans hEq_r.symm)
    rcases hzr_K with ⟨⟨u_r, v_r⟩, ⟨hur, hvr⟩, rfl⟩
    have hdF2_ge : δ_c ^ 2 ≤ dF z_2 := by
      dsimp only [dF, dF0]; rw [hΨ2]
      change δ_c ^ 2 ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_r, v_r))).1 - u_c‖ ^ 2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith [hAret_ge u_r hur]
    have hnF2_le : nF z_2 ≤ 1 := by
      dsimp only [nF]; rw [hΨ2]
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_r, v_r))).2‖ ^ 2 ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith [mem_closedBall_zero_iff.mp hvr, norm_nonneg v_r]
    -- Values at `z_p` (on seam!):
    let α_p : BoundaryS1 := seamParam.symm ⟨(θ_p, φ_p), hp_seam⟩
    have hsp_p : seamParam α_p = ⟨(θ_p, φ_p), hp_seam⟩ := seamParam.apply_symm_apply _
    have hgl_p := hglue α_p (boundaryS1ToD2 w); rw [hsp_p] at hgl_p
    have hΨp : Ψ z_p = euc2ProdToEuc4 (u_c + δ_c • α_p.1, w.1) :=
      hrF_inj hpr_zp.1.2.2.1 (Metric.self_subset_thickening hrF0 _ ⟨(u_c + δ_c • α_p.1, w.1), ⟨hgl_p.1, sphere_subset_closedBall w.2⟩, rfl⟩)
        (hpr_zp.1.2.2.2.1.trans hgl_p.2.symm)
    have hdFp : dF z_p = δ_c ^ 2 := by
      dsimp only [dF, dF0]; rw [hΨp]
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_c + δ_c • α_p.1, w.1))).1 - u_c‖ ^ 2 = δ_c ^ 2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδc0.le,
        norm_eq_one_of_boundaryS1 α_p, mul_one]
    have hnFp : nF z_p = 1 := by
      dsimp only [nF]; rw [hΨp]
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_c + δ_c • α_p.1, w.1))).2‖ ^ 2 = 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_eq_one_of_boundaryS1 w]; norm_num
    have hq_z2 : r2bTorusQ z_2 = ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
      have hvn : ‖(1 + s) • w.1‖ ≤ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
        linarith [hs_le.trans (min_le_right _ _)]
      have hv0 : -4 < ((1 + s) • w.1) 0 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + s) • w.1) (0 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
      have hv1 : -4 < ((1 + s) • w.1) 1 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + s) • w.1) (1 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
      obtain ⟨_, _, hθ_e, hφ_e⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv0 hv1
      simp only [z_2, r2bTorusQ, hθ_e, hφ_e]
    have hq_zp : r2bTorusQ z_p = 1 / 16 := by
      have hv0 : -4 < w.1 0 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (0 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le; linarith [(abs_le.mp this).1]
      have hv1 : -4 < w.1 1 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (1 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le; linarith [(abs_le.mp this).1]
      obtain ⟨_, _, hθ_e, hφ_e⟩ := r2bTorusUnpack_torusThickMap (θ := θ_p) (φ := φ_p) hv0 hv1
      simp only [z_p, r2bTorusQ, hθ_e, hφ_e]; exact hp_seam
    -- Apply strict derivative bounds to `(z_2, z_p)`:
    have hpd := (abs_le.mp (Real.norm_eq_abs _ ▸ hdF_pair hpr_z2.2.1 hpr_zp.2.2.1)).2
    have hpn := (abs_le.mp (Real.norm_eq_abs _ ▸ hnF_pair hpr_z2.2.2.2.1 hpr_zp.2.2.2.2.1)).1
    have hpq := (abs_le.mp (Real.norm_eq_abs _ ▸ hQ_pair hpr_z2.2.2.2.2.2.1 hpr_zp.2.2.2.2.2.2)).2
    rw [hdFp, hdF_eq_qG, ContinuousLinearMap.smul_apply, smul_eq_mul] at hpd
    rw [hnFp] at hpn
    rw [hq_z2, hq_zp] at hpq
    -- Case split `t ≤ s / (B_sl + 1)` vs `t > s / (B_sl + 1)`!
    by_cases hcase : t ≤ s / (B_sl + 1)
    · have hlin_n : fderiv ℝ nF zG₀ (z_2 - z_p) ≥ (3 / 2 : ℝ) * s - B_sl * t := by
        have hsp : z_2 - z_p = s • v_tor_at θ φ w.1 + (z_1 - z_p) := by rw [← hz2_z1]; abel
        rw [hsp, map_add, map_smul, smul_eq_mul]
        have hbd : |fderiv ℝ nF zG₀ (z_1 - z_p)| ≤ ‖fderiv ℝ nF zG₀‖ * (4 * t) := by
          rw [← Real.norm_eq_abs]
          exact ((fderiv ℝ nF zG₀).le_opNorm _).trans (mul_le_mul_of_nonneg_left hz1_zp (norm_nonneg _))
        have h1 := (abs_le.mp hbd).1
        dsimp only [B_sl]; nlinarith [hO1.1]
      have hBt : B_sl * t ≤ s := by
        have := mul_le_mul_of_nonneg_left hcase hBpos.le
        have hfrac : B_sl * (s / (B_sl + 1)) ≤ s := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        exact this.trans hfrac
      have hts : t ≤ s := hcase.trans (div_le_self hs0.le (by linarith))
      nlinarith [hη_20, hpn, hnF2_le, hz2_zp_n]
    · push Not at hcase
      have hts : s < (B_sl + 1) * t := (div_lt_iff₀ (by positivity : 0 < B_sl + 1)).mp hcase
      have ht_pos : 0 < t := lt_trans (by positivity) hcase
      have hdq_lb : (1 / 16 : ℝ) * t - η_err * (4 * t + s) ≤ fderiv ℝ r2bTorusQ zG₀ (z_2 - z_p) := by
        nlinarith [hpq, hq_lb, hz2_zp_n]
      have hdF_ub : dF z_2 - δ_c ^ 2 ≤ -(a_pr / 16) * t + (a_pr + 1) * η_err * (4 * t + s) := by
        nlinarith [hpd, hdq_lb, hz2_zp_n]
      have hsum : 4 * t + s < (4 + B_sl + 1) * t := by linarith
      have hη_mul : (a_pr + 1) * η_err * (4 * t + s) ≤ (a_pr / 128) * t := by
        have h1 : (a_pr + 1) * η_err * (4 * t + s) ≤
            (a_pr + 1) * (a_pr / (128 * (a_pr + 1) * (4 + B_sl + 1))) * ((4 + B_sl + 1) * t) := by
          have ha1 : 0 < a_pr + 1 := by positivity
          have hstep1 : (a_pr + 1) * η_err ≤ (a_pr + 1) * (a_pr / (128 * (a_pr + 1) * (4 + B_sl + 1))) :=
            mul_le_mul_of_nonneg_left hη_a ha1.le
          exact mul_le_mul hstep1 hsum.le (by linarith) (by positivity)
        have h2 : (a_pr + 1) * (a_pr / (128 * (a_pr + 1) * (4 + B_sl + 1))) * ((4 + B_sl + 1) * t) =
            (a_pr / 128) * t := by
          field_simp [show (a_pr + 1 : ℝ) ≠ 0 by positivity, show (4 + B_sl + 1 : ℝ) ≠ 0 by positivity]
        linarith
      nlinarith [hdF_ub, hdF2_ge]
  -- Cover compact `torusPuncturedBdry × BoundaryS1` with finite subcover:
  let S_bdry : Set ((BoundaryS1 × BoundaryS1) × BoundaryS1) := torusPuncturedBdry ×ˢ Set.univ
  have hSbdry_cpt : IsCompact S_bdry := by
    have hcl : IsClosed torusPuncturedBdry :=
      isClosed_eq
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
        continuous_const
    exact hcl.isCompact.prod isCompact_univ
  have hloc_tot : ∀ p₀ : (BoundaryS1 × BoundaryS1) × BoundaryS1,
      ∃ (r_p ε_p : ℝ), 0 < r_p ∧ 0 < ε_p ∧
        (p₀.1 ∈ torusPuncturedBdry →
          ∀ p : (BoundaryS1 × BoundaryS1) × BoundaryS1, dist p p₀ < r_p → p.1 ∈ torusPunctured2D →
            ∀ s : ℝ, 0 < s → s ≤ ε_p →
              torusThickMap p.1.1.1 p.1.2.1 ((1 + s) • p.2.1) ∈ V_G ∧
              G (torusThickMap p.1.1.1 p.1.2.1 ((1 + s) • p.2.1)) ∉ F '' K_ret) := fun p₀ => by
    by_cases h : p₀.1 ∈ torusPuncturedBdry
    · obtain ⟨r_p, ε_p, hrp, hεp, hprop⟩ := hloc_seam p₀ h
      exact ⟨r_p, ε_p, hrp, hεp, fun _ => hprop⟩
    · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun h' => absurd h' h⟩
  choose r_p ε_p hrp0 hεp0 hloc_p using hloc_tot
  obtain ⟨fs, hfs_sub, hfs_cov⟩ := hSbdry_cpt.elim_finite_subcover_image
    (U := fun p₀ => Metric.ball p₀ (r_p p₀)) (fun _ _ => Metric.isOpen_ball)
    (fun p hp => Set.mem_iUnion₂.mpr ⟨p, hp, Metric.mem_ball_self (hrp0 p)⟩)
  let U_seam : Set ((BoundaryS1 × BoundaryS1) × BoundaryS1) := ⋃ p₀ ∈ fs, Metric.ball p₀ (r_p p₀)
  have hUseam_open : IsOpen U_seam := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let ε_near : ℝ := if hne : fs.Nonempty then (fs.image ε_p).min' (hne.image ε_p) else 1
  have hεnear0 : 0 < ε_near := by
    dsimp only [ε_near]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; rintro _ hmem; rcases Finset.mem_image.mp hmem with ⟨p₀, _, rfl⟩; exact hεp0 p₀
    · exact zero_lt_one
  -- Piece 2: compact remainder `K_far := (torusPunctured2D ×ˢ univ) \ U_seam` avoids `F '' K_ret` completely!
  let K_far_dom : Set ((BoundaryS1 × BoundaryS1) × BoundaryS1) := (torusPunctured2D ×ˢ Set.univ) \ U_seam
  have hKfar_cpt : IsCompact K_far_dom := by
    have hP_cl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hP_cl.isCompact.prod isCompact_univ).diff hUseam_open
  let K_far_img : Set Euc4 := (fun p : (BoundaryS1 × BoundaryS1) × BoundaryS1 =>
    torusThickMap p.1.1.1 p.1.2.1 p.2.1) '' K_far_dom
  have hKfar_img_cpt : IsCompact K_far_img :=
    hKfar_cpt.image (s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_subtype_val.comp continuous_snd))))
  have hFKret_cl : IsClosed (F '' K_ret) := (hKret_cpt.image_of_continuousOn (hF_cd.continuousOn.mono hF_dom)).isClosed
  let W_far : Set Euc4 := V_G ∩ G ⁻¹' (F '' K_ret)ᶜ
  have hWfar_open : IsOpen W_far :=
    (hG_cd.continuousOn.mono hrG_sub).isOpen_inter_preimage Metric.isOpen_thickening hFKret_cl.isOpen_compl
  have hKfar_sub : K_far_img ⊆ W_far := by
    rintro _ ⟨⟨⟨θ, φ⟩, w⟩, ⟨⟨hmem, _⟩, hnotU⟩, rfl⟩
    refine ⟨Metric.self_subset_thickening hrG0 _ ⟨((θ, φ), boundaryS1ToD2 w), ⟨hmem, trivial⟩, rfl⟩, ?_⟩
    have hnotB : (θ, φ) ∉ torusPuncturedBdry := fun hb => hnotU (hfs_cov ⟨hb, Set.mem_univ w⟩)
    exact hinter θ φ (boundaryS1ToD2 w) hmem hnotB
  obtain ⟨r_far, hrfar0, hrfar_sub⟩ := hKfar_img_cpt.exists_thickening_subset_open hWfar_open hKfar_sub
  let ε₀ : ℝ := min (min ε_near (r_far / 2)) (min (r_G / 2) 1)
  have hε0_pos : 0 < ε₀ := lt_min (lt_min hεnear0 (by positivity)) (lt_min (by positivity) zero_lt_one)
  refine ⟨ε₀, hε0_pos, fun s hs0 hs_le θ φ hmem w => ?_⟩
  -- Norm of `torusThickMap θ φ ((1+s)•w) - torusThickMap θ φ w` is exactly `(1/4) * s`!
  have hstep_norm : ‖torusThickMap θ.1 φ.1 ((1 + s) • w.1) - torusThickMap θ.1 φ.1 w.1‖ = (1 / 4 : ℝ) * s := by
    have hsq : ‖torusThickMap θ.1 φ.1 ((1 + s) • w.1) - torusThickMap θ.1 φ.1 w.1‖ ^ 2 = ((1 / 4 : ℝ) * s) ^ 2 := by
      have hθ1 := EuclideanSpace.norm_sq_eq θ.1
      have hφ1 := EuclideanSpace.norm_sq_eq φ.1
      have hw1 := EuclideanSpace.norm_sq_eq w.1
      rw [norm_eq_one_of_boundaryS1 θ, one_pow, Fin.sum_univ_two] at hθ1
      rw [norm_eq_one_of_boundaryS1 φ, one_pow, Fin.sum_univ_two] at hφ1
      rw [norm_eq_one_of_boundaryS1 w, one_pow, Fin.sum_univ_two] at hw1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [torusThickMap, euc2ProdToEuc4, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] at hθ1 hφ1 hw1 ⊢
      nlinarith
    nlinarith [norm_nonneg (torusThickMap θ.1 φ.1 ((1 + s) • w.1) - torusThickMap θ.1 φ.1 w.1)]
  have hz_VG : torusThickMap θ.1 φ.1 ((1 + s) • w.1) ∈ V_G := by
    refine Metric.mem_thickening_iff.mpr
      ⟨torusThickMap θ.1 φ.1 w.1, ⟨((θ, φ), boundaryS1ToD2 w), ⟨hmem, trivial⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm, hstep_norm]
    linarith [hs_le.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hnotG : G (torusThickMap θ.1 φ.1 ((1 + s) • w.1)) ∉ G '' modelPuncturedTorus4D := by
    rintro ⟨z_m, hzm_M, hEq_m⟩
    have hzeq := hrG_inj hz_VG (Metric.self_subset_thickening hrG0 _ hzm_M) hEq_m.symm
    rcases hzm_M with ⟨⟨⟨θ', φ'⟩, v'⟩, _, rfl⟩
    have hvn : ‖(1 + s) • w.1‖ = 1 + s := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
    have hv0 : -4 < ((1 + s) • w.1) 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + s) • w.1) (0 : Fin 2)).trans (hvn ▸ (by linarith [hs_le.trans ((min_le_right _ _).trans (min_le_right _ _))] : 1 + s ≤ 2))
      linarith [(abs_le.mp this).1]
    have hv1 : -4 < ((1 + s) • w.1) 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + s) • w.1) (1 : Fin 2)).trans (hvn ▸ (by linarith [hs_le.trans ((min_le_right _ _).trans (min_le_right _ _))] : 1 + s ≤ 2))
      linarith [(abs_le.mp this).1]
    have hv0' : -4 < v'.1 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v'.2); linarith [(abs_le.mp this).1]
    have hv1' : -4 < v'.1 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v'.2); linarith [(abs_le.mp this).1]
    obtain ⟨_, hv_a, _, _⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv0 hv1
    obtain ⟨_, hv_b, _, _⟩ := r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ') hv0' hv1'
    have hveq : (1 + s) • w.1 = v'.1 := by
      have := congrArg r2bTorusUnpackV hzeq; rwa [hv_a, hv_b] at this
    have := congrArg norm hveq
    rw [hvn] at this; linarith [mem_closedBall_zero_iff.mp v'.2]
  refine ⟨hrG_sub hz_VG, ?_⟩
  rintro (hF | hG)
  · by_cases hinU : ((θ, φ), w) ∈ U_seam
    · rcases Set.mem_iUnion₂.mp hinU with ⟨p₀, hp₀_fs, hball⟩
      have hne : fs.Nonempty := ⟨p₀, hp₀_fs⟩
      have hs_p₀ : s ≤ ε_p p₀ := by
        have h1 : s ≤ ε_near := hs_le.trans ((min_le_left _ _).trans (min_le_left _ _))
        dsimp only [ε_near] at h1; rw [dif_pos hne] at h1
        exact h1.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem ε_p hp₀_fs))
      exact (hloc_p p₀ (hfs_sub hp₀_fs).1 ((θ, φ), w) (Metric.mem_ball.mp hball) hmem s hs0 hs_p₀).2 hF
    · have hth : torusThickMap θ.1 φ.1 ((1 + s) • w.1) ∈ Metric.thickening r_far K_far_img := by
        refine Metric.mem_thickening_iff.mpr ⟨torusThickMap θ.1 φ.1 w.1, ⟨((θ, φ), w), ⟨⟨hmem, trivial⟩, hinU⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm, hstep_norm]
        linarith [hs_le.trans ((min_le_left _ _).trans (min_le_right _ _))]
      exact (hrfar_sub hth).2 hF
  · exact hnotG

end TorusCollarAvoidBase

#print axioms bdyV2_torus_collar_avoids_base

end Poincare4DModern.Core
