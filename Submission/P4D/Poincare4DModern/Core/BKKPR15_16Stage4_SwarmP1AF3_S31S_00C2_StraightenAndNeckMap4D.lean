import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00C1_ShiftedGraphPullback4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 00C2: Outer-Slab Avoidance & Neck Pullback
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_00C2_StraightenAndNeckMap4D`)

Self-contained geometric lemmas preparing the shifted straightened neck map:
1. `s31s_straight_fiber_avoids_outerSlab`: elementary 3D-vs-2D derivative proof showing the
   straightened fiber `F₀ (x₀, w)` (`‖w‖ < 1 + 2 * ε_1`) NEVER hits `C.scaledEmbed '' v0ModelOuterSlab`.
2. `s31s_neck_bdy_mem_outerSlab`: points on the neck boundary `|q.1 2| = 1/2` land in `v0ModelOuterSlab`.
3. `s31s_neck_pullback_smooth_immersion`: pulls back any smooth injective immersion `γ : W → M`
   landing inside the open contraction neck to a `ContDiffOn ℝ ∞` injective immersion
   `q_v : W → {q : SphereS2 | |q.1 2| < 1/2}`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section S31SNeckImmersion

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

/-- Any three vectors in `Euc 2` satisfy a nontrivial linear relation. -/
private lemma s31s_euc2_three_linDep (w₀ w₁ w₂ : Euc 2) :
    ∃ c₀ c₁ c₂ : ℝ, (c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₀ • w₀ + c₁ • w₁ + c₂ • w₂ = 0 := by
  let d₀ := w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0
  let d₁ := w₂ 0 * w₀ 1 - w₂ 1 * w₀ 0
  let d₂ := w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0
  by_cases hd : d₀ ≠ 0 ∨ d₁ ≠ 0 ∨ d₂ ≠ 0
  · refine ⟨d₀, d₁, d₂, hd, ?_⟩
    ext i; fin_cases i <;> simp [d₀, d₁, d₂] <;> ring
  · push Not at hd
    by_cases h0 : w₀ 0 ≠ 0
    · refine ⟨-w₁ 0, w₀ 0, 0, Or.inr (Or.inl h0), ?_⟩
      ext i; fin_cases i
      · simp; ring
      · simp; linarith [hd.2.2]
    · by_cases h1 : w₀ 1 ≠ 0
      · refine ⟨-w₁ 1, w₀ 1, 0, Or.inr (Or.inl h1), ?_⟩
        ext i; fin_cases i
        · simp; linarith [hd.2.2]
        · simp; ring
      · push Not at h0 h1
        refine ⟨1, 0, 0, Or.inl one_ne_zero, ?_⟩
        ext i; fin_cases i <;> simp [h0, h1]

/-- **Outer-Slab Avoidance on the Straightened Fiber (`s31s_straight_fiber_avoids_outerSlab`)**:
If regular injective `F₀` straightens `C.scaledEmbed '' v0ModelNeckAndSlab` to `{u = x₀}`,
then `F₀ (x₀, w)` (`‖w‖ < 1 + 2 * ε_1`) NEVER lands in the 3D outer slab `C.scaledEmbed '' v0ModelOuterSlab`. -/
theorem s31s_straight_fiber_avoids_outerSlab
    {K_obs : Set M} {b_B : FramedDiskBoundary M K_obs}
    (C : SmoothChart4D M K)
    (MB0 : SmoothCap4D b_B)
    (hMB0_collar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      MB0.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p))
    {F₀ : Euc4 → M} {U_F0 : Set Euc4}
    (hF0_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₀ U_F0)
    (hF0_bij : ∀ z ∈ U_F0, Function.Bijective (fderiv ℝ (chartAt Euc4 (F₀ z) ∘ F₀) z))
    (hF0_inj : Set.InjOn F₀ U_F0)
    {A_ret : Set (Euc 2)} {x₀ : Euc 2} {r_box ε_1 : ℝ}
    (hrbox0 : 0 < r_box)
    (hBall_A : Metric.closedBall x₀ r_box ⊆ A_ret)
    (hDom_sub : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_1)) ⊆ U_F0)
    (hGraph0 : ∀ u ∈ A_ret, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_1 →
      (F₀ (euc2ProdToEuc4 (u, v)) ∈ C.scaledEmbed '' v0ModelNeckAndSlab ↔ u = x₀))
    {w₀ : Euc 2} (hw₀ : ‖w₀‖ < 1 + 2 * ε_1) :
    F₀ (euc2ProdToEuc4 (x₀, w₀)) ∉ C.scaledEmbed '' v0ModelOuterSlab := by
  rintro ⟨_, ⟨p₀, ⟨hp₀_u, hp₀_v1⟩, rfl⟩, hEq⟩
  let U_loc : Set Euc4 := euc2ProdToEuc4 '' (Metric.ball x₀ r_box ×ˢ Metric.ball (0 : Euc 2) (1 + 2 * ε_1))
  have hUloc_sub : U_loc ⊆ U_F0 := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact hDom_sub ⟨(u, v), ⟨hBall_A (Metric.ball_subset_closedBall hu), Metric.ball_subset_closedBall hv⟩, rfl⟩
  have hUloc_open : IsOpen U_loc := by
    have heq : U_loc = euc4ToEuc2Prod ⁻¹' (Metric.ball x₀ r_box ×ˢ Metric.ball (0 : Euc 2) (1 + 2 * ε_1)) := by
      ext z; constructor
      · rintro ⟨⟨u, v⟩, h, rfl⟩; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h
      · intro h; exact ⟨euc4ToEuc2Prod z, h, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    rw [heq]; exact (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage continuous_euc4ToEuc2Prod
  obtain ⟨F_inv, hIm_open, hFinv_cd, hFinv_left, hFinv_right⟩ :=
    s31s_exists_open_localInv hUloc_open (hF0_cd.mono hUloc_sub)
      (fun z hz => hF0_bij z (hUloc_sub hz)) (hF0_inj.mono hUloc_sub)
  have hW1_open : IsOpen (MB0.disc.extMap ⁻¹' (F₀ '' U_loc)) :=
    hIm_open.preimage MB0.disc.contMDiff_extMap.continuous
  have hp0_in_W1 : handleToEuc4 p₀ ∈ MB0.disc.extMap ⁻¹' (F₀ '' U_loc) := by
    change MB0.disc.extMap (handleToEuc4 p₀) ∈ F₀ '' U_loc
    rw [MB0.disc.extMap_eq, hMB0_collar p₀ hp₀_u, hEq]
    exact ⟨euc2ProdToEuc4 (x₀, w₀), ⟨(x₀, w₀), ⟨Metric.mem_ball_self hrbox0, mem_ball_zero_iff.mpr hw₀⟩, rfl⟩, rfl⟩
  obtain ⟨ρ, hρ0, hρ_sub⟩ := Metric.isOpen_iff.mp hW1_open _ hp0_in_W1
  let t_s : ℝ := min (1 / 4) (ρ / 4)
  have hts0 : 0 < t_s := lt_min (by norm_num) (by positivity)
  have hts_lt : t_s < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let u₀ : Euc 2 := p₀.1.1
  let v₀ : Euc 2 := p₀.2.1
  have hu0_pos : 0 < ‖u₀‖ := by linarith only [hp₀_u]
  have hu0_le1 : ‖u₀‖ ≤ 1 := mem_closedBall_zero_iff.mp p₀.1.2
  have hv0_le1 : ‖v₀‖ ≤ 1 := mem_closedBall_zero_iff.mp p₀.2.2
  let lam : ℝ := 1 + t_s * (3 / (4 * ‖u₀‖) - 1)
  have hlam_pos : 0 < lam := by
    have h1 : 3 / (4 * ‖u₀‖) ≥ 3 / 4 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hu0_le1]
    dsimp only [lam]; nlinarith only [h1, hts0, hts_lt]
  let u₁ : Euc 2 := lam • u₀
  let v₁ : Euc 2 := (1 - t_s) • v₀
  have hu1_norm : ‖u₁‖ = (1 - t_s) * ‖u₀‖ + t_s * (3 / 4) := by
    change ‖lam • u₀‖ = _
    rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
    dsimp only [lam]; field_simp [hu0_pos.ne']; ring
  have hu1_gt : 1 / 2 < ‖u₁‖ := by rw [hu1_norm]; nlinarith only [hp₀_u, hts0, hts_lt]
  have hu1_lt : ‖u₁‖ < 1 := by rw [hu1_norm]; nlinarith only [hu0_le1, hts0, hts_lt]
  have hv1_lt : ‖v₁‖ < 1 := by
    change ‖(1 - t_s) • v₀‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (by linarith only [hts_lt])]
    nlinarith only [hv0_le1, hts0, hts_lt, norm_nonneg v₀]
  have hv1_c1 : v₁ 1 = 0 := by simp [v₁, PiLp.smul_apply, v₀, hp₀_v1]
  let p₁ : StandardHandle := (⟨u₁, mem_closedBall_zero_iff.mpr hu1_lt.le⟩, ⟨v₁, mem_closedBall_zero_iff.mpr hv1_lt.le⟩)
  let z₁ : Euc4 := handleToEuc4 p₁
  have hz1_W1 : z₁ ∈ MB0.disc.extMap ⁻¹' (F₀ '' U_loc) := by
    apply hρ_sub; rw [Metric.mem_ball, dist_eq_norm]
    have hdu : ‖u₁ - u₀‖ ≤ t_s / 4 := by
      have heq : u₁ - u₀ = (t_s * (3 / (4 * ‖u₀‖) - 1)) • u₀ := by dsimp only [u₁, lam]; module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hts0]
      have hmul : |3 / (4 * ‖u₀‖) - 1| * ‖u₀‖ = |3 / 4 - ‖u₀‖| := by
        calc |3 / (4 * ‖u₀‖) - 1| * ‖u₀‖ = |3 / (4 * ‖u₀‖) - 1| * |‖u₀‖| := by rw [abs_of_pos hu0_pos]
          _ = |(3 / (4 * ‖u₀‖) - 1) * ‖u₀‖| := (abs_mul _ _).symm
          _ = |3 / 4 - ‖u₀‖| := by congr 1; field_simp [hu0_pos.ne']
      rw [mul_assoc, hmul]
      have hab : |3 / 4 - ‖u₀‖| ≤ 1 / 4 := abs_le.mpr ⟨by linarith only [hu0_le1], by linarith only [hp₀_u]⟩
      nlinarith only [hab, hts0]
    have hdv : ‖v₁ - v₀‖ ≤ t_s := by
      have heq : v₁ - v₀ = (-t_s) • v₀ := by dsimp only [v₁]; module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hts0]; nlinarith only [hv0_le1, hts0]
    have hsq : ‖z₁ - handleToEuc4 p₀‖ ^ 2 = ‖u₁ - u₀‖ ^ 2 + ‖v₁ - v₀‖ ^ 2 := by
      rw [v0_euc4_norm_sq_split]
      have hf : euc4FstCLM (z₁ - handleToEuc4 p₀) = u₁ - u₀ := by ext i; fin_cases i <;> rfl
      have hs : euc4SndCLM (z₁ - handleToEuc4 p₀) = v₁ - v₀ := by ext i; fin_cases i <;> rfl
      rw [hf, hs]
    have hts_ρ : t_s ≤ ρ / 4 := min_le_right _ _
    nlinarith only [hsq, hdu, hdv, hts0, hts_ρ, hρ0, norm_nonneg (z₁ - handleToEuc4 p₀),
      norm_nonneg (u₁ - u₀), norm_nonneg (v₁ - v₀)]
  let G : Euc4 → Euc4 := F_inv ∘ MB0.disc.extMap
  have hG_at : ContDiffAt ℝ ∞ G z₁ := contMDiffAt_iff_contDiffAt.mp
    ((hFinv_cd.contMDiffAt (hIm_open.mem_nhds hz1_W1)).comp z₁ (MB0.disc.contMDiff_extMap z₁))
  have hG_diff : DifferentiableAt ℝ G z₁ := hG_at.differentiableAt (by simp)
  have hG_inj : Function.Injective (fderiv ℝ G z₁) := by
    let e := chartAt Euc4 (MB0.disc.extMap z₁)
    have hGz1_U : G z₁ ∈ U_loc := by
      rcases hz1_W1 with ⟨z, hzU, hzEq⟩
      change F_inv (MB0.disc.extMap z₁) ∈ U_loc; rw [← hzEq, hFinv_left z hzU]; exact hzU
    have hF0_Gz1 : F₀ (G z₁) = MB0.disc.extMap z₁ := hFinv_right _ hz1_W1
    have he_F0_diff : DifferentiableAt ℝ (e ∘ F₀) (G z₁) := by
      have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (F₀ (G z₁)) := by
        rw [hF0_Gz1]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp (he_at.comp (G z₁)
        ((hF0_cd.mono hUloc_sub).contMDiffAt (hUloc_open.mem_nhds hGz1_U)))).differentiableAt (by simp)
    have hev : (e ∘ F₀) ∘ G =ᶠ[𝓝 z₁] e ∘ MB0.disc.extMap := by
      filter_upwards [hW1_open.mem_nhds hz1_W1] with z hz
      change e (F₀ (F_inv (MB0.disc.extMap z))) = e (MB0.disc.extMap z)
      rw [hFinv_right _ hz]
    have hcomp : (fderiv ℝ (e ∘ F₀) (G z₁)).comp (fderiv ℝ G z₁) = fderiv ℝ (e ∘ MB0.disc.extMap) z₁ := by
      rw [← hev.fderiv_eq]; exact (he_F0_diff.hasFDerivAt.comp z₁ hG_diff.hasFDerivAt).fderiv.symm
    have hbij : Function.Bijective (fderiv ℝ (e ∘ MB0.disc.extMap) z₁) := MB0.bij_fderiv p₁
    intro a b hab
    apply hbij.1; rw [← hcomp]; simp [hab]
  let ei (i : Fin 4) : Euc4 := WithLp.toLp 2 fun j : Fin 4 => if j = i then (1 : ℝ) else 0
  have hei_norm (i : Fin 4) : ‖ei i‖ = 1 := by
    have hsq : ‖ei i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; fin_cases i <;> simp [ei]
    nlinarith only [hsq, norm_nonneg (ei i)]
  have hfst_le (z : Euc4) : ‖euc4FstCLM z‖ ≤ ‖z‖ := by
    have h := v0_euc4_norm_sq_split z
    nlinarith only [h, norm_nonneg z, norm_nonneg (euc4FstCLM z), sq_nonneg ‖euc4SndCLM z‖]
  have hsnd_le (z : Euc4) : ‖euc4SndCLM z‖ ≤ ‖z‖ := by
    have h := v0_euc4_norm_sq_split z
    nlinarith only [h, norm_nonneg z, norm_nonneg (euc4SndCLM z), sq_nonneg ‖euc4FstCLM z‖]
  have hker (i : Fin 4) (hi3 : i ≠ 3) : euc4FstCLM (fderiv ℝ G z₁ (ei i)) = 0 := by
    have hconst : (fun t : ℝ => euc4FstCLM (G (z₁ + t • ei i))) =ᶠ[𝓝 (0 : ℝ)] fun _ => x₀ := by
      obtain ⟨r₁, hr₁0, hr₁_sub⟩ := Metric.isOpen_iff.mp hW1_open z₁ hz1_W1
      let ε_t : ℝ := min r₁ (min (min (‖u₁‖ - 1 / 2) (1 - ‖u₁‖)) (1 - ‖v₁‖)) / 2
      have hεt0 : 0 < ε_t := half_pos (lt_min hr₁0 (lt_min (lt_min (by linarith only [hu1_gt])
        (by linarith only [hu1_lt])) (by linarith only [hv1_lt])))
      have hε_r1 : ε_t ≤ r₁ := by
        have hle := min_le_left r₁ (min (min (‖u₁‖ - 1 / 2) (1 - ‖u₁‖)) (1 - ‖v₁‖))
        dsimp only [ε_t]; linarith only [hle, hr₁0]
      have hε_le_u1 : ε_t ≤ (‖u₁‖ - 1 / 2) / 2 := by
        have hle := ((min_le_right r₁ (min (min (‖u₁‖ - 1 / 2) (1 - ‖u₁‖)) (1 - ‖v₁‖))).trans
          (min_le_left _ _)).trans (min_le_left _ _)
        dsimp only [ε_t]; linarith only [hle]
      have hε_le_u2 : ε_t ≤ (1 - ‖u₁‖) / 2 := by
        have hle := ((min_le_right r₁ (min (min (‖u₁‖ - 1 / 2) (1 - ‖u₁‖)) (1 - ‖v₁‖))).trans
          (min_le_left _ _)).trans (min_le_right _ _)
        dsimp only [ε_t]; linarith only [hle]
      have hε_le_v : ε_t ≤ (1 - ‖v₁‖) / 2 := by
        have hle := (min_le_right r₁ (min (min (‖u₁‖ - 1 / 2) (1 - ‖u₁‖)) (1 - ‖v₁‖))).trans (min_le_right _ _)
        dsimp only [ε_t]; linarith only [hle]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hεt0] with t ht
      have hta : |t| < ε_t := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hz_dist : ‖(z₁ + t • ei i) - z₁‖ = |t| := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hei_norm i, mul_one]
      have hmem_W1 : z₁ + t • ei i ∈ MB0.disc.extMap ⁻¹' (F₀ '' U_loc) :=
        hr₁_sub (by rw [Metric.mem_ball, dist_eq_norm, hz_dist]; exact lt_of_lt_of_le hta hε_r1)
      have hz1_fst : euc4FstCLM z₁ = u₁ := by ext j; fin_cases j <;> rfl
      have hz1_snd : euc4SndCLM z₁ = v₁ := by ext j; fin_cases j <;> rfl
      have hfst_d : ‖euc4FstCLM (z₁ + t • ei i) - u₁‖ ≤ |t| := by
        rw [← hz1_fst, ← map_sub, ← hz_dist]; exact hfst_le _
      have hsnd_d : ‖euc4SndCLM (z₁ + t • ei i) - v₁‖ ≤ |t| := by
        rw [← hz1_snd, ← map_sub, ← hz_dist]; exact hsnd_le _
      have hu_ge : 1 / 2 ≤ ‖euc4FstCLM (z₁ + t • ei i)‖ := by
        have htri := norm_sub_norm_le u₁ (euc4FstCLM (z₁ + t • ei i))
        rw [norm_sub_rev] at htri; linarith only [htri, hfst_d, hta, hε_le_u1, hu1_gt]
      have hu_le : ‖euc4FstCLM (z₁ + t • ei i)‖ ≤ 1 := by
        have htri := norm_add_le (euc4FstCLM (z₁ + t • ei i) - u₁) u₁
        rw [sub_add_cancel] at htri; linarith only [htri, hfst_d, hta, hε_le_u2, hu1_lt]
      have hv_le : ‖euc4SndCLM (z₁ + t • ei i)‖ ≤ 1 := by
        have htri := norm_add_le (euc4SndCLM (z₁ + t • ei i) - v₁) v₁
        rw [sub_add_cancel] at htri; linarith only [htri, hsnd_d, hta, hε_le_v, hv1_lt]
      have hv_c1 : (euc4SndCLM (z₁ + t • ei i)) 1 = 0 := by
        change (z₁ + t • ei i) 3 = 0
        have hz13 : z₁ 3 = 0 := hv1_c1
        have hei3 : (ei i) 3 = 0 := by change (if (3 : Fin 4) = i then (1 : ℝ) else 0) = 0; simp [hi3.symm]
        simp [PiLp.add_apply, PiLp.smul_apply, hz13, hei3]
      let p_t : StandardHandle :=
        (⟨euc4FstCLM (z₁ + t • ei i), mem_closedBall_zero_iff.mpr hu_le⟩,
         ⟨euc4SndCLM (z₁ + t • ei i), mem_closedBall_zero_iff.mpr hv_le⟩)
      have hpt_eq : handleToEuc4 p_t = z₁ + t • ei i := euc2ProdToEuc4_euc4ToEuc2Prod _
      have hmem_NS : MB0.disc.extMap (z₁ + t • ei i) ∈ C.scaledEmbed '' v0ModelNeckAndSlab := by
        rw [← hpt_eq, MB0.disc.extMap_eq, hMB0_collar p_t hu_ge]
        exact ⟨swarmModelMeridianB.framing p_t, Or.inr ⟨p_t, ⟨hu_ge, hv_c1⟩, rfl⟩, rfl⟩
      have hG_in : G (z₁ + t • ei i) ∈ U_loc := by
        rcases hmem_W1 with ⟨z, hzU, hzEq⟩
        change F_inv (MB0.disc.extMap (z₁ + t • ei i)) ∈ U_loc; rw [← hzEq, hFinv_left z hzU]; exact hzU
      rcases hG_in with ⟨⟨u, v⟩, ⟨hu_b, hv_b⟩, hG_uv⟩
      have hF0_NS : F₀ (euc2ProdToEuc4 (u, v)) ∈ C.scaledEmbed '' v0ModelNeckAndSlab := by
        rw [hG_uv]; exact (hFinv_right _ hmem_W1).symm ▸ hmem_NS
      have hu_eq : u = x₀ := (hGraph0 u (hBall_A (Metric.ball_subset_closedBall hu_b)) v
        (mem_closedBall_zero_iff.mp (Metric.ball_subset_closedBall hv_b))).mp hF0_NS
      rw [← hG_uv, ← hu_eq]; ext j; fin_cases j <;> rfl
    have hcurve : HasDerivAt (fun t : ℝ => z₁ + t • ei i) (ei i) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => z₁ + t • ei i) (0 + (1 : ℝ) • ei i) 0 :=
        (hasDerivAt_const (0 : ℝ) z₁).add ((hasDerivAt_id (0 : ℝ)).smul_const (ei i))
      simpa only [zero_add, one_smul] using h1
    have hcomp_d : HasDerivAt (fun t : ℝ => euc4FstCLM (G (z₁ + t • ei i)))
        (euc4FstCLM (fderiv ℝ G z₁ (ei i))) 0 := by
      have hG0 : HasFDerivAt G (fderiv ℝ G z₁) (z₁ + (0 : ℝ) • ei i) := by
        rw [zero_smul, add_zero]; exact hG_diff.hasFDerivAt
      exact euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 (hG0.comp_hasDerivAt 0 hcurve)
    have h0_d : HasDerivAt (fun t : ℝ => euc4FstCLM (G (z₁ + t • ei i))) 0 0 :=
      (hasDerivAt_const (0 : ℝ) x₀).congr_of_eventuallyEq hconst
    exact hcomp_d.unique h0_d
  obtain ⟨c₀, c₁, c₂, hc_ne, hlin⟩ := s31s_euc2_three_linDep
    (euc4SndCLM (fderiv ℝ G z₁ (ei 0))) (euc4SndCLM (fderiv ℝ G z₁ (ei 1))) (euc4SndCLM (fderiv ℝ G z₁ (ei 2)))
  let v : Euc4 := c₀ • ei 0 + c₁ • ei 1 + c₂ • ei 2
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hc0 : c₀ = 0 := by simpa [v, ei] using congrArg (fun x : Euc4 => x 0) hv0
    have hc1 : c₁ = 0 := by simpa [v, ei] using congrArg (fun x : Euc4 => x 1) hv0
    have hc2 : c₂ = 0 := by simpa [v, ei] using congrArg (fun x : Euc4 => x 2) hv0
    rcases hc_ne with h | h | h <;> contradiction
  have hGv0 : fderiv ℝ G z₁ v = 0 := by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (fderiv ℝ G z₁ v)]
    have hf : euc4FstCLM (fderiv ℝ G z₁ v) = 0 := by
      simp [v, map_add, map_smul, hker 0 (by decide), hker 1 (by decide), hker 2 (by decide)]
    have hs : euc4SndCLM (fderiv ℝ G z₁ v) = 0 := by
      simpa [v, map_add, map_smul] using hlin
    rw [show euc4ToEuc2Prod (fderiv ℝ G z₁ v) = (0, 0) from Prod.ext hf hs]
    ext j; fin_cases j <;> rfl
  exact hv_ne (hG_inj (hGv0.trans (map_zero _).symm))

/-- Points on the neck boundary `|q.1 2| = 1 / 2` map into `C.scaledEmbed '' v0ModelOuterSlab`. -/
lemma s31s_neck_bdy_mem_outerSlab
    {Obs_ref : Set M} (C : SmoothChart4D M K) (S_ref : CInfFramedSphere M Obs_ref)
    (hSref_neck : ∀ q ∈ swarmContractionNeck,
      S_ref.core q = C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (q.1, 0)))
    (hSref_capBdy : ∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ = 1 →
      S_ref.core (swarmContractionCapParam s u) = C.scaledEmbed (swarmModelMeridianB.framing (u, swarmContractionOffset s)))
    {q : SphereS2} (hq : |q.1 2| = 1 / 2) :
    C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (q.1, 0)) ∈ C.scaledEmbed '' v0ModelOuterSlab := by
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hqsq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = 1 := sphereS2_norm_sq_coords q
  have hxy_sq : ‖swarmXY q.1‖ ^ 2 = 3 / 4 := by
    rw [norm_swarmXY_sq]; have : q.1 2 ^ 2 = 1 / 4 := by rw [← sq_abs, hq]; norm_num
    linarith only [hqsq, this]
  let u_vec : Euc 2 := -(2 / Real.sqrt 3) • swarmXY q.1
  have hu_n : ‖u_vec‖ = 1 := by
    have hsq : ‖u_vec‖ ^ 2 = 1 := by
      dsimp only [u_vec]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), mul_pow,
        div_pow, h3sq, hxy_sq]; norm_num
    nlinarith only [hsq, norm_nonneg u_vec]
  let u : ClosedD2 := ⟨u_vec, mem_closedBall_zero_iff.mpr hu_n.le⟩
  let s : Bool := decide (0 ≤ q.1 2)
  have hq_eq : swarmContractionCapParam s u = q := by
    apply Subtype.ext; ext i; fin_cases i
    · change -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) * q.1 0) = q.1 0
      field_simp [h3pos.ne']
    · change -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) * q.1 1) = q.1 1
      field_simp [h3pos.ne']
    · have hz : Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) = 1 / 2 := by
        change Real.sqrt (1 - (3 / 4 : ℝ) * ‖u_vec‖ ^ 2) = 1 / 2
        rw [hu_n, one_pow, mul_one, show (1 - 3 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      dsimp only [swarmContractionCapParam, ContinuousMap.coe_mk, s]
      rcases eq_or_eq_neg_of_abs_eq hq with hp | hn
      · simp [hp, hz]
      · simp [hn, hz]
  rw [← hSref_neck q hq.le, ← hq_eq, hSref_capBdy s u hu_n]
  refine ⟨swarmModelMeridianB.framing (u, swarmContractionOffset s), ⟨(u, swarmContractionOffset s), ?_, rfl⟩, rfl⟩
  refine ⟨by rw [show ‖(u : Euc 2)‖ = 1 from hu_n]; norm_num, ?_⟩
  cases s <;> simp [swarmContractionOffset]

/-- Pull back a smooth injective immersion `γ : W → M` landing inside the open contraction neck
to a `ContDiffOn ℝ ∞` injective immersion `q_v : W → {q : SphereS2 | |q.1 2| < 1/2}`. -/
theorem s31s_neck_pullback_smooth_immersion
    {Obs_ref : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (S_ref : CInfFramedSphere M Obs_ref)
    (hSref_neck : ∀ q ∈ swarmContractionNeck,
      S_ref.core q = C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (q.1, 0)))
    (hSref_reg : ∀ q : SphereS2,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (S_ref.core q) ∘ sphereLocalFramedMap4D S_ref q)
        (euc2ProdToEuc4 (sphereLocalCoord4D q, 0))))
    {γ : Euc 2 → M} {W : Set (Euc 2)} (hW_open : IsOpen W)
    (hγ_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ γ W)
    (hγ_imm : ∀ v ∈ W, Function.Injective (fderiv ℝ (chartAt Euc4 (γ v) ∘ γ) v))
    (hγ_inj : Set.InjOn γ W)
    (hγ_mem : ∀ v ∈ W, ∃ q : SphereS2, |q.1 2| < 1 / 2 ∧
      γ v = C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (q.1, 0))) :
    ∃ q_v : Euc 2 → SphereS2,
      (∀ v ∈ W, |((q_v v).1 2)| < 1 / 2) ∧
      (∀ v ∈ W, γ v = C.scaledEmbed (swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0))) ∧
      ContDiffOn ℝ ∞ (fun v : Euc 2 => (q_v v).1) W ∧
      (∀ v ∈ W, Function.Injective (fderiv ℝ (fun w : Euc 2 => (q_v w).1) v)) ∧
      Set.InjOn q_v W := by
  classical
  let q_v : Euc 2 → SphereS2 := fun v =>
    if hv : v ∈ W then Classical.choose (hγ_mem v hv) else swarmContractionHitPole
  have hqv_lt (v : Euc 2) (hv : v ∈ W) : |((q_v v).1 2)| < 1 / 2 := by
    simp only [q_v, hv, ↓reduceDIte]; exact (Classical.choose_spec (hγ_mem v hv)).1
  have hqv_eq (v : Euc 2) (hv : v ∈ W) :
      γ v = C.scaledEmbed (swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0)) := by
    simp only [q_v, hv, ↓reduceDIte]; exact (Classical.choose_spec (hγ_mem v hv)).2
  have hqv_Sref (v : Euc 2) (hv : v ∈ W) : S_ref.core (q_v v) = γ v :=
    (hSref_neck (q_v v) (hqv_lt v hv).le).trans (hqv_eq v hv).symm
  have hNeck_cpt : IsCompact (swarmContractionNeck : Set SphereS2) :=
    (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs
      continuous_const).isCompact
  have hNeck_inj : Set.InjOn S_ref.core swarmContractionNeck := by
    intro q₁ hq₁ q₂ hq₂ hEq
    rw [hSref_neck q₁ hq₁, hSref_neck q₂ hq₂] at hEq
    have h4 (q : SphereS2) (hq : q ∈ swarmContractionNeck) :
        swarmBlendNeckShifted (1 / 16) (q.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelNeckAndSlab_subset_ball2 (Or.inl ⟨q, hq, rfl⟩)))
    exact s31s_swarmBlendNeckShifted_injOn_neck hq₁ hq₂ (C.scaledEmbed_injOn hR.le (h4 q₁ hq₁) (h4 q₂ hq₂) hEq)
  have hqv_cont : ContinuousOn q_v W := by
    intro v₀ hv₀
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    let K_out : Set SphereS2 := swarmContractionNeck ∩ (Metric.ball (q_v v₀) ε)ᶜ
    have hKout_cpt : IsCompact K_out := hNeck_cpt.inter_right Metric.isOpen_ball.isClosed_compl
    have hIm_cl : IsClosed (S_ref.core '' K_out) := (hKout_cpt.image S_ref.core.continuous).isClosed
    have hv0_not : γ v₀ ∉ S_ref.core '' K_out := by
      rintro ⟨q, ⟨hqN, hqOut⟩, hqEq⟩
      have heq : q = q_v v₀ := hNeck_inj hqN (hqv_lt v₀ hv₀).le (hqEq.trans (hqv_Sref v₀ hv₀).symm)
      exact hqOut (heq ▸ Metric.mem_ball_self hε)
    have hpre_open : IsOpen (W ∩ γ ⁻¹' (S_ref.core '' K_out)ᶜ) :=
      hγ_cd.continuousOn.isOpen_inter_preimage hW_open hIm_cl.isOpen_compl
    have hnhds : W ∩ γ ⁻¹' (S_ref.core '' K_out)ᶜ ∈ 𝓝[W] v₀ :=
      nhdsWithin_le_nhds (hpre_open.mem_nhds ⟨hv₀, hv0_not⟩)
    filter_upwards [hnhds] with v hv
    by_contra hnot
    exact hv.2 ⟨q_v v, ⟨(hqv_lt v hv.1).le, hnot⟩, hqv_Sref v hv.1⟩
  have hqv_cd : ContDiffOn ℝ ∞ (fun v : Euc 2 => (q_v v).1) W := by
    intro v₀ hv₀
    let q₀ := q_v v₀
    let e := chartAt Euc4 (S_ref.core q₀)
    let locS := sphereLocalFramedMap4D S_ref q₀
    have hparam_cd : ContDiff ℝ ∞ (sphereLocalParam4D q₀) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinusOriented
    have hlocS_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ locS :=
      S_ref.contMDiff_extMap.comp
        ((hparam_cd.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).prodMk
          (contDiff_snd.comp contDiff_euc4ToEuc2Prod)).contMDiff
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D q₀, 0)
    have hloc_z0 : locS z₀ = S_ref.core q₀ := by
      dsimp only [locS, sphereLocalFramedMap4D, z₀]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
      exact S_ref.extMap_eq q₀ ⟨0, mem_closedBall_self zero_le_one⟩
    have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (locS z₀) := by
      rw [hloc_z0]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hg_cd : ContDiffAt ℝ ∞ (e ∘ locS) z₀ := contMDiffAt_iff_contDiffAt.mp (he_at.comp z₀ (hlocS_sm z₀))
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ locS) z₀).toLinearMap (hSref_reg q₀)).toContinuousLinearEquiv
    have hL_fd : HasFDerivAt (e ∘ locS) (L : Euc4 →L[ℝ] Euc4) z₀ := by
      have : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ locS) z₀ := ContinuousLinearMap.ext fun _ => rfl
      rw [this]; exact (hg_cd.differentiableAt (by simp)).hasFDerivAt
    let ph := hg_cd.toOpenPartialHomeomorph (e ∘ locS) hL_fd (by simp)
    have hz0_src : z₀ ∈ ph.source := hg_cd.mem_toOpenPartialHomeomorph_source hL_fd (by simp)
    have hph_coe : ∀ z, ph z = e (locS z) := fun z => congrFun (hg_cd.toOpenPartialHomeomorph_coe hL_fd (by simp)) z
    have hsymm_cd : ContDiffAt ℝ ∞ ph.symm (e (locS z₀)) := hg_cd.to_localInverse hL_fd (by simp)
    let uCoord : SphereS2 → Euc 2 := fun q => if 0 ≤ q₀.1 2 then sphereUPlus q else sphereUMinus q
    have huCoord_cont : ContinuousAt uCoord q₀ := by
      dsimp only [uCoord]; split_ifs with h0
      · have hpos : 1 + q₀.1 2 ≠ 0 := by linarith only [(abs_lt.mp (hqv_lt v₀ hv₀)).1]
        have hc0 : ContinuousAt (fun q : SphereS2 => q.1 0 / (1 + q.1 2)) q₀ :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val).continuousAt.div
            (continuousAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).continuousAt) hpos
        have hc1 : ContinuousAt (fun q : SphereS2 => q.1 1 / (1 + q.1 2)) q₀ :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_subtype_val).continuousAt.div
            (continuousAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).continuousAt) hpos
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp
          (continuousAt_pi.mpr fun i => by fin_cases i; exact hc0; exact hc1)
      · have hpos : 1 - q₀.1 2 ≠ 0 := by linarith only [(abs_lt.mp (hqv_lt v₀ hv₀)).2]
        have hc0 : ContinuousAt (fun q : SphereS2 => q.1 0 / (1 - q.1 2)) q₀ :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val).continuousAt.div
            (continuousAt_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).continuousAt) hpos
        have hc1 : ContinuousAt (fun q : SphereS2 => -(q.1 1 / (1 - q.1 2))) q₀ :=
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_subtype_val).continuousAt.div
            (continuousAt_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).continuousAt) hpos).neg
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp
          (continuousAt_pi.mpr fun i => by fin_cases i; exact hc0; exact hc1)
    have huCoord_0 : uCoord q₀ = sphereLocalCoord4D q₀ := by
      by_cases h0 : 0 ≤ q₀.1 2 <;> simp [uCoord, sphereLocalCoord4D, sphereUPlus, sphereUMinus, h0]
    have huCoord_param (q : SphereS2) (hq : |q.1 2| < 1 / 2) : sphereLocalParam4D q₀ (uCoord q) = q.1 := by
      by_cases h0 : 0 ≤ q₀.1 2
      · simp only [sphereLocalParam4D, uCoord, h0, ↓reduceIte]
        exact sphereS2HemispherePlus_uPlus (by linarith only [(abs_lt.mp hq).1])
      · simp only [sphereLocalParam4D, uCoord, h0, ↓reduceIte]
        exact sphereS2HemisphereMinusOriented_uMinus (by linarith only [(abs_lt.mp hq).2])
    have heγ_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (γ v₀) := by
      rw [← hqv_Sref v₀ hv₀]
      exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have heγ_cd : ContDiffAt ℝ ∞ (e ∘ γ) v₀ :=
      contMDiffAt_iff_contDiffAt.mp (heγ_at.comp v₀ (hγ_cd.contMDiffAt (hW_open.mem_nhds hv₀)))
    have hcomp_cd : ContDiffAt ℝ ∞ (fun v : Euc 2 => sphereLocalParam4D q₀ (euc4FstCLM (ph.symm (e (γ v))))) v₀ := by
      have h1 : ContDiffAt ℝ ∞ (fun v : Euc 2 => ph.symm (e (γ v))) v₀ := by
        have hEq0 : e (γ v₀) = e (locS z₀) := by rw [hloc_z0, hqv_Sref v₀ hv₀]
        exact (hEq0 ▸ hsymm_cd).comp (f := e ∘ γ) v₀ heγ_cd
      exact hparam_cd.contDiffAt.comp v₀ (euc4FstCLM.contDiff.contDiffAt.comp v₀ h1)
    have hcont_u : ContinuousAt (fun v : Euc 2 => uCoord (q_v v)) v₀ :=
      ContinuousAt.comp (g := uCoord) (f := q_v) huCoord_cont (hqv_cont.continuousAt (hW_open.mem_nhds hv₀))
    have hcont_z : ContinuousAt (fun v : Euc 2 => euc2ProdToEuc4 (uCoord (q_v v), 0)) v₀ :=
      euc2ProdToEuc4CLM.continuous.continuousAt.comp (hcont_u.prodMk continuousAt_const)
    have hev_eq : (fun v : Euc 2 => (q_v v).1) =ᶠ[𝓝 v₀]
        (fun v : Euc 2 => sphereLocalParam4D q₀ (euc4FstCLM (ph.symm (e (γ v))))) := by
      filter_upwards [hW_open.mem_nhds hv₀,
        hcont_z.preimage_mem_nhds (ph.open_source.mem_nhds (by rwa [huCoord_0]))] with v hv hz_src
      have hloc_v : locS (euc2ProdToEuc4 (uCoord (q_v v), 0)) = γ v := by
        dsimp only [locS, sphereLocalFramedMap4D]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, huCoord_param (q_v v) (hqv_lt v hv)]
        exact (S_ref.extMap_eq (q_v v) ⟨0, mem_closedBall_self zero_le_one⟩).trans (hqv_Sref v hv)
      have hph_inv : ph.symm (e (γ v)) = euc2ProdToEuc4 (uCoord (q_v v), 0) := by
        rw [← hloc_v, ← hph_coe]; exact ph.left_inv hz_src
      rw [hph_inv]
      have hf : euc4FstCLM (euc2ProdToEuc4 (uCoord (q_v v), 0)) = uCoord (q_v v) := by ext i; fin_cases i <;> rfl
      rw [hf, huCoord_param (q_v v) (hqv_lt v hv)]
    exact (hcomp_cd.congr_of_eventuallyEq hev_eq).contDiffWithinAt
  refine ⟨q_v, hqv_lt, hqv_eq, hqv_cd, fun v₀ hv₀ => ?_, fun v₁ hv₁ v₂ hv₂ hqEq => ?_⟩
  · let e := chartAt Euc4 (γ v₀)
    have hq_diff : DifferentiableAt ℝ (fun v : Euc 2 => (q_v v).1) v₀ :=
      (hqv_cd.contDiffAt (hW_open.mem_nhds hv₀)).differentiableAt (by simp)
    have heS_diff : DifferentiableAt ℝ (e ∘ S_ref.extMap) ((q_v v₀).1, 0) := by
      have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (S_ref.extMap ((q_v v₀).1, 0)) := by
        have h1 : S_ref.extMap ((q_v v₀).1, 0) = γ v₀ :=
          (S_ref.extMap_eq (q_v v₀) ⟨0, mem_closedBall_self zero_le_one⟩).trans (hqv_Sref v₀ hv₀)
        rw [h1]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp (he_at.comp ((q_v v₀).1, 0) (S_ref.contMDiff_extMap _))).differentiableAt (by simp)
    have hpair_diff : HasFDerivAt (fun v : Euc 2 => ((q_v v).1, (0 : Euc 2)))
        ((fderiv ℝ (fun v : Euc 2 => (q_v v).1) v₀).prod (0 : Euc 2 →L[ℝ] Euc 2)) v₀ :=
      hq_diff.hasFDerivAt.prodMk (hasFDerivAt_const (0 : Euc 2) v₀)
    have hev : (e ∘ S_ref.extMap) ∘ (fun v : Euc 2 => ((q_v v).1, (0 : Euc 2))) =ᶠ[𝓝 v₀] e ∘ γ := by
      filter_upwards [hW_open.mem_nhds hv₀] with v hv
      change e (S_ref.extMap ((q_v v).1, 0)) = e (γ v)
      rw [S_ref.extMap_eq (q_v v) ⟨0, mem_closedBall_self zero_le_one⟩]
      change e (S_ref.core (q_v v)) = e (γ v)
      rw [hqv_Sref v hv]
    have hcomp := (heS_diff.hasFDerivAt.comp v₀ hpair_diff).fderiv
    rw [hev.fderiv_eq] at hcomp
    intro a b hab
    apply hγ_imm v₀ hv₀
    change (fderiv ℝ (e ∘ γ) v₀) a = (fderiv ℝ (e ∘ γ) v₀) b
    rw [hcomp]; simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hab]
  · apply hγ_inj hv₁ hv₂; rw [hqv_eq v₁ hv₁, hqv_eq v₂ hv₂, hqEq]

end S31SNeckImmersion

#print axioms s31s_straight_fiber_avoids_outerSlab
#print axioms s31s_neck_bdy_mem_outerSlab
#print axioms s31s_neck_pullback_smooth_immersion

end Poincare4DModern.Core
