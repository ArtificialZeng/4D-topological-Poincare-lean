import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_01A2_NormalFrameBlend4D

/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 01A3: Global Normal-Matched Family
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_01A3_NormalMatchedFamily4D`)

Assembles `S31SNormalMatchedFamily` and `s31s_build_normal_matched_family` from `01A1` + `01A2`,
plus the reusable compact parameter-threshold lemma `s31s_exists_small_param_in_open`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Classical

section S31SNormalMatchedFamilySec

/-- Compact parameter-threshold lemma: if `f : ℝ × X → Y` is continuous on `Icc 0 ρ₀ ×ˢ K_X` with
compact `K_X` and maps `{0} ×ˢ K_X` into open `U_Y`, then `∃ ρ₁ ∈ (0, ρ₀]` with
`f '' (Icc 0 ρ₁ ×ˢ K_X) ⊆ U_Y`. -/
theorem s31s_exists_small_param_in_open
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {K_X : Set X} (hK : IsCompact K_X)
    {f : ℝ × X → Y} (hf : ContinuousOn f (Set.Icc 0 ρ₀ ×ˢ K_X))
    {U_Y : Set Y} (hU : IsOpen U_Y) (hf0 : ∀ x ∈ K_X, f (0, x) ∈ U_Y) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ ρ₀ ∧ ∀ ρ, 0 ≤ ρ → ρ ≤ ρ₁ → ∀ x ∈ K_X, f (ρ, x) ∈ U_Y := by
  let S_bad : Set (ℝ × X) := (Set.Icc 0 ρ₀ ×ˢ K_X) ∩ f ⁻¹' U_Yᶜ
  have hSbad_cpt : IsCompact S_bad :=
    (isCompact_Icc.prod hK).of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed (isClosed_Icc.prod hK.isClosed) hU.isClosed_compl)
      Set.inter_subset_left
  by_cases hne : S_bad.Nonempty
  · obtain ⟨q₀, hq₀, hmin⟩ := hSbad_cpt.exists_isMinOn hne continuous_fst.continuousOn
    have hq0_pos : 0 < q₀.1 := by
      rcases eq_or_lt_of_le hq₀.1.1.1 with h0 | hpos
      · exfalso; exact hq₀.2 (by rw [show q₀ = (0, q₀.2) from Prod.ext h0.symm rfl]; exact hf0 q₀.2 hq₀.1.2)
      · exact hpos
    refine ⟨min (q₀.1 / 2) ρ₀, lt_min (half_pos hq0_pos) hρ₀, min_le_right _ _, fun ρ hρ0 hρle x hx => ?_⟩
    by_contra hnot
    have hmem : (ρ, x) ∈ S_bad := ⟨⟨⟨hρ0, hρle.trans (min_le_right _ _)⟩, hx⟩, hnot⟩
    have hle : q₀.1 ≤ ρ := isMinOn_iff.mp hmin (ρ, x) hmem; linarith [min_le_left (q₀.1 / 2) ρ₀]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨ρ₀, hρ₀, le_rfl, fun ρ hρ0 hρle x hx => ?_⟩
    by_contra hnot
    have : (ρ, x) ∈ S_bad := ⟨⟨⟨hρ0, hρle⟩, hx⟩, hnot⟩
    rw [hne] at this; exact this

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

private lemma s31s_euc4Fst_prod (u v : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := by
  ext i; fin_cases i <;> rfl

private lemma s31s_euc4Snd_prod (u v : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := by
  ext i; fin_cases i <;> rfl

private lemma s31s_euc4Fst_handle (p : StandardHandle) : euc4FstCLM (handleToEuc4 p) = p.1.1 :=
  s31s_euc4Fst_prod p.1.1 p.2.1

private lemma s31s_euc4Snd_handle (p : StandardHandle) : euc4SndCLM (handleToEuc4 p) = p.2.1 :=
  s31s_euc4Snd_prod p.1.1 p.2.1

private lemma s31s_euc4_fs (z : Euc4) : euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z := by
  ext i; fin_cases i <;> rfl

private lemma s31s_euc4Fst_eq (z : Euc4) : euc4FstCLM z = (euc4ToEuc2Prod z).1 := by
  ext i; fin_cases i <;> rfl

private lemma s31s_euc4Snd_eq (z : Euc4) : euc4SndCLM z = (euc4ToEuc2Prod z).2 := by
  ext i; fin_cases i <;> rfl

private def s31sEuc4ToEuc2ProdCLM : Euc4 →L[ℝ] (Euc 2 × Euc 2) :=
  euc4FstCLM.prod euc4SndCLM

private lemma s31sEuc4ToEuc2ProdCLM_apply (z : Euc4) : s31sEuc4ToEuc2ProdCLM z = euc4ToEuc2Prod z :=
  Prod.ext (s31s_euc4Fst_eq z) (s31s_euc4Snd_eq z)

/-- Output bundle of `s31s_build_normal_matched_family`: a 1-parameter global `C^∞` family
`G ρ : Euc4 → M` (`0 < ρ ≤ ρ_max`) matching `F_str (x_hit + ρ • w, γ_rad ‖u‖ • (‖u‖⁻¹ • u))` on
`r₄ ≤ ‖u‖ ≤ 1 + SP.δ_σ/4` while staying inside `Set.range S_fin.framing` on ALL of `StandardHandle`. -/
structure S31SNormalMatchedFamily
    (S_fin : CInfFramedSphere M K)
    (F_str : Euc4 → M) (x_hit : Euc 2) (r_str_box ε_punc r₀ : ℝ)
    (γ_punc : Euc 2 → Euc 3) (SP : S31SStereoPunctureData ε_punc r₀ γ_punc) where
  G : ℝ → Euc4 → M
  ρ_max : ℝ
  r₄ : ℝ
  hρmax_pos : 0 < ρ_max
  h2ρmax_lt : 2 * ρ_max < r_str_box
  hr₄_lo : 1 - SP.δ_col < r₄
  hr₄_lt1 : r₄ < 1
  hG_cd : ∀ ρ, 0 < ρ → ρ ≤ ρ_max → ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G ρ)
  hG_joint_cont : ContinuousOn (fun q : ℝ × Euc4 => G q.1 q.2)
    (Set.Icc 0 ρ_max ×ˢ (handleToEuc4 '' (Set.univ : Set StandardHandle)))
  hG_zero : ∀ p : StandardHandle, G 0 (handleToEuc4 p) = S_fin.extMap (SP.σ p.1.1, 0)
  hG_core : ∀ ρ, 0 < ρ → ρ ≤ ρ_max → ∀ u : Euc 2, ‖u‖ ≤ 1 + SP.δ_σ / 4 →
    G ρ (euc2ProdToEuc4 (u, 0)) = S_fin.extMap (SP.σ u, 0)
  hG_collar_out : ∀ ρ, 0 < ρ → ρ ≤ ρ_max → ∀ u w : Euc 2, r₄ ≤ ‖u‖ → ‖u‖ ≤ 1 + SP.δ_σ / 4 → ‖w‖ ≤ 1 →
    G ρ (euc2ProdToEuc4 (u, w)) = F_str (euc2ProdToEuc4 (x_hit + ρ • w, SP.γ_rad ‖u‖ • (‖u‖⁻¹ • u)))
  hG_in_Sfin_framing : ∀ ρ, 0 < ρ → ρ ≤ ρ_max → ∀ p : StandardHandle,
    G ρ (handleToEuc4 p) ∈ Set.range S_fin.framing
  hG_bij : ∀ ρ, 0 < ρ → ρ ≤ ρ_max → ∀ p : StandardHandle,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (G ρ (handleToEuc4 p)) ∘ G ρ) (handleToEuc4 p))
  hG_collar_inj : ∀ ρ, 0 < ρ → ρ ≤ ρ_max →
    Set.InjOn (G ρ) {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

/-- Stage 1 bundle: radii, `v_col`, `v_ext`, `χ₂`, annulus blend (`hBI`), sphere tube (`r_sph`), and `C_A`. -/
private structure S31SNMPart1
    (S_fin : CInfFramedSphere M K)
    (F_str : Euc4 → M) (x_hit : Euc 2) (r_str_box ε_punc r₀ : ℝ)
    (γ_punc : Euc 2 → Euc 3)
    (TP : S31STubularPullback S_fin F_str x_hit r_str_box ε_punc γ_punc)
    (SP : S31SStereoPunctureData ε_punc r₀ γ_punc) where
  r₁ : ℝ
  r₂ : ℝ
  r_mid : ℝ
  r₃ : ℝ
  r₄ : ℝ
  hr_ord : 1 / 2 < 1 - SP.δ_col ∧ 1 - SP.δ_col < r₁ ∧ r₁ < r₂ ∧ r₂ < r_mid ∧ r_mid < r₃ ∧ r₃ < r₄ ∧ r₄ < 1
  hr_mid_eq : r_mid - (r₃ - r₂) / 2 = r₂
  v_col : Euc 2 → Euc 2
  hvcol_def : ∀ u, v_col u = SP.γ_rad ‖u‖ • (‖u‖⁻¹ • u)
  Ω_col : Set (Euc 2)
  hΩcol_def : Ω_col = {u : Euc 2 | 1 - SP.δ_col < ‖u‖ ∧ ‖u‖ < 1 + SP.δ_σ}
  hΩcol_open : IsOpen Ω_col
  hvcol_cd : ContDiffOn ℝ ∞ v_col Ω_col
  hvcol_lt : ∀ u : Euc 2, 1 - SP.δ_col ≤ ‖u‖ → ‖u‖ ≤ 1 + SP.δ_σ / 2 → ‖v_col u‖ < 1 + (7 / 4) * ε_punc
  χ₂ : ℝ → ℝ
  hχ₂_cd : ContDiff ℝ ∞ χ₂
  hχ₂_zero : ∀ s : ℝ, s ≤ r₃ → χ₂ s = 0
  hχ₂_one : ∀ s : ℝ, r₄ ≤ s → χ₂ s = 1
  v_ext : Euc 2 → Euc 2
  hvext_cd : ContDiffOn ℝ ∞ v_ext (Metric.ball (0 : Euc 2) (1 + SP.δ_σ))
  hvext_in : ∀ u : Euc 2, ‖u‖ ≤ 1 + SP.δ_σ / 2 → ‖v_ext u‖ ≤ 1 + (7 / 4) * ε_punc
  hvext_eq_vcol : ∀ u : Euc 2, r₂ ≤ ‖u‖ → v_ext u = v_col u
  ρ_bi : ℝ
  δ_u : ℝ
  hρbi_pos : 0 < ρ_bi
  hδu_pos : 0 < δ_u
  hBI_bij : ∀ ρ, 0 < ρ → ρ ≤ ρ_bi → ∀ u w : Euc 2, r₂ ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
    Function.Bijective (fderiv ℝ (fun p : Euc 2 × Euc 2 =>
      (1 - χ₂ ‖p.1‖) • (v_col p.1, ρ • TP.A (v_col p.1) p.2) + χ₂ ‖p.1‖ • TP.H (v_col p.1, ρ • p.2)) (u, w))
  hBI_inj : ∀ ρ, 0 < ρ → ρ ≤ ρ_bi → ∀ u₁ u₂ w₁ w₂ : Euc 2,
    r₂ ≤ ‖u₁‖ → ‖u₁‖ ≤ 1 → r₂ ≤ ‖u₂‖ → ‖u₂‖ ≤ 1 → ‖u₁ - u₂‖ < δ_u →
    ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 →
    (1 - χ₂ ‖u₁‖) • (v_col u₁, ρ • TP.A (v_col u₁) w₁) + χ₂ ‖u₁‖ • TP.H (v_col u₁, ρ • w₁) =
    (1 - χ₂ ‖u₂‖) • (v_col u₂, ρ • TP.A (v_col u₂) w₂) + χ₂ ‖u₂‖ • TP.H (v_col u₂, ρ • w₂) →
    u₁ = u₂ ∧ w₁ = w₂
  U_sph : Set Euc4
  hUsph_def : U_sph = {z : Euc4 | ‖euc4FstCLM z‖ < 1 + SP.δ_σ ∧ ‖euc4SndCLM z‖ < 1}
  hUsph_open : IsOpen U_sph
  hΦsph_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
    (fun z : Euc4 => S_fin.extMap (SP.σ (euc4FstCLM z), euc4SndCLM z)) U_sph
  hΦsph_bij : ∀ z ∈ U_sph, Function.Bijective (fderiv ℝ
    (chartAt Euc4 (S_fin.extMap (SP.σ (euc4FstCLM z), euc4SndCLM z)) ∘
      (fun z : Euc4 => S_fin.extMap (SP.σ (euc4FstCLM z), euc4SndCLM z))) z)
  K_half : Set Euc4
  hKhalf_def : K_half = euc2ProdToEuc4 '' ({u : Euc 2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ {(0 : Euc 2)})
  r_sph : ℝ
  hrsph_pos : 0 < r_sph
  hrsph_inj : Set.InjOn (fun z : Euc4 => S_fin.extMap (SP.σ (euc4FstCLM z), euc4SndCLM z))
    (Metric.thickening r_sph K_half)
  C_A : ℝ
  hCA_pos : 0 < C_A
  hCA_bd : ∀ y : Euc 2, ‖y‖ ≤ 1 + (7 / 4) * ε_punc → ‖TP.A y‖ ≤ C_A

private def s31sNMBFun
    {S_fin : CInfFramedSphere M K} {F_str : Euc4 → M} {x_hit : Euc 2} {r_str_box ε_punc r₀ : ℝ}
    {γ_punc : Euc 2 → Euc 3} {TP : S31STubularPullback S_fin F_str x_hit r_str_box ε_punc γ_punc}
    {SP : S31SStereoPunctureData ε_punc r₀ γ_punc}
    (P1 : S31SNMPart1 S_fin F_str x_hit r_str_box ε_punc r₀ γ_punc TP SP)
    (q : ℝ × (Euc 2 × Euc 2)) : Euc 2 × Euc 2 :=
  (1 - P1.χ₂ ‖q.2.1‖) • (P1.v_col q.2.1, q.1 • TP.A (P1.v_col q.2.1) q.2.2) +
    P1.χ₂ ‖q.2.1‖ • TP.H (P1.v_col q.2.1, q.1 • q.2.2)

/-- Stage 2 bundle: `ρ_init`, `ρ_tube`, `G_raw`, and joint continuity on `Icc 0 ρ_tube ×ˢ K_raw`. -/
private structure S31SNMPart2
    {S_fin : CInfFramedSphere M K} {F_str : Euc4 → M} {x_hit : Euc 2} {r_str_box ε_punc r₀ : ℝ}
    {γ_punc : Euc 2 → Euc 3} {TP : S31STubularPullback S_fin F_str x_hit r_str_box ε_punc γ_punc}
    {SP : S31SStereoPunctureData ε_punc r₀ γ_punc}
    (P1 : S31SNMPart1 S_fin F_str x_hit r_str_box ε_punc r₀ γ_punc TP SP) where
  ρ_init : ℝ
  ρ_tube : ℝ
  hρtube_pos : 0 < ρ_tube
  hρtube_le : ρ_tube ≤ ρ_init
  hρinit_H : ρ_init ≤ TP.ρ_H / 2
  hρinit_CA : ρ_init ≤ 1 / (4 * P1.C_A)
  hρinit_sph : ρ_init ≤ P1.r_sph / (4 * P1.C_A)
  hB_in_tube : ∀ ρ, 0 ≤ ρ → ρ ≤ ρ_tube → ∀ u w : Euc 2,
    P1.r₂ ≤ ‖u‖ → ‖u‖ ≤ 1 + SP.δ_σ / 2 → ‖w‖ ≤ 5 / 4 → euc2ProdToEuc4 (s31sNMBFun P1 (ρ, (u, w))) ∈ TP.U_tube
  G_raw : ℝ → Euc 2 → Euc 2 → M
  hGraw_in : ∀ ρ u w, ‖u‖ ≤ P1.r₃ → G_raw ρ u w = S_fin.extMap (SP.σ u, ρ • TP.A (P1.v_ext u) w)
  hGraw_out : ∀ ρ u w, P1.r₂ ≤ ‖u‖ →
    G_raw ρ u w = S_fin.extMap (γ_punc (s31sNMBFun P1 (ρ, (u, w))).1, (s31sNMBFun P1 (ρ, (u, w))).2)
  hGraw0 : ∀ u w, ‖u‖ ≤ 1 + SP.δ_σ / 2 → G_raw 0 u w = S_fin.extMap (SP.σ u, 0)
  hGraw_joint_cont : ContinuousOn (fun q : ℝ × (Euc 2 × Euc 2) => G_raw q.1 q.2.1 q.2.2)
    (Set.Icc 0 ρ_tube ×ˢ (Metric.closedBall (0 : Euc 2) (1 + SP.δ_σ / 2) ×ˢ Metric.closedBall (0 : Euc 2) (5 / 4)))

/-- Stage 3 bundle: `ρ_far`, `ρ_max`, clamps, and global map `G`. -/
private structure S31SNMPart3
    {S_fin : CInfFramedSphere M K} {F_str : Euc4 → M} {x_hit : Euc 2} {r_str_box ε_punc r₀ : ℝ}
    {γ_punc : Euc 2 → Euc 3} {TP : S31STubularPullback S_fin F_str x_hit r_str_box ε_punc γ_punc}
    {SP : S31SStereoPunctureData ε_punc r₀ γ_punc}
    (P1 : S31SNMPart1 S_fin F_str x_hit r_str_box ε_punc r₀ γ_punc TP SP)
    (P2 : S31SNMPart2 P1) where
  ρ_far : ℝ
  ρ_max : ℝ
  hρmax_pos : 0 < ρ_max
  hρmax_far : ρ_max ≤ ρ_far
  hρmax_tube : ρ_max ≤ P2.ρ_tube
  hρmax_init : ρ_max ≤ P2.ρ_init
  hρmax_bi : ρ_max ≤ P1.ρ_bi
  h2ρmax_lt : 2 * ρ_max < r_str_box
  δ_sep : ℝ
  hδsep_r : δ_sep ≤ (P1.r₃ - P1.r₂) / 2
  hδsep_u : δ_sep ≤ P1.δ_u
  hFar_ne : ∀ ρ, 0 ≤ ρ → ρ ≤ ρ_far → ∀ u₁ w₁ u₂ w₂ : Euc 2,
    1 / 2 ≤ ‖u₁‖ → ‖u₁‖ ≤ 1 → ‖w₁‖ ≤ 1 → 1 / 2 ≤ ‖u₂‖ → ‖u₂‖ ≤ 1 → ‖w₂‖ ≤ 1 →
    δ_sep ≤ ‖u₁ - u₂‖ → P2.G_raw ρ u₁ w₁ ≠ P2.G_raw ρ u₂ w₂
  clampU : Euc 2 → Euc 2
  clampW : Euc 2 → Euc 2
  hclampU_cd : ContDiff ℝ ∞ clampU
  hclampW_cd : ContDiff ℝ ∞ clampW
  hclampU_eq : ∀ u, ‖u‖ ≤ 1 + SP.δ_σ / 4 → clampU u = u
  hclampW_eq : ∀ w, ‖w‖ ≤ 1 + 1 / 8 → clampW w = w
  hclampU_lt : ∀ u, ‖clampU u‖ < 1 + SP.δ_σ / 2
  hclampW_lt : ∀ w, ‖clampW w‖ < 5 / 4
  G : ℝ → Euc4 → M
  hG_def : ∀ ρ z, G ρ z = P2.G_raw ρ (clampU (euc4FstCLM z)) (clampW (euc4SndCLM z))

set_option maxHeartbeats 400000 in
/-- Step 1A: build `S31SNMPart1` (radial collar, `v_ext`, annulus blend, sphere tube, `C_A`). -/
private lemma s31s_nm_build_part1
    (S_fin : CInfFramedSphere M K)
    (hReg : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (S_fin.framing (y, v)) ∘ sphereLocalFramedMap4D S_fin y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {F_str : Euc4 → M} {x_hit : Euc 2} {r_str_box ε_punc r₀ : ℝ}
    (hε_pos : 0 < ε_punc)
    {γ_punc : Euc 2 → Euc 3}
    (hγ_cd : ContDiffOn ℝ ∞ γ_punc (Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc)))
    (TP : S31STubularPullback S_fin F_str x_hit r_str_box ε_punc γ_punc)
    (SP : S31SStereoPunctureData ε_punc r₀ γ_punc)
    (hCore_half_inj : Set.InjOn (fun u : Euc 2 => S_fin.extMap (SP.σ u, 0))
      {u : Euc 2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) :
    Nonempty (S31SNMPart1 S_fin F_str x_hit r_str_box ε_punc r₀ γ_punc TP SP) := by
  let r₁ : ℝ := 1 - (7 / 8) * SP.δ_col
  let r₂ : ℝ := 1 - (5 / 8) * SP.δ_col
  let r_mid : ℝ := 1 - (1 / 2) * SP.δ_col
  let r₃ : ℝ := 1 - (3 / 8) * SP.δ_col
  let r₄ : ℝ := 1 - (1 / 8) * SP.δ_col
  have hr_ord : 1 / 2 < 1 - SP.δ_col ∧ 1 - SP.δ_col < r₁ ∧ r₁ < r₂ ∧ r₂ < r_mid ∧ r_mid < r₃ ∧ r₃ < r₄ ∧ r₄ < 1 := by
    dsimp only [r₁, r₂, r_mid, r₃, r₄]
    exact ⟨by linarith [SP.hδcol_lt], by linarith [SP.hδcol_pos], by linarith [SP.hδcol_pos],
      by linarith [SP.hδcol_pos], by linarith [SP.hδcol_pos], by linarith [SP.hδcol_pos], by linarith [SP.hδcol_pos]⟩
  let v_col (u : Euc 2) : Euc 2 := SP.γ_rad ‖u‖ • (‖u‖⁻¹ • u)
  let Ω_col : Set (Euc 2) := {u : Euc 2 | 1 - SP.δ_col < ‖u‖ ∧ ‖u‖ < 1 + SP.δ_σ}
  have hΩcol_open : IsOpen Ω_col :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hvcol_cd : ContDiffOn ℝ ∞ v_col Ω_col := by
    have hn : ContDiffOn ℝ ∞ (fun u : Euc 2 => ‖u‖) Ω_col := fun u hu =>
      (contDiffAt_norm ℝ (by intro h0; have h1 := hu.1; rw [h0, norm_zero] at h1; linarith [hr_ord.1])).contDiffWithinAt
    have hγr : ContDiffOn ℝ ∞ (fun u : Euc 2 => SP.γ_rad ‖u‖) Ω_col :=
      SP.hγrad_cd.comp hn fun u hu => ⟨by linarith [hu.1, SP.hδcol_pos], hu.2⟩
    exact hγr.smul ((hn.inv fun u hu => by intro h0; linarith [hu.1, hr_ord.1]).smul contDiffOn_id)
  have hvcol_lt (u : Euc 2) (hlo : 1 - SP.δ_col ≤ ‖u‖) (hhi : ‖u‖ ≤ 1 + SP.δ_σ / 2) :
      ‖v_col u‖ < 1 + (7 / 4) * ε_punc := by
    have hu0 : 0 < ‖u‖ := by linarith [hr_ord.1]
    dsimp only [v_col]
    rw [norm_smul, Real.norm_of_nonneg (SP.hγrad_ext_bounds ‖u‖ hlo hhi).1.le, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne', mul_one]
    exact (SP.hγrad_ext_bounds ‖u‖ hlo hhi).2
  have hvcol_bij (u : Euc 2) (hlo : 1 - SP.δ_col < ‖u‖) (hhi : ‖u‖ < 1 + SP.δ_σ / 2) :
      Function.Bijective (fderiv ℝ v_col u) := by
    have hopen : IsOpen {x : Euc 2 | 1 - SP.δ_col < ‖x‖ ∧ ‖x‖ < 1 + SP.δ_σ / 2} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hev : SP.σ =ᶠ[𝓝 u] γ_punc ∘ v_col := by
      filter_upwards [hopen.mem_nhds ⟨hlo, hhi⟩] with x hx using SP.hσ_collar x hx.1.le hx.2.le
    have hv_d : DifferentiableAt ℝ v_col u :=
      (hvcol_cd.contDiffAt (hΩcol_open.mem_nhds ⟨hlo, by linarith [SP.hδσ_pos]⟩)).differentiableAt (by simp)
    have hγ_d : DifferentiableAt ℝ γ_punc (v_col u) :=
      (hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith [hvcol_lt u hlo.le hhi.le])))).differentiableAt (by simp)
    have hfd : fderiv ℝ SP.σ u = (fderiv ℝ γ_punc (v_col u)).comp (fderiv ℝ v_col u) := by
      rw [hev.fderiv_eq, fderiv_comp u hγ_d hv_d]
    have hinj : Function.Injective (fderiv ℝ v_col u) := fun a b hab =>
      SP.hσ_imm u (by linarith [SP.hδσ_pos]) (by rw [hfd]; simp [hab])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let χ₁ (s : ℝ) : ℝ := Real.smoothTransition ((s - r₁) / (r₂ - r₁))
  let χ₂ (s : ℝ) : ℝ := Real.smoothTransition ((s - r₃) / (r₄ - r₃))
  have hχ₁_cd : ContDiff ℝ ∞ χ₁ := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ₂_cd : ContDiff ℝ ∞ χ₂ := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  let v_ext (u : Euc 2) : Euc 2 := if ‖u‖ ≤ 1 - SP.δ_col then 0 else χ₁ ‖u‖ • v_col u
  have hvext_cd : ContDiffOn ℝ ∞ v_ext (Metric.ball (0 : Euc 2) (1 + SP.δ_σ)) := by
    intro u hu
    by_cases hlt : ‖u‖ < r₁
    · have hev : v_ext =ᶠ[𝓝 u] fun _ => (0 : Euc 2) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)] with x hx
        dsimp only [v_ext]; split_ifs with hle
        · rfl
        · have h0 : χ₁ ‖x‖ = 0 := Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith [mem_ball_zero_iff.mp hx]) (by linarith [hr_ord.2.2.1]))
          rw [h0, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · push Not at hlt
      have hgt : 1 - SP.δ_col < ‖u‖ := by linarith [hr_ord.2.1]
      have hmem : u ∈ Ω_col := ⟨hgt, mem_ball_zero_iff.mp hu⟩
      have hev : v_ext =ᶠ[𝓝 u] fun x => χ₁ ‖x‖ • v_col x := by
        filter_upwards [hΩcol_open.mem_nhds hmem] with x hx
        dsimp only [v_ext]; exact ite_eq_right (not_le.mpr hx.1)
      have hcd1 : ContDiffAt ℝ ∞ (fun x : Euc 2 => χ₁ ‖x‖) u :=
        hχ₁_cd.contDiffAt.comp u (contDiffAt_norm ℝ (by intro h0; rw [h0, norm_zero] at hgt; linarith [hr_ord.1]))
      exact ((hcd1.smul (hvcol_cd.contDiffAt (hΩcol_open.mem_nhds hmem))).congr_of_eventuallyEq hev).contDiffWithinAt
  have hvext_in (u : Euc 2) (hu : ‖u‖ ≤ 1 + SP.δ_σ / 2) : ‖v_ext u‖ ≤ 1 + (7 / 4) * ε_punc := by
    dsimp only [v_ext]; split_ifs with hle
    · rw [norm_zero]; positivity
    · push Not at hle
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      have h1 := Real.smoothTransition.le_one ((‖u‖ - r₁) / (r₂ - r₁))
      have h2 := (hvcol_lt u hle.le hu).le
      nlinarith only [h1, h2, Real.smoothTransition.nonneg ((‖u‖ - r₁) / (r₂ - r₁)), norm_nonneg (v_col u)]
  have hvext_eq_vcol (u : Euc 2) (hlo : r₂ ≤ ‖u‖) : v_ext u = v_col u := by
    dsimp only [v_ext]; rw [ite_eq_right (by linarith [hr_ord.2.1, hr_ord.2.2.1] : ¬ ‖u‖ ≤ 1 - SP.δ_col)]
    have h1 : χ₁ ‖u‖ = 1 := Real.smoothTransition.one_of_one_le (by rw [one_le_div (by linarith [hr_ord.2.2.1])]; linarith)
    rw [h1, one_smul]
  let δ_pad : ℝ := min (SP.δ_col / 8) (SP.δ_σ / 8)
  have hδpad_pos : 0 < δ_pad := lt_min (by linarith [SP.hδcol_pos]) (by linarith [SP.hδσ_pos])
  have hδpad_col : 2 * δ_pad ≤ SP.δ_col / 4 := by have := min_le_left (SP.δ_col / 8) (SP.δ_σ / 8); linarith
  have hδpad_σ : 2 * δ_pad ≤ SP.δ_σ / 4 := by have := min_le_right (SP.δ_col / 8) (SP.δ_σ / 8); linarith
  have hr₂_pad : 1 - SP.δ_col < r₂ - 2 * δ_pad := by dsimp only [r₂]; linarith [SP.hδcol_pos, hδpad_col]
  have h1_pad : 1 + 2 * δ_pad < 1 + SP.δ_σ / 2 := by linarith [SP.hδσ_pos, hδpad_σ]
  obtain ⟨ρ_bi, δ_u, hρbi_pos, _, hδu_pos, hBI⟩ :=
    s31s_annulus_blend_bij_and_inj (R_v := 1 + (7 / 4) * ε_punc) (R_v_big := 1 + (15 / 8) * ε_punc)
      (ρ_H := TP.ρ_H) (r_lo := r₂) (r_hi := 1) (δ_pad := δ_pad)
      (by linarith) (by linarith) TP.hρH_pos (by linarith [hr_ord.1, hr_ord.2.1, hr_ord.2.2.1])
      (by linarith [hr_ord.2.2.2.1, hr_ord.2.2.2.2.1, hr_ord.2.2.2.2.2.1, hr_ord.2.2.2.2.2.2]) hδpad_pos
      (by linarith [hr_ord.1, hr₂_pad])
      TP.hH_cd TP.hH_zero TP.hA_cd TP.hA_def TP.hA_bij
      (hvcol_cd.mono fun u hu => ⟨by linarith [hu.1, hr₂_pad], by linarith [hu.2, h1_pad, SP.hδσ_pos]⟩)
      (fun u hlo hhi => (hvcol_lt u (by linarith [hr₂_pad]) (by linarith [h1_pad])).le)
      (fun u hlo hhi => hvcol_bij u (by linarith [hr₂_pad]) (by linarith [h1_pad]))
      hχ₂_cd (fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
  let Φ_sph (z : Euc4) : M := S_fin.extMap (SP.σ (euc4FstCLM z), euc4SndCLM z)
  let U_sph : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ < 1 + SP.δ_σ ∧ ‖euc4SndCLM z‖ < 1}
  have hUsph_open : IsOpen U_sph :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hΦsph_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sph U_sph :=
    S_fin.contMDiff_extMap.comp_contMDiffOn
      (((SP.hσ_cd.comp euc4FstCLM.contDiff.contDiffOn fun z hz => mem_ball_zero_iff.mpr hz.1).prodMk
        euc4SndCLM.contDiff.contDiffOn).contMDiffOn)
  have hΦsph_bij : ∀ z ∈ U_sph, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sph z) ∘ Φ_sph) z) := fun z hz => by
    let w : ClosedD2 := ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2.le⟩
    have h1 := s31s_sphere_framed_bijective_of_imm S_fin hReg Metric.isOpen_ball SP.hσ_cd
      (fun u hu => SP.hσ_sphere u (mem_ball_zero_iff.mp hu))
      (fun u hu => SP.hσ_imm u (mem_ball_zero_iff.mp hu)) (mem_ball_zero_iff.mpr hz.1) w
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sph z) ∘ Φ_sph) (euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z))) at h1
    rwa [s31s_euc4_fs z] at h1
  let K_half : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc 2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ {(0 : Euc 2)})
  have hKhalf_cpt : IsCompact K_half :=
    (((isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ h => mem_closedBall_zero_iff.mpr h.2).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKhalf_sub : K_half ⊆ U_sph := by
    rintro _ ⟨⟨u, _⟩, ⟨hu, rfl⟩, rfl⟩
    exact ⟨by rw [s31s_euc4Fst_prod]; linarith [hu.2, SP.hδσ_pos], by rw [s31s_euc4Snd_prod, norm_zero]; norm_num⟩
  have hKhalf_inj : Set.InjOn Φ_sph K_half := by
    rintro _ ⟨⟨u₁, _⟩, ⟨hu₁, rfl⟩, rfl⟩ _ ⟨⟨u₂, _⟩, ⟨hu₂, rfl⟩, rfl⟩ hEq
    dsimp only [Φ_sph] at hEq; rw [s31s_euc4Fst_prod, s31s_euc4Fst_prod, s31s_euc4Snd_prod, s31s_euc4Snd_prod] at hEq
    exact congrArg (fun u => euc2ProdToEuc4 (u, (0 : Euc 2))) (hCore_half_inj hu₁ hu₂ hEq)
  obtain ⟨r_sph, hrsph_pos, _, hrsph_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUsph_open hKhalf_cpt hKhalf_sub hΦsph_cd hΦsph_bij hKhalf_inj
  obtain ⟨CA0, hCA0⟩ := (isCompact_closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc)).exists_bound_of_continuousOn
    (TP.hA_cd.continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))
  let C_A : ℝ := max 1 CA0
  exact ⟨{
    r₁ := r₁, r₂ := r₂, r_mid := r_mid, r₃ := r₃, r₄ := r₄
    hr_ord := hr_ord, hr_mid_eq := by dsimp only [r_mid, r₂, r₃]; ring
    v_col := v_col, hvcol_def := fun _ => rfl
    Ω_col := Ω_col, hΩcol_def := rfl, hΩcol_open := hΩcol_open
    hvcol_cd := hvcol_cd, hvcol_lt := hvcol_lt
    χ₂ := χ₂, hχ₂_cd := hχ₂_cd
    hχ₂_zero := fun s hs => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hr_ord.2.2.2.2.2.1]))
    hχ₂_one := fun s hs => Real.smoothTransition.one_of_one_le (by rw [one_le_div (by linarith [hr_ord.2.2.2.2.2.1])]; linarith)
    v_ext := v_ext, hvext_cd := hvext_cd, hvext_in := hvext_in, hvext_eq_vcol := hvext_eq_vcol
    ρ_bi := ρ_bi, δ_u := δ_u, hρbi_pos := hρbi_pos, hδu_pos := hδu_pos
    hBI_bij := fun ρ hρ0 hρle => (hBI ρ hρ0 hρle).1
    hBI_inj := fun ρ hρ0 hρle => (hBI ρ hρ0 hρle).2
    U_sph := U_sph, hUsph_def := rfl, hUsph_open := hUsph_open
    hΦsph_cd := hΦsph_cd, hΦsph_bij := hΦsph_bij
    K_half := K_half, hKhalf_def := rfl, r_sph := r_sph, hrsph_pos := hrsph_pos, hrsph_inj := hrsph_inj
    C_A := C_A, hCA_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    hCA_bd := fun y hy => (hCA0 y (mem_closedBall_zero_iff.mpr hy)).trans (le_max_right _ _) }⟩

set_option maxHeartbeats 400000 in
/-- Step 1B: build `S31SNMPart2` (`ρ_tube`, `G_raw`, and joint continuity). -/
private lemma s31s_nm_build_part2
    {S_fin : CInfFramedSphere M K} {F_str : Euc4 → M} {x_hit : Euc 2} {r_str_box ε_punc r₀ : ℝ}
    (hε_pos : 0 < ε_punc)
    {γ_punc : Euc 2 → Euc 3}
    (hγ_cd : ContDiffOn ℝ ∞ γ_punc (Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc)))
    {TP : S31STubularPullback S_fin F_str x_hit r_str_box ε_punc γ_punc}
    {SP : S31SStereoPunctureData ε_punc r₀ γ_punc}
    (P1 : S31SNMPart1 S_fin F_str x_hit r_str_box ε_punc r₀ γ_punc TP SP) :
    Nonempty (S31SNMPart2 P1) := by
  let K_B : Set (Euc 2 × Euc 2) := {u : Euc 2 | P1.r₂ ≤ ‖u‖ ∧ ‖u‖ ≤ 1 + SP.δ_σ / 2} ×ˢ Metric.closedBall (0 : Euc 2) (5 / 4)
  have hKB_cpt : IsCompact K_B :=
    ((isCompact_closedBall (0 : Euc 2) (1 + SP.δ_σ / 2)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ h => mem_closedBall_zero_iff.mpr h.2).prod (isCompact_closedBall (0 : Euc 2) (5 / 4))
  let ρ_init : ℝ := min (TP.ρ_H / 2) (min (1 / (4 * P1.C_A)) (min (TP.r_tube_v / (4 * P1.C_A)) (P1.r_sph / (4 * P1.C_A))))
  have hCA_pos := P1.hCA_pos
  have hρinit_pos : 0 < ρ_init :=
    lt_min (half_pos TP.hρH_pos) (lt_min (div_pos zero_lt_one (by positivity))
      (lt_min (div_pos TP.hr_tube_pos (by positivity)) (div_pos P1.hrsph_pos (by positivity))))
  have hB_cont : ContinuousOn (fun q : ℝ × (Euc 2 × Euc 2) => euc2ProdToEuc4 (s31sNMBFun P1 q)) (Set.Icc 0 ρ_init ×ˢ K_B) := by
    have h1 : ContinuousOn (fun q : ℝ × (Euc 2 × Euc 2) => P1.χ₂ ‖q.2.1‖) (Set.Icc 0 ρ_init ×ˢ K_B) :=
      (P1.hχ₂_cd.continuous.comp (continuous_norm.comp (continuous_fst.comp continuous_snd))).continuousOn
    have h2 : ContinuousOn (fun q : ℝ × (Euc 2 × Euc 2) => P1.v_col q.2.1) (Set.Icc 0 ρ_init ×ˢ K_B) :=
      P1.hvcol_cd.continuousOn.comp (continuous_fst.comp continuous_snd).continuousOn fun q hq => by
        rw [P1.hΩcol_def]; exact ⟨by linarith [hq.2.1.1, P1.hr_ord.2.1, P1.hr_ord.2.2.1], by linarith [hq.2.1.2, SP.hδσ_pos]⟩
    have h3 : ContinuousOn (fun q : ℝ × (Euc 2 × Euc 2) => TP.A (P1.v_col q.2.1)) (Set.Icc 0 ρ_init ×ˢ K_B) :=
      TP.hA_cd.continuousOn.comp h2 fun q hq =>
        mem_ball_zero_iff.mpr (by linarith [P1.hvcol_lt q.2.1 (by linarith [hq.2.1.1, P1.hr_ord.2.1, P1.hr_ord.2.2.1]) hq.2.1.2])
    have h4 : ContinuousOn (fun q : ℝ × (Euc 2 × Euc 2) => TP.H (P1.v_col q.2.1, q.1 • q.2.2)) (Set.Icc 0 ρ_init ×ˢ K_B) :=
      TP.hH_cd.continuousOn.comp (h2.prodMk (continuousOn_fst.smul (continuous_snd.comp continuous_snd).continuousOn)) fun q hq =>
        ⟨mem_ball_zero_iff.mpr (by linarith [P1.hvcol_lt q.2.1 (by linarith [hq.2.1.1, P1.hr_ord.2.1, P1.hr_ord.2.2.1]) hq.2.1.2]),
         mem_ball_zero_iff.mpr (by
           rw [norm_smul, Real.norm_of_nonneg hq.1.1]
           have hρl : q.1 ≤ TP.ρ_H / 2 := hq.1.2.trans (min_le_left _ _)
           have hwl : ‖q.2.2‖ ≤ 5 / 4 := mem_closedBall_zero_iff.mp hq.2.2
           calc q.1 * ‖q.2.2‖ ≤ (TP.ρ_H / 2) * (5 / 4) := mul_le_mul hρl hwl (norm_nonneg _) (half_pos TP.hρH_pos).le
             _ < TP.ρ_H := by linarith only [TP.hρH_pos])⟩
    have hpair1 : ContinuousOn (fun q : ℝ × (Euc 2 × Euc 2) => (P1.v_col q.2.1, q.1 • TP.A (P1.v_col q.2.1) q.2.2)) (Set.Icc 0 ρ_init ×ˢ K_B) :=
      h2.prodMk (continuousOn_fst.smul (h3.clm_apply (continuous_snd.comp continuous_snd).continuousOn))
    exact euc2ProdToEuc4CLM.continuous.comp_continuousOn (((continuousOn_const.sub h1).smul hpair1).add (h1.smul h4))
  obtain ⟨ρ_tube, hρtube_pos, hρtube_le, hB_in_tube⟩ :=
    s31s_exists_small_param_in_open hρinit_pos hKB_cpt hB_cont TP.hUtube_open fun p hp => by
      have hlo : 1 - SP.δ_col ≤ ‖p.1‖ := by linarith [hp.1.1, P1.hr_ord.2.1, P1.hr_ord.2.2.1]
      have hlt := P1.hvcol_lt p.1 hlo hp.1.2
      have hHz := TP.hH_zero (P1.v_col p.1) (mem_ball_zero_iff.mpr (by linarith))
      have hBeq : s31sNMBFun P1 (0, p) = (P1.v_col p.1, 0) := by
        dsimp only [s31sNMBFun]; rw [zero_smul, zero_smul, hHz, ← add_smul, sub_add_cancel, one_smul]
      rw [hBeq]; exact TP.hUtube_box (P1.v_col p.1) 0 (by linarith) (by simpa using TP.hr_tube_pos)
  let G_raw (ρ : ℝ) (u w : Euc 2) : M :=
    if ‖u‖ ≤ P1.r_mid then S_fin.extMap (SP.σ u, ρ • TP.A (P1.v_ext u) w)
    else S_fin.extMap (γ_punc (s31sNMBFun P1 (ρ, (u, w))).1, (s31sNMBFun P1 (ρ, (u, w))).2)
  have hOverlap (ρ : ℝ) (u w : Euc 2) (hlo : P1.r₂ ≤ ‖u‖) (hhi : ‖u‖ ≤ P1.r₃) :
      S_fin.extMap (SP.σ u, ρ • TP.A (P1.v_ext u) w) =
      S_fin.extMap (γ_punc (s31sNMBFun P1 (ρ, (u, w))).1, (s31sNMBFun P1 (ρ, (u, w))).2) := by
    have hBeq : s31sNMBFun P1 (ρ, (u, w)) = (P1.v_col u, ρ • TP.A (P1.v_col u) w) := by
      dsimp only [s31sNMBFun]; rw [P1.hχ₂_zero _ hhi, sub_zero, one_smul, zero_smul, add_zero]
    rw [hBeq, P1.hvext_eq_vcol u hlo, P1.hvcol_def,
      SP.hσ_collar u (by linarith [P1.hr_ord.2.1, P1.hr_ord.2.2.1])
        (by linarith [P1.hr_ord.2.2.2.2.2.1, P1.hr_ord.2.2.2.2.2.2, SP.hδσ_pos])]
  have hGraw_in (ρ : ℝ) (u w : Euc 2) (hhi : ‖u‖ ≤ P1.r₃) :
      G_raw ρ u w = S_fin.extMap (SP.σ u, ρ • TP.A (P1.v_ext u) w) := by
    dsimp only [G_raw]; split_ifs with hle
    · rfl
    · exact (hOverlap ρ u w (by linarith [P1.hr_ord.2.2.2.1]) hhi).symm
  have hGraw_out (ρ : ℝ) (u w : Euc 2) (hlo : P1.r₂ ≤ ‖u‖) :
      G_raw ρ u w = S_fin.extMap (γ_punc (s31sNMBFun P1 (ρ, (u, w))).1, (s31sNMBFun P1 (ρ, (u, w))).2) := by
    dsimp only [G_raw]; split_ifs with hle
    · exact hOverlap ρ u w hlo (by linarith [P1.hr_ord.2.2.2.2.1])
    · rfl
  have hGraw0 (u w : Euc 2) (hu : ‖u‖ ≤ 1 + SP.δ_σ / 2) : G_raw 0 u w = S_fin.extMap (SP.σ u, 0) := by
    by_cases hle : ‖u‖ ≤ P1.r_mid
    · rw [hGraw_in 0 u w (hle.trans P1.hr_ord.2.2.2.2.1.le), zero_smul]
    · push Not at hle
      rw [hGraw_out 0 u w (by linarith [P1.hr_ord.2.2.2.1])]
      have hlo : 1 - SP.δ_col ≤ ‖u‖ := by linarith [P1.hr_ord.2.1, P1.hr_ord.2.2.1, P1.hr_ord.2.2.2.1]
      have hHz := TP.hH_zero (P1.v_col u) (mem_ball_zero_iff.mpr (by linarith [P1.hvcol_lt u hlo hu]))
      have hBeq : s31sNMBFun P1 (0, (u, w)) = (P1.v_col u, 0) := by
        dsimp only [s31sNMBFun]; rw [zero_smul, zero_smul, hHz, ← add_smul, sub_add_cancel, one_smul]
      rw [hBeq, P1.hvcol_def, SP.hσ_collar u hlo hu]
  let K_raw : Set (Euc 2 × Euc 2) := Metric.closedBall (0 : Euc 2) (1 + SP.δ_σ / 2) ×ˢ Metric.closedBall (0 : Euc 2) (5 / 4)
  have hGraw_joint_cont : ContinuousOn (fun q : ℝ × (Euc 2 × Euc 2) => G_raw q.1 q.2.1 q.2.2) (Set.Icc 0 ρ_tube ×ˢ K_raw) := by
    let S₁ : Set (ℝ × (Euc 2 × Euc 2)) := (Set.Icc 0 ρ_tube ×ˢ K_raw) ∩ {q | ‖q.2.1‖ ≤ P1.r_mid}
    let S₂ : Set (ℝ × (Euc 2 × Euc 2)) := (Set.Icc 0 ρ_tube ×ˢ K_raw) ∩ {q | P1.r_mid ≤ ‖q.2.1‖}
    have hcov : Set.Icc 0 ρ_tube ×ˢ K_raw ⊆ S₁ ∪ S₂ := fun q hq => by
      rcases le_total ‖q.2.1‖ P1.r_mid with h | h; exact Or.inl ⟨hq, h⟩; exact Or.inr ⟨hq, h⟩
    have hS₁_cl : IsClosed S₁ :=
      (isClosed_Icc.prod (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)).inter
        (isClosed_le (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const)
    have hS₂_cl : IsClosed S₂ :=
      (isClosed_Icc.prod (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)).inter
        (isClosed_le continuous_const (continuous_norm.comp (continuous_fst.comp continuous_snd)))
    have hC₁ : ContinuousOn (fun q : ℝ × (Euc 2 × Euc 2) => G_raw q.1 q.2.1 q.2.2) S₁ := by
      have h1 : ContinuousOn (fun q : ℝ × (Euc 2 × Euc 2) => S_fin.extMap (SP.σ q.2.1, q.1 • TP.A (P1.v_ext q.2.1) q.2.2)) S₁ := by
        have hσc : ContinuousOn (fun q : ℝ × (Euc 2 × Euc 2) => SP.σ q.2.1) S₁ :=
          SP.hσ_cd.continuousOn.comp (continuous_fst.comp continuous_snd).continuousOn fun q hq =>
            mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hq.1.2.1, SP.hδσ_pos])
        have hvxc : ContinuousOn (fun q : ℝ × (Euc 2 × Euc 2) => P1.v_ext q.2.1) S₁ :=
          P1.hvext_cd.continuousOn.comp (continuous_fst.comp continuous_snd).continuousOn fun q hq =>
            mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hq.1.2.1, SP.hδσ_pos])
        have hAc : ContinuousOn (fun q : ℝ × (Euc 2 × Euc 2) => TP.A (P1.v_ext q.2.1)) S₁ :=
          TP.hA_cd.continuousOn.comp hvxc fun q hq =>
            mem_ball_zero_iff.mpr (by linarith [P1.hvext_in q.2.1 (mem_closedBall_zero_iff.mp hq.1.2.1)])
        exact S_fin.contMDiff_extMap.continuous.comp_continuousOn
          (hσc.prodMk (continuousOn_fst.smul (hAc.clm_apply (continuous_snd.comp continuous_snd).continuousOn)))
      exact h1.congr fun q hq => hGraw_in q.1 q.2.1 q.2.2 (hq.2.trans P1.hr_ord.2.2.2.2.1.le)
    have hC₂ : ContinuousOn (fun q : ℝ × (Euc 2 × Euc 2) => G_raw q.1 q.2.1 q.2.2) S₂ := by
      have hsubB : S₂ ⊆ Set.Icc 0 ρ_init ×ˢ K_B := fun q hq => by
        have hmid : P1.r_mid ≤ ‖q.2.1‖ := hq.2
        exact ⟨⟨hq.1.1.1, hq.1.1.2.trans hρtube_le⟩, ⟨⟨by linarith [hmid, P1.hr_ord.2.2.2.1], mem_closedBall_zero_iff.mp hq.1.2.1⟩, hq.1.2.2⟩⟩
      have hBc : ContinuousOn (s31sNMBFun P1) S₂ :=
        (continuous_euc4ToEuc2Prod.comp_continuousOn (hB_cont.mono hsubB)).congr fun q _ => (euc4ToEuc2Prod_euc2ProdToEuc4 _).symm
      have hγc : ContinuousOn (fun q : ℝ × (Euc 2 × Euc 2) => γ_punc (s31sNMBFun P1 q).1) S₂ :=
        hγ_cd.continuousOn.comp (continuous_fst.comp_continuousOn hBc) fun q hq => by
          have ht := TP.hUtube_sub _ (hB_in_tube q.1 hq.1.1.1 hq.1.1.2 q.2 (hsubB hq).2)
          rw [s31s_euc4Fst_prod] at ht; exact mem_ball_zero_iff.mpr ht.1
      have h1 : ContinuousOn (fun q : ℝ × (Euc 2 × Euc 2) => S_fin.extMap (γ_punc (s31sNMBFun P1 q).1, (s31sNMBFun P1 q).2)) S₂ :=
        S_fin.contMDiff_extMap.continuous.comp_continuousOn (hγc.prodMk (continuous_snd.comp_continuousOn hBc))
      exact h1.congr fun q hq => by
        have hmid : P1.r_mid ≤ ‖q.2.1‖ := hq.2
        exact hGraw_out q.1 q.2.1 q.2.2 (by linarith [hmid, P1.hr_ord.2.2.2.1])
    exact (hC₁.union_of_isClosed hC₂ hS₁_cl hS₂_cl).mono hcov
  exact ⟨{
    ρ_init := ρ_init, ρ_tube := ρ_tube, hρtube_pos := hρtube_pos, hρtube_le := hρtube_le
    hρinit_H := min_le_left _ _
    hρinit_CA := (min_le_right _ _).trans (min_le_left _ _)
    hρinit_sph := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    hB_in_tube := fun ρ hρ0 hρle u w hlo hhi hw =>
      hB_in_tube ρ hρ0 hρle (u, w) ⟨⟨hlo, hhi⟩, mem_closedBall_zero_iff.mpr hw⟩
    G_raw := G_raw, hGraw_in := hGraw_in, hGraw_out := hGraw_out, hGraw0 := hGraw0
    hGraw_joint_cont := hGraw_joint_cont }⟩

set_option maxHeartbeats 400000 in
/-- Step 1C: build `S31SNMPart3` (`ρ_far`, `ρ_max`, clamps, global `G`). -/
private lemma s31s_nm_build_part3
    {S_fin : CInfFramedSphere M K} {F_str : Euc4 → M} {x_hit : Euc 2} {r_str_box ε_punc r₀ : ℝ}
    {γ_punc : Euc 2 → Euc 3} {TP : S31STubularPullback S_fin F_str x_hit r_str_box ε_punc γ_punc}
    {SP : S31SStereoPunctureData ε_punc r₀ γ_punc}
    (hCore_half_inj : Set.InjOn (fun u : Euc 2 => S_fin.extMap (SP.σ u, 0))
      {u : Euc 2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1})
    (P1 : S31SNMPart1 S_fin F_str x_hit r_str_box ε_punc r₀ γ_punc TP SP)
    (P2 : S31SNMPart2 P1) :
    Nonempty (S31SNMPart3 P1 P2) := by
  let δ_sep : ℝ := min ((P1.r₃ - P1.r₂) / 2) P1.δ_u
  let K_col : Set (Euc 2) := {u : Euc 2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  have hKcol_cpt : IsCompact K_col :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ h => mem_closedBall_zero_iff.mpr h.2
  let K_far : Set ((Euc 2 × Euc 2) × (Euc 2 × Euc 2)) :=
    ((K_col ×ˢ Metric.closedBall (0 : Euc 2) 1) ×ˢ (K_col ×ˢ Metric.closedBall (0 : Euc 2) 1)) ∩
      {p | δ_sep ≤ ‖p.1.1 - p.2.1‖}
  have hKfar_cpt : IsCompact K_far :=
    ((hKcol_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).prod (hKcol_cpt.prod (isCompact_closedBall (0 : Euc 2) 1))).of_isClosed_subset
      ((((hKcol_cpt.isClosed.prod Metric.isClosed_closedBall).prod (hKcol_cpt.isClosed.prod Metric.isClosed_closedBall))).inter
        (isClosed_le continuous_const ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).norm))
      Set.inter_subset_left
  have hFar_cont : ContinuousOn (fun q : ℝ × ((Euc 2 × Euc 2) × (Euc 2 × Euc 2)) =>
      (P2.G_raw q.1 q.2.1.1 q.2.1.2, P2.G_raw q.1 q.2.2.1 q.2.2.2)) (Set.Icc 0 P2.ρ_tube ×ˢ K_far) :=
    (P2.hGraw_joint_cont.comp (continuousOn_fst.prodMk (continuous_fst.comp continuous_snd).continuousOn) fun q hq =>
      ⟨hq.1, mem_closedBall_zero_iff.mpr (by dsimp only [Function.comp_apply]; linarith [hq.2.1.1.1.2, SP.hδσ_pos]),
        Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 5 / 4) hq.2.1.1.2⟩).prodMk
    (P2.hGraw_joint_cont.comp (continuousOn_fst.prodMk (continuous_snd.comp continuous_snd).continuousOn) fun q hq =>
      ⟨hq.1, mem_closedBall_zero_iff.mpr (by dsimp only [Function.comp_apply]; linarith [hq.2.1.2.1.2, SP.hδσ_pos]),
        Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 5 / 4) hq.2.1.2.2⟩)
  obtain ⟨ρ_far, hρfar_pos, hρfar_le, hFar_ne⟩ :=
    s31s_exists_small_param_in_open P2.hρtube_pos hKfar_cpt hFar_cont isClosed_diagonal.isOpen_compl fun p hp => by
      change P2.G_raw 0 p.1.1 p.1.2 ≠ P2.G_raw 0 p.2.1 p.2.2
      rw [P2.hGraw0 p.1.1 p.1.2 (by linarith [hp.1.1.1.2, SP.hδσ_pos]), P2.hGraw0 p.2.1 p.2.2 (by linarith [hp.1.2.1.2, SP.hδσ_pos])]
      intro hEq
      have hu := hCore_half_inj hp.1.1.1 hp.1.2.1 hEq
      have hd : δ_sep ≤ ‖p.1.1 - p.2.1‖ := hp.2
      have hδsep_pos : 0 < δ_sep := lt_min (by linarith [P1.hr_ord.2.2.2.1, P1.hr_ord.2.2.2.2.1]) P1.hδu_pos
      rw [hu, sub_self, norm_zero] at hd; linarith
  let ρ_max : ℝ := min ρ_far P1.ρ_bi
  have hρmax_init : ρ_max ≤ P2.ρ_init := ((min_le_left _ _).trans hρfar_le).trans P2.hρtube_le
  let clampU (u : Euc 2) : Euc 2 := s31sClampRad2D (1 + SP.δ_σ / 4) (1 + SP.δ_σ / 2) u
  let clampW (w : Euc 2) : Euc 2 := s31sClampRad2D (1 + 1 / 8) (5 / 4) w
  let G (ρ : ℝ) (z : Euc4) : M := P2.G_raw ρ (clampU (euc4FstCLM z)) (clampW (euc4SndCLM z))
  exact ⟨{
    ρ_far := ρ_far, ρ_max := ρ_max
    hρmax_pos := lt_min hρfar_pos P1.hρbi_pos
    hρmax_far := min_le_left _ _
    hρmax_tube := (min_le_left _ _).trans hρfar_le
    hρmax_init := hρmax_init
    hρmax_bi := min_le_right _ _
    h2ρmax_lt := by have : ρ_max ≤ TP.ρ_H / 2 := hρmax_init.trans P2.hρinit_H; linarith [TP.h2ρH_lt, TP.hρH_pos]
    δ_sep := δ_sep, hδsep_r := min_le_left _ _, hδsep_u := min_le_right _ _
    hFar_ne := fun ρ hρ0 hρle u₁ w₁ u₂ w₂ hu₁l hu₁h hw₁ hu₂l hu₂h hw₂ hd =>
      hFar_ne ρ hρ0 hρle ((u₁, w₁), (u₂, w₂))
        ⟨⟨⟨⟨hu₁l, hu₁h⟩, mem_closedBall_zero_iff.mpr hw₁⟩, ⟨⟨hu₂l, hu₂h⟩, mem_closedBall_zero_iff.mpr hw₂⟩⟩, hd⟩
    clampU := clampU, clampW := clampW
    hclampU_cd := s31sClampRad2D_contDiff (by linarith [SP.hδσ_pos])
    hclampW_cd := s31sClampRad2D_contDiff (by norm_num)
    hclampU_eq := fun u hu => s31sClampRad2D_eq_self (by linarith [SP.hδσ_pos]) (by linarith [SP.hδσ_pos]) hu
    hclampW_eq := fun w hw => s31sClampRad2D_eq_self (by norm_num) (by norm_num) hw
    hclampU_lt := fun u => s31sClampRad2D_norm_lt (by linarith [SP.hδσ_pos]) (by linarith [SP.hδσ_pos]) u
    hclampW_lt := fun w => s31sClampRad2D_norm_lt (by norm_num) (by norm_num) w
    G := G, hG_def := fun _ _ => rfl }⟩

set_option maxHeartbeats 400000 in
/-- Shared `ContDiffAt` helper for `s31sNMBFun P1 (ρ, ·)` on the outer annulus. -/
private lemma s31s_nm_Bfun_contDiffAt
    {S_fin : CInfFramedSphere M K} {F_str : Euc4 → M} {x_hit : Euc 2} {r_str_box ε_punc r₀ : ℝ}
    {γ_punc : Euc 2 → Euc 3} {TP : S31STubularPullback S_fin F_str x_hit r_str_box ε_punc γ_punc}
    {SP : S31SStereoPunctureData ε_punc r₀ γ_punc}
    (hε_pos : 0 < ε_punc)
    (P1 : S31SNMPart1 S_fin F_str x_hit r_str_box ε_punc r₀ γ_punc TP SP)
    (P2 : S31SNMPart2 P1) (P3 : S31SNMPart3 P1 P2)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρle : ρ ≤ P3.ρ_max)
    {u w : Euc 2} (hgt : P1.r₂ < ‖u‖) (hu : ‖u‖ < 1 + SP.δ_σ / 2) (hw : ‖w‖ < 5 / 4) :
    ContDiffAt ℝ ∞ (fun p : Euc 2 × Euc 2 => s31sNMBFun P1 (ρ, p)) (u, w) := by
  have hlo : 1 - SP.δ_col < ‖u‖ := by linarith [P1.hr_ord.2.1, P1.hr_ord.2.2.1]
  have hu_mem : u ∈ P1.Ω_col := by rw [P1.hΩcol_def]; exact ⟨hlo, by linarith [SP.hδσ_pos]⟩
  have hvc_at : ContDiffAt ℝ ∞ P1.v_col u := P1.hvcol_cd.contDiffAt (P1.hΩcol_open.mem_nhds hu_mem)
  have hχ2_at : ContDiffAt ℝ ∞ (fun x : Euc 2 => P1.χ₂ ‖x‖) u :=
    P1.hχ₂_cd.contDiffAt.comp u (contDiffAt_norm ℝ (by intro h0; rw [h0, norm_zero] at hlo; linarith [P1.hr_ord.1]))
  have hvlt : ‖P1.v_col u‖ < 1 + (15 / 8) * ε_punc := by linarith [P1.hvcol_lt u hlo.le hu.le]
  have hA_at : ContDiffAt ℝ ∞ TP.A (P1.v_col u) :=
    TP.hA_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hvlt))
  have hρw_lt : ‖ρ • w‖ < TP.ρ_H := by
    rw [norm_smul, Real.norm_of_nonneg hρ0.le]
    have hρl : ρ ≤ TP.ρ_H / 2 := hρle.trans (P3.hρmax_init.trans P2.hρinit_H)
    calc ρ * ‖w‖ ≤ (TP.ρ_H / 2) * (5 / 4) := mul_le_mul hρl hw.le (norm_nonneg _) (half_pos TP.hρH_pos).le
      _ < TP.ρ_H := by linarith only [TP.hρH_pos]
  have hH_mem : (P1.v_col u, ρ • w) ∈ Metric.ball (0 : Euc 2) (1 + (15 / 8) * ε_punc) ×ˢ Metric.ball (0 : Euc 2) TP.ρ_H :=
    ⟨mem_ball_zero_iff.mpr hvlt, mem_ball_zero_iff.mpr hρw_lt⟩
  have hH_at : ContDiffAt ℝ ∞ TP.H (P1.v_col u, ρ • w) :=
    TP.hH_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hH_mem)
  exact ((contDiffAt_const.sub (hχ2_at.comp (u, w) contDiffAt_fst)).smul
      ((hvc_at.comp (u, w) contDiffAt_fst).prodMk (((hA_at.comp u hvc_at).comp (u, w) contDiffAt_fst).clm_apply contDiffAt_snd |>.const_smul ρ))).add
      ((hχ2_at.comp (u, w) contDiffAt_fst).smul (hH_at.comp (u, w) ((hvc_at.comp (u, w) contDiffAt_fst).prodMk (contDiffAt_snd.const_smul ρ))))

set_option maxHeartbeats 400000 in
/-- Step 2: global `C^∞` smoothness of `P3.G ρ`. -/
private lemma s31s_nm_contMDiff
    {S_fin : CInfFramedSphere M K} {F_str : Euc4 → M} {x_hit : Euc 2} {r_str_box ε_punc r₀ : ℝ}
    {γ_punc : Euc 2 → Euc 3} {TP : S31STubularPullback S_fin F_str x_hit r_str_box ε_punc γ_punc}
    {SP : S31SStereoPunctureData ε_punc r₀ γ_punc}
    (hε_pos : 0 < ε_punc)
    (hγ_cd : ContDiffOn ℝ ∞ γ_punc (Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc)))
    (P1 : S31SNMPart1 S_fin F_str x_hit r_str_box ε_punc r₀ γ_punc TP SP)
    (P2 : S31SNMPart2 P1) (P3 : S31SNMPart3 P1 P2)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρle : ρ ≤ P3.ρ_max) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (P3.G ρ) := by
  have hraw_cd : ContMDiffOn (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun p : Euc 2 × Euc 2 => P2.G_raw ρ p.1 p.2)
      (Metric.ball (0 : Euc 2) (1 + SP.δ_σ / 2) ×ˢ Metric.ball (0 : Euc 2) (5 / 4)) := by
    intro ⟨u, w⟩ ⟨hu, hw⟩
    rw [mem_ball_zero_iff] at hu hw
    by_cases hlt : ‖u‖ < P1.r₃
    · have hev : (fun p : Euc 2 × Euc 2 => P2.G_raw ρ p.1 p.2) =ᶠ[𝓝 (u, w)]
          fun p => S_fin.extMap (SP.σ p.1, ρ • TP.A (P1.v_ext p.1) p.2) := by
        have hmem : (u, w) ∈ {x : Euc 2 | ‖x‖ < P1.r₃} ×ˢ (Set.univ : Set (Euc 2)) := ⟨hlt, trivial⟩
        filter_upwards [(isOpen_lt continuous_norm continuous_const |>.prod isOpen_univ).mem_nhds hmem] with p hp
        exact P2.hGraw_in ρ p.1 p.2 hp.1.le
      have hσ_at : ContDiffAt ℝ ∞ SP.σ u :=
        SP.hσ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith [SP.hδσ_pos])))
      have hvx_at : ContDiffAt ℝ ∞ P1.v_ext u :=
        P1.hvext_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith [SP.hδσ_pos])))
      have hA_at : ContDiffAt ℝ ∞ TP.A (P1.v_ext u) :=
        TP.hA_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith [P1.hvext_in u hu.le])))
      have harg : ContDiffAt ℝ ∞ (fun p : Euc 2 × Euc 2 => (SP.σ p.1, ρ • TP.A (P1.v_ext p.1) p.2)) (u, w) :=
        (hσ_at.comp (u, w) contDiffAt_fst).prodMk
          (((hA_at.comp u hvx_at).comp (u, w) contDiffAt_fst).clm_apply contDiffAt_snd |>.const_smul ρ)
      exact ((S_fin.contMDiff_extMap _).comp (u, w) harg.contMDiffAt |>.congr_of_eventuallyEq hev).contMDiffWithinAt
    · push Not at hlt
      have hgt : P1.r₂ < ‖u‖ := by linarith [P1.hr_ord.2.2.2.1, P1.hr_ord.2.2.2.2.1]
      have hev : (fun p : Euc 2 × Euc 2 => P2.G_raw ρ p.1 p.2) =ᶠ[𝓝 (u, w)]
          fun p => S_fin.extMap (γ_punc (s31sNMBFun P1 (ρ, p)).1, (s31sNMBFun P1 (ρ, p)).2) := by
        have hmem : (u, w) ∈ {x : Euc 2 | P1.r₂ < ‖x‖} ×ˢ (Set.univ : Set (Euc 2)) := ⟨hgt, trivial⟩
        filter_upwards [(isOpen_lt continuous_const continuous_norm |>.prod isOpen_univ).mem_nhds hmem] with p hp
        exact P2.hGraw_out ρ p.1 p.2 hp.1.le
      have hB_at := s31s_nm_Bfun_contDiffAt hε_pos P1 P2 P3 hρ0 hρle hgt hu hw
      have ht := TP.hUtube_sub _ (P2.hB_in_tube ρ hρ0.le (hρle.trans P3.hρmax_tube) u w hgt.le hu.le hw.le)
      rw [s31s_euc4Fst_prod] at ht
      have hγ_at : ContDiffAt ℝ ∞ γ_punc (s31sNMBFun P1 (ρ, (u, w))).1 :=
        hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ht.1))
      have harg : ContDiffAt ℝ ∞ (fun p : Euc 2 × Euc 2 => (γ_punc (s31sNMBFun P1 (ρ, p)).1, (s31sNMBFun P1 (ρ, p)).2)) (u, w) :=
        (hγ_at.comp (u, w) (contDiffAt_fst.comp (u, w) hB_at)).prodMk (contDiffAt_snd.comp (u, w) hB_at)
      exact ((S_fin.contMDiff_extMap _).comp (u, w) harg.contMDiffAt |>.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hcl_cd : ContDiff ℝ ∞ (fun z : Euc4 => (P3.clampU (euc4FstCLM z), P3.clampW (euc4SndCLM z))) :=
    (P3.hclampU_cd.comp euc4FstCLM.contDiff).prodMk (P3.hclampW_cd.comp euc4SndCLM.contDiff)
  intro z
  have hcl_mem : (P3.clampU (euc4FstCLM z), P3.clampW (euc4SndCLM z)) ∈
      Metric.ball (0 : Euc 2) (1 + SP.δ_σ / 2) ×ˢ Metric.ball (0 : Euc 2) (5 / 4) :=
    ⟨mem_ball_zero_iff.mpr (P3.hclampU_lt _), mem_ball_zero_iff.mpr (P3.hclampW_lt _)⟩
  have hAt := (hraw_cd.contMDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hcl_mem)).comp z hcl_cd.contMDiff.contMDiffAt
  exact hAt.congr_of_eventuallyEq (Eventually.of_forall fun y => P3.hG_def ρ y)

set_option maxHeartbeats 400000 in
/-- Step 3: bijectivity of `fderiv` on all of `StandardHandle`. -/
private lemma s31s_nm_bijective
    {S_fin : CInfFramedSphere M K}
    (hReg : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (S_fin.framing (y, v)) ∘ sphereLocalFramedMap4D S_fin y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {F_str : Euc4 → M} {x_hit : Euc 2} {r_str_box ε_punc r₀ : ℝ}
    (hε_pos : 0 < ε_punc)
    {γ_punc : Euc 2 → Euc 3}
    (hγ_cd : ContDiffOn ℝ ∞ γ_punc (Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc)))
    (hγ_sphere : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → ‖γ_punc v‖ = 1)
    (hγ_imm : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → Function.Injective (fderiv ℝ γ_punc v))
    {TP : S31STubularPullback S_fin F_str x_hit r_str_box ε_punc γ_punc}
    {SP : S31SStereoPunctureData ε_punc r₀ γ_punc}
    (P1 : S31SNMPart1 S_fin F_str x_hit r_str_box ε_punc r₀ γ_punc TP SP)
    (P2 : S31SNMPart2 P1) (P3 : S31SNMPart3 P1 P2)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρle : ρ ≤ P3.ρ_max) (p : StandardHandle) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (P3.G ρ (handleToEuc4 p)) ∘ P3.G ρ) (handleToEuc4 p)) := by
  let z₀ : Euc4 := handleToEuc4 p
  have hopen_cl : IsOpen {z : Euc4 | ‖euc4FstCLM z‖ < 1 + SP.δ_σ / 4 ∧ ‖euc4SndCLM z‖ < 1 + 1 / 8} :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hz0_cl : z₀ ∈ {z : Euc4 | ‖euc4FstCLM z‖ < 1 + SP.δ_σ / 4 ∧ ‖euc4SndCLM z‖ < 1 + 1 / 8} :=
    ⟨by dsimp only [z₀]; rw [s31s_euc4Fst_handle]; linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos],
     by dsimp only [z₀]; rw [s31s_euc4Snd_handle]; linarith [mem_closedBall_zero_iff.mp p.2.2]⟩
  by_cases hle : ‖(p.1 : Euc 2)‖ ≤ P1.r_mid
  · let Φ_sph (z : Euc4) : M := S_fin.extMap (SP.σ (euc4FstCLM z), euc4SndCLM z)
    let Φ_in (z : Euc4) : Euc4 := euc2ProdToEuc4 (euc4FstCLM z, ρ • TP.A (P1.v_ext (euc4FstCLM z)) (euc4SndCLM z))
    have hev : P3.G ρ =ᶠ[𝓝 z₀] Φ_sph ∘ Φ_in := by
      filter_upwards [Filter.inter_mem (hopen_cl.mem_nhds hz0_cl)
        ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds
          (show ‖euc4FstCLM z₀‖ < P1.r₃ by dsimp only [z₀]; rw [s31s_euc4Fst_handle]; linarith [P1.hr_ord.2.2.2.2.1]))] with z hz
      rw [P3.hG_def, P3.hclampU_eq _ hz.1.1.le, P3.hclampW_eq _ hz.1.2.le]
      dsimp only [Function.comp_apply, Φ_sph, Φ_in]
      rw [s31s_euc4Fst_prod, s31s_euc4Snd_prod]
      exact P2.hGraw_in ρ (euc4FstCLM z) (euc4SndCLM z) hz.2.le
    have hAvx_at : ContDiffAt ℝ ∞ (fun u : Euc 2 => TP.A (P1.v_ext u)) p.1.1 :=
      (TP.hA_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
        (by linarith [P1.hvext_in p.1.1 (by linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos])])))).comp p.1.1
        (P1.hvext_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos]))))
    have hfst0 : euc4FstCLM z₀ = p.1.1 := s31s_euc4Fst_handle p
    have hsnd0 : euc4SndCLM z₀ = p.2.1 := s31s_euc4Snd_handle p
    let L_snd : Euc4 →L[ℝ] Euc 2 :=
      ρ • (((fderiv ℝ (fun u => TP.A (P1.v_ext u)) p.1.1).comp euc4FstCLM).flip p.2.1 + (TP.A (P1.v_ext p.1.1)).comp euc4SndCLM)
    have hΦin_fd : HasFDerivAt Φ_in (euc2ProdToEuc4CLM.comp (euc4FstCLM.prod L_snd)) z₀ := by
      have hA_z0 : HasFDerivAt (fun z : Euc4 => TP.A (P1.v_ext (euc4FstCLM z))) ((fderiv ℝ (fun u => TP.A (P1.v_ext u)) p.1.1).comp euc4FstCLM) z₀ := by
        have h1 : HasFDerivAt (fun u => TP.A (P1.v_ext u)) (fderiv ℝ (fun u => TP.A (P1.v_ext u)) p.1.1) (euc4FstCLM z₀) := by
          rw [hfst0]; exact (hAvx_at.differentiableAt (by simp)).hasFDerivAt
        exact h1.comp z₀ euc4FstCLM.hasFDerivAt
      have h3 := (hA_z0.clm_apply euc4SndCLM.hasFDerivAt).const_smul ρ
      have hL_eq : ρ • ((TP.A (P1.v_ext (euc4FstCLM z₀))).comp euc4SndCLM +
          ((fderiv ℝ (fun u => TP.A (P1.v_ext u)) p.1.1).comp euc4FstCLM).flip (euc4SndCLM z₀)) = L_snd :=
        ContinuousLinearMap.ext fun dz => by dsimp only [L_snd]; simp [hfst0, hsnd0, add_comm]
      rw [hL_eq] at h3
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp z₀ (euc4FstCLM.hasFDerivAt.prodMk h3)
    have hΦin_bij : Function.Bijective (fderiv ℝ Φ_in z₀) := by
      rw [hΦin_fd.fderiv]
      have hinj : Function.Injective (euc2ProdToEuc4CLM.comp (euc4FstCLM.prod L_snd)) := by
        rw [injective_iff_map_eq_zero]; intro dz h0
        have hprod := Function.LeftInverse.injective euc4ToEuc2Prod_euc2ProdToEuc4 (h0.trans (map_zero euc2ProdToEuc4CLM).symm)
        have hf0 : euc4FstCLM dz = 0 := by simpa using congrArg Prod.fst hprod
        have hs0 : ρ • (fderiv ℝ (fun u => TP.A (P1.v_ext u)) p.1.1 (euc4FstCLM dz) p.2.1 + TP.A (P1.v_ext p.1.1) (euc4SndCLM dz)) = 0 := by
          simpa [L_snd] using congrArg Prod.snd hprod
        rw [hf0, map_zero, zero_apply, zero_add] at hs0
        have hAs0 : TP.A (P1.v_ext p.1.1) (euc4SndCLM dz) = 0 := (smul_eq_zero.mp hs0).resolve_left hρ0.ne'
        have hs_eq : euc4SndCLM dz = 0 :=
          (TP.hA_bij (P1.v_ext p.1.1) (mem_ball_zero_iff.mpr (by linarith [P1.hvext_in p.1.1 (by linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos])]))).1
            (hAs0.trans (map_zero _).symm)
        rw [← s31s_euc4_fs dz, hf0, hs_eq]; exact map_zero euc2ProdToEuc4CLM
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hΦin_mem : Φ_in z₀ ∈ P1.U_sph := by
      rw [P1.hUsph_def]; dsimp only [Φ_in, z₀]
      refine ⟨by rw [s31s_euc4Fst_prod, s31s_euc4Fst_handle]; linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos], ?_⟩
      rw [s31s_euc4Snd_prod, s31s_euc4Fst_handle, s31s_euc4Snd_handle]
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      have h1 : ‖TP.A (P1.v_ext p.1.1) p.2.1‖ ≤ P1.C_A := (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul (P1.hCA_bd _ (P1.hvext_in p.1.1 (by linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos])))
          (mem_closedBall_zero_iff.mp p.2.2) (norm_nonneg _) P1.hCA_pos.le).trans_eq (mul_one _))
      have hρl : ρ ≤ 1 / (4 * P1.C_A) := hρle.trans (P3.hρmax_init.trans P2.hρinit_CA)
      have hCA_pos := P1.hCA_pos
      calc ρ * ‖TP.A (P1.v_ext p.1.1) p.2.1‖ ≤ (1 / (4 * P1.C_A)) * P1.C_A := mul_le_mul hρl h1 (norm_nonneg _) (by positivity)
        _ = 1 / 4 := by field_simp [hCA_pos.ne']
        _ < 1 := by norm_num
    have hval : P3.G ρ z₀ = Φ_sph (Φ_in z₀) := hev.self_of_nhds
    have hΦsph_diff : DifferentiableAt ℝ (chartAt Euc4 (P3.G ρ z₀) ∘ Φ_sph) (Φ_in z₀) := by
      have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (P3.G ρ z₀)) (Φ_sph (Φ_in z₀)) := by
        rw [← hval]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp (he_at.comp _ (P1.hΦsph_cd.contMDiffAt (P1.hUsph_open.mem_nhds hΦin_mem)))).differentiableAt (by simp)
    have hev_c : (chartAt Euc4 (P3.G ρ z₀) ∘ P3.G ρ) =ᶠ[𝓝 z₀] (chartAt Euc4 (P3.G ρ z₀) ∘ Φ_sph) ∘ Φ_in := hev.fun_comp _
    rw [hev_c.fderiv_eq, fderiv_comp z₀ hΦsph_diff hΦin_fd.differentiableAt, hval]
    exact (P1.hΦsph_bij (Φ_in z₀) hΦin_mem).comp hΦin_bij
  · push Not at hle
    let Ψ₁ (z : Euc4) : M := S_fin.extMap (γ_punc (euc4FstCLM z), euc4SndCLM z)
    let Φ_out (z : Euc4) : Euc4 := euc2ProdToEuc4 (s31sNMBFun P1 (ρ, s31sEuc4ToEuc2ProdCLM z))
    have hev : P3.G ρ =ᶠ[𝓝 z₀] Ψ₁ ∘ Φ_out := by
      filter_upwards [Filter.inter_mem (hopen_cl.mem_nhds hz0_cl)
        ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds
          (show P1.r₂ < ‖euc4FstCLM z₀‖ by dsimp only [z₀]; rw [s31s_euc4Fst_handle]; linarith [P1.hr_ord.2.2.2.1]))] with z hz
      rw [P3.hG_def, P3.hclampU_eq _ hz.1.1.le, P3.hclampW_eq _ hz.1.2.le]
      dsimp only [Function.comp_apply, Ψ₁, Φ_out]
      rw [s31s_euc4Fst_prod, s31s_euc4Snd_prod]
      exact P2.hGraw_out ρ (euc4FstCLM z) (euc4SndCLM z) hz.2.le
    have hB_bij : Function.Bijective (fderiv ℝ (fun q : Euc 2 × Euc 2 => s31sNMBFun P1 (ρ, q)) (p.1.1, p.2.1)) :=
      P1.hBI_bij ρ hρ0 (hρle.trans P3.hρmax_bi) p.1.1 p.2.1 (by linarith [P1.hr_ord.2.2.2.1])
        (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)
    have hz0_prod : s31sEuc4ToEuc2ProdCLM z₀ = (p.1.1, p.2.1) :=
      Prod.ext (s31s_euc4Fst_handle p) (s31s_euc4Snd_handle p)
    have hB_diff : DifferentiableAt ℝ (fun q : Euc 2 × Euc 2 => s31sNMBFun P1 (ρ, q)) (s31sEuc4ToEuc2ProdCLM z₀) := by
      rw [hz0_prod]
      exact (s31s_nm_Bfun_contDiffAt hε_pos P1 P2 P3 hρ0 hρle (by linarith [P1.hr_ord.2.2.2.1])
        (by linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos])
        (by linarith [mem_closedBall_zero_iff.mp p.2.2])).differentiableAt (by simp)
    have hΦout_fd : HasFDerivAt Φ_out (euc2ProdToEuc4CLM.comp ((fderiv ℝ (fun q : Euc 2 × Euc 2 => s31sNMBFun P1 (ρ, q)) (p.1.1, p.2.1)).comp s31sEuc4ToEuc2ProdCLM)) z₀ := by
      have h1 := euc2ProdToEuc4CLM.hasFDerivAt.comp z₀ (hB_diff.hasFDerivAt.comp z₀ s31sEuc4ToEuc2ProdCLM.hasFDerivAt)
      rw [hz0_prod] at h1; exact h1
    have hΦout_bij : Function.Bijective (fderiv ℝ Φ_out z₀) := by
      rw [hΦout_fd.fderiv]
      have h1 : Function.Bijective euc2ProdToEuc4CLM :=
        ⟨Function.LeftInverse.injective euc4ToEuc2Prod_euc2ProdToEuc4, Function.RightInverse.surjective euc2ProdToEuc4_euc4ToEuc2Prod⟩
      have h2 : Function.Bijective s31sEuc4ToEuc2ProdCLM :=
        ⟨fun a b hab => by rw [← s31s_euc4_fs a, ← s31s_euc4_fs b]; exact congrArg euc2ProdToEuc4 hab,
         fun q => ⟨euc2ProdToEuc4 q, by rw [s31sEuc4ToEuc2ProdCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]⟩⟩
      exact h1.comp (hB_bij.comp h2)
    have hΦout_tube : Φ_out z₀ ∈ TP.U_tube := by
      dsimp only [Φ_out]; rw [hz0_prod]
      exact P2.hB_in_tube ρ hρ0.le (hρle.trans P3.hρmax_tube) p.1.1 p.2.1
        (by linarith [P1.hr_ord.2.2.2.1]) (by linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos])
        (by linarith [mem_closedBall_zero_iff.mp p.2.2])
    have hval : P3.G ρ z₀ = Ψ₁ (Φ_out z₀) := hev.self_of_nhds
    have hΨ₁_bij_at : Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ₁ (Φ_out z₀)) ∘ Ψ₁) (Φ_out z₀)) := by
      have ht := TP.hUtube_sub _ hΦout_tube
      let w_t : ClosedD2 := ⟨euc4SndCLM (Φ_out z₀), mem_closedBall_zero_iff.mpr ht.2.le⟩
      have h1 := s31s_sphere_framed_bijective_of_imm S_fin hReg Metric.isOpen_ball hγ_cd
        (fun v hv => hγ_sphere v (mem_ball_zero_iff.mp hv)) (fun v hv => hγ_imm v (mem_ball_zero_iff.mp hv))
        (mem_ball_zero_iff.mpr ht.1) w_t
      change Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ₁ (Φ_out z₀)) ∘ Ψ₁) (euc2ProdToEuc4 (euc4FstCLM (Φ_out z₀), euc4SndCLM (Φ_out z₀)))) at h1
      rwa [s31s_euc4_fs] at h1
    have hΨ₁_diff : DifferentiableAt ℝ (chartAt Euc4 (P3.G ρ z₀) ∘ Ψ₁) (Φ_out z₀) := by
      have ht := TP.hUtube_sub _ hΦout_tube
      have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (P3.G ρ z₀)) (Ψ₁ (Φ_out z₀)) := by
        rw [← hval]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      have hΨ₁_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ₁ (Φ_out z₀) :=
        (S_fin.contMDiff_extMap _).comp (Φ_out z₀)
          (((hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ht.1))).comp (Φ_out z₀) euc4FstCLM.contDiff.contDiffAt).prodMk
            euc4SndCLM.contDiff.contDiffAt).contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp (he_at.comp _ hΨ₁_at)).differentiableAt (by simp)
    have hev_c : (chartAt Euc4 (P3.G ρ z₀) ∘ P3.G ρ) =ᶠ[𝓝 z₀] (chartAt Euc4 (P3.G ρ z₀) ∘ Ψ₁) ∘ Φ_out := hev.fun_comp _
    rw [hev_c.fderiv_eq, fderiv_comp z₀ hΨ₁_diff hΦout_fd.differentiableAt, hval]
    exact hΨ₁_bij_at.comp hΦout_bij

set_option maxHeartbeats 400000 in
/-- Step 4: injectivity on `{1/2 ≤ ‖u‖ ≤ 1, ‖w‖ ≤ 1}`. -/
private lemma s31s_nm_collar_inj
    {S_fin : CInfFramedSphere M K} {F_str : Euc4 → M} {x_hit : Euc 2} {r_str_box ε_punc r₀ : ℝ}
    {γ_punc : Euc 2 → Euc 3} {TP : S31STubularPullback S_fin F_str x_hit r_str_box ε_punc γ_punc}
    {SP : S31SStereoPunctureData ε_punc r₀ γ_punc}
    (hε_pos : 0 < ε_punc)
    (P1 : S31SNMPart1 S_fin F_str x_hit r_str_box ε_punc r₀ γ_punc TP SP)
    (P2 : S31SNMPart2 P1) (P3 : S31SNMPart3 P1 P2)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρle : ρ ≤ P3.ρ_max) :
    Set.InjOn (P3.G ρ) {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  let u₁ := (euc4ToEuc2Prod z₁).1; let w₁ := (euc4ToEuc2Prod z₁).2
  let u₂ := (euc4ToEuc2Prod z₂).1; let w₂ := (euc4ToEuc2Prod z₂).2
  have hGeq : P2.G_raw ρ u₁ w₁ = P2.G_raw ρ u₂ w₂ := by
    rw [P3.hG_def, P3.hG_def, s31s_euc4Fst_eq z₁, s31s_euc4Snd_eq z₁, s31s_euc4Fst_eq z₂, s31s_euc4Snd_eq z₂] at hEq
    rwa [P3.hclampU_eq u₁ (by linarith [hz₁.2.1, SP.hδσ_pos]), P3.hclampW_eq w₁ (by linarith [hz₁.2.2]),
      P3.hclampU_eq u₂ (by linarith [hz₂.2.1, SP.hδσ_pos]), P3.hclampW_eq w₂ (by linarith [hz₂.2.2])] at hEq
  have hclose : ‖u₁ - u₂‖ < P3.δ_sep := by
    by_contra hge; push Not at hge
    exact P3.hFar_ne ρ hρ0.le (hρle.trans P3.hρmax_far) u₁ w₁ u₂ w₂ hz₁.1 hz₁.2.1 hz₁.2.2 hz₂.1 hz₂.2.1 hz₂.2.2 hge hGeq
  have hclose_u : ‖u₁ - u₂‖ < P1.δ_u := hclose.trans_le P3.hδsep_u
  have hclose_r : ‖u₁ - u₂‖ < (P1.r₃ - P1.r₂) / 2 := hclose.trans_le P3.hδsep_r
  suffices hpair : u₁ = u₂ ∧ w₁ = w₂ by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hpair.1 hpair.2)
  by_cases h1 : ‖u₁‖ ≤ P1.r_mid ∧ ‖u₂‖ ≤ P1.r_mid
  · rw [P2.hGraw_in ρ u₁ w₁ (h1.1.trans P1.hr_ord.2.2.2.2.1.le), P2.hGraw_in ρ u₂ w₂ (h1.2.trans P1.hr_ord.2.2.2.2.1.le)] at hGeq
    have hin_th (u w : Euc 2) (hu : 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
        euc2ProdToEuc4 (u, ρ • TP.A (P1.v_ext u) w) ∈ Metric.thickening P1.r_sph P1.K_half := by
      rw [Metric.mem_thickening_iff]
      refine ⟨euc2ProdToEuc4 (u, 0), by rw [P1.hKhalf_def]; exact ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖euc2ProdToEuc4 (u, ρ • TP.A (P1.v_ext u) w) - euc2ProdToEuc4 (u, 0)‖ ^ 2 = ‖ρ • TP.A (P1.v_ext u) w‖ ^ 2 := by
        rw [v0_euc4_norm_sq_split, map_sub, map_sub, s31s_euc4Fst_prod, s31s_euc4Fst_prod,
          s31s_euc4Snd_prod, s31s_euc4Snd_prod, sub_self, sub_zero, norm_zero]; ring
      have hn : ‖euc2ProdToEuc4 (u, ρ • TP.A (P1.v_ext u) w) - euc2ProdToEuc4 (u, 0)‖ = ‖ρ • TP.A (P1.v_ext u) w‖ := by
        nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (u, ρ • TP.A (P1.v_ext u) w) - euc2ProdToEuc4 (u, 0)), norm_nonneg (ρ • TP.A (P1.v_ext u) w)]
      rw [hn, norm_smul, Real.norm_of_nonneg hρ0.le]
      have hA1 : ‖TP.A (P1.v_ext u) w‖ ≤ P1.C_A := (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul (P1.hCA_bd _ (P1.hvext_in u (by linarith [hu.2, SP.hδσ_pos]))) hw (norm_nonneg _) P1.hCA_pos.le).trans_eq (mul_one _))
      have hρl : ρ ≤ P1.r_sph / (4 * P1.C_A) := hρle.trans (P3.hρmax_init.trans P2.hρinit_sph)
      have hCA_pos := P1.hCA_pos; have hrsph_pos := P1.hrsph_pos
      calc ρ * ‖TP.A (P1.v_ext u) w‖ ≤ (P1.r_sph / (4 * P1.C_A)) * P1.C_A := mul_le_mul hρl hA1 (norm_nonneg _) (by positivity)
        _ = P1.r_sph / 4 := by field_simp [hCA_pos.ne']
        _ < P1.r_sph := by linarith only [hrsph_pos]
    have hΦeq : S_fin.extMap (SP.σ (euc4FstCLM (euc2ProdToEuc4 (u₁, ρ • TP.A (P1.v_ext u₁) w₁))),
          euc4SndCLM (euc2ProdToEuc4 (u₁, ρ • TP.A (P1.v_ext u₁) w₁))) =
        S_fin.extMap (SP.σ (euc4FstCLM (euc2ProdToEuc4 (u₂, ρ • TP.A (P1.v_ext u₂) w₂))),
          euc4SndCLM (euc2ProdToEuc4 (u₂, ρ • TP.A (P1.v_ext u₂) w₂))) := by
      rw [s31s_euc4Fst_prod, s31s_euc4Fst_prod, s31s_euc4Snd_prod, s31s_euc4Snd_prod]; exact hGeq
    have hzeq := Function.LeftInverse.injective euc4ToEuc2Prod_euc2ProdToEuc4
      (P1.hrsph_inj (hin_th u₁ w₁ ⟨hz₁.1, hz₁.2.1⟩ hz₁.2.2) (hin_th u₂ w₂ ⟨hz₂.1, hz₂.2.1⟩ hz₂.2.2) hΦeq)
    have hueq : u₁ = u₂ := (Prod.mk.inj hzeq).1
    have hweq : ρ • TP.A (P1.v_ext u₁) w₁ = ρ • TP.A (P1.v_ext u₂) w₂ := (Prod.mk.inj hzeq).2
    rw [← hueq] at hweq
    have hAw := smul_right_injective (Euc 2) hρ0.ne' hweq
    exact ⟨hueq, (TP.hA_bij (P1.v_ext u₁) (mem_ball_zero_iff.mpr (by linarith [P1.hvext_in u₁ (by linarith [hz₁.2.1, SP.hδσ_pos])]))).1 hAw⟩
  · have hge_r2 : P1.r₂ ≤ ‖u₁‖ ∧ P1.r₂ ≤ ‖u₂‖ := by
      have htr1 := norm_sub_norm_le u₁ u₂; have htr2 := norm_sub_norm_le u₂ u₁; rw [norm_sub_rev] at htr2
      by_cases hu1 : P1.r_mid < ‖u₁‖
      · exact ⟨by linarith [P1.hr_ord.2.2.2.1], by linarith [P1.hr_mid_eq]⟩
      · push Not at hu1
        have hu2 : P1.r_mid < ‖u₂‖ := by by_contra hle2; push Not at hle2; exact h1 ⟨hu1, hle2⟩
        exact ⟨by linarith [P1.hr_mid_eq], by linarith [P1.hr_ord.2.2.2.1]⟩
    rw [P2.hGraw_out ρ u₁ w₁ hge_r2.1, P2.hGraw_out ρ u₂ w₂ hge_r2.2] at hGeq
    have hB1 := P2.hB_in_tube ρ hρ0.le (hρle.trans P3.hρmax_tube) u₁ w₁ hge_r2.1 (by linarith [hz₁.2.1, SP.hδσ_pos]) (by linarith [hz₁.2.2])
    have hB2 := P2.hB_in_tube ρ hρ0.le (hρle.trans P3.hρmax_tube) u₂ w₂ hge_r2.2 (by linarith [hz₂.2.1, SP.hδσ_pos]) (by linarith [hz₂.2.2])
    have hBeq : s31sNMBFun P1 (ρ, (u₁, w₁)) = s31sNMBFun P1 (ρ, (u₂, w₂)) :=
      Function.LeftInverse.injective euc4ToEuc2Prod_euc2ProdToEuc4
        (TP.hUtube_inj hB1 hB2 (by dsimp only; rw [s31s_euc4Fst_prod, s31s_euc4Fst_prod, s31s_euc4Snd_prod, s31s_euc4Snd_prod]; exact hGeq))
    exact P1.hBI_inj ρ hρ0 (hρle.trans P3.hρmax_bi) u₁ u₂ w₁ w₂ hge_r2.1 hz₁.2.1 hge_r2.2 hz₂.2.1 hclose_u hz₁.2.2 hz₂.2.2 hBeq

set_option maxHeartbeats 400000 in
/-- **Master Normal-Frame Blend Builder (`s31s_build_normal_matched_family`)**. -/
theorem s31s_build_normal_matched_family
    (S_fin : CInfFramedSphere M K)
    (hReg : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (S_fin.framing (y, v)) ∘ sphereLocalFramedMap4D S_fin y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {F_str : Euc4 → M} {x_hit : Euc 2} {r_str_box ε_punc r₀ : ℝ}
    (hε_pos : 0 < ε_punc)
    {γ_punc : Euc 2 → Euc 3}
    (hγ_cd : ContDiffOn ℝ ∞ γ_punc (Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc)))
    (hγ_sphere : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → ‖γ_punc v‖ = 1)
    (hγ_imm : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → Function.Injective (fderiv ℝ γ_punc v))
    (TP : S31STubularPullback S_fin F_str x_hit r_str_box ε_punc γ_punc)
    (SP : S31SStereoPunctureData ε_punc r₀ γ_punc)
    (hCore_half_inj : Set.InjOn (fun u : Euc 2 => S_fin.extMap (SP.σ u, 0))
      {u : Euc 2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) :
    Nonempty (S31SNormalMatchedFamily S_fin F_str x_hit r_str_box ε_punc r₀ γ_punc SP) := by
  obtain ⟨P1⟩ := s31s_nm_build_part1 S_fin hReg hε_pos hγ_cd TP SP hCore_half_inj
  obtain ⟨P2⟩ := s31s_nm_build_part2 hε_pos hγ_cd P1
  obtain ⟨P3⟩ := s31s_nm_build_part3 hCore_half_inj P1 P2
  exact ⟨{
    G := P3.G, ρ_max := P3.ρ_max, r₄ := P1.r₄, hρmax_pos := P3.hρmax_pos, h2ρmax_lt := P3.h2ρmax_lt
    hr₄_lo := by linarith [P1.hr_ord.2.1, P1.hr_ord.2.2.1, P1.hr_ord.2.2.2.1, P1.hr_ord.2.2.2.2.1, P1.hr_ord.2.2.2.2.2.1]
    hr₄_lt1 := P1.hr_ord.2.2.2.2.2.2
    hG_cd := fun ρ hρ0 hρle => s31s_nm_contMDiff hε_pos hγ_cd P1 P2 P3 hρ0 hρle
    hG_joint_cont := by
      refine (P2.hGraw_joint_cont.comp (continuousOn_fst.prodMk (continuous_euc4ToEuc2Prod.comp continuous_snd).continuousOn) ?_).congr ?_
      · rintro ⟨ρ, z⟩ ⟨hρ, ⟨p, _, rfl⟩⟩
        refine ⟨⟨hρ.1, hρ.2.trans P3.hρmax_tube⟩, ?_, ?_⟩
        · dsimp only [Function.comp_apply]
          rw [mem_closedBall_zero_iff, ← s31s_euc4Fst_eq, s31s_euc4Fst_handle]
          linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos]
        · dsimp only [Function.comp_apply]
          rw [mem_closedBall_zero_iff, ← s31s_euc4Snd_eq, s31s_euc4Snd_handle]
          linarith [mem_closedBall_zero_iff.mp p.2.2]
      · rintro ⟨ρ, z⟩ ⟨_, ⟨p, _, rfl⟩⟩
        dsimp only [Function.comp_apply]
        rw [P3.hG_def, ← s31s_euc4Fst_eq, ← s31s_euc4Snd_eq, s31s_euc4Fst_handle, s31s_euc4Snd_handle,
          P3.hclampU_eq p.1.1 (by linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos]),
          P3.hclampW_eq p.2.1 (by linarith [mem_closedBall_zero_iff.mp p.2.2])]
    hG_zero := fun p => by
      rw [P3.hG_def, s31s_euc4Fst_handle, s31s_euc4Snd_handle,
        P3.hclampU_eq p.1.1 (by linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos]),
        P3.hclampW_eq p.2.1 (by linarith [mem_closedBall_zero_iff.mp p.2.2])]
      exact P2.hGraw0 p.1.1 p.2.1 (by linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos])
    hG_core := fun ρ hρ0 hρle u hu => by
      rw [P3.hG_def, s31s_euc4Fst_prod, s31s_euc4Snd_prod, P3.hclampU_eq u hu, P3.hclampW_eq 0 (by simp; norm_num)]
      by_cases hle : ‖u‖ ≤ P1.r_mid
      · rw [P2.hGraw_in ρ u 0 (hle.trans P1.hr_ord.2.2.2.2.1.le), map_zero, smul_zero]
      · push Not at hle; rw [P2.hGraw_out ρ u 0 (by linarith [P1.hr_ord.2.2.2.1])]
        have hlo : 1 - SP.δ_col ≤ ‖u‖ := by linarith [P1.hr_ord.2.1, P1.hr_ord.2.2.1, P1.hr_ord.2.2.2.1]
        have hHz := TP.hH_zero (P1.v_col u) (mem_ball_zero_iff.mpr (by linarith [P1.hvcol_lt u hlo (by linarith [SP.hδσ_pos])]))
        have hBeq : s31sNMBFun P1 (ρ, (u, 0)) = (P1.v_col u, 0) := by
          dsimp only [s31sNMBFun]; rw [map_zero, smul_zero, hHz, ← add_smul, sub_add_cancel, one_smul]
        rw [hBeq, P1.hvcol_def, SP.hσ_collar u hlo (by linarith [SP.hδσ_pos])]
    hG_collar_out := fun ρ hρ0 hρle u w hu_lo hu_hi hw => by
      rw [P3.hG_def, s31s_euc4Fst_prod, s31s_euc4Snd_prod, P3.hclampU_eq u hu_hi, P3.hclampW_eq w (by linarith)]
      rw [P2.hGraw_out ρ u w (by linarith [P1.hr_ord.2.2.2.1, P1.hr_ord.2.2.2.2.1, P1.hr_ord.2.2.2.2.2.1])]
      have hBeq : s31sNMBFun P1 (ρ, (u, w)) = TP.H (P1.v_col u, ρ • w) := by
        dsimp only [s31sNMBFun]; rw [P1.hχ₂_one _ hu_lo, sub_self, zero_smul, zero_add, one_smul]
      rw [hBeq]
      have hρw : ‖ρ • w‖ < TP.ρ_H := by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le]
        have hρl : ρ ≤ TP.ρ_H / 2 := hρle.trans (P3.hρmax_init.trans P2.hρinit_H)
        calc ρ * ‖w‖ ≤ (TP.ρ_H / 2) * 1 := mul_le_mul hρl hw (norm_nonneg _) (half_pos TP.hρH_pos).le
          _ < TP.ρ_H := by linarith only [TP.hρH_pos]
      have hlo : 1 - SP.δ_col ≤ ‖u‖ := by
        linarith [P1.hr_ord.2.1, P1.hr_ord.2.2.1, P1.hr_ord.2.2.2.1, P1.hr_ord.2.2.2.2.1, P1.hr_ord.2.2.2.2.2.1]
      have hEq := TP.hH_eq (P1.v_col u) (ρ • w) (by linarith [P1.hvcol_lt u hlo (by linarith [SP.hδσ_pos])]) hρw
      exact hEq.trans (congrArg (fun v => F_str (euc2ProdToEuc4 (x_hit + ρ • w, v))) (P1.hvcol_def u))
    hG_in_Sfin_framing := fun ρ hρ0 hρle p => by
      rw [P3.hG_def, s31s_euc4Fst_handle, s31s_euc4Snd_handle,
        P3.hclampU_eq p.1.1 (by linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos]),
        P3.hclampW_eq p.2.1 (by linarith [mem_closedBall_zero_iff.mp p.2.2])]
      by_cases hle : ‖(p.1 : Euc 2)‖ ≤ P1.r_mid
      · rw [P2.hGraw_in ρ p.1.1 p.2.1 (hle.trans P1.hr_ord.2.2.2.2.1.le)]
        have hAn : ‖ρ • TP.A (P1.v_ext p.1.1) p.2.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg hρ0.le]
          have h1 : ‖TP.A (P1.v_ext p.1.1) p.2.1‖ ≤ P1.C_A := (ContinuousLinearMap.le_opNorm _ _).trans
            ((mul_le_mul (P1.hCA_bd _ (P1.hvext_in p.1.1 (by linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos])))
              (mem_closedBall_zero_iff.mp p.2.2) (norm_nonneg _) P1.hCA_pos.le).trans_eq (mul_one _))
          have hρl : ρ ≤ 1 / (4 * P1.C_A) := hρle.trans (P3.hρmax_init.trans P2.hρinit_CA)
          have hCA_pos := P1.hCA_pos
          calc ρ * ‖TP.A (P1.v_ext p.1.1) p.2.1‖ ≤ (1 / (4 * P1.C_A)) * P1.C_A := mul_le_mul hρl h1 (norm_nonneg _) (by positivity)
            _ = 1 / 4 := by field_simp [hCA_pos.ne']
            _ ≤ 1 := by norm_num
        exact ⟨(⟨SP.σ p.1.1, mem_sphere_zero_iff_norm.mpr (SP.hσ_sphere p.1.1 (by linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos]))⟩,
          ⟨ρ • TP.A (P1.v_ext p.1.1) p.2.1, mem_closedBall_zero_iff.mpr hAn⟩), (S_fin.extMap_eq _ _).symm⟩
      · push Not at hle; rw [P2.hGraw_out ρ p.1.1 p.2.1 (by linarith [P1.hr_ord.2.2.2.1])]
        have ht := TP.hUtube_sub _ (P2.hB_in_tube ρ hρ0.le (hρle.trans P3.hρmax_tube) p.1.1 p.2.1
          (by linarith [P1.hr_ord.2.2.2.1]) (by linarith [mem_closedBall_zero_iff.mp p.1.2, SP.hδσ_pos])
          (by linarith [mem_closedBall_zero_iff.mp p.2.2]))
        rw [s31s_euc4Fst_prod, s31s_euc4Snd_prod] at ht
        exact ⟨(⟨γ_punc (s31sNMBFun P1 (ρ, (p.1.1, p.2.1))).1, mem_sphere_zero_iff_norm.mpr (hγ_sphere _ ht.1)⟩,
          ⟨(s31sNMBFun P1 (ρ, (p.1.1, p.2.1))).2, mem_closedBall_zero_iff.mpr ht.2.le⟩), (S_fin.extMap_eq _ _).symm⟩
    hG_bij := fun ρ hρ0 hρle p => s31s_nm_bijective hReg hε_pos hγ_cd hγ_sphere hγ_imm P1 P2 P3 hρ0 hρle p
    hG_collar_inj := fun ρ hρ0 hρle => s31s_nm_collar_inj hε_pos P1 P2 P3 hρ0 hρle }⟩

end S31SNormalMatchedFamilySec

#print axioms s31s_exists_small_param_in_open
#print axioms s31s_build_normal_matched_family

end Poincare4DModern.Core
