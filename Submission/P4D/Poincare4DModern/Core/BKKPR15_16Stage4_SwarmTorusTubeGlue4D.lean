import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStraighten4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SlabAndTube4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryOps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Reusable 4-Bit-Sign `tubeNeck4D` Collar Gluing Engine (`SwarmTorusTubeGlue4D`)

Provides the smooth 4D tubing-collar gluing engine shared by BOTH BKKPR Proposition 16.2 Step 1
(`P1ATorusChartPieces_piece`) and Step 3 (`smooth_cap_tube_into_gropes`):

1. **Section 1 — Radial `GL⁺(2, ℝ)` Embedding (`exists_gl2PosRadial_embed`)**:
   Given any `A, C ∈ GL⁺(2, ℝ)`, builds a smooth map
   `Φ(y, w) = (exp(M * (ψ(‖y‖) - 1)) • γ_A(ψ(‖y‖)) y, γ_C(ψ(‖y‖)) w)`
   that equals `(exp(-M) • y, w)` on `‖y‖ ≤ 59/64`, equals `(A y, C w)` on `‖y‖ ≥ 61/64`, is
   globally injective on `{y ≠ 0}` with everywhere-bijective `fderiv`, and maps `{‖y‖ > 58/64}`
   strictly outside `closedBall 0 (exp(-M) * (58/64))`.
2. **Section 2 — Compact `C¹`-Stability & Hadamard Rescaled Collar Match
   (`exists_radial_collar_match_4d`)**:
   Blends `Φ` smoothly on `‖y‖ ∈ [61/64, 63/64]` into the rescaled transition map
   `H_{r, ρ}(y, w) = (r⁻¹ • H₁(r • y, ρ • w), ρ⁻¹ • H₂(r • y, ρ • w))` whenever `H₂(u, 0) = 0`
   near `0`, preserving bijective `fderiv`, global injectivity, and radial norm separation for all
   small `r` and all `ρ ≪ r`.
3. **Section 3 — 4-Bit-Sign Matched `tubeNeck4D` Embedding (`exists_matched_tubeNeck4D`)**:
   Given a guide-arc chart `Ψ(y, (s, t))` along `{y = 0, s ∈ [0, L], t = 0}`, a transverse start
   sheet `F_start` at `s = 0`, and a transverse end sheet `F_end_base` at `s = L`, chooses 4
   independent reflection bits `(b_y, b_perp, b_q, sgnV1)` forcing all four 2×2 Jacobians into
   `GL⁺(2, ℝ)`, shears both ends fixing `{y = 0}` setwise, and patches the two collars with
   `tubeNeck4D 1 L wScale` into a single smooth regular injective chart `φ_tube` on an open
   neighborhood `U_tube ⊇ tubeNeck4D 1 L wScale '' K_ann`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

/-! ## Section 1 — Radial `GL⁺(2, ℝ)` Embedding `exists_gl2PosRadial_embed` -/

section GL2PosRadialEmbed

private lemma tg_euc4FstCLM_apply (z : Euc4) : euc4FstCLM z = (euc4ToEuc2Prod z).1 := rfl
private lemma tg_euc4SndCLM_apply (z : Euc4) : euc4SndCLM z = (euc4ToEuc2Prod z).2 := rfl
private lemma tg_euc2ProdToEuc4CLM_apply (p : Euc 2 × Euc 2) :
    euc2ProdToEuc4CLM p = euc2ProdToEuc4 p := rfl
private lemma tg_euc2ProdToEuc4_zero : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
  ext i; fin_cases i <;> simp [euc2ProdToEuc4]

private lemma tg_cthickening_subset_thickening {K : Set Euc4} {δ₁ δ₀ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hlt : δ₁ < δ₀) : Metric.cthickening δ₁ K ⊆ Metric.thickening δ₀ K :=
  Metric.cthickening_subset_thickening' (hδ₁.trans_lt hlt) hlt K

private lemma tg_isCompact_cthickening {K : Set Euc4} (hK : IsCompact K) (δ : ℝ) :
    IsCompact (Metric.cthickening δ K) :=
  hK.cthickening

/-- Smooth radial cutoff `ψ(r) = 0` on `r ≤ 59/64`, `ψ(r) = 1` on `r ≥ 61/64`. -/
def radialCollarPsi (r : ℝ) : ℝ :=
  Real.smoothTransition ((r - 59 / 64) / (2 / 64))

/-- Smooth radial cutoff `χ(r) = 0` on `r ≤ 61/64`, `χ(r) = 1` on `r ≥ 63/64`. -/
def radialCollarChi (r : ℝ) : ℝ :=
  Real.smoothTransition ((r - 61 / 64) / (2 / 64))

lemma contDiff_radialCollarPsi : ContDiff ℝ ∞ radialCollarPsi :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma contDiff_radialCollarChi : ContDiff ℝ ∞ radialCollarChi :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma radialCollarPsi_eq_zero {r : ℝ} (hr : r ≤ 59 / 64) : radialCollarPsi r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

lemma radialCollarPsi_eq_one {r : ℝ} (hr : 61 / 64 ≤ r) : radialCollarPsi r = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 2 / 64)).mpr (by linarith))

lemma radialCollarPsi_mem_Icc (r : ℝ) : radialCollarPsi r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma radialCollarChi_eq_zero {r : ℝ} (hr : r ≤ 61 / 64) : radialCollarChi r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

lemma radialCollarChi_eq_one {r : ℝ} (hr : 63 / 64 ≤ r) : radialCollarChi r = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 2 / 64)).mpr (by linarith))

lemma radialCollarChi_mem_Icc (r : ℝ) : radialCollarChi r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma radialCollarPsi_mono : Monotone radialCollarPsi := by
  intro a b hab
  unfold radialCollarPsi
  have hle : (a - 59 / 64) / (2 / 64) ≤ (b - 59 / 64) / (2 / 64) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hab _) (by norm_num)
  by_cases ha : (a - 59 / 64) / (2 / 64) ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos ha]; exact Real.smoothTransition.nonneg _
  · by_cases hb : 1 ≤ (b - 59 / 64) / (2 / 64)
    · rw [Real.smoothTransition.one_of_one_le hb]; exact Real.smoothTransition.le_one _
    · push Not at ha hb
      exact strictMonoOn_smoothTransition.monotoneOn
        ⟨ha.le, by linarith⟩ ⟨by linarith, hb.le⟩ hle

lemma deriv_radialCollarPsi_nonneg (r : ℝ) : 0 ≤ deriv radialCollarPsi r :=
  radialCollarPsi_mono.deriv_nonneg

/-- Smoothly evaluate a smooth `ℝ → (Euc 2 →L[ℝ] Euc 2)` path in coordinates to get continuity
in operator norm and uniform Lipschitz/inverse bounds on `[0, 1]`. -/
private lemma continuous_clm_of_smooth_eval {γ : ℝ → (Euc 2 →L[ℝ] Euc 2)}
    (hγ : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => γ p.1 p.2)) :
    Continuous γ ∧ ContDiff ℝ ∞ (fun t : ℝ => γ t) := by
  -- Express `γ t` via its columns `γ t euc2E0`, `γ t euc2E1`:
  have hcol0 : ContDiff ℝ ∞ (fun t : ℝ => γ t euc2E0) :=
    hγ.comp (contDiff_id.prodMk contDiff_const)
  have hcol1 : ContDiff ℝ ∞ (fun t : ℝ => γ t euc2E1) :=
    hγ.comp (contDiff_id.prodMk contDiff_const)
  let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hEq : γ = fun t => p0.smulRight (γ t euc2E0) + p1.smulRight (γ t euc2E1) := by
    funext t
    ext v
    have hv := euc2_decomp v
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    simp [p0, p1]
  have hsmul0 : ContDiff ℝ ∞ (fun t : ℝ => p0.smulRight (γ t euc2E0)) :=
    (ContinuousLinearMap.smulRightL ℝ (Euc 2) (Euc 2) p0).contDiff.comp hcol0
  have hsmul1 : ContDiff ℝ ∞ (fun t : ℝ => p1.smulRight (γ t euc2E1)) :=
    (ContinuousLinearMap.smulRightL ℝ (Euc 2) (Euc 2) p1).contDiff.comp hcol1
  have hcd : ContDiff ℝ ∞ γ := by rw [hEq]; exact hsmul0.add hsmul1
  exact ⟨hcd.continuous, hcd⟩

/-- Uniform inverse-operator-norm bound on compact `[0, 1]` for a continuous path of bijective
linear endomorphisms of `Euc 2`. -/
private lemma exists_gl2_path_bounds {γ : ℝ → (Euc 2 →L[ℝ] Euc 2)}
    (hγ : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => γ p.1 p.2))
    (hbij : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Bijective (γ t)) :
    ∃ (C_inv C_lip : ℝ), 0 < C_inv ∧ 0 < C_lip ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : Euc 2, ‖v‖ ≤ C_inv * ‖γ t v‖) ∧
      (∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
        ‖γ t₁ - γ t₂‖ ≤ C_lip * |t₁ - t₂|) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv γ t‖ ≤ C_lip) := by
  obtain ⟨hγ_cont, hγ_cd⟩ := continuous_clm_of_smooth_eval hγ
  -- Lower bound `m > 0` on `‖γ t u‖` for `(t, u) ∈ [0, 1] × S¹`:
  have hK_cpt : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Euc 2) 1) :=
    isCompact_Icc.prod (isCompact_sphere _ _)
  have hK_ne : (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Euc 2) 1).Nonempty :=
    ⟨(0, euc2E0), ⟨⟨le_rfl, zero_le_one⟩, by
      rw [mem_sphere_zero_iff_norm]; simp [euc2E0, EuclideanSpace.norm_eq]⟩⟩
  have hnorm_cont : Continuous (fun p : ℝ × Euc 2 => ‖γ p.1 p.2‖) :=
    hγ.continuous.norm
  obtain ⟨p_min, hp_mem, hp_min⟩ := hK_cpt.exists_isMinOn hK_ne hnorm_cont.continuousOn
  have hm_pos : 0 < ‖γ p_min.1 p_min.2‖ := by
    refine norm_pos_iff.mpr fun h0 => ?_
    have hv0 : p_min.2 = 0 := (hbij p_min.1 hp_mem.1).1 (h0.trans (map_zero _).symm)
    have h1 : ‖p_min.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp_mem.2
    rw [hv0, norm_zero] at h1; norm_num at h1
  let C_inv : ℝ := ‖γ p_min.1 p_min.2‖⁻¹
  have hCinv_pos : 0 < C_inv := inv_pos.mpr hm_pos
  have hinv_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : Euc 2, ‖v‖ ≤ C_inv * ‖γ t v‖ := fun t ht v => by
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Euc 2 := ‖v‖⁻¹ • v
      have hu_mem : u ∈ Metric.sphere (0 : Euc 2) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      have hmin : ‖γ p_min.1 p_min.2‖ ≤ ‖γ t u‖ :=
        isMinOn_iff.mp hp_min (t, u) ⟨ht, hu_mem⟩
      have hgu : ‖γ t u‖ = ‖v‖⁻¹ * ‖γ t v‖ := by
        dsimp only [u]; rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
      rw [hgu] at hmin
      have h1 : ‖v‖ * ‖γ p_min.1 p_min.2‖ ≤ ‖γ t v‖ := by
        have := mul_le_mul_of_nonneg_left hmin hv_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul] at this
      dsimp only [C_inv]
      rw [inv_mul_eq_div, le_div_iff₀ hm_pos]
      exact h1
  -- Upper bound on `‖deriv γ t‖` on `[0, 1]`:
  have hder_cont : Continuous (deriv γ) := hγ_cd.continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hder_cont.continuousOn
  let C_lip : ℝ := max 1 B
  have hClip_pos : 0 < C_lip := zero_lt_one.trans_le (le_max_left _ _)
  have hder_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv γ t‖ ≤ C_lip := fun t ht =>
    (hB t ht).trans (le_max_right _ _)
  have hlip : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      ‖γ t₁ - γ t₂‖ ≤ C_lip * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ => by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := γ) (s := Set.Icc (0 : ℝ) 1) (C := C_lip)
      (fun t _ => hγ_cd.differentiable (by simp) t) hder_bd (convex_Icc _ _) ht₂ ht₁
    simpa [Real.norm_eq_abs] using hmv
  exact ⟨C_inv, C_lip, hCinv_pos, hClip_pos, hinv_bd, hlip, hder_bd⟩

/-- **Radial `GL⁺(2, ℝ)` Embedding Theorem (`exists_gl2PosRadial_embed`)**:
Given `A, C : Euc 2 →L[ℝ] Euc 2` with `0 < det2D A` and `0 < det2D C`, constructs `M > 0` and
`Φ : Euc4 → Euc4` such that:
- `ContDiffOn ℝ ∞ Φ {z | (euc4ToEuc2Prod z).1 ≠ 0}`,
- `Φ (y, w) = (exp (-M) • y, w)` for `‖y‖ ≤ 59/64`,
- `Φ (y, w) = (A y, C w)` for `‖y‖ ≥ 61/64`,
- `Bijective (fderiv ℝ Φ z)` for ALL `z` with `(euc4ToEuc2Prod z).1 ≠ 0`,
- `InjOn Φ {z | (euc4ToEuc2Prod z).1 ≠ 0}`,
- For `‖y‖ > 58/64`, `‖(Φ (y, w)).1‖ > exp (-M) * (58/64)`, and
  for `‖y‖ ≥ 61/64`, `‖(Φ (y, w)).1‖ > exp (-M) * (59/64)`! -/
theorem exists_gl2PosRadial_embed (A C : Euc 2 →L[ℝ] Euc 2)
    (hA : 0 < det2D A) (hC : 0 < det2D C) :
    ∃ (M : ℝ) (Φ : Euc4 → Euc4),
      0 < M ∧
      ContDiffOn ℝ ∞ Φ {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∧
      (∀ y w : Euc 2, ‖y‖ ≤ 59 / 64 →
        Φ (euc2ProdToEuc4 (y, w)) = euc2ProdToEuc4 (Real.exp (-M) • y, w)) ∧
      (∀ y w : Euc 2, 61 / 64 ≤ ‖y‖ →
        Φ (euc2ProdToEuc4 (y, w)) = euc2ProdToEuc4 (A y, C w)) ∧
      (∀ z : Euc4, (euc4ToEuc2Prod z).1 ≠ 0 → Function.Bijective (fderiv ℝ Φ z)) ∧
      Set.InjOn Φ {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∧
      (∀ y w : Euc 2, 58 / 64 < ‖y‖ →
        Real.exp (-M) * (58 / 64) < ‖(euc4ToEuc2Prod (Φ (euc2ProdToEuc4 (y, w)))).1‖) ∧
      (∀ y w : Euc 2, 61 / 64 ≤ ‖y‖ →
        Real.exp (-M) * (59 / 64) < ‖(euc4ToEuc2Prod (Φ (euc2ProdToEuc4 (y, w)))).1‖) := by
  obtain ⟨γA, hγA_cd, hγA0, hγA1, hγA_bij⟩ := exists_gl2_pos_path_to_id A hA
  obtain ⟨γC, hγC_cd, hγC0, hγC1, hγC_bij⟩ := exists_gl2_pos_path_to_id C hC
  obtain ⟨C_inv, C_lip, hCinv0, hClip0, hinv_bd, hlip_bd, hder_bd⟩ :=
    exists_gl2_path_bounds hγA_cd hγA_bij
  obtain ⟨_, hγA_clm_cd⟩ := continuous_clm_of_smooth_eval hγA_cd
  obtain ⟨_, hγC_clm_cd⟩ := continuous_clm_of_smooth_eval hγC_cd
  let M : ℝ := C_inv * C_lip + 1
  have hM_pos : 0 < M := by positivity
  let ΦA : Euc 2 → Euc 2 := fun y =>
    Real.exp (M * (radialCollarPsi ‖y‖ - 1)) • γA (radialCollarPsi ‖y‖) y
  let Φ : Euc4 → Euc4 := fun z =>
    let y := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    euc2ProdToEuc4 (ΦA y, γC (radialCollarPsi ‖y‖) w)
  have hΦA_cd : ContDiffOn ℝ ∞ ΦA {y : Euc 2 | y ≠ 0} := by
    intro y hy
    have hn : ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖) y := contDiffAt_norm ℝ hy
    have hψ : ContDiffAt ℝ ∞ (fun u : Euc 2 => radialCollarPsi ‖u‖) y :=
      contDiff_radialCollarPsi.contDiffAt.comp y hn
    have hexp : ContDiffAt ℝ ∞ (fun u : Euc 2 => Real.exp (M * (radialCollarPsi ‖u‖ - 1))) y :=
      Real.contDiff_exp.contDiffAt.comp _ (contDiffAt_const.mul (hψ.sub contDiffAt_const))
    have hact : ContDiffAt ℝ ∞ (fun u : Euc 2 => γA (radialCollarPsi ‖u‖) u) y :=
      hγA_cd.contDiffAt.comp y (hψ.prodMk contDiffAt_id)
    exact (hexp.smul hact).contDiffWithinAt
  have hΦ_cd : ContDiffOn ℝ ∞ Φ {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := by
    intro z hz
    have hf1 : ContDiffAt ℝ ∞ (ΦA ∘ euc4FstCLM) z :=
      (hΦA_cd.contDiffAt (isOpen_ne.mem_nhds hz)).comp z euc4FstCLM.contDiff.contDiffAt
    have hψ : ContDiffAt ℝ ∞ (fun x : Euc4 => radialCollarPsi ‖euc4FstCLM x‖) z :=
      contDiff_radialCollarPsi.contDiffAt.comp _
        ((contDiffAt_norm ℝ hz).comp z euc4FstCLM.contDiff.contDiffAt)
    have hf2 : ContDiffAt ℝ ∞ (fun x : Euc4 => γC (radialCollarPsi ‖euc4FstCLM x‖) (euc4SndCLM x)) z :=
      hγC_cd.contDiffAt.comp z (hψ.prodMk euc4SndCLM.contDiff.contDiffAt)
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (hf1.prodMk hf2)).contDiffWithinAt
  have hΦ_lo : ∀ y w : Euc 2, ‖y‖ ≤ 59 / 64 →
      Φ (euc2ProdToEuc4 (y, w)) = euc2ProdToEuc4 (Real.exp (-M) • y, w) := fun y w hy => by
    simp only [Φ, ΦA, euc4ToEuc2Prod_euc2ProdToEuc4, radialCollarPsi_eq_zero hy, hγA0, hγC0,
      ContinuousLinearMap.id_apply]
    congr 2; ring_nf
  have hΦ_hi : ∀ y w : Euc 2, 61 / 64 ≤ ‖y‖ →
      Φ (euc2ProdToEuc4 (y, w)) = euc2ProdToEuc4 (A y, C w) := fun y w hy => by
    simp only [Φ, ΦA, euc4ToEuc2Prod_euc2ProdToEuc4, radialCollarPsi_eq_one hy, hγA1, hγC1,
      sub_self, mul_zero, Real.exp_zero, one_smul]
  -- Global injectivity of `ΦA` on `{y ≠ 0}` via `1 + x ≤ exp(x)`!
  have hΦA_inj : Set.InjOn ΦA {y : Euc 2 | y ≠ 0} := by
    have hstep : ∀ y₁ y₂ : Euc 2, y₁ ≠ 0 → y₂ ≠ 0 → ‖y₁‖ ≤ ‖y₂‖ → ΦA y₁ = ΦA y₂ → y₁ = y₂ := by
      intro y₁ y₂ hy₁ hy₂ hle hEq
      set r₁ := ‖y₁‖; set r₂ := ‖y₂‖
      have hr₁ : 0 < r₁ := norm_pos_iff.mpr hy₁
      have hr₂ : 0 < r₂ := norm_pos_iff.mpr hy₂
      set s₁ := radialCollarPsi r₁; set s₂ := radialCollarPsi r₂
      have hs₁_mem := radialCollarPsi_mem_Icc r₁
      have hs₂_mem := radialCollarPsi_mem_Icc r₂
      have hs_le : s₁ ≤ s₂ := radialCollarPsi_mono hle
      rcases eq_or_lt_of_le hle with hr_eq | hr_lt
      · have hs_eq : s₁ = s₂ := congrArg radialCollarPsi hr_eq
        dsimp only [ΦA] at hEq
        change Real.exp (M * (s₁ - 1)) • γA s₁ y₁ = Real.exp (M * (s₂ - 1)) • γA s₂ y₂ at hEq
        rw [hs_eq] at hEq
        exact (hγA_bij s₂ hs₂_mem).1 (smul_right_injective (Euc 2) (Real.exp_pos _).ne' hEq)
      · exfalso
        -- `γA s₂ (y₂ - exp(M*(s₁ - s₂)) • y₁) = exp(M*(s₁ - s₂)) • (γA s₁ - γA s₂) y₁`!
        let c : ℝ := Real.exp (M * (s₁ - s₂))
        have hc_pos : 0 < c := Real.exp_pos _
        have hrel : γA s₂ y₂ = c • γA s₁ y₁ := by
          dsimp only [ΦA] at hEq
          change Real.exp (M * (s₁ - 1)) • γA s₁ y₁ = Real.exp (M * (s₂ - 1)) • γA s₂ y₂ at hEq
          have hmul := congrArg (Real.exp (-(M * (s₂ - 1))) • ·) hEq.symm
          rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
            smul_smul, ← Real.exp_add] at hmul
          have hexp_eq : -(M * (s₂ - 1)) + M * (s₁ - 1) = M * (s₁ - s₂) := by ring
          rwa [hexp_eq] at hmul
        have hdiff : γA s₂ (y₂ - c • y₁) = c • (γA s₁ - γA s₂) y₁ := by
          rw [map_sub, map_smul, hrel, sub_apply, smul_sub]
        have hnorm_diff : ‖y₂ - c • y₁‖ ≤ C_inv * ‖c • (γA s₁ - γA s₂) y₁‖ := by
          rw [← hdiff]; exact hinv_bd s₂ hs₂_mem _
        have htri : ‖y₂‖ ≤ ‖c • y₁‖ + ‖y₂ - c • y₁‖ := by
          have := norm_add_le (c • y₁) (y₂ - c • y₁); simpa [add_sub_cancel] using this
        have hnorm_rhs : ‖c • (γA s₁ - γA s₂) y₁‖ ≤ c * (C_lip * (s₂ - s₁)) * r₁ := by
          rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
          have h1 : ‖(γA s₁ - γA s₂) y₁‖ ≤ ‖γA s₁ - γA s₂‖ * r₁ := ContinuousLinearMap.le_opNorm _ _
          have h2 : ‖γA s₁ - γA s₂‖ ≤ C_lip * (s₂ - s₁) := by
            have := hlip_bd s₁ hs₁_mem s₂ hs₂_mem
            rwa [abs_of_nonpos (by linarith), neg_sub] at this
          calc c * ‖(γA s₁ - γA s₂) y₁‖
              ≤ c * (‖γA s₁ - γA s₂‖ * r₁) := mul_le_mul_of_nonneg_left h1 hc_pos.le
            _ ≤ c * (C_lip * (s₂ - s₁) * r₁) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hr₁.le) hc_pos.le
            _ = c * (C_lip * (s₂ - s₁)) * r₁ := by ring
        have hcy1 : ‖c • y₁‖ = c * r₁ := by
          rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
        have hr2_le : r₂ ≤ c * r₁ * (1 + C_inv * C_lip * (s₂ - s₁)) := by
          have h1 : ‖y₂ - c • y₁‖ ≤ C_inv * (c * (C_lip * (s₂ - s₁)) * r₁) :=
            hnorm_diff.trans (mul_le_mul_of_nonneg_left hnorm_rhs hCinv0.le)
          change r₂ ≤ _ at htri
          rw [hcy1] at htri
          linarith
        have hexp_le : 1 + C_inv * C_lip * (s₂ - s₁) ≤ Real.exp (C_inv * C_lip * (s₂ - s₁)) := by
          have := Real.add_one_le_exp (C_inv * C_lip * (s₂ - s₁)); linarith
        have hprod : c * (1 + C_inv * C_lip * (s₂ - s₁)) ≤ 1 := by
          calc c * (1 + C_inv * C_lip * (s₂ - s₁))
              ≤ Real.exp (M * (s₁ - s₂)) * Real.exp (C_inv * C_lip * (s₂ - s₁)) :=
                mul_le_mul_of_nonneg_left hexp_le hc_pos.le
            _ = Real.exp (-(s₂ - s₁)) := by
                rw [← Real.exp_add]; congr 1; dsimp only [M]; ring
            _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
            _ = 1 := Real.exp_zero
        have hr2_le_r1 : r₂ ≤ r₁ := by
          calc r₂ ≤ c * r₁ * (1 + C_inv * C_lip * (s₂ - s₁)) := hr2_le
            _ = (c * (1 + C_inv * C_lip * (s₂ - s₁))) * r₁ := by ring
            _ ≤ 1 * r₁ := mul_le_mul_of_nonneg_right hprod hr₁.le
            _ = r₁ := one_mul r₁
        linarith
    intro y₁ hy₁ y₂ hy₂ hEq
    rcases le_total ‖y₁‖ ‖y₂‖ with h | h
    · exact hstep y₁ y₂ hy₁ hy₂ h hEq
    · exact (hstep y₂ y₁ hy₂ hy₁ h hEq.symm).symm
  have hΦ_inj : Set.InjOn Φ {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have h1 : ΦA (euc4ToEuc2Prod z₁).1 = ΦA (euc4ToEuc2Prod z₂).1 := by
      have h := congrArg (fun x => (euc4ToEuc2Prod x).1) hEq
      simpa only [Φ, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hy : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := hΦA_inj hz₁ hz₂ h1
    have h2 : γC (radialCollarPsi ‖(euc4ToEuc2Prod z₁).1‖) (euc4ToEuc2Prod z₁).2 =
        γC (radialCollarPsi ‖(euc4ToEuc2Prod z₂).1‖) (euc4ToEuc2Prod z₂).2 := by
      have h := congrArg (fun x => (euc4ToEuc2Prod x).2) hEq
      simpa only [Φ, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    rw [hy] at h2
    have hw : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 :=
      (hγC_bij _ (radialCollarPsi_mem_Icc _)).1 h2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hy hw)
  -- Bijective `fderiv` of `ΦA` on `{y ≠ 0}`:
  have hΦA_bij : ∀ y : Euc 2, y ≠ 0 → Function.Bijective (fderiv ℝ ΦA y) := fun y hy => by
    set r := ‖y‖
    have hr : 0 < r := norm_pos_iff.mpr hy
    set u : Euc 2 := r⁻¹ • y
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
    set s := radialCollarPsi r
    have hs_mem := radialCollarPsi_mem_Icc r
    set dψ := deriv radialCollarPsi r
    have hdψ_nn : 0 ≤ dψ := deriv_radialCollarPsi_nonneg r
    set E := Real.exp (M * (s - 1))
    have hE_pos : 0 < E := Real.exp_pos _
    have hdiff_ΦA : DifferentiableAt ℝ ΦA y :=
      (hΦA_cd.contDiffAt (isOpen_ne.mem_nhds hy)).differentiableAt (by simp)
    -- Compute `fderiv ℝ ΦA y v` explicitly via product/chain rule!
    have hnorm_fd : HasFDerivAt (fun x : Euc 2 => ‖x‖) (innerSL ℝ u) y := by
      have hsq : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
        simpa only [two_nsmul, two_smul] using (hasStrictFDerivAt_norm_sq y).hasFDerivAt
      have hrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (r ^ 2))) (r ^ 2) :=
        Real.hasDerivAt_sqrt (pow_pos hr 2).ne'
      have hc : HasFDerivAt (fun x : Euc 2 => Real.sqrt (‖x‖ ^ 2))
          ((ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt (r ^ 2)))).comp
            ((2 : ℝ) • innerSL ℝ y)) y := hrt.hasFDerivAt.comp y hsq
      have hEq : (fun x : Euc 2 => Real.sqrt (‖x‖ ^ 2)) = fun x => ‖x‖ := by
        funext x; exact Real.sqrt_sq (norm_nonneg x)
      rw [hEq, Real.sqrt_sq hr.le] at hc
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply,
        smul_eq_mul, u, inner_smul_left, starRingEnd_apply, star_trivial]
      field_simp [hr.ne']
    have hψ_fd : HasFDerivAt (fun x : Euc 2 => radialCollarPsi ‖x‖) (dψ • innerSL ℝ u) y := by
      have h1 : HasDerivAt radialCollarPsi dψ ‖y‖ :=
        (contDiff_radialCollarPsi.differentiable (by simp) ‖y‖).hasDerivAt
      have hc := h1.hasFDerivAt.comp y hnorm_fd
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, innerSL_apply_apply, smul_eq_mul, mul_comm]
    have hE_fd : HasFDerivAt (fun x : Euc 2 => Real.exp (M * (radialCollarPsi ‖x‖ - 1)))
        ((E * M * dψ) • innerSL ℝ u) y := by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (M * (t - 1))) (E * M) s := by
        have hlin : HasDerivAt (fun t : ℝ => M * (t - 1)) M s := by
          simpa using ((hasDerivAt_id s).sub_const (1 : ℝ)).const_mul M
        simpa [E] using hlin.exp
      have hc := h1.hasFDerivAt.comp y hψ_fd
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    have hγA_fd : HasFDerivAt (fun x : Euc 2 => γA (radialCollarPsi ‖x‖))
        ((dψ • innerSL ℝ u).smulRight (deriv γA s)) y := by
      have h1 : HasDerivAt γA (deriv γA s) (radialCollarPsi ‖y‖) :=
        (hγA_clm_cd.differentiable (by simp) (radialCollarPsi ‖y‖)).hasDerivAt
      have hc := h1.hasFDerivAt.comp y hψ_fd
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hΦA_fd : HasFDerivAt ΦA
        (((E * M * dψ) • innerSL ℝ u).smulRight (γA s y) +
          E • (((dψ • innerSL ℝ u).smulRight (deriv γA s y)) + γA s)) y := by
      have h := hE_fd.smul (hγA_fd.clm_apply (hasFDerivAt_id y))
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      dsimp only [E, s]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.flip_apply, id_eq,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, smul_add, smul_smul]
      module
    have hinj : Function.Injective (fderiv ℝ ΦA y) := by
      rw [hΦA_fd.fderiv, injective_iff_map_eq_zero]
      intro v hv
      have h0 : E • (γA s v + (dψ * ⟪u, v⟫) • (M • γA s y + deriv γA s y)) = 0 := by
        calc E • (γA s v + (dψ * ⟪u, v⟫) • (M • γA s y + deriv γA s y))
            = (((E * M * dψ) • innerSL ℝ u).smulRight (γA s y) +
                E • (((dψ • innerSL ℝ u).smulRight (deriv γA s y)) + γA s)) v := by
              simp only [add_apply, smul_apply,
                ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
              module
          _ = 0 := hv
      have h1 : γA s v + (dψ * ⟪u, v⟫) • (M • γA s y + deriv γA s y) = 0 :=
        (smul_eq_zero.mp h0).resolve_left hE_pos.ne'
      have hy_eq : y = r • u := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      -- Rewrite as `γA s (v + (r * M * dψ * ⟪u, v⟫) • u) = -(r * dψ * ⟪u, v⟫) • deriv γA s u`!
      have h2 : γA s (v + (r * M * dψ * ⟪u, v⟫) • u) = -(r * dψ * ⟪u, v⟫) • deriv γA s u := by
        rw [map_add, map_smul]
        have h1' : γA s v + (r * M * dψ * ⟪u, v⟫) • γA s u + (r * dψ * ⟪u, v⟫) • deriv γA s u = 0 := by
          have hr1 : γA s y = r • γA s u := by rw [hy_eq, map_smul]
          have hr2 : deriv γA s y = r • deriv γA s u := by rw [hy_eq, map_smul]
          rw [hr1, hr2] at h1
          calc γA s v + (r * M * dψ * ⟪u, v⟫) • γA s u + (r * dψ * ⟪u, v⟫) • deriv γA s u
              = γA s v + (dψ * ⟪u, v⟫) • (M • (r • γA s u) + r • deriv γA s u) := by module
            _ = 0 := h1
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left h1'
      -- Bound `‖v + (r * M * dψ * ⟪u, v⟫) • u‖` via `hinv_bd` and `hder_bd`!
      have hnorm_lhs : ‖v + (r * M * dψ * ⟪u, v⟫) • u‖ ≤ C_inv * C_lip * (r * dψ * |⟪u, v⟫|) := by
        have h3 := hinv_bd s hs_mem (v + (r * M * dψ * ⟪u, v⟫) • u)
        rw [h2, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
          abs_of_pos hr, abs_of_nonneg hdψ_nn] at h3
        have h4 : ‖deriv γA s u‖ ≤ C_lip := by
          have := (ContinuousLinearMap.le_opNorm (deriv γA s) u).trans
            (mul_le_mul_of_nonneg_right (hder_bd s hs_mem) (norm_nonneg u))
          rwa [hu_norm, mul_one] at this
        have h5 : r * dψ * |⟪u, v⟫| * ‖deriv γA s u‖ ≤ r * dψ * |⟪u, v⟫| * C_lip :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        calc ‖v + (r * M * dψ * ⟪u, v⟫) • u‖
            ≤ C_inv * (r * dψ * |⟪u, v⟫| * ‖deriv γA s u‖) := h3
          _ ≤ C_inv * (r * dψ * |⟪u, v⟫| * C_lip) := mul_le_mul_of_nonneg_left h5 hCinv0.le
          _ = C_inv * C_lip * (r * dψ * |⟪u, v⟫|) := by ring
      -- Meanwhile, Cauchy-Schwarz with `u` gives `|⟪u, v + (r*M*dψ*⟪u,v⟫) • u⟫| ≤ ‖...‖`!
      have hcs : |⟪u, v⟫ * (1 + r * M * dψ)| ≤ ‖v + (r * M * dψ * ⟪u, v⟫) • u‖ := by
        have hinner : ⟪u, v + (r * M * dψ * ⟪u, v⟫) • u⟫ = ⟪u, v⟫ * (1 + r * M * dψ) := by
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]; ring
        rw [← hinner]
        have := abs_real_inner_le_norm u (v + (r * M * dψ * ⟪u, v⟫) • u)
        rwa [hu_norm, one_mul] at this
      have hpos_fac : 0 < 1 + r * M * dψ := by positivity
      have huv0 : ⟪u, v⟫ = 0 := by
        rw [abs_mul, abs_of_pos hpos_fac] at hcs
        have hle' : |⟪u, v⟫| * (1 + r * M * dψ) ≤ C_inv * C_lip * (r * dψ * |⟪u, v⟫|) :=
          hcs.trans hnorm_lhs
        have hstep' : |⟪u, v⟫| * (1 + r * dψ) ≤ 0 := by
          have : |⟪u, v⟫| * (1 + r * M * dψ) - C_inv * C_lip * (r * dψ * |⟪u, v⟫|) =
              |⟪u, v⟫| * (1 + r * dψ) := by dsimp only [M]; ring
          linarith
        have hpos2 : 0 < 1 + r * dψ := by positivity
        have habs0 : |⟪u, v⟫| = 0 := le_antisymm (nonpos_of_mul_nonpos_left hstep' hpos2) (abs_nonneg _)
        exact abs_eq_zero.mp habs0
      rw [huv0, mul_zero, zero_smul, add_zero] at h1
      exact (hγA_bij s hs_mem).1 (h1.trans (map_zero _).symm)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Bijective `fderiv` of `Φ` (lower-triangular block derivative `[[dΦA, 0], [*, γC]]`):
  have hΦ_bij : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ≠ 0 → Function.Bijective (fderiv ℝ Φ z) := fun z hz => by
    have hdiff_Φ : DifferentiableAt ℝ Φ z :=
      (hΦ_cd.contDiffAt ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hz)).differentiableAt (by simp)
    have hdiff_ΦA : DifferentiableAt ℝ ΦA (euc4ToEuc2Prod z).1 :=
      (hΦA_cd.contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)
    have hfst : ∀ h : Euc4, euc4FstCLM (fderiv ℝ Φ z h) =
        fderiv ℝ ΦA (euc4ToEuc2Prod z).1 (euc4FstCLM h) := fun h => by
      have hc1 : HasFDerivAt (euc4FstCLM ∘ Φ) (euc4FstCLM.comp (fderiv ℝ Φ z)) z :=
        euc4FstCLM.hasFDerivAt.comp z hdiff_Φ.hasFDerivAt
      have hEq : euc4FstCLM ∘ Φ = ΦA ∘ euc4FstCLM := by
        funext x; simp [Φ, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hc2 : HasFDerivAt (ΦA ∘ euc4FstCLM)
          ((fderiv ℝ ΦA (euc4FstCLM z)).comp euc4FstCLM) z :=
        hdiff_ΦA.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt
      rw [hEq] at hc1
      exact congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L h) (hc1.unique hc2)
    have hsnd0 : ∀ w : Euc 2, euc4SndCLM (fderiv ℝ Φ z (euc2ProdToEuc4 (0, w))) =
        γC (radialCollarPsi ‖(euc4ToEuc2Prod z).1‖) w := fun w => by
      let g : Euc 2 → Euc4 := fun v => z + euc2ProdToEuc4 (0, v)
      have hg0 : g 0 = z := by dsimp only [g]; rw [tg_euc2ProdToEuc4_zero, add_zero]
      have hgd : HasFDerivAt g (euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))) 0 := by
        have hlin : g = fun v => z + euc2ProdToEuc4CLM (0, v) := rfl
        rw [hlin]
        have h1 := (hasFDerivAt_const (𝕜 := ℝ) z (0 : Euc 2)).fun_add
          (euc2ProdToEuc4CLM.hasFDerivAt.comp (0 : Euc 2)
            ((hasFDerivAt_const (𝕜 := ℝ) (0 : Euc 2) (0 : Euc 2)).prodMk (hasFDerivAt_id (0 : Euc 2))))
        rwa [zero_add] at h1
      have hc1 : HasFDerivAt (euc4SndCLM ∘ Φ ∘ g)
          (euc4SndCLM.comp ((fderiv ℝ Φ z).comp
            (euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))))) 0 := by
        have h1 : HasFDerivAt Φ (fderiv ℝ Φ z) (g 0) := by rw [hg0]; exact hdiff_Φ.hasFDerivAt
        exact (euc4SndCLM.hasFDerivAt (x := Φ (g 0))).comp (0 : Euc 2) (h1.comp (0 : Euc 2) hgd)
      have hcomp_eq : euc4SndCLM ∘ Φ ∘ g = fun v =>
          γC (radialCollarPsi ‖(euc4ToEuc2Prod z).1‖) (euc4ToEuc2Prod z).2 +
            γC (radialCollarPsi ‖(euc4ToEuc2Prod z).1‖) v := by
        funext v
        have hgf : (euc4ToEuc2Prod (g v)).1 = (euc4ToEuc2Prod z).1 := by
          change euc4FstCLM (z + euc2ProdToEuc4 (0, v)) = _
          rw [map_add, tg_euc4FstCLM_apply, tg_euc4FstCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4, add_zero]
        have hgs : (euc4ToEuc2Prod (g v)).2 = (euc4ToEuc2Prod z).2 + v := by
          change euc4SndCLM (z + euc2ProdToEuc4 (0, v)) = _
          rw [map_add, tg_euc4SndCLM_apply, tg_euc4SndCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
        simp only [Function.comp_apply, Φ, tg_euc4SndCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4, hgf, hgs, map_add]
      have hc2 : HasFDerivAt (fun v : Euc 2 =>
          γC (radialCollarPsi ‖(euc4ToEuc2Prod z).1‖) (euc4ToEuc2Prod z).2 +
            γC (radialCollarPsi ‖(euc4ToEuc2Prod z).1‖) v)
          (γC (radialCollarPsi ‖(euc4ToEuc2Prod z).1‖)) 0 := by
        have h1 := (hasFDerivAt_const (𝕜 := ℝ)
          (γC (radialCollarPsi ‖(euc4ToEuc2Prod z).1‖) (euc4ToEuc2Prod z).2) (0 : Euc 2)).fun_add
          (γC (radialCollarPsi ‖(euc4ToEuc2Prod z).1‖)).hasFDerivAt
        rwa [zero_add] at h1
      rw [hcomp_eq] at hc1
      have heq := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L w) (hc1.unique hc2)
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply, ContinuousLinearMap.id_apply, tg_euc2ProdToEuc4CLM_apply] using heq
    have hinj : Function.Injective (fderiv ℝ Φ z) := by
      rw [injective_iff_map_eq_zero]
      intro h hh
      have hf0 : euc4FstCLM h = 0 := (hΦA_bij _ hz).1 (by
        rw [← hfst h, hh, map_zero, map_zero])
      have hsplit : h = euc2ProdToEuc4 (0, euc4SndCLM h) := by
        conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]
        change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = _
        rw [hf0]
      have hs0 : euc4SndCLM h = 0 := (hγC_bij _ (radialCollarPsi_mem_Icc _)).1 (by
        rw [← hsnd0 (euc4SndCLM h), ← hsplit, hh, map_zero, map_zero])
      rw [hsplit, hs0]
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Radial lower-bound separation via `hΦA_inj`!
  have hnorm_sep : ∀ (r_thr : ℝ), 0 < r_thr → r_thr ≤ 59 / 64 →
      ∀ y w : Euc 2, r_thr < ‖y‖ →
        Real.exp (-M) * r_thr < ‖(euc4ToEuc2Prod (Φ (euc2ProdToEuc4 (y, w)))).1‖ := by
    intro r_thr hr0 hr59 y w hy
    rw [show (euc4ToEuc2Prod (Φ (euc2ProdToEuc4 (y, w)))).1 = ΦA y by
      simp only [Φ, euc4ToEuc2Prod_euc2ProdToEuc4]]
    by_contra hle; push Not at hle
    have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hΦA_ne : ΦA y ≠ 0 := by
      dsimp only [ΦA]
      refine smul_ne_zero (Real.exp_pos _).ne' fun h0 => hy_ne ((hγA_bij _ (radialCollarPsi_mem_Icc _)).1 (h0.trans (map_zero _).symm))
    let y₁ : Euc 2 := Real.exp M • ΦA y
    have hy₁_ne : y₁ ≠ 0 := smul_ne_zero (Real.exp_pos M).ne' hΦA_ne
    have hy₁_norm : ‖y₁‖ ≤ r_thr := by
      dsimp only [y₁]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos M).le]
      have h1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos M).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
    have hΦA_y₁ : ΦA y₁ = ΦA y := by
      have h59 : ‖y₁‖ ≤ 59 / 64 := hy₁_norm.trans hr59
      have h := congrArg (fun x => (euc4ToEuc2Prod x).1) (hΦ_lo y₁ 0 h59)
      simp only [Φ, euc4ToEuc2Prod_euc2ProdToEuc4] at h
      rw [h]; dsimp only [y₁]
      rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    have heq := hΦA_inj hy₁_ne hy_ne hΦA_y₁
    rw [heq] at hy₁_norm; linarith
  exact ⟨M, Φ, hM_pos, hΦ_cd, hΦ_lo, hΦ_hi, hΦ_bij, hΦ_inj,
    hnorm_sep (58 / 64) (by norm_num) (by norm_num),
    fun y w hy => hnorm_sep (59 / 64) (by norm_num) le_rfl y w (by linarith)⟩

end GL2PosRadialEmbed

/-! ## Section 2 — Compact `C¹`-Stability & Hadamard Rescaled Collar Match -/

section RadialCollarMatch

/-- **Compact `C¹`-Stability of Embeddings on `Euc4`**:
If `Φ : Euc4 → Euc4` is `C^∞` on an open set `U ⊇ K` (`K` compact), injective on `K`, and has
bijective `fderiv` on `K`, then there exists `ε > 0` and an open `U₁` (`K ⊆ U₁ ⊆ U`) such that
EVERY `Θ : Euc4 → Euc4` that is `C^∞` on `U` with `‖Θ z - Φ z‖ < ε` and
`‖fderiv ℝ Θ z - fderiv ℝ Φ z‖ < ε` on `U₁` is **injective on `K`** and has **bijective `fderiv`**
at every point of `K`! -/
theorem exists_c1_perturbation_injOn_bij {U K : Set Euc4} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {Φ : Euc4 → Euc4} (hΦ_cd : ContDiffOn ℝ ∞ Φ U)
    (hΦ_bij : ∀ z ∈ K, Function.Bijective (fderiv ℝ Φ z)) (hΦ_inj : Set.InjOn Φ K) :
    ∃ (ε δ_nbhd : ℝ), 0 < ε ∧ 0 < δ_nbhd ∧
      Metric.cthickening δ_nbhd K ⊆ U ∧
      ∀ Θ : Euc4 → Euc4, ContDiffOn ℝ ∞ Θ U →
        (∀ z ∈ Metric.cthickening δ_nbhd K, ‖Θ z - Φ z‖ < ε ∧ ‖fderiv ℝ Θ z - fderiv ℝ Φ z‖ < ε) →
        Set.InjOn Θ K ∧ ∀ z ∈ K, Function.Bijective (fderiv ℝ Θ z) := by
  by_cases hKne : K.Nonempty
  · -- Step 1: Compact thickening `K₁ = cthickening δ₁ K ⊆ U` on which `fderiv Φ` is continuous
    -- and uniformly bounded below on `K`!
    obtain ⟨δ₀, hδ₀, hth₀⟩ := hK.exists_thickening_subset_open hU hKU
    let δ₁ : ℝ := δ₀ / 2
    have hδ₁ : 0 < δ₁ := half_pos hδ₀
    have hK₁_sub : Metric.cthickening δ₁ K ⊆ U :=
      (tg_cthickening_subset_thickening hδ₁.le (half_lt_self hδ₀)).trans hth₀
    have hK₁_cpt : IsCompact (Metric.cthickening δ₁ K) :=
      tg_isCompact_cthickening hK δ₁
    -- Lower bound `c₀ > 0` on `‖fderiv ℝ Φ z v‖` for `z ∈ K, ‖v‖ = 1`:
    have hfd_cont : ContinuousOn (fderiv ℝ Φ) U := hΦ_cd.continuousOn_fderiv_of_isOpen hU (by simp)
    have hS_cpt : IsCompact (K ×ˢ Metric.sphere (0 : Euc4) 1) := hK.prod (isCompact_sphere _ _)
    obtain ⟨z₀, hz₀⟩ := hKne
    let e0 : Euc4 := WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]
    have he0_mem : e0 ∈ Metric.sphere (0 : Euc4) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [e0]
      nlinarith [norm_nonneg e0]
    have hS_ne : (K ×ˢ Metric.sphere (0 : Euc4) 1).Nonempty := ⟨(z₀, e0), hz₀, he0_mem⟩
    have hev_cont : ContinuousOn (fun p : Euc4 × Euc4 => ‖fderiv ℝ Φ p.1 p.2‖)
        (K ×ˢ Metric.sphere (0 : Euc4) 1) := by
      have h1 : ContinuousOn (fun p : Euc4 × Euc4 => (fderiv ℝ Φ p.1, p.2))
          (K ×ˢ Metric.sphere (0 : Euc4) 1) :=
        ((hfd_cont.mono hKU).comp continuousOn_fst (fun _ hp => (by exact hp.1))).prodMk continuousOn_snd
      exact (isBoundedBilinearMap_apply.continuous.comp_continuousOn h1).norm
    obtain ⟨p_min, hp_mem, hp_min⟩ := hS_cpt.exists_isMinOn hS_ne hev_cont
    have hc₀_pos : 0 < ‖fderiv ℝ Φ p_min.1 p_min.2‖ := by
      refine norm_pos_iff.mpr fun h0 => ?_
      have hv0 : p_min.2 = 0 := (hΦ_bij p_min.1 hp_mem.1).1 (h0.trans (map_zero _).symm)
      have h1 : ‖p_min.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp_mem.2
      rw [hv0, norm_zero] at h1; norm_num at h1
    set c₀ := ‖fderiv ℝ Φ p_min.1 p_min.2‖
    have hlin_lower : ∀ z ∈ K, ∀ v : Euc4, c₀ * ‖v‖ ≤ ‖fderiv ℝ Φ z v‖ := fun z hz v => by
      by_cases hv : v = 0
      · simp [hv]
      · have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let u : Euc4 := ‖v‖⁻¹ • v
        have hu : u ∈ Metric.sphere (0 : Euc4) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le),
            inv_mul_cancel₀ hvp.ne']
        have hmin : c₀ ≤ ‖fderiv ℝ Φ z u‖ := isMinOn_iff.mp hp_min (z, u) ⟨hz, hu⟩
        have hgu : ‖fderiv ℝ Φ z u‖ = ‖v‖⁻¹ * ‖fderiv ℝ Φ z v‖ := by
          dsimp only [u]; rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le)]
        rw [hgu] at hmin
        have h1 := mul_le_mul_of_nonneg_left hmin hvp.le
        rw [← mul_assoc, mul_inv_cancel₀ hvp.ne', one_mul] at h1
        linarith
    -- Step 2: Uniform continuity of `fderiv ℝ Φ` on `K₁`: pick `δ_loc ∈ (0, δ₁]` such that
    -- `x, y ∈ K₁ ∧ dist x y < δ_loc → ‖fderiv Φ x - fderiv Φ y‖ ≤ c₀ / 4`.
    have huc := hK₁_cpt.uniformContinuousOn_of_continuous (hfd_cont.mono hK₁_sub)
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ_u, hδu_pos, hδu⟩ := huc (c₀ / 4) (by positivity)
    let δ_loc : ℝ := min δ₁ (δ_u / 2)
    have hδloc_pos : 0 < δ_loc := lt_min hδ₁ (half_pos hδu_pos)
    have hδloc_le1 : δ_loc ≤ δ₁ := min_le_left _ _
    -- Step 3: Compact off-diagonal lower bound `d_far > 0` on `‖Φ x - Φ y‖` for `x, y ∈ K, dist x y ≥ δ_loc`:
    let D_far : Set (Euc4 × Euc4) := (K ×ˢ K) ∩ {p | δ_loc ≤ dist p.1 p.2}
    have hDfar_cpt : IsCompact D_far :=
      (hK.prod hK).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
    have hd_far_ex : ∃ d_far : ℝ, 0 < d_far ∧ ∀ p ∈ D_far, d_far ≤ ‖Φ p.1 - Φ p.2‖ := by
      by_cases hne : D_far.Nonempty
      · have hcont : ContinuousOn (fun p : Euc4 × Euc4 => ‖Φ p.1 - Φ p.2‖) D_far := by
          have h1 := (hΦ_cd.continuousOn.mono hKU).comp continuousOn_fst (fun (p : Euc4 × Euc4) (hp : p ∈ D_far) => hp.1.1)
          have h2 := (hΦ_cd.continuousOn.mono hKU).comp continuousOn_snd (fun (p : Euc4 × Euc4) (hp : p ∈ D_far) => hp.1.2)
          exact (h1.sub h2).norm
        obtain ⟨q, hq_mem, hq_min⟩ := hDfar_cpt.exists_isMinOn hne hcont
        have hpos : 0 < ‖Φ q.1 - Φ q.2‖ := by
          refine norm_pos_iff.mpr fun h0 => ?_
          have heq : q.1 = q.2 := hΦ_inj hq_mem.1.1 hq_mem.1.2 (sub_eq_zero.mp h0)
          have hge : δ_loc ≤ dist q.1 q.2 := hq_mem.2
          rw [heq, dist_self] at hge; linarith
        exact ⟨‖Φ q.1 - Φ q.2‖, hpos, fun p hp => isMinOn_iff.mp hq_min p hp⟩
      · exact ⟨1, zero_lt_one, fun p hp => (hne ⟨p, hp⟩).elim⟩
    obtain ⟨d_far, hdfar_pos, hdfar_bd⟩ := hd_far_ex
    let ε : ℝ := min (c₀ / 4) (d_far / 2)
    have hε_pos : 0 < ε := lt_min (by positivity) (half_pos hdfar_pos)
    refine ⟨ε, δ₁, hε_pos, hδ₁, hK₁_sub, fun Θ hΘ_cd hclose => ⟨?_, ?_⟩⟩
    · -- Global injectivity of `Θ` on `K`:
      intro x hx y hy hEq
      by_cases hnear : dist x y < δ_loc
      · -- Segment `[x, y]` lies inside `closedBall x δ_loc ⊆ K₁`!
        have hseg_sub : segment ℝ x y ⊆ Metric.cthickening δ₁ K := fun w hw => by
          have hdx : dist w x ≤ dist y x := by
            rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
            rw [dist_eq_norm, dist_eq_norm]
            have heq : a • x + b • y - x = b • (y - x) := by
              have ha' : a = 1 - b := by linarith
              rw [ha']; module
            rw [heq, norm_smul, Real.norm_of_nonneg hb]
            exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
          exact Metric.mem_cthickening_of_dist_le w x δ₁ K hx
            (hdx.trans (by rw [dist_comm]; exact hnear.le.trans hδloc_le1))
        -- Apply MVT to `g(w) = Θ w - fderiv ℝ Φ x w` on `segment ℝ x y`:
        let g : Euc4 → Euc4 := fun w => Θ w - fderiv ℝ Φ x w
        have hg_diff : ∀ w ∈ segment ℝ x y, DifferentiableAt ℝ g w := fun w hw =>
          ((hΘ_cd.contDiffAt (hU.mem_nhds (hK₁_sub (hseg_sub hw)))).differentiableAt (by simp)).sub
            (fderiv ℝ Φ x).differentiableAt
        have hdg_bd : ∀ w ∈ segment ℝ x y, ‖fderiv ℝ g w‖ ≤ c₀ / 2 := fun w hw => by
          have hfd : HasFDerivAt g (fderiv ℝ Θ w - fderiv ℝ Φ x) w :=
            ((hΘ_cd.contDiffAt (hU.mem_nhds (hK₁_sub (hseg_sub hw)))).differentiableAt (by simp)).hasFDerivAt.sub
              (fderiv ℝ Φ x).hasFDerivAt
          rw [hfd.fderiv]
          have h1 : ‖fderiv ℝ Θ w - fderiv ℝ Φ w‖ < c₀ / 4 :=
            (hclose w (hseg_sub hw)).2.trans_le (min_le_left _ _)
          have hdw : dist w x < δ_u := by
            have hdx : dist w x ≤ dist x y := by
              rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
              rw [dist_eq_norm, dist_eq_norm, show a • x + b • y - x = b • (y - x) by
                have : a = 1 - b := by linarith
                rw [this]; module, norm_smul, Real.norm_of_nonneg hb, norm_sub_rev]
              exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
            exact hdx.trans_lt (hnear.trans_le ((min_le_right _ _).trans (by linarith)))
          have h2 : ‖fderiv ℝ Φ w - fderiv ℝ Φ x‖ < c₀ / 4 := by
            have hx_cth : x ∈ Metric.cthickening δ₁ K :=
              Metric.mem_cthickening_of_dist_le x x δ₁ K hx (by rw [dist_self]; exact hδ₁.le)
            have := hδu w (hseg_sub hw) x hx_cth hdw
            rwa [dist_eq_norm] at this
          have htri := norm_add_le (fderiv ℝ Θ w - fderiv ℝ Φ w) (fderiv ℝ Φ w - fderiv ℝ Φ x)
          rw [sub_add_sub_cancel] at htri
          linarith
        have hmv := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le hg_diff hdg_bd
          (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
        have hg_sub : g y - g x = -fderiv ℝ Φ x (y - x) := by
          dsimp only [g]; rw [hEq, map_sub]; abel
        rw [hg_sub, norm_neg] at hmv
        have hlo := hlin_lower x hx (y - x)
        have h0 : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
        exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
      · push Not at hnear
        exfalso
        have hfar := hdfar_bd (x, y) ⟨⟨hx, hy⟩, hnear⟩
        have hx_cth : x ∈ Metric.cthickening δ₁ K :=
          Metric.mem_cthickening_of_dist_le x x δ₁ K hx (by rw [dist_self]; exact hδ₁.le)
        have hy_cth : y ∈ Metric.cthickening δ₁ K :=
          Metric.mem_cthickening_of_dist_le y y δ₁ K hy (by rw [dist_self]; exact hδ₁.le)
        have hx1 := (hclose x hx_cth).1.trans_le (min_le_right _ _)
        have hy1 := (hclose y hy_cth).1.trans_le (min_le_right _ _)
        have hsub : Φ x - Φ y = (Φ x - Θ x) + (Θ y - Φ y) := by rw [hEq]; abel
        have htri : ‖Φ x - Φ y‖ ≤ ‖Θ x - Φ x‖ + ‖Θ y - Φ y‖ := by
          rw [hsub]
          exact (norm_add_le (Φ x - Θ x) (Θ y - Φ y)).trans_eq (by rw [norm_sub_rev])
        linarith
    · -- Bijective `fderiv` of `Θ` on `K`:
      intro z hz
      have hinj : Function.Injective (fderiv ℝ Θ z) := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have h1 := hlin_lower z hz v
        have h2 : ‖fderiv ℝ Θ z v - fderiv ℝ Φ z v‖ ≤ ‖fderiv ℝ Θ z - fderiv ℝ Φ z‖ * ‖v‖ := by
          simpa only [sub_apply] using (fderiv ℝ Θ z - fderiv ℝ Φ z).le_opNorm v
        rw [hv, zero_sub, norm_neg] at h2
        have hz_cth : z ∈ Metric.cthickening δ₁ K :=
          Metric.mem_cthickening_of_dist_le z z δ₁ K hz (by rw [dist_self]; exact hδ₁.le)
        have h3 : ‖fderiv ℝ Θ z - fderiv ℝ Φ z‖ < c₀ / 4 :=
          (hclose z hz_cth).2.trans_le (min_le_left _ _)
        have hv0 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
        exact norm_eq_zero.mp hv0
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  · -- Empty `K`: trivial!
    have hK_empty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    subst hK_empty
    refine ⟨1, 1, zero_lt_one, zero_lt_one, by simp, fun _ _ _ => ⟨by simp, by simp⟩⟩

set_option maxHeartbeats 1800000 in
/-- **Hadamard Rescaled `C¹` Approximation Lemma (`exists_hadamard_rescaled_c1_close`)**:
Given `H : Euc4 → Euc4` `C^∞` on `ball 0 r_H` (`0 < r_H`) with `H 0 = 0` and
`∀ u, ‖u‖ < r_H → (H (u, 0)).2 = 0`, let `A := ∂H₁/∂u (0, 0)` and `C := ∂H₂/∂v (0, 0)`.
Then for EVERY `ε > 0` and `R_dom > 0`, there exists `r_max > 0` such that for EVERY `r ∈ (0, r_max]`,
there exists `ρ_max > 0` such that for EVERY `ρ ∈ (0, ρ_max]`, the rescaled map
`H_{r, ρ}(y, w) = (r⁻¹ • H₁(r • y, ρ • w), ρ⁻¹ • H₂(r • y, ρ • w))`
is `C^∞` on `ball 0 R_dom` and `ε`-close in `C¹` to `(y, w) ↦ (A y, C w)` on `closedBall 0 R_dom`! -/
theorem exists_hadamard_rescaled_c1_close {H : Euc4 → Euc4} {r_H : ℝ} (hrH : 0 < r_H)
    (hH_cd : ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc4) r_H)) (hH0 : H 0 = 0)
    (hH2_zero : ∀ u : Euc 2, ‖u‖ < r_H →
      (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).2 = 0)
    {R_dom ε : ℝ} (hRdom : 0 < R_dom) (hε : 0 < ε) :
    let A : Euc 2 →L[ℝ] Euc 2 :=
      euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
        ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))
    let C : Euc 2 →L[ℝ] Euc 2 :=
      euc4SndCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
        ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))))
    let L : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((A.comp euc4FstCLM).prod (C.comp euc4SndCLM))
    ∃ r_max : ℝ, 0 < r_max ∧ ∀ r : ℝ, 0 < r → r ≤ r_max →
      ∃ ρ_max : ℝ, 0 < ρ_max ∧ ρ_max ≤ r ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_max →
        let H_sc : Euc4 → Euc4 := fun z =>
          let z' := euc2ProdToEuc4 (r • euc4FstCLM z, ρ • euc4SndCLM z)
          euc2ProdToEuc4 (r⁻¹ • euc4FstCLM (H z'), ρ⁻¹ • euc4SndCLM (H z'))
        (∀ z ∈ Metric.closedBall (0 : Euc4) (R_dom + 1),
          euc2ProdToEuc4 (r • euc4FstCLM z, ρ • euc4SndCLM z) ∈ Metric.ball (0 : Euc4) r_H) ∧
        ContDiffOn ℝ ∞ H_sc (Metric.ball (0 : Euc4) (R_dom + 1)) ∧
        ∀ z ∈ Metric.closedBall (0 : Euc4) R_dom,
          ‖H_sc z - L z‖ < ε ∧ ‖fderiv ℝ H_sc z - L‖ < ε := by
  intro A C L
  -- Helper linear injections `ι₁(u) = (u, 0)` and `ι₂(v) = (0, v)`:
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let ι₂ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
  have hA_def : A = euc4FstCLM.comp ((fderiv ℝ H 0).comp ι₁) := rfl
  have hC_def : C = euc4SndCLM.comp ((fderiv ℝ H 0).comp ι₂) := rfl
  have hι₁_apply (u : Euc 2) : ι₁ u = euc2ProdToEuc4 (u, 0) := rfl
  have hι₂_apply (v : Euc 2) : ι₂ v = euc2ProdToEuc4 (0, v) := rfl
  have hι₁_norm (u : Euc 2) : ‖ι₁ u‖ = ‖u‖ := by
    rw [hι₁_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  have hι₂_norm (v : Euc 2) : ‖ι₂ v‖ = ‖v‖ := by
    rw [hι₂_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  have hnorm_split (x : Euc4) : ‖euc4FstCLM x‖ ≤ ‖x‖ ∧ ‖euc4SndCLM x‖ ≤ ‖x‖ := by
    have hsq : ‖x‖ ^ 2 = ‖euc4FstCLM x‖ ^ 2 + ‖euc4SndCLM x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
    exact ⟨by nlinarith [norm_nonneg x, norm_nonneg (euc4FstCLM x), sq_nonneg ‖euc4SndCLM x‖],
      by nlinarith [norm_nonneg x, norm_nonneg (euc4SndCLM x), sq_nonneg ‖euc4FstCLM x‖]⟩
  have hnorm_prod (a b : Euc 2) : ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
    have hsq : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]
  have hf1_norm_le : ‖euc4FstCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x => by simpa using (hnorm_split x).1
  have hf2_norm_le : ‖euc4SndCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x => by simpa using (hnorm_split x).2
  have hι₁_op : ‖ι₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun u => by simp [hι₁_norm u]
  have hι₂_op : ‖ι₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun v => by simp [hι₂_norm v]
  -- Bounds on `fderiv ℝ H` and `fderiv ℝ (fderiv ℝ H)` on `closedBall 0 (r_H / 2)`:
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ H) (Metric.ball (0 : Euc4) r_H) :=
    hH_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp)
  have hfd2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ H)) (Metric.ball (0 : Euc4) r_H) :=
    hfd_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
  have hhalf_sub : Metric.closedBall (0 : Euc4) (r_H / 2) ⊆ Metric.ball (0 : Euc4) r_H :=
    Metric.closedBall_subset_ball (half_lt_self hrH)
  obtain ⟨B1, hB1⟩ := (isCompact_closedBall (0 : Euc4) (r_H / 2)).exists_bound_of_continuousOn
    (hfd_cd.continuousOn.mono hhalf_sub)
  have hfd2n : ContinuousOn (fun x : Euc4 => ‖fderiv ℝ (fderiv ℝ H) x‖)
      (Metric.ball (0 : Euc4) r_H) :=
    @ContinuousOn.norm Euc4 (Euc4 →L[ℝ] Euc4 →L[ℝ] Euc4) _ _ (fderiv ℝ (fderiv ℝ H)) _ hfd2_cont
  obtain ⟨B2, hB2'⟩ := (isCompact_closedBall (0 : Euc4) (r_H / 2)).exists_bound_of_continuousOn
    (f := fun x : Euc4 => ‖fderiv ℝ (fderiv ℝ H) x‖) (hfd2n.mono hhalf_sub)
  have hB2 : ∀ x ∈ Metric.closedBall (0 : Euc4) (r_H / 2), ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ B2 :=
    fun x hx => by
      calc ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ |‖fderiv ℝ (fderiv ℝ H) x‖| := le_abs_self _
        _ = ‖‖fderiv ℝ (fderiv ℝ H) x‖‖ := (Real.norm_eq_abs _).symm
        _ ≤ B2 := hB2' x hx
  let M1 : ℝ := max 1 B1
  let M2 : ℝ := max 1 B2
  have hM1 : 0 < M1 := zero_lt_one.trans_le (le_max_left _ _)
  have hM2 : 0 < M2 := zero_lt_one.trans_le (le_max_left _ _)
  -- Continuity of `fderiv ℝ H` at `0`: pick `δ_c ∈ (0, r_H / 2]` so `‖x‖ ≤ δ_c → ‖fderiv H x - fderiv H 0‖ ≤ ε_0`:
  let ε₀ : ℝ := ε / (8 * (R_dom + 1))
  have hε₀_pos : 0 < ε₀ := by positivity
  have hfd_cont0 : ContinuousAt (fderiv ℝ H) 0 :=
    hfd_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH))
  rw [Metric.continuousAt_iff] at hfd_cont0
  obtain ⟨δ_c0, hδc0_pos, hδc0⟩ := hfd_cont0 ε₀ hε₀_pos
  let δ_c : ℝ := min (r_H / 2) (δ_c0 / 2)
  have hδc_pos : 0 < δ_c := lt_min (half_pos hrH) (half_pos hδc0_pos)
  have hfd_close : ∀ x : Euc4, ‖x‖ ≤ δ_c → ‖fderiv ℝ H x - fderiv ℝ H 0‖ ≤ ε₀ := fun x hx => by
    have hlt : dist x 0 < δ_c0 := by
      rw [dist_zero_right]; exact hx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδc0_pos))
    have := hδc0 hlt; rw [dist_eq_norm] at this; exact this.le
  -- Crucial Hadamard identity: `euc4SndCLM ∘ fderiv ℝ H (u, 0) ∘ ι₁ = 0` for `‖u‖ < r_H`!
  have hH2_du_zero : ∀ u : Euc 2, ‖u‖ < r_H →
      euc4SndCLM.comp ((fderiv ℝ H (ι₁ u)).comp ι₁) = 0 := fun u hu => by
    have hmem : ι₁ u ∈ Metric.ball (0 : Euc4) r_H := by
      rw [mem_ball_zero_iff, hι₁_norm]; exact hu
    have hdiff_H : DifferentiableAt ℝ H (ι₁ u) :=
      (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)
    have hc : HasFDerivAt (fun x : Euc 2 => euc4SndCLM (H (ι₁ x)))
        (euc4SndCLM.comp ((fderiv ℝ H (ι₁ u)).comp ι₁)) u :=
      euc4SndCLM.hasFDerivAt.comp u (hdiff_H.hasFDerivAt.comp u ι₁.hasFDerivAt)
    have hev : (fun x : Euc 2 => euc4SndCLM (H (ι₁ x))) =ᶠ[𝓝 u] fun _ => (0 : Euc 2) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu))
        fun x hx => hH2_zero x (mem_ball_zero_iff.mp hx)
    have hc0 : HasFDerivAt (fun x : Euc 2 => euc4SndCLM (H (ι₁ x))) 0 u :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : Euc 2) u).congr_of_eventuallyEq hev
    exact hc.unique hc0
  -- Choose `r_max`:
  let r_max : ℝ := min (δ_c / (4 * (R_dom + 1))) (ε₀ / (2 * M2 * (R_dom + 1)))
  have hrmax_pos : 0 < r_max := lt_min (by positivity) (by positivity)
  refine ⟨r_max, hrmax_pos, fun r hr0 hrle => ?_⟩
  -- Choose `ρ_max ≤ r`:
  let ρ_max : ℝ := min r (r * ε₀ / (2 * M1 * (R_dom + 1)))
  have hρmax_pos : 0 < ρ_max := lt_min hr0 (by positivity)
  refine ⟨ρ_max, hρmax_pos, min_le_left _ _, fun ρ hρ0 hρle => ?_⟩
  have hρ_le_r : ρ ≤ r := hρle.trans (min_le_left _ _)
  have hρ_div : ρ / r * M1 * (R_dom + 1) ≤ ε₀ / 2 := by
    have h1 : ρ ≤ r * ε₀ / (2 * M1 * (R_dom + 1)) := hρle.trans (min_le_right _ _)
    have h2 : ρ * (2 * M1 * (R_dom + 1)) ≤ r * ε₀ := (le_div_iff₀ (by positivity)).mp h1
    have h3 : (ρ / r) * M1 * (R_dom + 1) = (ρ * (2 * M1 * (R_dom + 1))) / (2 * r) := by
      field_simp [hr0.ne']
    rw [h3, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hr_M2 : r * M2 * (R_dom + 1) ≤ ε₀ / 2 := by
    have h1 : r ≤ ε₀ / (2 * M2 * (R_dom + 1)) := hrle.trans (min_le_right _ _)
    have h2 : r * (2 * M2 * (R_dom + 1)) ≤ ε₀ := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hscale_in : ∀ z : Euc4, ‖z‖ ≤ R_dom + 1 →
      ‖euc2ProdToEuc4 (r • euc4FstCLM z, ρ • euc4SndCLM z)‖ ≤ δ_c := fun z hz => by
    have h1 := hnorm_prod (r • euc4FstCLM z) (ρ • euc4SndCLM z)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg hρ0.le] at h1
    have hs := hnorm_split z
    have hle1 : r * ‖euc4FstCLM z‖ + ρ * ‖euc4SndCLM z‖ ≤ 2 * r * (R_dom + 1) := by
      nlinarith [norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]
    have hle2 : 2 * r * (R_dom + 1) ≤ δ_c / 2 := by
      have h := hrle.trans (min_le_left _ _)
      have h' : r * (4 * (R_dom + 1)) ≤ δ_c := (le_div_iff₀ (by positivity)).mp h
      linarith
    linarith
  have hmem_ball : ∀ z ∈ Metric.closedBall (0 : Euc4) (R_dom + 1),
      euc2ProdToEuc4 (r • euc4FstCLM z, ρ • euc4SndCLM z) ∈ Metric.ball (0 : Euc4) r_H := fun z hz => by
    rw [mem_ball_zero_iff]
    exact (hscale_in z (mem_closedBall_zero_iff.mp hz)).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hrH))
  -- Define `D_in` and `D_out` linear scaling operators:
  let D_in : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((r • euc4FstCLM).prod (ρ • euc4SndCLM))
  let D_out : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((r⁻¹ • euc4FstCLM).prod (ρ⁻¹ • euc4SndCLM))
  let H_sc : Euc4 → Euc4 := fun z => D_out (H (D_in z))
  have hHsc_cd : ContDiffOn ℝ ∞ H_sc (Metric.ball (0 : Euc4) (R_dom + 1)) :=
    D_out.contDiff.comp_contDiffOn (hH_cd.comp D_in.contDiff.contDiffOn
      fun z hz => hmem_ball z (Metric.ball_subset_closedBall hz))
  refine ⟨hmem_ball, hHsc_cd, fun z hz => ?_⟩
  have hz_le : ‖z‖ ≤ R_dom := mem_closedBall_zero_iff.mp hz
  have hz_lt : z ∈ Metric.ball (0 : Euc4) (R_dom + 1) := mem_ball_zero_iff.mpr (by linarith)
  set y := euc4FstCLM z; set w := euc4SndCLM z
  have hy_le : ‖y‖ ≤ R_dom := (hnorm_split z).1.trans hz_le
  have hw_le : ‖w‖ ≤ R_dom := (hnorm_split z).2.trans hz_le
  have hDin_eq : D_in z = euc2ProdToEuc4 (r • y, ρ • w) := rfl
  have hDin_norm : ‖D_in z‖ ≤ δ_c := hscale_in z (by linarith)
  have hru_norm : ‖r • y‖ ≤ δ_c := by
    have h1 := (hnorm_split (D_in z)).1
    rw [hDin_eq, tg_euc4FstCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    exact h1.trans hDin_norm
  have hδc_half : δ_c ≤ r_H / 2 := min_le_left _ _
  -- Part A: C⁰ bound `‖H_sc z - L z‖ < ε`!
  have hC0 : ‖H_sc z - L z‖ < ε := by
    -- Split `H_sc z - L z = (r⁻¹ • (H₁(ry, ρw) - A(ry)), ρ⁻¹ • (H₂(ry, ρw) - C(ρw)))`!
    have hsub1 : euc4FstCLM (H_sc z - L z) =
        r⁻¹ • (euc4FstCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) - A (r • y)) := by
      rw [map_sub]
      have hL1 : euc4FstCLM (L z) = A y := by
        simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          tg_euc2ProdToEuc4CLM_apply, tg_euc4FstCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      have hH1 : euc4FstCLM (H_sc z) = r⁻¹ • euc4FstCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) := by
        simp only [H_sc, D_out, hDin_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          smul_apply, tg_euc2ProdToEuc4CLM_apply, tg_euc4FstCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hH1, hL1, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    have hsub2 : euc4SndCLM (H_sc z - L z) =
        ρ⁻¹ • (euc4SndCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) - C (ρ • w)) := by
      rw [map_sub]
      have hL2 : euc4SndCLM (L z) = C w := by
        simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          tg_euc2ProdToEuc4CLM_apply, tg_euc4SndCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      have hH2 : euc4SndCLM (H_sc z) = ρ⁻¹ • euc4SndCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) := by
        simp only [H_sc, D_out, hDin_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          smul_apply, tg_euc2ProdToEuc4CLM_apply, tg_euc4SndCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hH2, hL2, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]
    -- Bound component 1: `‖H₁(ry, ρw) - H₁(ry, 0)‖ ≤ M1 * ρ * ‖w‖` and `‖H₁(ry, 0) - A(ry)‖ ≤ ε₀ * r * ‖y‖`!
    have h1a : ‖euc4FstCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) -
        euc4FstCLM (H (euc2ProdToEuc4 (r • y, 0)))‖ ≤ M1 * (ρ * ‖w‖) := by
      let g : Euc 2 → Euc 2 := fun v => euc4FstCLM (H (euc2ProdToEuc4 (r • y, v)))
      have hg_diff : ∀ v ∈ segment ℝ (0 : Euc 2) (ρ • w), DifferentiableAt ℝ g v := fun v hv => by
        have hv_le : ‖v‖ ≤ ρ * ‖w‖ := by
          rcases hv with ⟨a, b, ha, hb, hab, rfl⟩
          rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb, norm_smul, Real.norm_of_nonneg hρ0.le]
          exact mul_le_of_le_one_left (by positivity) (by linarith)
        have hm : euc2ProdToEuc4 (r • y, v) ∈ Metric.closedBall (0 : Euc4) (r_H / 2) := by
          rw [mem_closedBall_zero_iff]
          have h1 := (hnorm_prod (r • y) v).trans (add_le_add hru_norm hv_le)
          have h2 : ρ * ‖w‖ ≤ r * (R_dom + 1) := by nlinarith [norm_nonneg w]
          have h3 : r * (R_dom + 1) ≤ δ_c / 4 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (R_dom + 1))).mp (hrle.trans (min_le_left _ _))
            linarith
          have h4 : ‖r • y‖ ≤ δ_c / 4 := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith [norm_nonneg y]
          have h5 : ‖r • y‖ + ‖v‖ ≤ δ_c := by linarith
          exact ((hnorm_prod (r • y) v).trans h5).trans hδc_half
        have hH_d := (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hhalf_sub hm))).differentiableAt (by simp)
        exact euc4FstCLM.differentiableAt.comp v (hH_d.comp v
          (euc2ProdToEuc4CLM.differentiableAt.comp v ((differentiableAt_const (r • y)).prodMk differentiableAt_id)))
      have hdg : ∀ v ∈ segment ℝ (0 : Euc 2) (ρ • w), ‖fderiv ℝ g v‖ ≤ M1 := fun v hv => by
        have hv_le : ‖v‖ ≤ ρ * ‖w‖ := by
          rcases hv with ⟨a, b, ha, hb, hab, rfl⟩
          rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb, norm_smul, Real.norm_of_nonneg hρ0.le]
          exact mul_le_of_le_one_left (by positivity) (by linarith)
        have hm : euc2ProdToEuc4 (r • y, v) ∈ Metric.closedBall (0 : Euc4) (r_H / 2) := by
          rw [mem_closedBall_zero_iff]
          have h3 : r * (R_dom + 1) ≤ δ_c / 4 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (R_dom + 1))).mp (hrle.trans (min_le_left _ _))
            linarith
          have h4 : ‖r • y‖ ≤ δ_c / 4 := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith [norm_nonneg y]
          exact ((hnorm_prod (r • y) v).trans (by nlinarith [norm_nonneg w])).trans hδc_half
        have hH_d := (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hhalf_sub hm))).differentiableAt (by simp)
        have hfd : HasFDerivAt g (euc4FstCLM.comp ((fderiv ℝ H (euc2ProdToEuc4 (r • y, v))).comp ι₂)) v := by
          have hin : HasFDerivAt (fun x : Euc 2 => euc2ProdToEuc4 (r • y, x)) ι₂ v :=
            euc2ProdToEuc4CLM.hasFDerivAt.comp v ((hasFDerivAt_const (r • y) v).prodMk (hasFDerivAt_id v))
          exact euc4FstCLM.hasFDerivAt.comp _ (hH_d.hasFDerivAt.comp v hin)
        rw [hfd.fderiv]
        have hB := (hB1 _ hm).trans (le_max_right (1 : ℝ) B1)
        calc ‖euc4FstCLM.comp ((fderiv ℝ H (euc2ProdToEuc4 (r • y, v))).comp ι₂)‖
            ≤ ‖euc4FstCLM‖ * (‖fderiv ℝ H (euc2ProdToEuc4 (r • y, v))‖ * ‖ι₂‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ 1 * (M1 * 1) :=
              mul_le_mul hf1_norm_le (mul_le_mul hB hι₂_op (norm_nonneg _) hM1.le) (by positivity) zero_le_one
          _ = M1 := by ring
      have hmv := (convex_segment (0 : Euc 2) (ρ • w)).norm_image_sub_le_of_norm_fderiv_le hg_diff hdg
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      simpa [g, norm_smul, Real.norm_of_nonneg hρ0.le] using hmv
    have h1b : ‖euc4FstCLM (H (euc2ProdToEuc4 (r • y, 0))) - A (r • y)‖ ≤ ε₀ * (r * ‖y‖) := by
      let g : Euc 2 → Euc 2 := fun u => euc4FstCLM (H (ι₁ u)) - A u
      have hg0 : g 0 = 0 := by
        dsimp only [g]; rw [hι₁_apply, tg_euc2ProdToEuc4_zero, hH0, map_zero, map_zero, sub_self]
      have hg_diff : ∀ u ∈ segment ℝ (0 : Euc 2) (r • y), DifferentiableAt ℝ g u := fun u hu => by
        have hu_le : ‖u‖ ≤ δ_c := by
          rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
          rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb]
          exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hru_norm
        have hm : ι₁ u ∈ Metric.ball (0 : Euc4) r_H := by
          rw [mem_ball_zero_iff, hι₁_norm]; exact hu_le.trans_lt (hδc_half.trans_lt (half_lt_self hrH))
        exact (euc4FstCLM.differentiableAt.comp u
          (((hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).differentiableAt (by simp)).comp u ι₁.differentiableAt)).sub
            A.differentiableAt
      have hdg : ∀ u ∈ segment ℝ (0 : Euc 2) (r • y), ‖fderiv ℝ g u‖ ≤ ε₀ := fun u hu => by
        have hu_le : ‖u‖ ≤ δ_c := by
          rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
          rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb]
          exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hru_norm
        have hm : ι₁ u ∈ Metric.ball (0 : Euc4) r_H := by
          rw [mem_ball_zero_iff, hι₁_norm]; exact hu_le.trans_lt (hδc_half.trans_lt (half_lt_self hrH))
        have hH_d := (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).differentiableAt (by simp)
        have hfd : HasFDerivAt g (euc4FstCLM.comp (((fderiv ℝ H (ι₁ u) - fderiv ℝ H 0)).comp ι₁)) u := by
          have h1 : HasFDerivAt g ((euc4FstCLM.comp ((fderiv ℝ H (ι₁ u)).comp ι₁)) - A) u :=
            (euc4FstCLM.hasFDerivAt.comp u (hH_d.hasFDerivAt.comp u ι₁.hasFDerivAt)).sub A.hasFDerivAt
          refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
          rw [hA_def]
          simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
        rw [hfd.fderiv]
        have hcl := hfd_close (ι₁ u) (by rw [hι₁_norm]; exact hu_le)
        calc ‖euc4FstCLM.comp ((fderiv ℝ H (ι₁ u) - fderiv ℝ H 0).comp ι₁)‖
            ≤ ‖euc4FstCLM‖ * (‖fderiv ℝ H (ι₁ u) - fderiv ℝ H 0‖ * ‖ι₁‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ 1 * (ε₀ * 1) :=
              mul_le_mul hf1_norm_le (mul_le_mul hcl hι₁_op (norm_nonneg _) hε₀_pos.le) (by positivity) zero_le_one
          _ = ε₀ := by ring
      have hmv := (convex_segment (0 : Euc 2) (r • y)).norm_image_sub_le_of_norm_fderiv_le hg_diff hdg
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      rw [hg0, sub_zero, sub_zero] at hmv
      simpa [g, hι₁_apply, norm_smul, Real.norm_of_nonneg hr0.le] using hmv
    -- Bound component 2: `H₂(ry, 0) = 0`, so MVT on `v ↦ H₂(ry, v) - C v` gives `‖H₂(ry, ρw) - C(ρw)‖ ≤ ε₀ * ρ * ‖w‖`!
    have h2 : ‖euc4SndCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) - C (ρ • w)‖ ≤ ε₀ * (ρ * ‖w‖) := by
      let g : Euc 2 → Euc 2 := fun v => euc4SndCLM (H (euc2ProdToEuc4 (r • y, v))) - C v
      have hg0 : g 0 = 0 := by
        dsimp only [g]; rw [map_zero, sub_zero]
        exact hH2_zero (r • y) (hru_norm.trans_lt (hδc_half.trans_lt (half_lt_self hrH)))
      have hseg_dc : ∀ v ∈ segment ℝ (0 : Euc 2) (ρ • w), ‖euc2ProdToEuc4 (r • y, v)‖ ≤ δ_c := fun v hv => by
        have hv_le : ‖v‖ ≤ ρ * ‖w‖ := by
          rcases hv with ⟨a, b, ha, hb, hab, rfl⟩
          rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb, norm_smul, Real.norm_of_nonneg hρ0.le]
          exact mul_le_of_le_one_left (by positivity) (by linarith)
        have h3 : r * (R_dom + 1) ≤ δ_c / 4 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (R_dom + 1))).mp (hrle.trans (min_le_left _ _))
          linarith
        have h4 : ‖r • y‖ ≤ δ_c / 4 := by
          rw [norm_smul, Real.norm_of_nonneg hr0.le]
          exact (mul_le_mul_of_nonneg_left (hy_le.trans (by linarith)) hr0.le).trans h3
        have h5 : ‖v‖ ≤ δ_c / 4 :=
          hv_le.trans ((mul_le_mul hρ_le_r (hw_le.trans (by linarith)) (norm_nonneg w) hr0.le).trans h3)
        exact (hnorm_prod (r • y) v).trans (by linarith)
      have hg_diff : ∀ v ∈ segment ℝ (0 : Euc 2) (ρ • w), DifferentiableAt ℝ g v := fun v hv => by
        have hm : euc2ProdToEuc4 (r • y, v) ∈ Metric.ball (0 : Euc4) r_H := by
          rw [mem_ball_zero_iff]; exact (hseg_dc v hv).trans_lt (hδc_half.trans_lt (half_lt_self hrH))
        have hH_d := (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).differentiableAt (by simp)
        exact (euc4SndCLM.differentiableAt.comp v (hH_d.comp v
          (euc2ProdToEuc4CLM.differentiableAt.comp v ((differentiableAt_const (r • y)).prodMk differentiableAt_id)))).sub
            C.differentiableAt
      have hdg : ∀ v ∈ segment ℝ (0 : Euc 2) (ρ • w), ‖fderiv ℝ g v‖ ≤ ε₀ := fun v hv => by
        have hle_dc : ‖euc2ProdToEuc4 (r • y, v)‖ ≤ δ_c := hseg_dc v hv
        have hm : euc2ProdToEuc4 (r • y, v) ∈ Metric.ball (0 : Euc4) r_H := by
          rw [mem_ball_zero_iff]; exact hle_dc.trans_lt (hδc_half.trans_lt (half_lt_self hrH))
        have hH_d := (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).differentiableAt (by simp)
        have hfd : HasFDerivAt g (euc4SndCLM.comp (((fderiv ℝ H (euc2ProdToEuc4 (r • y, v)) - fderiv ℝ H 0)).comp ι₂)) v := by
          have hin : HasFDerivAt (fun x : Euc 2 => euc2ProdToEuc4 (r • y, x)) ι₂ v :=
            euc2ProdToEuc4CLM.hasFDerivAt.comp v ((hasFDerivAt_const (r • y) v).prodMk (hasFDerivAt_id v))
          have h1 : HasFDerivAt g (euc4SndCLM.comp ((fderiv ℝ H (euc2ProdToEuc4 (r • y, v))).comp ι₂) - C) v :=
            (euc4SndCLM.hasFDerivAt.comp v (hH_d.hasFDerivAt.comp v hin)).sub C.hasFDerivAt
          refine h1.congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
          rw [hC_def]
          simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
        rw [hfd.fderiv]
        have hcl := hfd_close (euc2ProdToEuc4 (r • y, v)) hle_dc
        calc ‖euc4SndCLM.comp ((fderiv ℝ H (euc2ProdToEuc4 (r • y, v)) - fderiv ℝ H 0).comp ι₂)‖
            ≤ ‖euc4SndCLM‖ * (‖fderiv ℝ H (euc2ProdToEuc4 (r • y, v)) - fderiv ℝ H 0‖ * ‖ι₂‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ 1 * (ε₀ * 1) :=
              mul_le_mul hf2_norm_le (mul_le_mul hcl hι₂_op (norm_nonneg _) hε₀_pos.le) (by positivity) zero_le_one
          _ = ε₀ := by ring
      have hmv := (convex_segment (0 : Euc 2) (ρ • w)).norm_image_sub_le_of_norm_fderiv_le hg_diff hdg
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      rw [hg0, sub_zero, sub_zero] at hmv
      simpa [g, norm_smul, Real.norm_of_nonneg hρ0.le] using hmv
    have hc1_bd : ‖euc4FstCLM (H_sc z - L z)‖ ≤ ε₀ * R_dom + ε₀ / 2 := by
      rw [hsub1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
      have htri := norm_add_le
        (euc4FstCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) - euc4FstCLM (H (euc2ProdToEuc4 (r • y, 0))))
        (euc4FstCLM (H (euc2ProdToEuc4 (r • y, 0))) - A (r • y))
      rw [sub_add_sub_cancel] at htri
      have hsum : ‖euc4FstCLM (H (euc2ProdToEuc4 (r • y, ρ • w))) - A (r • y)‖ ≤
          M1 * (ρ * ‖w‖) + ε₀ * (r * ‖y‖) := htri.trans (add_le_add h1a h1b)
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hr0.le)
      have hrew : r⁻¹ * (M1 * (ρ * ‖w‖) + ε₀ * (r * ‖y‖)) =
          (ρ / r) * M1 * ‖w‖ + ε₀ * ‖y‖ := by field_simp [hr0.ne']
      rw [hrew] at hmul
      have hw_term : (ρ / r) * M1 * ‖w‖ ≤ ε₀ / 2 :=
        (mul_le_mul_of_nonneg_left (hw_le.trans (by linarith : R_dom ≤ R_dom + 1)) (by positivity)).trans hρ_div
      have hy_term : ε₀ * ‖y‖ ≤ ε₀ * R_dom := mul_le_mul_of_nonneg_left hy_le hε₀_pos.le
      linarith
    have hc2_bd : ‖euc4SndCLM (H_sc z - L z)‖ ≤ ε₀ * R_dom := by
      rw [hsub2, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le)]
      have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hρ0.le)
      have hrew : ρ⁻¹ * (ε₀ * (ρ * ‖w‖)) = ε₀ * ‖w‖ := by field_simp [hρ0.ne']
      rw [hrew] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_left hw_le hε₀_pos.le)
    have hfull : ‖H_sc z - L z‖ ≤ ‖euc4FstCLM (H_sc z - L z)‖ + ‖euc4SndCLM (H_sc z - L z)‖ := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (H_sc z - L z)]
      exact hnorm_prod _ _
    have hε0_mul : ε₀ * (R_dom + 1) = ε / 8 := by dsimp only [ε₀]; field_simp [show R_dom + 1 ≠ 0 by linarith]
    linarith [hfull, hc1_bd, hc2_bd, hε0_mul, hε₀_pos]
  -- Part B: C¹ bound `‖fderiv ℝ H_sc z - L‖ < ε`!
  have hC1 : ‖fderiv ℝ H_sc z - L‖ < ε := by
    have hH_d : DifferentiableAt ℝ H (D_in z) :=
      (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hmem_ball z (Metric.ball_subset_closedBall hz_lt)))).differentiableAt (by simp)
    have hfd_eq : fderiv ℝ H_sc z = D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) :=
      (D_out.hasFDerivAt.comp _ (hH_d.hasFDerivAt.comp z D_in.hasFDerivAt)).fderiv
    rw [hfd_eq]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity : (0 : ℝ) ≤ 4 * ε₀) fun q => ?_) ?_
    · set q1 := euc4FstCLM q; set q2 := euc4SndCLM q
      have hq1_le : ‖q1‖ ≤ ‖q‖ := (hnorm_split q).1
      have hq2_le : ‖q2‖ ≤ ‖q‖ := (hnorm_split q).2
      have hDin_q : D_in q = ι₁ (r • q1) + ι₂ (ρ • q2) := by
        rw [hι₁_apply, hι₂_apply]
        change euc2ProdToEuc4 (r • q1, ρ • q2) = euc2ProdToEuc4 (r • q1, 0) + euc2ProdToEuc4 (0, ρ • q2)
        rw [← tg_euc2ProdToEuc4CLM_apply, ← tg_euc2ProdToEuc4CLM_apply, ← tg_euc2ProdToEuc4CLM_apply,
          ← map_add]; simp
      -- Component 1 of `(D_out ∘ fderiv H (D_in z) ∘ D_in - L) q`:
      have hc1 : euc4FstCLM ((D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) - L) q) =
          euc4FstCLM ((fderiv ℝ H (D_in z) - fderiv ℝ H 0) (ι₁ q1)) +
            (ρ / r) • euc4FstCLM (fderiv ℝ H (D_in z) (ι₂ q2)) := by
        have h1 : euc4FstCLM (D_out ((fderiv ℝ H (D_in z)) (D_in q))) =
            r⁻¹ • euc4FstCLM ((fderiv ℝ H (D_in z)) (D_in q)) := by
          simp only [D_out, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            smul_apply, tg_euc2ProdToEuc4CLM_apply, tg_euc4FstCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hL1 : euc4FstCLM (L q) = euc4FstCLM (fderiv ℝ H 0 (ι₁ q1)) := by
          change euc4FstCLM (euc2ProdToEuc4 (A q1, C q2)) = _
          rw [tg_euc4FstCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4, hA_def]
          rfl
        rw [sub_apply, map_sub]
        change euc4FstCLM (D_out ((fderiv ℝ H (D_in z)) (D_in q))) - euc4FstCLM (L q) = _
        rw [h1, hL1, hDin_q]
        simp only [map_add, map_smul, smul_add, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul,
          inv_mul_eq_div, sub_apply, map_sub]
        abel
      -- Component 2 of `(D_out ∘ fderiv H (D_in z) ∘ D_in - L) q`:
      have hc2 : euc4SndCLM ((D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) - L) q) =
          (r / ρ) • euc4SndCLM ((fderiv ℝ H (D_in z) - fderiv ℝ H (ι₁ (r • y))) (ι₁ q1)) +
            euc4SndCLM ((fderiv ℝ H (D_in z) - fderiv ℝ H 0) (ι₂ q2)) := by
        have hzero_q1 : euc4SndCLM (fderiv ℝ H (ι₁ (r • y)) (ι₁ q1)) = 0 := by
          have h0 := hH2_du_zero (r • y) (hru_norm.trans_lt (hδc_half.trans_lt (half_lt_self hrH)))
          exact congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T q1) h0
        have h2 : euc4SndCLM (D_out ((fderiv ℝ H (D_in z)) (D_in q))) =
            ρ⁻¹ • euc4SndCLM ((fderiv ℝ H (D_in z)) (D_in q)) := by
          simp only [D_out, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            smul_apply, tg_euc2ProdToEuc4CLM_apply, tg_euc4SndCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hL2 : euc4SndCLM (L q) = euc4SndCLM (fderiv ℝ H 0 (ι₂ q2)) := by
          change euc4SndCLM (euc2ProdToEuc4 (A q1, C q2)) = _
          rw [tg_euc4SndCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4, hC_def]
          rfl
        rw [sub_apply, map_sub]
        change euc4SndCLM (D_out ((fderiv ℝ H (D_in z)) (D_in q))) - euc4SndCLM (L q) = _
        rw [h2, hL2, hDin_q]
        rw [map_smul] at hzero_q1
        simp only [map_add, map_smul, smul_add, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul,
          inv_mul_eq_div, sub_apply, map_sub, hzero_q1, sub_zero]
        abel
      -- Bound all 4 terms!
      have hfd_diff0 := hfd_close (D_in z) hDin_norm
      have hfd_B1 : ‖fderiv ℝ H (D_in z)‖ ≤ M1 :=
        (hB1 (D_in z) (mem_closedBall_zero_iff.mpr (hDin_norm.trans hδc_half))).trans (le_max_right _ _)
      -- Hadamard Lipschitz bound `‖fderiv H (ry, ρw) - fderiv H (ry, 0)‖ ≤ M2 * ρ * ‖w‖`:
      have hfd_lip : ‖fderiv ℝ H (D_in z) - fderiv ℝ H (ι₁ (r • y))‖ ≤ M2 * (ρ * ‖w‖) := by
        have hconv := convex_closedBall (0 : Euc4) (r_H / 2)
        have hm1 : D_in z ∈ Metric.closedBall (0 : Euc4) (r_H / 2) :=
          mem_closedBall_zero_iff.mpr (hDin_norm.trans hδc_half)
        have hm2 : ι₁ (r • y) ∈ Metric.closedBall (0 : Euc4) (r_H / 2) :=
          mem_closedBall_zero_iff.mpr (by rw [hι₁_norm]; exact hru_norm.trans hδc_half)
        have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ H) (C := M2)
          (fun x hx => (hfd_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hhalf_sub hx))).differentiableAt (by simp))
          (fun x hx => (hB2 x hx).trans (le_max_right _ _)) hm2 hm1
        have hsub_eq : D_in z - ι₁ (r • y) = ι₂ (ρ • w) := by
          rw [hDin_eq, hι₁_apply, hι₂_apply, ← tg_euc2ProdToEuc4CLM_apply,
            ← tg_euc2ProdToEuc4CLM_apply, ← tg_euc2ProdToEuc4CLM_apply, ← map_sub]
          simp
        rw [hsub_eq, hι₂_norm, norm_smul, Real.norm_of_nonneg hρ0.le] at hmv
        exact hmv
      have ht1 : ‖euc4FstCLM ((fderiv ℝ H (D_in z) - fderiv ℝ H 0) (ι₁ q1))‖ ≤ ε₀ * ‖q‖ := by
        calc _ ≤ ‖(fderiv ℝ H (D_in z) - fderiv ℝ H 0) (ι₁ q1)‖ := (hnorm_split _).1
          _ ≤ ‖fderiv ℝ H (D_in z) - fderiv ℝ H 0‖ * ‖ι₁ q1‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ε₀ * ‖q‖ := mul_le_mul hfd_diff0 (by rw [hι₁_norm]; exact hq1_le) (norm_nonneg _) hε₀_pos.le
      have ht2 : ‖(ρ / r) • euc4FstCLM (fderiv ℝ H (D_in z) (ι₂ q2))‖ ≤ (ε₀ / 2) * ‖q‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ0.le hr0.le)]
        have h1 : ‖euc4FstCLM (fderiv ℝ H (D_in z) (ι₂ q2))‖ ≤ M1 * ‖q‖ := by
          calc _ ≤ ‖fderiv ℝ H (D_in z) (ι₂ q2)‖ := (hnorm_split _).1
            _ ≤ ‖fderiv ℝ H (D_in z)‖ * ‖ι₂ q2‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ M1 * ‖q‖ := mul_le_mul hfd_B1 (by rw [hι₂_norm]; exact hq2_le) (norm_nonneg _) hM1.le
        have h2 : (ρ / r) * M1 ≤ ε₀ / 2 := by
          have hR1 : (1 : ℝ) ≤ R_dom + 1 := by linarith
          calc (ρ / r) * M1 = (ρ / r) * M1 * 1 := (mul_one _).symm
            _ ≤ (ρ / r) * M1 * (R_dom + 1) := mul_le_mul_of_nonneg_left hR1 (by positivity)
            _ ≤ ε₀ / 2 := hρ_div
        calc (ρ / r) * ‖euc4FstCLM (fderiv ℝ H (D_in z) (ι₂ q2))‖
            ≤ (ρ / r) * (M1 * ‖q‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((ρ / r) * M1) * ‖q‖ := by ring
          _ ≤ (ε₀ / 2) * ‖q‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg q)
      have ht3 : ‖(r / ρ) • euc4SndCLM ((fderiv ℝ H (D_in z) - fderiv ℝ H (ι₁ (r • y))) (ι₁ q1))‖ ≤
          (ε₀ / 2) * ‖q‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr0.le hρ0.le)]
        have h1 : ‖euc4SndCLM ((fderiv ℝ H (D_in z) - fderiv ℝ H (ι₁ (r • y))) (ι₁ q1))‖ ≤
            M2 * (ρ * ‖w‖) * ‖q‖ := by
          calc _ ≤ ‖(fderiv ℝ H (D_in z) - fderiv ℝ H (ι₁ (r • y))) (ι₁ q1)‖ := (hnorm_split _).2
            _ ≤ ‖fderiv ℝ H (D_in z) - fderiv ℝ H (ι₁ (r • y))‖ * ‖ι₁ q1‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ M2 * (ρ * ‖w‖) * ‖q‖ :=
                mul_le_mul hfd_lip (by rw [hι₁_norm]; exact hq1_le) (norm_nonneg _) (by positivity)
        have h2 : (r / ρ) * (M2 * (ρ * ‖w‖) * ‖q‖) = (r * M2 * ‖w‖) * ‖q‖ := by field_simp [hρ0.ne']
        have h3 : r * M2 * ‖w‖ ≤ ε₀ / 2 :=
          (mul_le_mul_of_nonneg_left (hw_le.trans (by linarith : R_dom ≤ R_dom + 1)) (by positivity)).trans hr_M2
        calc (r / ρ) * ‖euc4SndCLM ((fderiv ℝ H (D_in z) - fderiv ℝ H (ι₁ (r • y))) (ι₁ q1))‖
            ≤ (r / ρ) * (M2 * (ρ * ‖w‖) * ‖q‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (r * M2 * ‖w‖) * ‖q‖ := h2
          _ ≤ (ε₀ / 2) * ‖q‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg q)
      have ht4 : ‖euc4SndCLM ((fderiv ℝ H (D_in z) - fderiv ℝ H 0) (ι₂ q2))‖ ≤ ε₀ * ‖q‖ := by
        calc _ ≤ ‖(fderiv ℝ H (D_in z) - fderiv ℝ H 0) (ι₂ q2)‖ := (hnorm_split _).2
          _ ≤ ‖fderiv ℝ H (D_in z) - fderiv ℝ H 0‖ * ‖ι₂ q2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ε₀ * ‖q‖ := mul_le_mul hfd_diff0 (by rw [hι₂_norm]; exact hq2_le) (norm_nonneg _) hε₀_pos.le
      have hfull : ‖(D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) - L) q‖ ≤
          ‖euc4FstCLM ((D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) - L) q)‖ +
          ‖euc4SndCLM ((D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) - L) q)‖ := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod ((D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) - L) q)]
        exact hnorm_prod _ _
      have hb1 : ‖euc4FstCLM ((D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) - L) q)‖ ≤ (3 / 2 : ℝ) * ε₀ * ‖q‖ := by
        rw [hc1]
        calc _ ≤ _ + _ := norm_add_le _ _
          _ ≤ _ := by linarith only [ht1, ht2]
      have hb2 : ‖euc4SndCLM ((D_out.comp ((fderiv ℝ H (D_in z)).comp D_in) - L) q)‖ ≤ (3 / 2 : ℝ) * ε₀ * ‖q‖ := by
        rw [hc2]
        calc _ ≤ _ + _ := norm_add_le _ _
          _ ≤ _ := by linarith only [ht3, ht4]
      nlinarith [hfull, hb1, hb2, norm_nonneg q, hε₀_pos]
    · have hR1 : (1 : ℝ) ≤ R_dom + 1 := by linarith
      have h4 : 4 * ε₀ = ε / (2 * (R_dom + 1)) := by
        dsimp only [ε₀]; field_simp [show R_dom + 1 ≠ 0 by linarith]; ring
      rw [h4, div_lt_iff₀ (by positivity)]
      nlinarith
  exact ⟨hC0, hC1⟩

/-- **Single-End Radial Collar Transition (`exists_radial_collar_match_4d`)**:
Given `H : Euc4 → Euc4` `C^∞` on `ball 0 r_H` (`0 < r_H`) with `H 0 = 0`, `H₂(u, 0) = 0` on
`ball 0 r_H`, and `det2D(∂H₁/∂u 0) > 0`, `det2D(∂H₂/∂v 0) > 0`, produces `M > 0`, `C_bd > 0`,
`r_max > 0` such that for EVERY `r ∈ (0, r_max]` there exists `ρ_max ∈ (0, r]` such that for
EVERY `ρ ∈ (0, ρ_max]` there is a smooth map `Θ : Euc4 → Euc4` on
`U_col := {z | 1/2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5/4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3/2}`
satisfying:
1. `Θ (y, w) = (r * exp(-M) • y, ρ • w)` for `‖y‖ ≤ 59/64`,
2. `Θ (y, w) = H (r • y, ρ • w)` for `‖y‖ ≥ 63/64`,
3. `Bijective (fderiv ℝ Θ z)` and `InjOn Θ` on `K_col = {57/64 ≤ ‖y‖ ≤ 65/64 ∧ ‖w‖ ≤ 5/4}`,
4. On `{58/64 < ‖y‖ ≤ 65/64 ∧ ‖w‖ ≤ 5/4}`, `r * exp(-M) * (58/64) < ‖(Θ z).1‖` (disjoint from Piece 0!),
5. `‖(Θ z).1‖ ≤ C_bd * r` and `‖(Θ z).2‖ ≤ C_bd * ρ` on `K_col`! -/
theorem exists_radial_collar_match_4d {H : Euc4 → Euc4} {r_H : ℝ} (hrH : 0 < r_H)
    (hH_cd : ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc4) r_H)) (hH0 : H 0 = 0)
    (hH2_zero : ∀ u : Euc 2, ‖u‖ < r_H →
      (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).2 = 0)
    (hA_det : 0 < det2D (euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hC_det : 0 < det2D (euc4SndCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2))))))) :
    ∃ (M C_bd r_max : ℝ), 0 < M ∧ 0 < C_bd ∧ 0 < r_max ∧
      ∀ r : ℝ, 0 < r → r ≤ r_max →
        ∃ ρ_max : ℝ, 0 < ρ_max ∧ ρ_max ≤ r ∧
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_max →
            ∃ Θ : Euc4 → Euc4,
              let U_col : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
                ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
              let K_col : Set Euc4 := {z : Euc4 | 57 / 64 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
                ‖(euc4ToEuc2Prod z).1‖ ≤ 65 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 5 / 4}
              ContDiffOn ℝ ∞ Θ U_col ∧
              (∀ y w : Euc 2, 1 / 2 < ‖y‖ → ‖y‖ ≤ 59 / 64 → ‖w‖ < 3 / 2 →
                Θ (euc2ProdToEuc4 (y, w)) = euc2ProdToEuc4 ((r * Real.exp (-M)) • y, ρ • w)) ∧
              (∀ y w : Euc 2, 63 / 64 ≤ ‖y‖ → ‖y‖ < 5 / 4 → ‖w‖ < 3 / 2 →
                Θ (euc2ProdToEuc4 (y, w)) = H (euc2ProdToEuc4 (r • y, ρ • w))) ∧
              (∀ z ∈ K_col, Function.Bijective (fderiv ℝ Θ z)) ∧
              Set.InjOn Θ K_col ∧
              (∀ z ∈ K_col, 58 / 64 < ‖(euc4ToEuc2Prod z).1‖ →
                r * Real.exp (-M) * (58 / 64) < ‖(euc4ToEuc2Prod (Θ z)).1‖) ∧
              (∀ z ∈ K_col, ‖(euc4ToEuc2Prod (Θ z)).1‖ ≤ C_bd * r ∧
                ‖(euc4ToEuc2Prod (Θ z)).2‖ ≤ C_bd * ρ) := by
  let A : Euc 2 →L[ℝ] Euc 2 :=
    euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))
  let C : Euc 2 →L[ℝ] Euc 2 :=
    euc4SndCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))))
  let L : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((A.comp euc4FstCLM).prod (C.comp euc4SndCLM))
  obtain ⟨M, Φ, hM_pos, hΦ_cd, hΦ_lo, hΦ_hi, hΦ_bij, hΦ_inj, hΦ_sep58, hΦ_sep61⟩ :=
    exists_gl2PosRadial_embed A C hA_det hC_det
  let U_col : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
  let K_col : Set Euc4 := {z : Euc4 | 57 / 64 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 65 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 5 / 4}
  have hUcol_open : IsOpen U_col :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hKcol_cpt : IsCompact K_col := by
    have hcl : IsClosed K_col :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    have hbd : Bornology.IsBounded K_col :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
          hz.2.1, hz.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hKcol_sub : K_col ⊆ U_col := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hUcol_ne0 : U_col ⊆ {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := fun z hz =>
    norm_ne_zero_iff.mp (by linarith [hz.1])
  obtain ⟨ε_stab, δ_nbhd, hε_stab, hδ_nbhd, hK1_sub, hstab⟩ :=
    exists_c1_perturbation_injOn_bij hUcol_open hKcol_cpt hKcol_sub (hΦ_cd.mono hUcol_ne0)
      (fun z hz => hΦ_bij z (hUcol_ne0 (hKcol_sub hz)))
      (hΦ_inj.mono (hKcol_sub.trans hUcol_ne0))
  -- Bound `‖fderiv (fun z => radialCollarChi ‖fst z‖) z‖` on `K₁ := cthickening δ_nbhd K_col ⊆ U_col`:
  have hK1_cpt : IsCompact (Metric.cthickening δ_nbhd K_col) := tg_isCompact_cthickening hKcol_cpt δ_nbhd
  let χ4 : Euc4 → ℝ := fun z => radialCollarChi ‖euc4FstCLM z‖
  have hχ4_cd : ContDiffOn ℝ ∞ χ4 U_col := fun z hz =>
    (contDiff_radialCollarChi.contDiffAt.comp _
      ((contDiffAt_norm ℝ (hUcol_ne0 hz)).comp z euc4FstCLM.contDiff.contDiffAt)).contDiffWithinAt
  have hχ4_fd_cont : ContinuousOn (fderiv ℝ χ4) (Metric.cthickening δ_nbhd K_col) :=
    (hχ4_cd.continuousOn_fderiv_of_isOpen hUcol_open (by simp)).mono hK1_sub
  obtain ⟨Bχ, hBχ⟩ := hK1_cpt.exists_bound_of_continuousOn hχ4_fd_cont
  let Mχ : ℝ := max 1 Bχ
  have hMχ : 0 < Mχ := zero_lt_one.trans_le (le_max_left _ _)
  -- Bound `‖Φ₁ z‖` and `‖Φ₂ z‖` on `K_col`:
  obtain ⟨BΦ, hBΦ⟩ := hKcol_cpt.exists_bound_of_continuousOn
    ((hΦ_cd.continuousOn.mono (hKcol_sub.trans hUcol_ne0)))
  let C_bd : ℝ := max 1 BΦ + 1
  have hCbd_pos : 0 < C_bd := by positivity
  -- Choose `ε_H > 0` small enough for BOTH `C¹`-stability AND the `58/64` radial gap:
  let ε_H : ℝ := min (min (ε_stab / (4 * Mχ)) (Real.exp (-M) / 128)) (1 / 2)
  have hεH_pos : 0 < ε_H := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  -- `U_col ⊆ closedBall 0 3`:
  have hUcol_ball3 : U_col ⊆ Metric.closedBall (0 : Euc4) 3 := fun z hz => by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
      hz.2.1, hz.2.2]
  obtain ⟨r_max, hrmax_pos, hhad⟩ :=
    exists_hadamard_rescaled_c1_close hrH hH_cd hH0 hH2_zero (R_dom := 3) (by norm_num) hεH_pos
  refine ⟨M, C_bd, r_max, hM_pos, hCbd_pos, hrmax_pos, fun r hr0 hrle => ?_⟩
  obtain ⟨ρ_max, hρmax_pos, hρmax_le, hhad_ρ⟩ := hhad r hr0 hrle
  refine ⟨ρ_max, hρmax_pos, hρmax_le, fun ρ hρ0 hρle => ?_⟩
  obtain ⟨_, hHsc_cd, hHsc_close⟩ := hhad_ρ ρ hρ0 hρle
  let H_sc : Euc4 → Euc4 := fun z =>
    let z' := euc2ProdToEuc4 (r • euc4FstCLM z, ρ • euc4SndCLM z)
    euc2ProdToEuc4 (r⁻¹ • euc4FstCLM (H z'), ρ⁻¹ • euc4SndCLM (H z'))
  let Θ_sc : Euc4 → Euc4 := fun z => Φ z + χ4 z • (H_sc z - L z)
  let D_out : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((r • euc4FstCLM).prod (ρ • euc4SndCLM))
  let D_out_inv : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((r⁻¹ • euc4FstCLM).prod (ρ⁻¹ • euc4SndCLM))
  have hDout_left : ∀ x : Euc4, D_out_inv (D_out x) = x := fun x => by
    simp only [D_out_inv, D_out, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, tg_euc2ProdToEuc4CLM_apply, tg_euc4FstCLM_apply, tg_euc4SndCLM_apply,
      euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hr0.ne', inv_mul_cancel₀ hρ0.ne', one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod x
  have hDout_bij : Function.Bijective D_out := by
    have hinj : Function.Injective D_out := Function.LeftInverse.injective hDout_left
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let Θ : Euc4 → Euc4 := fun z => D_out (Θ_sc z)
  have hUcol_ball4 : U_col ⊆ Metric.ball (0 : Euc4) (3 + 1) :=
    fun z hz => Metric.closedBall_subset_ball (by norm_num) (hUcol_ball3 hz)
  have hΘsc_cd : ContDiffOn ℝ ∞ Θ_sc U_col :=
    (hΦ_cd.mono hUcol_ne0).add (hχ4_cd.smul ((hHsc_cd.mono hUcol_ball4).sub L.contDiff.contDiffOn))
  have hΘ_cd : ContDiffOn ℝ ∞ Θ U_col := D_out.contDiff.comp_contDiffOn hΘsc_cd
  -- Verify `Θ_sc` is `ε_stab`-close to `Φ` in `C¹` on `K₁`:
  have hΘsc_close : ∀ z ∈ Metric.cthickening δ_nbhd K_col,
      ‖Θ_sc z - Φ z‖ < ε_stab ∧ ‖fderiv ℝ Θ_sc z - fderiv ℝ Φ z‖ < ε_stab := fun z hz => by
    have hzU : z ∈ U_col := hK1_sub hz
    have hz3 : z ∈ Metric.closedBall (0 : Euc4) 3 := hUcol_ball3 hzU
    obtain ⟨h0, h1⟩ := hHsc_close z hz3
    have hχ_mem := radialCollarChi_mem_Icc ‖euc4FstCLM z‖
    have hεH_le : ε_H ≤ ε_stab / (4 * Mχ) := (min_le_left _ _).trans (min_le_left _ _)
    have hMχ_ge1 : (1 : ℝ) ≤ Mχ := le_max_left _ _
    constructor
    · have heq : Θ_sc z - Φ z = χ4 z • (H_sc z - L z) := by dsimp only [Θ_sc]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ_mem.1]
      have hle : χ4 z * ‖H_sc z - L z‖ ≤ 1 * ε_H :=
        mul_le_mul hχ_mem.2 h0.le (norm_nonneg _) zero_le_one
      have hlt : ε_H < ε_stab := by
        have h4 : ε_stab / (4 * Mχ) < ε_stab := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith
        exact hεH_le.trans_lt h4
      linarith
    · have hΦ_d := ((hΦ_cd.mono hUcol_ne0).contDiffAt (hUcol_open.mem_nhds hzU)).differentiableAt (by simp)
      have hχ_d := (hχ4_cd.contDiffAt (hUcol_open.mem_nhds hzU)).differentiableAt (by simp)
      have hE_d : DifferentiableAt ℝ (fun x => H_sc x - L x) z :=
        ((hHsc_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hUcol_ball4 hzU))).differentiableAt (by simp)).sub
          L.differentiableAt
      have hE_fd : fderiv ℝ (fun x => H_sc x - L x) z = fderiv ℝ H_sc z - L := by
        have h := ((hHsc_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hUcol_ball4 hzU))).differentiableAt (by simp)).hasFDerivAt.sub
          L.hasFDerivAt
        exact h.fderiv
      have hfd_Θ : HasFDerivAt Θ_sc
          (fderiv ℝ Φ z + ((fderiv ℝ χ4 z).smulRight (H_sc z - L z) + χ4 z • (fderiv ℝ H_sc z - L))) z := by
        have h := hΦ_d.hasFDerivAt.add (hχ_d.hasFDerivAt.smul hE_d.hasFDerivAt)
        rw [hE_fd] at h
        refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
        change fderiv ℝ Φ z v + (χ4 z • (fderiv ℝ H_sc z - L) v + (fderiv ℝ χ4 z v) • (H_sc z - L z)) =
          fderiv ℝ Φ z v + ((fderiv ℝ χ4 z v) • (H_sc z - L z) + χ4 z • (fderiv ℝ H_sc z - L) v)
        abel
      rw [hfd_Θ.fderiv, add_sub_cancel_left]
      have ht1 : ‖(fderiv ℝ χ4 z).smulRight (H_sc z - L z)‖ ≤ Mχ * ε_H := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul ((hBχ z hz).trans (le_max_right _ _)) h0.le (norm_nonneg _) hMχ.le
      have ht2 : ‖χ4 z • (fderiv ℝ H_sc z - L)‖ ≤ 1 * ε_H := by
        rw [norm_smul, Real.norm_of_nonneg hχ_mem.1]
        exact mul_le_mul hχ_mem.2 h1.le (norm_nonneg _) zero_le_one
      have hsum : Mχ * ε_H + 1 * ε_H ≤ 2 * Mχ * ε_H := by nlinarith
      have h2m : 2 * Mχ * ε_H ≤ ε_stab / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Mχ)).mp hεH_le
        linarith
      have htri := norm_add_le ((fderiv ℝ χ4 z).smulRight (H_sc z - L z)) (χ4 z • (fderiv ℝ H_sc z - L))
      linarith
  obtain ⟨hΘsc_inj, hΘsc_bij⟩ := hstab Θ_sc hΘsc_cd hΘsc_close
  refine ⟨Θ, hΘ_cd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Match `(r * exp(-M) • y, ρ • w)` on `‖y‖ ≤ 59/64`:
    intro y w hy1 hy59 hw
    have hχ0 : χ4 (euc2ProdToEuc4 (y, w)) = 0 :=
      radialCollarChi_eq_zero (by
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (y, w))).1‖ ≤ 61 / 64
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
    change D_out (Φ (euc2ProdToEuc4 (y, w)) + χ4 (euc2ProdToEuc4 (y, w)) • _) = _
    rw [hχ0, zero_smul, add_zero, hΦ_lo y w hy59]
    simp only [D_out, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, tg_euc2ProdToEuc4CLM_apply, tg_euc4FstCLM_apply, tg_euc4SndCLM_apply,
      euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
  · -- Match `H (r • y, ρ • w)` on `‖y‖ ≥ 63/64`:
    intro y w hy63 hy54 hw
    have hχ1 : χ4 (euc2ProdToEuc4 (y, w)) = 1 :=
      radialCollarChi_eq_one (by
        change 63 / 64 ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (y, w))).1‖
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hy63)
    have hΦL : Φ (euc2ProdToEuc4 (y, w)) = L (euc2ProdToEuc4 (y, w)) := by
      rw [hΦ_hi y w (by linarith)]
      simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        tg_euc2ProdToEuc4CLM_apply, tg_euc4FstCLM_apply, tg_euc4SndCLM_apply,
        euc4ToEuc2Prod_euc2ProdToEuc4]
    change D_out (Φ (euc2ProdToEuc4 (y, w)) + χ4 (euc2ProdToEuc4 (y, w)) • (H_sc (euc2ProdToEuc4 (y, w)) - L (euc2ProdToEuc4 (y, w)))) = _
    rw [hχ1, one_smul, hΦL, add_sub_cancel]
    dsimp only [H_sc, D_out]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, tg_euc2ProdToEuc4CLM_apply, tg_euc4FstCLM_apply, tg_euc4SndCLM_apply,
      euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hr0.ne',
      mul_inv_cancel₀ hρ0.ne', one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod _
  · -- Bijective `fderiv` on `K_col`:
    intro z hz
    have hΘsc_d := (hΘsc_cd.contDiffAt (hUcol_open.mem_nhds (hKcol_sub hz))).differentiableAt (by simp)
    have hfd : fderiv ℝ Θ z = D_out.comp (fderiv ℝ Θ_sc z) :=
      (D_out.hasFDerivAt.comp z hΘsc_d.hasFDerivAt).fderiv
    rw [hfd]; exact hDout_bij.comp (hΘsc_bij z hz)
  · -- Injectivity on `K_col`:
    intro z₁ hz₁ z₂ hz₂ hEq
    exact hΘsc_inj hz₁ hz₂ (hDout_bij.1 hEq)
  · -- Radial separation `r * exp(-M) * (58/64) < ‖(Θ z).1‖` on `‖y‖ > 58/64`:
    intro z hz h58
    have h1 : ‖(euc4ToEuc2Prod (Θ z)).1‖ = r * ‖(euc4ToEuc2Prod (Θ_sc z)).1‖ := by
      change ‖(euc4ToEuc2Prod (D_out (Θ_sc z))).1‖ = _
      simp only [D_out, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        smul_apply, tg_euc2ProdToEuc4CLM_apply, tg_euc4FstCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4,
        norm_smul, Real.norm_of_nonneg hr0.le]
    rw [h1, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hr0
    by_cases h61 : ‖(euc4ToEuc2Prod z).1‖ ≤ 61 / 64
    · have hχ0 : χ4 z = 0 := radialCollarChi_eq_zero h61
      have heq : Θ_sc z = Φ z := by dsimp only [Θ_sc]; rw [hχ0, zero_smul, add_zero]
      rw [heq, ← euc2ProdToEuc4_euc4ToEuc2Prod z]
      exact hΦ_sep58 _ _ h58
    · push Not at h61
      have hsep := hΦ_sep61 (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 h61.le
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hsep
      have h0 := (hHsc_close z (hUcol_ball3 (hKcol_sub hz))).1
      have hχ_mem := radialCollarChi_mem_Icc ‖euc4FstCLM z‖
      have hdiff : ‖(euc4ToEuc2Prod (Θ_sc z)).1 - (euc4ToEuc2Prod (Φ z)).1‖ < Real.exp (-M) / 128 := by
        have hsub : (euc4ToEuc2Prod (Θ_sc z)).1 - (euc4ToEuc2Prod (Φ z)).1 =
            euc4FstCLM (χ4 z • (H_sc z - L z)) := by
          change euc4FstCLM (Φ z + χ4 z • (H_sc z - L z)) - euc4FstCLM (Φ z) = _
          rw [map_add, add_sub_cancel_left]
        rw [hsub, map_smul, norm_smul, Real.norm_of_nonneg hχ_mem.1]
        have hfst_le : ‖euc4FstCLM (H_sc z - L z)‖ ≤ ‖H_sc z - L z‖ := by
          have hsq : ‖H_sc z - L z‖ ^ 2 = ‖euc4FstCLM (H_sc z - L z)‖ ^ 2 +
              ‖euc4SndCLM (H_sc z - L z)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
              Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
            simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
          nlinarith [norm_nonneg (H_sc z - L z), norm_nonneg (euc4FstCLM (H_sc z - L z)),
            sq_nonneg ‖euc4SndCLM (H_sc z - L z)‖]
        have hε_exp : ε_H ≤ Real.exp (-M) / 128 := (min_le_left _ _).trans (min_le_right _ _)
        calc χ4 z * ‖euc4FstCLM (H_sc z - L z)‖
            ≤ 1 * ‖H_sc z - L z‖ := mul_le_mul hχ_mem.2 hfst_le (norm_nonneg _) zero_le_one
          _ < ε_H := by linarith
          _ ≤ Real.exp (-M) / 128 := hε_exp
      have hrev := norm_sub_norm_le (euc4ToEuc2Prod (Φ z)).1 (euc4ToEuc2Prod (Θ_sc z)).1
      rw [norm_sub_rev] at hrev
      linarith [Real.exp_pos (-M)]
  · -- Coordinate bounds `‖(Θ z).1‖ ≤ C_bd * r` and `‖(Θ z).2‖ ≤ C_bd * ρ`:
    intro z hz
    have hΦ_bd : ‖Φ z‖ ≤ max 1 BΦ := (hBΦ z hz).trans (le_max_right _ _)
    have h0 := (hHsc_close z (hUcol_ball3 (hKcol_sub hz))).1
    have hχ_mem := radialCollarChi_mem_Icc ‖euc4FstCLM z‖
    have hΘsc_norm : ‖Θ_sc z‖ ≤ C_bd := by
      have htri := norm_add_le (Φ z) (χ4 z • (H_sc z - L z))
      have hterm : ‖χ4 z • (H_sc z - L z)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hχ_mem.1]
        have hle := (min_le_right _ _ : ε_H ≤ 1 / 2)
        have := mul_le_mul hχ_mem.2 h0.le (norm_nonneg _) zero_le_one
        linarith
      change ‖Φ z + χ4 z • (H_sc z - L z)‖ ≤ max 1 BΦ + 1
      linarith
    have hsplit : ‖(euc4ToEuc2Prod (Θ_sc z)).1‖ ≤ ‖Θ_sc z‖ ∧ ‖(euc4ToEuc2Prod (Θ_sc z)).2‖ ≤ ‖Θ_sc z‖ := by
      have hsq : ‖Θ_sc z‖ ^ 2 = ‖(euc4ToEuc2Prod (Θ_sc z)).1‖ ^ 2 + ‖(euc4ToEuc2Prod (Θ_sc z)).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
      exact ⟨by nlinarith [norm_nonneg (Θ_sc z), norm_nonneg (euc4ToEuc2Prod (Θ_sc z)).1,
          sq_nonneg ‖(euc4ToEuc2Prod (Θ_sc z)).2‖],
        by nlinarith [norm_nonneg (Θ_sc z), norm_nonneg (euc4ToEuc2Prod (Θ_sc z)).2,
          sq_nonneg ‖(euc4ToEuc2Prod (Θ_sc z)).1‖]⟩
    constructor
    · change ‖(euc4ToEuc2Prod (D_out (Θ_sc z))).1‖ ≤ C_bd * r
      simp only [D_out, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        smul_apply, tg_euc2ProdToEuc4CLM_apply, tg_euc4FstCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4,
        norm_smul, Real.norm_of_nonneg hr0.le]
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hsplit.1.trans hΘsc_norm) hr0.le
    · change ‖(euc4ToEuc2Prod (D_out (Θ_sc z))).2‖ ≤ C_bd * ρ
      simp only [D_out, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        smul_apply, tg_euc2ProdToEuc4CLM_apply, tg_euc4SndCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4,
        norm_smul, Real.norm_of_nonneg hρ0.le]
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hsplit.2.trans hΘsc_norm) hρ0.le

end RadialCollarMatch

/-! ## Section 3 — 4-Bit-Sign Matched `tubeNeck4D` Embedding `exists_matched_tubeNeck4D_euc` -/

section MatchedTubeNeck4D

/-- Self-inverse 4D coordinate swap `(y, x) ↦ (x, y)` as a `SmoothEucDiffeo 4`. -/
def tgSwap4D : SmoothEucDiffeo 4 :=
  let swapL : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4SndCLM.prod euc4FstCLM)
  have hinv : ∀ z : Euc4, swapL (swapL z) = z := fun z => by
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1))).2,
      (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1))).1) = z
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  { toEquiv :=
      { toFun := swapL
        invFun := swapL
        left_inv := hinv
        right_inv := hinv }
    contDiff_toFun := swapL.contDiff
    contDiff_invFun := swapL.contDiff }

lemma tgSwap4D_apply (y x : Euc 2) :
    tgSwap4D.toEquiv (euc2ProdToEuc4 (y, x)) = euc2ProdToEuc4 (x, y) := by
  change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (y, x))).2,
    (euc4ToEuc2Prod (euc2ProdToEuc4 (y, x))).1) = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma tgSwap4D_fst (z : Euc4) : euc4FstCLM (tgSwap4D.toEquiv z) = euc4SndCLM z := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1))).1 = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl

lemma tgSwap4D_snd (z : Euc4) : euc4SndCLM (tgSwap4D.toEquiv z) = euc4FstCLM z := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1))).2 = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl

lemma tgSwap4D_norm (z : Euc4) : ‖tgSwap4D.toEquiv z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_four]
  simp [tgSwap4D, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod,
    Real.norm_eq_abs, sq_abs]
  ring

lemma tgSwap4D_symm_eq (z : Euc4) : tgSwap4D.toEquiv.symm z = tgSwap4D.toEquiv z := rfl

lemma tgSwap4D_invol (z : Euc4) : tgSwap4D.toEquiv (tgSwap4D.toEquiv z) = z :=
  tgSwap4D.toEquiv.left_inv z

/-- **Compactly-Supported Vertical Shear (`exists_vertical_shear_straighten_core`)**:
Conjugates `exists_horizontal_shear_straighten_core` by `tgSwap4D` to build a global
`SmoothEucDiffeo 4` (`S₂`) supported in `ball 0 R` that:
1. Preserves `euc4FstCLM` identically (`euc4FstCLM (S₂ z) = euc4FstCLM z`, fixing `{y = 0}`),
2. Fixes all `z ∉ ball 0 R`,
3. Straightens `(u, φ u)` to `(u, 0)` for all `‖u‖ ≤ r_core`! -/
theorem exists_vertical_shear_straighten_core
    (φ : Euc 2 → Euc 2) {r_φ R : ℝ} (hrφ : 0 < r_φ) (hR : 0 < R)
    (hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball (0 : Euc 2) r_φ)) (hφ0 : φ 0 = 0) :
    ∃ (S₂ : SmoothEucDiffeo 4) (r_core : ℝ),
      0 < r_core ∧ r_core < min r_φ R ∧
      (∀ z : Euc4, euc4FstCLM (S₂.toEquiv z) = euc4FstCLM z) ∧
      (∀ z : Euc4, z ∉ Metric.ball (0 : Euc4) R → S₂.toEquiv z = z) ∧
      (∀ u : Euc 2, ‖u‖ ≤ r_core →
        S₂.toEquiv (euc2ProdToEuc4 (u, φ u)) = euc2ProdToEuc4 (u, 0)) := by
  obtain ⟨S₁, r_core, hr_pos, hr_lt, hS₁_snd, hS₁_out, hS₁_str⟩ :=
    exists_horizontal_shear_straighten_core φ hrφ hR hφ_cd hφ0
  let S₂ : SmoothEucDiffeo 4 := tgSwap4D.trans (S₁.trans tgSwap4D)
  refine ⟨S₂, r_core, hr_pos, hr_lt, fun z => ?_, fun z hz => ?_, fun u hu => ?_⟩
  · change euc4FstCLM (tgSwap4D.toEquiv (S₁.toEquiv (tgSwap4D.toEquiv z))) = _
    rw [tgSwap4D_fst, hS₁_snd, tgSwap4D_snd]
  · change tgSwap4D.toEquiv (S₁.toEquiv (tgSwap4D.toEquiv z)) = z
    have hnot : tgSwap4D.toEquiv z ∉ Metric.ball (0 : Euc4) R := by
      rw [mem_ball_zero_iff, tgSwap4D_norm]
      simpa [mem_ball_zero_iff] using hz
    rw [hS₁_out _ hnot, tgSwap4D_invol]
  · change tgSwap4D.toEquiv (S₁.toEquiv (tgSwap4D.toEquiv (euc2ProdToEuc4 (u, φ u)))) = _
    rw [tgSwap4D_apply, hS₁_str u hu, tgSwap4D_apply]

/-- **Local Vertical Straightening of a Transverse Germ (`exists_local_vertical_straighten_germ`)**:
Given `H : Euc4 → Euc4` `C^∞` on `ball 0 r_H` with `H 0 = 0`, `Bijective (fderiv ℝ H 0)`, and
transversality `Bijective (euc4FstCLM ∘ fderiv ℝ H 0 ∘ ι₁)`, constructs for ANY `R > 0` a global
`SmoothEucDiffeo 4` (`S`) supported in `ball 0 R` preserving `euc4FstCLM` identically such that
`H' := S.toEquiv ∘ H` satisfies `(H' (u, 0)).2 = 0` on `ball 0 r_H'` and has bijective diagonal
Jacobian blocks `A'` and `C'`! -/
theorem exists_local_vertical_straighten_germ
    {H : Euc4 → Euc4} {r_H R : ℝ} (hrH : 0 < r_H) (hR : 0 < R)
    (hH_cd : ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc4) r_H)) (hH0 : H 0 = 0)
    (hH_bij : Function.Bijective (fderiv ℝ H 0))
    (hA_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))) :
    ∃ (S : SmoothEucDiffeo 4) (r_H' : ℝ),
      0 < r_H' ∧ r_H' ≤ r_H ∧
      (∀ z : Euc4, euc4FstCLM (S.toEquiv z) = euc4FstCLM z) ∧
      (∀ z : Euc4, z ∉ Metric.ball (0 : Euc4) R → S.toEquiv z = z) ∧
      ContDiffOn ℝ ∞ (S.toEquiv ∘ H) (Metric.ball (0 : Euc4) r_H') ∧
      (S.toEquiv ∘ H) 0 = 0 ∧
      (∀ u : Euc 2, ‖u‖ < r_H' →
        (euc4ToEuc2Prod ((S.toEquiv ∘ H) (euc2ProdToEuc4 (u, 0)))).2 = 0) ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ (S.toEquiv ∘ H) 0).comp (euc2ProdToEuc4CLM.comp
        ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      Function.Bijective (euc4SndCLM.comp ((fderiv ℝ (S.toEquiv ∘ H) 0).comp (euc2ProdToEuc4CLM.comp
        ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))))) := by
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let ι₂ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
  have hι₁_apply (u : Euc 2) : ι₁ u = euc2ProdToEuc4 (u, 0) := rfl
  have hι₁_norm (u : Euc 2) : ‖ι₁ u‖ = ‖u‖ := by
    rw [hι₁_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  let f₁ : Euc 2 → Euc 2 := fun u => euc4FstCLM (H (ι₁ u))
  let f₂ : Euc 2 → Euc 2 := fun u => euc4SndCLM (H (ι₁ u))
  have hf₁_cd : ContDiffOn ℝ ∞ f₁ (Metric.ball (0 : Euc 2) r_H) :=
    euc4FstCLM.contDiff.comp_contDiffOn (hH_cd.comp ι₁.contDiff.contDiffOn
      fun u hu => by rw [mem_ball_zero_iff, hι₁_norm]; exact mem_ball_zero_iff.mp hu)
  have hf₂_cd : ContDiffOn ℝ ∞ f₂ (Metric.ball (0 : Euc 2) r_H) :=
    euc4SndCLM.contDiff.comp_contDiffOn (hH_cd.comp ι₁.contDiff.contDiffOn
      fun u hu => by rw [mem_ball_zero_iff, hι₁_norm]; exact mem_ball_zero_iff.mp hu)
  have hf₁0 : f₁ 0 = 0 := by dsimp only [f₁]; rw [map_zero, hH0, map_zero]
  have hf₂0 : f₂ 0 = 0 := by dsimp only [f₂]; rw [map_zero, hH0, map_zero]
  have hH_at0 : DifferentiableAt ℝ H 0 :=
    (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).differentiableAt (by simp)
  let A : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp ((fderiv ℝ H 0).comp ι₁)
  have hf₁_fd0 : HasFDerivAt f₁ A 0 := by
    have hh : HasFDerivAt H (fderiv ℝ H 0) (ι₁ 0) := by simpa only [map_zero] using hH_at0.hasFDerivAt
    have h := euc4FstCLM.hasFDerivAt.comp (0 : Euc 2) (hh.comp (0 : Euc 2) ι₁.hasFDerivAt)
    change HasFDerivAt (euc4FstCLM ∘ H ∘ ι₁) A 0
    exact h
  let eA : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hA_bij.1) (LinearMap.range_eq_top.mpr hA_bij.2)
  have hsf₁ : HasStrictFDerivAt f₁ (eA : Euc 2 →L[ℝ] Euc 2) 0 := by
    have h := (hf₁_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).hasStrictFDerivAt_fderiv (by simp)
    rw [hf₁_fd0.fderiv] at h; exact h
  let loc := hsf₁.toOpenPartialHomeomorph f₁
  have h0_src : (0 : Euc 2) ∈ loc.source := hsf₁.mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : Euc 2) ∈ loc.target := by
    have h := loc.map_source h0_src
    change f₁ 0 ∈ loc.target at h; rwa [hf₁0] at h
  have hloc_symm0 : loc.symm 0 = 0 := by
    have h := loc.left_inv h0_src
    change loc.symm (f₁ 0) = 0 at h; rwa [hf₁0] at h
  -- Open neighborhood of `0` where `det2D (fderiv ℝ f₁ u) ≠ 0`:
  have hdet_cont : ContinuousOn (fun u : Euc 2 => det2D (fderiv ℝ f₁ u)) (Metric.ball (0 : Euc 2) r_H) := by
    have hfd_cont : ContinuousOn (fderiv ℝ f₁) (Metric.ball (0 : Euc 2) r_H) :=
      hf₁_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
    have hdet_c : Continuous (fun T : Euc 2 →L[ℝ] Euc 2 => det2D T) := by
      unfold det2D
      have hc : ∀ (v : Euc 2) (i : Fin 2), Continuous (fun T : Euc 2 →L[ℝ] Euc 2 => T v i) := fun v i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ (Euc 2) v).continuous
      exact ((hc euc2E0 0).mul (hc euc2E1 1)).sub ((hc euc2E0 1).mul (hc euc2E1 0))
    exact hdet_c.comp_continuousOn hfd_cont
  have hdet0 : det2D (fderiv ℝ f₁ 0) ≠ 0 := by
    rw [hf₁_fd0.fderiv]; exact det2D_ne_zero_of_bijective hA_bij
  let U_reg : Set (Euc 2) := Metric.ball (0 : Euc 2) r_H ∩ {u | det2D (fderiv ℝ f₁ u) ≠ 0}
  have hUreg_open : IsOpen U_reg := hdet_cont.isOpen_inter_preimage Metric.isOpen_ball isOpen_ne
  let V_tgt : Set (Euc 2) := loc.target ∩ loc.symm ⁻¹' (loc.source ∩ U_reg)
  have hVtgt_open : IsOpen V_tgt :=
    loc.continuousOn_invFun.isOpen_inter_preimage loc.open_target (loc.open_source.inter hUreg_open)
  have h0_Vtgt : (0 : Euc 2) ∈ V_tgt := ⟨h0_tgt, by simp [hloc_symm0, h0_src, U_reg, hrH, hdet0]⟩
  obtain ⟨r_φ, hrφ, hball_Vtgt⟩ := Metric.isOpen_iff.mp hVtgt_open 0 h0_Vtgt
  -- `loc.symm` is `C^∞` on `ball 0 r_φ` (via `to_localInverse` at every point!):
  have hloc_symm_cd : ContDiffOn ℝ ∞ loc.symm (Metric.ball (0 : Euc 2) r_φ) := fun y hy => by
    have hyV : y ∈ V_tgt := hball_Vtgt hy
    set u := loc.symm y
    have hu_src : u ∈ loc.source := hyV.2.1
    have hu_ball : u ∈ Metric.ball (0 : Euc 2) r_H := hyV.2.2.1
    have hu_det : det2D (fderiv ℝ f₁ u) ≠ 0 := hyV.2.2.2
    have hu_bij : Function.Bijective (fderiv ℝ f₁ u) := by
      have hinj : Function.Injective (fderiv ℝ f₁ u) := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have hv' := euc2_decomp v
        have hlin : v 0 • fderiv ℝ f₁ u euc2E0 + v 1 • fderiv ℝ f₁ u euc2E1 = 0 := by
          rw [← map_smul, ← map_smul, ← map_add, ← hv']; exact hv
        have h0 : v 0 * fderiv ℝ f₁ u euc2E0 0 + v 1 * fderiv ℝ f₁ u euc2E1 0 = 0 := by
          simpa using congrArg (fun w : Euc 2 => w 0) hlin
        have h1 : v 0 * fderiv ℝ f₁ u euc2E0 1 + v 1 * fderiv ℝ f₁ u euc2E1 1 = 0 := by
          simpa using congrArg (fun w : Euc 2 => w 1) hlin
        have hv0 : v 0 = 0 := by
          have hmul : v 0 * det2D (fderiv ℝ f₁ u) = 0 := by
            unfold det2D; linear_combination fderiv ℝ f₁ u euc2E1 1 * h0 - fderiv ℝ f₁ u euc2E1 0 * h1
          exact (mul_eq_zero.mp hmul).resolve_right hu_det
        have hv1 : v 1 = 0 := by
          have hmul : v 1 * det2D (fderiv ℝ f₁ u) = 0 := by
            unfold det2D; linear_combination fderiv ℝ f₁ u euc2E0 0 * h1 - fderiv ℝ f₁ u euc2E0 1 * h0
          exact (mul_eq_zero.mp hmul).resolve_right hu_det
        ext i; fin_cases i <;> simp [hv0, hv1]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    let eU : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f₁ u)
      (LinearMap.ker_eq_bot.mpr hu_bij.1) (LinearMap.range_eq_top.mpr hu_bij.2)
    have hsfU : HasStrictFDerivAt f₁ (eU : Euc 2 →L[ℝ] Euc 2) u :=
      (hf₁_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu_ball)).hasStrictFDerivAt_fderiv (by simp)
    let locU := hsfU.toOpenPartialHomeomorph f₁
    have hcdU : ContDiffAt ℝ ∞ locU.symm (f₁ u) :=
      (hf₁_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu_ball)).to_localInverse hsfU.hasFDerivAt (by simp)
    have hfu_eq : f₁ u = y := loc.right_inv hyV.1
    rw [hfu_eq] at hcdU
    have hev : loc.symm =ᶠ[𝓝 y] locU.symm := by
      have hopen : IsOpen (loc.target ∩ locU.target ∩ loc.symm ⁻¹' locU.source) :=
        (loc.continuousOn_invFun.mono inter_subset_left).isOpen_inter_preimage
          (loc.open_target.inter locU.open_target) locU.open_source
      have hy_mem : y ∈ loc.target ∩ locU.target ∩ loc.symm ⁻¹' locU.source := by
        refine ⟨⟨hyV.1, ?_⟩, hsfU.mem_toOpenPartialHomeomorph_source⟩
        rw [← hfu_eq]; exact locU.map_source hsfU.mem_toOpenPartialHomeomorph_source
      filter_upwards [hopen.mem_nhds hy_mem] with w hw
      have h1 : f₁ (loc.symm w) = w := loc.right_inv hw.1.1
      have h2 := congrArg locU.symm h1
      change locU.symm (locU (loc.symm w)) = locU.symm w at h2
      rwa [locU.left_inv hw.2] at h2
    exact (hcdU.congr_of_eventuallyEq hev).contDiffWithinAt
  -- Define `φ := f₂ ∘ loc.symm` on `ball 0 r_φ` and apply vertical shear!
  let φ : Euc 2 → Euc 2 := fun y => f₂ (loc.symm y)
  have hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball (0 : Euc 2) r_φ) :=
    hf₂_cd.comp hloc_symm_cd fun y hy => (hball_Vtgt hy).2.2.1
  have hφ0 : φ 0 = 0 := by dsimp only [φ]; rw [hloc_symm0, hf₂0]
  obtain ⟨S, r_core, hr_core, hr_core_lt, hS_fst, hS_out, hS_str⟩ :=
    exists_vertical_shear_straighten_core φ hrφ hR hφ_cd hφ0
  -- Choose `r_H' ∈ (0, r_H]` such that `ball 0 r_H' ⊆ loc.source` and `f₁ '' ball 0 r_H' ⊆ ball 0 r_core`:
  let U_str : Set (Euc 2) := (Metric.ball (0 : Euc 2) r_H ∩ loc.source) ∩ f₁ ⁻¹' Metric.ball (0 : Euc 2) r_core
  have hUstr_open : IsOpen U_str :=
    (hf₁_cd.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (Metric.isOpen_ball.inter loc.open_source) Metric.isOpen_ball
  have h0_Ustr : (0 : Euc 2) ∈ U_str := ⟨⟨mem_ball_self hrH, h0_src⟩, by simp [hf₁0, hr_core]⟩
  obtain ⟨r_H', hrH'_pos, hball_Ustr⟩ := Metric.isOpen_iff.mp hUstr_open 0 h0_Ustr
  have hrH'_le : r_H' ≤ r_H := by
    by_contra hlt; push Not at hlt
    have hmem : r_H • euc2E0 ∈ Metric.ball (0 : Euc 2) r_H' := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hrH.le,
        show ‖euc2E0‖ = 1 by rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two]; simp [euc2E0], mul_one]
      exact hlt
    have hbad := (hball_Ustr hmem).1.1
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hrH.le,
      show ‖euc2E0‖ = 1 by rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]; simp [euc2E0], mul_one] at hbad
    linarith
  have hSH_cd : ContDiffOn ℝ ∞ (S.toEquiv ∘ H) (Metric.ball (0 : Euc4) r_H') :=
    S.contDiff_toFun.comp_contDiffOn (hH_cd.mono (Metric.ball_subset_ball hrH'_le))
  have hS0 : S.toEquiv 0 = 0 := by
    have h := hS_str 0 (by simp [hr_core.le])
    rwa [hφ0, tg_euc2ProdToEuc4_zero] at h
  have hSH0 : (S.toEquiv ∘ H) 0 = 0 := by simp [hH0, hS0]
  have hSH_flat : ∀ u : Euc 2, ‖u‖ < r_H' →
      (euc4ToEuc2Prod ((S.toEquiv ∘ H) (euc2ProdToEuc4 (u, 0)))).2 = 0 := fun u hu => by
    have huU := hball_Ustr (mem_ball_zero_iff.mpr hu)
    have hleft : loc.symm (f₁ u) = u := loc.left_inv huU.1.2
    have hφ_eq : φ (f₁ u) = f₂ u := by dsimp only [φ]; rw [hleft]
    have hH_eq : H (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (f₁ u, φ (f₁ u)) := by
      rw [hφ_eq]; exact (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
    change (euc4ToEuc2Prod (S.toEquiv (H (euc2ProdToEuc4 (u, 0))))).2 = 0
    rw [hH_eq, hS_str (f₁ u) (mem_ball_zero_iff.mp huU.2).le, euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Bijectivity of `fderiv ℝ (S ∘ H) 0`, `A' = A`, and `C'`!
  have hS_bij0 : Function.Bijective (fderiv ℝ S.toEquiv 0) := by
    have hfd : (fderiv ℝ S.toEquiv.symm 0).comp (fderiv ℝ S.toEquiv 0) = ContinuousLinearMap.id ℝ Euc4 := by
      have h1 := (S.contDiff_invFun.differentiable (by simp) (S.toEquiv 0)).hasFDerivAt.comp (0 : Euc4)
        (S.contDiff_toFun.differentiable (by simp) 0).hasFDerivAt
      rw [hS0] at h1
      have hid : S.toEquiv.symm ∘ S.toEquiv = id := funext S.toEquiv.left_inv
      rw [hid] at h1
      exact h1.unique (hasFDerivAt_id 0)
    have hinj : Function.Injective (fderiv ℝ S.toEquiv 0) := fun x y hxy => by
      have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
      have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
      calc x = fderiv ℝ S.toEquiv.symm 0 (fderiv ℝ S.toEquiv 0 x) := by simpa using hx.symm
        _ = fderiv ℝ S.toEquiv.symm 0 (fderiv ℝ S.toEquiv 0 y) := by rw [hxy]
        _ = y := by simpa using hy
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hSH_fd0 : fderiv ℝ (S.toEquiv ∘ H) 0 = (fderiv ℝ S.toEquiv 0).comp (fderiv ℝ H 0) := by
    have h := (S.contDiff_toFun.differentiable (by simp) (H 0)).hasFDerivAt.comp (0 : Euc4) hH_at0.hasFDerivAt
    rw [hH0] at h; exact h.fderiv
  have hSH_bij0 : Function.Bijective (fderiv ℝ (S.toEquiv ∘ H) 0) := by
    rw [hSH_fd0]; exact hS_bij0.comp hH_bij
  have hA'_eq : euc4FstCLM.comp ((fderiv ℝ (S.toEquiv ∘ H) 0).comp ι₁) = A := by
    have h1 : euc4FstCLM.comp (fderiv ℝ S.toEquiv 0) = euc4FstCLM := by
      have hc := euc4FstCLM.hasFDerivAt.comp (0 : Euc4) (S.contDiff_toFun.differentiable (by simp) 0).hasFDerivAt
      have heq : euc4FstCLM ∘ S.toEquiv = euc4FstCLM := funext hS_fst
      rw [heq] at hc; exact hc.unique euc4FstCLM.hasFDerivAt
    rw [hSH_fd0]; apply ContinuousLinearMap.ext; intro u; simp only [A, ContinuousLinearMap.comp_apply]
    exact congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L (fderiv ℝ H 0 (ι₁ u))) h1
  have hA'_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ (S.toEquiv ∘ H) 0).comp ι₁)) := by
    rw [hA'_eq]; exact hA_bij
  have hH'2_du0 : euc4SndCLM.comp ((fderiv ℝ (S.toEquiv ∘ H) 0).comp ι₁) = 0 := by
    have hSH_at0 : DifferentiableAt ℝ (S.toEquiv ∘ H) 0 :=
      (hSH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH'_pos))).differentiableAt (by simp)
    have hc : HasFDerivAt (fun u : Euc 2 => euc4SndCLM ((S.toEquiv ∘ H) (ι₁ u)))
        (euc4SndCLM.comp ((fderiv ℝ (S.toEquiv ∘ H) 0).comp ι₁)) 0 := by
      have hh : HasFDerivAt (S.toEquiv ∘ H) (fderiv ℝ (S.toEquiv ∘ H) 0) (ι₁ 0) := by
        simpa only [map_zero] using hSH_at0.hasFDerivAt
      have h := euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) (hh.comp (0 : Euc 2) ι₁.hasFDerivAt)
      change HasFDerivAt (euc4SndCLM ∘ (S.toEquiv ∘ H) ∘ ι₁) _ 0
      exact h
    have hev : (fun u : Euc 2 => euc4SndCLM ((S.toEquiv ∘ H) (ι₁ u))) =ᶠ[𝓝 (0 : Euc 2)] fun _ => (0 : Euc 2) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH'_pos))
        fun u hu => hSH_flat u (mem_ball_zero_iff.mp hu)
    exact hc.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : Euc 2) (0 : Euc 2)).congr_of_eventuallyEq hev)
  have hC'_bij : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ (S.toEquiv ∘ H) 0).comp ι₂)) := by
    have hinj : Function.Injective (euc4SndCLM.comp ((fderiv ℝ (S.toEquiv ∘ H) 0).comp ι₂)) := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      -- Pick `u` so `A' u + ∂H'₁/∂v 0 w = 0`, then `fderiv H' 0 (u, w) = (0, 0)`!
      obtain ⟨u, hu⟩ := hA'_bij.2 (-(euc4FstCLM (fderiv ℝ (S.toEquiv ∘ H) 0 (ι₂ w))))
      have hz0 : fderiv ℝ (S.toEquiv ∘ H) 0 (ι₁ u + ι₂ w) = 0 := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (fderiv ℝ (S.toEquiv ∘ H) 0 (ι₁ u + ι₂ w))]
        change euc2ProdToEuc4 (euc4FstCLM (fderiv ℝ (S.toEquiv ∘ H) 0 (ι₁ u + ι₂ w)),
          euc4SndCLM (fderiv ℝ (S.toEquiv ∘ H) 0 (ι₁ u + ι₂ w))) = 0
        have hf : euc4FstCLM (fderiv ℝ (S.toEquiv ∘ H) 0 (ι₁ u + ι₂ w)) = 0 := by
          rw [map_add, map_add]
          change (euc4FstCLM.comp ((fderiv ℝ (S.toEquiv ∘ H) 0).comp ι₁)) u +
            euc4FstCLM (fderiv ℝ (S.toEquiv ∘ H) 0 (ι₂ w)) = 0
          rw [hu, neg_add_cancel]
        have hs : euc4SndCLM (fderiv ℝ (S.toEquiv ∘ H) 0 (ι₁ u + ι₂ w)) = 0 := by
          rw [map_add, map_add]
          have h1 : euc4SndCLM (fderiv ℝ (S.toEquiv ∘ H) 0 (ι₁ u)) = 0 :=
            congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L u) hH'2_du0
          rw [h1, zero_add]; exact hw
        rw [hf, hs, tg_euc2ProdToEuc4_zero]
      have harg0 : ι₁ u + ι₂ w = 0 := hSH_bij0.1 (hz0.trans (map_zero _).symm)
      have hw0 := congrArg euc4SndCLM harg0
      rw [map_add, map_zero] at hw0
      have h1 : euc4SndCLM (ι₁ u) = 0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (ι₂ w) = w := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, w))).2 = w; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rwa [h1, h2, zero_add] at hw0
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  exact ⟨S, r_H', hrH'_pos, hrH'_le, hS_fst, hS_out, hSH_cd, hSH0, hSH_flat, hA'_bij, hC'_bij⟩

/-- First-coordinate 2D reflection `(v 0, v 1) ↦ (±v 0, v 1)`. -/
def tgReflX2D (b : Bool) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![if b then v 0 else -v 0, v 1]
      map_add' := fun x y => by ext i; fin_cases i <;> cases b <;> simp; ring
      map_smul' := fun c x => by ext i; fin_cases i <;> cases b <;> simp }

/-- Second-coordinate 2D reflection `(v 0, v 1) ↦ (v 0, ±v 1)`. -/
def tgReflY2D (b : Bool) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![v 0, if b then v 1 else -v 1]
      map_add' := fun x y => by ext i; fin_cases i <;> cases b <;> simp; ring
      map_smul' := fun c x => by ext i; fin_cases i <;> cases b <;> simp }

/-- 4D diagonal reflection `(y, x) ↦ (tgReflX2D b_y y, tgReflY2D b_perp x)` fixing `(0, (L, 0))`! -/
def tgRefl4D (b_y b_perp : Bool) : Euc4 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp (((tgReflX2D b_y).comp euc4FstCLM).prod ((tgReflY2D b_perp).comp euc4SndCLM))

lemma tgReflX2D_invol (b : Bool) (v : Euc 2) : tgReflX2D b (tgReflX2D b v) = v := by
  ext i; fin_cases i <;> cases b <;> simp [tgReflX2D]

lemma tgReflY2D_invol (b : Bool) (v : Euc 2) : tgReflY2D b (tgReflY2D b v) = v := by
  ext i; fin_cases i <;> cases b <;> simp [tgReflY2D]

lemma tgReflX2D_norm (b : Bool) (v : Euc 2) : ‖tgReflX2D b v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  cases b <;> simp [tgReflX2D, Real.norm_eq_abs, sq_abs]

lemma tgReflY2D_norm (b : Bool) (v : Euc 2) : ‖tgReflY2D b v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  cases b <;> simp [tgReflY2D, Real.norm_eq_abs, sq_abs]

lemma tgRefl4D_apply (b_y b_perp : Bool) (y x : Euc 2) :
    tgRefl4D b_y b_perp (euc2ProdToEuc4 (y, x)) = euc2ProdToEuc4 (tgReflX2D b_y y, tgReflY2D b_perp x) := by
  simp only [tgRefl4D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    tg_euc2ProdToEuc4CLM_apply, tg_euc4FstCLM_apply, tg_euc4SndCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]

lemma tgRefl4D_invol (b_y b_perp : Bool) (z : Euc4) :
    tgRefl4D b_y b_perp (tgRefl4D b_y b_perp z) = z := by
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, tgRefl4D_apply, tgRefl4D_apply,
    tgReflX2D_invol, tgReflY2D_invol]

lemma tgRefl4D_norm (b_y b_perp : Bool) (z : Euc4) : ‖tgRefl4D b_y b_perp z‖ = ‖z‖ := by
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, tgRefl4D_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
  cases b_y <;> cases b_perp <;> simp [tgReflX2D, tgReflY2D, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]

lemma tgRefl4D_fix_axis (b_y b_perp : Bool) (L : ℝ) :
    tgRefl4D b_y b_perp (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0])) =
      euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) := by
  rw [tgRefl4D_apply, map_zero]
  congr 1; refine Prod.ext rfl ?_
  ext i; fin_cases i <;> cases b_perp <;> simp [tgReflY2D]

lemma det2D_comp_tgReflX2D (M : Euc 2 →L[ℝ] Euc 2) (b : Bool) :
    det2D (M.comp (tgReflX2D b)) = if b then det2D M else -det2D M := by
  cases b
  · have h0 : tgReflX2D false euc2E0 = -euc2E0 := by ext i; fin_cases i <;> simp [tgReflX2D, euc2E0]
    have h1 : tgReflX2D false euc2E1 = euc2E1 := by ext i; fin_cases i <;> simp [tgReflX2D, euc2E1]
    unfold det2D; simp only [ContinuousLinearMap.comp_apply, h0, h1, map_neg, PiLp.neg_apply, Bool.false_eq_true, ↓reduceIte]; ring
  · have h0 : tgReflX2D true euc2E0 = euc2E0 := by ext i; fin_cases i <;> simp [tgReflX2D, euc2E0]
    have h1 : tgReflX2D true euc2E1 = euc2E1 := by ext i; fin_cases i <;> simp [tgReflX2D, euc2E1]
    unfold det2D; simp only [ContinuousLinearMap.comp_apply, h0, h1, ↓reduceIte]

lemma det2D_tgReflX2D_comp (M : Euc 2 →L[ℝ] Euc 2) (b : Bool) :
    det2D ((tgReflX2D b).comp M) = if b then det2D M else -det2D M := by
  cases b <;> (unfold det2D; simp [tgReflX2D]; try ring)

lemma det2D_comp_tgReflY2D (M : Euc 2 →L[ℝ] Euc 2) (b : Bool) :
    det2D (M.comp (tgReflY2D b)) = if b then det2D M else -det2D M := by
  cases b
  · have h0 : tgReflY2D false euc2E0 = euc2E0 := by ext i; fin_cases i <;> simp [tgReflY2D, euc2E0]
    have h1 : tgReflY2D false euc2E1 = -euc2E1 := by ext i; fin_cases i <;> simp [tgReflY2D, euc2E1]
    unfold det2D; simp only [ContinuousLinearMap.comp_apply, h0, h1, map_neg, PiLp.neg_apply, Bool.false_eq_true, ↓reduceIte]; ring
  · have h0 : tgReflY2D true euc2E0 = euc2E0 := by ext i; fin_cases i <;> simp [tgReflY2D, euc2E0]
    have h1 : tgReflY2D true euc2E1 = euc2E1 := by ext i; fin_cases i <;> simp [tgReflY2D, euc2E1]
    unfold det2D; simp only [ContinuousLinearMap.comp_apply, h0, h1, ↓reduceIte]

lemma det2D_tgReflY2D_comp (M : Euc 2 →L[ℝ] Euc 2) (b : Bool) :
    det2D ((tgReflY2D b).comp M) = if b then det2D M else -det2D M := by
  cases b <;> (unfold det2D; simp [tgReflY2D]; try ring)

/-- Exact flat outer collar of `tubeNeck4D 1 L wScale` for ALL `‖u‖ ≥ 7/8` (including `‖u‖ > 1`!). -/
lemma tubeNeck4D_outer_collar {L wScale ρ : ℝ} (hρ : (L / tubeHeight) * wScale = ρ)
    {u v : Euc 2} (hu : 7 / 8 ≤ ‖u‖) :
    tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, ρ • v) := by
  have ht : 2 * (1 - ‖u‖) ≤ 1 / 4 := by linarith
  have hu_pos : 0 < ‖u‖ := by linarith
  dsimp only [tubeNeck4D]
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, tubeAngle_eq_zero ht, Real.sin_zero, Real.cos_zero,
    tubeR0_eq_neg_of_le_quarter ht, tubeS0_eq_zero_of_le_quarter ht]
  apply congrArg euc2ProdToEuc4; apply Prod.ext
  · have hrad : (1 + 1 / 2 * (-(2 * (1 - ‖u‖)) + wScale * v 0 * 0)) * ‖u‖⁻¹ = 1 := by
      field_simp [hu_pos.ne']; ring
    rw [hrad, one_smul]
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul,
        zero_add, mul_one, ← hρ]; ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        PiLp.smul_apply, smul_eq_mul, ← hρ]

/-- Exact flat inner collar of `tubeNeck4D 1 L wScale` for ALL `0 < ‖u‖ ≤ 5/8` (including `‖u‖ < 1/2`!). -/
lemma tubeNeck4D_inner_collar {L wScale ρ : ℝ} (hρ : (L / tubeHeight) * wScale = ρ)
    {u v : Euc 2} (_hu0 : 0 < ‖u‖) (hu : ‖u‖ ≤ 5 / 8) :
    tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v)) =
      euc2ProdToEuc4 (((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u,
        WithLp.toLp 2 ![L, 0] + ρ • tgReflX2D false v) := by
  have ht : 3 / 4 ≤ 2 * (1 - ‖u‖) := by linarith
  dsimp only [tubeNeck4D]
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, tubeAngle_eq_pi ht, Real.sin_pi, Real.cos_pi,
    tubeR0_eq_sub_one_of_ge_three_quarters ht, tubeS0_eq_height_of_ge_three_quarters ht]
  apply congrArg euc2ProdToEuc4; apply Prod.ext
  · apply congrArg (fun a : ℝ => a • u)
    ring
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, tgReflX2D, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Bool.false_eq_true, ↓reduceIte]
      have hH : tubeHeight ≠ 0 := tubeHeight_pos.ne'
      rw [← hρ]; field_simp [hH]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, zero_add, tgReflX2D, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, ← hρ]

/-- On `[1/4, 3/4]`, `tubeR0 t ≤ -1/4`. -/
lemma tubeR0_le_neg_quarter {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 3 / 4) :
    tubeR0 t ≤ -(1 / 4 : ℝ) := by
  have hhalf : ∀ s : ℝ, 1 / 4 ≤ s → s ≤ 1 / 2 → tubeR0 s ≤ -(1 / 4 : ℝ) := fun s hs1 hs2 => by
    have hcos_nn : ∀ u ∈ Set.Icc (1 / 4 : ℝ) s, 0 ≤ Real.cos (tubeAngle u) := fun u hu => by
      have hu12 : u ≤ 1 / 2 := hu.2.trans hs2
      have hmid : tubeAngle (1 / 2) = Real.pi / 2 := by
        have := tubeAngle_symm (1 / 2); norm_num at this; linarith
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(tubeAngle_bounds u).1, Real.pi_pos],
        (tubeAngle_mono hu12).trans_eq hmid⟩
    have hsplit : ∫ u in (0 : ℝ)..s, Real.cos (tubeAngle u) =
        (∫ u in (0 : ℝ)..(1 / 4), Real.cos (tubeAngle u)) + ∫ u in (1 / 4 : ℝ)..s, Real.cos (tubeAngle u) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((Real.continuous_cos.comp contDiff_tubeAngle.continuous).intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 4))
        ((Real.continuous_cos.comp contDiff_tubeAngle.continuous).intervalIntegrable (μ := MeasureTheory.volume) (1 / 4) s)).symm
    have h14 : ∫ u in (0 : ℝ)..(1 / 4), Real.cos (tubeAngle u) = 1 / 4 := by
      have h := tubeR0_eq_neg_of_le_quarter (le_rfl : (1 / 4 : ℝ) ≤ 1 / 4)
      unfold tubeR0 at h; linarith
    have hnn : 0 ≤ ∫ u in (1 / 4 : ℝ)..s, Real.cos (tubeAngle u) :=
      intervalIntegral.integral_nonneg hs1 hcos_nn
    unfold tubeR0; rw [hsplit, h14]; linarith
  by_cases hs : t ≤ 1 / 2
  · exact hhalf t ht1 hs
  · rw [← tubeR0_symm t]; exact hhalf (1 - t) (by linarith) (by linarith)

/-- On the middle region `5/8 ≤ ‖u‖ ≤ 7/8` with `‖v‖ ≤ 5/4` and `0 < wScale ≤ 1/64`,
`tubeNeck4D 1 L wScale (u, v)` satisfies `0 < ‖y‖ < 57/64`! -/
lemma tubeNeck4D_mid_rad_bounds {L wScale : ℝ} (hw0 : 0 < wScale) (hw : wScale ≤ 1 / 64)
    {u v : Euc 2} (hu1 : 5 / 8 ≤ ‖u‖) (hu2 : ‖u‖ ≤ 7 / 8) (hv : ‖v‖ ≤ 5 / 4) :
    0 < ‖(euc4ToEuc2Prod (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v)))).1‖ ∧
    ‖(euc4ToEuc2Prod (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v)))).1‖ < 57 / 64 := by
  have ht1 : 1 / 4 ≤ 2 * (1 - ‖u‖) := by linarith
  have ht2 : 2 * (1 - ‖u‖) ≤ 3 / 4 := by linarith
  have hR0_lo : -(1 / 2 : ℝ) ≤ tubeR0 (2 * (1 - ‖u‖)) := (tubeR0_bounds (by linarith) (by linarith)).1
  have hR0_hi : tubeR0 (2 * (1 - ‖u‖)) ≤ -(1 / 4 : ℝ) := tubeR0_le_neg_quarter ht1 ht2
  have hv0 : |v 0| ≤ 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
  have hsin : |Real.sin (tubeAngle (2 * (1 - ‖u‖)))| ≤ 1 := Real.abs_sin_le_one _
  have hterm_abs : |wScale * v 0 * Real.sin (tubeAngle (2 * (1 - ‖u‖)))| ≤ 5 / 256 := by
    rw [abs_mul, abs_mul, abs_of_pos hw0]
    have h1 : wScale * |v 0| ≤ 5 / 256 := by nlinarith
    exact (mul_le_of_le_one_right (by positivity) hsin).trans h1
  set rad : ℝ := 1 + (1 / 2 : ℝ) * (tubeR0 (2 * (1 - ‖u‖)) +
    wScale * v 0 * Real.sin (tubeAngle (2 * (1 - ‖u‖))))
  have hrad_pos : 0 < rad := by dsimp only [rad]; linarith [(abs_le.mp hterm_abs).1]
  have hrad_lt : rad < 57 / 64 := by dsimp only [rad]; linarith [(abs_le.mp hterm_abs).2]
  have hu_pos : 0 < ‖u‖ := by linarith
  have hnorm : ‖(euc4ToEuc2Prod (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v)))).1‖ = rad := by
    dsimp only [tubeNeck4D]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hrad_pos.le (inv_nonneg.mpr hu_pos.le)),
      mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
  rw [hnorm]; exact ⟨hrad_pos, hrad_lt⟩

set_option maxHeartbeats 4000000 in
/-- **Main 4-Bit-Sign Matched `tubeNeck4D` Gluing Engine (`exists_matched_tubeNeck4D_euc`)**:
Given guide length `L > 0`, transverse start germ `H_start` (at `0`) and transverse end germ
`H_end` (at `(0, (L, 0))`, shifted to `0`), plus arbitrary thin-box & scale caps `R_cap, ε_cap,
r_start_max, r_end_max, ρ_max_in > 0`:
Chooses 4 orientation bits `(b_y, b_perp, b_q, sgnV1)`, positive scales `r_start, r_end, ρ, wScale`,
and a smooth globally injective chart `φ_euc : Euc4 → Euc4` on an open set `U_tube` such that:
1. `ContDiffOn ℝ ∞ φ_euc U_tube`, `∀ w ∈ U_tube, Bijective (fderiv ℝ φ_euc w)`, `Set.InjOn φ_euc U_tube`,
2. `tubeNeck4D 1 L wScale '' K_ann_wide ⊆ U_tube`, where
   `K_ann_wide = {z | 63/128 ≤ ‖z.1‖ ≤ 129/128 ∧ ‖z.2‖ ≤ 9/8}` (strictly containing `K_ann`!),
3. **Exact outer collar match**: for all `63/64 ≤ ‖u‖ ≤ 129/128` and `‖v‖ ≤ 9/8`,
   `φ_euc (tubeNeck4D 1 L wScale (u, v)) = H_start (r_start • u, ρ • v)`,
4. **Exact inner collar match**: for all `63/128 ≤ ‖u‖ ≤ 65/128` and `‖v‖ ≤ 9/8`,
   `φ_euc (tubeNeck4D 1 L wScale (u, v)) = (0, (L, 0)) + H_end (r_end • tgReflX2D b_q (((3/2 - ‖u‖) * ‖u‖⁻¹) • u), ρ • tgReflY2D sgnV1 (tgReflX2D false v))`,
5. **Guide-arc avoidance & thin-box containment**: for every `z ∈ K_ann_wide`, `p := φ_euc (tubeNeck4D 1 L wScale z)` satisfies
   `0 < ‖p.1‖ ≤ R_cap`, `p.2 0 ∈ Icc (-ε_cap) (L + ε_cap)`, and `|p.2 1| ≤ ε_cap`! -/
theorem exists_matched_tubeNeck4D_euc
    {L R_cap ε_cap r_H r_start_max r_end_max ρ_max_in : ℝ}
    (hL : 0 < L) (hRcap : 0 < R_cap) (hεcap : 0 < ε_cap) (hrH : 0 < r_H)
    (hrs_max : 0 < r_start_max) (hre_max : 0 < r_end_max) (hρ_max_in : 0 < ρ_max_in)
    {H_start H_end : Euc4 → Euc4}
    (hHs_cd : ContDiffOn ℝ ∞ H_start (Metric.ball (0 : Euc4) r_H)) (hHs0 : H_start 0 = 0)
    (hHs_bij : Function.Bijective (fderiv ℝ H_start 0))
    (hAs_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_start 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hHe_cd : ContDiffOn ℝ ∞ H_end (Metric.ball (0 : Euc4) r_H)) (hHe0 : H_end 0 = 0)
    (hHe_bij : Function.Bijective (fderiv ℝ H_end 0))
    (hAe_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_end 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))) :
    ∃ (_b_y _b_perp b_q sgnV1 : Bool) (r_start r_end ρ wScale : ℝ)
      (U_tube : Set Euc4) (φ_euc : Euc4 → Euc4),
      0 < r_start ∧ r_start ≤ r_start_max ∧
      0 < r_end ∧ r_end ≤ r_end_max ∧
      0 < ρ ∧ ρ ≤ ρ_max_in ∧
      0 < wScale ∧ wScale ≤ tubeMaxWidth ∧
      (L / tubeHeight) * wScale = ρ ∧
      IsOpen U_tube ∧
      ContDiffOn ℝ ∞ φ_euc U_tube ∧
      (∀ w ∈ U_tube, Function.Bijective (fderiv ℝ φ_euc w)) ∧
      Set.InjOn φ_euc U_tube ∧
      (∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 →
        tubeNeck4D 1 L wScale z ∈ U_tube) ∧
      (∀ u v : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ 129 / 128 → ‖v‖ ≤ 9 / 8 →
        φ_euc (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v))) =
          H_start (euc2ProdToEuc4 (r_start • u, ρ • v))) ∧
      (∀ u v : Euc 2, 63 / 128 ≤ ‖u‖ → ‖u‖ ≤ 65 / 128 → ‖v‖ ≤ 9 / 8 →
        φ_euc (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v))) =
          euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) +
            H_end (euc2ProdToEuc4 (r_end • tgReflX2D b_q (((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u),
              ρ • tgReflY2D sgnV1 (tgReflX2D false v)))) ∧
      (∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 →
        let p := φ_euc (tubeNeck4D 1 L wScale z)
        0 < ‖(euc4ToEuc2Prod p).1‖ ∧ ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
        (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
        |(euc4ToEuc2Prod p).2 1| ≤ ε_cap) := by
  let R_sh : ℝ := min (L / 4) (min (ε_cap / 2) (R_cap / 2))
  have hRsh : 0 < R_sh := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hRsh_L : R_sh ≤ L / 4 := min_le_left _ _
  have hRsh_ε : R_sh ≤ ε_cap / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hRsh_R : R_sh ≤ R_cap / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- Step 1: Vertically straighten both ends fixing `euc4FstCLM` inside disjoint balls of radius `R_sh`!
  obtain ⟨S_s, r_Hs, hrHs, _, hSs_fst, hSs_out, hHs'_cd, hHs'0, hHs'_flat, hAs'_bij, hCs'_bij⟩ :=
    exists_local_vertical_straighten_germ hrH hRsh hHs_cd hHs0 hHs_bij hAs_bij
  obtain ⟨S_e, r_He, hrHe, _, hSe_fst, hSe_out, hHe'_cd, hHe'0, hHe'_flat, hAe'_bij, hCe'_bij⟩ :=
    exists_local_vertical_straighten_germ hrH hRsh hHe_cd hHe0 hHe_bij hAe_bij
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let ι₂ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
  let As' : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp ((fderiv ℝ (S_s.toEquiv ∘ H_start) 0).comp ι₁)
  let Cs' : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((fderiv ℝ (S_s.toEquiv ∘ H_start) 0).comp ι₂)
  let Ae' : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp ((fderiv ℝ (S_e.toEquiv ∘ H_end) 0).comp ι₁)
  let Ce' : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((fderiv ℝ (S_e.toEquiv ∘ H_end) 0).comp ι₂)
  -- Step 2: Choose the 4 reflection bits `(b_y, b_perp, b_q, sgnV1)` forcing all 4 blocks into `GL⁺(2, ℝ)`!
  let b_y : Bool := decide (0 < det2D As')
  let b_perp : Bool := decide (0 < det2D Cs')
  let J : Euc4 →L[ℝ] Euc4 := tgRefl4D b_y b_perp
  let b_q : Bool := decide (0 < det2D ((tgReflX2D b_y).comp Ae'))
  let sgnV1 : Bool := decide (0 < det2D ((tgReflY2D b_perp).comp Ce'))
  let J_end : Euc4 →L[ℝ] Euc4 := tgRefl4D b_q sgnV1
  let Hs_J : Euc4 → Euc4 := fun z => J ((S_s.toEquiv ∘ H_start) z)
  let He_J : Euc4 → Euc4 := fun z => J ((S_e.toEquiv ∘ H_end) (J_end z))
  have hHsJ_cd : ContDiffOn ℝ ∞ Hs_J (Metric.ball (0 : Euc4) r_Hs) := J.contDiff.comp_contDiffOn hHs'_cd
  have hHsJ0 : Hs_J 0 = 0 := by dsimp only [Hs_J]; rw [hHs'0, map_zero]
  have hHsJ_flat : ∀ u : Euc 2, ‖u‖ < r_Hs → (euc4ToEuc2Prod (Hs_J (euc2ProdToEuc4 (u, 0)))).2 = 0 := fun u hu => by
    have h := hHs'_flat u hu
    change (euc4ToEuc2Prod (tgRefl4D b_y b_perp ((S_s.toEquiv ∘ H_start) (euc2ProdToEuc4 (u, 0))))).2 = 0
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod ((S_s.toEquiv ∘ H_start) (euc2ProdToEuc4 (u, 0))),
      tgRefl4D_apply, euc4ToEuc2Prod_euc2ProdToEuc4, h, map_zero]
  have hHeJ_cd : ContDiffOn ℝ ∞ He_J (Metric.ball (0 : Euc4) r_He) :=
    J.contDiff.comp_contDiffOn (hHe'_cd.comp J_end.contDiff.contDiffOn
      fun z hz => by rw [mem_ball_zero_iff, tgRefl4D_norm]; exact mem_ball_zero_iff.mp hz)
  have hHeJ0 : He_J 0 = 0 := by dsimp only [He_J]; rw [map_zero, hHe'0, map_zero]
  have hHeJ_flat : ∀ u : Euc 2, ‖u‖ < r_He → (euc4ToEuc2Prod (He_J (euc2ProdToEuc4 (u, 0)))).2 = 0 := fun u hu => by
    have hu' : ‖tgReflX2D b_q u‖ < r_He := by rwa [tgReflX2D_norm]
    have h := hHe'_flat (tgReflX2D b_q u) hu'
    change (euc4ToEuc2Prod (tgRefl4D b_y b_perp ((S_e.toEquiv ∘ H_end) (tgRefl4D b_q sgnV1 (euc2ProdToEuc4 (u, 0)))))).2 = 0
    rw [tgRefl4D_apply, map_zero,
      ← euc2ProdToEuc4_euc4ToEuc2Prod ((S_e.toEquiv ∘ H_end) (euc2ProdToEuc4 (tgReflX2D b_q u, 0))),
      tgRefl4D_apply, euc4ToEuc2Prod_euc2ProdToEuc4, h, map_zero]
  have hHsJ_fd0 : fderiv ℝ Hs_J 0 = J.comp (fderiv ℝ (S_s.toEquiv ∘ H_start) 0) :=
    (J.hasFDerivAt.comp (0 : Euc4)
      ((hHs'_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrHs))).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hHeJ_fd0 : fderiv ℝ He_J 0 = J.comp ((fderiv ℝ (S_e.toEquiv ∘ H_end) 0).comp J_end) := by
    have h1 := ((hHe'_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrHe))).differentiableAt (by simp)).hasFDerivAt
    have hh : HasFDerivAt (S_e.toEquiv ∘ H_end) (fderiv ℝ (S_e.toEquiv ∘ H_end) 0) (J_end 0) := by
      simpa only [map_zero] using h1
    have h2 := J.hasFDerivAt.comp (0 : Euc4) (hh.comp (0 : Euc4) J_end.hasFDerivAt)
    exact h2.fderiv
  have hJ_fst (z : Euc4) : euc4FstCLM (J z) = tgReflX2D b_y (euc4FstCLM z) := by
    change euc4FstCLM (tgRefl4D b_y b_perp z) = _
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, tgRefl4D_apply, tg_euc4FstCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    rfl
  have hJ_snd (z : Euc4) : euc4SndCLM (J z) = tgReflY2D b_perp (euc4SndCLM z) := by
    change euc4SndCLM (tgRefl4D b_y b_perp z) = _
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, tgRefl4D_apply, tg_euc4SndCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    rfl
  have hJe_i1 (u : Euc 2) : J_end (ι₁ u) = ι₁ (tgReflX2D b_q u) := by
    change tgRefl4D b_q sgnV1 (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (tgReflX2D b_q u, 0)
    rw [tgRefl4D_apply, map_zero]
  have hJe_i2 (w : Euc 2) : J_end (ι₂ w) = ι₂ (tgReflY2D sgnV1 w) := by
    change tgRefl4D b_q sgnV1 (euc2ProdToEuc4 (0, w)) = euc2ProdToEuc4 (0, tgReflY2D sgnV1 w)
    rw [tgRefl4D_apply, map_zero]
  have hdet_pos_of_decide : ∀ (x : ℝ), x ≠ 0 → 0 < (if decide (0 < x) then x else -x) := fun x hx => by
    by_cases h : 0 < x
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      linarith [lt_of_le_of_ne (not_lt.mp h) hx]
  have hAsJ_det : 0 < det2D (euc4FstCLM.comp ((fderiv ℝ Hs_J 0).comp ι₁)) := by
    have hEq : euc4FstCLM.comp ((fderiv ℝ Hs_J 0).comp ι₁) = (tgReflX2D b_y).comp As' := by
      ext u; simp only [hHsJ_fd0, As', ContinuousLinearMap.comp_apply, hJ_fst]
    rw [hEq, det2D_tgReflX2D_comp]
    exact hdet_pos_of_decide _ (det2D_ne_zero_of_bijective hAs'_bij)
  have hCsJ_det : 0 < det2D (euc4SndCLM.comp ((fderiv ℝ Hs_J 0).comp ι₂)) := by
    have hEq : euc4SndCLM.comp ((fderiv ℝ Hs_J 0).comp ι₂) = (tgReflY2D b_perp).comp Cs' := by
      ext u; simp only [hHsJ_fd0, Cs', ContinuousLinearMap.comp_apply, hJ_snd]
    rw [hEq, det2D_tgReflY2D_comp]
    exact hdet_pos_of_decide _ (det2D_ne_zero_of_bijective hCs'_bij)
  have hAeJ_det : 0 < det2D (euc4FstCLM.comp ((fderiv ℝ He_J 0).comp ι₁)) := by
    have hEq : euc4FstCLM.comp ((fderiv ℝ He_J 0).comp ι₁) = ((tgReflX2D b_y).comp Ae').comp (tgReflX2D b_q) := by
      ext u; simp only [hHeJ_fd0, Ae', ContinuousLinearMap.comp_apply, hJ_fst, hJe_i1]
    rw [hEq, det2D_comp_tgReflX2D]
    have hne : det2D ((tgReflX2D b_y).comp Ae') ≠ 0 := by
      rw [det2D_tgReflX2D_comp]; cases b_y <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_ne_zero] <;> exact det2D_ne_zero_of_bijective hAe'_bij
    exact hdet_pos_of_decide _ hne
  have hCeJ_det : 0 < det2D (euc4SndCLM.comp ((fderiv ℝ He_J 0).comp ι₂)) := by
    have hEq : euc4SndCLM.comp ((fderiv ℝ He_J 0).comp ι₂) = ((tgReflY2D b_perp).comp Ce').comp (tgReflY2D sgnV1) := by
      ext u; simp only [hHeJ_fd0, Ce', ContinuousLinearMap.comp_apply, hJ_snd, hJe_i2]
    rw [hEq, det2D_comp_tgReflY2D]
    have hne : det2D ((tgReflY2D b_perp).comp Ce') ≠ 0 := by
      rw [det2D_tgReflY2D_comp]; cases b_perp <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_ne_zero] <;> exact det2D_ne_zero_of_bijective hCe'_bij
    exact hdet_pos_of_decide _ hne
  -- Step 3: Apply `exists_radial_collar_match_4d` at both ends and match `R_tube`!
  obtain ⟨M_s, C_s, rs_lim, hMs, hCs, hrs_lim, hmatch_s⟩ :=
    exists_radial_collar_match_4d hrHs hHsJ_cd hHsJ0 hHsJ_flat hAsJ_det hCsJ_det
  obtain ⟨M_e, C_e, re_lim, hMe, hCe, hre_lim, hmatch_e⟩ :=
    exists_radial_collar_match_4d hrHe hHeJ_cd hHeJ0 hHeJ_flat hAeJ_det hCeJ_det
  -- Pick `r_start` small enough so BOTH `r_start` and `r_end := r_start * exp(M_e - M_s)` satisfy all bounds!
  let fac : ℝ := Real.exp (M_e - M_s)
  have hfac_pos : 0 < fac := Real.exp_pos _
  let r_start : ℝ := min (min (min r_start_max rs_lim) (min (R_sh / (4 * C_s)) R_cap))
    (min (min r_end_max re_lim) (R_sh / (4 * C_e)) / fac)
  have hrs_pos : 0 < r_start :=
    lt_min (lt_min (lt_min hrs_max hrs_lim) (lt_min (by positivity) hRcap))
      (div_pos (lt_min (lt_min hre_max hre_lim) (by positivity)) hfac_pos)
  have hrs_le_max : r_start ≤ r_start_max := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hrs_le_lim : r_start ≤ rs_lim := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hrs_le_Rcap : r_start ≤ R_cap := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hrs_Cs : C_s * r_start ≤ R_sh / 4 := by
    have h : r_start ≤ R_sh / (4 * C_s) := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C_s)).mp h
    linarith
  let R_tube : ℝ := r_start * Real.exp (-M_s)
  have hRtube_pos : 0 < R_tube := mul_pos hrs_pos (Real.exp_pos _)
  let r_end : ℝ := r_start * fac
  have hre_pos : 0 < r_end := mul_pos hrs_pos hfac_pos
  have hRtube_eq_end : r_end * Real.exp (-M_e) = R_tube := by
    dsimp only [r_end, fac, R_tube]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hre_le_all : r_end ≤ min (min r_end_max re_lim) (R_sh / (4 * C_e)) := by
    have h := min_le_right (min (min r_start_max rs_lim) (min (R_sh / (4 * C_s)) R_cap))
      (min (min r_end_max re_lim) (R_sh / (4 * C_e)) / fac)
    exact (le_div_iff₀ hfac_pos).mp h
  have hre_le_max : r_end ≤ r_end_max := (hre_le_all.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hre_le_lim : r_end ≤ re_lim := (hre_le_all.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hre_Ce : C_e * r_end ≤ R_sh / 4 := by
    have h := hre_le_all.trans (min_le_right _ _)
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C_e)).mp h
    linarith
  have hRtube_le_Rcap : R_tube ≤ R_cap := by
    have hexp : Real.exp (-M_s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc R_tube = r_start * Real.exp (-M_s) := rfl
      _ ≤ r_start * 1 := mul_le_mul_of_nonneg_left hexp hrs_pos.le
      _ = r_start := mul_one _
      _ ≤ R_cap := hrs_le_Rcap
  -- Obtain `ρ_s_lim`, `ρ_e_lim` and choose common `ρ` and `wScale`!
  obtain ⟨ρ_s_lim, hρs_pos, hρs_le, hmatch_s_ρ⟩ := hmatch_s r_start hrs_pos hrs_le_lim
  obtain ⟨ρ_e_lim, hρe_pos, hρe_le, hmatch_e_ρ⟩ := hmatch_e r_end hre_pos hre_le_lim
  let w_lim : ℝ := min tubeMaxWidth (1 / 64)
  have hwlim_pos : 0 < w_lim := lt_min tubeMaxWidth_pos (by norm_num)
  let ρ : ℝ := min (min (min ρ_max_in (min ρ_s_lim ρ_e_lim)) (min (R_sh / (4 * C_s)) (R_sh / (4 * C_e))))
    (min (min (L / 16) (ε_cap / 4)) ((L / tubeHeight) * w_lim))
  have hρ_pos : 0 < ρ :=
    lt_min (lt_min (lt_min hρ_max_in (lt_min hρs_pos hρe_pos)) (lt_min (by positivity) (by positivity)))
      (lt_min (lt_min (by positivity) (by positivity)) (mul_pos (div_pos hL tubeHeight_pos) hwlim_pos))
  have hρ_le_in : ρ ≤ ρ_max_in := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hρ_le_s : ρ ≤ ρ_s_lim := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ_le_e : ρ ≤ ρ_e_lim := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hρ_Cs : C_s * ρ ≤ R_sh / 4 := by
    have h : ρ ≤ R_sh / (4 * C_s) := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C_s)).mp h
    linarith
  have hρ_Ce : C_e * ρ ≤ R_sh / 4 := by
    have h : ρ ≤ R_sh / (4 * C_e) := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C_e)).mp h
    linarith
  have hρ_L16 : ρ ≤ L / 16 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ_ε4 : ρ ≤ ε_cap / 4 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  let wScale : ℝ := (tubeHeight / L) * ρ
  have hw0 : 0 < wScale := mul_pos (div_pos tubeHeight_pos hL) hρ_pos
  have hw_eq_ρ : (L / tubeHeight) * wScale = ρ := by
    dsimp only [wScale]; field_simp [hL.ne', tubeHeight_pos.ne']
  have hw_le_lim : wScale ≤ w_lim := by
    have h : ρ ≤ (L / tubeHeight) * w_lim := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : (tubeHeight / L) * ρ ≤ (tubeHeight / L) * ((L / tubeHeight) * w_lim) :=
      mul_le_mul_of_nonneg_left h (div_nonneg tubeHeight_pos.le hL.le)
    have h2 : (tubeHeight / L) * ((L / tubeHeight) * w_lim) = w_lim := by
      field_simp [hL.ne', tubeHeight_pos.ne']
    linarith
  have hw_le_max : wScale ≤ tubeMaxWidth := hw_le_lim.trans (min_le_left _ _)
  have hw_le_64 : wScale ≤ 1 / 64 := hw_le_lim.trans (min_le_right _ _)
  obtain ⟨Θ_s, hΘs_cd, hΘs_lo, hΘs_hi, hΘs_bij, hΘs_inj, hΘs_sep, hΘs_bd⟩ := hmatch_s_ρ ρ hρ_pos hρ_le_s
  obtain ⟨Θ_e, hΘe_cd, hΘe_lo, hΘe_hi, hΘe_bij, hΘe_inj, hΘe_sep, hΘe_bd⟩ := hmatch_e_ρ ρ hρ_pos hρ_le_e
  -- Step 4: Patch `φ_pre` cleanly on `U_tube = U₀ ∪ U₁ ∪ U₂`!
  let pL : Euc 2 := WithLp.toLp 2 ![L, 0]
  let axisL : Euc4 := euc2ProdToEuc4 (0, pL)
  let U₀ : Set Euc4 := {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 58 / 64}
  let U₁ : Set Euc4 := {w : Euc4 | 57 / 64 < ‖(euc4ToEuc2Prod w).1‖ ∧
    ‖(euc4ToEuc2Prod w).1‖ < 65 / 64 ∧ ‖(euc4ToEuc2Prod w).2‖ < (5 / 4) * ρ}
  let U₂ : Set Euc4 := {w : Euc4 | 57 / 64 < ‖(euc4ToEuc2Prod w).1‖ ∧
    ‖(euc4ToEuc2Prod w).1‖ < 65 / 64 ∧ ‖(euc4ToEuc2Prod w).2 - pL‖ < (5 / 4) * ρ}
  let U_tube : Set Euc4 := U₀ ∪ U₁ ∪ U₂
  have hU₀_open : IsOpen U₀ := isOpen_lt euc4FstCLM.continuous.norm continuous_const
  have hU₁_open : IsOpen U₁ :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hU₂_open : IsOpen U₂ :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt (euc4SndCLM.continuous.sub continuous_const).norm continuous_const))
  have hUtube_open : IsOpen U_tube := (hU₀_open.union hU₁_open).union hU₂_open
  let sc₁ : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ρ⁻¹ • euc4SndCLM))
  let sc₂ : Euc4 → Euc4 := fun w => sc₁ (w - axisL)
  have hsc₁_apply (w : Euc4) : sc₁ w = euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ρ⁻¹ • (euc4ToEuc2Prod w).2) := rfl
  have hsc₂_apply (w : Euc4) : sc₂ w = euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ρ⁻¹ • ((euc4ToEuc2Prod w).2 - pL)) := by
    dsimp only [sc₂, sc₁, axisL]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
      tg_euc2ProdToEuc4CLM_apply, map_sub, tg_euc4FstCLM_apply, tg_euc4SndCLM_apply,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [← tg_euc2ProdToEuc4CLM_apply, ← tg_euc2ProdToEuc4CLM_apply, ← map_sub, tg_euc2ProdToEuc4CLM_apply]
    simp [smul_sub]
  have hsc₁_bij : Function.Bijective sc₁ := by
    let inv₁ : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ρ • euc4SndCLM))
    have hL1 : ∀ w : Euc4, inv₁ (sc₁ w) = w := fun w => by
      dsimp only [inv₁, sc₁]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
        tg_euc2ProdToEuc4CLM_apply, tg_euc4FstCLM_apply, tg_euc4SndCLM_apply,
        euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod w
    have hR1 : ∀ w : Euc4, sc₁ (inv₁ w) = w := fun w => by
      dsimp only [inv₁, sc₁]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
        tg_euc2ProdToEuc4CLM_apply, tg_euc4FstCLM_apply, tg_euc4SndCLM_apply,
        euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod w
    exact ⟨Function.LeftInverse.injective hL1, Function.RightInverse.surjective hR1⟩
  let D₀ : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((R_tube • euc4FstCLM).prod euc4SndCLM)
  have hD₀_apply (w : Euc4) : D₀ w = euc2ProdToEuc4 (R_tube • (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2) := rfl
  have hD₀_bij : Function.Bijective D₀ := by
    let inv₀ : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((R_tube⁻¹ • euc4FstCLM).prod euc4SndCLM)
    have hL0 : ∀ w : Euc4, inv₀ (D₀ w) = w := fun w => by
      dsimp only [inv₀, D₀]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
        tg_euc2ProdToEuc4CLM_apply, tg_euc4FstCLM_apply, tg_euc4SndCLM_apply,
        euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hRtube_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod w
    have hR0 : ∀ w : Euc4, D₀ (inv₀ w) = w := fun w => by
      dsimp only [inv₀, D₀]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
        tg_euc2ProdToEuc4CLM_apply, tg_euc4FstCLM_apply, tg_euc4SndCLM_apply,
        euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hRtube_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod w
    exact ⟨Function.LeftInverse.injective hL0, Function.RightInverse.surjective hR0⟩
  let φ_pre : Euc4 → Euc4 := fun w =>
    if ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64 then D₀ w
    else if (euc4ToEuc2Prod w).2 0 < L / 2 then Θ_s (sc₁ w)
    else axisL + Θ_e (sc₂ w)
  have hU₁_sc : ∀ w ∈ U₁, sc₁ w ∈ {z : Euc4 | 57 / 64 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 65 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 5 / 4} := fun w hw => by
    rw [hsc₁_apply]
    simp only [Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨hw.1.le, hw.2.1.le, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), inv_mul_eq_div, div_le_iff₀ hρ_pos]
    exact hw.2.2.le
  have hU₂_sc : ∀ w ∈ U₂, sc₂ w ∈ {z : Euc4 | 57 / 64 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 65 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 5 / 4} := fun w hw => by
    rw [hsc₂_apply]
    simp only [Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨hw.1.le, hw.2.1.le, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), inv_mul_eq_div, div_le_iff₀ hρ_pos]
    exact hw.2.2.le
  have hU₁_x0 : ∀ w ∈ U₁, (euc4ToEuc2Prod w).2 0 < L / 2 := fun w hw => by
    have h0 : |(euc4ToEuc2Prod w).2 0| ≤ ‖(euc4ToEuc2Prod w).2‖ :=
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w).2 0
    linarith [(abs_le.mp h0).2, hw.2.2, hρ_L16]
  have hU₂_x0 : ∀ w ∈ U₂, L / 2 < (euc4ToEuc2Prod w).2 0 := fun w hw => by
    have h0 : |((euc4ToEuc2Prod w).2 - pL) 0| ≤ ‖(euc4ToEuc2Prod w).2 - pL‖ :=
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((euc4ToEuc2Prod w).2 - pL) 0
    have hsub : ((euc4ToEuc2Prod w).2 - pL) 0 = (euc4ToEuc2Prod w).2 0 - L := by simp [pL]
    rw [hsub] at h0
    linarith [(abs_le.mp h0).1, hw.2.2, hρ_L16]
  have hφpre_U0 : ∀ w ∈ U₀, φ_pre w = D₀ w := fun w hw => by
    dsimp only [φ_pre]; exact ite_eq_left (le_of_lt hw)
  have hφpre_U1 : ∀ w ∈ U₁, φ_pre w = Θ_s (sc₁ w) := fun w hw => by
    dsimp only [φ_pre]
    split_ifs with h58 hx0
    · rw [hsc₁_apply]
      have hw_norm : ‖ρ⁻¹ • (euc4ToEuc2Prod w).2‖ < 3 / 2 := by
        have h1 := (hU₁_sc w hw).2.2
        rw [hsc₁_apply, euc4ToEuc2Prod_euc2ProdToEuc4] at h1; linarith
      rw [hΘs_lo _ _ (by linarith [hw.1]) (by linarith) hw_norm, smul_smul,
        mul_inv_cancel₀ hρ_pos.ne', one_smul]; rfl
    · rfl
    · exact absurd (hU₁_x0 w hw) hx0
  have hφpre_U2 : ∀ w ∈ U₂, φ_pre w = axisL + Θ_e (sc₂ w) := fun w hw => by
    dsimp only [φ_pre]
    split_ifs with h58 hx0
    · rw [hsc₂_apply]
      have hw_norm : ‖ρ⁻¹ • ((euc4ToEuc2Prod w).2 - pL)‖ < 3 / 2 := by
        have h1 := (hU₂_sc w hw).2.2
        rw [hsc₂_apply, euc4ToEuc2Prod_euc2ProdToEuc4] at h1; linarith
      rw [hΘe_lo _ _ (by linarith [hw.1]) (by linarith) hw_norm, hRtube_eq_end, smul_smul,
        mul_inv_cancel₀ hρ_pos.ne', one_smul]
      dsimp only [D₀, axisL]
      rw [← tg_euc2ProdToEuc4CLM_apply, ← tg_euc2ProdToEuc4CLM_apply, ← map_add]
      change euc2ProdToEuc4 _ = euc2ProdToEuc4 (0 + R_tube • (euc4ToEuc2Prod w).1,
        pL + ((euc4ToEuc2Prod w).2 - pL))
      rw [zero_add, add_sub_cancel]
      rfl
    · exact absurd (hU₂_x0 w hw) (not_lt.mpr hx0.le)
    · rfl
  -- Smoothness & bijective `fderiv` of `φ_pre` on `U_tube`:
  have hφpre_cd : ContDiffOn ℝ ∞ φ_pre U_tube := fun w hw => by
    rcases hw with (h0 | h1) | h2
    · exact (D₀.contDiff.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU₀_open.mem_nhds h0) hφpre_U0)).contDiffWithinAt
    · have h1sc := hU₁_sc w h1
      have hUcol : sc₁ w ∈ {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
        ⟨by linarith [h1sc.1], by linarith [h1sc.2.1], by linarith [h1sc.2.2]⟩
      have hUcol_open : IsOpen {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
          ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
            (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
      have hcd_at : ContDiffAt ℝ ∞ (fun x => Θ_s (sc₁ x)) w :=
        (hΘs_cd.contDiffAt (hUcol_open.mem_nhds hUcol)).comp w sc₁.contDiff.contDiffAt
      exact (hcd_at.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU₁_open.mem_nhds h1) hφpre_U1)).contDiffWithinAt
    · have h2sc := hU₂_sc w h2
      have hUcol : sc₂ w ∈ {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
        ⟨by linarith [h2sc.1], by linarith [h2sc.2.1], by linarith [h2sc.2.2]⟩
      have hUcol_open : IsOpen {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
          ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
            (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
      have hsc2_cd : ContDiff ℝ ∞ sc₂ := sc₁.contDiff.comp (contDiff_id.sub contDiff_const)
      have hcd_at : ContDiffAt ℝ ∞ (fun x => axisL + Θ_e (sc₂ x)) w :=
        contDiffAt_const.add ((hΘe_cd.contDiffAt (hUcol_open.mem_nhds hUcol)).comp w hsc2_cd.contDiffAt)
      exact (hcd_at.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU₂_open.mem_nhds h2) hφpre_U2)).contDiffWithinAt
  have hφpre_bij : ∀ w ∈ U_tube, Function.Bijective (fderiv ℝ φ_pre w) := fun w hw => by
    rcases hw with (h0 | h1) | h2
    · have hev : φ_pre =ᶠ[𝓝 w] D₀ := Filter.eventually_of_mem (hU₀_open.mem_nhds h0) hφpre_U0
      rw [hev.fderiv_eq, D₀.fderiv]; exact hD₀_bij
    · have hev : φ_pre =ᶠ[𝓝 w] fun x => Θ_s (sc₁ x) := Filter.eventually_of_mem (hU₁_open.mem_nhds h1) hφpre_U1
      rw [hev.fderiv_eq]
      have h1sc := hU₁_sc w h1
      have hUcol_open : IsOpen {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
          ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
            (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
      have hΘd : DifferentiableAt ℝ Θ_s (sc₁ w) :=
        (hΘs_cd.contDiffAt (hUcol_open.mem_nhds ⟨by linarith [h1sc.1], by linarith [h1sc.2.1], by linarith [h1sc.2.2]⟩)).differentiableAt (by simp)
      have hfd := (hΘd.hasFDerivAt.comp w sc₁.hasFDerivAt).fderiv
      change Function.Bijective (fderiv ℝ (Θ_s ∘ sc₁) w)
      rw [hfd]; exact (hΘs_bij _ h1sc).comp hsc₁_bij
    · have hev : φ_pre =ᶠ[𝓝 w] fun x => axisL + Θ_e (sc₂ x) := Filter.eventually_of_mem (hU₂_open.mem_nhds h2) hφpre_U2
      rw [hev.fderiv_eq]
      have h2sc := hU₂_sc w h2
      have hUcol_open : IsOpen {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
          ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
            (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
      have hΘd : DifferentiableAt ℝ Θ_e (sc₂ w) :=
        (hΘe_cd.contDiffAt (hUcol_open.mem_nhds ⟨by linarith [h2sc.1], by linarith [h2sc.2.1], by linarith [h2sc.2.2]⟩)).differentiableAt (by simp)
      have hsc2_fd : HasFDerivAt sc₂ sc₁ w := by
        have hsub : HasFDerivAt (fun x : Euc4 => x - axisL) (ContinuousLinearMap.id ℝ Euc4) w :=
          (hasFDerivAt_id w).sub_const axisL
        change HasFDerivAt (sc₁ ∘ fun x : Euc4 => x - axisL) sc₁ w
        simpa only [ContinuousLinearMap.comp_id] using sc₁.hasFDerivAt.comp w hsub
      have hadd_fd : HasFDerivAt (fun x => axisL + Θ_e (sc₂ x)) ((fderiv ℝ Θ_e (sc₂ w)).comp sc₁) w := by
        have h1 := (hasFDerivAt_const (𝕜 := ℝ) axisL w).fun_add (hΘd.hasFDerivAt.comp w hsc2_fd)
        rwa [zero_add] at h1
      rw [hadd_fd.fderiv]; exact (hΘe_bij _ h2sc).comp hsc₁_bij
  -- Global injectivity of `φ_pre` on ALL of `U_tube`:
  have hφpre_inj : Set.InjOn φ_pre U_tube := by
    -- Helper: region classification of `w ∈ U_tube`:
    -- Region 0: `‖w.1‖ ≤ 58/64` (`‖(φ_pre w).1‖ ≤ R_tube * 58/64`)
    -- Region 1: `w ∈ U₁ ∧ 58/64 < ‖w.1‖` (`‖(φ_pre w).1‖ > R_tube * 58/64 ∧ (φ_pre w).2 0 < L/2`)
    -- Region 2: `w ∈ U₂ ∧ 58/64 < ‖w.1‖` (`‖(φ_pre w).1‖ > R_tube * 58/64 ∧ (φ_pre w).2 0 > L/2`)
    have hR0_bd : ∀ w : Euc4, ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64 →
        ‖(euc4ToEuc2Prod (φ_pre w)).1‖ ≤ R_tube * (58 / 64) := fun w hw => by
      have heq : φ_pre w = D₀ w := by dsimp only [φ_pre]; exact ite_eq_left hw
      rw [heq, hD₀_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hRtube_pos.le]
      exact mul_le_mul_of_nonneg_left hw hRtube_pos.le
    have hR1_bd : ∀ w ∈ U₁, 58 / 64 < ‖(euc4ToEuc2Prod w).1‖ →
        R_tube * (58 / 64) < ‖(euc4ToEuc2Prod (φ_pre w)).1‖ ∧ (euc4ToEuc2Prod (φ_pre w)).2 0 < L / 2 := fun w hw h58 => by
      rw [hφpre_U1 w hw]
      have hsc := hU₁_sc w hw
      have hsep := hΘs_sep (sc₁ w) hsc (by rw [hsc₁_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; exact h58)
      have hbd2 := (hΘs_bd (sc₁ w) hsc).2
      have h0 : |(euc4ToEuc2Prod (Θ_s (sc₁ w))).2 0| ≤ ‖(euc4ToEuc2Prod (Θ_s (sc₁ w))).2‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
      exact ⟨hsep, by linarith [(abs_le.mp h0).2, hbd2, hρ_Cs, hRsh_L]⟩
    have hR2_bd : ∀ w ∈ U₂, 58 / 64 < ‖(euc4ToEuc2Prod w).1‖ →
        R_tube * (58 / 64) < ‖(euc4ToEuc2Prod (φ_pre w)).1‖ ∧ L / 2 < (euc4ToEuc2Prod (φ_pre w)).2 0 := fun w hw h58 => by
      rw [hφpre_U2 w hw]
      have hsc := hU₂_sc w hw
      have hsep := hΘe_sep (sc₂ w) hsc (by rw [hsc₂_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; exact h58)
      rw [hRtube_eq_end] at hsep
      have hbd2 := (hΘe_bd (sc₂ w) hsc).2
      have hfst_eq : (euc4ToEuc2Prod (axisL + Θ_e (sc₂ w))).1 = (euc4ToEuc2Prod (Θ_e (sc₂ w))).1 := by
        change euc4FstCLM (axisL + Θ_e (sc₂ w)) = _
        rw [map_add]; simp [axisL, tg_euc4FstCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsnd_eq : (euc4ToEuc2Prod (axisL + Θ_e (sc₂ w))).2 = pL + (euc4ToEuc2Prod (Θ_e (sc₂ w))).2 := by
        change euc4SndCLM (axisL + Θ_e (sc₂ w)) = _
        rw [map_add]; simp [axisL, tg_euc4SndCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      have h0 : |(euc4ToEuc2Prod (Θ_e (sc₂ w))).2 0| ≤ ‖(euc4ToEuc2Prod (Θ_e (sc₂ w))).2‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
      rw [hfst_eq, hsnd_eq]
      refine ⟨hsep, ?_⟩
      simp only [PiLp.add_apply, pL, Matrix.cons_val_zero]
      linarith [(abs_le.mp h0).1, hbd2, hρ_Ce, hRsh_L]
    have hsplit_mem : ∀ w ∈ U_tube,
        ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64 ∨ (w ∈ U₁ ∧ 58 / 64 < ‖(euc4ToEuc2Prod w).1‖) ∨
        (w ∈ U₂ ∧ 58 / 64 < ‖(euc4ToEuc2Prod w).1‖) := fun w hw => by
      by_cases h58 : ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64
      · exact Or.inl h58
      · push Not at h58
        rcases hw with (h0 | h1) | h2
        · exact False.elim (not_lt_of_ge h58.le (show ‖(euc4ToEuc2Prod w).1‖ < 58 / 64 from h0))
        · exact Or.inr (Or.inl ⟨h1, h58⟩)
        · exact Or.inr (Or.inr ⟨h2, h58⟩)
    intro w₁ hw₁ w₂ hw₂ hEq
    rcases hsplit_mem w₁ hw₁ with h1_0 | ⟨h1_1, h1_58⟩ | ⟨h1_2, h1_58⟩ <;>
      rcases hsplit_mem w₂ hw₂ with h2_0 | ⟨h2_1, h2_58⟩ | ⟨h2_2, h2_58⟩
    · have e1 : φ_pre w₁ = D₀ w₁ := by dsimp only [φ_pre]; exact ite_eq_left h1_0
      have e2 : φ_pre w₂ = D₀ w₂ := by dsimp only [φ_pre]; exact ite_eq_left h2_0
      rw [e1, e2] at hEq; exact hD₀_bij.1 hEq
    · exfalso; have a := hR0_bd w₁ h1_0; have b := (hR1_bd w₂ h2_1 h2_58).1; rw [hEq] at a; linarith
    · exfalso; have a := hR0_bd w₁ h1_0; have b := (hR2_bd w₂ h2_2 h2_58).1; rw [hEq] at a; linarith
    · exfalso; have a := (hR1_bd w₁ h1_1 h1_58).1; have b := hR0_bd w₂ h2_0; rw [hEq] at a; linarith
    · rw [hφpre_U1 w₁ h1_1, hφpre_U1 w₂ h2_1] at hEq
      exact hsc₁_bij.1 (hΘs_inj (hU₁_sc w₁ h1_1) (hU₁_sc w₂ h2_1) hEq)
    · exfalso; have a := (hR1_bd w₁ h1_1 h1_58).2; have b := (hR2_bd w₂ h2_2 h2_58).2; rw [hEq] at a; linarith
    · exfalso; have a := (hR2_bd w₁ h1_2 h1_58).1; have b := hR0_bd w₂ h2_0; rw [hEq] at a; linarith
    · exfalso; have a := (hR2_bd w₁ h1_2 h1_58).2; have b := (hR1_bd w₂ h2_1 h2_58).2; rw [hEq] at a; linarith
    · rw [hφpre_U2 w₁ h1_2, hφpre_U2 w₂ h2_2] at hEq
      have hΘeq : Θ_e (sc₂ w₁) = Θ_e (sc₂ w₂) := add_left_cancel hEq
      have hsc_eq : sc₁ (w₁ - axisL) = sc₁ (w₂ - axisL) := hΘe_inj (hU₂_sc w₁ h1_2) (hU₂_sc w₂ h2_2) hΘeq
      exact sub_left_inj.mp (hsc₁_bij.1 hsc_eq)
  -- Step 5: Compose two-ball inverse shear `S_both.symm` and reflection `J`!
  let T_L : SmoothEucDiffeo 4 :=
    { toEquiv :=
        { toFun := fun z => z + axisL
          invFun := fun z => z - axisL
          left_inv := fun z => add_sub_cancel_right z axisL
          right_inv := fun z => sub_add_cancel z axisL }
      contDiff_toFun := contDiff_id.add contDiff_const
      contDiff_invFun := contDiff_id.sub contDiff_const }
  let S_eL : SmoothEucDiffeo 4 := T_L.symm.trans (S_e.trans T_L)
  let S_both : SmoothEucDiffeo 4 := S_s.trans S_eL
  have haxisL_norm : ‖axisL‖ = L := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hL.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [axisL, pL, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  have hSeL_out : ∀ z : Euc4, z ∉ Metric.ball axisL R_sh → S_eL.toEquiv z = z := fun z hz => by
    change S_e.toEquiv (z - axisL) + axisL = z
    have hnot : z - axisL ∉ Metric.ball (0 : Euc4) R_sh := by
      rw [mem_ball_zero_iff]; simpa [Metric.mem_ball, dist_eq_norm] using hz
    rw [hSe_out _ hnot, sub_add_cancel]
  have hSeL_fst : ∀ z : Euc4, euc4FstCLM (S_eL.toEquiv z) = euc4FstCLM z := fun z => by
    change euc4FstCLM (S_e.toEquiv (z - axisL) + axisL) = _
    rw [map_add, hSe_fst, map_sub, sub_add_cancel]
  have hSboth_fst : ∀ z : Euc4, euc4FstCLM (S_both.toEquiv z) = euc4FstCLM z := fun z => by
    change euc4FstCLM (S_eL.toEquiv (S_s.toEquiv z)) = _
    rw [hSeL_fst, hSs_fst]
  have hSboth_symm_fst : ∀ z : Euc4, euc4FstCLM (S_both.toEquiv.symm z) = euc4FstCLM z := fun z => by
    have h := hSboth_fst (S_both.toEquiv.symm z)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hSs_maps_ball0 : ∀ z : Euc4, z ∈ Metric.ball (0 : Euc4) R_sh → S_s.toEquiv z ∈ Metric.ball (0 : Euc4) R_sh := by
    intro z hz; by_contra hnot
    have h1 := hSs_out (S_s.toEquiv z) hnot
    have h2 : S_s.toEquiv z = z := S_s.toEquiv.injective h1
    exact hnot (h2.symm ▸ hz)
  have hSeL_maps_ballL : ∀ z : Euc4, z ∈ Metric.ball axisL R_sh → S_eL.toEquiv z ∈ Metric.ball axisL R_sh := by
    intro z hz; by_contra hnot
    have h1 := hSeL_out (S_eL.toEquiv z) hnot
    have h2 : S_eL.toEquiv z = z := S_eL.toEquiv.injective h1
    exact hnot (h2.symm ▸ hz)
  have hball_disj : ∀ z : Euc4, z ∈ Metric.ball (0 : Euc4) R_sh → z ∉ Metric.ball axisL R_sh := fun z hz hL' => by
    rw [mem_ball_zero_iff] at hz
    rw [Metric.mem_ball, dist_eq_norm] at hL'
    have htri := norm_add_le (axisL - z) z
    rw [sub_add_cancel, haxisL_norm, norm_sub_rev] at htri
    linarith [hRsh_L]
  have hSboth_symm_ball0 : ∀ w : Euc4, w ∈ Metric.ball (0 : Euc4) R_sh →
      S_both.toEquiv.symm w = S_s.toEquiv.symm w ∧ S_both.toEquiv.symm w ∈ Metric.ball (0 : Euc4) R_sh := fun w hw => by
    have hmem : S_s.toEquiv.symm w ∈ Metric.ball (0 : Euc4) R_sh := by
      by_contra hnot
      have h1 := hSs_out (S_s.toEquiv.symm w) hnot
      rw [Equiv.apply_symm_apply] at h1
      exact hnot (h1 ▸ hw)
    have happly : S_both.toEquiv (S_s.toEquiv.symm w) = w := by
      change S_eL.toEquiv (S_s.toEquiv (S_s.toEquiv.symm w)) = w
      rw [Equiv.apply_symm_apply, hSeL_out w (hball_disj w hw)]
    have heq : S_both.toEquiv.symm w = S_s.toEquiv.symm w :=
      S_both.toEquiv.injective (by rw [Equiv.apply_symm_apply, happly])
    exact ⟨heq, heq ▸ hmem⟩
  have hSboth_symm_ballL : ∀ w : Euc4, w ∈ Metric.ball axisL R_sh →
      S_both.toEquiv.symm w = S_eL.toEquiv.symm w ∧ S_both.toEquiv.symm w ∈ Metric.ball axisL R_sh := fun w hw => by
    have hmem : S_eL.toEquiv.symm w ∈ Metric.ball axisL R_sh := by
      by_contra hnot
      have h1 := hSeL_out (S_eL.toEquiv.symm w) hnot
      rw [Equiv.apply_symm_apply] at h1
      exact hnot (h1 ▸ hw)
    have hnot0 : S_eL.toEquiv.symm w ∉ Metric.ball (0 : Euc4) R_sh := fun h0 =>
      hball_disj _ h0 hmem
    have happly : S_both.toEquiv (S_eL.toEquiv.symm w) = w := by
      change S_eL.toEquiv (S_s.toEquiv (S_eL.toEquiv.symm w)) = w
      rw [hSs_out _ hnot0, Equiv.apply_symm_apply]
    have heq : S_both.toEquiv.symm w = S_eL.toEquiv.symm w :=
      S_both.toEquiv.injective (by rw [Equiv.apply_symm_apply, happly])
    exact ⟨heq, heq ▸ hmem⟩
  have hSboth_symm_out : ∀ w : Euc4, w ∉ Metric.ball (0 : Euc4) R_sh →
      w ∉ Metric.ball axisL R_sh → S_both.toEquiv.symm w = w := fun w h0 hL' => by
    have happly : S_both.toEquiv w = w := by
      change S_eL.toEquiv (S_s.toEquiv w) = w
      rw [hSs_out w h0, hSeL_out w hL']
    exact S_both.toEquiv.injective (by rw [Equiv.apply_symm_apply, happly])
  let φ_euc : Euc4 → Euc4 := fun w => S_both.toEquiv.symm (J (φ_pre w))
  have hJ_bij : Function.Bijective J :=
    ⟨Function.LeftInverse.injective (tgRefl4D_invol b_y b_perp),
     Function.RightInverse.surjective (tgRefl4D_invol b_y b_perp)⟩
  have hSboth_symm_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ S_both.toEquiv.symm z) := fun z => by
    have hfd : (fderiv ℝ S_both.toEquiv (S_both.toEquiv.symm z)).comp (fderiv ℝ S_both.toEquiv.symm z) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have h1 := (S_both.contDiff_toFun.differentiable (by simp) _).hasFDerivAt.comp z
        (S_both.contDiff_invFun.differentiable (by simp) z).hasFDerivAt
      have hid : S_both.toEquiv ∘ S_both.toEquiv.symm = id := funext S_both.toEquiv.right_inv
      rw [hid] at h1; exact h1.unique (hasFDerivAt_id z)
    have hinj : Function.Injective (fderiv ℝ S_both.toEquiv.symm z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
      calc a = fderiv ℝ S_both.toEquiv (S_both.toEquiv.symm z) (fderiv ℝ S_both.toEquiv.symm z a) := by simpa using ha.symm
        _ = fderiv ℝ S_both.toEquiv (S_both.toEquiv.symm z) (fderiv ℝ S_both.toEquiv.symm z b) := by rw [hab]
        _ = b := by simpa using hb
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hφeuc_cd : ContDiffOn ℝ ∞ φ_euc U_tube :=
    S_both.contDiff_invFun.comp_contDiffOn (J.contDiff.comp_contDiffOn hφpre_cd)
  have hφeuc_bij : ∀ w ∈ U_tube, Function.Bijective (fderiv ℝ φ_euc w) := fun w hw => by
    have h1 := (S_both.contDiff_invFun.differentiable (by simp) (J (φ_pre w))).hasFDerivAt
    have h2 := J.hasFDerivAt.comp w ((hφpre_cd.contDiffAt (hUtube_open.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
    have hfd := (h1.comp w h2).fderiv
    change Function.Bijective (fderiv ℝ (S_both.toEquiv.symm ∘ (J ∘ φ_pre)) w)
    rw [hfd]
    exact (hSboth_symm_bij _).comp (hJ_bij.comp (hφpre_bij w hw))
  have hφeuc_inj : Set.InjOn φ_euc U_tube := fun w₁ hw₁ w₂ hw₂ hEq =>
    hφpre_inj hw₁ hw₂ (hJ_bij.1 (S_both.toEquiv.symm.injective hEq))
  -- Helper: `‖(u, v)‖ ≤ ‖u‖ + ‖v‖`
  have hnorm_prod : ∀ a b : Euc 2, ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := fun a b => by
    have hsq : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]
  -- Helper: `tubeNeck4D 1 L wScale '' K_ann_wide ⊆ U_tube`!
  have hTube_in : ∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 → tubeNeck4D 1 L wScale z ∈ U_tube := fun z hlo hhi hv => by
    set u := (euc4ToEuc2Prod z).1; set v := (euc4ToEuc2Prod z).2
    have hz_eq : z = euc2ProdToEuc4 (u, v) := (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    rw [hz_eq]
    by_cases hhi78 : 7 / 8 ≤ ‖u‖
    · rw [tubeNeck4D_outer_collar hw_eq_ρ hhi78]
      by_cases h575 : ‖u‖ < 58 / 64
      · exact Or.inl (Or.inl (by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, ρ • v))).1‖ < 58 / 64; rwa [euc4ToEuc2Prod_euc2ProdToEuc4]))
      · push Not at h575
        refine Or.inl (Or.inr ?_)
        change 57 / 64 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, ρ • v))).1‖ ∧
          ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, ρ • v))).1‖ < 65 / 64 ∧
          ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, ρ • v))).2‖ < (5 / 4) * ρ
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρ_pos.le]
        exact ⟨by linarith, by linarith, by nlinarith⟩
    · push Not at hhi78
      by_cases hlo58 : ‖u‖ ≤ 5 / 8
      · rw [tubeNeck4D_inner_collar hw_eq_ρ (by linarith) hlo58]
        have hu_pos : 0 < ‖u‖ := by linarith
        have hrad_eq : ‖((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u‖ = 3 / 2 - ‖u‖ := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hu_pos.le)),
            mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
        by_cases h575 : 3 / 2 - ‖u‖ < 58 / 64
        · exact Or.inl (Or.inl (by
            change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ < 58 / 64
            rwa [euc4ToEuc2Prod_euc2ProdToEuc4, hrad_eq]))
        · push Not at h575
          refine Or.inr ?_
          change 57 / 64 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ∧
            ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ < 65 / 64 ∧
            ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 - pL‖ < (5 / 4) * ρ
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, hrad_eq]
          have hsub : pL + ρ • tgReflX2D false v - pL = ρ • tgReflX2D false v := add_sub_cancel_left _ _
          change 57 / 64 < 3 / 2 - ‖u‖ ∧ 3 / 2 - ‖u‖ < 65 / 64 ∧ ‖pL + ρ • tgReflX2D false v - pL‖ < (5 / 4) * ρ
          rw [hsub, norm_smul, Real.norm_of_nonneg hρ_pos.le, tgReflX2D_norm]
          exact ⟨by linarith, by linarith, by nlinarith⟩
      · push Not at hlo58
        have hmid := tubeNeck4D_mid_rad_bounds (L := L) (u := u) (v := v) hw0 hw_le_64 hlo58.le hhi78.le (by linarith only [hv])
        exact Or.inl (Or.inl (show tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v)) ∈ U₀ from by
          change ‖(euc4ToEuc2Prod (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u,v)))).1‖ < 58 / 64
          linarith only [hmid.2]))
  -- Exact outer collar match (`63/64 ≤ ‖u‖ ≤ 129/128`, `‖v‖ ≤ 9/8`):
  have hOuter_match : ∀ u v : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ 129 / 128 → ‖v‖ ≤ 9 / 8 →
      φ_euc (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v))) =
        H_start (euc2ProdToEuc4 (r_start • u, ρ • v)) := fun u v hu1 hu2 hv => by
    rw [tubeNeck4D_outer_collar hw_eq_ρ (by linarith)]
    have hwU₁ : euc2ProdToEuc4 (u, ρ • v) ∈ U₁ := by
      change 57 / 64 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, ρ • v))).1‖ ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, ρ • v))).1‖ < 65 / 64 ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, ρ • v))).2‖ < (5 / 4) * ρ
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρ_pos.le]
      exact ⟨by linarith, by linarith, by nlinarith⟩
    dsimp only [φ_euc]
    rw [hφpre_U1 _ hwU₁]
    have hsc_eq : sc₁ (euc2ProdToEuc4 (u, ρ • v)) = euc2ProdToEuc4 (u, v) := by
      rw [hsc₁_apply, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
    have hΘ_bd := hΘs_bd _ (hU₁_sc _ hwU₁)
    have hΘ_ball : J (Θ_s (sc₁ (euc2ProdToEuc4 (u, ρ • v)))) ∈ Metric.ball (0 : Euc4) R_sh := by
      rw [mem_ball_zero_iff, tgRefl4D_norm, ← euc2ProdToEuc4_euc4ToEuc2Prod (Θ_s _)]
      have h1 := hnorm_prod (euc4ToEuc2Prod (Θ_s (sc₁ (euc2ProdToEuc4 (u, ρ • v))))).1
        (euc4ToEuc2Prod (Θ_s (sc₁ (euc2ProdToEuc4 (u, ρ • v))))).2
      linarith [hΘ_bd.1, hΘ_bd.2, hrs_Cs, hρ_Cs, hRsh]
    rw [(hSboth_symm_ball0 _ hΘ_ball).1, hsc_eq,
      hΘs_hi u v hu1 (by linarith) (by linarith)]
    dsimp only [Hs_J, Function.comp_apply]
    rw [tgRefl4D_invol, Equiv.symm_apply_apply]
  -- Exact inner collar match (`63/128 ≤ ‖u‖ ≤ 65/128`, `‖v‖ ≤ 9/8`):
  have hInner_match : ∀ u v : Euc 2, 63 / 128 ≤ ‖u‖ → ‖u‖ ≤ 65 / 128 → ‖v‖ ≤ 9 / 8 →
      φ_euc (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v))) =
        axisL + H_end (euc2ProdToEuc4 (r_end • tgReflX2D b_q (((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u),
          ρ • tgReflY2D sgnV1 (tgReflX2D false v))) := fun u v hu1 hu2 hv => by
    have hu_pos : 0 < ‖u‖ := by linarith
    set u' : Euc 2 := ((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u
    set v' : Euc 2 := tgReflX2D false v
    have hu'_norm : ‖u'‖ = 3 / 2 - ‖u‖ := by
      dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hu_pos.le)),
        mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
    have hv'_norm : ‖v'‖ = ‖v‖ := tgReflX2D_norm false v
    rw [tubeNeck4D_inner_collar hw_eq_ρ hu_pos (by linarith)]
    have hwU₂ : euc2ProdToEuc4 (u', pL + ρ • v') ∈ U₂ := by
      change 57 / 64 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u', pL + ρ • v'))).1‖ ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u', pL + ρ • v'))).1‖ < 65 / 64 ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u', pL + ρ • v'))).2 - pL‖ < (5 / 4) * ρ
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, hu'_norm]
      rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, hv'_norm]
      exact ⟨by linarith, by linarith, by nlinarith⟩
    dsimp only [φ_euc]
    rw [hφpre_U2 _ hwU₂]
    have hsc_eq : sc₂ (euc2ProdToEuc4 (u', pL + ρ • v')) = euc2ProdToEuc4 (u', v') := by
      rw [hsc₂_apply, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hρ_pos.ne', one_smul]
    have hΘ_bd := hΘe_bd _ (hU₂_sc _ hwU₂)
    have hJ_sum : J (axisL + Θ_e (sc₂ (euc2ProdToEuc4 (u', pL + ρ • v')))) =
        axisL + J (Θ_e (sc₂ (euc2ProdToEuc4 (u', pL + ρ • v')))) := by
      rw [map_add, tgRefl4D_fix_axis]
    have hΘ_ball : J (axisL + Θ_e (sc₂ (euc2ProdToEuc4 (u', pL + ρ • v')))) ∈ Metric.ball axisL R_sh := by
      rw [hJ_sum, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, tgRefl4D_norm,
        ← euc2ProdToEuc4_euc4ToEuc2Prod (Θ_e _)]
      have h1 := hnorm_prod (euc4ToEuc2Prod (Θ_e (sc₂ (euc2ProdToEuc4 (u', pL + ρ • v'))))).1
        (euc4ToEuc2Prod (Θ_e (sc₂ (euc2ProdToEuc4 (u', pL + ρ • v'))))).2
      linarith [hΘ_bd.1, hΘ_bd.2, hre_Ce, hρ_Ce, hRsh]
    rw [(hSboth_symm_ballL _ hΘ_ball).1, hJ_sum, hsc_eq,
      hΘe_hi u' v' (by linarith [hu'_norm]) (by linarith [hu'_norm]) (by linarith [hv'_norm])]
    dsimp only [He_J, J_end, Function.comp_apply]
    rw [tgRefl4D_invol, tgRefl4D_apply]
    simp only [map_smul]
    change S_e.toEquiv.symm ((axisL + S_e.toEquiv (H_end (euc2ProdToEuc4 (r_end • tgReflX2D b_q u', ρ • tgReflY2D sgnV1 v')))) - axisL) + axisL = _
    rw [add_sub_cancel_left, Equiv.symm_apply_apply, add_comm]
  -- Guide-arc avoidance & thin-box containment for ALL `z ∈ K_ann_wide`!
  have hBox_bounds : ∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 →
      let p := φ_euc (tubeNeck4D 1 L wScale z)
      0 < ‖(euc4ToEuc2Prod p).1‖ ∧ ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧ |(euc4ToEuc2Prod p).2 1| ≤ ε_cap := fun z hlo hhi hv => by
    set w := tubeNeck4D 1 L wScale z
    set u := (euc4ToEuc2Prod z).1; set v := (euc4ToEuc2Prod z).2
    have hw_U : w ∈ U_tube := hTube_in z hlo hhi hv
    have hp_fst_norm : ‖(euc4ToEuc2Prod (φ_euc w)).1‖ = ‖(euc4ToEuc2Prod (φ_pre w)).1‖ := by
      dsimp only [φ_euc]
      change ‖euc4FstCLM (S_both.toEquiv.symm (J (φ_pre w)))‖ = _
      rw [hSboth_symm_fst, hJ_fst, tgReflX2D_norm]; rfl
    -- Step A: `w` itself has `0 < ‖w.1‖`, `w.2 0 ∈ [-2ρ, L + 2ρ]`, `|w.2 1| ≤ 2ρ`:
    have hw_rad_pos : 0 < ‖(euc4ToEuc2Prod w).1‖ := by
      have hz_eq : z = euc2ProdToEuc4 (u, v) := (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
      change 0 < ‖(euc4ToEuc2Prod (tubeNeck4D 1 L wScale z)).1‖
      rw [hz_eq]
      by_cases hhi78 : 7 / 8 ≤ ‖u‖
      · rw [tubeNeck4D_outer_collar hw_eq_ρ hhi78, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
      · push Not at hhi78
        by_cases hlo58 : ‖u‖ ≤ 5 / 8
        · have hu_pos : 0 < ‖u‖ := by linarith
          rw [tubeNeck4D_inner_collar hw_eq_ρ hu_pos hlo58, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
            Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hu_pos.le)),
            mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]; linarith
        · push Not at hlo58
          exact (tubeNeck4D_mid_rad_bounds hw0 hw_le_64 hlo58.le hhi78.le (by linarith)).1
    have hw_snd_bd : (euc4ToEuc2Prod w).2 0 ∈ Set.Icc (-2 * ρ) (L + 2 * ρ) ∧ |(euc4ToEuc2Prod w).2 1| ≤ 2 * ρ := by
      have hz_eq : z = euc2ProdToEuc4 (u, v) := (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
      change (euc4ToEuc2Prod (tubeNeck4D 1 L wScale z)).2 0 ∈ Set.Icc (-2 * ρ) (L + 2 * ρ) ∧
        |(euc4ToEuc2Prod (tubeNeck4D 1 L wScale z)).2 1| ≤ 2 * ρ
      rw [hz_eq]
      have hv0 : |v 0| ≤ 9 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
      have hv1 : |v 1| ≤ 9 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
      by_cases hhi78 : 7 / 8 ≤ ‖u‖
      · rw [tubeNeck4D_outer_collar hw_eq_ρ hhi78, euc4ToEuc2Prod_euc2ProdToEuc4]
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ_pos]
        exact ⟨⟨by nlinarith [(abs_le.mp hv0).1], by nlinarith [(abs_le.mp hv0).2]⟩, by nlinarith⟩
      · push Not at hhi78
        by_cases hlo58 : ‖u‖ ≤ 5 / 8
        · rw [tubeNeck4D_inner_collar hw_eq_ρ (by linarith) hlo58, euc4ToEuc2Prod_euc2ProdToEuc4]
          have hv'0 : (tgReflX2D false v) 0 = -v 0 := by simp [tgReflX2D]
          have hv'1 : (tgReflX2D false v) 1 = v 1 := by simp [tgReflX2D]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, zero_add, hv'0, hv'1, abs_mul, abs_of_pos hρ_pos]
          exact ⟨⟨by nlinarith [(abs_le.mp hv0).2], by nlinarith [(abs_le.mp hv0).1]⟩, by nlinarith⟩
        · push Not at hlo58
          dsimp only [tubeNeck4D]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          have ht0 : 0 ≤ 2 * (1 - ‖u‖) := by linarith
          have ht1 : 2 * (1 - ‖u‖) ≤ 1 := by linarith
          have hS0 := tubeS0_bounds ht0 ht1
          have hcos : |Real.cos (tubeAngle (2 * (1 - ‖u‖)))| ≤ 1 := Real.abs_cos_le_one _
          have hterm : |(L / tubeHeight) * (wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖))))| ≤ (9 / 8) * ρ := by
            have heq : (L / tubeHeight) * (wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) =
                ρ * (v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) := by rw [← hw_eq_ρ]; ring
            rw [heq, abs_mul, abs_mul, abs_of_pos hρ_pos]
            have h1 : |v 0| * |Real.cos (tubeAngle (2 * (1 - ‖u‖)))| ≤ 9 / 8 :=
              (mul_le_of_le_one_right (abs_nonneg _) hcos).trans hv0
            nlinarith
          have hS_scale_lo : 0 ≤ (L / tubeHeight) * tubeS0 (2 * (1 - ‖u‖)) :=
            mul_nonneg (div_nonneg hL.le tubeHeight_pos.le) hS0.1
          have hS_scale_hi : (L / tubeHeight) * tubeS0 (2 * (1 - ‖u‖)) ≤ L := by
            have h1 := mul_le_mul_of_nonneg_left hS0.2 (div_nonneg hL.le tubeHeight_pos.le)
            rwa [div_mul_cancel₀ L tubeHeight_pos.ne'] at h1
          have hs0_eq : (L / tubeHeight) * (tubeS0 (2 * (1 - ‖u‖)) + wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) =
              (L / tubeHeight) * tubeS0 (2 * (1 - ‖u‖)) + (L / tubeHeight) * (wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) := by ring
          constructor
          · change (L / tubeHeight) * (tubeS0 (2 * (1 - ‖u‖)) + wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) ∈ Set.Icc (-2 * ρ) (L + 2 * ρ)
            rw [hs0_eq]; exact ⟨by linarith [(abs_le.mp hterm).1], by linarith [(abs_le.mp hterm).2]⟩
          · change |(L / tubeHeight) * wScale * v 1| ≤ 2 * ρ
            rw [hw_eq_ρ, abs_mul, abs_of_pos hρ_pos]; nlinarith
    -- Step B: Split by which piece of `U_tube` contains `w`!
    by_cases h58 : ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64
    · have hpre : φ_pre w = D₀ w := by dsimp only [φ_pre]; exact ite_eq_left h58
      have hfst_pos : 0 < ‖(euc4ToEuc2Prod (φ_pre w)).1‖ := by
        rw [hpre, hD₀_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hRtube_pos.le]
        exact mul_pos hRtube_pos hw_rad_pos
      have hfst_le : ‖(euc4ToEuc2Prod (φ_pre w)).1‖ ≤ R_cap := by
        rw [hpre, hD₀_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hRtube_pos.le]
        have h1 : R_tube * ‖(euc4ToEuc2Prod w).1‖ ≤ R_tube * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hRtube_pos.le
        linarith
      refine ⟨hp_fst_norm.symm ▸ hfst_pos, hp_fst_norm.symm ▸ hfst_le, ?_⟩
      -- Case split on whether `J (φ_pre w)` lies in `ball 0 R_sh`, `ball axisL R_sh`, or outside both!
      by_cases hb0 : J (φ_pre w) ∈ Metric.ball (0 : Euc4) R_sh
      · have hmem := (hSboth_symm_ball0 _ hb0).2
        rw [mem_ball_zero_iff] at hmem
        have h2 : |((euc4ToEuc2Prod (φ_euc w)).2 0)| ≤ ‖φ_euc w‖ ∧ |((euc4ToEuc2Prod (φ_euc w)).2 1)| ≤ ‖φ_euc w‖ :=
          ⟨(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (φ_euc w) 2),
           (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (φ_euc w) 3)⟩
        exact ⟨⟨by linarith [(abs_le.mp h2.1).1, hmem, hRsh_ε], by linarith [(abs_le.mp h2.1).2, hmem, hRsh_ε, hL]⟩,
          by linarith [h2.2, hmem, hRsh_ε]⟩
      · by_cases hbL : J (φ_pre w) ∈ Metric.ball axisL R_sh
        · have hmem := (hSboth_symm_ballL _ hbL).2
          rw [Metric.mem_ball, dist_eq_norm] at hmem
          have h2 : |(φ_euc w - axisL) 2| ≤ ‖φ_euc w - axisL‖ ∧ |(φ_euc w - axisL) 3| ≤ ‖φ_euc w - axisL‖ :=
            ⟨Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 2, Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 3⟩
          have hc2 : (φ_euc w - axisL) 2 = (euc4ToEuc2Prod (φ_euc w)).2 0 - L := by
            simp [axisL, pL, euc2ProdToEuc4, euc4ToEuc2Prod]
          have hc3 : (φ_euc w - axisL) 3 = (euc4ToEuc2Prod (φ_euc w)).2 1 := by
            simp [axisL, pL, euc2ProdToEuc4, euc4ToEuc2Prod]
          rw [hc2] at h2; rw [hc3] at h2
          exact ⟨⟨by linarith [(abs_le.mp h2.1).1, hmem, hRsh_ε, hL], by linarith [(abs_le.mp h2.1).2, hmem, hRsh_ε]⟩,
            by linarith [h2.2, hmem, hRsh_ε]⟩
        · have hout : φ_euc w = J (φ_pre w) := hSboth_symm_out _ hb0 hbL
          rw [hout, hpre, hD₀_apply, tgRefl4D_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
          have h0 : (tgReflY2D b_perp (euc4ToEuc2Prod w).2) 0 = (euc4ToEuc2Prod w).2 0 := by
            cases b_perp <;> simp [tgReflY2D]
          have h1 : |(tgReflY2D b_perp (euc4ToEuc2Prod w).2) 1| = |(euc4ToEuc2Prod w).2 1| := by
            cases b_perp <;> simp [tgReflY2D]
          rw [h0, h1]
          exact ⟨⟨by linarith [hw_snd_bd.1.1, hρ_ε4], by linarith [hw_snd_bd.1.2, hρ_ε4]⟩,
            by linarith [hw_snd_bd.2, hρ_ε4]⟩
    · push Not at h58
      rcases hw_U with (h0 | h1) | h2
      · exact False.elim (not_lt_of_ge h58.le (show ‖(euc4ToEuc2Prod w).1‖ < 58 / 64 from h0))
      · -- `w ∈ U₁` (`J (φ_pre w) ∈ ball 0 R_sh`!)
        have hsc := hU₁_sc w h1
        have hsep := hΘs_sep (sc₁ w) hsc (by rw [hsc₁_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; exact h58)
        have hbd := hΘs_bd (sc₁ w) hsc
        rw [hφpre_U1 w h1] at hp_fst_norm
        have hJ_ball : J (φ_pre w) ∈ Metric.ball (0 : Euc4) R_sh := by
          rw [hφpre_U1 w h1, mem_ball_zero_iff, tgRefl4D_norm, ← euc2ProdToEuc4_euc4ToEuc2Prod (Θ_s _)]
          have h1' := hnorm_prod (euc4ToEuc2Prod (Θ_s (sc₁ w))).1 (euc4ToEuc2Prod (Θ_s (sc₁ w))).2
          linarith [hbd.1, hbd.2, hrs_Cs, hρ_Cs, hRsh]
        have hmem := (hSboth_symm_ball0 _ hJ_ball).2
        rw [mem_ball_zero_iff] at hmem
        have h2 : |((euc4ToEuc2Prod (φ_euc w)).2 0)| ≤ ‖φ_euc w‖ ∧ |((euc4ToEuc2Prod (φ_euc w)).2 1)| ≤ ‖φ_euc w‖ :=
          ⟨(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (φ_euc w) 2),
           (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (φ_euc w) 3)⟩
        refine ⟨by rw [hp_fst_norm]; linarith [hsep, hRtube_pos],
          by rw [hp_fst_norm]; linarith [hbd.1, hrs_Cs, hRsh_R],
          ⟨by linarith [(abs_le.mp h2.1).1, hmem, hRsh_ε], by linarith [(abs_le.mp h2.1).2, hmem, hRsh_ε, hL]⟩,
          by linarith [h2.2, hmem, hRsh_ε]⟩
      · -- `w ∈ U₂` (`J (φ_pre w) ∈ ball axisL R_sh`!)
        have hsc := hU₂_sc w h2
        have hsep := hΘe_sep (sc₂ w) hsc (by rw [hsc₂_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; exact h58)
        rw [hRtube_eq_end] at hsep
        have hbd := hΘe_bd (sc₂ w) hsc
        have hfst_eq : (euc4ToEuc2Prod (axisL + Θ_e (sc₂ w))).1 = (euc4ToEuc2Prod (Θ_e (sc₂ w))).1 := by
          change euc4FstCLM (axisL + Θ_e (sc₂ w)) = _
          rw [map_add]; simp [axisL, tg_euc4FstCLM_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hφpre_U2 w h2, hfst_eq] at hp_fst_norm
        have hJ_ball : J (φ_pre w) ∈ Metric.ball axisL R_sh := by
          rw [hφpre_U2 w h2, map_add, tgRefl4D_fix_axis, Metric.mem_ball, dist_eq_norm,
            add_sub_cancel_left, tgRefl4D_norm, ← euc2ProdToEuc4_euc4ToEuc2Prod (Θ_e _)]
          have h1' := hnorm_prod (euc4ToEuc2Prod (Θ_e (sc₂ w))).1 (euc4ToEuc2Prod (Θ_e (sc₂ w))).2
          linarith [hbd.1, hbd.2, hre_Ce, hρ_Ce, hRsh]
        have hmem := (hSboth_symm_ballL _ hJ_ball).2
        rw [Metric.mem_ball, dist_eq_norm] at hmem
        have h2' : |(φ_euc w - axisL) 2| ≤ ‖φ_euc w - axisL‖ ∧ |(φ_euc w - axisL) 3| ≤ ‖φ_euc w - axisL‖ :=
          ⟨Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 2, Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 3⟩
        have hc2 : (φ_euc w - axisL) 2 = (euc4ToEuc2Prod (φ_euc w)).2 0 - L := by
          simp [axisL, pL, euc2ProdToEuc4, euc4ToEuc2Prod]
        have hc3 : (φ_euc w - axisL) 3 = (euc4ToEuc2Prod (φ_euc w)).2 1 := by
          simp [axisL, pL, euc2ProdToEuc4, euc4ToEuc2Prod]
        rw [hc2] at h2'; rw [hc3] at h2'
        refine ⟨by rw [hp_fst_norm]; linarith [hsep, hRtube_pos],
          by rw [hp_fst_norm]; linarith [hbd.1, hre_Ce, hRsh_R],
          ⟨by linarith [(abs_le.mp h2'.1).1, hmem, hRsh_ε, hL], by linarith [(abs_le.mp h2'.1).2, hmem, hRsh_ε]⟩,
          by linarith [h2'.2, hmem, hRsh_ε]⟩
  exact ⟨b_y, b_perp, b_q, sgnV1, r_start, r_end, ρ, wScale, U_tube, φ_euc,
    hrs_pos, hrs_le_max, hre_pos, hre_le_max, hρ_pos, hρ_le_in, hw0, hw_le_max, hw_eq_ρ,
    hUtube_open, hφeuc_cd, hφeuc_bij, hφeuc_inj, hTube_in, hOuter_match, hInner_match, hBox_bounds⟩

end MatchedTubeNeck4D

#print axioms exists_gl2PosRadial_embed
#print axioms exists_c1_perturbation_injOn_bij
#print axioms exists_hadamard_rescaled_c1_close
#print axioms exists_radial_collar_match_4d
#print axioms exists_vertical_shear_straighten_core
#print axioms exists_local_vertical_straighten_germ
#print axioms exists_matched_tubeNeck4D_euc

end Poincare4DModern.Core
