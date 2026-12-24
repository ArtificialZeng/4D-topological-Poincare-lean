import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_01A_Stage3ExtraBodyDisc4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_02B1_DiffeoToolkit2D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06B_CliffRadPushAndPass1_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Protective Route — Module 02B2: Two-Shell Monotone-Entry Guide Strips (`Sub24Prot_02B2`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_02B2_TwoShellGuideStrips4D`)

Constructs pairwise-disjoint global `C^∞` 2D guide strips `Φ r : Euc 2 ≃ₜ Euc 2` on each Whitney
disc `W_l` connecting every kept partner puncture `aPt r` (outside `Qv.swarmClosedTorusCarrier l`)
to its target parallel-torus intersection `bPt r = D_q.φ (sdToU 0 ((5 / 16) * sin (α r)))`,
with an explicit two-shell overlap around the midpoint `s₀ = 1 / 2`:

1. **First half (`s₀ ∈ [-ε, 3/5]`, `|s₁| ≤ ε`)**:
   `discCoreMap4D (Qv.Q.S.whitney l) (Φ r s) ∉ sub24NarrowClosedShellUnionC Qv (1 / 512)`.
2. **Second half (`s₀ ∈ [2/5, 1 + ε]`, `|s₁| ≤ ε`)**:
   `discCoreMap4D (Qv.Q.S.whitney l) (Φ r s) ∈ interior (sub24NarrowClosedShellUnionC Qv (1 / 256))`.

Built purely from the 5-factor composition `Φ r = H.symm ∘ G ∘ E_q ∘ A_r ∘ σ_2d r` using the
2D diffeomorphism toolkit in `Sub24Prot_02B1` and the fixed-radius `r_eff = 1/20` quarter chart
`D_q` from `Sub24Prot_01A`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

section TwoShellHelpers

/-- Rotated `(s, d)` coordinates inside `D_q`'s `u`-space (`r_eff = 1 / 20`):
`sdToU s d = ![s + d, s - d]`, so `‖fst‖ - ‖snd‖ = d / 10` and `cliffRhoSq = (s^2 + d^2) / 200`. -/
private def sdToU (s d : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![s + d, s - d]

/-- Model-space image of `u ∈ ball 0 2` under `D_q` (`r_eff = 1 / 20`). -/
private def qPt (u : Euc 2) : Euc4 :=
  WithLp.toLp 2 ![1 + (1 / 20 : ℝ) * u 0, 0, 1 + (1 / 20 : ℝ) * u 1, 0]

private lemma sdToU_apply_0 (s d : ℝ) : sdToU s d 0 = s + d := by simp [sdToU]
private lemma sdToU_apply_1 (s d : ℝ) : sdToU s d 1 = s - d := by simp [sdToU]

private lemma sdToU_norm_sq (s d : ℝ) : ‖sdToU s d‖ ^ 2 = 2 * (s ^ 2 + d ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [sdToU_apply_0, sdToU_apply_1, Real.norm_eq_abs, sq_abs]
  ring

private lemma qPt_fst_norm {u : Euc 2} (h0 : 0 ≤ 1 + (1 / 20 : ℝ) * u 0) :
    ‖euc4FstCLM (qPt u)‖ = 1 + (1 / 20 : ℝ) * u 0 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) h0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [qPt, euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]

private lemma qPt_snd_norm {u : Euc 2} (h1 : 0 ≤ 1 + (1 / 20 : ℝ) * u 1) :
    ‖euc4SndCLM (qPt u)‖ = 1 + (1 / 20 : ℝ) * u 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [qPt, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]

private lemma qPt_cliffRhoSq {u : Euc 2}
    (h0 : 0 ≤ 1 + (1 / 20 : ℝ) * u 0) (h1 : 0 ≤ 1 + (1 / 20 : ℝ) * u 1) :
    cliffRhoSq (qPt u) = ‖u‖ ^ 2 / 400 := by
  unfold cliffRhoSq
  rw [qPt_fst_norm h0, qPt_snd_norm h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

private lemma qPt_coord_nonneg {u : Euc 2} (hu : ‖u‖ < 2) :
    0 ≤ 1 + (1 / 20 : ℝ) * u 0 ∧ 0 ≤ 1 + (1 / 20 : ℝ) * u 1 := by
  have h0 : |u 0| ≤ ‖u‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0
  have h1 : |u 1| ≤ ‖u‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1
  exact ⟨by linarith only [(abs_le.mp (h0.trans hu.le)).1],
    by linarith only [(abs_le.mp (h1.trans hu.le)).1]⟩

private lemma qPt_mem_ball4 {u : Euc 2} (hu : ‖u‖ < 2) :
    qPt u ∈ Metric.ball (0 : Euc4) 4 := by
  rw [mem_ball_zero_iff]
  have h0 : |u 0| ≤ ‖u‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0
  have h1 : |u 1| ≤ ‖u‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1
  have hsq : ‖qPt u‖ ^ 2 = (1 + (1 / 20 : ℝ) * u 0) ^ 2 + (1 + (1 / 20 : ℝ) * u 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [qPt, Real.norm_eq_abs, sq_abs]
  have b0 := abs_le.mp (h0.trans hu.le)
  have b1 := abs_le.mp (h1.trans hu.le)
  nlinarith only [hsq, b0.1, b0.2, b1.1, b1.2, norm_nonneg (qPt u)]

/-- Compactness thickening helper on a 1D horizontal segment `[a, b] × {0}` inside `Euc 2`. -/
private lemma exists_strip_eps_open {X : Type*} [TopologicalSpace X]
    {f : Euc 2 → X} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    {U : Set X} (hU : IsOpen U)
    (hseg : ∀ t ∈ Set.Icc a b, f (WithLp.toLp 2 ![t, 0]) ∈ U) :
    ∃ ε > 0, ∀ s : Euc 2, s 0 ∈ Set.Icc (a - ε) (b + ε) → |s 1| ≤ ε → f s ∈ U := by
  let g : ℝ → Euc 2 := fun t => WithLp.toLp 2 ![t, 0]
  have hg_cont : Continuous g := by
    have hEq : g = fun t : ℝ => t • (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) := by
      funext t; ext i; fin_cases i <;> simp [g]
    rw [hEq]; exact continuous_id.smul continuous_const
  let K : Set (Euc 2) := g '' Set.Icc a b
  have hK_cpt : IsCompact K := isCompact_Icc.image hg_cont
  have hK_sub : K ⊆ f ⁻¹' U := by
    rintro _ ⟨t, ht, rfl⟩; exact hseg t ht
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK_cpt.exists_thickening_subset_open (hU.preimage hf) hK_sub
  refine ⟨δ / 4, by positivity, fun s hs0 hs1 => ?_⟩
  let t : ℝ := max a (min b (s 0))
  have ht_mem : t ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hst0 : |s 0 - t| ≤ δ / 4 := by
    rw [abs_le]
    dsimp only [t]
    constructor
    · by_cases h1 : s 0 ≤ b
      · rw [min_eq_right h1]
        by_cases h2 : a ≤ s 0
        · rw [max_eq_right h2]; linarith only [hδ_pos]
        · rw [max_eq_left (le_of_not_ge h2)]; linarith only [hs0.1]
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right hab]; linarith only [h1, hδ_pos]
    · by_cases h1 : s 0 ≤ b
      · rw [min_eq_right h1]
        by_cases h2 : a ≤ s 0
        · rw [max_eq_right h2]; linarith only [hδ_pos]
        · rw [max_eq_left (le_of_not_ge h2)]; linarith only [h2, hδ_pos]
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right hab]; linarith only [hs0.2]
  have hdist : dist s (g t) < δ := by
    rw [dist_eq_norm]
    have hsq : ‖s - g t‖ ^ 2 = (s 0 - t) ^ 2 + (s 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [g, Real.norm_eq_abs, sq_abs]
    have h0sq : (s 0 - t) ^ 2 ≤ (δ / 4) ^ 2 := by
      rw [← sq_abs (s 0 - t)]; nlinarith only [hst0, abs_nonneg (s 0 - t), hδ_pos]
    have h1sq : (s 1) ^ 2 ≤ (δ / 4) ^ 2 := by
      rw [← sq_abs (s 1)]; nlinarith only [hs1, abs_nonneg (s 1), hδ_pos]
    nlinarith only [hsq, h0sq, h1sq, hδ_pos, norm_nonneg (s - g t)]
  exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨g t, ⟨t, ht_mem, rfl⟩, hdist⟩)

/-- Explicit invertible 2D affine diffeomorphism mapping `0 ↦ p₀` and `![1, 0] ↦ p₁`
(`p₀ ≠ p₁`). -/
private lemma exists_affine_seg_diffeo {p₀ p₁ : Euc 2} (hne : p₀ ≠ p₁) :
    ∃ A : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ A.symm ∧
      (∀ s : Euc 2, Function.Bijective (fderiv ℝ A s)) ∧
      A 0 = p₀ ∧ A (WithLp.toLp 2 ![(1 : ℝ), 0]) = p₁ ∧
      (∀ τ : ℝ, A (WithLp.toLp 2 ![τ, 0]) = (1 - τ) • p₀ + τ • p₁) := by
  let v : Euc 2 := p₁ - p₀
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne.symm
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  let w : Euc 2 := WithLp.toLp 2 ![-v 1, v 0]
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e1 : Euc 2 := WithLp.toLp 2 ![0, (1 : ℝ)]
  let L : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight v +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight w
  let Linv : Euc 2 →L[ℝ] Euc 2 :=
    (‖v‖ ^ 2)⁻¹ • (
      ((v 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        v 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight e0) +
      (((-v 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        v 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight e1))
  have hL_apply (s : Euc 2) : L s = s 0 • v + s 1 • w := rfl
  have hLinv_L (s : Euc 2) : Linv (L s) = s := by
    ext i; fin_cases i <;> (
      simp [Linv, L, e0, e1, w]
      rw [hv_sq] at hv_pos ⊢
      field_simp [hv_pos.ne']; ring)
  have hL_Linv (x : Euc 2) : L (Linv x) = x := by
    ext i; fin_cases i <;> (
      simp [Linv, L, e0, e1, w]
      rw [hv_sq] at hv_pos ⊢
      field_simp [hv_pos.ne']; ring)
  let A : Euc 2 ≃ₜ Euc 2 :=
    { toFun := fun s => p₀ + L s
      invFun := fun x => Linv (x - p₀)
      left_inv := fun s => by dsimp only; rw [add_sub_cancel_left, hLinv_L]
      right_inv := fun x => by dsimp only; rw [hL_Linv, add_sub_cancel]
      continuous_toFun := continuous_const.add L.continuous
      continuous_invFun := Linv.continuous.comp (continuous_id.sub continuous_const) }
  have hA_cd : ContDiff ℝ ∞ A := contDiff_const.add L.contDiff
  have hAinv_cd : ContDiff ℝ ∞ A.symm := Linv.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨A, hA_cd, hAinv_cd, sub24Prot_diffeo_bijective_fderiv hA_cd hAinv_cd, ?_, ?_, ?_⟩
  · change p₀ + L 0 = p₀; rw [map_zero, add_zero]
  · change p₀ + L (WithLp.toLp 2 ![(1 : ℝ), 0]) = p₁
    rw [hL_apply]; simp [v]
  · intro τ
    change p₀ + L (WithLp.toLp 2 ![τ, 0]) = (1 - τ) • p₀ + τ • p₁
    rw [hL_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero, v,
      smul_sub, sub_smul, one_smul]
    abel

/-- Lift a 1D `C^∞` diffeomorphism `σ : ℝ ≃ₜ ℝ` to `Euc 2 ≃ₜ Euc 2` acting on coordinate `0`. -/
private def liftReparam2D (σ : ℝ ≃ₜ ℝ) : Euc 2 ≃ₜ Euc 2 where
  toFun s := WithLp.toLp 2 ![σ (s 0), s 1]
  invFun s := WithLp.toLp 2 ![σ.symm (s 0), s 1]
  left_inv s := by ext i; fin_cases i <;> simp
  right_inv s := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    have hEq : (fun s : Euc 2 => (WithLp.toLp 2 ![σ (s 0), s 1] : Euc 2)) =
        fun s => σ (s 0) • (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) +
          s 1 • (WithLp.toLp 2 ![0, (1 : ℝ)] : Euc 2) := by
      funext s; ext i; fin_cases i <;> simp
    rw [hEq]
    exact ((σ.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).smul continuous_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.smul continuous_const)
  continuous_invFun := by
    have hEq : (fun s : Euc 2 => (WithLp.toLp 2 ![σ.symm (s 0), s 1] : Euc 2)) =
        fun s => σ.symm (s 0) • (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) +
          s 1 • (WithLp.toLp 2 ![0, (1 : ℝ)] : Euc 2) := by
      funext s; ext i; fin_cases i <;> simp
    rw [hEq]
    exact ((σ.symm.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).smul continuous_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.smul continuous_const)

private lemma liftReparam2D_contDiff {σ : ℝ ≃ₜ ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hσinv : ContDiff ℝ ∞ σ.symm) :
    ContDiff ℝ ∞ (liftReparam2D σ) ∧ ContDiff ℝ ∞ (liftReparam2D σ).symm := by
  have hEq1 : (liftReparam2D σ : Euc 2 → Euc 2) =
      fun s => σ (s 0) • (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) +
        s 1 • (WithLp.toLp 2 ![0, (1 : ℝ)] : Euc 2) := by
    funext s; ext i; fin_cases i <;> simp [liftReparam2D]
  have hEq2 : ((liftReparam2D σ).symm : Euc 2 → Euc 2) =
      fun s => σ.symm (s 0) • (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) +
        s 1 • (WithLp.toLp 2 ![0, (1 : ℝ)] : Euc 2) := by
    funext s; ext i; fin_cases i <;> simp [liftReparam2D]
  constructor
  · rw [hEq1]
    exact ((hσ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).smul contDiff_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.smul contDiff_const)
  · rw [hEq2]
    exact ((hσinv.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).smul contDiff_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.smul contDiff_const)

end TwoShellHelpers

section TwoShellManifold

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma qPt_mem_interior_narrowShell_256
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    {u : Euc 2}
    (h_sq : ‖u‖ ^ 2 < 25 / 128) (h_diff_pos : 0 < u 0 - u 1)
    (h_diff_lt : u 0 - u 1 < 20 / 256) (h_fst_gt : -(5 / 16 : ℝ) < u 0) :
    (Qv.Q.cornerChart l).chart.scaledEmbed (qPt u) ∈
      interior (sub24NarrowClosedShellUnionC Qv (1 / 256)) := by
  let U_open : Set Euc4 := {z : Euc4 |
    cliffRhoSq z < cliffR0 ^ 2 ∧
    ‖euc4SndCLM z‖ < ‖euc4FstCLM z‖ ∧
    (63 / 64 : ℝ) < ‖euc4FstCLM z‖ ∧
    ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < 1 / 256}
  have hU_open : IsOpen U_open := by
    have hcr : Continuous cliffRhoSq :=
      ((euc4FstCLM.continuous.norm.sub continuous_const).pow 2).add
        ((euc4SndCLM.continuous.norm.sub continuous_const).pow 2)
    exact (isOpen_lt hcr continuous_const).inter
      ((isOpen_lt euc4SndCLM.continuous.norm euc4FstCLM.continuous.norm).inter
        ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
          (isOpen_lt (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm) continuous_const)))
  have hU_sub_shell : U_open ⊆ sub24ModelNarrowClosedShellC (1 / 256) := fun z hz =>
    ⟨⟨hz.1.le, hz.2.1.le, hz.2.2.1.le⟩, hz.2.2.2.le⟩
  have hU_b4 : U_open ⊆ Metric.ball (0 : Euc4) 4 := fun z hz =>
    Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 (hU_sub_shell hz).1)
  have hImg_open : IsOpen ((Qv.Q.cornerChart l).chart.scaledEmbed '' U_open) :=
    isOpen_scaledEmbed_image (Qv.Q.cornerChart l).scale_four hU_open hU_b4
  have hImg_sub : (Qv.Q.cornerChart l).chart.scaledEmbed '' U_open ⊆
      sub24NarrowClosedShellUnionC Qv (1 / 256) := by
    rintro _ ⟨z, hz, rfl⟩
    exact Set.mem_iUnion.mpr ⟨l, z, hU_sub_shell hz, rfl⟩
  have hu_lt2 : ‖u‖ < 2 := by nlinarith only [h_sq, norm_nonneg u]
  obtain ⟨h0, h1⟩ := qPt_coord_nonneg hu_lt2
  have hq_mem : qPt u ∈ U_open := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [qPt_cliffRhoSq h0 h1, cliffR0_sq]; linarith only [h_sq]
    · rw [qPt_snd_norm h1, qPt_fst_norm h0]; linarith only [h_diff_pos]
    · rw [qPt_fst_norm h0]; linarith only [h_fst_gt]
    · rw [qPt_fst_norm h0, qPt_snd_norm h1]; linarith only [h_diff_lt]
  exact mem_interior.mpr ⟨_, hImg_sub, hImg_open, ⟨qPt u, hq_mem, rfl⟩⟩

private lemma not_mem_narrowShell_of_not_mem_carrier
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) {x : ClosedD2}
    (hnc : (Qv.Q.S.whitney l).core x ∉ Qv.swarmClosedTorusCarrier l) (c : ℝ) :
    (Qv.Q.S.whitney l).core x ∉ sub24NarrowClosedShellUnionC Qv c := by
  intro hmem
  rcases Set.mem_iUnion.mp hmem with ⟨m, z, hz, hEq⟩
  have hcar : (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier m := by
    rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift m]
    exact ⟨z, hz.1.1, hEq⟩
  by_cases hml : m = l
  · subst hml; exact hnc hcar
  · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l hml)
      hcar ⟨x, rfl⟩

private lemma qPt_not_mem_narrowShell_512
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) {x : ClosedD2} {u : Euc 2}
    (hu : ‖u‖ < 2)
    (hx : (Qv.Q.S.whitney l).core x = (Qv.Q.cornerChart l).chart.scaledEmbed (qPt u))
    (h_diff_gt : 20 / 512 < u 0 - u 1) :
    (Qv.Q.S.whitney l).core x ∉ sub24NarrowClosedShellUnionC Qv (1 / 512) := by
  intro hmem
  rcases Set.mem_iUnion.mp hmem with ⟨m, z, hz, hEq⟩
  by_cases hml : m = l
  · subst hml
    have hz_b4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (s24cModelParTorusShell_subset_ball2 hz.1))
    have hq_b4 : qPt u ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (qPt_mem_ball4 hu)
    have hzeq : z = qPt u :=
      (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
        hz_b4 hq_b4 (hEq.trans hx)
    obtain ⟨h0, h1⟩ := qPt_coord_nonneg hu
    have hle := hz.2
    rw [hzeq, qPt_fst_norm h0, qPt_snd_norm h1] at hle
    linarith only [hle, h_diff_gt]
  · have hcar : (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier m := by
      rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift m]
      exact ⟨z, hz.1.1, hEq⟩
    exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l hml)
      hcar ⟨x, rfl⟩

set_option maxHeartbeats 1200000 in
/-- **Main Two-Shell Monotone-Entry Guide Strips Theorem (`sub24Prot_exists_twoShell_guideStrips`)**:
Builds pairwise-disjoint `C^∞` 2D guide strips `Φ r : Euc 2 ≃ₜ Euc 2` inside `ball 0 R \ Zl`
connecting every kept partner puncture `aPt r` (outside `Qv.swarmClosedTorusCarrier l`) to
`bPt r` (the parallel-torus intersection at angle `α r ∈ (0, 1/200]`), such that:
- `[-ε, 3/5] × [-ε, ε]` stays strictly OUTSIDE `sub24NarrowClosedShellUnionC Qv (1 / 512)`,
- `[2/5, 1 + ε] × [-ε, ε]` stays strictly INSIDE `interior (sub24NarrowClosedShellUnionC Qv (1 / 256))`. -/
theorem sub24Prot_exists_twoShell_guideStrips
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra η P Qv hLift)
    (l : Qv.Q.S.κ)
    {R : ℝ} (hR_lo : 7 / 16 ≤ R) (hR_hi : R ≤ 1 / 2)
    (n : ℕ) (aPt bPt : Fin n → Euc 2) (α : Fin n → ℝ)
    {Zl : Set (Euc 2)} (hZl_fin : Zl.Finite)
    (ha_ball : ∀ i, aPt i ∈ Metric.ball (0 : Euc 2) R)
    (ha_not_car : ∀ i, discCoreMap4D (Qv.Q.S.whitney l) (aPt i) ∉ Qv.swarmClosedTorusCarrier l)
    (ha_notZ : ∀ i, aPt i ∉ Zl)
    (ha_inj : Function.Injective aPt)
    (hα_pos : ∀ i, 0 < α i) (hα_le : ∀ i, α i ≤ 1 / 200) (hα_inj : Function.Injective α)
    (hb_closed : ∀ i, ‖bPt i‖ ≤ 1)
    (hb_eq : ∀ i, discCoreMap4D (Qv.Q.S.whitney l) (bPt i) =
      (Qv.Q.cornerChart l).chart.scaledEmbed
        (WithLp.toLp 2 ![1 + Real.sin (α i) / 64, 0, 1 - Real.sin (α i) / 64, 0]))
    (hb_notZ : ∀ i, bPt i ∉ Zl) :
    ∃ (Φ : Fin n → (Euc 2 ≃ₜ Euc 2)) (ε : ℝ),
      0 < ε ∧ ε < 1 / 20 ∧
      (∀ i, ContDiff ℝ ∞ (Φ i) ∧ ContDiff ℝ ∞ (Φ i).symm) ∧
      (∀ i s, Function.Bijective (fderiv ℝ (Φ i) s)) ∧
      (∀ i, Φ i 0 = aPt i ∧ Φ i (WithLp.toLp 2 ![(1 : ℝ), 0]) = bPt i) ∧
      (∀ i (s : Euc 2), s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε →
        Φ i s ∈ Metric.ball (0 : Euc 2) R ∧ Φ i s ∉ Zl) ∧
      (Pairwise fun i₁ i₂ => Disjoint
        (Φ i₁ '' {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε})
        (Φ i₂ '' {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε})) ∧
      (∀ i (s : Euc 2), s 0 ∈ Set.Icc (-ε) (3 / 5) → |s 1| ≤ ε →
        discCoreMap4D (Qv.Q.S.whitney l) (Φ i s) ∉ sub24NarrowClosedShellUnionC Qv (1 / 512)) ∧
      (∀ i (s : Euc 2), s 0 ∈ Set.Icc (2 / 5) (1 + ε) → |s 1| ≤ ε →
        discCoreMap4D (Qv.Q.S.whitney l) (Φ i s) ∈
          interior (sub24NarrowClosedShellUnionC Qv (1 / 256))) := by
  classical
  have hR_pos : 0 < R := by linarith only [hR_lo]
  have hcore_eq : ∀ u : Euc 2, (hu : ‖u‖ ≤ 1) →
      discCoreMap4D (Qv.Q.S.whitney l) u = (Qv.Q.S.whitney l).core ⟨u, mem_closedBall_zero_iff.mpr hu⟩ :=
    fun u hu => (Qv.Q.S.whitney l).extMap_eq (⟨u, mem_closedBall_zero_iff.mpr hu⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)
  -- Step 1: Extract fixed-radius `r_eff = 1/20` quarter chart `D_q` on `W_l`.
  obtain ⟨D_q, hDq_sub, _, hDq_car, hDq_eq⟩ := hEx.body_quarter_chart l
  have hDq_sub_R : D_q.openImg ⊆ Metric.ball (0 : Euc 2) R :=
    hDq_sub.trans (Metric.ball_subset_ball hR_lo)
  have hDq_inj : Set.InjOn D_q.φ (Metric.ball (0 : Euc 2) 2) := fun u₁ hu₁ u₂ hu₂ hEq => by
    have h1 := congrArg D_q.φ_inv hEq
    rwa [D_q.left_inv u₁ hu₁, D_q.left_inv u₂ hu₂] at h1
  -- Exact carrier radius `R_car = √(25/128) < 1/2`.
  let R_car : ℝ := Real.sqrt (25 / 128)
  have hRcar_sq : R_car ^ 2 = 25 / 128 := Real.sq_sqrt (by norm_num)
  have hRcar_pos : 0 < R_car := Real.sqrt_pos.mpr (by norm_num)
  have hRcar_lt_half : R_car < 1 / 2 := by nlinarith only [hRcar_sq, hRcar_pos]
  have hRcar_le1 : R_car ≤ 1 := by linarith only [hRcar_lt_half]
  have hRcar_gt_fifth : (1 / 5 : ℝ) < R_car := by nlinarith only [hRcar_sq, hRcar_pos]
  -- Exact characterization of `Qv.swarmClosedTorusCarrier l` on `W_l.core`.
  have hCar_iff_disc : ∀ x : ClosedD2,
      (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l ↔
        x.1 ∈ D_q.φ '' Metric.closedBall (0 : Euc 2) R_car := by
    intro x
    constructor
    · intro hx
      obtain ⟨hopen, hsq⟩ := hDq_car x hx
      refine ⟨D_q.φ_inv x.1, mem_closedBall_zero_iff.mpr ?_, D_q.right_inv x.1 hopen⟩
      nlinarith only [hsq, hRcar_sq, hRcar_pos, norm_nonneg (D_q.φ_inv x.1)]
    · rintro ⟨u, hu, hux⟩
      have hu_le : ‖u‖ ≤ R_car := mem_closedBall_zero_iff.mp hu
      have hu_lt2 : ‖u‖ < 2 := by linarith only [hu_le, hRcar_lt_half]
      have hcore : (Qv.Q.S.whitney l).core x = (Qv.Q.cornerChart l).chart.scaledEmbed (qPt u) := by
        rw [← hcore_eq x.1 (mem_closedBall_zero_iff.mp x.2), ← hux]
        exact hDq_eq u (mem_ball_zero_iff.mpr hu_lt2)
      rw [hcore, sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]
      obtain ⟨h0, h1⟩ := qPt_coord_nonneg hu_lt2
      refine ⟨qPt u, ?_, rfl⟩
      change cliffRhoSq (qPt u) ≤ cliffR0 ^ 2
      rw [qPt_cliffRhoSq h0 h1, cliffR0_sq]
      nlinarith only [hu_le, hRcar_sq, norm_nonneg u]
  -- Step 2: Express every `bPt i` explicitly as `D_q.φ (sdToU 0 (t i))`.
  let t : Fin n → ℝ := fun i => (5 / 16 : ℝ) * Real.sin (α i)
  have ht_pos : ∀ i, 0 < t i := fun i =>
    mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (hα_pos i) (by linarith only [hα_le i, Real.pi_gt_three]))
  have ht_le : ∀ i, t i ≤ 1 / 640 := fun i => by
    have hsin : Real.sin (α i) ≤ α i := Real.sin_le (hα_pos i).le
    dsimp only [t]; linarith only [hsin, hα_le i]
  have ht_inj : Function.Injective t := fun i₁ i₂ hEq => by
    have hsin : Real.sin (α i₁) = Real.sin (α i₂) := by
      dsimp only [t] at hEq; linarith only [hEq]
    have h1 : α i₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith only [hα_pos i₁, Real.pi_gt_three], by linarith only [hα_le i₁, Real.pi_gt_three]⟩
    have h2 : α i₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith only [hα_pos i₂, Real.pi_gt_three], by linarith only [hα_le i₂, Real.pi_gt_three]⟩
    exact hα_inj (Real.strictMonoOn_sin.injOn h1 h2 hsin)
  have hb_eq_Dq : ∀ i, bPt i = D_q.φ (sdToU 0 (t i)) := fun i => by
    have hu_sq : ‖sdToU 0 (t i)‖ ^ 2 ≤ 25 / 128 := by
      rw [sdToU_norm_sq]; nlinarith only [ht_pos i, ht_le i]
    have hu_le : ‖sdToU 0 (t i)‖ ≤ R_car := by
      nlinarith only [hu_sq, hRcar_sq, hRcar_pos, norm_nonneg (sdToU 0 (t i))]
    have hu_b2 : sdToU 0 (t i) ∈ Metric.ball (0 : Euc 2) 2 :=
      mem_ball_zero_iff.mpr (by linarith only [hu_le, hRcar_lt_half])
    have hy_in : D_q.φ (sdToU 0 (t i)) ∈ Metric.ball (0 : Euc 2) (7 / 16) :=
      hDq_sub (D_q.maps_to ▸ ⟨_, hu_b2, rfl⟩)
    let x1 : ClosedD2 := ⟨bPt i, mem_closedBall_zero_iff.mpr (hb_closed i)⟩
    let x2 : ClosedD2 := ⟨D_q.φ (sdToU 0 (t i)),
      mem_closedBall_zero_iff.mpr (by linarith only [mem_ball_zero_iff.mp hy_in])⟩
    have hq_eq : qPt (sdToU 0 (t i)) =
        WithLp.toLp 2 ![1 + Real.sin (α i) / 64, 0, 1 - Real.sin (α i) / 64, 0] := by
      ext k; fin_cases k <;> simp [qPt, sdToU, t] <;> ring
    have hcore12 : (Qv.Q.S.whitney l).core x1 = (Qv.Q.S.whitney l).core x2 := by
      rw [← hcore_eq x1.1 (hb_closed i), ← hcore_eq x2.1 (mem_closedBall_zero_iff.mp x2.2)]
      change discCoreMap4D (Qv.Q.S.whitney l) (bPt i) = discCoreMap4D (Qv.Q.S.whitney l) (D_q.φ (sdToU 0 (t i)))
      rw [hb_eq i, hDq_eq (sdToU 0 (t i)) hu_b2, ← hq_eq]
      rfl
    have hx2_car : (Qv.Q.S.whitney l).core x2 ∈ Qv.swarmClosedTorusCarrier l :=
      (hCar_iff_disc x2).mpr ⟨sdToU 0 (t i), mem_closedBall_zero_iff.mpr hu_le, rfl⟩
    have hx_eq : x1 = x2 := hEx.body_own_core_inj l x1 x2 (hcore12 ▸ hx2_car) hcore12
    exact congrArg Subtype.val hx_eq
  -- Step 3: Build exact linear shrink `H` on `D_car` (ratio `1 / 100`) fixing every `aPt i`.
  let D_car : EmbeddedDisc2D := sub24Prot_embeddedDisc_rescale D_q hRcar_pos hRcar_le1
  have hDcar_disc : D_car.disc = D_q.φ '' Metric.closedBall (0 : Euc 2) R_car :=
    sub24Prot_embeddedDisc_rescale_disc D_q hRcar_pos hRcar_le1
  have ha_not_Dcar : ∀ i, aPt i ∉ D_car.disc := fun i hmem => by
    rw [hDcar_disc] at hmem
    have ha_norm : ‖aPt i‖ ≤ 1 := by linarith only [mem_ball_zero_iff.mp (ha_ball i), hR_hi]
    have hcar := (hCar_iff_disc ⟨aPt i, mem_closedBall_zero_iff.mpr ha_norm⟩).mpr hmem
    rw [← hcore_eq (aPt i) ha_norm] at hcar
    exact ha_not_car i hcar
  -- Choose `R_buf ∈ (1, 3/2)` so `D_car.bufferR R_buf` avoids ALL `aPt i`.
  have hRbuf_ex : ∃ R_buf : ℝ, 1 < R_buf ∧ R_buf < 3 / 2 ∧ ∀ i : Fin n, aPt i ∉ D_car.bufferR R_buf := by
    have h_each : ∀ i : Fin n, ∃ ρ : ℝ, 1 < ρ ∧ ρ < 3 / 2 ∧ aPt i ∉ D_car.bufferR ρ := fun i => by
      by_cases ho : aPt i ∈ D_q.openImg
      · have hgt : R_car < ‖D_q.φ_inv (aPt i)‖ := by
          by_contra hle; push Not at hle
          exact ha_not_Dcar i (hDcar_disc ▸ ⟨D_q.φ_inv (aPt i), mem_closedBall_zero_iff.mpr hle, D_q.right_inv _ ho⟩)
        let ρ : ℝ := min (5 / 4) ((1 + ‖D_q.φ_inv (aPt i)‖ / R_car) / 2)
        have h1 : 1 < ‖D_q.φ_inv (aPt i)‖ / R_car := (one_lt_div hRcar_pos).mpr hgt
        have hρ1 : 1 < ρ := lt_min (by norm_num) (by linarith only [h1])
        have hρ2 : ρ < 3 / 2 := (min_le_left _ _).trans_lt (by norm_num)
        refine ⟨ρ, hρ1, hρ2, fun hmem => ?_⟩
        rw [sub24Prot_embeddedDisc_rescale_bufferR D_q hRcar_pos hRcar_le1 (by linarith only [hρ1])] at hmem
        rcases hmem with ⟨u, hu, huEq⟩
        have hu_le : ‖u‖ ≤ ρ * R_car := mem_closedBall_zero_iff.mp hu
        have hu_b2 : u ∈ Metric.ball (0 : Euc 2) 2 :=
          mem_ball_zero_iff.mpr (by nlinarith only [hu_le, hρ2, hRcar_lt_half, hRcar_pos])
        have hu_inv : u = D_q.φ_inv (aPt i) := by rw [← huEq, D_q.left_inv u hu_b2]
        have hρ_le : ρ ≤ (1 + ‖D_q.φ_inv (aPt i)‖ / R_car) / 2 := min_le_right _ _
        have hmul : ρ * R_car < ‖D_q.φ_inv (aPt i)‖ := by
          have h2 : ρ * R_car ≤ ((1 + ‖D_q.φ_inv (aPt i)‖ / R_car) / 2) * R_car :=
            mul_le_mul_of_nonneg_right hρ_le hRcar_pos.le
          have h3 : ((1 + ‖D_q.φ_inv (aPt i)‖ / R_car) / 2) * R_car = (R_car + ‖D_q.φ_inv (aPt i)‖) / 2 := by
            field_simp [hRcar_pos.ne']
          linarith only [h2, h3, hgt]
        rw [hu_inv] at hu_le; linarith only [hu_le, hmul]
      · refine ⟨5 / 4, by norm_num, by norm_num, fun hmem => ho ?_⟩
        rw [sub24Prot_embeddedDisc_rescale_bufferR D_q hRcar_pos hRcar_le1 (by norm_num)] at hmem
        rcases hmem with ⟨u, hu, huEq⟩
        have hu_b2 : u ∈ Metric.ball (0 : Euc 2) 2 :=
          mem_ball_zero_iff.mpr (by nlinarith only [mem_closedBall_zero_iff.mp hu, hRcar_lt_half, hRcar_pos])
        exact D_q.maps_to ▸ ⟨u, hu_b2, huEq⟩
    choose ρ hρ1 hρ2 hρnot using h_each
    by_cases hn0 : (Finset.univ : Finset (Fin n)).Nonempty
    · let S : Finset ℝ := Finset.univ.image ρ
      have hSne : S.Nonempty := hn0.image ρ
      let R_buf : ℝ := S.min' hSne
      obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
      have hR1 : 1 < R_buf := by dsimp only [R_buf]; rw [← hi₀]; exact hρ1 i₀
      have hR2 : R_buf < 3 / 2 := by dsimp only [R_buf]; rw [← hi₀]; exact hρ2 i₀
      refine ⟨R_buf, hR1, hR2, fun i hmem => ?_⟩
      have hle : R_buf ≤ ρ i := Finset.min'_le S (ρ i) (Finset.mem_image_of_mem ρ (Finset.mem_univ i))
      rw [sub24Prot_embeddedDisc_rescale_bufferR D_q hRcar_pos hRcar_le1 (by linarith only [hR1])] at hmem
      rcases hmem with ⟨u, hu, huEq⟩
      apply hρnot i
      rw [sub24Prot_embeddedDisc_rescale_bufferR D_q hRcar_pos hRcar_le1 (by linarith only [hρ1 i])]
      exact ⟨u, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans
        (mul_le_mul_of_nonneg_right hle hRcar_pos.le)), huEq⟩
    · refine ⟨5 / 4, by norm_num, by norm_num, fun i => False.elim (hn0 ⟨i, Finset.mem_univ i⟩)⟩
  obtain ⟨R_buf, hRbuf1, hRbuf2, ha_not_buf⟩ := hRbuf_ex
  obtain ⟨H, hH_cd, hHinv_cd, hH_out, hH_in⟩ :=
    sub24Prot_embeddedDisc_shrink_exact D_car hRbuf1 (by linarith only [hRbuf2]) (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
  have hH_Dq : ∀ u : Euc 2, ‖u‖ ≤ R_car → H (D_q.φ u) = D_q.φ ((1 / 100 : ℝ) • u) := fun u hu => by
    have hv : ‖R_car⁻¹ • u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hRcar_pos).le, inv_mul_eq_div, div_le_one hRcar_pos]
      exact hu
    have h1 := hH_in (R_car⁻¹ • u) hv
    change H (D_q.φ (R_car • (R_car⁻¹ • u))) = D_q.φ (R_car • ((1 / 100 : ℝ) • (R_car⁻¹ • u))) at h1
    rw [smul_smul, mul_inv_cancel₀ hRcar_pos.ne', one_smul] at h1
    rw [smul_smul, smul_smul, show R_car * (1 / 100 : ℝ) * R_car⁻¹ = 1 / 100 by field_simp [hRcar_pos.ne']] at h1
    exact h1
  have hHinv_Dq : ∀ v : Euc 2, ‖v‖ ≤ R_car / 100 → H.symm (D_q.φ v) = D_q.φ ((100 : ℝ) • v) := fun v hv => by
    have h100 : ‖(100 : ℝ) • v‖ ≤ R_car := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)]
      linarith only [hv]
    have h1 := hH_Dq ((100 : ℝ) • v) h100
    rw [smul_smul, show (1 / 100 : ℝ) * 100 = 1 by norm_num, one_smul] at h1
    exact H.injective (by rw [H.apply_symm_apply, h1])
  have hH_a : ∀ i, H (aPt i) = aPt i ∧ H.symm (aPt i) = aPt i := fun i => hH_out (aPt i) (ha_not_buf i)
  have hDbuf_sub_R : D_car.bufferR R_buf ⊆ Metric.ball (0 : Euc 2) R := by
    rw [sub24Prot_embeddedDisc_rescale_bufferR D_q hRcar_pos hRcar_le1 (by linarith only [hRbuf1])]
    rintro _ ⟨u, hu, rfl⟩
    have hu_b2 : u ∈ Metric.ball (0 : Euc 2) 2 :=
      mem_ball_zero_iff.mpr (by nlinarith only [mem_closedBall_zero_iff.mp hu, hRbuf2, hRcar_lt_half, hRcar_pos])
    exact hDq_sub_R (D_q.maps_to ▸ ⟨u, hu_b2, rfl⟩)
  have hHinv_ball : ∀ y ∈ Metric.ball (0 : Euc 2) R, H.symm y ∈ Metric.ball (0 : Euc 2) R := fun y hy => by
    by_cases hbuf : H.symm y ∈ D_car.bufferR R_buf
    · exact hDbuf_sub_R hbuf
    · have h1 := (hH_out (H.symm y) hbuf).1
      rw [H.apply_symm_apply] at h1
      rw [← h1]; exact hy
  have hH_img_Dcar : H '' D_car.disc = D_q.φ '' Metric.closedBall (0 : Euc 2) (R_car / 100) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hDcar_disc] at hx
      rcases hx with ⟨u, hu, rfl⟩
      have hu_le : ‖u‖ ≤ R_car := mem_closedBall_zero_iff.mp hu
      refine ⟨(1 / 100 : ℝ) • u, mem_closedBall_zero_iff.mpr ?_, (hH_Dq u hu_le).symm⟩
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)]; linarith only [hu_le]
    · rintro ⟨v, hv, rfl⟩
      have hv_le : ‖v‖ ≤ R_car / 100 := mem_closedBall_zero_iff.mp hv
      refine ⟨D_q.φ ((100 : ℝ) • v), hDcar_disc ▸ ⟨(100 : ℝ) • v, mem_closedBall_zero_iff.mpr ?_, rfl⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)]; linarith only [hv_le]
      · rw [hH_Dq ((100 : ℝ) • v) (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith only [hv_le]),
          smul_smul, show (1 / 100 : ℝ) * 100 = 1 by norm_num, one_smul]
  -- Step 4: Outer barrier disc `D_outer` (radius `1/5` in `D_q` coords), finite `Z_u` & portals `c_u i`.
  let D_outer : EmbeddedDisc2D := sub24Prot_embeddedDisc_rescale D_q (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num)
  have hDout_disc : D_outer.disc = D_q.φ '' Metric.closedBall (0 : Euc 2) (1 / 5) :=
    sub24Prot_embeddedDisc_rescale_disc D_q (by norm_num) (by norm_num)
  have hDout_sub_R : D_outer.disc ⊆ Metric.ball (0 : Euc 2) R := by
    rw [hDout_disc]; rintro _ ⟨u, hu, rfl⟩
    exact hDq_sub_R (D_q.maps_to ▸ ⟨u, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hu]), rfl⟩)
  have ha_not_Dout : ∀ i, aPt i ∉ D_outer.disc := fun i hmem => by
    rw [hDout_disc] at hmem; rcases hmem with ⟨u, hu, huEq⟩
    exact ha_not_Dcar i (hDcar_disc ▸ ⟨u, mem_closedBall_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hu, hRcar_gt_fifth]), huEq⟩)
  let Z_H : Set (Euc 2) := H '' Zl
  have hZH_fin : Z_H.Finite := hZl_fin.image H
  let Z_out : Set (Euc 2) := Z_H \ D_outer.disc
  have hZout_fin : Z_out.Finite := hZH_fin.subset Set.sdiff_subset
  have hDout_Zout : Disjoint D_outer.disc Z_out := disjoint_sdiff_self_right
  have ha_not_ZH : ∀ i, aPt i ∉ Z_H := fun i ⟨z, hz, hEq⟩ => by
    have : z = aPt i := H.injective (hEq.trans (hH_a i).1.symm)
    exact ha_notZ i (this ▸ hz)
  let Z_u : Set (Euc 2) := D_q.φ_inv '' (Z_H ∩ D_q.openImg)
  have hZu_fin : Z_u.Finite := (hZH_fin.subset Set.inter_subset_left).image D_q.φ_inv
  -- Scaled target points `b_u i = sdToU 0 (t i / 100)`.
  let t' : Fin n → ℝ := fun i => t i / 100
  let b_u : Fin n → Euc 2 := fun i => sdToU 0 (t' i)
  have ht'_pos : ∀ i, 0 < t' i := fun i => div_pos (ht_pos i) (by norm_num)
  have ht'_le : ∀ i, t' i ≤ 1 / 64000 := fun i => by dsimp only [t']; linarith only [ht_le i]
  have ht'_inj : Function.Injective t' := fun i₁ i₂ hEq => ht_inj (by dsimp only [t'] at hEq; linarith only [hEq])
  have hbu_not_Zu : ∀ i, b_u i ∉ Z_u := fun i ⟨y, ⟨hyZ, hyO⟩, hyEq⟩ => by
    have hbu_le : ‖b_u i‖ ≤ R_car / 100 := by
      have hsq : ‖b_u i‖ ^ 2 = 2 * (t' i) ^ 2 := by dsimp only [b_u]; rw [sdToU_norm_sq]; ring
      nlinarith only [hsq, ht'_pos i, ht'_le i, hRcar_sq, hRcar_pos, norm_nonneg (b_u i)]
    have hbu_b2 : b_u i ∈ Metric.ball (0 : Euc 2) 2 :=
      mem_ball_zero_iff.mpr (by linarith only [hbu_le, hRcar_lt_half])
    have hy_eq : y = D_q.φ (b_u i) := by rw [← D_q.right_inv y hyO, hyEq]
    have hHb : H (bPt i) = D_q.φ (b_u i) := by
      rw [hb_eq_Dq i, hH_Dq (sdToU 0 (t i)) (by
        have hsq : ‖sdToU 0 (t i)‖ ^ 2 = 2 * (t i) ^ 2 := by rw [sdToU_norm_sq]; ring
        nlinarith only [hsq, ht_pos i, ht_le i, hRcar_sq, hRcar_pos, norm_nonneg (sdToU 0 (t i))])]
      congr 1; ext k; fin_cases k <;> simp [b_u, sdToU, t'] <;> ring
    rcases hyZ with ⟨z, hz, hzEq⟩
    have hzb : z = bPt i := H.injective (hzEq.trans (hy_eq.trans hHb.symm))
    exact hb_notZ i (hzb ▸ hz)
  -- Pick `s_c i ∈ (0, 1/100)` in strictly reversed order of `t' i` avoiding collinear hits with `Z_u` and `aPt`.
  let rank : Fin n → ℕ := fun i => (Finset.univ.filter fun j : Fin n => t' i < t' j).card
  have hrank_lt : ∀ i, rank i < n := fun i => by
    have hsub : (Finset.univ.filter fun j : Fin n => t' i < t' j) ⊂ (Finset.univ : Finset (Fin n)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq => by
        have hmem : i ∈ Finset.univ.filter (fun j : Fin n => t' i < t' j) := by
          rw [hEq]; exact Finset.mem_univ i
        exact lt_irrefl _ (Finset.mem_filter.mp hmem).2⟩
    simpa [Fintype.card_fin] using Finset.card_lt_card hsub
  have hrank_anti : ∀ {i₁ i₂}, t' i₁ < t' i₂ → rank i₂ < rank i₁ := fun {i₁ i₂} hlt => by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => ?_, fun hEq => ?_⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt.trans (Finset.mem_filter.mp hj).2⟩
    · have hmem : i₂ ∈ Finset.univ.filter (fun j : Fin n => t' i₁ < t' j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hlt⟩
      rw [← hEq] at hmem
      exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
  have hsc_ex : ∀ i : Fin n, ∃ s : ℝ,
      ((rank i : ℝ) + 1) / (100 * ((n : ℝ) + 2)) < s ∧
      s < ((rank i : ℝ) + 2) / (100 * ((n : ℝ) + 2)) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, (1 - τ) • sdToU s (1 / 5) + τ • b_u i ∉ Z_u) ∧
      (∀ j : Fin n, D_q.φ (sdToU s (1 / 5)) ≠ aPt j) := fun i => by
    let lo : ℝ := ((rank i : ℝ) + 1) / (100 * ((n : ℝ) + 2))
    let hi : ℝ := ((rank i : ℝ) + 2) / (100 * ((n : ℝ) + 2))
    have hlohi : lo < hi := by
      dsimp only [lo, hi]
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    let badZ : Set ℝ := (fun u : Euc 2 => ((u 0 + u 1) / 2) * ((1 / 5 - t' i) / ((u 0 - u 1) / 2 - t' i))) '' Z_u
    let badA : Set ℝ := (fun j : Fin n => (D_q.φ_inv (aPt j) 0 + D_q.φ_inv (aPt j) 1) / 2) '' Set.univ
    have hBad_fin : (badZ ∪ badA).Finite := (hZu_fin.image _).union ((Set.toFinite _).image _)
    obtain ⟨s, hsI, hsNot⟩ := ((Set.Ioo_infinite hlohi).sdiff hBad_fin).nonempty
    refine ⟨s, hsI.1, hsI.2, fun τ hτ hmem => ?_, fun j hEq => ?_⟩
    · set u := (1 - τ) • sdToU s (1 / 5) + τ • b_u i
      have hu_s : (u 0 + u 1) / 2 = (1 - τ) * s := by
        dsimp only [u, b_u]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sdToU_apply_0, sdToU_apply_1]; ring
      have hu_d : (u 0 - u 1) / 2 = (1 - τ) * (1 / 5) + τ * t' i := by
        dsimp only [u, b_u]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sdToU_apply_0, sdToU_apply_1]; ring
      by_cases hτ1 : τ = 1
      · subst hτ1
        have hu_eq : u = b_u i := by dsimp only [u]; simp
        exact hbu_not_Zu i (hu_eq ▸ hmem)
      · have h1m_pos : 0 < 1 - τ := by
          have : τ < 1 := lt_of_le_of_ne hτ.2 hτ1
          linarith only [this]
        have hd_sub : (u 0 - u 1) / 2 - t' i = (1 - τ) * (1 / 5 - t' i) := by rw [hu_d]; ring
        have h15_pos : 0 < 1 / 5 - t' i := by linarith only [ht'_le i]
        have h5ne : 1 - 5 * t' i ≠ 0 := by linarith only [h15_pos]
        have hs_eq : ((u 0 + u 1) / 2) * ((1 / 5 - t' i) / ((u 0 - u 1) / 2 - t' i)) = s := by
          rw [hu_s, hd_sub]; field_simp [h1m_pos.ne', h15_pos.ne', h5ne]
        exact hsNot (Or.inl ⟨u, hmem, hs_eq⟩)
    · have hs_pos : 0 < s := lt_trans (by positivity) hsI.1
      have hs_lt : s < 1 / 100 := by
        have h1 : (rank i : ℝ) + 2 ≤ (n : ℝ) + 1 := by
          have hlt : rank i + 1 ≤ n := hrank_lt i
          exact_mod_cast Nat.add_le_add_right hlt 1
        have h2 : hi < 1 / 100 := by
          dsimp only [hi]
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [h1]
        exact hsI.2.trans h2
      have hcu_b2 : sdToU s (1 / 5) ∈ Metric.ball (0 : Euc 2) 2 := by
        rw [mem_ball_zero_iff]
        have hsq := sdToU_norm_sq s (1 / 5)
        nlinarith only [hsq, hs_pos, hs_lt, norm_nonneg (sdToU s (1 / 5))]
      have hinv := congrArg D_q.φ_inv hEq
      rw [D_q.left_inv _ hcu_b2] at hinv
      have hs_eq : (D_q.φ_inv (aPt j) 0 + D_q.φ_inv (aPt j) 1) / 2 = s := by
        rw [← hinv, sdToU_apply_0, sdToU_apply_1]; ring
      exact hsNot (Or.inr ⟨j, Set.mem_univ j, hs_eq⟩)
  choose s_c hsc_lo hsc_hi hLr_not_Zu hc_ne_a using hsc_ex
  have hsc_pos : ∀ i, 0 < s_c i := fun i => lt_trans (by positivity) (hsc_lo i)
  have hsc_lt : ∀ i, s_c i < 1 / 100 := fun i => by
    have h1 : (rank i : ℝ) + 2 ≤ (n : ℝ) + 1 := by
      have hlt : rank i + 1 ≤ n := hrank_lt i
      exact_mod_cast Nat.add_le_add_right hlt 1
    have h2 : ((rank i : ℝ) + 2) / (100 * ((n : ℝ) + 2)) < 1 / 100 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [h1]
    exact (hsc_hi i).trans h2
  have hsc_anti : ∀ {i₁ i₂}, t' i₁ < t' i₂ → s_c i₂ < s_c i₁ := fun {i₁ i₂} hlt => by
    have hr : (rank i₂ : ℝ) + 1 ≤ (rank i₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (hrank_anti hlt)
    have hmid : ((rank i₂ : ℝ) + 2) / (100 * ((n : ℝ) + 2)) ≤ ((rank i₁ : ℝ) + 1) / (100 * ((n : ℝ) + 2)) :=
      div_le_div_of_nonneg_right (by linarith only [hr]) (by positivity)
    exact (hsc_hi i₂).trans_le (hmid.trans (hsc_lo i₁).le)
  let c_u : Fin n → Euc 2 := fun i => sdToU (s_c i) (1 / 5)
  have hcu_le1 : ∀ i, ‖c_u i‖ ≤ 1 := fun i => by
    have hsq := sdToU_norm_sq (s_c i) (1 / 5)
    nlinarith only [hsq, hsc_pos i, hsc_lt i, norm_nonneg (c_u i)]
  have hcu_gt_fifth : ∀ i, (1 / 5 : ℝ) < ‖c_u i‖ := fun i => by
    have hsq := sdToU_norm_sq (s_c i) (1 / 5)
    nlinarith only [hsq, hsc_pos i, norm_nonneg (c_u i)]
  have hcu_inj : Function.Injective c_u := fun i₁ i₂ hEq => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (ht'_inj h)) with hlt | hgt
    · have hsa := hsc_anti hlt
      have h0 := congrArg (fun u : Euc 2 => (u 0 + u 1) / 2) hEq
      simp only [c_u, sdToU_apply_0, sdToU_apply_1] at h0; linarith only [h0, hsa]
    · have hsa := hsc_anti hgt
      have h0 := congrArg (fun u : Euc 2 => (u 0 + u 1) / 2) hEq
      simp only [c_u, sdToU_apply_0, sdToU_apply_1] at h0; linarith only [h0, hsa]
  -- Straight segments `L_i τ = (1 - τ) • c_u i + τ • b_u i` are pairwise disjoint!
  have hL_pw : ∀ {i₁ i₂ : Fin n}, i₁ ≠ i₂ →
      ∀ τ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ τ₂ ∈ Set.Icc (0 : ℝ) 1,
        (1 - τ₁) • c_u i₁ + τ₁ • b_u i₁ ≠ (1 - τ₂) • c_u i₂ + τ₂ • b_u i₂ := by
    intro i₁ i₂ hne τ₁ hτ₁ τ₂ hτ₂ hEq
    wlog hlt : t' i₁ < t' i₂ generalizing i₁ i₂ τ₁ τ₂
    · exact this hne.symm τ₂ hτ₂ τ₁ hτ₁ hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (ht'_inj h.symm)))
    have hsa : s_c i₂ < s_c i₁ := hsc_anti hlt
    have hs_eq : (1 - τ₁) * s_c i₁ = (1 - τ₂) * s_c i₂ := by
      have h := congrArg (fun u : Euc 2 => (u 0 + u 1) / 2) hEq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c_u, b_u, sdToU_apply_0, sdToU_apply_1] at h
      linarith only [h]
    have hd_eq : (1 - τ₁) * (1 / 5) + τ₁ * t' i₁ = (1 - τ₂) * (1 / 5) + τ₂ * t' i₂ := by
      have h := congrArg (fun u : Euc 2 => (u 0 - u 1) / 2) hEq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c_u, b_u, sdToU_apply_0, sdToU_apply_1] at h
      linarith only [h]
    have hlam_le : 1 - τ₁ ≤ 1 - τ₂ := by
      nlinarith only [hs_eq, hsa, hsc_pos i₁, hsc_pos i₂, hτ₁.1, hτ₁.2, hτ₂.1, hτ₂.2]
    have hdiff_id : ((1 - τ₂) * (1 / 5) + τ₂ * t' i₂) - ((1 - τ₁) * (1 / 5) + τ₁ * t' i₁) =
        τ₂ * (t' i₂ - t' i₁) + ((1 - τ₂) - (1 - τ₁)) * (1 / 5 - t' i₁) := by ring
    have h15 : 0 < 1 / 5 - t' i₁ := by linarith only [ht'_le i₁]
    by_cases hτ20 : τ₂ = 0
    · have h1m_lt : 1 - τ₁ < 1 - τ₂ := by
        rw [hτ20, sub_zero, one_mul] at hs_eq
        rw [hτ20, sub_zero]
        nlinarith only [hs_eq, hsa, hsc_pos i₁, hsc_pos i₂]
      nlinarith only [hd_eq, hdiff_id, h1m_lt, h15, hτ₂.1, hlt]
    · have hτ2_pos : 0 < τ₂ := lt_of_le_of_ne hτ₂.1 (Ne.symm hτ20)
      nlinarith only [hd_eq, hdiff_id, hτ2_pos, hlt, hlam_le, h15]
  -- Step 5: Extend `D_q` globally (`E_q`) and build annular transport `G` (`D_q.φ (c_u i) ↦ aPt i`).
  obtain ⟨E_q, hEq_cd, hEqinv_cd, _, hEq_on⟩ := sub24Prot_embeddedDisc_extend_global D_q
  let cM : Fin n → Euc 2 := fun i => D_q.φ (c_u i)
  have hcM_in : ∀ i, cM i ∈ Metric.ball (0 : Euc 2) R ∧ cM i ∉ D_outer.disc ∧ cM i ∉ Z_out := fun i => by
    have hcu_b2 : c_u i ∈ Metric.ball (0 : Euc 2) 2 := mem_ball_zero_iff.mpr (by linarith only [hcu_le1 i])
    refine ⟨hDq_sub_R (D_q.maps_to ▸ ⟨c_u i, hcu_b2, rfl⟩), fun hmem => ?_, fun hmem => ?_⟩
    · rw [hDout_disc] at hmem; rcases hmem with ⟨u, hu, huEq⟩
      have hu_b2 : u ∈ Metric.ball (0 : Euc 2) 2 := mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hu])
      have hEq := hDq_inj hu_b2 hcu_b2 huEq
      linarith only [hcu_gt_fifth i, mem_closedBall_zero_iff.mp (hEq ▸ hu)]
    · have h0 := hLr_not_Zu i 0 ⟨le_rfl, zero_le_one⟩
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
      exact h0 ⟨cM i, ⟨hmem.1, D_q.maps_to ▸ ⟨c_u i, hcu_b2, rfl⟩⟩, D_q.left_inv _ hcu_b2⟩
  have hcM_inj : Function.Injective cM := fun i₁ i₂ hEq =>
    hcu_inj (hDq_inj (mem_ball_zero_iff.mpr (by linarith only [hcu_le1 i₁]))
      (mem_ball_zero_iff.mpr (by linarith only [hcu_le1 i₂])) hEq)
  obtain ⟨G, hG_cd, hGinv_cd, hG_fix, hG_move⟩ :=
    sub24Prot_exists_diffeo_move_points_avoid_disc hR_pos D_outer hDout_sub_R hZout_fin hDout_Zout
      n cM aPt hcM_in (fun i => ⟨ha_ball i, ha_not_Dout i, fun hz => ha_not_ZH i hz.1⟩) hcM_inj ha_inj
  have hG_fix_ZH : ∀ z ∈ Z_H, G z = z := fun z hz => by
    by_cases hd : z ∈ D_outer.disc
    · exact (hG_fix z (Or.inl (Or.inl hd))).1
    · exact (hG_fix z (Or.inl (Or.inr ⟨hz, hd⟩))).1
  have hG_ball : ∀ y ∈ Metric.ball (0 : Euc 2) R, G y ∈ Metric.ball (0 : Euc 2) R := fun y hy => by
    by_contra hnot
    have h1 := (hG_fix (G y) (Or.inr hnot)).2
    rw [G.symm_apply_apply] at h1
    exact hnot (h1 ▸ hy)
  -- Step 6: Build `Φ i = H.symm ∘ G ∘ E_q ∘ A_i ∘ σ_2d i` for each `i : Fin n`!
  let τ_out : Fin n → ℝ := fun i => (1 / 5 - 18 / 51200) / (1 / 5 - t' i)
  let τ_in : Fin n → ℝ := fun i => (1 / 5 - 12 / 51200) / (1 / 5 - t' i)
  have hτ_ord : ∀ i, 0 < τ_out i ∧ τ_out i < τ_in i ∧ τ_in i < 1 := fun i => by
    have hden : 0 < 1 / 5 - t' i := by linarith only [ht'_le i]
    refine ⟨div_pos (by norm_num) hden,
      div_lt_div_of_pos_right (by norm_num) hden,
      (div_lt_one hden).mpr (by linarith only [ht'_le i])⟩
  have hΦ_each : ∀ i : Fin n, ∃ Φ : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ s, Function.Bijective (fderiv ℝ Φ s)) ∧
      Φ 0 = aPt i ∧ Φ (WithLp.toLp 2 ![(1 : ℝ), 0]) = bPt i ∧
      (∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∃ τ ∈ Set.Icc (0 : ℝ) 1,
        Φ (WithLp.toLp 2 ![s₀, 0]) = H.symm (G (D_q.φ ((1 - τ) • c_u i + τ • b_u i)))) ∧
      (∀ s₀ ∈ Set.Icc (0 : ℝ) (3 / 5),
        discCoreMap4D (Qv.Q.S.whitney l) (Φ (WithLp.toLp 2 ![s₀, 0])) ∉
          sub24NarrowClosedShellUnionC Qv (1 / 512)) ∧
      (∀ s₀ ∈ Set.Icc (2 / 5) 1,
        discCoreMap4D (Qv.Q.S.whitney l) (Φ (WithLp.toLp 2 ![s₀, 0])) ∈
          interior (sub24NarrowClosedShellUnionC Qv (1 / 256))) := fun i => by
    have hcb_ne : c_u i ≠ b_u i := fun hEq => by
      have h0 := congrArg (fun u : Euc 2 => (u 0 + u 1) / 2) hEq
      simp only [c_u, b_u, sdToU_apply_0, sdToU_apply_1] at h0
      linarith only [h0, hsc_pos i]
    obtain ⟨A, hA_cd, hAinv_cd, _, hA0, hA1, hAseg⟩ := exists_affine_seg_diffeo hcb_ne
    obtain ⟨σ, hσ_cd, hσinv_cd, hσ_mono, hσ0, hσ_a1, hσ_a2, hσ1⟩ :=
      sub24Prot_exists_reparam_two_pts (a₁ := 2 / 5) (a₂ := 3 / 5)
        (by norm_num) (by norm_num) (by norm_num)
        (hτ_ord i).1 (hτ_ord i).2.1 (hτ_ord i).2.2
    let σ2 : Euc 2 ≃ₜ Euc 2 := liftReparam2D σ
    obtain ⟨hσ2_cd, hσ2inv_cd⟩ := liftReparam2D_contDiff hσ_cd hσinv_cd
    let Φ : Euc 2 ≃ₜ Euc 2 := σ2.trans (A.trans (E_q.trans (G.trans H.symm)))
    have hΦ_cd : ContDiff ℝ ∞ Φ :=
      hHinv_cd.comp (hG_cd.comp (hEq_cd.comp (hA_cd.comp hσ2_cd)))
    have hΦinv_cd : ContDiff ℝ ∞ Φ.symm :=
      hσ2inv_cd.comp (hAinv_cd.comp (hEqinv_cd.comp (hGinv_cd.comp hH_cd)))
    have hL_le1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖(1 - τ) • c_u i + τ • b_u i‖ ≤ 1 := fun τ hτ => by
      have hbu_le1 : ‖b_u i‖ ≤ 1 := by
        have hsq : ‖b_u i‖ ^ 2 = 2 * (t' i) ^ 2 := by dsimp only [b_u]; rw [sdToU_norm_sq]; ring
        nlinarith only [hsq, ht'_pos i, ht'_le i, norm_nonneg (b_u i)]
      calc ‖(1 - τ) • c_u i + τ • b_u i‖
          ≤ ‖(1 - τ) • c_u i‖ + ‖τ • b_u i‖ := norm_add_le _ _
        _ = (1 - τ) * ‖c_u i‖ + τ * ‖b_u i‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hτ.2]),
              Real.norm_of_nonneg hτ.1]
        _ ≤ (1 - τ) * 1 + τ * 1 := by
            nlinarith only [hcu_le1 i, hbu_le1, hτ.1, hτ.2]
        _ = 1 := by ring
    have hΦ_seg : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1,
        Φ (WithLp.toLp 2 ![s₀, 0]) =
          H.symm (G (D_q.φ ((1 - σ s₀) • c_u i + (σ s₀) • b_u i))) := fun s₀ hs₀ => by
      have hστ : σ s₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hσ0 ▸ hσ_mono.monotone hs₀.1, hσ1 ▸ hσ_mono.monotone hs₀.2⟩
      change H.symm (G (E_q (A (WithLp.toLp 2 ![σ s₀, 0])))) = _
      rw [hAseg (σ s₀), hEq_on _ (hL_le1 (σ s₀) hστ)]
    have hbu_norm_le : ‖b_u i‖ ≤ R_car / 100 := by
      have hsq : ‖b_u i‖ ^ 2 = 2 * (t' i) ^ 2 := by dsimp only [b_u]; rw [sdToU_norm_sq]; ring
      nlinarith only [hsq, ht'_pos i, ht'_le i, hRcar_sq, hRcar_pos, norm_nonneg (b_u i)]
    refine ⟨Φ, hΦ_cd, hΦinv_cd, sub24Prot_diffeo_bijective_fderiv hΦ_cd hΦinv_cd, ?_, ?_, ?_, ?_, ?_⟩
    · have h0eq : (0 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), 0] := by ext k; fin_cases k <;> simp
      rw [h0eq, hΦ_seg 0 ⟨le_rfl, zero_le_one⟩, hσ0]
      simp only [sub_zero, one_smul, zero_smul, add_zero]
      exact (congrArg H.symm (hG_move i)).trans (hH_a i).2
    · rw [hΦ_seg 1 ⟨zero_le_one, le_rfl⟩, hσ1]
      simp only [sub_self, zero_smul, zero_add, one_smul]
      have hbu_Dout : D_q.φ (b_u i) ∈ D_outer.disc :=
        hDout_disc ▸ ⟨b_u i, mem_closedBall_zero_iff.mpr (by linarith only [hbu_norm_le, hRcar_lt_half]), rfl⟩
      rw [(hG_fix _ (Or.inl (Or.inl hbu_Dout))).1, hHinv_Dq _ hbu_norm_le, hb_eq_Dq i]
      congr 1; ext k; fin_cases k <;> simp [b_u, sdToU, t'] <;> ring
    · intro s₀ hs₀
      exact ⟨σ s₀, ⟨hσ0 ▸ hσ_mono.monotone hs₀.1, hσ1 ▸ hσ_mono.monotone hs₀.2⟩, hΦ_seg s₀ hs₀⟩
    · -- First half `s₀ ∈ [0, 3/5]` avoids `K_nar_in = 1 / 512`!
      intro s₀ hs₀
      have hs₀01 : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₀.1, by linarith only [hs₀.2]⟩
      rw [hΦ_seg s₀ hs₀01]
      set τ := σ s₀
      have hτ0 : 0 ≤ τ := hσ0 ▸ hσ_mono.monotone hs₀.1
      have hτ_le_in : τ ≤ τ_in i := hσ_a2 ▸ hσ_mono.monotone hs₀.2
      have hτ1 : τ ≤ 1 := hτ_le_in.trans (hτ_ord i).2.2.le
      set u := (1 - τ) • c_u i + τ • b_u i
      have hu_le1 : ‖u‖ ≤ 1 := hL_le1 τ ⟨hτ0, hτ1⟩
      have hu_b2 : u ∈ Metric.ball (0 : Euc 2) 2 := mem_ball_zero_iff.mpr (by linarith only [hu_le1])
      have hy_ball : H.symm (G (D_q.φ u)) ∈ Metric.ball (0 : Euc 2) R :=
        hHinv_ball _ (hG_ball _ (hDq_sub_R (D_q.maps_to ▸ ⟨u, hu_b2, rfl⟩)))
      have hy_le1 : ‖H.symm (G (D_q.φ u))‖ ≤ 1 := by
        linarith only [mem_ball_zero_iff.mp hy_ball, hR_hi]
      rw [hcore_eq _ hy_le1]
      by_cases hsm : ‖u‖ ≤ R_car / 100
      · have hu_Dout : D_q.φ u ∈ D_outer.disc :=
          hDout_disc ▸ ⟨u, mem_closedBall_zero_iff.mpr (by linarith only [hsm, hRcar_lt_half]), rfl⟩
        have hpt : H.symm (G (D_q.φ u)) = D_q.φ ((100 : ℝ) • u) := by
          rw [(hG_fix _ (Or.inl (Or.inl hu_Dout))).1, hHinv_Dq u hsm]
        have h100_lt2 : ‖(100 : ℝ) • u‖ < 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)]
          linarith only [hsm, hRcar_lt_half]
        have hx_core : (Qv.Q.S.whitney l).core ⟨H.symm (G (D_q.φ u)), mem_closedBall_zero_iff.mpr hy_le1⟩ =
            (Qv.Q.cornerChart l).chart.scaledEmbed (qPt ((100 : ℝ) • u)) := by
          rw [← hcore_eq _ hy_le1, hpt]
          exact hDq_eq ((100 : ℝ) • u) (mem_ball_zero_iff.mpr h100_lt2)
        have hdiff_gt : 20 / 512 < ((100 : ℝ) • u) 0 - ((100 : ℝ) • u) 1 := by
          have hd : u 0 - u 1 = 2 * ((1 - τ) * (1 / 5) + τ * t' i) := by
            dsimp only [u, c_u, b_u]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sdToU_apply_0, sdToU_apply_1]; ring
          have hden : 0 < 1 / 5 - t' i := by linarith only [ht'_le i]
          have h5ne : 1 - 5 * t' i ≠ 0 := by linarith only [hden]
          have hval : (1 - τ_in i) * (1 / 5) + τ_in i * t' i = 12 / 51200 := by
            dsimp only [τ_in]; field_simp [hden.ne', h5ne]; ring
          have hge : 12 / 51200 ≤ (1 - τ) * (1 / 5) + τ * t' i := by
            have hmono : (1 - τ_in i) * (1 / 5) + τ_in i * t' i ≤ (1 - τ) * (1 / 5) + τ * t' i := by
              nlinarith only [hτ_le_in, hden]
            linarith only [hval, hmono]
          simp only [PiLp.smul_apply, smul_eq_mul]
          linarith only [hd, hge]
        exact qPt_not_mem_narrowShell_512 Qv hLift l h100_lt2 hx_core hdiff_gt
      · push Not at hsm
        have hG_not_small : G (D_q.φ u) ∉ D_q.φ '' Metric.closedBall (0 : Euc 2) (R_car / 100) := by
          rintro ⟨v, hv, hvEq⟩
          have hv_le : ‖v‖ ≤ R_car / 100 := mem_closedBall_zero_iff.mp hv
          have hv_Dout : D_q.φ v ∈ D_outer.disc :=
            hDout_disc ▸ ⟨v, mem_closedBall_zero_iff.mpr (by linarith only [hv_le, hRcar_lt_half]), rfl⟩
          have hGeq : G (D_q.φ u) = G (D_q.φ v) := hvEq.symm.trans (hG_fix _ (Or.inl (Or.inl hv_Dout))).1.symm
          have huv : u = v := hDq_inj hu_b2 (mem_ball_zero_iff.mpr (by linarith only [hv_le, hRcar_lt_half]))
            (G.injective hGeq)
          linarith only [hsm, huv ▸ hv_le]
        have hnot_Dcar : H.symm (G (D_q.φ u)) ∉ D_car.disc := fun hmem =>
          hG_not_small (hH_img_Dcar ▸ ⟨H.symm (G (D_q.φ u)), hmem, H.apply_symm_apply _⟩)
        have hnc : (Qv.Q.S.whitney l).core ⟨H.symm (G (D_q.φ u)), mem_closedBall_zero_iff.mpr hy_le1⟩ ∉
            Qv.swarmClosedTorusCarrier l := fun hcar =>
          hnot_Dcar (hDcar_disc.symm ▸ (hCar_iff_disc _).mp hcar)
        exact not_mem_narrowShell_of_not_mem_carrier Qv hLift l hnc (1 / 512)
    · -- Second half `s₀ ∈ [2/5, 1]` lies inside `interior K_nar_out` (`1 / 256`)!
      intro s₀ hs₀
      have hs₀01 : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hs₀.1], hs₀.2⟩
      rw [hΦ_seg s₀ hs₀01]
      set τ := σ s₀
      have hτ_ge_out : τ_out i ≤ τ := hσ_a1 ▸ hσ_mono.monotone hs₀.1
      have hτ1 : τ ≤ 1 := hσ1 ▸ hσ_mono.monotone hs₀.2
      have hτ0 : 0 ≤ τ := (hτ_ord i).1.le.trans hτ_ge_out
      set u := (1 - τ) • c_u i + τ • b_u i
      have hden : 0 < 1 / 5 - t' i := by linarith only [ht'_le i]
      have h5ne : 1 - 5 * t' i ≠ 0 := by linarith only [hden]
      have hd_val_out : (1 - τ_out i) * (1 / 5) + τ_out i * t' i = 18 / 51200 := by
        dsimp only [τ_out]; field_simp [hden.ne', h5ne]; ring
      have h1m_out : 1 - τ_out i < 1 / 400 := by
        have h1 : 1 - τ_out i = (18 / 51200 - t' i) / (1 / 5 - t' i) := by
          dsimp only [τ_out]; field_simp [hden.ne', h5ne]; ring
        rw [h1, div_lt_iff₀ hden]
        linarith only [ht'_pos i, ht'_le i]
      set s_val : ℝ := (1 - τ) * s_c i
      set d_val : ℝ := (1 - τ) * (1 / 5) + τ * t' i
      have hu_sd : u = sdToU s_val d_val := by
        ext k; fin_cases k <;>
          simp [u, c_u, b_u, s_val, d_val, sdToU] <;> ring
      have hs_ge0 : 0 ≤ s_val := mul_nonneg (by linarith only [hτ1]) (hsc_pos i).le
      have hs_lt : s_val < 1 / 40000 := by
        have h1m_le : 1 - τ ≤ 1 - τ_out i := by linarith only [hτ_ge_out]
        have h1m_lt : 1 - τ < 1 / 400 := h1m_le.trans_lt h1m_out
        nlinarith only [h1m_lt, hsc_pos i, hsc_lt i, hτ1]
      have hd_pos : 0 < d_val := by
        dsimp only [d_val]
        by_cases hτ1' : τ = 1
        · rw [hτ1']; linarith only [ht'_pos i]
        · have h1m : 0 < 1 - τ := by linarith only [lt_of_le_of_ne hτ1 hτ1']
          have h2 : 0 ≤ τ * t' i := mul_nonneg hτ0 (ht'_pos i).le
          linarith only [h1m, h2]
      have hd_le : d_val ≤ 18 / 51200 := by
        have hmono : (1 - τ) * (1 / 5) + τ * t' i ≤ (1 - τ_out i) * (1 / 5) + τ_out i * t' i := by
          nlinarith only [hτ_ge_out, hden]
        dsimp only [d_val]; linarith only [hmono, hd_val_out]
      have hu_sm : ‖u‖ ≤ R_car / 100 := by
        have hsq : ‖u‖ ^ 2 = 2 * (s_val ^ 2 + d_val ^ 2) := by rw [hu_sd, sdToU_norm_sq]
        nlinarith only [hsq, hs_ge0, hs_lt, hd_pos, hd_le, hRcar_sq, hRcar_pos, norm_nonneg u]
      have hu_Dout : D_q.φ u ∈ D_outer.disc :=
        hDout_disc ▸ ⟨u, mem_closedBall_zero_iff.mpr (by linarith only [hu_sm, hRcar_lt_half]), rfl⟩
      rw [(hG_fix _ (Or.inl (Or.inl hu_Dout))).1, hHinv_Dq u hu_sm]
      set u' : Euc 2 := (100 : ℝ) • u
      have hu'_sd : u' = sdToU (100 * s_val) (100 * d_val) := by
        ext k; fin_cases k <;>
          simp [u', hu_sd, sdToU] <;> ring
      have hu'_sq : ‖u'‖ ^ 2 < 25 / 128 := by
        rw [hu'_sd, sdToU_norm_sq]
        nlinarith only [hs_ge0, hs_lt, hd_pos, hd_le]
      have hu'_b2 : u' ∈ Metric.ball (0 : Euc 2) 2 :=
        mem_ball_zero_iff.mpr (by nlinarith only [hu'_sq, norm_nonneg u'])
      rw [hDq_eq u' hu'_b2]
      refine qPt_mem_interior_narrowShell_256 Qv l hu'_sq ?_ ?_ ?_
      · rw [hu'_sd, sdToU_apply_0, sdToU_apply_1]; linarith only [hd_pos]
      · rw [hu'_sd, sdToU_apply_0, sdToU_apply_1]; linarith only [hd_le]
      · rw [hu'_sd, sdToU_apply_0]; linarith only [hs_ge0, hd_pos]
  choose Φ hΦ_cd hΦinv_cd hΦ_bij hΦ0 hΦ1 hΦ_seg hΦ_first hΦ_second using hΦ_each
  -- Step 7: Segment properties on `[0, 1]` (inside `ball 0 R \ Zl` and pairwise disjoint).
  have hseg_in : ∀ i, ∀ s₀ ∈ Set.Icc (0 : ℝ) 1,
      Φ i (WithLp.toLp 2 ![s₀, 0]) ∈ Metric.ball (0 : Euc 2) R ∧
      Φ i (WithLp.toLp 2 ![s₀, 0]) ∉ Zl := fun i s₀ hs₀ => by
    obtain ⟨τ, hτ, hEq⟩ := hΦ_seg i s₀ hs₀
    rw [hEq]
    set u := (1 - τ) • c_u i + τ • b_u i
    have hu_b2 : u ∈ Metric.ball (0 : Euc 2) 2 := by
      have hbu_le1 : ‖b_u i‖ ≤ 1 := by
        have hsq : ‖b_u i‖ ^ 2 = 2 * (t' i) ^ 2 := by dsimp only [b_u]; rw [sdToU_norm_sq]; ring
        nlinarith only [hsq, ht'_pos i, ht'_le i, norm_nonneg (b_u i)]
      have hle : ‖u‖ ≤ 1 := by
        calc ‖(1 - τ) • c_u i + τ • b_u i‖
            ≤ ‖(1 - τ) • c_u i‖ + ‖τ • b_u i‖ := norm_add_le _ _
          _ = (1 - τ) * ‖c_u i‖ + τ * ‖b_u i‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hτ.2]),
                Real.norm_of_nonneg hτ.1]
          _ ≤ (1 - τ) * 1 + τ * 1 := by nlinarith only [hcu_le1 i, hbu_le1, hτ.1, hτ.2]
          _ = 1 := by ring
      exact mem_ball_zero_iff.mpr (by linarith only [hle])
    refine ⟨hHinv_ball _ (hG_ball _ (hDq_sub_R (D_q.maps_to ▸ ⟨u, hu_b2, rfl⟩))), fun hz => ?_⟩
    have hHz : H (H.symm (G (D_q.φ u))) ∈ Z_H := ⟨_, hz, rfl⟩
    rw [H.apply_symm_apply] at hHz
    have hGeq : G (D_q.φ u) = G (G (D_q.φ u)) := (hG_fix_ZH _ hHz).symm
    have hDq_in_ZH : D_q.φ u ∈ Z_H := (G.injective hGeq).symm ▸ hHz
    exact hLr_not_Zu i τ hτ ⟨D_q.φ u, ⟨hDq_in_ZH, D_q.maps_to ▸ ⟨u, hu_b2, rfl⟩⟩, D_q.left_inv u hu_b2⟩
  have hseg_pw : ∀ {i₁ i₂ : Fin n}, i₁ ≠ i₂ →
      Disjoint (Φ i₁ '' ((fun s₀ : ℝ => (WithLp.toLp 2 ![s₀, 0] : Euc 2)) '' Set.Icc (0 : ℝ) 1))
        (Φ i₂ '' ((fun s₀ : ℝ => (WithLp.toLp 2 ![s₀, 0] : Euc 2)) '' Set.Icc (0 : ℝ) 1)) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨s₁, hs₁, rfl⟩, rfl⟩ ⟨_, ⟨s₂, hs₂, rfl⟩, hEq⟩
    obtain ⟨τ₁, hτ₁, h1⟩ := hΦ_seg i₁ s₁ hs₁
    obtain ⟨τ₂, hτ₂, h2⟩ := hΦ_seg i₂ s₂ hs₂
    have hEq' : D_q.φ ((1 - τ₁) • c_u i₁ + τ₁ • b_u i₁) = D_q.φ ((1 - τ₂) • c_u i₂ + τ₂ • b_u i₂) :=
      G.injective (H.symm.injective (h1.symm.trans (hEq.symm.trans h2)))
    have hbu_le1 : ∀ k, ‖b_u k‖ ≤ 1 := fun k => by
      have hsq : ‖b_u k‖ ^ 2 = 2 * (t' k) ^ 2 := by dsimp only [b_u]; rw [sdToU_norm_sq]; ring
      nlinarith only [hsq, ht'_pos k, ht'_le k, norm_nonneg (b_u k)]
    have hb2 : ∀ k τ, τ ∈ Set.Icc (0 : ℝ) 1 → (1 - τ) • c_u k + τ • b_u k ∈ Metric.ball (0 : Euc 2) 2 :=
      fun k τ hτ => mem_ball_zero_iff.mpr (by
        have hle : ‖(1 - τ) • c_u k + τ • b_u k‖ ≤ 1 := by
          calc ‖(1 - τ) • c_u k + τ • b_u k‖
              ≤ ‖(1 - τ) • c_u k‖ + ‖τ • b_u k‖ := norm_add_le _ _
            _ = (1 - τ) * ‖c_u k‖ + τ * ‖b_u k‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hτ.2]),
                  Real.norm_of_nonneg hτ.1]
            _ ≤ (1 - τ) * 1 + τ * 1 := by nlinarith only [hcu_le1 k, hbu_le1 k, hτ.1, hτ.2]
            _ = 1 := by ring
        linarith only [hle])
    exact hL_pw hne τ₁ hτ₁ τ₂ hτ₂ (hDq_inj (hb2 i₁ τ₁ hτ₁) (hb2 i₂ τ₂ hτ₂) hEq')
  -- Step 8: Shrink a common strip half-width `ε ∈ (0, 1 / 20)` by compactness!
  have hdisc_cont : Continuous (discCoreMap4D (Qv.Q.S.whitney l)) := by
    unfold discCoreMap4D
    exact (Qv.Q.S.whitney l).contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hK512_open : IsOpen (sub24NarrowClosedShellUnionC Qv (1 / 512))ᶜ :=
    (sub24_narrowClosedShellUnionC_isClosed Qv (1 / 512) hEx.toFull.cornerChart_lf).isOpen_compl
  have hIn_eps : ∀ i : Fin n, ∃ ε > 0,
      (∀ s : Euc 2, s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε →
        Φ i s ∈ Metric.ball (0 : Euc 2) R ∧ Φ i s ∉ Zl) ∧
      (∀ s : Euc 2, s 0 ∈ Set.Icc (-ε) (3 / 5) → |s 1| ≤ ε →
        discCoreMap4D (Qv.Q.S.whitney l) (Φ i s) ∉ sub24NarrowClosedShellUnionC Qv (1 / 512)) ∧
      (∀ s : Euc 2, s 0 ∈ Set.Icc (2 / 5) (1 + ε) → |s 1| ≤ ε →
        discCoreMap4D (Qv.Q.S.whitney l) (Φ i s) ∈
          interior (sub24NarrowClosedShellUnionC Qv (1 / 256))) := fun i => by
    obtain ⟨ε₁, hε₁, h1⟩ := exists_strip_eps_open (Φ i).continuous (zero_le_one : (0 : ℝ) ≤ 1)
      (Metric.isOpen_ball.sdiff hZl_fin.isClosed) (hseg_in i)
    obtain ⟨ε₂, hε₂, h2⟩ := exists_strip_eps_open (hdisc_cont.comp (Φ i).continuous)
      (by norm_num : (0 : ℝ) ≤ 3 / 5) hK512_open (hΦ_first i)
    obtain ⟨ε₃, hε₃, h3⟩ := exists_strip_eps_open (hdisc_cont.comp (Φ i).continuous)
      (by norm_num : (2 / 5 : ℝ) ≤ 1) isOpen_interior (hΦ_second i)
    refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun s hs0 hs1 => ?_, fun s hs0 hs1 => ?_, fun s hs0 hs1 => ?_⟩
    · have hle := min_le_left ε₁ (min ε₂ ε₃)
      exact h1 s ⟨by linarith only [hs0.1, hle], by linarith only [hs0.2, hle]⟩ (hs1.trans hle)
    · have hle : min ε₁ (min ε₂ ε₃) ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
      exact h2 s ⟨by linarith only [hs0.1, hle], by linarith only [hs0.2, hε₂]⟩ (hs1.trans hle)
    · have hle : min ε₁ (min ε₂ ε₃) ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
      exact h3 s ⟨by linarith only [hs0.1, hε₃], by linarith only [hs0.2, hle]⟩ (hs1.trans hle)
  choose εi hεi_pos hεi_in hεi_first hεi_second using hIn_eps
  -- Pairwise disjointness half-widths for every pair `p : Fin n × Fin n` with `p.1 ≠ p.2`.
  have hPw_eps : ∀ p : Fin n × Fin n, ∃ ε > 0,
      p.1 ≠ p.2 → Disjoint
        (Φ p.1 '' {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε})
        (Φ p.2 '' {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε}) := fun p => by
    by_cases hne : p.1 = p.2
    · exact ⟨1, zero_lt_one, fun h => False.elim (h hne)⟩
    · let g : ℝ → Euc 2 := fun t => WithLp.toLp 2 ![t, 0]
      have hg_cont : Continuous g := by
        have hEq : g = fun t : ℝ => t • (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) := by
          funext t; ext k; fin_cases k <;> simp [g]
        rw [hEq]; exact continuous_id.smul continuous_const
      let K₁ : Set (Euc 2) := Φ p.1 '' (g '' Set.Icc 0 1)
      let K₂ : Set (Euc 2) := Φ p.2 '' (g '' Set.Icc 0 1)
      have hK₁_cpt : IsCompact K₁ := (isCompact_Icc.image hg_cont).image (Φ p.1).continuous
      have hK₂_cpt : IsCompact K₂ := (isCompact_Icc.image hg_cont).image (Φ p.2).continuous
      have hK₁_sub : K₁ ⊆ K₂ᶜ := Set.disjoint_left.mp (hseg_pw hne)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK₁_cpt.exists_thickening_subset_open hK₂_cpt.isClosed.isOpen_compl hK₁_sub
      obtain ⟨ε₁, hε₁, h1⟩ := exists_strip_eps_open (Φ p.1).continuous (zero_le_one : (0 : ℝ) ≤ 1)
        Metric.isOpen_thickening (fun t ht =>
          Metric.self_subset_thickening (by positivity : (0 : ℝ) < δ / 2) K₁
            ⟨g t, ⟨t, ht, rfl⟩, rfl⟩)
      obtain ⟨ε₂, hε₂, h2⟩ := exists_strip_eps_open (Φ p.2).continuous (zero_le_one : (0 : ℝ) ≤ 1)
        Metric.isOpen_thickening (fun t ht =>
          Metric.self_subset_thickening (by positivity : (0 : ℝ) < δ / 2) K₂
            ⟨g t, ⟨t, ht, rfl⟩, rfl⟩)
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun _ => ?_⟩
      rw [Set.disjoint_left]
      rintro y ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hEq⟩
      have hm1 : Φ p.1 s₁ ∈ Metric.thickening (δ / 2) K₁ :=
        h1 s₁ ⟨by linarith only [hs₁.1.1, min_le_left ε₁ ε₂], by linarith only [hs₁.1.2, min_le_left ε₁ ε₂]⟩
          (hs₁.2.trans (min_le_left ε₁ ε₂))
      have hm2 : Φ p.1 s₁ ∈ Metric.thickening (δ / 2) K₂ := by
        rw [← hEq]
        exact h2 s₂ ⟨by linarith only [hs₂.1.1, min_le_right ε₁ ε₂], by linarith only [hs₂.1.2, min_le_right ε₁ ε₂]⟩
          (hs₂.2.trans (min_le_right ε₁ ε₂))
      obtain ⟨x₁, hx₁, hd1⟩ := Metric.mem_thickening_iff.mp hm1
      obtain ⟨x₂, hx₂, hd2⟩ := Metric.mem_thickening_iff.mp hm2
      have hdist : dist x₂ x₁ < δ :=
        (dist_triangle x₂ (Φ p.1 s₁) x₁).trans_lt (by rw [dist_comm x₂]; linarith only [hd1, hd2])
      exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨x₁, hx₁, hdist⟩) hx₂
  choose εp hεp_pos hεp_disj using hPw_eps
  -- Combine all finitely many `εi` and `εp` with `1 / 32 < 1 / 20`.
  let S_eps : Finset ℝ := ({(1 / 32 : ℝ)} : Finset ℝ) ∪ Finset.univ.image εi ∪ Finset.univ.image εp
  have hS_ne : S_eps.Nonempty := ⟨1 / 32, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))⟩
  let ε : ℝ := S_eps.min' hS_ne
  have hε_pos : 0 < ε := by
    have hmem := Finset.min'_mem S_eps hS_ne
    simp only [S_eps, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    dsimp only [ε, S_eps]
    rcases hmem with (h | ⟨i, hi⟩) | ⟨p, hp⟩
    · rw [h]; norm_num
    · rw [← hi]; exact hεi_pos i
    · rw [← hp]; exact hεp_pos p
  have hε_lt : ε < 1 / 20 := by
    have hle : ε ≤ 1 / 32 := Finset.min'_le S_eps (1 / 32)
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
    linarith only [hle]
  have hε_le_i : ∀ i, ε ≤ εi i := fun i =>
    Finset.min'_le S_eps (εi i)
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem εi (Finset.mem_univ i))))
  have hε_le_p : ∀ p, ε ≤ εp p := fun p =>
    Finset.min'_le S_eps (εp p)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem εp (Finset.mem_univ p)))
  refine ⟨Φ, ε, hε_pos, hε_lt, fun i => ⟨hΦ_cd i, hΦinv_cd i⟩, hΦ_bij, fun i => ⟨hΦ0 i, hΦ1 i⟩,
    fun i s hs0 hs1 => hεi_in i s ⟨by linarith only [hs0.1, hε_le_i i], by linarith only [hs0.2, hε_le_i i]⟩ (hs1.trans (hε_le_i i)),
    fun i₁ i₂ hne => (hεp_disj (i₁, i₂) hne).mono
      (Set.image_mono (s := {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε})
        (t := {s : Euc 2 | s 0 ∈ Set.Icc (-εp (i₁, i₂)) (1 + εp (i₁, i₂)) ∧ |s 1| ≤ εp (i₁, i₂)})
        fun s hs => ⟨⟨by linarith only [hs.1.1, hε_le_p (i₁, i₂)],
          by linarith only [hs.1.2, hε_le_p (i₁, i₂)]⟩, hs.2.trans (hε_le_p (i₁, i₂))⟩)
      (Set.image_mono (s := {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε})
        (t := {s : Euc 2 | s 0 ∈ Set.Icc (-εp (i₁, i₂)) (1 + εp (i₁, i₂)) ∧ |s 1| ≤ εp (i₁, i₂)})
        fun s hs => ⟨⟨by linarith only [hs.1.1, hε_le_p (i₁, i₂)],
          by linarith only [hs.1.2, hε_le_p (i₁, i₂)]⟩, hs.2.trans (hε_le_p (i₁, i₂))⟩),
    fun i s hs0 hs1 => hεi_first i s ⟨by linarith only [hs0.1, hε_le_i i], hs0.2⟩ (hs1.trans (hε_le_i i)),
    fun i s hs0 hs1 => hεi_second i s ⟨hs0.1, by linarith only [hs0.2, hε_le_i i]⟩ (hs1.trans (hε_le_i i))⟩

end TwoShellManifold

#print axioms sub24Prot_exists_twoShell_guideStrips

end Poincare4DModern.Core
