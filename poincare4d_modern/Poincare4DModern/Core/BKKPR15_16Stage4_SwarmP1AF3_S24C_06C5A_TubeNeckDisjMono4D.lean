import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTubeGlue4D

/-!
# Disjoint-Sheet Matched `tubeNeck4D` Gluing Engine (`SwarmTorusNeckDisj4D`)

Upgrades `exists_matched_tubeNeck4D_euc` (without editing any existing `.olean`!) using an
explicit `GL(2, ℝ)`-twisted guide frame `Γ(y, s) = (γ(s 0) y, s)` that normalizes BOTH
transverse end Jacobians to `A_s = A_e = I₂` simultaneously!

Because `A = I₂` at both ends:
1. No radial `exp(-M)` shrinkage factor is needed (`r_start = r_end = r`),
2. The collar transition `Θ` satisfies `‖(Θ z).1 - r • z.1‖ ≤ (1/256) * r`,
3. The neck (`1/2 ≤ ‖u‖ < 1`) is **provably disjoint** from the ENTIRE start sheet
   `H_start({r ≤ ‖u_s‖ ≤ r_H / 2} × {‖w_s‖ ≤ ρ})` and (`1/2 < ‖u‖ ≤ 1`) from the ENTIRE end sheet
   `axisL + H_end({r ≤ ‖u_e‖ ≤ r_H / 2} × {‖w_e‖ ≤ ρ})`,
4. All conclusions remain valid under uniform normal scaling `(u, v) ↦ (u, (ρ' / ρ) • v)` for
   EVERY `0 < ρ' ≤ ρ`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Helper2D

private def adj2D (M : Euc 2 →L[ℝ] Euc 2) : Euc 2 →L[ℝ] Euc 2 :=
  ((M euc2E1 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
   (M euc2E1 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight euc2E0 +
  ((-M euc2E0 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
   (M euc2E0 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight euc2E1

private lemma adj2D_val (M : Euc 2 →L[ℝ] Euc 2) (v : Euc 2) :
    adj2D M v = WithLp.toLp 2 ![M euc2E1 1 * v 0 - M euc2E1 0 * v 1,
      -M euc2E0 1 * v 0 + M euc2E0 0 * v 1] := by
  ext i; fin_cases i <;>
    simp [adj2D, euc2E0, euc2E1]

private lemma apply_adj2D_eq (M : Euc 2 →L[ℝ] Euc 2) (v : Euc 2) :
    M (adj2D M v) = det2D M • v := by
  have hde : adj2D M v = (adj2D M v 0) • euc2E0 + (adj2D M v 1) • euc2E1 := euc2_decomp _
  rw [hde, map_add, map_smul, map_smul]
  ext i; fin_cases i <;>
    simp [adj2D_val, det2D, euc2E0, euc2E1] <;> ring

private lemma adj2D_apply_eq (M : Euc 2 →L[ℝ] Euc 2) (v : Euc 2) :
    adj2D M (M v) = det2D M • v := by
  have hde : v = v 0 • euc2E0 + v 1 • euc2E1 := euc2_decomp v
  conv_lhs => rw [hde, map_add, map_smul, map_smul]
  ext i; fin_cases i <;>
    simp [adj2D_val, det2D, euc2E0, euc2E1] <;> ring

private def inv2D (M : Euc 2 →L[ℝ] Euc 2) : Euc 2 →L[ℝ] Euc 2 :=
  (det2D M)⁻¹ • adj2D M

private lemma inv2D_val (M : Euc 2 →L[ℝ] Euc 2) (v : Euc 2) :
    inv2D M v = (det2D M)⁻¹ • adj2D M v := rfl

private lemma apply_inv2D {M : Euc 2 →L[ℝ] Euc 2} (hdet : det2D M ≠ 0) (v : Euc 2) :
    M (inv2D M v) = v := by
  dsimp only [inv2D]
  rw [smul_apply, map_smul, apply_adj2D_eq, smul_smul,
    inv_mul_cancel₀ hdet, one_smul]

private lemma inv2D_apply {M : Euc 2 →L[ℝ] Euc 2} (hdet : det2D M ≠ 0) (v : Euc 2) :
    inv2D M (M v) = v := by
  dsimp only [inv2D]
  rw [smul_apply, adj2D_apply_eq, smul_smul,
    inv_mul_cancel₀ hdet, one_smul]

private lemma det2D_comp (A B : Euc 2 →L[ℝ] Euc 2) :
    det2D (A.comp B) = det2D A * det2D B := by
  have h0 : B euc2E0 = B euc2E0 0 • euc2E0 + B euc2E0 1 • euc2E1 := euc2_decomp _
  have h1 : B euc2E1 = B euc2E1 0 • euc2E0 + B euc2E1 1 • euc2E1 := euc2_decomp _
  unfold det2D
  simp only [ContinuousLinearMap.comp_apply]
  conv_lhs => rw [h0, h1, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma det2D_id : det2D (ContinuousLinearMap.id ℝ (Euc 2)) = 1 := by
  unfold det2D; simp [euc2E0, euc2E1]

private lemma det2D_inv2D {M : Euc 2 →L[ℝ] Euc 2} (hdet : det2D M ≠ 0) :
    det2D (inv2D M) = (det2D M)⁻¹ := by
  have h : M.comp (inv2D M) = ContinuousLinearMap.id ℝ (Euc 2) :=
    ContinuousLinearMap.ext (apply_inv2D hdet)
  have hd := congrArg det2D h
  rw [det2D_comp, det2D_id] at hd
  exact eq_inv_of_mul_eq_one_right hd

private lemma pairToEuc2_contDiff :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.1, p.2] : Euc 2)) := by
  have hEq : (fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.1, p.2] : Euc 2)) =
      fun p => p.1 • euc2E0 + p.2 • euc2E1 := by
    funext p; ext i; fin_cases i <;> simp [euc2E0, euc2E1]
  rw [hEq]; exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

private lemma norm_euc2ProdToEuc4_sq (a b : Euc 2) :
    ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring

private lemma norm_euc2ProdToEuc4_le (a b : Euc 2) :
    ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  have hsq := norm_euc2ProdToEuc4_sq a b
  nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]

private lemma norm_fst_le_euc4 (z : Euc4) : ‖(euc4ToEuc2Prod z).1‖ ≤ ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using
      norm_euc2ProdToEuc4_sq (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
  nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]

private lemma norm_snd_le_euc4 (z : Euc4) : ‖(euc4ToEuc2Prod z).2‖ ≤ ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using
      norm_euc2ProdToEuc4_sq (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
  nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]

private lemma contDiff_inv2D_path
    {γ : ℝ → (Euc 2 →L[ℝ] Euc 2)}
    (hγ_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => γ p.1 p.2))
    (hγ_det : ∀ x : ℝ, det2D (γ x) ≠ 0) :
    ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => inv2D (γ p.1) p.2) := by
  have hcol_cd (e : Euc 2) (i : Fin 2) : ContDiff ℝ ∞ (fun x : ℝ => γ x e i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (hγ_cd.comp (contDiff_id.prodMk contDiff_const))
  have hdet_cd : ContDiff ℝ ∞ (fun x : ℝ => det2D (γ x)) :=
    ((hcol_cd euc2E0 0).mul (hcol_cd euc2E1 1)).sub ((hcol_cd euc2E0 1).mul (hcol_cd euc2E1 0))
  have hdetinv : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => (det2D (γ p.1))⁻¹) :=
    (hdet_cd.comp contDiff_fst).inv fun p => hγ_det p.1
  have hp0 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hp1 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  have hadj0 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 =>
      γ p.1 euc2E1 1 * p.2 0 - γ p.1 euc2E1 0 * p.2 1) :=
    (((hcol_cd euc2E1 1).comp contDiff_fst).mul hp0).sub
      (((hcol_cd euc2E1 0).comp contDiff_fst).mul hp1)
  have hadj1 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 =>
      -γ p.1 euc2E0 1 * p.2 0 + γ p.1 euc2E0 0 * p.2 1) :=
    ((((hcol_cd euc2E0 1).comp contDiff_fst).neg).mul hp0).add
      (((hcol_cd euc2E0 0).comp contDiff_fst).mul hp1)
  have hadj : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => adj2D (γ p.1) p.2) := by
    have hEq : (fun p : ℝ × Euc 2 => adj2D (γ p.1) p.2) = fun p =>
        WithLp.toLp 2 ![γ p.1 euc2E1 1 * p.2 0 - γ p.1 euc2E1 0 * p.2 1,
          -γ p.1 euc2E0 1 * p.2 0 + γ p.1 euc2E0 0 * p.2 1] :=
      funext fun p => adj2D_val (γ p.1) p.2
    rw [hEq]; exact pairToEuc2_contDiff.comp (hadj0.prodMk hadj1)
  have hEq_inv : (fun p : ℝ × Euc 2 => inv2D (γ p.1) p.2) = fun p =>
      (det2D (γ p.1))⁻¹ • adj2D (γ p.1) p.2 := funext fun p => inv2D_val (γ p.1) p.2
  rw [hEq_inv]; exact hdetinv.smul hadj

private lemma exists_uniform_bound_gl2_path
    (A_s : Euc 2 →L[ℝ] Euc 2) (hdetAs : det2D A_s ≠ 0)
    (γ0 : ℝ → (Euc 2 →L[ℝ] Euc 2))
    (hγ0_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => γ0 p.1 p.2))
    (hγ0_bij : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Bijective (γ0 t)) :
    ∃ C_Γ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : Euc 2,
      ‖A_s (γ0 t v)‖ ≤ C_Γ * ‖v‖ ∧ ‖inv2D (A_s.comp (γ0 t)) v‖ ≤ C_Γ * ‖v‖ := by
  have hK_cpt : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Euc 2) 1) :=
    isCompact_Icc.prod (isCompact_sphere _ _)
  have hf1_cont : Continuous (fun p : ℝ × Euc 2 => ‖A_s (γ0 p.1 p.2)‖) :=
    (A_s.contDiff.comp hγ0_cd).continuous.norm
  have hcol0 (e : Euc 2) (i : Fin 2) : Continuous (fun t : ℝ => A_s (γ0 t e) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((A_s.contDiff.comp hγ0_cd).continuous.comp (continuous_id.prodMk continuous_const))
  have hdet0_cont : Continuous (fun t : ℝ => det2D (A_s.comp (γ0 t))) :=
    ((hcol0 euc2E0 0).mul (hcol0 euc2E1 1)).sub ((hcol0 euc2E0 1).mul (hcol0 euc2E1 0))
  have hdet0_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, det2D (A_s.comp (γ0 t)) ≠ 0 := fun t ht => by
    rw [det2D_comp]; exact mul_ne_zero hdetAs (det2D_ne_zero_of_bijective (hγ0_bij t ht))
  have hf2_cont : ContinuousOn (fun p : ℝ × Euc 2 => ‖inv2D (A_s.comp (γ0 p.1)) p.2‖)
      (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Euc 2) 1) := by
    have hinv0 : ContinuousOn (fun p : ℝ × Euc 2 => inv2D (A_s.comp (γ0 p.1)) p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Euc 2) 1) := by
      have h1 : ContinuousOn (fun p : ℝ × Euc 2 => (det2D (A_s.comp (γ0 p.1)))⁻¹)
          (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Euc 2) 1) :=
        (hdet0_cont.comp continuous_fst).continuousOn.inv₀ fun p hp => hdet0_ne p.1 hp.1
      have hp0 : Continuous (fun p : ℝ × Euc 2 => p.2 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd
      have hp1 : Continuous (fun p : ℝ × Euc 2 => p.2 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd
      have h2 : Continuous (fun p : ℝ × Euc 2 => adj2D (A_s.comp (γ0 p.1)) p.2) := by
        have hEq : (fun p : ℝ × Euc 2 => adj2D (A_s.comp (γ0 p.1)) p.2) = fun p =>
            WithLp.toLp 2 ![A_s (γ0 p.1 euc2E1) 1 * p.2 0 - A_s (γ0 p.1 euc2E1) 0 * p.2 1,
              -A_s (γ0 p.1 euc2E0) 1 * p.2 0 + A_s (γ0 p.1 euc2E0) 0 * p.2 1] :=
          funext fun p => adj2D_val (A_s.comp (γ0 p.1)) p.2
        rw [hEq]
        exact pairToEuc2_contDiff.continuous.comp
          ((((hcol0 euc2E1 1).comp continuous_fst).mul hp0 |>.sub
            (((hcol0 euc2E1 0).comp continuous_fst).mul hp1)).prodMk
           ((((hcol0 euc2E0 1).comp continuous_fst).neg.mul hp0).add
            (((hcol0 euc2E0 0).comp continuous_fst).mul hp1)))
      have hEq_inv : (fun p : ℝ × Euc 2 => inv2D (A_s.comp (γ0 p.1)) p.2) = fun p =>
          (det2D (A_s.comp (γ0 p.1)))⁻¹ • adj2D (A_s.comp (γ0 p.1)) p.2 :=
        funext fun p => inv2D_val (A_s.comp (γ0 p.1)) p.2
      rw [hEq_inv]; exact h1.smul h2.continuousOn
    exact hinv0.norm
  obtain ⟨B1, hB1⟩ := (hK_cpt.image_of_continuousOn hf1_cont.continuousOn).isBounded.subset_closedBall 0
  obtain ⟨B2, hB2⟩ := (hK_cpt.image_of_continuousOn hf2_cont).isBounded.subset_closedBall 0
  let C_Γ : ℝ := max 1 (max B1 B2)
  refine ⟨C_Γ, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  · have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : Euc 2 := ‖v‖⁻¹ • v
    have hu : u ∈ Metric.sphere (0 : Euc 2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le),
        inv_mul_cancel₀ hvp.ne']
    have hv_eq : v = ‖v‖ • u := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hvp.ne', one_smul]
    have h1 : ‖A_s (γ0 t u)‖ ≤ B1 := by
      have hm := hB1 ⟨(t, u), ⟨ht, hu⟩, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _)] at hm; exact hm
    have h2 : ‖inv2D (A_s.comp (γ0 t)) u‖ ≤ B2 := by
      have hm := hB2 ⟨(t, u), ⟨ht, hu⟩, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _)] at hm; exact hm
    have hB1C : B1 ≤ C_Γ := (le_max_left B1 B2).trans (le_max_right _ _)
    have hB2C : B2 ≤ C_Γ := (le_max_right B1 B2).trans (le_max_right _ _)
    constructor
    · conv_lhs => rw [hv_eq]
      rw [map_smul, map_smul, norm_smul, Real.norm_of_nonneg hvp.le]
      nlinarith only [h1, hB1C, hvp]
    · conv_lhs => rw [hv_eq]
      rw [map_smul, norm_smul, Real.norm_of_nonneg hvp.le]
      nlinarith only [h2, hB2C, hvp]

private def mkTwistedGuideDiffeo
    (γ : ℝ → (Euc 2 →L[ℝ] Euc 2))
    (hγ_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => γ p.1 p.2))
    (hγ_det : ∀ x : ℝ, det2D (γ x) ≠ 0) : SmoothEucDiffeo 4 :=
  let s0Of : Euc4 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM
  { toEquiv :=
      { toFun := fun z => euc2ProdToEuc4 (γ (s0Of z) (euc4FstCLM z), euc4SndCLM z)
        invFun := fun z => euc2ProdToEuc4 (inv2D (γ (s0Of z)) (euc4FstCLM z), euc4SndCLM z)
        left_inv := fun z => by
          have hf : euc4FstCLM (euc2ProdToEuc4 (γ (s0Of z) (euc4FstCLM z), euc4SndCLM z)) =
              γ (s0Of z) (euc4FstCLM z) := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hsn : euc4SndCLM (euc2ProdToEuc4 (γ (s0Of z) (euc4FstCLM z), euc4SndCLM z)) =
              euc4SndCLM z := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hs : s0Of (euc2ProdToEuc4 (γ (s0Of z) (euc4FstCLM z), euc4SndCLM z)) = s0Of z :=
            congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) hsn
          dsimp only
          rw [hs, hf, hsn, inv2D_apply (hγ_det _)]
          exact euc2ProdToEuc4_euc4ToEuc2Prod z
        right_inv := fun z => by
          have hf : euc4FstCLM (euc2ProdToEuc4 (inv2D (γ (s0Of z)) (euc4FstCLM z), euc4SndCLM z)) =
              inv2D (γ (s0Of z)) (euc4FstCLM z) := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hsn : euc4SndCLM (euc2ProdToEuc4 (inv2D (γ (s0Of z)) (euc4FstCLM z), euc4SndCLM z)) =
              euc4SndCLM z := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hs : s0Of (euc2ProdToEuc4 (inv2D (γ (s0Of z)) (euc4FstCLM z), euc4SndCLM z)) = s0Of z :=
            congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) hsn
          dsimp only
          rw [hs, hf, hsn, apply_inv2D (hγ_det _)]
          exact euc2ProdToEuc4_euc4ToEuc2Prod z }
    contDiff_toFun := euc2ProdToEuc4CLM.contDiff.comp
      ((hγ_cd.comp (s0Of.contDiff.prodMk euc4FstCLM.contDiff)).prodMk euc4SndCLM.contDiff)
    contDiff_invFun := euc2ProdToEuc4CLM.contDiff.comp
      (((contDiff_inv2D_path hγ_cd hγ_det).comp (s0Of.contDiff.prodMk euc4FstCLM.contDiff)).prodMk euc4SndCLM.contDiff) }

private lemma mkTwistedGuideDiffeo_apply
    (γ : ℝ → (Euc 2 →L[ℝ] Euc 2))
    (hγ_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => γ p.1 p.2))
    (hγ_det : ∀ x : ℝ, det2D (γ x) ≠ 0) (z : Euc4) :
    (mkTwistedGuideDiffeo γ hγ_cd hγ_det).toEquiv z =
      euc2ProdToEuc4 (γ ((euc4ToEuc2Prod z).2 0) (euc4FstCLM z), euc4SndCLM z) := rfl

private lemma mkTwistedGuideDiffeo_symm_apply
    (γ : ℝ → (Euc 2 →L[ℝ] Euc 2))
    (hγ_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => γ p.1 p.2))
    (hγ_det : ∀ x : ℝ, det2D (γ x) ≠ 0) (z : Euc4) :
    (mkTwistedGuideDiffeo γ hγ_cd hγ_det).toEquiv.symm z =
      euc2ProdToEuc4 (inv2D (γ ((euc4ToEuc2Prod z).2 0)) (euc4FstCLM z), euc4SndCLM z) := rfl

/-- Smooth global `GL(2, ℝ)`-twisted guide diffeomorphism `Γ(y, s) = (γ(s 0) y, s)` with
`γ(s₀) = A_s` for `s₀ ≤ L/4` and `γ(s₀) = A_e ∘ tgReflX2D b_q` for `s₀ ≥ 3L/4`. -/
private lemma exists_twisted_guide_frame
    {L : ℝ} (hL : 0 < L)
    (A_s A_e : Euc 2 →L[ℝ] Euc 2)
    (hAs : Function.Bijective A_s) (hAe : Function.Bijective A_e) :
    ∃ (b_q : Bool) (Γ : SmoothEucDiffeo 4),
      (∀ z : Euc4, euc4SndCLM (Γ.toEquiv z) = euc4SndCLM z) ∧
      (∀ y s : Euc 2, s 0 ≤ L / 4 →
        Γ.toEquiv (euc2ProdToEuc4 (y, s)) = euc2ProdToEuc4 (A_s y, s)) ∧
      (∀ y s : Euc 2, 3 * L / 4 ≤ s 0 →
        Γ.toEquiv (euc2ProdToEuc4 (y, s)) = euc2ProdToEuc4 (A_e (tgReflX2D b_q y), s)) ∧
      (∀ s : Euc 2, Γ.toEquiv (euc2ProdToEuc4 (0, s)) = euc2ProdToEuc4 (0, s)) ∧
      (∃ C_Γ > 0, ∀ z : Euc4, ‖euc4FstCLM (Γ.toEquiv z)‖ ≤ C_Γ * ‖euc4FstCLM z‖ ∧
        ‖euc4FstCLM (Γ.toEquiv.symm z)‖ ≤ C_Γ * ‖euc4FstCLM z‖) := by
  have hdetAs : det2D A_s ≠ 0 := det2D_ne_zero_of_bijective hAs
  have hdetAe : det2D A_e ≠ 0 := det2D_ne_zero_of_bijective hAe
  let M0 : Euc 2 →L[ℝ] Euc 2 := (inv2D A_s).comp A_e
  have hdetM0 : det2D M0 ≠ 0 := by
    rw [det2D_comp, det2D_inv2D hdetAs]
    exact mul_ne_zero (inv_ne_zero hdetAs) hdetAe
  let b_q : Bool := decide (0 < det2D M0)
  let M : Euc 2 →L[ℝ] Euc 2 := M0.comp (tgReflX2D b_q)
  have hdetM : 0 < det2D M := by
    dsimp only [M, b_q]
    rw [det2D_comp_tgReflX2D]
    by_cases h : 0 < det2D M0
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      linarith [lt_of_le_of_ne (not_lt.mp h) hdetM0]
  obtain ⟨γ0, hγ0_cd, hγ0_0, hγ0_1, hγ0_bij⟩ := exists_gl2_pos_path_to_id M hdetM
  let τ : ℝ → ℝ := fun x => Real.smoothTransition ((x / L - 1 / 4) / (1 / 2))
  have hτ_cd : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.div_const L).sub contDiff_const).div_const _)
  have hτ_mem (x : ℝ) : τ x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hτ_lo {x : ℝ} (hx : x ≤ L / 4) : τ x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by have : x / L ≤ 1 / 4 := (div_le_iff₀ hL).mpr (by linarith); linarith) (by norm_num))
  have hτ_hi {x : ℝ} (hx : 3 * L / 4 ≤ x) : τ x = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      (by have : 3 / 4 ≤ x / L := (le_div_iff₀ hL).mpr (by linarith); linarith))
  let γ : ℝ → (Euc 2 →L[ℝ] Euc 2) := fun x => A_s.comp (γ0 (τ x))
  have hγ_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => γ p.1 p.2) :=
    A_s.contDiff.comp (hγ0_cd.comp ((hτ_cd.comp contDiff_fst).prodMk contDiff_snd))
  have hγ_det (x : ℝ) : det2D (γ x) ≠ 0 := by
    rw [det2D_comp]
    exact mul_ne_zero hdetAs (det2D_ne_zero_of_bijective (hγ0_bij (τ x) (hτ_mem x)))
  have hγ_lo {x : ℝ} (hx : x ≤ L / 4) : γ x = A_s := by
    dsimp only [γ]; rw [hτ_lo hx, hγ0_0, ContinuousLinearMap.comp_id]
  have hγ_hi {x : ℝ} (hx : 3 * L / 4 ≤ x) : γ x = A_e.comp (tgReflX2D b_q) := by
    dsimp only [γ]; rw [hτ_hi hx, hγ0_1]
    ext v; simp only [M, M0, ContinuousLinearMap.comp_apply, apply_inv2D hdetAs]
  obtain ⟨C_Γ, hCΓ, hCΓ_bd⟩ := exists_uniform_bound_gl2_path A_s hdetAs γ0 hγ0_cd hγ0_bij
  refine ⟨b_q, mkTwistedGuideDiffeo γ hγ_cd hγ_det, fun z => ?_, fun y s hs => ?_, fun y s hs => ?_, fun s => ?_, C_Γ, hCΓ, fun z => ?_⟩
  · rw [mkTwistedGuideDiffeo_apply]; change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · rw [mkTwistedGuideDiffeo_apply]
    have h1 : (euc4ToEuc2Prod (euc2ProdToEuc4 (y, s))).2 0 = s 0 := by rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hf : euc4FstCLM (euc2ProdToEuc4 (y, s)) = y := by change (euc4ToEuc2Prod (euc2ProdToEuc4 (y, s))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsn : euc4SndCLM (euc2ProdToEuc4 (y, s)) = s := by change (euc4ToEuc2Prod (euc2ProdToEuc4 (y, s))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1, hf, hsn, hγ_lo hs]
  · rw [mkTwistedGuideDiffeo_apply]
    have h1 : (euc4ToEuc2Prod (euc2ProdToEuc4 (y, s))).2 0 = s 0 := by rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hf : euc4FstCLM (euc2ProdToEuc4 (y, s)) = y := by change (euc4ToEuc2Prod (euc2ProdToEuc4 (y, s))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsn : euc4SndCLM (euc2ProdToEuc4 (y, s)) = s := by change (euc4ToEuc2Prod (euc2ProdToEuc4 (y, s))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1, hf, hsn, hγ_hi hs]; rfl
  · rw [mkTwistedGuideDiffeo_apply]
    have hf : euc4FstCLM (euc2ProdToEuc4 ((0 : Euc 2), s)) = 0 := by change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, s))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsn : euc4SndCLM (euc2ProdToEuc4 ((0 : Euc 2), s)) = s := by change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, s))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hf, hsn, map_zero]
  · rw [mkTwistedGuideDiffeo_apply, mkTwistedGuideDiffeo_symm_apply]
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ≤ _ ∧ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ≤ _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact hCΓ_bd (τ ((euc4ToEuc2Prod z).2 0)) (hτ_mem _) (euc4FstCLM z)

end Helper2D

/-! ## Section 1: `A = I₂` Radial Collar Transition (`exists_idA_radial_collar_match_4d`) -/

section IdARadialMatch

set_option maxHeartbeats 800000 in
/-- Given `H : Euc4 → Euc4` `C^∞` on `ball 0 r_H` with `H 0 = 0`, `H₂(u, 0) = 0`,
`∂H₁/∂u (0) = id`, and `det2D (∂H₂/∂v (0)) > 0`, constructs a `C^∞` radial collar transition `Θ`
with NO `exp(-M)` shrinkage factor (`R_tube = r`!), satisfying `‖(Θ z).1 - r • z.1‖ ≤ (1/256) * r`
on `K_col` and `Θ(y, w) = (r • y, ρ • w)` on `‖y‖ ≤ 59/64`, `Θ(y, w) = H(r • y, ρ • w)` on
`‖y‖ ≥ 63/64`! -/
private theorem exists_idA_radial_collar_match_4d {H : Euc4 → Euc4} {r_H : ℝ} (hrH : 0 < r_H)
    (hH_cd : ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc4) r_H)) (hH0 : H 0 = 0)
    (hH2_zero : ∀ u : Euc 2, ‖u‖ < r_H →
      (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).2 = 0)
    (hA_id : euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))) =
      ContinuousLinearMap.id ℝ (Euc 2))
    (hC_det : 0 < det2D (euc4SndCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2))))))) :
    ∃ (C_bd r_max : ℝ), 0 < C_bd ∧ 0 < r_max ∧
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
                Θ (euc2ProdToEuc4 (y, w)) = euc2ProdToEuc4 (r • y, ρ • w)) ∧
              (∀ y w : Euc 2, 63 / 64 ≤ ‖y‖ → ‖y‖ < 5 / 4 → ‖w‖ < 3 / 2 →
                Θ (euc2ProdToEuc4 (y, w)) = H (euc2ProdToEuc4 (r • y, ρ • w))) ∧
              (∀ z ∈ K_col, Function.Bijective (fderiv ℝ Θ z)) ∧
              Set.InjOn Θ K_col ∧
              (∀ z ∈ K_col, ‖(euc4ToEuc2Prod z).1‖ ≤ 61 / 64 →
                (euc4ToEuc2Prod (Θ z)).1 = r • (euc4ToEuc2Prod z).1) ∧
              (∀ z ∈ K_col, ‖(euc4ToEuc2Prod (Θ z)).1 - r • (euc4ToEuc2Prod z).1‖ ≤ (1 / 256) * r ∧
                ‖(euc4ToEuc2Prod (Θ z)).2‖ ≤ C_bd * ρ) := by
  let C : Euc 2 →L[ℝ] Euc 2 :=
    euc4SndCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))))
  obtain ⟨γC, hγC_cd, hγC0, hγC1, hγC_bij⟩ := exists_gl2_pos_path_to_id C hC_det
  -- Model map `Φ(y, w) = (y, γC(ψ(‖y‖)) w)` on `{y ≠ 0}`:
  let Φ : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (euc4FstCLM z, γC (radialCollarPsi ‖euc4FstCLM z‖) (euc4SndCLM z))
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
          simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using
            norm_euc2ProdToEuc4_sq (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
          hz.2.1, hz.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hKcol_sub : K_col ⊆ U_col := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hΦ_cd : ContDiffOn ℝ ∞ Φ U_col := by
    have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) U_col :=
      euc4FstCLM.contDiff.contDiffOn.norm ℝ fun z hz =>
        norm_ne_zero_iff.mp (by change ‖(euc4ToEuc2Prod z).1‖ ≠ 0; linarith [hz.1])
    have hψ : ContDiffOn ℝ ∞ (fun z : Euc4 => radialCollarPsi ‖euc4FstCLM z‖) U_col :=
      contDiff_radialCollarPsi.comp_contDiffOn hnorm
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (euc4FstCLM.contDiff.contDiffOn.prodMk (hγC_cd.comp_contDiffOn (hψ.prodMk euc4SndCLM.contDiff.contDiffOn)))
  have hΦ_inj : Set.InjOn Φ K_col := fun z₁ _ z₂ _ hEq => by
    have h1 : euc4FstCLM z₁ = euc4FstCLM z₂ := by
      have := congrArg euc4FstCLM hEq
      simpa [Φ, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    have h2 : γC (radialCollarPsi ‖euc4FstCLM z₁‖) (euc4SndCLM z₁) =
        γC (radialCollarPsi ‖euc4FstCLM z₁‖) (euc4SndCLM z₂) := by
      have := congrArg euc4SndCLM hEq
      simpa [Φ, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, h1] using this
    have h2' : euc4SndCLM z₁ = euc4SndCLM z₂ :=
      (hγC_bij _ (radialCollarPsi_mem_Icc _)).1 h2
    calc z₁ = euc2ProdToEuc4 (euc4FstCLM z₁, euc4SndCLM z₁) := (euc2ProdToEuc4_euc4ToEuc2Prod z₁).symm
      _ = euc2ProdToEuc4 (euc4FstCLM z₂, euc4SndCLM z₂) := by rw [h1, h2']
      _ = z₂ := euc2ProdToEuc4_euc4ToEuc2Prod z₂
  have hΦ_bij : ∀ z ∈ K_col, Function.Bijective (fderiv ℝ Φ z) := fun z hz => by
    have hdiff_Φ : DifferentiableAt ℝ Φ z :=
      (hΦ_cd.contDiffAt (hUcol_open.mem_nhds (hKcol_sub hz))).differentiableAt (by simp)
    have hfst : ∀ h : Euc4, euc4FstCLM (fderiv ℝ Φ z h) = euc4FstCLM h := fun h => by
      have hc1 : HasFDerivAt (euc4FstCLM ∘ Φ) (euc4FstCLM.comp (fderiv ℝ Φ z)) z :=
        euc4FstCLM.hasFDerivAt.comp z hdiff_Φ.hasFDerivAt
      have hEq : euc4FstCLM ∘ Φ = euc4FstCLM := by
        funext x; change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hEq] at hc1
      exact congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L h) (hc1.unique euc4FstCLM.hasFDerivAt)
    have hsnd0 : ∀ w : Euc 2, euc4SndCLM (fderiv ℝ Φ z (euc2ProdToEuc4 (0, w))) =
        γC (radialCollarPsi ‖euc4FstCLM z‖) w := fun w => by
      let g : Euc 2 → Euc4 := fun v => z + euc2ProdToEuc4 (0, v)
      have hg0 : g 0 = z := by
        dsimp only [g]
        have h0 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [h0, add_zero]
      have hgd : HasFDerivAt g (euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))) 0 := by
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
          γC (radialCollarPsi ‖euc4FstCLM z‖) (euc4SndCLM z) + γC (radialCollarPsi ‖euc4FstCLM z‖) v := by
        funext v
        have hgf : euc4FstCLM (g v) = euc4FstCLM z := by
          change euc4FstCLM (z + euc2ProdToEuc4 (0, v)) = _
          rw [map_add]; change euc4FstCLM z + (euc4ToEuc2Prod (euc2ProdToEuc4 (0, v))).1 = _
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_zero]
        have hgs : euc4SndCLM (g v) = euc4SndCLM z + v := by
          change euc4SndCLM (z + euc2ProdToEuc4 (0, v)) = _
          rw [map_add]; change euc4SndCLM z + (euc4ToEuc2Prod (euc2ProdToEuc4 (0, v))).2 = _
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        simp only [Function.comp_apply, Φ, hgf, hgs, map_add]
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hc2 : HasFDerivAt (fun v : Euc 2 =>
          γC (radialCollarPsi ‖euc4FstCLM z‖) (euc4SndCLM z) + γC (radialCollarPsi ‖euc4FstCLM z‖) v)
          (γC (radialCollarPsi ‖euc4FstCLM z‖)) 0 := by
        have h1 := (hasFDerivAt_const (𝕜 := ℝ) (γC (radialCollarPsi ‖euc4FstCLM z‖) (euc4SndCLM z)) (0 : Euc 2)).fun_add
          (γC (radialCollarPsi ‖euc4FstCLM z‖)).hasFDerivAt
        rwa [zero_add] at h1
      rw [hcomp_eq] at hc1
      exact congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L w) (hc1.unique hc2)
    have hinj : Function.Injective (fderiv ℝ Φ z) := by
      rw [injective_iff_map_eq_zero]
      intro h hh
      have h1 : euc4FstCLM h = 0 := by rw [← hfst h, hh, map_zero]
      have heq : h = euc2ProdToEuc4 (0, euc4SndCLM h) := by
        calc h = euc2ProdToEuc4 (euc4ToEuc2Prod h) := (euc2ProdToEuc4_euc4ToEuc2Prod h).symm
          _ = euc2ProdToEuc4 (0, euc4SndCLM h) :=
            congrArg euc2ProdToEuc4 (Prod.ext (show (euc4ToEuc2Prod h).1 = 0 from h1) rfl)
      have h2 : γC (radialCollarPsi ‖euc4FstCLM z‖) (euc4SndCLM h) = 0 := by
        rw [← hsnd0 (euc4SndCLM h), ← heq, hh, map_zero]
      have h2' : euc4SndCLM h = 0 := (hγC_bij _ (radialCollarPsi_mem_Icc _)).1 (h2.trans (map_zero _).symm)
      rw [heq, h2']; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- C¹-stability neighborhood of `Φ` on `K_col`:
  obtain ⟨ε_stab, δ_nbhd, hε_stab, hδ_nbhd, hK1_sub, hstab⟩ :=
    exists_c1_perturbation_injOn_bij hUcol_open hKcol_cpt hKcol_sub hΦ_cd hΦ_bij hΦ_inj
  have hK1_cpt : IsCompact (Metric.cthickening δ_nbhd K_col) := hKcol_cpt.cthickening
  -- Bound on `‖fderiv (χ ∘ norm ∘ fst)‖` on `K₁` and `‖(Φ z).2‖` on `K_col`:
  let chi4 : Euc4 → ℝ := fun z => radialCollarChi ‖euc4FstCLM z‖
  have hchi4_cd : ContDiffOn ℝ ∞ chi4 U_col :=
    contDiff_radialCollarChi.comp_contDiffOn
      (euc4FstCLM.contDiff.contDiffOn.norm ℝ fun z hz =>
        norm_ne_zero_iff.mp (by change ‖(euc4ToEuc2Prod z).1‖ ≠ 0; linarith [hz.1]))
  have hchi4_fd_cont : ContinuousOn (fun z : Euc4 => ‖fderiv ℝ chi4 z‖) (Metric.cthickening δ_nbhd K_col) :=
    (hchi4_cd.continuousOn_fderiv_of_isOpen hUcol_open (by simp)).mono hK1_sub |>.norm
  obtain ⟨B_chi, hBchi⟩ := (hK1_cpt.image_of_continuousOn hchi4_fd_cont).isBounded.subset_closedBall 0
  let M_chi : ℝ := max 1 B_chi
  have hMchi_pos : 0 < M_chi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMchi_bd : ∀ z ∈ Metric.cthickening δ_nbhd K_col, ‖fderiv ℝ chi4 z‖ ≤ M_chi := fun z hz => by
    have hm := hBchi ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _)] at hm
    exact hm.trans (le_max_right _ _)
  have hΦ2_cont : ContinuousOn (fun z : Euc4 => ‖(euc4ToEuc2Prod (Φ z)).2‖) K_col :=
    (euc4SndCLM.continuous.comp_continuousOn (hΦ_cd.continuousOn.mono hKcol_sub)).norm
  obtain ⟨B_Φ2, hBΦ2⟩ := (hKcol_cpt.image_of_continuousOn hΦ2_cont).isBounded.subset_closedBall 0
  let C_bd : ℝ := max 1 B_Φ2 + 1
  have hCbd_pos : 0 < C_bd := by positivity
  have hΦ2_bd : ∀ z ∈ K_col, ‖(euc4ToEuc2Prod (Φ z)).2‖ ≤ max 1 B_Φ2 := fun z hz => by
    have hm := hBΦ2 ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _)] at hm
    exact hm.trans (le_max_right _ _)
  -- Radius `R_dom` covering `K₁` and `U_col`:
  let R_dom : ℝ := 4
  have hUcol_Rdom : U_col ⊆ Metric.closedBall (0 : Euc4) R_dom := fun z hz => by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using
        norm_euc2ProdToEuc4_sq (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
    nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2]
  -- Pick `ε_had` small enough for BOTH `C¹`-stability AND `‖·‖ ≤ 1/256`:
  let ε_had : ℝ := min (min (1 / 256) (ε_stab / (2 * (M_chi + 1)))) 1
  have hεhad_pos : 0 < ε_had := lt_min (lt_min (by norm_num) (by positivity)) zero_lt_one
  obtain ⟨r_max, hrmax_pos, hhad⟩ :=
    exists_hadamard_rescaled_c1_close hrH hH_cd hH0 hH2_zero (show (0 : ℝ) < R_dom by norm_num) hεhad_pos
  refine ⟨C_bd, r_max, hCbd_pos, hrmax_pos, fun r hr hrmax => ?_⟩
  obtain ⟨ρ_max, hρmax_pos, hρmax_le, hhad_ρ⟩ := hhad r hr hrmax
  refine ⟨ρ_max, hρmax_pos, hρmax_le, fun ρ hρ hρmax => ?_⟩
  obtain ⟨_, hHsc_cd, hHsc_close⟩ := hhad_ρ ρ hρ hρmax
  let H_sc : Euc4 → Euc4 := fun z =>
    let z' := euc2ProdToEuc4 (r • euc4FstCLM z, ρ • euc4SndCLM z)
    euc2ProdToEuc4 (r⁻¹ • euc4FstCLM (H z'), ρ⁻¹ • euc4SndCLM (H z'))
  let L_lin : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (C.comp euc4SndCLM))
  have hHsc_close' : ∀ z ∈ Metric.closedBall (0 : Euc4) R_dom,
      ‖H_sc z - L_lin z‖ < ε_had ∧ ‖fderiv ℝ H_sc z - L_lin‖ < ε_had := by
    intro z hz
    have h := hHsc_close z hz
    have hLeq : euc2ProdToEuc4CLM.comp
        (((euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
          ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))).comp euc4FstCLM).prod
        (C.comp euc4SndCLM)) = L_lin := by
      rw [hA_id]; rfl
    rwa [hLeq] at h
  -- Blend `Θ_norm(z) := Φ z + chi4 z • (H_sc z - Φ z)`:
  let Θ_norm : Euc4 → Euc4 := fun z => Φ z + chi4 z • (H_sc z - Φ z)
  let scale : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((r • euc4FstCLM).prod (ρ • euc4SndCLM))
  let Θ : Euc4 → Euc4 := fun z => scale (Θ_norm z)
  have hscale_apply (z : Euc4) : scale z = euc2ProdToEuc4 (r • (euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2) := rfl
  have hscale_bij : Function.Bijective scale := by
    let inv_s : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((r⁻¹ • euc4FstCLM).prod (ρ⁻¹ • euc4SndCLM))
    have hL1 : ∀ z, inv_s (scale z) = z := fun z => by
      dsimp only [inv_s, scale]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply]
      change euc2ProdToEuc4 (r⁻¹ • (euc4ToEuc2Prod (euc2ProdToEuc4 (r • euc4FstCLM z, ρ • euc4SndCLM z))).1,
        ρ⁻¹ • (euc4ToEuc2Prod (euc2ProdToEuc4 (r • euc4FstCLM z, ρ • euc4SndCLM z))).2) = z
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, smul_smul, inv_mul_cancel₀ hr.ne',
        inv_mul_cancel₀ hρ.ne', one_smul, one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    have hR1 : ∀ z, scale (inv_s z) = z := fun z => by
      dsimp only [inv_s, scale]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply]
      change euc2ProdToEuc4 (r • (euc4ToEuc2Prod (euc2ProdToEuc4 (r⁻¹ • euc4FstCLM z, ρ⁻¹ • euc4SndCLM z))).1,
        ρ • (euc4ToEuc2Prod (euc2ProdToEuc4 (r⁻¹ • euc4FstCLM z, ρ⁻¹ • euc4SndCLM z))).2) = z
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, smul_smul, mul_inv_cancel₀ hr.ne',
        mul_inv_cancel₀ hρ.ne', one_smul, one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    exact ⟨Function.LeftInverse.injective hL1, Function.RightInverse.surjective hR1⟩
  have hHsc_cd_U : ContDiffOn ℝ ∞ H_sc U_col :=
    hHsc_cd.mono fun z hz => Metric.closedBall_subset_ball (by norm_num : R_dom < R_dom + 1) (hUcol_Rdom hz)
  have hΘnorm_cd : ContDiffOn ℝ ∞ Θ_norm U_col :=
    hΦ_cd.add (hchi4_cd.smul (hHsc_cd_U.sub hΦ_cd))
  have hΘ_cd : ContDiffOn ℝ ∞ Θ U_col := scale.contDiff.comp_contDiffOn hΘnorm_cd
  -- Agreement `Φ = L_lin` on `‖y‖ ≥ 61/64`:
  have hΦ_eq_L : ∀ z : Euc4, 61 / 64 ≤ ‖euc4FstCLM z‖ → Φ z = L_lin z := fun z hz => by
    dsimp only [Φ, L_lin]
    rw [radialCollarPsi_eq_one hz, hγC1]; rfl
  -- `C¹`-closeness of `Θ_norm` to `Φ` on `K₁`:
  have hΘnorm_c1 : ∀ z ∈ Metric.cthickening δ_nbhd K_col,
      ‖Θ_norm z - Φ z‖ < ε_stab ∧ ‖fderiv ℝ Θ_norm z - fderiv ℝ Φ z‖ < ε_stab := by
    intro z hz
    have hzU : z ∈ U_col := hK1_sub hz
    have hzR : z ∈ Metric.closedBall (0 : Euc4) R_dom := hUcol_Rdom hzU
    by_cases h61 : ‖euc4FstCLM z‖ < 61 / 64
    · have hEv : Θ_norm =ᶠ[𝓝 z] Φ := by
        have hopen : IsOpen {x : Euc4 | ‖euc4FstCLM x‖ < 61 / 64} :=
          isOpen_lt euc4FstCLM.continuous.norm continuous_const
        filter_upwards [hopen.mem_nhds h61] with x hx
        dsimp only [Θ_norm, chi4]
        rw [radialCollarChi_eq_zero hx.le, zero_smul, add_zero]
      rw [hEv.self_of_nhds, sub_self, norm_zero, hEv.fderiv_eq, sub_self, norm_zero]
      exact ⟨hε_stab, hε_stab⟩
    · push Not at h61
      have hclose := hHsc_close' z hzR
      have hΦz : Φ z = L_lin z := hΦ_eq_L z h61
      have hdiff_eq : H_sc z - Φ z = H_sc z - L_lin z := by rw [hΦz]
      have hchi_mem := radialCollarChi_mem_Icc ‖euc4FstCLM z‖
      have hC0 : ‖Θ_norm z - Φ z‖ < ε_stab := by
        have hsub : Θ_norm z - Φ z = chi4 z • (H_sc z - L_lin z) := by
          dsimp only [Θ_norm]; rw [add_sub_cancel_left, hdiff_eq]
        rw [hsub, norm_smul, Real.norm_of_nonneg hchi_mem.1]
        have h1 : chi4 z * ‖H_sc z - L_lin z‖ ≤ 1 * ‖H_sc z - L_lin z‖ :=
          mul_le_mul_of_nonneg_right hchi_mem.2 (norm_nonneg _)
        have hε1 : ε_had ≤ ε_stab / (2 * (M_chi + 1)) := (min_le_left _ _).trans (min_le_right _ _)
        have hε2 : ε_stab / (2 * (M_chi + 1)) < ε_stab := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith [hε_stab, hMchi_pos]
        linarith [hclose.1]
      -- Derivative bound: on `‖y‖ > 61/64`, `Φ =ᶠ L_lin`; on `‖y‖ = 61/64`, `chi4 = 0` and `fderiv chi4 = 0`!
      have hC1 : ‖fderiv ℝ Θ_norm z - fderiv ℝ Φ z‖ < ε_stab := by
        have hd_Φ : DifferentiableAt ℝ Φ z :=
          (hΦ_cd.contDiffAt (hUcol_open.mem_nhds hzU)).differentiableAt (by simp)
        have hd_H : DifferentiableAt ℝ H_sc z :=
          (hHsc_cd_U.contDiffAt (hUcol_open.mem_nhds hzU)).differentiableAt (by simp)
        have hd_chi : DifferentiableAt ℝ chi4 z :=
          (hchi4_cd.contDiffAt (hUcol_open.mem_nhds hzU)).differentiableAt (by simp)
        have hfd_sub : HasFDerivAt (fun x => chi4 x • (H_sc x - Φ x))
            ((fderiv ℝ chi4 z).smulRight (H_sc z - Φ z) + chi4 z • (fderiv ℝ H_sc z - fderiv ℝ Φ z)) z :=
          (hd_chi.hasFDerivAt.smul (hd_H.hasFDerivAt.sub hd_Φ.hasFDerivAt)).congr_fderiv (add_comm _ _)
        have hfd_tot : HasFDerivAt Θ_norm
            (fderiv ℝ Φ z + ((fderiv ℝ chi4 z).smulRight (H_sc z - Φ z) +
              chi4 z • (fderiv ℝ H_sc z - fderiv ℝ Φ z))) z :=
          hd_Φ.hasFDerivAt.add hfd_sub
        rw [hfd_tot.fderiv, add_sub_cancel_left]
        by_cases hgt : 61 / 64 < ‖euc4FstCLM z‖
        · have hEvΦ : Φ =ᶠ[𝓝 z] L_lin := by
            have hopen : IsOpen {x : Euc4 | 61 / 64 < ‖euc4FstCLM x‖} :=
              isOpen_lt continuous_const euc4FstCLM.continuous.norm
            filter_upwards [hopen.mem_nhds hgt] with x hx
            exact hΦ_eq_L x hx.le
          have hfdΦ : fderiv ℝ Φ z = L_lin := by rw [hEvΦ.fderiv_eq, L_lin.fderiv]
          rw [hΦz, hfdΦ]
          have htri := norm_add_le ((fderiv ℝ chi4 z).smulRight (H_sc z - L_lin z))
            (chi4 z • (fderiv ℝ H_sc z - L_lin))
          have h1 : ‖(fderiv ℝ chi4 z).smulRight (H_sc z - L_lin z)‖ ≤ M_chi * ε_had := by
            rw [ContinuousLinearMap.norm_smulRight_apply]
            exact mul_le_mul (hMchi_bd z hz) hclose.1.le (norm_nonneg _) hMchi_pos.le
          have h2 : ‖chi4 z • (fderiv ℝ H_sc z - L_lin)‖ ≤ ε_had := by
            rw [norm_smul, Real.norm_of_nonneg hchi_mem.1]
            exact (mul_le_of_le_one_left (norm_nonneg _) hchi_mem.2).trans hclose.2.le
          have hε1 : ε_had ≤ ε_stab / (2 * (M_chi + 1)) := (min_le_left _ _).trans (min_le_right _ _)
          have hmul : (M_chi + 1) * ε_had ≤ ε_stab / 2 := by
            have := mul_le_mul_of_nonneg_left hε1 (by positivity : (0 : ℝ) ≤ M_chi + 1)
            have hden : (M_chi + 1) * (ε_stab / (2 * (M_chi + 1))) = ε_stab / 2 := by
              field_simp [(show (M_chi + 1) ≠ 0 by positivity)]
            linarith
          linarith
        · have heq61 : ‖euc4FstCLM z‖ = 61 / 64 := le_antisymm (not_lt.mp hgt) h61
          have hchi0 : chi4 z = 0 := radialCollarChi_eq_zero heq61.le
          -- `fderiv ℝ chi4 z = 0` because `chi4 ≥ 0` and `chi4 z = 0` (local minimum)!
          have hmin : IsLocalMin chi4 z :=
            Filter.Eventually.of_forall fun x => by
              rw [hchi0]; exact (radialCollarChi_mem_Icc _).1
          have hfd_chi0 : fderiv ℝ chi4 z = 0 := hmin.fderiv_eq_zero
          have hzero : (0 : ℝ) • (fderiv ℝ H_sc z - fderiv ℝ Φ z) = 0 := by ext v; simp
          rw [hchi0, hfd_chi0, ContinuousLinearMap.zero_smulRight, hzero, add_zero, norm_zero]
          exact hε_stab
      exact ⟨hC0, hC1⟩
  obtain ⟨hΘnorm_inj, hΘnorm_bij⟩ := hstab Θ_norm hΘnorm_cd hΘnorm_c1
  refine ⟨Θ, hΘ_cd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y w hy1 hy2 hw
    have hpsi0 : radialCollarPsi ‖y‖ = 0 := radialCollarPsi_eq_zero hy2
    have hchi0 : radialCollarChi ‖y‖ = 0 := radialCollarChi_eq_zero (by linarith)
    dsimp only [Θ, Θ_norm, chi4, Φ]
    have hf : euc4FstCLM (euc2ProdToEuc4 (y, w)) = y := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (y, w))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hs : euc4SndCLM (euc2ProdToEuc4 (y, w)) = w := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (y, w))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hf, hs, hchi0, zero_smul, add_zero, hpsi0, hγC0, ContinuousLinearMap.id_apply, hscale_apply,
      euc4ToEuc2Prod_euc2ProdToEuc4]
  · intro y w hy1 hy2 hw
    have hchi1 : radialCollarChi ‖y‖ = 1 := radialCollarChi_eq_one hy1
    dsimp only [Θ, Θ_norm, chi4, H_sc]
    have hf : euc4FstCLM (euc2ProdToEuc4 (y, w)) = y := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (y, w))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hs : euc4SndCLM (euc2ProdToEuc4 (y, w)) = w := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (y, w))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hf, hs, hchi1, one_smul, add_sub_cancel, hscale_apply, euc4ToEuc2Prod_euc2ProdToEuc4,
      smul_smul, smul_smul, mul_inv_cancel₀ hr.ne', mul_inv_cancel₀ hρ.ne', one_smul, one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod _
  · intro z hz
    have hfd : fderiv ℝ Θ z = scale.comp (fderiv ℝ Θ_norm z) :=
      (scale.hasFDerivAt.comp z ((hΘnorm_cd.contDiffAt (hUcol_open.mem_nhds (hKcol_sub hz))).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hfd]
    exact hscale_bij.comp (hΘnorm_bij z hz)
  · intro z₁ hz₁ z₂ hz₂ hEq
    exact hΘnorm_inj hz₁ hz₂ (hscale_bij.1 hEq)
  · intro z hz hle
    have hchi0 : radialCollarChi ‖euc4FstCLM z‖ = 0 := radialCollarChi_eq_zero hle
    dsimp only [Θ, Θ_norm, chi4]
    rw [hchi0, zero_smul, add_zero, hscale_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    change r • (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  · intro z hz
    have hzU : z ∈ U_col := hKcol_sub hz
    have hzR : z ∈ Metric.closedBall (0 : Euc4) R_dom := hUcol_Rdom hzU
    dsimp only [Θ]
    rw [hscale_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    constructor
    · by_cases h61 : ‖euc4FstCLM z‖ ≤ 61 / 64
      · have hchi0 : radialCollarChi ‖euc4FstCLM z‖ = 0 := radialCollarChi_eq_zero h61
        have hfst_eq : (euc4ToEuc2Prod (Θ_norm z)).1 = (euc4ToEuc2Prod z).1 := by
          dsimp only [Θ_norm, chi4]
          rw [hchi0, zero_smul, add_zero]
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
        rw [hfst_eq, sub_self, norm_zero]; positivity
      · push Not at h61
        have hclose := (hHsc_close' z hzR).1
        have hΦz : Φ z = L_lin z := hΦ_eq_L z h61.le
        have hchi_mem := radialCollarChi_mem_Icc ‖euc4FstCLM z‖
        have hsub : (euc4ToEuc2Prod (Θ_norm z)).1 - (euc4ToEuc2Prod z).1 =
            chi4 z • (euc4ToEuc2Prod (H_sc z - L_lin z)).1 := by
          have h1 : Θ_norm z - Φ z = chi4 z • (H_sc z - L_lin z) := by
            dsimp only [Θ_norm]; rw [add_sub_cancel_left, hΦz]
          have h2 : (euc4ToEuc2Prod (Φ z)).1 = (euc4ToEuc2Prod z).1 := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
          calc (euc4ToEuc2Prod (Θ_norm z)).1 - (euc4ToEuc2Prod z).1
              = euc4FstCLM (Θ_norm z - Φ z) := by rw [map_sub]; exact congrArg _ h2.symm
            _ = euc4FstCLM (chi4 z • (H_sc z - L_lin z)) := by rw [h1]
            _ = chi4 z • (euc4ToEuc2Prod (H_sc z - L_lin z)).1 := by rw [map_smul]; rfl
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, hsub, norm_smul,
          Real.norm_of_nonneg hchi_mem.1]
        have hε256 : ε_had ≤ 1 / 256 := (min_le_left _ _).trans (min_le_left _ _)
        have h1 : chi4 z * ‖(euc4ToEuc2Prod (H_sc z - L_lin z)).1‖ ≤ 1 / 256 :=
          (mul_le_of_le_one_left (norm_nonneg _) hchi_mem.2).trans
            ((norm_fst_le_euc4 _).trans (hclose.le.trans hε256))
        nlinarith [hr]
    · rw [norm_smul, Real.norm_of_nonneg hρ.le]
      have h2 : ‖(euc4ToEuc2Prod (Θ_norm z)).2‖ ≤ C_bd := by
        by_cases h61 : ‖euc4FstCLM z‖ ≤ 61 / 64
        · have hchi0 : radialCollarChi ‖euc4FstCLM z‖ = 0 := radialCollarChi_eq_zero h61
          have hsnd_eq : (euc4ToEuc2Prod (Θ_norm z)).2 = (euc4ToEuc2Prod (Φ z)).2 := by
            dsimp only [Θ_norm, chi4]; rw [hchi0, zero_smul, add_zero]
          rw [hsnd_eq]; linarith [hΦ2_bd z hz]
        · push Not at h61
          have hclose := (hHsc_close' z hzR).1
          have hΦz : Φ z = L_lin z := hΦ_eq_L z h61.le
          have hchi_mem := radialCollarChi_mem_Icc ‖euc4FstCLM z‖
          have htri : ‖(euc4ToEuc2Prod (Θ_norm z)).2‖ ≤
              ‖(euc4ToEuc2Prod (Φ z)).2‖ + ‖(euc4ToEuc2Prod (Θ_norm z - Φ z)).2‖ := by
            have : (euc4ToEuc2Prod (Θ_norm z)).2 =
                (euc4ToEuc2Prod (Φ z)).2 + (euc4ToEuc2Prod (Θ_norm z - Φ z)).2 := by
              change euc4SndCLM (Θ_norm z) = euc4SndCLM (Φ z) + euc4SndCLM (Θ_norm z - Φ z)
              rw [map_sub]; abel
            rw [this]; exact norm_add_le _ _
          have hdiff : ‖(euc4ToEuc2Prod (Θ_norm z - Φ z)).2‖ ≤ 1 := by
            have h1 : Θ_norm z - Φ z = chi4 z • (H_sc z - L_lin z) := by
              dsimp only [Θ_norm]; rw [add_sub_cancel_left, hΦz]
            rw [h1]
            have h2' : (euc4ToEuc2Prod (chi4 z • (H_sc z - L_lin z))).2 =
                chi4 z • (euc4ToEuc2Prod (H_sc z - L_lin z)).2 := by
              change euc4SndCLM (chi4 z • (H_sc z - L_lin z)) = _; rw [map_smul]; rfl
            rw [h2', norm_smul, Real.norm_of_nonneg hchi_mem.1]
            exact (mul_le_of_le_one_left (norm_nonneg _) hchi_mem.2).trans
              ((norm_snd_le_euc4 _).trans (hclose.le.trans (min_le_right _ _)))
          linarith [hΦ2_bd z hz]
      nlinarith [hρ]

/-- Local injectivity and quantitative radial lower bound for a flat-core `A = I₂` germ `H`:
on a small ball `ball 0 r_small`, `H` is injective and satisfies
`‖(H(u, w)).1 - u‖ ≤ (1/512) * ‖u‖ + C_H * ‖w‖` and `‖(H(u, w)).2‖ ≤ C_H * ‖w‖`. -/
private lemma exists_idA_germ_local_bounds {H : Euc4 → Euc4} {r_H : ℝ} (hrH : 0 < r_H)
    (hH_cd : ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc4) r_H)) (hH0 : H 0 = 0)
    (hH2_zero : ∀ u : Euc 2, ‖u‖ < r_H →
      (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).2 = 0)
    (hA_id : euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))) =
      ContinuousLinearMap.id ℝ (Euc 2))
    (hC_bij : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2))))))) :
    ∃ (r_small C_H : ℝ), 0 < r_small ∧ r_small < r_H / 2 ∧ 0 < C_H ∧
      Set.InjOn H (Metric.ball (0 : Euc4) r_small) ∧
      (∀ u w : Euc 2, ‖u‖ < r_small → ‖w‖ < r_small →
        ‖(euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, w)))).1 - u‖ ≤ (1 / 512) * ‖u‖ + C_H * ‖w‖ ∧
        ‖(euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, w)))).2‖ ≤ C_H * ‖w‖) := by
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let ι₂ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
  have hH_at0 : DifferentiableAt ℝ H 0 :=
    (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).differentiableAt (by simp)
  -- `fderiv ℝ H 0` is upper-block-triangular with diagonal `(I₂, C)`, hence bijective:
  have hH_bij0 : Function.Bijective (fderiv ℝ H 0) := by
    have hsnd_i1 : euc4SndCLM.comp ((fderiv ℝ H 0).comp ι₁) = 0 := by
      have hg : (fun u : Euc 2 => euc4SndCLM (H (ι₁ u))) =ᶠ[𝓝 (0 : Euc 2)] (fun _ => (0 : Euc 2)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self hrH)] with u hu
        exact hH2_zero u (mem_ball_zero_iff.mp hu)
      have h1 : HasFDerivAt (fun u : Euc 2 => euc4SndCLM (H (ι₁ u)))
          (euc4SndCLM.comp ((fderiv ℝ H 0).comp ι₁)) 0 := by
        have hh : HasFDerivAt H (fderiv ℝ H 0) (ι₁ 0) := by simpa only [map_zero] using hH_at0.hasFDerivAt
        exact euc4SndCLM.hasFDerivAt.comp 0 (hh.comp 0 ι₁.hasFDerivAt)
      have h2 : HasFDerivAt (fun u : Euc 2 => euc4SndCLM (H (ι₁ u))) 0 0 :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : Euc 2) (0 : Euc 2)).congr_of_eventuallyEq hg
      exact h1.unique h2
    have hinj : Function.Injective (fderiv ℝ H 0) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hdec : v = ι₁ (euc4FstCLM v) + ι₂ (euc4SndCLM v) := by
        change v = euc2ProdToEuc4 (euc4FstCLM v, 0) + euc2ProdToEuc4 (0, euc4SndCLM v)
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]
      have hs : euc4SndCLM (fderiv ℝ H 0 (ι₁ (euc4FstCLM v))) = 0 := by
        have := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L (euc4FstCLM v)) hsnd_i1
        simpa using this
      have h2 : euc4SndCLM (fderiv ℝ H 0 (ι₂ (euc4SndCLM v))) = 0 := by
        have := congrArg euc4SndCLM hv
        rw [hdec, map_add, map_add, hs, zero_add] at this
        simpa using this
      have hv2 : euc4SndCLM v = 0 := hC_bij.1 (h2.trans (map_zero _).symm)
      rw [hv2, map_zero, add_zero] at hdec
      have h1 : euc4FstCLM (fderiv ℝ H 0 (ι₁ (euc4FstCLM v))) = euc4FstCLM v :=
        congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L (euc4FstCLM v)) hA_id
      have hv1 : euc4FstCLM v = 0 := by rw [← h1, ← hdec, hv, map_zero]
      rw [hdec, hv1, map_zero]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Local injectivity via strict derivative at `0`:
  let e0 : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ H 0)
    (LinearMap.ker_eq_bot.mpr hH_bij0.1) (LinearMap.range_eq_top.mpr hH_bij0.2)
  have hsf : HasStrictFDerivAt H (e0 : Euc4 →L[ℝ] Euc4) 0 :=
    (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).hasStrictFDerivAt (by simp)
  let loc := hsf.toOpenPartialHomeomorph H
  obtain ⟨r_inj, hrinj_pos, hrinj_sub⟩ :=
    Metric.isOpen_iff.mp loc.open_source 0 hsf.mem_toOpenPartialHomeomorph_source
  -- `g(u) = (H(u, 0)).1 - u` has `fderiv g 0 = 0`, so `‖fderiv g u‖ ≤ 1/512` on `ball 0 r_g`:
  let g : Euc 2 → Euc 2 := fun u => euc4FstCLM (H (ι₁ u)) - u
  have hg_cd : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc 2) r_H) := by
    have hι1_maps : ∀ u ∈ Metric.ball (0 : Euc 2) r_H, ι₁ u ∈ Metric.ball (0 : Euc4) r_H := fun u hu => by
      rw [mem_ball_zero_iff] at hu ⊢
      change ‖euc2ProdToEuc4 (u, 0)‖ < r_H
      have hsq := norm_euc2ProdToEuc4_sq u 0; simp at hsq
      nlinarith [norm_nonneg (euc2ProdToEuc4 (u, (0 : Euc 2))), norm_nonneg u]
    exact (euc4FstCLM.contDiff.comp_contDiffOn (hH_cd.comp ι₁.contDiff.contDiffOn hι1_maps)).sub contDiffOn_id
  have hg0 : g 0 = 0 := by dsimp only [g]; rw [map_zero, hH0, map_zero, sub_zero]
  have hfg0 : fderiv ℝ g 0 = 0 := by
    have h1 : HasFDerivAt (fun u : Euc 2 => euc4FstCLM (H (ι₁ u)))
        (euc4FstCLM.comp ((fderiv ℝ H 0).comp ι₁)) 0 := by
      have hh : HasFDerivAt H (fderiv ℝ H 0) (ι₁ 0) := by simpa only [map_zero] using hH_at0.hasFDerivAt
      exact euc4FstCLM.hasFDerivAt.comp 0 (hh.comp 0 ι₁.hasFDerivAt)
    have h2 : HasFDerivAt g (ContinuousLinearMap.id ℝ (Euc 2) - ContinuousLinearMap.id ℝ (Euc 2)) 0 := by
      rw [hA_id] at h1; exact h1.sub (hasFDerivAt_id 0)
    rw [sub_self] at h2; exact h2.fderiv
  have hfg_cont : ContinuousAt (fderiv ℝ g) 0 :=
    (hg_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).continuousAt
      (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))
  obtain ⟨r_g, hrg_pos, hrg_bd⟩ := Metric.continuousAt_iff.mp hfg_cont (1 / 512) (by norm_num)
  -- Uniform derivative bound `C_H` on `closedBall 0 (r_H / 2)`:
  have hfdH_cont : ContinuousOn (fun z : Euc4 => ‖fderiv ℝ H z‖) (Metric.closedBall (0 : Euc4) (r_H / 2)) :=
    ((hH_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).mono
      (Metric.closedBall_subset_ball (half_lt_self hrH))).norm
  obtain ⟨B_H, hBH⟩ :=
    ((isCompact_closedBall (0 : Euc4) (r_H / 2)).image_of_continuousOn hfdH_cont).isBounded.subset_closedBall 0
  let C_H : ℝ := max 1 B_H
  have hCH_pos : 0 < C_H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let r_small : ℝ := min (min r_inj r_g) (r_H / 4)
  have hrsmall_pos : 0 < r_small := lt_min (lt_min hrinj_pos hrg_pos) (by positivity)
  have hrsmall_lt : r_small < r_H / 2 := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨r_small, C_H, hrsmall_pos, hrsmall_lt, hCH_pos, ?_, ?_⟩
  · exact loc.injOn.mono (fun z hz => hrinj_sub (Metric.ball_subset_ball
      ((min_le_left _ _).trans (min_le_left _ _)) hz))
  · intro u w hu hw
    have hu_g : u ∈ Metric.ball (0 : Euc 2) r_g :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) (mem_ball_zero_iff.mpr hu)
    have hgu : ‖g u‖ ≤ (1 / 512) * ‖u‖ := by
      have hconv := convex_ball (0 : Euc 2) (min r_g r_H)
      have hmem_u : u ∈ Metric.ball (0 : Euc 2) (min r_g r_H) :=
        mem_ball_zero_iff.mpr (lt_min (mem_ball_zero_iff.mp hu_g) (hu.trans (hrsmall_lt.trans (half_lt_self hrH))))
      have hmem_0 : (0 : Euc 2) ∈ Metric.ball (0 : Euc 2) (min r_g r_H) :=
        mem_ball_self (lt_min hrg_pos hrH)
      have hdiff_on : ∀ x ∈ Metric.ball (0 : Euc 2) (min r_g r_H), DifferentiableWithinAt ℝ g (Metric.ball 0 (min r_g r_H)) x :=
        fun x hx => ((hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.ball_subset_ball (min_le_right _ _) hx))).differentiableAt (by simp)).differentiableWithinAt
      have hbd_on : ∀ x ∈ Metric.ball (0 : Euc 2) (min r_g r_H), ‖fderivWithin ℝ g (Metric.ball 0 (min r_g r_H)) x‖ ≤ 1 / 512 := by
        intro x hx
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
        have hx' : dist x 0 < r_g := (mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hx))
        have hd := hrg_bd hx'
        rw [hfg0, dist_zero_right] at hd; exact hd.le
      have hmv := hconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff_on hbd_on hmem_0 hmem_u
      rwa [hg0, sub_zero, sub_zero] at hmv
    -- Lipschitz bound `‖H(u, w) - H(u, 0)‖ ≤ C_H * ‖w‖`:
    have hlip : ‖H (euc2ProdToEuc4 (u, w)) - H (euc2ProdToEuc4 (u, 0))‖ ≤ C_H * ‖w‖ := by
      have hconv := convex_ball (0 : Euc4) (r_H / 2)
      have hmem1 : euc2ProdToEuc4 (u, w) ∈ Metric.ball (0 : Euc4) (r_H / 2) := by
        rw [mem_ball_zero_iff]
        exact (norm_euc2ProdToEuc4_le u w).trans_lt (by linarith [min_le_right (min r_inj r_g) (r_H / 4)])
      have hmem0 : euc2ProdToEuc4 (u, 0) ∈ Metric.ball (0 : Euc4) (r_H / 2) := by
        rw [mem_ball_zero_iff]
        exact (norm_euc2ProdToEuc4_le u 0).trans_lt (by simp; linarith [min_le_right (min r_inj r_g) (r_H / 4)])
      have hdiff_on : ∀ x ∈ Metric.ball (0 : Euc4) (r_H / 2),
          DifferentiableWithinAt ℝ H (Metric.ball 0 (r_H / 2)) x := fun x hx =>
        ((hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.ball_subset_ball (half_lt_self hrH).le hx))).differentiableAt (by simp)).differentiableWithinAt
      have hbd_on : ∀ x ∈ Metric.ball (0 : Euc4) (r_H / 2), ‖fderivWithin ℝ H (Metric.ball 0 (r_H / 2)) x‖ ≤ C_H := by
        intro x hx
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
        have hm := hBH ⟨x, Metric.ball_subset_closedBall hx, rfl⟩
        rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _)] at hm
        exact hm.trans (le_max_right _ _)
      have hmv := hconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff_on hbd_on hmem0 hmem1
      have hdist : ‖euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u, 0)‖ = ‖w‖ := by
        have hsub : euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, w) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub]
        have hsq := norm_euc2ProdToEuc4_sq 0 w; simp at hsq
        nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), w)), norm_nonneg w]
      rwa [hdist] at hmv
    have h2zero : (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).2 = 0 :=
      hH2_zero u (hu.trans (hrsmall_lt.trans (half_lt_self hrH)))
    constructor
    · have htri : ‖(euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, w)))).1 - u‖ ≤
          ‖(euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, w)) - H (euc2ProdToEuc4 (u, 0)))).1‖ + ‖g u‖ := by
        have heq : (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, w)))).1 - u =
            (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, w)) - H (euc2ProdToEuc4 (u, 0)))).1 + g u := by
          change euc4FstCLM (H (euc2ProdToEuc4 (u, w))) - u =
            euc4FstCLM (H (euc2ProdToEuc4 (u, w)) - H (euc2ProdToEuc4 (u, 0))) +
              (euc4FstCLM (H (euc2ProdToEuc4 (u, 0))) - u)
          rw [map_sub]; abel
        rw [heq]; exact norm_add_le _ _
      linarith [norm_fst_le_euc4 (H (euc2ProdToEuc4 (u, w)) - H (euc2ProdToEuc4 (u, 0))), hlip, hgu]
    · have heq : (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, w)))).2 =
          (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, w)) - H (euc2ProdToEuc4 (u, 0)))).2 := by
        change euc4SndCLM (H _) = euc4SndCLM (H _ - H _)
        rw [map_sub, show euc4SndCLM (H (euc2ProdToEuc4 (u, 0))) = 0 from h2zero, sub_zero]
      rw [heq]
      exact (norm_snd_le_euc4 _).trans hlip

end IdARadialMatch

/-! ## Section 2: Upgraded Disjoint-Sheet Matched `tubeNeck4D` Theorem -/

section DisjointMatchedTubeNeck

set_option maxHeartbeats 2500000 in
/-- **Upgraded Disjoint-Sheet Matched `tubeNeck4D` Engine (`exists_matched_tubeNeck4D_disj`)**:
Given transverse germs `H_start`, `H_end` on `ball 0 r_H` whose zero sections avoid `{y = 0}` away
from `0`, constructs `b_q, sgnV1`, common radius `r ≤ min r_start_max r_end_max`, normal width `ρ`,
`wScale`, and a smooth globally injective chart `φ_euc` on `U_tube` with ALL 5 matched-collar &
thin-box properties of `exists_matched_tubeNeck4D_euc` **PLUS**:
6. **Start-sheet disjointness**: for `1/2 ≤ ‖u‖ < 1`, `‖v‖ ≤ 1`, `r ≤ ‖u_s‖ ≤ r_H / 2`, `‖w_s‖ ≤ ρ`:
   `φ_euc (tubeNeck4D 1 L wScale (u, v)) ≠ H_start (u_s, w_s)`!
7. **End-sheet disjointness**: for `1/2 < ‖u‖ ≤ 1`, `‖v‖ ≤ 1`, `r ≤ ‖u_e‖ ≤ r_H / 2`, `‖w_e‖ ≤ ρ`:
   `φ_euc (tubeNeck4D 1 L wScale (u, v)) ≠ axisL + H_end (u_e, w_e)`! -/
private lemma s24c_06c5_tubeS0_half : tubeS0 (1 / 2) = tubeHeight / 2 := by
  have hconst := is_const_of_deriv_eq_zero
    (f := fun x => tubeS0 (1 - x) + tubeS0 x)
    (fun s => (((hasDerivAt_tubeS0 (1 - s)).comp s ((hasDerivAt_const s 1).sub (hasDerivAt_id s))).add
      (hasDerivAt_tubeS0 s)).differentiableAt)
    (fun s => by
      have h1 : HasDerivAt (fun x => tubeS0 (1 - x)) ((Real.sin (tubeAngle (1 - s))) * (0 - 1)) s :=
        (hasDerivAt_tubeS0 (1 - s)).comp s ((hasDerivAt_const s 1).sub (hasDerivAt_id s))
      have h2 : HasDerivAt (fun x => tubeS0 (1 - x) + tubeS0 x)
          ((Real.sin (tubeAngle (1 - s))) * (0 - 1) + Real.sin (tubeAngle s)) s :=
        h1.add (hasDerivAt_tubeS0 s)
      rw [h2.deriv, tubeAngle_symm, Real.sin_pi_sub]; ring)
  have h0 := hconst (1 / 2) 0
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [hhalf, sub_zero, tubeS0_zero, add_zero] at h0
  change tubeS0 (1 / 2) + tubeS0 (1 / 2) = tubeHeight at h0
  linarith only [h0]

private lemma tg_euc2ProdToEuc4_zero : euc2ProdToEuc4 (0, 0) = (0 : Euc4) :=
  map_zero euc2ProdToEuc4CLM

private lemma s24c_euc2_norm_le_abs_sum (v : Euc 2) : ‖v‖ ≤ |v 0| + |v 1| := by
  have hsq' : ‖v‖ ^ 2 = |v 0| ^ 2 + |v 1| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hprod : 0 ≤ |v 0| * |v 1| := mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))
  have hle : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by nlinarith only [hsq', hprod]
  nlinarith only [hle, norm_nonneg v, abs_nonneg (v 0), abs_nonneg (v 1)]

private theorem swarm_small_remainder_diffeo_2d (w : Euc 2 → Euc 2)
    (hw : ContDiff ℝ ∞ w) (hD : ∀ x, ‖fderiv ℝ w x‖ ≤ 1 / 2) :
    Function.Bijective (fun x => x + w x) ∧ (∀ x, Function.Bijective (fderiv ℝ (fun z => z + w z) x)) := by
  have hLip (x y : Euc 2) : ‖w x - w y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (f := w) (s := Set.univ) (C := 1 / 2)
      (fun x _ => hw.differentiable (by simp) x) (fun x _ => hD x)
      convex_univ (mem_univ y) (mem_univ x)
  have hInj : Function.Injective (fun x => x + w x) := fun x y heq => by
    have hsub : x - y = w y - w x := sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using heq)
    have h := hLip y x
    rw [← hsub, norm_sub_rev y x] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x - y)]))
  have hSurj : Function.Surjective (fun y => y + w y) := fun y => by
    let T : Euc 2 → Euc 2 := fun z => y - w z
    have hT : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T := by
      refine ⟨show (1 / 2 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
      change dist (y - w x) (y - w z) ≤ (1 / 2 : ℝ) * dist x z
      rw [dist_eq_norm, dist_eq_norm, show (y - w x) - (y - w z) = w z - w x by abel]
      exact (hLip z x).trans (by rw [norm_sub_rev])
    obtain ⟨z, hz, -, -⟩ := hT.exists_fixedPoint 0 (by simp)
    refine ⟨z, ?_⟩
    have he := congrArg (fun u : Euc 2 => u + w z) (show y - w z = z from hz)
    simpa only [sub_add_cancel] using he.symm
  refine ⟨⟨hInj, hSurj⟩, fun x => ?_⟩
  have hDeriv : fderiv ℝ (fun z => z + w z) x = ContinuousLinearMap.id ℝ (Euc 2) + fderiv ℝ w x :=
    ((hasFDerivAt_id x).add (hw.differentiable (by simp) x).hasFDerivAt).fderiv
  have hI : Function.Injective (fderiv ℝ (fun z => z + w z) x) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hDeriv, add_apply, ContinuousLinearMap.id_apply] at hv
    have hn : ‖v‖ = ‖fderiv ℝ w x v‖ := by
      conv_lhs => rw [eq_neg_of_add_eq_zero_left hv]; rw [norm_neg]
    have h := (ContinuousLinearMap.le_opNorm (fderiv ℝ w x) v).trans
      (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg v))
    rw [← hn] at h
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  exact ⟨hI, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hI⟩

private def swarmBump2D (u : Euc 2) : ℝ :=
  boxBump4D (0 : Euc4) 1 (euc2ProdToEuc4 (u, 0))

private lemma contDiff_swarmBump2D : ContDiff ℝ ∞ swarmBump2D :=
  (contDiff_boxBump4D (0 : Euc4) 1).comp
    (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const))

private lemma swarmBump2D_eq_zero_of_not_mem_ball {u : Euc 2} (hu : u ∉ Metric.ball (0 : Euc 2) 1) :
    swarmBump2D u = 0 := by
  apply boxBump4D_eq_zero_of_not_mem_ball (by norm_num)
  intro hmem
  rw [mem_ball_zero_iff] at hmem
  apply hu; rw [mem_ball_zero_iff]
  have hsq : ‖euc2ProdToEuc4 (u, (0 : Euc 2))‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg u, norm_nonneg (euc2ProdToEuc4 (u, (0 : Euc 2)))]

private lemma swarmBump2D_eq_one_of_le {u : Euc 2} (hu : ‖u‖ ≤ 1 / 6) :
    swarmBump2D u = 1 := by
  apply boxBump4D_eq_one_on_core (by norm_num)
  intro i
  have hcoord : ∀ j : Fin 2, |u j| ≤ 1 / 6 := fun j =>
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u j).trans hu
  fin_cases i
  · simpa [euc2ProdToEuc4] using hcoord 0
  · simpa [euc2ProdToEuc4] using hcoord 1
  · simp [euc2ProdToEuc4]
  · simp [euc2ProdToEuc4]

private lemma s24c_06c5_exists_horizontal_shear_axis_fix
    (φ : Euc 2 → Euc 2) {r_φ R : ℝ} (hrφ : 0 < r_φ) (hR : 0 < R)
    (hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball (0 : Euc 2) r_φ)) (hφ0 : φ 0 = 0) :
    ∃ (S₁ : SmoothEucDiffeo 4) (r_core : ℝ),
      0 < r_core ∧ r_core < min r_φ R ∧
      (∀ z : Euc4, euc4SndCLM (S₁.toEquiv z) = euc4SndCLM z) ∧
      (∀ z : Euc4, z ∉ Metric.ball (0 : Euc4) R → S₁.toEquiv z = z) ∧
      (∀ u : Euc 2, S₁.toEquiv (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0)) ∧
      (∀ v : Euc 2, ‖v‖ ≤ r_core →
        S₁.toEquiv (euc2ProdToEuc4 (φ v, v)) = euc2ProdToEuc4 (0, v)) := by
  let ρ0 : ℝ := r_φ / 2
  have hρ0 : 0 < ρ0 := half_pos hrφ
  let φExt : Euc 2 → Euc 2 := fun v =>
    if ‖v‖ < r_φ then swarmBump2D (ρ0⁻¹ • v) • φ v else 0
  have hφExt_cd : ContDiff ℝ ∞ φExt := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : ‖v‖ < r_φ
    · have hev : φExt =ᶠ[𝓝 v] fun y => swarmBump2D (ρ0⁻¹ • y) • φ y := by
        filter_upwards [(Metric.isOpen_ball (x := (0 : Euc 2)) (ε := r_φ)).mem_nhds
          (mem_ball_zero_iff.mpr hv)] with y hy
        exact ite_eq_left (mem_ball_zero_iff.mp hy)
      have h1 : ContDiffAt ℝ ∞ (fun y : Euc 2 => swarmBump2D (ρ0⁻¹ • y)) v :=
        (contDiff_swarmBump2D.comp (contDiff_id.const_smul ρ0⁻¹)).contDiffAt
      have h2 : ContDiffAt ℝ ∞ φ v := hφ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv))
      exact (h1.smul h2).congr_of_eventuallyEq hev
    · have hgt : ρ0 < ‖v‖ := by dsimp only [ρ0]; linarith [not_lt.mp hv]
      have hev : φExt =ᶠ[𝓝 v] fun _ => (0 : Euc 2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        dsimp only [φExt]
        split_ifs
        · have hnot : ρ0⁻¹ • y ∉ Metric.ball (0 : Euc 2) 1 := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le),
              inv_mul_eq_div, div_lt_iff₀ hρ0, one_mul]
            exact not_lt.mpr (le_of_lt hy)
          rw [swarmBump2D_eq_zero_of_not_mem_ball hnot, zero_smul]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hφExt_eq : ∀ v : Euc 2, ‖v‖ ≤ r_φ / 12 → φExt v = φ v := fun v hv => by
    have hlt : ‖v‖ < r_φ := by linarith
    change (if ‖v‖ < r_φ then swarmBump2D (ρ0⁻¹ • v) • φ v else 0) = φ v
    rw [ite_eq_left hlt]
    have hle : ‖ρ0⁻¹ • v‖ ≤ 1 / 6 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le), inv_mul_eq_div,
        div_le_iff₀ hρ0]; dsimp only [ρ0]; linarith
    rw [swarmBump2D_eq_one_of_le hle, one_smul]
  have hφExt0 : φExt 0 = 0 := by rw [hφExt_eq 0 (by simp; linarith), hφ0]
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_bound_of_continuousOn
    contDiff_swarmBump2D.continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_bound_of_continuousOn
    (contDiff_swarmBump2D.continuous_fderiv (by simp)).continuousOn
  let C : ℝ := max 1 (max A B)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hβVal (u : Euc 2) : |swarmBump2D u| ≤ C := by
    by_cases hu : u ∈ Metric.closedBall (0 : Euc 2) 1
    · rw [← Real.norm_eq_abs]; exact (hA u hu).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [swarmBump2D_eq_zero_of_not_mem_ball (fun h => hu (Metric.ball_subset_closedBall h)), abs_zero]
      exact hC.le
  have hβDer (u : Euc 2) : ‖fderiv ℝ swarmBump2D u‖ ≤ C := by
    by_cases hu : u ∈ Metric.closedBall (0 : Euc 2) 1
    · exact (hB u hu).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have hev : swarmBump2D =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hu) fun y hy =>
          swarmBump2D_eq_zero_of_not_mem_ball (fun h => hy (Metric.ball_subset_closedBall h))
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact hC.le
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : Euc 2) (R / 4)).exists_bound_of_continuousOn
    (hφExt_cd.continuous_fderiv (by simp)).continuousOn
  let L : ℝ := max 1 L₀
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hφExt_lip (v : Euc 2) (hv : v ∈ Metric.closedBall (0 : Euc 2) (R / 4)) : ‖φExt v‖ ≤ L * ‖v‖ := by
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := φExt) (s := Metric.closedBall (0 : Euc 2) (R / 4))
      (C := L) (fun x _ => hφExt_cd.differentiable (by simp) x)
      (fun x hx => (hL₀ x hx).trans (le_max_right _ _))
      (convex_closedBall _ _) (mem_closedBall_self (by positivity)) hv
    simpa [hφExt0] using hmv
  let d₁ : ℝ := R / 4
  have hd₁ : 0 < d₁ := by positivity
  let d₂ : ℝ := min (R / 4) (min (r_φ / 12) (d₁ / (4 * C * C * L)))
  have hd₂ : 0 < d₂ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hd₂_R : d₂ ≤ R / 4 := min_le_left _ _
  have hd₂_rφ : d₂ ≤ r_φ / 12 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂_small : d₂ ≤ d₁ / (4 * C * C * L) := (min_le_right _ _).trans (min_le_right _ _)
  let β₁ : Euc 2 → ℝ := fun u => swarmBump2D (d₁⁻¹ • u)
  let β₂ : Euc 2 → ℝ := fun v => swarmBump2D (d₂⁻¹ • v)
  have hβ₁_cd : ContDiff ℝ ∞ β₁ := contDiff_swarmBump2D.comp (contDiff_id.const_smul d₁⁻¹)
  have hβ₂_cd : ContDiff ℝ ∞ β₂ := contDiff_swarmBump2D.comp (contDiff_id.const_smul d₂⁻¹)
  have hβ₁_der (u : Euc 2) : ‖fderiv ℝ β₁ u‖ ≤ C * d₁⁻¹ := by
    let S : Euc 2 →L[ℝ] Euc 2 := d₁⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)
    have hD : fderiv ℝ β₁ u = (fderiv ℝ swarmBump2D (S u)).comp S :=
      (((contDiff_swarmBump2D.differentiable (by simp) (S u)).hasFDerivAt).comp u S.hasFDerivAt).fderiv
    rw [hD]
    have hS : ‖S‖ ≤ d₁⁻¹ := by
      change ‖d₁⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ d₁⁻¹
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₁.le)]
      have hid := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Euc 2))
        (inv_nonneg.mpr hd₁.le)
      rwa [mul_one] at hid
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hβDer _) hS (norm_nonneg _) hC.le)
  let w : Euc 2 → Euc 2 → Euc 2 := fun v u => -(β₁ u * β₂ v) • φExt v
  have hw_cd : ContDiff ℝ ∞ (fun z : Euc4 => w (euc4SndCLM z) (euc4FstCLM z)) :=
    (((hβ₁_cd.comp euc4FstCLM.contDiff).mul (hβ₂_cd.comp euc4SndCLM.contDiff)).neg).smul
      (hφExt_cd.comp euc4SndCLM.contDiff)
  have hw_v_cd (v : Euc 2) : ContDiff ℝ ∞ (w v) :=
    ((hβ₁_cd.mul contDiff_const).neg).smul contDiff_const
  have hw_v_der (v u : Euc 2) : ‖fderiv ℝ (w v) u‖ ≤ 1 / 2 := by
    by_cases hv : ‖v‖ < d₂
    · have hfd : fderiv ℝ (w v) u = (fderiv ℝ (fun x => -(β₁ x * β₂ v)) u).smulRight (φExt v) :=
        ((((hβ₁_cd.mul contDiff_const).neg).differentiable (by simp) u).hasFDerivAt.smul_const (φExt v)).fderiv
      have hfd_s : fderiv ℝ (fun x => -(β₁ x * β₂ v)) u = -(β₂ v • fderiv ℝ β₁ u) := by
        have h1 : HasFDerivAt (fun x => β₁ x * β₂ v) (β₂ v • fderiv ℝ β₁ u) u := by
          simpa [mul_comm] using ((hβ₁_cd.differentiable (by simp) u).hasFDerivAt.const_mul (β₂ v))
        exact h1.neg.fderiv
      rw [hfd, hfd_s, ContinuousLinearMap.norm_smulRight_apply, norm_neg, norm_smul, Real.norm_eq_abs]
      have hφv : ‖φExt v‖ ≤ L * d₂ :=
        (hφExt_lip v (mem_closedBall_zero_iff.mpr (hv.le.trans hd₂_R))).trans
          (mul_le_mul_of_nonneg_left hv.le hL.le)
      have hprod : |β₂ v| * ‖fderiv ℝ β₁ u‖ * ‖φExt v‖ ≤ C * (C * d₁⁻¹) * (L * d₂) :=
        mul_le_mul (mul_le_mul (hβVal _) (hβ₁_der u) (norm_nonneg _) hC.le) hφv
          (norm_nonneg _) (by positivity)
      have hbound : C * (C * d₁⁻¹) * (L * d₂) ≤ 1 / 2 := by
        have h1 : d₂ * (4 * C * C * L) ≤ d₁ := (le_div_iff₀ (by positivity)).mp hd₂_small
        have h2 : C * (C * d₁⁻¹) * (L * d₂) = (d₂ * (C * C * L)) / d₁ := by field_simp [hd₁.ne']
        rw [h2, div_le_iff₀ hd₁]; linarith
      exact hprod.trans hbound
    · have hβ2_0 : β₂ v = 0 := by
        apply swarmBump2D_eq_zero_of_not_mem_ball
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₂.le),
          inv_mul_eq_div, div_lt_iff₀ hd₂, one_mul]; exact hv
      have hw0 : w v = fun _ => (0 : Euc 2) := by funext x; simp [w, hβ2_0]
      rw [hw0, fderiv_const_apply, norm_zero]; norm_num
  let Sfun : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (euc4FstCLM z + w (euc4SndCLM z) (euc4FstCLM z), euc4SndCLM z)
  have hSfun_cd : ContDiff ℝ ∞ Sfun :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.add hw_cd).prodMk euc4SndCLM.contDiff)
  have hSfun_snd (z : Euc4) : euc4SndCLM (Sfun z) = euc4SndCLM z := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hSfun_bij : Function.Bijective Sfun := by
    constructor
    · intro x y hxy
      have hs : euc4SndCLM x = euc4SndCLM y := by simpa [hSfun_snd] using congrArg euc4SndCLM hxy
      have hf : euc4FstCLM x + w (euc4SndCLM x) (euc4FstCLM x) =
          euc4FstCLM y + w (euc4SndCLM y) (euc4FstCLM y) := by
        simpa [Sfun, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4FstCLM hxy
      rw [← hs] at hf
      have hfu := (swarm_small_remainder_diffeo_2d (w (euc4SndCLM x)) (hw_v_cd _) (hw_v_der _)).1.1 hf
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y]
      exact congrArg euc2ProdToEuc4 (Prod.ext hfu hs)
    · intro y
      obtain ⟨u, hu⟩ := (swarm_small_remainder_diffeo_2d (w (euc4SndCLM y)) (hw_v_cd _) (hw_v_der _)).1.2
        (euc4FstCLM y)
      refine ⟨euc2ProdToEuc4 (u, euc4SndCLM y), ?_⟩
      change euc2ProdToEuc4 (u + w (euc4SndCLM y) u, euc4SndCLM y) = y
      dsimp only at hu
      rw [hu]; exact euc2ProdToEuc4_euc4ToEuc2Prod y
  have hSfun_fderiv_bij (z : Euc4) : Function.Bijective (fderiv ℝ Sfun z) := by
    have hinj : Function.Injective (fderiv ℝ Sfun z) := by
      rw [injective_iff_map_eq_zero]
      intro h hh
      have hs_eq : euc4SndCLM (fderiv ℝ Sfun z h) = euc4SndCLM h := by
        have hcomp : euc4SndCLM ∘ Sfun = euc4SndCLM := funext hSfun_snd
        have hfd := congrArg (fun f : Euc4 → Euc 2 => fderiv ℝ f z h) hcomp
        rw [fderiv_comp z euc4SndCLM.differentiableAt (hSfun_cd.differentiable (by simp) z),
          ContinuousLinearMap.comp_apply, euc4SndCLM.fderiv, euc4SndCLM.fderiv] at hfd
        exact hfd
      rw [hh, map_zero] at hs_eq
      have h_snd0 : euc4SndCLM h = 0 := hs_eq.symm
      let inc : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp
        ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
      have hh_eq : h = inc (euc4FstCLM h) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]
        change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = euc2ProdToEuc4 (euc4FstCLM h, 0)
        rw [h_snd0]
      let slice : Euc 2 → Euc 2 := fun u => u + w (euc4SndCLM z) u
      have harg_eq : ∀ u : Euc 2, z + inc (u - euc4FstCLM z) = euc2ProdToEuc4 (u, euc4SndCLM z) := fun u => by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
        change euc2ProdToEuc4CLM (euc4FstCLM z, euc4SndCLM z) +
          euc2ProdToEuc4CLM (u - euc4FstCLM z, 0) = euc2ProdToEuc4CLM (u, euc4SndCLM z)
        rw [← map_add]; congr 1; apply Prod.ext <;> simp
      have hslice_eq : euc4FstCLM ∘ Sfun ∘ (fun u => z + inc (u - euc4FstCLM z)) = slice := by
        funext u
        change euc4FstCLM (Sfun (z + inc (u - euc4FstCLM z))) = slice u
        rw [harg_eq u]
        simp only [Sfun, slice, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
          LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hfd_slice : fderiv ℝ slice (euc4FstCLM z) =
          euc4FstCLM.comp ((fderiv ℝ Sfun z).comp inc) := by
        rw [← hslice_eq]
        have haff : HasFDerivAt (fun u : Euc 2 => z + inc (u - euc4FstCLM z)) inc (euc4FstCLM z) := by
          have hsub : HasFDerivAt (fun u : Euc 2 => u - euc4FstCLM z)
              (ContinuousLinearMap.id ℝ (Euc 2)) (euc4FstCLM z) :=
            (hasFDerivAt_id (euc4FstCLM z)).sub_const (euc4FstCLM z)
          simpa using (inc.hasFDerivAt.comp (euc4FstCLM z) hsub).const_add z
        have h0 : z + inc (euc4FstCLM z - euc4FstCLM z) = z := by simp
        have hS0 : HasFDerivAt Sfun (fderiv ℝ Sfun z) (z + inc (euc4FstCLM z - euc4FstCLM z)) := by
          rw [h0]; exact (hSfun_cd.differentiable (by simp) z).hasFDerivAt
        exact (euc4FstCLM.hasFDerivAt.comp (euc4FstCLM z) (hS0.comp (euc4FstCLM z) haff)).fderiv
      have hzero : fderiv ℝ slice (euc4FstCLM z) (euc4FstCLM h) = 0 := by
        rw [hfd_slice, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hh_eq, hh, map_zero]
      have hf0 : euc4FstCLM h = 0 :=
        (swarm_small_remainder_diffeo_2d (w (euc4SndCLM z)) (hw_v_cd _) (hw_v_der _)).2 (euc4FstCLM z) |>.1
          (by rw [hzero, map_zero])
      rw [hh_eq, hf0, map_zero]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let eS : Euc4 ≃ Euc4 := Equiv.ofBijective Sfun hSfun_bij
  have heS_inv_cd : ContDiff ℝ ∞ eS.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x := eS.symm y
    have hxy : Sfun x = y := eS.apply_symm_apply y
    let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ Sfun x)
      (LinearMap.ker_eq_bot.mpr (hSfun_fderiv_bij x).1)
      (LinearMap.range_eq_top.mpr (hSfun_fderiv_bij x).2)
    have hsf : HasStrictFDerivAt Sfun (eL : Euc4 →L[ℝ] Euc4) x :=
      (hSfun_cd.contDiffAt.hasStrictFDerivAt (by simp))
    let loc := hsf.toOpenPartialHomeomorph Sfun
    have hloc_cd : ContDiffAt ℝ ∞ loc.symm (Sfun x) :=
      hSfun_cd.contDiffAt.to_localInverse hsf.hasFDerivAt (by simp)
    have hloc_ev : eS.symm =ᶠ[𝓝 (Sfun x)] loc.symm := by
      filter_upwards [loc.open_target.mem_nhds (loc.map_source hsf.mem_toOpenPartialHomeomorph_source)] with z hz
      exact eS.injective ((eS.apply_symm_apply z).trans (loc.right_inv hz).symm)
    rw [← hxy]; exact hloc_cd.congr_of_eventuallyEq hloc_ev
  let S₁ : SmoothEucDiffeo 4 := ⟨eS, hSfun_cd, heS_inv_cd⟩
  let r_core : ℝ := min (d₂ / 6) (d₁ / (6 * L))
  have hr_core : 0 < r_core := lt_min (by positivity) (by positivity)
  have hr_core_lt : r_core < min r_φ R := lt_min
    ((min_le_left _ _).trans_lt (by linarith [hd₂_rφ, hrφ]))
    ((min_le_left _ _).trans_lt (by linarith [hd₂_R, hR]))
  refine ⟨S₁, r_core, hr_core, hr_core_lt, hSfun_snd, ?_, ?_, ?_⟩
  · intro z hz
    have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
    have hzR : R ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz)
    have hdisj : d₁ ≤ ‖euc4FstCLM z‖ ∨ d₂ ≤ ‖euc4SndCLM z‖ := by
      by_contra hboth; push Not at hboth
      have h1 : ‖euc4FstCLM z‖ < R / 4 := hboth.1
      have h2 : ‖euc4SndCLM z‖ < R / 4 := hboth.2.trans_le hd₂_R
      nlinarith [norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z), norm_nonneg z]
    have hw0 : w (euc4SndCLM z) (euc4FstCLM z) = 0 := by
      dsimp only [w]
      rcases hdisj with h1 | h2
      · have hβ1 : β₁ (euc4FstCLM z) = 0 := by
          apply swarmBump2D_eq_zero_of_not_mem_ball
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₁.le),
            inv_mul_eq_div, div_lt_iff₀ hd₁, one_mul]; exact not_lt.mpr h1
        rw [hβ1, zero_mul, neg_zero, zero_smul]
      · have hβ2 : β₂ (euc4SndCLM z) = 0 := by
          apply swarmBump2D_eq_zero_of_not_mem_ball
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₂.le),
            inv_mul_eq_div, div_lt_iff₀ hd₂, one_mul]; exact not_lt.mpr h2
        rw [hβ2, mul_zero, neg_zero, zero_smul]
    change euc2ProdToEuc4 (euc4FstCLM z + w (euc4SndCLM z) (euc4FstCLM z), euc4SndCLM z) = z
    rw [hw0, add_zero]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  · intro u
    change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (u, 0)) +
      w (euc4SndCLM (euc2ProdToEuc4 (u, 0))) (euc4FstCLM (euc2ProdToEuc4 (u, 0))),
      euc4SndCLM (euc2ProdToEuc4 (u, 0))) = euc2ProdToEuc4 (u, 0)
    have hfst : euc4FstCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = u := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = 0 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hfst, hsnd]; simp [w, hφExt0]
  · intro v hv
    have hv_rφ : ‖v‖ ≤ r_φ / 12 := hv.trans ((min_le_left _ _).trans (by linarith [hd₂_rφ]))
    have hv_d2 : ‖v‖ ≤ d₂ / 6 := hv.trans (min_le_left _ _)
    have hv_R4 : v ∈ Metric.closedBall (0 : Euc 2) (R / 4) :=
      mem_closedBall_zero_iff.mpr (hv_d2.trans (by linarith [hd₂_R]))
    have hφ_eq : φExt v = φ v := hφExt_eq v hv_rφ
    have hφ_le : ‖φ v‖ ≤ d₁ / 6 := by
      rw [← hφ_eq]
      have h1 := hφExt_lip v hv_R4
      have h2 : ‖v‖ ≤ d₁ / (6 * L) := hv.trans (min_le_right _ _)
      have h3 : L * ‖v‖ ≤ L * (d₁ / (6 * L)) := mul_le_mul_of_nonneg_left h2 hL.le
      have h4 : L * (d₁ / (6 * L)) = d₁ / 6 := by field_simp [hL.ne']
      linarith
    have hβ1 : β₁ (φ v) = 1 := swarmBump2D_eq_one_of_le (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₁.le), inv_mul_eq_div, div_le_iff₀ hd₁]; linarith)
    have hβ2 : β₂ v = 1 := swarmBump2D_eq_one_of_le (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₂.le), inv_mul_eq_div, div_le_iff₀ hd₂]; linarith)
    change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (φ v, v)) +
      w (euc4SndCLM (euc2ProdToEuc4 (φ v, v))) (euc4FstCLM (euc2ProdToEuc4 (φ v, v))),
      euc4SndCLM (euc2ProdToEuc4 (φ v, v))) = euc2ProdToEuc4 (0, v)
    have hfst : euc4FstCLM (euc2ProdToEuc4 (φ v, v)) = φ v := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (φ v, v))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (euc2ProdToEuc4 (φ v, v)) = v := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (φ v, v))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hfst, hsnd]; dsimp only [w]
    rw [hβ1, hβ2, hφ_eq, mul_one, neg_smul, one_smul, add_neg_cancel]

private lemma s24c_06c5_exists_vertical_shear_axis_fix
    (φ : Euc 2 → Euc 2) {r_φ R : ℝ} (hrφ : 0 < r_φ) (hR : 0 < R)
    (hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball (0 : Euc 2) r_φ)) (hφ0 : φ 0 = 0) :
    ∃ (S₂ : SmoothEucDiffeo 4) (r_core : ℝ),
      0 < r_core ∧ r_core < min r_φ R ∧
      (∀ z : Euc4, euc4FstCLM (S₂.toEquiv z) = euc4FstCLM z) ∧
      (∀ z : Euc4, z ∉ Metric.ball (0 : Euc4) R → S₂.toEquiv z = z) ∧
      (∀ s : Euc 2, S₂.toEquiv (euc2ProdToEuc4 (0, s)) = euc2ProdToEuc4 (0, s)) ∧
      (∀ u : Euc 2, ‖u‖ ≤ r_core →
        S₂.toEquiv (euc2ProdToEuc4 (u, φ u)) = euc2ProdToEuc4 (u, 0)) := by
  obtain ⟨S₁, r_core, hr_pos, hr_lt, hS₁_snd, hS₁_out, hS₁_axis, hS₁_str⟩ :=
    s24c_06c5_exists_horizontal_shear_axis_fix φ hrφ hR hφ_cd hφ0
  let S₂ : SmoothEucDiffeo 4 := tgSwap4D.trans (S₁.trans tgSwap4D)
  refine ⟨S₂, r_core, hr_pos, hr_lt, fun z => ?_, fun z hz => ?_, fun s => ?_, fun u hu => ?_⟩
  · change euc4FstCLM (tgSwap4D.toEquiv (S₁.toEquiv (tgSwap4D.toEquiv z))) = _
    rw [tgSwap4D_fst, hS₁_snd, tgSwap4D_snd]
  · change tgSwap4D.toEquiv (S₁.toEquiv (tgSwap4D.toEquiv z)) = z
    have hnot : tgSwap4D.toEquiv z ∉ Metric.ball (0 : Euc4) R := by
      rw [mem_ball_zero_iff, tgSwap4D_norm]; simpa [mem_ball_zero_iff] using hz
    rw [hS₁_out _ hnot, tgSwap4D_invol]
  · change tgSwap4D.toEquiv (S₁.toEquiv (tgSwap4D.toEquiv (euc2ProdToEuc4 (0, s)))) = _
    rw [tgSwap4D_apply, hS₁_axis s, tgSwap4D_apply]
  · change tgSwap4D.toEquiv (S₁.toEquiv (tgSwap4D.toEquiv (euc2ProdToEuc4 (u, φ u)))) = _
    rw [tgSwap4D_apply, hS₁_str u hu, tgSwap4D_apply]

private lemma s24c_06c5_local_vertical_straighten_germ_axis
    {H : Euc4 → Euc4} {r_H R : ℝ} (hrH : 0 < r_H) (hR : 0 < R)
    (hH_cd : ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc4) r_H)) (hH0 : H 0 = 0)
    (hH_bij : Function.Bijective (fderiv ℝ H 0))
    (hA_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))) :
    ∃ (S : SmoothEucDiffeo 4) (r_H' : ℝ),
      0 < r_H' ∧ r_H' ≤ r_H ∧
      (∀ z : Euc4, euc4FstCLM (S.toEquiv z) = euc4FstCLM z) ∧
      (∀ z : Euc4, z ∉ Metric.ball (0 : Euc4) R → S.toEquiv z = z) ∧
      (∀ s : Euc 2, S.toEquiv (euc2ProdToEuc4 (0, s)) = euc2ProdToEuc4 (0, s)) ∧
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
    exact euc4FstCLM.hasFDerivAt.comp (0 : Euc 2) (hh.comp (0 : Euc 2) ι₁.hasFDerivAt)
  let eA : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hA_bij.1) (LinearMap.range_eq_top.mpr hA_bij.2)
  have hsf₁ : HasStrictFDerivAt f₁ (eA : Euc 2 →L[ℝ] Euc 2) 0 := by
    have h := (hf₁_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).hasStrictFDerivAt (by simp)
    rw [hf₁_fd0.fderiv] at h; exact h
  let loc := hsf₁.toOpenPartialHomeomorph f₁
  have h0_src : (0 : Euc 2) ∈ loc.source := hsf₁.mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : Euc 2) ∈ loc.target := by
    have h := loc.map_source h0_src; change f₁ 0 ∈ loc.target at h; rwa [hf₁0] at h
  have hloc_symm0 : loc.symm 0 = 0 := by
    have h := loc.left_inv h0_src; change loc.symm (f₁ 0) = 0 at h; rwa [hf₁0] at h
  have hdet_cont : ContinuousOn (fun u : Euc 2 => det2D (fderiv ℝ f₁ u)) (Metric.ball (0 : Euc 2) r_H) := by
    have hfd_cont : ContinuousOn (fderiv ℝ f₁) (Metric.ball (0 : Euc 2) r_H) :=
      hf₁_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
    have hdet_c : Continuous (fun T : Euc 2 →L[ℝ] Euc 2 => det2D T) := by
      unfold det2D
      have hc : ∀ (v : Euc 2) (i : Fin 2), Continuous (fun T : Euc 2 →L[ℝ] Euc 2 => T v i) := fun v i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ (Euc 2) v).continuous
      exact ((hc euc2E0 0).mul (hc euc2E1 1)).sub ((hc euc2E0 1).mul (hc euc2E1 0))
    exact hdet_c.comp_continuousOn hfd_cont
  have hdet0 : det2D (fderiv ℝ f₁ 0) ≠ 0 := by rw [hf₁_fd0.fderiv]; exact det2D_ne_zero_of_bijective hA_bij
  let U_reg : Set (Euc 2) := Metric.ball (0 : Euc 2) r_H ∩ {u | det2D (fderiv ℝ f₁ u) ≠ 0}
  have hUreg_open : IsOpen U_reg := hdet_cont.isOpen_inter_preimage Metric.isOpen_ball isOpen_ne
  let V_tgt : Set (Euc 2) := loc.target ∩ loc.symm ⁻¹' (loc.source ∩ U_reg)
  have hVtgt_open : IsOpen V_tgt :=
    loc.continuousOn_invFun.isOpen_inter_preimage loc.open_target (loc.open_source.inter hUreg_open)
  have h0_Vtgt : (0 : Euc 2) ∈ V_tgt := ⟨h0_tgt, by simp [hloc_symm0, h0_src, U_reg, hrH, hdet0]⟩
  obtain ⟨r_φ, hrφ, hball_Vtgt⟩ := Metric.isOpen_iff.mp hVtgt_open 0 h0_Vtgt
  have hloc_symm_cd : ContDiffOn ℝ ∞ loc.symm (Metric.ball (0 : Euc 2) r_φ) := fun y hy => by
    have hyV : y ∈ V_tgt := hball_Vtgt hy
    set u := loc.symm y
    have hu_ball : u ∈ Metric.ball (0 : Euc 2) r_H := hyV.2.2.1
    have hu_det : det2D (fderiv ℝ f₁ u) ≠ 0 := hyV.2.2.2
    have hu_bij : Function.Bijective (fderiv ℝ f₁ u) := by
      have hinj : Function.Injective (fderiv ℝ f₁ u) := by
        rw [injective_iff_map_eq_zero]; intro v hv
        have hv' := euc2_decomp v
        have hlin : v 0 • fderiv ℝ f₁ u euc2E0 + v 1 • fderiv ℝ f₁ u euc2E1 = 0 := by
          rw [← map_smul, ← map_smul, ← map_add, ← hv']; exact hv
        have h0 : v 0 * fderiv ℝ f₁ u euc2E0 0 + v 1 * fderiv ℝ f₁ u euc2E1 0 = 0 := by
          simpa using congrArg (fun w : Euc 2 => w 0) hlin
        have h1 : v 0 * fderiv ℝ f₁ u euc2E0 1 + v 1 * fderiv ℝ f₁ u euc2E1 1 = 0 := by
          simpa using congrArg (fun w : Euc 2 => w 1) hlin
        have hv0 : v 0 = 0 := (mul_eq_zero.mp (show v 0 * det2D (fderiv ℝ f₁ u) = 0 by
          unfold det2D; linear_combination fderiv ℝ f₁ u euc2E1 1 * h0 - fderiv ℝ f₁ u euc2E1 0 * h1)).resolve_right hu_det
        have hv1 : v 1 = 0 := (mul_eq_zero.mp (show v 1 * det2D (fderiv ℝ f₁ u) = 0 by
          unfold det2D; linear_combination fderiv ℝ f₁ u euc2E0 0 * h1 - fderiv ℝ f₁ u euc2E0 1 * h0)).resolve_right hu_det
        ext i; fin_cases i <;> simp [hv0, hv1]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    let eU : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f₁ u)
      (LinearMap.ker_eq_bot.mpr hu_bij.1) (LinearMap.range_eq_top.mpr hu_bij.2)
    have hsfU : HasStrictFDerivAt f₁ (eU : Euc 2 →L[ℝ] Euc 2) u :=
      (hf₁_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu_ball)).hasStrictFDerivAt (by simp)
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
  let φ : Euc 2 → Euc 2 := fun y => f₂ (loc.symm y)
  have hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball (0 : Euc 2) r_φ) :=
    hf₂_cd.comp hloc_symm_cd fun y hy => (hball_Vtgt hy).2.2.1
  have hφ0 : φ 0 = 0 := by dsimp only [φ]; rw [hloc_symm0, hf₂0]
  obtain ⟨S, r_core, hr_core, hr_core_lt, hS_fst, hS_out, hS_axis, hS_str⟩ :=
    s24c_06c5_exists_vertical_shear_axis_fix φ hrφ hR hφ_cd hφ0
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
          Fin.sum_univ_two]; simp [euc2E0], mul_one]; exact hlt
    have hbad := (hball_Ustr hmem).1.1
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hrH.le,
      show ‖euc2E0‖ = 1 by rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]; simp [euc2E0], mul_one] at hbad; linarith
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
  have hS_bij0 : Function.Bijective (fderiv ℝ S.toEquiv 0) := by
    have hfd : (fderiv ℝ S.toEquiv.symm 0).comp (fderiv ℝ S.toEquiv 0) = ContinuousLinearMap.id ℝ Euc4 := by
      have h1 := (S.contDiff_invFun.differentiable (by simp) (S.toEquiv 0)).hasFDerivAt.comp (0 : Euc4)
        (S.contDiff_toFun.differentiable (by simp) 0).hasFDerivAt
      rw [hS0] at h1
      have hid : S.toEquiv.symm ∘ S.toEquiv = id := funext S.toEquiv.left_inv
      rw [hid] at h1; exact h1.unique (hasFDerivAt_id 0)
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
      exact euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) (hh.comp (0 : Euc 2) ι₁.hasFDerivAt)
    have hev : (fun u : Euc 2 => euc4SndCLM ((S.toEquiv ∘ H) (ι₁ u))) =ᶠ[𝓝 (0 : Euc 2)] fun _ => (0 : Euc 2) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH'_pos))
        fun u hu => hSH_flat u (mem_ball_zero_iff.mp hu)
    exact hc.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : Euc 2) (0 : Euc 2)).congr_of_eventuallyEq hev)
  have hC'_bij : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ (S.toEquiv ∘ H) 0).comp ι₂)) := by
    have hinj : Function.Injective (euc4SndCLM.comp ((fderiv ℝ (S.toEquiv ∘ H) 0).comp ι₂)) := by
      rw [injective_iff_map_eq_zero]; intro w hw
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
  exact ⟨S, r_H', hrH'_pos, hrH'_le, hS_fst, hS_out, hS_axis, hSH_cd, hSH0, hSH_flat, hA'_bij, hC'_bij⟩

set_option maxHeartbeats 2400000 in
theorem s24c_06c5_exists_matched_tubeNeck4D_disj_mono_halfOpen
    {L R_cap ε_cap r_H r_start_max r_end_max ρ_max_in : ℝ}
    (hL : 0 < L) (hRcap : 0 < R_cap) (hεcap : 0 < ε_cap) (hrH : 0 < r_H)
    (hrs_max : 0 < r_start_max) (hre_max : 0 < r_end_max) (hρ_max_in : 0 < ρ_max_in)
    {H_start H_end : Euc4 → Euc4}
    (hHs_cd : ContDiffOn ℝ ∞ H_start (Metric.ball (0 : Euc4) r_H)) (hHs0 : H_start 0 = 0)
    (hHs_bij : Function.Bijective (fderiv ℝ H_start 0))
    (hAs_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_start 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hHs_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H_start (euc2ProdToEuc4 (u, 0)))).1 ≠ 0)
    (hHe_cd : ContDiffOn ℝ ∞ H_end (Metric.ball (0 : Euc4) r_H)) (hHe0 : H_end 0 = 0)
    (hHe_bij : Function.Bijective (fderiv ℝ H_end 0))
    (hAe_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_end 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hHe_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H_end (euc2ProdToEuc4 (u, 0)))).1 ≠ 0)
    {O_half : Set Euc4} (hOhalf_open : IsOpen O_half)
    (hOhalf_seg : ∀ s₀ : ℝ, 0 < s₀ → s₀ ≤ L / 2 + ε_cap →
      euc2ProdToEuc4 (0, WithLp.toLp 2 ![s₀, 0]) ∈ O_half)
    {g : Euc4 → ℝ} (hg_cd : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc4) r_H))
    (hg_sub : ∀ z ∈ Metric.ball (0 : Euc4) r_H, 0 < g z → z ∈ O_half)
    (hg_start : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H → 0 < g (H_start (euc2ProdToEuc4 (u, 0))))
    (hg_s0 : 0 < fderiv ℝ g 0 (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]))) :
    ∃ (b_q sgnV1 : Bool) (r ρ wScale : ℝ) (U_tube : Set Euc4) (φ_euc : Euc4 → Euc4),
      0 < r ∧ r ≤ r_start_max ∧ r ≤ r_end_max ∧ r < r_H / 4 ∧
      0 < ρ ∧ ρ ≤ ρ_max_in ∧ ρ < r_H / 4 ∧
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
          H_start (euc2ProdToEuc4 (r • u, ρ • v))) ∧
      (∀ u v : Euc 2, 63 / 128 ≤ ‖u‖ → ‖u‖ ≤ 65 / 128 → ‖v‖ ≤ 9 / 8 →
        φ_euc (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v))) =
          euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) +
            H_end (euc2ProdToEuc4 (r • tgReflX2D b_q (((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u),
              ρ • tgReflY2D sgnV1 (tgReflX2D false v)))) ∧
      (∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 →
        let p := φ_euc (tubeNeck4D 1 L wScale z)
        0 < ‖(euc4ToEuc2Prod p).1‖ ∧ ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
        (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
        |(euc4ToEuc2Prod p).2 1| ≤ ε_cap) ∧
      (∀ u v u_s w_s : Euc 2, 1 / 2 ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ 1 →
        r ≤ ‖u_s‖ → ‖u_s‖ ≤ r_H / 2 → ‖w_s‖ ≤ ρ →
        φ_euc (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v))) ≠
          H_start (euc2ProdToEuc4 (u_s, w_s))) ∧
      (∀ u v u_e w_e : Euc 2, 1 / 2 < ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        r ≤ ‖u_e‖ → ‖u_e‖ ≤ r_H / 2 → ‖w_e‖ ≤ ρ →
        φ_euc (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v))) ≠
          euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) +
            H_end (euc2ProdToEuc4 (u_e, w_e))) ∧
      (∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 →
        let p := φ_euc (tubeNeck4D 1 L wScale z)
        (3 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ → (euc4ToEuc2Prod p).2 0 ≤ L / 2 + ε_cap) ∧
        (‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 4 → L / 2 - ε_cap ≤ (euc4ToEuc2Prod p).2 0)) ∧
      (∀ z : Euc4, 3 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 →
        φ_euc (tubeNeck4D 1 L wScale z) ∈ O_half) := by
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let ι₂ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
  let A_s : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp ((fderiv ℝ H_start 0).comp ι₁)
  let A_e : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp ((fderiv ℝ H_end 0).comp ι₁)
  let pL : Euc 2 := WithLp.toLp 2 ![L, 0]
  let axisL : Euc4 := euc2ProdToEuc4 (0, pL)
  have haxisL_norm : ‖axisL‖ = L := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hL.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [axisL, pL, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  -- Step 1: Build `Γ` normalizing BOTH `A_s` and `A_e ∘ tgReflX2D b_q` to `I₂`!
  obtain ⟨b_q, Γ, hΓ_snd, hΓ_lo, hΓ_hi, hΓ_axis, C_Γ, hCΓ_pos, hΓ_norm⟩ :=
    exists_twisted_guide_frame hL A_s A_e hAs_bij hAe_bij
  have hΓsymm_snd : ∀ z : Euc4, euc4SndCLM (Γ.toEquiv.symm z) = euc4SndCLM z := fun z => by
    have h := hΓ_snd (Γ.toEquiv.symm z); rw [Equiv.apply_symm_apply] at h; exact h.symm
  have hΓsymm_lo : ∀ y s : Euc 2, s 0 ≤ L / 4 →
      Γ.toEquiv.symm (euc2ProdToEuc4 (y, s)) = euc2ProdToEuc4 (inv2D A_s y, s) := fun y s hs => by
    apply Γ.toEquiv.injective
    rw [Equiv.apply_symm_apply, hΓ_lo _ _ hs, apply_inv2D (det2D_ne_zero_of_bijective hAs_bij)]
  have hAe_bq_bij : Function.Bijective (A_e.comp (tgReflX2D b_q)) :=
    hAe_bij.comp ⟨Function.LeftInverse.injective (tgReflX2D_invol b_q),
      Function.RightInverse.surjective (tgReflX2D_invol b_q)⟩
  have hΓsymm_hi : ∀ y s : Euc 2, 3 * L / 4 ≤ s 0 →
      Γ.toEquiv.symm (euc2ProdToEuc4 (y, s)) =
        euc2ProdToEuc4 (inv2D (A_e.comp (tgReflX2D b_q)) y, s) := fun y s hs => by
    apply Γ.toEquiv.injective
    rw [Equiv.apply_symm_apply, hΓ_hi _ _ hs]
    have := apply_inv2D (det2D_ne_zero_of_bijective hAe_bq_bij) y
    simpa [ContinuousLinearMap.comp_apply] using (congrArg (fun a => euc2ProdToEuc4 (a, s)) this).symm
  -- Conjugated germs `Ht_s` and `Ht_e`:
  let J_q : Euc4 →L[ℝ] Euc4 := tgRefl4D b_q true
  have hJq_norm (z : Euc4) : ‖J_q z‖ = ‖z‖ := tgRefl4D_norm b_q true z
  let Ht_s : Euc4 → Euc4 := fun z => Γ.toEquiv.symm (H_start z)
  let Ht_e : Euc4 → Euc4 := fun z => Γ.toEquiv.symm (axisL + H_end (J_q z)) - axisL
  have hHts_cd : ContDiffOn ℝ ∞ Ht_s (Metric.ball (0 : Euc4) r_H) :=
    Γ.contDiff_invFun.comp_contDiffOn hHs_cd
  have hHts0 : Ht_s 0 = 0 := by
    dsimp only [Ht_s]; rw [hHs0]
    have h0 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [← h0, hΓsymm_lo 0 0 (by simp; linarith), map_zero]
  have hHte_cd : ContDiffOn ℝ ∞ Ht_e (Metric.ball (0 : Euc4) r_H) :=
    (Γ.contDiff_invFun.comp_contDiffOn
      (contDiffOn_const.add (hHe_cd.comp J_q.contDiff.contDiffOn
        fun z hz => by rw [mem_ball_zero_iff, hJq_norm]; exact mem_ball_zero_iff.mp hz))).sub contDiffOn_const
  have hHte0 : Ht_e 0 = 0 := by
    dsimp only [Ht_e]; rw [map_zero, hHe0, add_zero]
    have hL0 : pL 0 = L := by simp [pL]
    have h1 : Γ.toEquiv.symm axisL = axisL := by
      dsimp only [axisL]; rw [hΓsymm_hi 0 pL (by rw [hL0]; linarith), map_zero]
    rw [h1, sub_self]
  -- Derivatives at 0: `fderiv Γ⁻¹` near `0` is `(inv2D A_s, id)`, near `axisL` is `(inv2D (A_e ∘ tgReflX2D b_q), id)`!
  have hΓsymm_ev0 : Γ.toEquiv.symm =ᶠ[𝓝 (0 : Euc4)]
      (euc2ProdToEuc4CLM.comp (((inv2D A_s).comp euc4FstCLM).prod euc4SndCLM)) := by
    have hopen : IsOpen {z : Euc4 | (euc4ToEuc2Prod z).2 0 < L / 4} :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous) continuous_const
    filter_upwards [hopen.mem_nhds (show (euc4ToEuc2Prod (0 : Euc4)).2 0 < L / 4 by simp [euc4ToEuc2Prod]; linarith)] with z hz
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    rw [hΓsymm_lo _ _ hz.le]; rfl
  have hΓsymm_evL : Γ.toEquiv.symm =ᶠ[𝓝 axisL]
      (euc2ProdToEuc4CLM.comp (((inv2D (A_e.comp (tgReflX2D b_q))).comp euc4FstCLM).prod euc4SndCLM)) := by
    have hopen : IsOpen {z : Euc4 | 3 * L / 4 < (euc4ToEuc2Prod z).2 0} :=
      isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous)
    filter_upwards [hopen.mem_nhds (show 3 * L / 4 < (euc4ToEuc2Prod axisL).2 0 by
      simp [axisL, pL, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)] with z hz
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    rw [hΓsymm_hi _ _ hz.le]; rfl
  have hHts_fd0 : fderiv ℝ Ht_s 0 =
      (euc2ProdToEuc4CLM.comp (((inv2D A_s).comp euc4FstCLM).prod euc4SndCLM)).comp (fderiv ℝ H_start 0) := by
    have h1 : HasFDerivAt Γ.toEquiv.symm (euc2ProdToEuc4CLM.comp (((inv2D A_s).comp euc4FstCLM).prod euc4SndCLM)) (H_start 0) := by
      rw [hHs0]; exact (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq hΓsymm_ev0
    have h2 := ((hHs_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp 0 h2).fderiv
  have hHte_fd0 : fderiv ℝ Ht_e 0 =
      (euc2ProdToEuc4CLM.comp (((inv2D (A_e.comp (tgReflX2D b_q))).comp euc4FstCLM).prod euc4SndCLM)).comp
        ((fderiv ℝ H_end 0).comp J_q) := by
    have h1 : HasFDerivAt Γ.toEquiv.symm
        (euc2ProdToEuc4CLM.comp (((inv2D (A_e.comp (tgReflX2D b_q))).comp euc4FstCLM).prod euc4SndCLM))
        (axisL + H_end (J_q 0)) := by
      rw [map_zero, hHe0, add_zero]
      exact (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq hΓsymm_evL
    have h2 : HasFDerivAt H_end (fderiv ℝ H_end 0) (J_q 0) := by
      rw [map_zero]
      exact ((hHe_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun z => axisL + H_end (J_q z)) ((fderiv ℝ H_end 0).comp J_q) 0 := by
      have := (hasFDerivAt_const axisL (0 : Euc4)).fun_add (h2.comp 0 J_q.hasFDerivAt)
      rwa [zero_add] at this
    have h4 := (h1.comp 0 h3).sub_const axisL
    exact h4.fderiv
  have hHts_A : euc4FstCLM.comp ((fderiv ℝ Ht_s 0).comp ι₁) = ContinuousLinearMap.id ℝ (Euc 2) := by
    apply ContinuousLinearMap.ext; intro u
    simp only [hHts_fd0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.prod_apply]
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (inv2D A_s (A_s u), _))).1 = u
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact inv2D_apply (det2D_ne_zero_of_bijective hAs_bij) u
  have hHte_A : euc4FstCLM.comp ((fderiv ℝ Ht_e 0).comp ι₁) = ContinuousLinearMap.id ℝ (Euc 2) := by
    apply ContinuousLinearMap.ext; intro u
    simp only [hHte_fd0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.prod_apply]
    have hJqi1 : J_q (ι₁ u) = ι₁ (tgReflX2D b_q u) := by
      change tgRefl4D b_q true (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (tgReflX2D b_q u, 0)
      rw [tgRefl4D_apply, map_zero]
    rw [hJqi1]
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (inv2D (A_e.comp (tgReflX2D b_q)) ((A_e.comp (tgReflX2D b_q)) u), _))).1 = u
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact inv2D_apply (det2D_ne_zero_of_bijective hAe_bq_bij) u
  have hHts_bij : Function.Bijective (fderiv ℝ Ht_s 0) := by
    rw [hHts_fd0]
    have hLbij : Function.Bijective (euc2ProdToEuc4CLM.comp (((inv2D A_s).comp euc4FstCLM).prod euc4SndCLM)) := by
      let R : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((A_s.comp euc4FstCLM).prod euc4SndCLM)
      refine ⟨Function.LeftInverse.injective (g := R) (fun z => ?_),
        Function.RightInverse.surjective (g := R) (fun z => ?_)⟩
      · dsimp only [R]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
        change euc2ProdToEuc4 (A_s (euc4ToEuc2Prod (euc2ProdToEuc4 (inv2D A_s (euc4FstCLM z), euc4SndCLM z))).1,
          (euc4ToEuc2Prod (euc2ProdToEuc4 (inv2D A_s (euc4FstCLM z), euc4SndCLM z))).2) = z
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, apply_inv2D (det2D_ne_zero_of_bijective hAs_bij)]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
      · dsimp only [R]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
        change euc2ProdToEuc4 (inv2D A_s (euc4ToEuc2Prod (euc2ProdToEuc4 (A_s (euc4FstCLM z), euc4SndCLM z))).1,
          (euc4ToEuc2Prod (euc2ProdToEuc4 (A_s (euc4FstCLM z), euc4SndCLM z))).2) = z
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, inv2D_apply (det2D_ne_zero_of_bijective hAs_bij)]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
    exact hLbij.comp hHs_bij
  have hHte_bij : Function.Bijective (fderiv ℝ Ht_e 0) := by
    rw [hHte_fd0]
    have hLbij : Function.Bijective (euc2ProdToEuc4CLM.comp (((inv2D (A_e.comp (tgReflX2D b_q))).comp euc4FstCLM).prod euc4SndCLM)) := by
      let R : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (((A_e.comp (tgReflX2D b_q)).comp euc4FstCLM).prod euc4SndCLM)
      refine ⟨Function.LeftInverse.injective (g := R) (fun z => ?_),
        Function.RightInverse.surjective (g := R) (fun z => ?_)⟩
      · dsimp only [R]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
        change euc2ProdToEuc4 ((A_e.comp (tgReflX2D b_q)) (euc4ToEuc2Prod (euc2ProdToEuc4 (inv2D (A_e.comp (tgReflX2D b_q)) (euc4FstCLM z), euc4SndCLM z))).1,
          (euc4ToEuc2Prod (euc2ProdToEuc4 (inv2D (A_e.comp (tgReflX2D b_q)) (euc4FstCLM z), euc4SndCLM z))).2) = z
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, apply_inv2D (det2D_ne_zero_of_bijective hAe_bq_bij)]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
      · dsimp only [R]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
        change euc2ProdToEuc4 (inv2D (A_e.comp (tgReflX2D b_q)) (euc4ToEuc2Prod (euc2ProdToEuc4 ((A_e.comp (tgReflX2D b_q)) (euc4FstCLM z), euc4SndCLM z))).1,
          (euc4ToEuc2Prod (euc2ProdToEuc4 ((A_e.comp (tgReflX2D b_q)) (euc4FstCLM z), euc4SndCLM z))).2) = z
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, inv2D_apply (det2D_ne_zero_of_bijective hAe_bq_bij)]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
    have hJq_bij : Function.Bijective J_q :=
      ⟨Function.LeftInverse.injective (tgRefl4D_invol b_q true),
       Function.RightInverse.surjective (tgRefl4D_invol b_q true)⟩
    exact hLbij.comp (hHe_bij.comp hJq_bij)
  -- Step 2: Vertically straighten `Ht_s` and `Ht_e` inside `ball 0 R_sh`!
  let R_sh : ℝ := min (L / 4) (min (ε_cap / 2) (R_cap / (2 * C_Γ)))
  have hRsh : 0 < R_sh := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hRsh_L : R_sh ≤ L / 4 := min_le_left _ _
  have hRsh_ε : R_sh ≤ ε_cap / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hRsh_R : C_Γ * R_sh ≤ R_cap / 2 := by
    have h : R_sh ≤ R_cap / (2 * C_Γ) := (min_le_right _ _).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_Γ)).mp h
    linarith
  obtain ⟨S_s, r_Hs, hrHs, hrHs_le, hSs_fst, hSs_out, hSs_axis, hHs'_cd, hHs'0, hHs'_flat, _, hCs'_bij⟩ :=
    s24c_06c5_local_vertical_straighten_germ_axis hrH hRsh hHts_cd hHts0 hHts_bij (by rw [hHts_A]; exact bijective_id)
  obtain ⟨S_e, r_He, hrHe, hrHe_le, hSe_fst, hSe_out, hHe'_cd, hHe'0, hHe'_flat, _, hCe'_bij⟩ :=
    exists_local_vertical_straighten_germ hrH hRsh hHte_cd hHte0 hHte_bij (by rw [hHte_A]; exact bijective_id)
  -- `S_s` and `S_e` preserve `euc4FstCLM`, so `A` stays `I₂`!
  have hS_fst_fd : ∀ (S : SmoothEucDiffeo 4) (H : Euc4 → Euc4),
      (∀ z, euc4FstCLM (S.toEquiv z) = euc4FstCLM z) →
      DifferentiableAt ℝ H 0 →
      euc4FstCLM.comp ((fderiv ℝ (S.toEquiv ∘ H) 0).comp ι₁) =
        euc4FstCLM.comp ((fderiv ℝ H 0).comp ι₁) := fun S H hfst hdH => by
    have hdSH : DifferentiableAt ℝ (S.toEquiv ∘ H) 0 :=
      (S.contDiff_toFun.differentiable (by simp) (H 0)).comp (0 : Euc4) hdH
    have hSH : HasFDerivAt (S.toEquiv ∘ H) (fderiv ℝ (S.toEquiv ∘ H) 0) (ι₁ 0) := by
      simpa only [map_zero] using hdSH.hasFDerivAt
    have hH0' : HasFDerivAt H (fderiv ℝ H 0) (ι₁ 0) := by
      simpa only [map_zero] using hdH.hasFDerivAt
    have h1 : HasFDerivAt (euc4FstCLM ∘ (S.toEquiv ∘ H) ∘ ι₁)
        (euc4FstCLM.comp ((fderiv ℝ (S.toEquiv ∘ H) 0).comp ι₁)) 0 :=
      euc4FstCLM.hasFDerivAt.comp (0 : Euc 2) (hSH.comp (0 : Euc 2) ι₁.hasFDerivAt)
    have h2 : HasFDerivAt (euc4FstCLM ∘ H ∘ ι₁)
        (euc4FstCLM.comp ((fderiv ℝ H 0).comp ι₁)) 0 :=
      euc4FstCLM.hasFDerivAt.comp (0 : Euc 2) (hH0'.comp (0 : Euc 2) ι₁.hasFDerivAt)
    have hEq : euc4FstCLM ∘ (S.toEquiv ∘ H) ∘ ι₁ = euc4FstCLM ∘ H ∘ ι₁ := by
      funext u; exact hfst _
    rw [hEq] at h1
    exact h1.unique h2
  have hHs'_A : euc4FstCLM.comp ((fderiv ℝ (S_s.toEquiv ∘ Ht_s) 0).comp ι₁) = ContinuousLinearMap.id ℝ (Euc 2) := by
    rw [hS_fst_fd S_s Ht_s hSs_fst ((hHts_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).differentiableAt (by simp)), hHts_A]
  have hHe'_A : euc4FstCLM.comp ((fderiv ℝ (S_e.toEquiv ∘ Ht_e) 0).comp ι₁) = ContinuousLinearMap.id ℝ (Euc 2) := by
    rw [hS_fst_fd S_e Ht_e hSe_fst ((hHte_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).differentiableAt (by simp)), hHte_A]
  -- Step 3: Pick `b_perp`, `sgnV1` so `C_sJ, C_eJ ∈ GL⁺(2, ℝ)` while keeping `A = I₂`!
  let Cs' : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((fderiv ℝ (S_s.toEquiv ∘ Ht_s) 0).comp ι₂)
  let Ce' : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((fderiv ℝ (S_e.toEquiv ∘ Ht_e) 0).comp ι₂)
  let b_perp : Bool := decide (0 < det2D Cs')
  let J : Euc4 →L[ℝ] Euc4 := tgRefl4D true b_perp
  let sgnV1 : Bool := decide (0 < det2D ((tgReflY2D b_perp).comp Ce'))
  let J_v : Euc4 →L[ℝ] Euc4 := tgRefl4D true sgnV1
  let Hs_J : Euc4 → Euc4 := fun z => J ((S_s.toEquiv ∘ Ht_s) z)
  let He_J : Euc4 → Euc4 := fun z => J ((S_e.toEquiv ∘ Ht_e) (J_v z))
  have hJ_fst (z : Euc4) : euc4FstCLM (J z) = euc4FstCLM z := by
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    change (euc4ToEuc2Prod (tgRefl4D true b_perp (euc2ProdToEuc4 _))).1 = _
    rw [tgRefl4D_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    ext i; fin_cases i <;> simp [tgReflX2D, euc4FstCLM]
  have hJ_snd (z : Euc4) : euc4SndCLM (J z) = tgReflY2D b_perp (euc4SndCLM z) := by
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    change (euc4ToEuc2Prod (tgRefl4D true b_perp (euc2ProdToEuc4 _))).2 = _
    rw [tgRefl4D_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  have hJv_i1 (u : Euc 2) : J_v (ι₁ u) = ι₁ u := by
    change tgRefl4D true sgnV1 (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0)
    rw [tgRefl4D_apply, map_zero]
    exact congrArg euc2ProdToEuc4 (Prod.ext (by ext i; fin_cases i <;> simp [tgReflX2D]) rfl)
  have hJv_i2 (w : Euc 2) : J_v (ι₂ w) = ι₂ (tgReflY2D sgnV1 w) := by
    change tgRefl4D true sgnV1 (euc2ProdToEuc4 (0, w)) = euc2ProdToEuc4 (0, tgReflY2D sgnV1 w)
    rw [tgRefl4D_apply, map_zero]
  have hHsJ_cd : ContDiffOn ℝ ∞ Hs_J (Metric.ball (0 : Euc4) r_Hs) := J.contDiff.comp_contDiffOn hHs'_cd
  have hHsJ0 : Hs_J 0 = 0 := by dsimp only [Hs_J]; rw [hHs'0, map_zero]
  have hHsJ_flat : ∀ u : Euc 2, ‖u‖ < r_Hs → (euc4ToEuc2Prod (Hs_J (euc2ProdToEuc4 (u, 0)))).2 = 0 := fun u hu => by
    change euc4SndCLM (J ((S_s.toEquiv ∘ Ht_s) (euc2ProdToEuc4 (u, 0)))) = 0
    rw [hJ_snd, show euc4SndCLM ((S_s.toEquiv ∘ Ht_s) (euc2ProdToEuc4 (u, 0))) = 0 from hHs'_flat u hu, map_zero]
  have hHeJ_cd : ContDiffOn ℝ ∞ He_J (Metric.ball (0 : Euc4) r_He) :=
    J.contDiff.comp_contDiffOn (hHe'_cd.comp J_v.contDiff.contDiffOn
      fun z hz => by rw [mem_ball_zero_iff, tgRefl4D_norm]; exact mem_ball_zero_iff.mp hz)
  have hHeJ0 : He_J 0 = 0 := by dsimp only [He_J]; rw [map_zero, hHe'0, map_zero]
  have hHeJ_flat : ∀ u : Euc 2, ‖u‖ < r_He → (euc4ToEuc2Prod (He_J (euc2ProdToEuc4 (u, 0)))).2 = 0 := fun u hu => by
    change euc4SndCLM (J ((S_e.toEquiv ∘ Ht_e) (J_v (ι₁ u)))) = 0
    rw [hJv_i1, hJ_snd, show euc4SndCLM ((S_e.toEquiv ∘ Ht_e) (ι₁ u)) = 0 from hHe'_flat u hu, map_zero]
  have hHsJ_fd0 : fderiv ℝ Hs_J 0 = J.comp (fderiv ℝ (S_s.toEquiv ∘ Ht_s) 0) :=
    (J.hasFDerivAt.comp 0
      ((hHs'_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrHs))).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hHeJ_fd0 : fderiv ℝ He_J 0 = J.comp ((fderiv ℝ (S_e.toEquiv ∘ Ht_e) 0).comp J_v) := by
    have h1 : HasFDerivAt (S_e.toEquiv ∘ Ht_e) (fderiv ℝ (S_e.toEquiv ∘ Ht_e) 0) (J_v 0) := by
      rw [map_zero]
      exact ((hHe'_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrHe))).differentiableAt (by simp)).hasFDerivAt
    exact (J.hasFDerivAt.comp 0 (h1.comp 0 J_v.hasFDerivAt)).fderiv
  have hHsJ_A : euc4FstCLM.comp ((fderiv ℝ Hs_J 0).comp ι₁) = ContinuousLinearMap.id ℝ (Euc 2) := by
    apply ContinuousLinearMap.ext; intro u
    simp only [hHsJ_fd0, ContinuousLinearMap.comp_apply, hJ_fst]
    exact congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L u) hHs'_A
  have hHeJ_A : euc4FstCLM.comp ((fderiv ℝ He_J 0).comp ι₁) = ContinuousLinearMap.id ℝ (Euc 2) := by
    apply ContinuousLinearMap.ext; intro u
    simp only [hHeJ_fd0, ContinuousLinearMap.comp_apply, hJ_fst, hJv_i1]
    exact congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L u) hHe'_A
  have hdet_pos_of_decide : ∀ x : ℝ, x ≠ 0 → 0 < (if decide (0 < x) then x else -x) := fun x hx => by
    by_cases h : 0 < x
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith [lt_of_le_of_ne (not_lt.mp h) hx]
  have hCsJ_det : 0 < det2D (euc4SndCLM.comp ((fderiv ℝ Hs_J 0).comp ι₂)) := by
    have hEq : euc4SndCLM.comp ((fderiv ℝ Hs_J 0).comp ι₂) = (tgReflY2D b_perp).comp Cs' := by
      ext w; simp only [hHsJ_fd0, Cs', ContinuousLinearMap.comp_apply, hJ_snd]
    rw [hEq, det2D_tgReflY2D_comp]
    exact hdet_pos_of_decide _ (det2D_ne_zero_of_bijective hCs'_bij)
  have hCeJ_det : 0 < det2D (euc4SndCLM.comp ((fderiv ℝ He_J 0).comp ι₂)) := by
    have hEq : euc4SndCLM.comp ((fderiv ℝ He_J 0).comp ι₂) =
        ((tgReflY2D b_perp).comp Ce').comp (tgReflY2D sgnV1) := by
      ext w; simp only [hHeJ_fd0, Ce', ContinuousLinearMap.comp_apply, hJ_snd, hJv_i2]
    rw [hEq, det2D_comp_tgReflY2D]
    have hne : det2D ((tgReflY2D b_perp).comp Ce') ≠ 0 := by
      rw [det2D_tgReflY2D_comp]; cases b_perp <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_ne_zero] <;>
        exact det2D_ne_zero_of_bijective hCe'_bij
    exact hdet_pos_of_decide _ hne
  have hCsJ_bij : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ Hs_J 0).comp ι₂)) := by
    have hEq : euc4SndCLM.comp ((fderiv ℝ Hs_J 0).comp ι₂) = (tgReflY2D b_perp).comp Cs' := by
      ext w; simp only [hHsJ_fd0, Cs', ContinuousLinearMap.comp_apply, hJ_snd]
    rw [hEq]
    have hrb : Function.Bijective (tgReflY2D b_perp) :=
      ⟨Function.LeftInverse.injective (tgReflY2D_invol b_perp),
       Function.RightInverse.surjective (tgReflY2D_invol b_perp)⟩
    exact hrb.comp hCs'_bij
  have hCeJ_bij : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ He_J 0).comp ι₂)) := by
    have hEq : euc4SndCLM.comp ((fderiv ℝ He_J 0).comp ι₂) =
        ((tgReflY2D b_perp).comp Ce').comp (tgReflY2D sgnV1) := by
      ext w; simp only [hHeJ_fd0, Ce', ContinuousLinearMap.comp_apply, hJ_snd, hJv_i2]
    rw [hEq]
    have hrb : Function.Bijective (tgReflY2D b_perp) :=
      ⟨Function.LeftInverse.injective (tgReflY2D_invol b_perp),
       Function.RightInverse.surjective (tgReflY2D_invol b_perp)⟩
    have hrs : Function.Bijective (tgReflY2D sgnV1) :=
      ⟨Function.LeftInverse.injective (tgReflY2D_invol sgnV1),
       Function.RightInverse.surjective (tgReflY2D_invol sgnV1)⟩
    exact (hrb.comp hCe'_bij).comp hrs
  -- Step 4: Local bounds & outer-annulus clearance for `Hs_J`, `He_J` and `H_start`, `H_end`!
  obtain ⟨r_sm_s, C_Hs, hrsm_s, hrsm_s_lt, hCHs_pos, hHsJ_inj, hHsJ_bd⟩ :=
    exists_idA_germ_local_bounds hrHs hHsJ_cd hHsJ0 hHsJ_flat hHsJ_A hCsJ_bij
  obtain ⟨r_sm_e, C_He, hrsm_e, hrsm_e_lt, hCHe_pos, hHeJ_inj, hHeJ_bd⟩ :=
    exists_idA_germ_local_bounds hrHe hHeJ_cd hHeJ0 hHeJ_flat hHeJ_A hCeJ_bij
  -- Outer annulus `{r_sm ≤ ‖u‖ ≤ r_H / 2}` stays bounded away from `{y = 0}` under `H_start` and `H_end`!
  have hann_clear : ∀ (H : Euc4 → Euc4) (r_sm : ℝ),
      ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc4) r_H) →
      (∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H → (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).1 ≠ 0) →
      0 < r_sm → r_sm < r_H / 2 →
      ∃ c_ann ρ_ann : ℝ, 0 < c_ann ∧ 0 < ρ_ann ∧ ρ_ann ≤ r_H / 4 ∧
        ∀ u w : Euc 2, r_sm ≤ ‖u‖ → ‖u‖ ≤ r_H / 2 → ‖w‖ ≤ ρ_ann →
          c_ann ≤ ‖(euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, w)))).1‖ := by
    intro H r_sm hHcd hHax hrsm hrsm_lt
    let K_ann2 : Set (Euc 2) := {u : Euc 2 | r_sm ≤ ‖u‖ ∧ ‖u‖ ≤ r_H / 2}
    have hKann_cpt : IsCompact K_ann2 := Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      ((Metric.isBounded_closedBall (x := (0 : Euc 2)) (r := r_H / 2)).subset fun u hu =>
        mem_closedBall_zero_iff.mpr hu.2)
    have hKann_ne : K_ann2.Nonempty := ⟨r_sm • euc2E0, by
      have hn : ‖r_sm • euc2E0‖ = r_sm := by
        rw [norm_smul, Real.norm_of_nonneg hrsm.le]
        have h1 : ‖euc2E0‖ = 1 := by
          have hsq : ‖euc2E0‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [euc2E0]
          nlinarith [norm_nonneg euc2E0]
        rw [h1, mul_one]
      exact ⟨hn.ge, hn.le.trans hrsm_lt.le⟩⟩
    have hf_cont : ContinuousOn (fun u : Euc 2 => ‖(euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).1‖) K_ann2 :=
      (euc4FstCLM.continuous.comp_continuousOn
        (hHcd.continuousOn.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
          fun u hu => by
            rw [mem_ball_zero_iff]
            exact (norm_euc2ProdToEuc4_le u 0).trans_lt (by simp; linarith [hu.2]))).norm
    obtain ⟨u0, hu0, hmin⟩ := hKann_cpt.exists_isMinOn hKann_ne hf_cont
    have hc_pos : 0 < ‖(euc4ToEuc2Prod (H (euc2ProdToEuc4 (u0, 0)))).1‖ :=
      norm_pos_iff.mpr (hHax u0 (hrsm.trans_le hu0.1) (hu0.2.trans_lt (half_lt_self hrH)))
    set c0 := ‖(euc4ToEuc2Prod (H (euc2ProdToEuc4 (u0, 0)))).1‖
    -- Compact open neighborhood `V` of `K_ann2 × {0}` where `‖(H(u,w)).1‖ > c0 / 2`:
    let K4 : Set Euc4 := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) '' K_ann2
    have hK4_cpt : IsCompact K4 :=
      hKann_cpt.image (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
    let V4 : Set Euc4 := Metric.ball (0 : Euc4) r_H ∩ {z | c0 / 2 < ‖(euc4ToEuc2Prod (H z)).1‖}
    have hV4_open : IsOpen V4 :=
      (euc4FstCLM.continuous.comp_continuousOn hHcd.continuousOn).norm.isOpen_inter_preimage
        Metric.isOpen_ball (isOpen_lt continuous_const continuous_id)
    have hK4_sub : K4 ⊆ V4 := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]
        exact (norm_euc2ProdToEuc4_le u 0).trans_lt (by simp; linarith [hu.2])
      · change c0 / 2 < ‖(euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).1‖
        have hm : c0 ≤ ‖(euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).1‖ := hmin hu
        linarith only [hm, hc_pos]
    obtain ⟨δ_a, hδa, hth⟩ := hK4_cpt.exists_thickening_subset_open hV4_open hK4_sub
    refine ⟨c0 / 2, min (δ_a / 2) (r_H / 4), half_pos hc_pos, lt_min (half_pos hδa) (by positivity),
      min_le_right _ _, fun u w hu1 hu2 hw => ?_⟩
    have hmem : euc2ProdToEuc4 (u, w) ∈ Metric.thickening δ_a K4 := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨u, ⟨hu1, hu2⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, w) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hsq := norm_euc2ProdToEuc4_sq 0 w; simp at hsq
      rw [hsq]; linarith only [hw.trans (min_le_left _ _), hδa]
    exact (hth hmem).2.le
  obtain ⟨c_ann_s, ρ_ann_s, hcas_pos, hρas_pos, _, hcas_bd⟩ :=
    hann_clear H_start (r_sm_s / 2) hHs_cd hHs_axis (half_pos hrsm_s) (by linarith [hrsm_s_lt, hrHs_le])
  obtain ⟨c_ann_e, ρ_ann_e, hcae_pos, hρae_pos, _, hcae_bd⟩ :=
    hann_clear H_end (r_sm_e / 2) hHe_cd hHe_axis (half_pos hrsm_e) (by linarith [hrsm_e_lt, hrHe_le])
  -- Step 4B: Open-half-tube bounds (`δ_g`, `r_seg`, `r_surj`, `L_G`, `L_S`) before fixing `r` and `ρ`!
  have hSs_symm_axis (s : Euc 2) : S_s.toEquiv.symm (euc2ProdToEuc4 (0, s)) = euc2ProdToEuc4 (0, s) :=
    S_s.toEquiv.injective (by rw [Equiv.apply_symm_apply, hSs_axis s])
  let F₀ : Euc4 → Euc4 := fun q => Γ.toEquiv (S_s.toEquiv.symm q)
  have hF₀_cd : ContDiff ℝ ∞ F₀ := Γ.contDiff_toFun.comp S_s.contDiff_invFun
  have hF₀_axis (s : Euc 2) : F₀ (euc2ProdToEuc4 (0, s)) = euc2ProdToEuc4 (0, s) := by
    dsimp only [F₀]; rw [hSs_symm_axis s, hΓ_axis s]
  have hF₀_0 : F₀ 0 = 0 := by simpa [tg_euc2ProdToEuc4_zero] using hF₀_axis 0
  let G_map : Euc4 → ℝ := g ∘ F₀
  have hF0_pre_open : IsOpen (F₀ ⁻¹' Metric.ball (0 : Euc4) r_H) :=
    Metric.isOpen_ball.preimage hF₀_cd.continuous
  obtain ⟨r_F0, hrF0_pos, hrF0_sub⟩ :=
    Metric.isOpen_iff.mp hF0_pre_open 0 (by simp [hF₀_0, hrH])
  have hGmap_cd : ContDiffOn ℝ ∞ G_map (Metric.ball (0 : Euc4) r_F0) :=
    hg_cd.comp hF₀_cd.contDiffOn fun q hq => hrF0_sub hq
  let e_s0 : Euc4 := euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0])
  have hGmap_s0_pos : 0 < fderiv ℝ G_map 0 e_s0 := by
    let γ : ℝ → Euc4 := fun t => t • e_s0
    have hγ_eq (t : ℝ) : γ t = euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0]) := by
      ext i; fin_cases i <;> simp [γ, e_s0, euc2ProdToEuc4]
    have hGγ : G_map ∘ γ = g ∘ γ := by
      funext t; change g (F₀ (γ t)) = g (γ t); rw [hγ_eq t, hF₀_axis]
    have hdγ : HasDerivAt γ e_s0 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const e_s0
    have hγ0 : γ 0 = 0 := by simp [γ]
    have hdG : HasDerivAt (G_map ∘ γ) (fderiv ℝ G_map 0 e_s0) 0 := by
      have h1 := ((hGmap_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrF0_pos))).differentiableAt (by simp)).hasFDerivAt
      have h1' : HasFDerivAt G_map (fderiv ℝ G_map 0) (γ 0) := by rwa [hγ0]
      exact h1'.comp_hasDerivAt 0 hdγ
    have hdg : HasDerivAt (g ∘ γ) (fderiv ℝ g 0 e_s0) 0 := by
      have h1 := ((hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrH))).differentiableAt (by simp)).hasFDerivAt
      have h1' : HasFDerivAt g (fderiv ℝ g 0) (γ 0) := by rwa [hγ0]
      exact h1'.comp_hasDerivAt 0 hdγ
    rw [hGγ] at hdG
    rw [hdG.unique hdg]; exact hg_s0
  have hGs0_cont : ContinuousOn (fun q : Euc4 => fderiv ℝ G_map q e_s0) (Metric.ball (0 : Euc4) r_F0) :=
    (ContinuousLinearMap.apply ℝ ℝ e_s0).continuous.comp_continuousOn
      (hGmap_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp))
  have hU_pos_open : IsOpen (Metric.ball (0 : Euc4) r_F0 ∩ {q | 0 < fderiv ℝ G_map q e_s0}) :=
    hGs0_cont.isOpen_inter_preimage Metric.isOpen_ball (isOpen_lt continuous_const continuous_id)
  obtain ⟨δ_g0, hδg0_pos, hδg0_sub⟩ :=
    Metric.isOpen_iff.mp hU_pos_open 0 ⟨mem_ball_self hrF0_pos, hGmap_s0_pos⟩
  let δ_g : ℝ := min (δ_g0 / 2) (min (r_F0 / 2) (min (R_sh / 2) (L / 4)))
  have hδg_pos : 0 < δ_g :=
    lt_min (half_pos hδg0_pos) (lt_min (half_pos hrF0_pos) (lt_min (half_pos hRsh) (by positivity)))
  have hδg_cb_sub : Metric.closedBall (0 : Euc4) δ_g ⊆ Metric.ball (0 : Euc4) δ_g0 :=
    Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδg0_pos))
  have hδg_rF0 : δ_g < r_F0 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrF0_pos)
  have hδg_Rsh : δ_g ≤ R_sh / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδg_L4 : δ_g ≤ L / 4 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨L_G0, hLG0⟩ := (isCompact_closedBall (0 : Euc4) δ_g).exists_bound_of_continuousOn
    ((hGmap_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).mono
      (Metric.closedBall_subset_ball hδg_rF0))
  let L_G : ℝ := max 1 L_G0
  have hLG_pos : 0 < L_G := zero_lt_one.trans_le (le_max_left _ _)
  have hGmap_lip : ∀ q₁ ∈ Metric.closedBall (0 : Euc4) δ_g, ∀ q₂ ∈ Metric.closedBall (0 : Euc4) δ_g,
      |G_map q₁ - G_map q₂| ≤ L_G * ‖q₁ - q₂‖ := fun q₁ hq₁ q₂ hq₂ => by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := G_map) (s := Metric.closedBall (0 : Euc4) δ_g)
      (C := L_G)
      (fun q hq => (hGmap_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hδg_rF0 hq))).differentiableAt (by simp))
      (fun q hq => (hLG0 q hq).trans (le_max_right _ _))
      (convex_closedBall _ _) hq₂ hq₁
    simpa [Real.norm_eq_abs] using h
  obtain ⟨L_S0, hLS0⟩ := (isCompact_closedBall (0 : Euc4) R_sh).exists_bound_of_continuousOn
    (S_s.contDiff_invFun.continuous_fderiv (by simp)).continuousOn
  let L_S : ℝ := max 1 L_S0
  have hLS_pos : 0 < L_S := zero_lt_one.trans_le (le_max_left _ _)
  have hSs_symm_lip : ∀ q₁ ∈ Metric.closedBall (0 : Euc4) R_sh, ∀ q₂ ∈ Metric.closedBall (0 : Euc4) R_sh,
      ‖S_s.toEquiv.symm q₁ - S_s.toEquiv.symm q₂‖ ≤ L_S * ‖q₁ - q₂‖ := fun q₁ hq₁ q₂ hq₂ =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (f := S_s.toEquiv.symm) (s := Metric.closedBall (0 : Euc4) R_sh)
      (C := L_S) (fun q _ => S_s.contDiff_invFun.differentiable (by simp) q)
      (fun q hq => (hLS0 q hq).trans (le_max_right _ _))
      (convex_closedBall _ _) hq₂ hq₁
  let δ_pos : ℝ := δ_g / 4
  have hδpos_0 : 0 < δ_pos := by positivity
  let K_seg : Set Euc4 := (fun s₀ : ℝ => euc2ProdToEuc4 (0, WithLp.toLp 2 ![s₀, 0])) '' Set.Icc δ_pos (L / 2 + ε_cap)
  have hKseg_cpt : IsCompact K_seg :=
    isCompact_Icc.image (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i; exact continuous_id; exact continuous_const))))
  have hKseg_sub : K_seg ⊆ O_half := by
    rintro _ ⟨s₀, ⟨hs1, hs2⟩, rfl⟩
    exact hOhalf_seg s₀ (hδpos_0.trans_le hs1) hs2
  obtain ⟨r_seg, hrseg_pos, hrseg_sub⟩ := hKseg_cpt.exists_thickening_subset_open hOhalf_open hKseg_sub
  -- Surjectivity of `f_J u' = euc4FstCLM (Hs_J (u', 0))` near `0`:
  let f_J : Euc 2 → Euc 2 := fun u' => euc4FstCLM (Hs_J (euc2ProdToEuc4 (u', 0)))
  have hfJ_cd : ContDiffOn ℝ ∞ f_J (Metric.ball (0 : Euc 2) r_Hs) :=
    euc4FstCLM.contDiff.comp_contDiffOn (hHsJ_cd.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
      fun u' hu' => by
        rw [mem_ball_zero_iff]
        exact (norm_euc2ProdToEuc4_le u' 0).trans_lt (by simpa [mem_ball_zero_iff] using hu'))
  have hfJ_0 : f_J 0 = 0 := by
    dsimp only [f_J]; rw [tg_euc2ProdToEuc4_zero, hHsJ0, map_zero]
  have hfJ_fd0 : HasFDerivAt f_J (ContinuousLinearMap.id ℝ (Euc 2)) 0 := by
    have h1 := ((hHsJ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrHs))).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun u' : Euc 2 => euc2ProdToEuc4 (u', 0)) ι₁ 0 := ι₁.hasFDerivAt
    have h1' : HasFDerivAt Hs_J (fderiv ℝ Hs_J 0) (euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2))) := by
      rwa [tg_euc2ProdToEuc4_zero]
    have h3 := euc4FstCLM.hasFDerivAt.comp (0 : Euc 2) (h1'.comp (0 : Euc 2) h2)
    rwa [hHsJ_A] at h3
  have hsfJ : HasStrictFDerivAt f_J ((ContinuousLinearEquiv.refl ℝ (Euc 2)) : Euc 2 →L[ℝ] Euc 2) 0 := by
    have h := (hfJ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrHs))).hasStrictFDerivAt (by simp)
    rw [hfJ_fd0.fderiv] at h; exact h
  let locJ := hsfJ.toOpenPartialHomeomorph f_J
  have h0_locJ_src : (0 : Euc 2) ∈ locJ.source := hsfJ.mem_toOpenPartialHomeomorph_source
  have h0_locJ_tgt : (0 : Euc 2) ∈ locJ.target := by
    have h := locJ.map_source h0_locJ_src; change f_J 0 ∈ locJ.target at h; rwa [hfJ_0] at h
  have hlocJ_symm0 : locJ.symm 0 = 0 := by
    have h := locJ.left_inv h0_locJ_src; change locJ.symm (f_J 0) = 0 at h; rwa [hfJ_0] at h
  let V_surj : Set (Euc 2) := locJ.target ∩ locJ.symm ⁻¹' Metric.ball (0 : Euc 2) (min (r_Hs / 2) (r_H / 2))
  have hVsurj_open : IsOpen V_surj :=
    locJ.continuousOn_invFun.isOpen_inter_preimage locJ.open_target Metric.isOpen_ball
  obtain ⟨r_surj, hrsurj_pos, hrsurj_sub⟩ :=
    Metric.isOpen_iff.mp hVsurj_open 0 ⟨h0_locJ_tgt, by simp [hlocJ_symm0, hrHs, hrH]⟩
  have hGmap_pos_y : ∀ y : Euc 2, 0 < ‖y‖ → ‖y‖ < r_surj → 0 < G_map (euc2ProdToEuc4 (y, 0)) := by
    intro y hy0 hy_lt
    have hyV : y ∈ V_surj := hrsurj_sub (mem_ball_zero_iff.mpr hy_lt)
    set u' := locJ.symm y
    have hu'_lt_Hs : ‖u'‖ < r_Hs / 2 := (mem_ball_zero_iff.mp hyV.2).trans_le (min_le_left _ _)
    have hu'_lt_H : ‖u'‖ < r_H / 2 := (mem_ball_zero_iff.mp hyV.2).trans_le (min_le_right _ _)
    have hfu' : f_J u' = y := locJ.right_inv hyV.1
    have hu'_pos : 0 < ‖u'‖ := by
      by_contra hle; push Not at hle
      have hu0 : u' = 0 := norm_le_zero_iff.mp hle
      rw [hu0, hfJ_0] at hfu'; rw [← hfu', norm_zero] at hy0; linarith
    have hHsJ_eq : Hs_J (euc2ProdToEuc4 (u', 0)) = euc2ProdToEuc4 (y, 0) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Hs_J (euc2ProdToEuc4 (u', 0)))]
      exact congrArg euc2ProdToEuc4 (Prod.ext hfu' (hHsJ_flat u' (by linarith only [hu'_lt_Hs, hrHs])))
    have hJ_fix : J (euc2ProdToEuc4 (y, 0)) = euc2ProdToEuc4 (y, 0) := by
      change tgRefl4D true b_perp (euc2ProdToEuc4 (y, 0)) = euc2ProdToEuc4 (y, 0)
      rw [tgRefl4D_apply, map_zero]
      exact congrArg euc2ProdToEuc4 (Prod.ext (by ext i; fin_cases i <;> simp [tgReflX2D]) rfl)
    have hSsHt : S_s.toEquiv (Ht_s (euc2ProdToEuc4 (u', 0))) = euc2ProdToEuc4 (y, 0) := by
      have h1 : J ((S_s.toEquiv ∘ Ht_s) (euc2ProdToEuc4 (u', 0))) = J (euc2ProdToEuc4 (y, 0)) := by
        rw [hJ_fix]; exact hHsJ_eq
      exact (tgRefl4D_invol true b_perp _).symm.trans ((congrArg J h1).trans (tgRefl4D_invol true b_perp _))
    have hF0_eq : F₀ (euc2ProdToEuc4 (y, 0)) = H_start (euc2ProdToEuc4 (u', 0)) := by
      dsimp only [F₀]
      rw [← hSsHt, Equiv.symm_apply_apply]
      dsimp only [Ht_s]; exact Equiv.apply_symm_apply _ _
    change 0 < g (F₀ (euc2ProdToEuc4 (y, 0)))
    rw [hF0_eq]
    exact hg_start u' hu'_pos (by linarith only [hu'_lt_H, hrH])
  -- Step 5: Apply `exists_idA_radial_collar_match_4d` at both ends with COMMON `r` and `ρ`!
  obtain ⟨C_s, rs_lim, hCs, hrs_lim, hmatch_s⟩ :=
    exists_idA_radial_collar_match_4d hrHs hHsJ_cd hHsJ0 hHsJ_flat hHsJ_A hCsJ_det
  obtain ⟨C_e, re_lim, hCe, hre_lim, hmatch_e⟩ :=
    exists_idA_radial_collar_match_4d hrHe hHeJ_cd hHeJ0 hHeJ_flat hHeJ_A hCeJ_det
  let r_half_lim : ℝ := min (min (δ_g / (16 * L_S)) (r_seg / (16 * max 1 C_Γ * L_S))) (r_surj / 4)
  have hrhlim_pos : 0 < r_half_lim :=
    lt_min (lt_min (by positivity) (div_pos hrseg_pos (by have : (0 : ℝ) < max 1 C_Γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _); positivity)))
      (by positivity)
  let r : ℝ := min (min (min r_start_max r_end_max) (min rs_lim re_lim))
    (min (min (r_H / 8) (min (R_sh / 8) r_half_lim))
      (min (min (R_cap / (4 * C_Γ)) (c_ann_s / (4 * C_Γ)))
           (min (c_ann_e / (4 * C_Γ)) (min (r_sm_s / 4) (r_sm_e / 4)))))
  have hr_pos : 0 < r :=
    lt_min (lt_min (lt_min hrs_max hre_max) (lt_min hrs_lim hre_lim))
      (lt_min (lt_min (by positivity) (lt_min (by positivity) hrhlim_pos))
        (lt_min (lt_min (by positivity) (by positivity))
          (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have hr_smax : r ≤ r_start_max := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr_emax : r ≤ r_end_max := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hr_slim : r ≤ rs_lim := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr_elim : r ≤ re_lim := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hr_rH8 : r ≤ r_H / 8 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr_Rsh : r ≤ R_sh / 8 :=
    (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr_hlim : r ≤ r_half_lim :=
    (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hr_δg_LS : 16 * L_S * r ≤ δ_g := by
    have h : r ≤ δ_g / (16 * L_S) := hr_hlim.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * L_S)).mp h; linarith
  have hr_rseg_CΓ : 16 * max 1 C_Γ * L_S * r ≤ r_seg := by
    have hmax1 : (0 : ℝ) < max 1 C_Γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h : r ≤ r_seg / (16 * max 1 C_Γ * L_S) := hr_hlim.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * max 1 C_Γ * L_S)).mp h; linarith
  have hr_surj : r ≤ r_surj / 4 := hr_hlim.trans (min_le_right _ _)
  have hr_Rcap : 4 * C_Γ * r ≤ R_cap := by
    have h : r ≤ R_cap / (4 * C_Γ) :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C_Γ)).mp h]
  have hr_cas : 4 * C_Γ * r ≤ c_ann_s := by
    have h : r ≤ c_ann_s / (4 * C_Γ) :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C_Γ)).mp h]
  have hr_cae : 4 * C_Γ * r ≤ c_ann_e := by
    have h : r ≤ c_ann_e / (4 * C_Γ) :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C_Γ)).mp h]
  have hr_sms : r ≤ r_sm_s / 4 :=
    ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr_sme : r ≤ r_sm_e / 4 :=
    ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  -- Strictly positive minimum `m_r > 0` of `G_map (y, 0)` on the compact annulus `r/4 ≤ ‖y‖ ≤ 2*r`:
  let A_r : Set (Euc 2) := {y : Euc 2 | r / 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * r}
  have hAr_cpt : IsCompact A_r := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    ((Metric.isBounded_closedBall (x := (0 : Euc 2)) (r := 2 * r)).subset fun y hy => mem_closedBall_zero_iff.mpr hy.2)
  have hAr_ne : A_r.Nonempty := ⟨r • euc2E0, by
    have h1 : ‖euc2E0‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc2E0]
    change r / 4 ≤ ‖r • euc2E0‖ ∧ ‖r • euc2E0‖ ≤ 2 * r
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, h1, mul_one]; exact ⟨by linarith, by linarith⟩⟩
  have hGmap_Ar_cont : ContinuousOn (fun y : Euc 2 => G_map (euc2ProdToEuc4 (y, 0))) A_r :=
    hGmap_cd.continuousOn.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun y hy => by
        rw [mem_ball_zero_iff]
        have h1 := norm_euc2ProdToEuc4_le y 0; rw [norm_zero, add_zero] at h1
        have h2 : 2 * r < δ_g := by nlinarith only [hr_δg_LS, hLS_pos, show (1 : ℝ) ≤ L_S from le_max_left _ _, hr_pos]
        linarith only [h1, hy.2, h2, hδg_rF0]
  obtain ⟨y_min, hymin_A, hmin_Ar⟩ := hAr_cpt.exists_isMinOn hAr_ne hGmap_Ar_cont
  set m_r : ℝ := G_map (euc2ProdToEuc4 (y_min, 0))
  have hmr_pos : 0 < m_r :=
    hGmap_pos_y y_min (by linarith only [hymin_A.1, hr_pos]) (by linarith only [hymin_A.2, hr_surj, hr_pos])
  obtain ⟨ρ_s_lim, hρs_pos, _, hmatch_s_ρ⟩ := hmatch_s r hr_pos hr_slim
  obtain ⟨ρ_e_lim, hρe_pos, _, hmatch_e_ρ⟩ := hmatch_e r hr_pos hr_elim
  let w_lim : ℝ := min tubeMaxWidth (1 / 64)
  have hwlim_pos : 0 < w_lim := lt_min tubeMaxWidth_pos (by norm_num)
  let ρ_half_lim : ℝ := min (min (δ_g / (16 * (C_s + 2))) (r_seg / (16 * (C_s + 2)))) (m_r / (8 * L_G * (C_s + 2)))
  have hρhlim_pos : 0 < ρ_half_lim :=
    lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  let ρ : ℝ := min
    (min (min (min ρ_max_in ρ_half_lim) (min ρ_s_lim ρ_e_lim)) (min (R_sh / (4 * C_s)) (R_sh / (4 * C_e))))
    (min (min (min (L / 16) (ε_cap / 4)) ((L / tubeHeight) * w_lim))
      (min (min (min ρ_ann_s ρ_ann_e) (min (r_sm_s / 4) (r_sm_e / 4)))
        (min (min (r / (1024 * C_Hs)) (r / (1024 * C_He)))
             (min (L / (4 * C_Hs)) (L / (4 * C_He))))))
  have hρ_pos : 0 < ρ :=
    lt_min (lt_min (lt_min (lt_min hρ_max_in hρhlim_pos) (lt_min hρs_pos hρe_pos)) (lt_min (by positivity) (by positivity)))
      (lt_min (lt_min (lt_min (by positivity) (by positivity)) (mul_pos (div_pos hL tubeHeight_pos) hwlim_pos))
        (lt_min (lt_min (lt_min hρas_pos hρae_pos) (lt_min (by positivity) (by positivity)))
          (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))))
  have hρ_in : ρ ≤ ρ_max_in := ((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hρ_hlim : ρ ≤ ρ_half_lim := ((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hρ_δg : 16 * (C_s + 2) * ρ ≤ δ_g := by
    have h := hρ_hlim.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (C_s + 2))).mp h; linarith
  have hρ_rseg : 16 * (C_s + 2) * ρ ≤ r_seg := by
    have h := hρ_hlim.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (C_s + 2))).mp h; linarith
  have hρ_mr : 8 * L_G * (C_s + 2) * ρ ≤ m_r := by
    have h := hρ_hlim.trans (min_le_right _ _)
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * L_G * (C_s + 2))).mp h; linarith
  have hρ_s : ρ ≤ ρ_s_lim := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ_e : ρ ≤ ρ_e_lim := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hρ_Cs : C_s * ρ ≤ R_sh / 4 := by
    have h : ρ ≤ R_sh / (4 * C_s) := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C_s)).mp h; linarith
  have hρ_Ce : C_e * ρ ≤ R_sh / 4 := by
    have h : ρ ≤ R_sh / (4 * C_e) := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C_e)).mp h; linarith
  have hρ_L16 : ρ ≤ L / 16 :=
    (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ_ε4 : ρ ≤ ε_cap / 4 :=
    (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ_wlim : ρ ≤ (L / tubeHeight) * w_lim :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ_as : ρ ≤ ρ_ann_s :=
    ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ_ae : ρ ≤ ρ_ann_e :=
    ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ_sms : ρ ≤ r_sm_s / 4 :=
    ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ_sme : ρ ≤ r_sm_e / 4 :=
    ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hρ_CHs_r : C_Hs * ρ ≤ r / 1024 := by
    have h : ρ ≤ r / (1024 * C_Hs) :=
      ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 1024 * C_Hs)).mp h; linarith
  have hρ_CHe_r : C_He * ρ ≤ r / 1024 := by
    have h : ρ ≤ r / (1024 * C_He) :=
      ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 1024 * C_He)).mp h; linarith
  have hρ_CHs_L : C_Hs * ρ ≤ L / 4 := by
    have h : ρ ≤ L / (4 * C_Hs) :=
      ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C_Hs)).mp h; linarith
  have hρ_CHe_L : C_He * ρ ≤ L / 4 := by
    have h : ρ ≤ L / (4 * C_He) :=
      ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C_He)).mp h; linarith
  let wScale : ℝ := (tubeHeight / L) * ρ
  have hw0 : 0 < wScale := mul_pos (div_pos tubeHeight_pos hL) hρ_pos
  have hw_eq_ρ : (L / tubeHeight) * wScale = ρ := by
    dsimp only [wScale]; field_simp [hL.ne', tubeHeight_pos.ne']
  have hw_le_lim : wScale ≤ w_lim := by
    have h1 := mul_le_mul_of_nonneg_left hρ_wlim (div_nonneg tubeHeight_pos.le hL.le)
    have h2 : (tubeHeight / L) * ((L / tubeHeight) * w_lim) = w_lim := by
      field_simp [hL.ne', tubeHeight_pos.ne']
    linarith
  have hw_le_max : wScale ≤ tubeMaxWidth := hw_le_lim.trans (min_le_left _ _)
  have hw_le_64 : wScale ≤ 1 / 64 := hw_le_lim.trans (min_le_right _ _)
  obtain ⟨Θ_s, hΘs_cd, hΘs_lo, hΘs_hi, hΘs_bij, hΘs_inj, hΘs_eq61, hΘs_bd⟩ := hmatch_s_ρ ρ hρ_pos hρ_s
  obtain ⟨Θ_e, hΘe_cd, hΘe_lo, hΘe_hi, hΘe_bij, hΘe_inj, hΘe_eq61, hΘe_bd⟩ := hmatch_e_ρ ρ hρ_pos hρ_e
  -- Step 6: Patch `φ_pre` on `U_tube = U₀ ∪ U₁ ∪ U₂` (with `D₀(y, s) = (r • y, s)`)!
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
    have hf : euc4FstCLM (w - euc2ProdToEuc4 (0, pL)) = (euc4ToEuc2Prod w).1 := by
      rw [map_sub]; change (euc4ToEuc2Prod w).1 - (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, sub_zero]
    have hs : euc4SndCLM (w - euc2ProdToEuc4 (0, pL)) = (euc4ToEuc2Prod w).2 - pL := by
      rw [map_sub]; change (euc4ToEuc2Prod w).2 - (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change euc2ProdToEuc4 (euc4FstCLM (w - euc2ProdToEuc4 (0, pL)),
      ρ⁻¹ • euc4SndCLM (w - euc2ProdToEuc4 (0, pL))) = _
    rw [hf, hs]
  have hsc₁_bij : Function.Bijective sc₁ := by
    let inv₁ : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ρ • euc4SndCLM))
    refine ⟨Function.LeftInverse.injective (g := inv₁) (fun w => ?_),
      Function.RightInverse.surjective (g := inv₁) (fun w => ?_)⟩
    · dsimp only [inv₁, sc₁]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply]
      change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM w, ρ⁻¹ • euc4SndCLM w))).1,
        ρ • (euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM w, ρ⁻¹ • euc4SndCLM w))).2) = w
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod w
    · dsimp only [inv₁, sc₁]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply]
      change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM w, ρ • euc4SndCLM w))).1,
        ρ⁻¹ • (euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM w, ρ • euc4SndCLM w))).2) = w
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod w
  let D₀ : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((r • euc4FstCLM).prod euc4SndCLM)
  have hD₀_apply (w : Euc4) : D₀ w = euc2ProdToEuc4 (r • (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2) := rfl
  have hD₀_bij : Function.Bijective D₀ := by
    let inv₀ : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((r⁻¹ • euc4FstCLM).prod euc4SndCLM)
    refine ⟨Function.LeftInverse.injective (g := inv₀) (fun w => ?_),
      Function.RightInverse.surjective (g := inv₀) (fun w => ?_)⟩
    · dsimp only [inv₀, D₀]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply]
      change euc2ProdToEuc4 (r⁻¹ • (euc4ToEuc2Prod (euc2ProdToEuc4 (r • euc4FstCLM w, euc4SndCLM w))).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 (r • euc4FstCLM w, euc4SndCLM w))).2) = w
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod w
    · dsimp only [inv₀, D₀]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply]
      change euc2ProdToEuc4 (r • (euc4ToEuc2Prod (euc2ProdToEuc4 (r⁻¹ • euc4FstCLM w, euc4SndCLM w))).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 (r⁻¹ • euc4FstCLM w, euc4SndCLM w))).2) = w
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod w
  let φ_pre : Euc4 → Euc4 := fun w =>
    if ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64 then D₀ w
    else if (euc4ToEuc2Prod w).2 0 < L / 2 then Θ_s (sc₁ w)
    else axisL + Θ_e (sc₂ w)
  have hU₁_sc : ∀ w ∈ U₁, sc₁ w ∈ {z : Euc4 | 57 / 64 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 65 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 5 / 4} := fun w hw => by
    rw [hsc₁_apply]; simp only [Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨hw.1.le, hw.2.1.le, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), inv_mul_eq_div, div_le_iff₀ hρ_pos]
    exact hw.2.2.le
  have hU₂_sc : ∀ w ∈ U₂, sc₂ w ∈ {z : Euc4 | 57 / 64 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 65 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 5 / 4} := fun w hw => by
    rw [hsc₂_apply]; simp only [Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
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
    rw [hsub] at h0; linarith [(abs_le.mp h0).1, hw.2.2, hρ_L16]
  have hφpre_U0 : ∀ w ∈ U₀, φ_pre w = D₀ w := fun w hw => ite_eq_left hw.le
  have hφpre_U1 : ∀ w ∈ U₁, φ_pre w = Θ_s (sc₁ w) := fun w hw => by
    dsimp only [φ_pre]; split_ifs with h58 hx0
    · rw [hsc₁_apply, hΘs_lo _ _ (by linarith [hw.1]) (by linarith)
        (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), inv_mul_eq_div, div_lt_iff₀ hρ_pos]; linarith [hw.2.2])]
      rw [hD₀_apply, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
    · rfl
    · exact False.elim (hx0 (hU₁_x0 w hw))
  have hφpre_U2 : ∀ w ∈ U₂, φ_pre w = axisL + Θ_e (sc₂ w) := fun w hw => by
    dsimp only [φ_pre]; split_ifs with h58 hx0
    · rw [hsc₂_apply, hΘe_lo _ _ (by linarith [hw.1]) (by linarith)
        (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), inv_mul_eq_div, div_lt_iff₀ hρ_pos]; linarith [hw.2.2])]
      rw [hD₀_apply, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
      ext i; fin_cases i <;> simp [axisL, pL, euc2ProdToEuc4]
    · exact False.elim (not_lt.mpr (hU₂_x0 w hw).le hx0)
    · rfl
  have hφpre_cd : ContDiffOn ℝ ∞ φ_pre U_tube := fun w hw => by
    rcases hw with (h0 | h1) | h2
    · exact ((D₀.contDiff.contDiffAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU₀_open.mem_nhds h0) hφpre_U0)).contDiffWithinAt)
    · have hsc_mem : sc₁ w ∈ {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} := by
        have h := hU₁_sc w h1; exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
      have hopen_c : IsOpen {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
          ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
            (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
      exact (((hΘs_cd.contDiffAt (hopen_c.mem_nhds hsc_mem)).comp w sc₁.contDiff.contDiffAt).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU₁_open.mem_nhds h1) hφpre_U1)).contDiffWithinAt
    · have hsc_mem : sc₂ w ∈ {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} := by
        have h := hU₂_sc w h2; exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
      have hopen_c : IsOpen {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
          ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
            (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
      have hsc2_cd : ContDiff ℝ ∞ sc₂ := sc₁.contDiff.comp (contDiff_id.sub contDiff_const)
      exact ((contDiffAt_const.add ((hΘe_cd.contDiffAt (hopen_c.mem_nhds hsc_mem)).comp w hsc2_cd.contDiffAt)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU₂_open.mem_nhds h2) hφpre_U2)).contDiffWithinAt
  have hφpre_bij : ∀ w ∈ U_tube, Function.Bijective (fderiv ℝ φ_pre w) := fun w hw => by
    rcases hw with (h0 | h1) | h2
    · rw [(Filter.eventuallyEq_of_mem (hU₀_open.mem_nhds h0) hφpre_U0).fderiv_eq, D₀.fderiv]; exact hD₀_bij
    · rw [(Filter.eventuallyEq_of_mem (hU₁_open.mem_nhds h1) hφpre_U1).fderiv_eq]
      have hsc := hU₁_sc w h1
      have hopen_c : IsOpen {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
          ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
            (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
      have hsc_mem : sc₁ w ∈ {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
        ⟨by linarith [hsc.1], by linarith [hsc.2.1], by linarith [hsc.2.2]⟩
      have hd := (hΘs_cd.contDiffAt (hopen_c.mem_nhds hsc_mem)).differentiableAt (by simp)
      change Function.Bijective (fderiv ℝ (Θ_s ∘ sc₁) w)
      rw [(hd.hasFDerivAt.comp w sc₁.hasFDerivAt).fderiv]
      exact (hΘs_bij _ hsc).comp hsc₁_bij
    · rw [(Filter.eventuallyEq_of_mem (hU₂_open.mem_nhds h2) hφpre_U2).fderiv_eq]
      have hsc := hU₂_sc w h2
      have hopen_c : IsOpen {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
          ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
            (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
      have hsc_mem : sc₂ w ∈ {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
        ⟨by linarith [hsc.1], by linarith [hsc.2.1], by linarith [hsc.2.2]⟩
      have hd := (hΘe_cd.contDiffAt (hopen_c.mem_nhds hsc_mem)).differentiableAt (by simp)
      have hfd : HasFDerivAt (fun x => axisL + Θ_e (sc₂ x)) ((fderiv ℝ Θ_e (sc₂ w)).comp sc₁) w := by
        have hsub : HasFDerivAt (fun x => x - axisL) (ContinuousLinearMap.id ℝ Euc4) w := (hasFDerivAt_id w).sub_const axisL
        have := (hasFDerivAt_const axisL w).fun_add (hd.hasFDerivAt.comp w (sc₁.hasFDerivAt.comp w hsub))
        simpa using this
      rw [hfd.fderiv]; exact (hΘe_bij _ hsc).comp hsc₁_bij
  -- Separation bounds for `Θ_s` and `Θ_e` on `{58/64 < ‖w.1‖}`:
  have hsc₁_fst (w : Euc4) : (euc4ToEuc2Prod (sc₁ w)).1 = (euc4ToEuc2Prod w).1 := by
    rw [hsc₁_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hsc₂_fst (w : Euc4) : (euc4ToEuc2Prod (sc₂ w)).1 = (euc4ToEuc2Prod w).1 := by
    rw [hsc₂_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hΘs_gt58 : ∀ w ∈ U₁, 58 / 64 < ‖(euc4ToEuc2Prod w).1‖ →
      (58 / 64) * r < ‖(euc4ToEuc2Prod (Θ_s (sc₁ w))).1‖ := fun w hw h58 => by
    have hsc := hU₁_sc w hw
    by_cases h61 : ‖(euc4ToEuc2Prod w).1‖ ≤ 61 / 64
    · have heq := hΘs_eq61 _ hsc (by rw [hsc₁_fst]; exact h61)
      rw [heq, hsc₁_fst, norm_smul, Real.norm_of_nonneg hr_pos.le]
      nlinarith only [h58, hr_pos]
    · push Not at h61
      have hbd := (hΘs_bd _ hsc).1
      rw [hsc₁_fst] at hbd
      have htri := norm_sub_norm_le (r • (euc4ToEuc2Prod w).1) (euc4ToEuc2Prod (Θ_s (sc₁ w))).1
      rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hr_pos.le] at htri
      nlinarith only [h61, hbd, htri, hr_pos]
  have hΘe_gt58 : ∀ w ∈ U₂, 58 / 64 < ‖(euc4ToEuc2Prod w).1‖ →
      (58 / 64) * r < ‖(euc4ToEuc2Prod (axisL + Θ_e (sc₂ w))).1‖ := fun w hw h58 => by
    have hsc := hU₂_sc w hw
    have hfst : (euc4ToEuc2Prod (axisL + Θ_e (sc₂ w))).1 = (euc4ToEuc2Prod (Θ_e (sc₂ w))).1 := by
      change euc4FstCLM (axisL + Θ_e (sc₂ w)) = _
      rw [map_add]; simp [axisL, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hfst]
    by_cases h61 : ‖(euc4ToEuc2Prod w).1‖ ≤ 61 / 64
    · have heq := hΘe_eq61 _ hsc (by rw [hsc₂_fst]; exact h61)
      rw [heq, hsc₂_fst, norm_smul, Real.norm_of_nonneg hr_pos.le]
      nlinarith only [h58, hr_pos]
    · push Not at h61
      have hbd := (hΘe_bd _ hsc).1
      rw [hsc₂_fst] at hbd
      have htri := norm_sub_norm_le (r • (euc4ToEuc2Prod w).1) (euc4ToEuc2Prod (Θ_e (sc₂ w))).1
      rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hr_pos.le] at htri
      nlinarith only [h61, hbd, htri, hr_pos]
  have hφpre_inj : Set.InjOn φ_pre U_tube := by
    have hR0 : ∀ w, ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64 → ‖(euc4ToEuc2Prod (D₀ w)).1‖ ≤ (58 / 64) * r := fun w hw => by
      rw [hD₀_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith
    have hR1_x : ∀ w ∈ U₁, (euc4ToEuc2Prod (Θ_s (sc₁ w))).2 0 < L / 2 := fun w hw => by
      have h0 : |(euc4ToEuc2Prod (Θ_s (sc₁ w))).2 0| ≤ ‖(euc4ToEuc2Prod (Θ_s (sc₁ w))).2‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
      linarith [(abs_le.mp h0).2, (hΘs_bd _ (hU₁_sc w hw)).2, hρ_Cs, hRsh_L]
    have hR2_x : ∀ w ∈ U₂, L / 2 < (euc4ToEuc2Prod (axisL + Θ_e (sc₂ w))).2 0 := fun w hw => by
      have h0 : |(euc4ToEuc2Prod (Θ_e (sc₂ w))).2 0| ≤ ‖(euc4ToEuc2Prod (Θ_e (sc₂ w))).2‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
      have hadd : (euc4ToEuc2Prod (axisL + Θ_e (sc₂ w))).2 0 = L + (euc4ToEuc2Prod (Θ_e (sc₂ w))).2 0 := by
        change (euc4SndCLM (axisL + Θ_e (sc₂ w))) 0 = _
        rw [map_add]; simp [axisL, pL, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hadd]; linarith [(abs_le.mp h0).1, (hΘe_bd _ (hU₂_sc w hw)).2, hρ_Ce, hRsh_L]
    have hsplit : ∀ w ∈ U_tube,
        ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64 ∨ (w ∈ U₁ ∧ 58 / 64 < ‖(euc4ToEuc2Prod w).1‖) ∨
        (w ∈ U₂ ∧ 58 / 64 < ‖(euc4ToEuc2Prod w).1‖) := fun w hw => by
      by_cases h58 : ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64
      · exact Or.inl h58
      · push Not at h58
        rcases hw with (h0 | h1) | h2
        · exact False.elim (not_lt_of_ge h58.le h0)
        · exact Or.inr (Or.inl ⟨h1, h58⟩)
        · exact Or.inr (Or.inr ⟨h2, h58⟩)
    intro w₁ hw₁ w₂ hw₂ hEq
    rcases hsplit w₁ hw₁ with h1_0 | ⟨h1_1, h1_58⟩ | ⟨h1_2, h1_58⟩ <;>
      rcases hsplit w₂ hw₂ with h2_0 | ⟨h2_1, h2_58⟩ | ⟨h2_2, h2_58⟩
    · have e1 : φ_pre w₁ = D₀ w₁ := ite_eq_left h1_0
      have e2 : φ_pre w₂ = D₀ w₂ := ite_eq_left h2_0
      rw [e1, e2] at hEq; exact hD₀_bij.1 hEq
    · exfalso; have e1 : φ_pre w₁ = D₀ w₁ := ite_eq_left h1_0
      rw [e1, hφpre_U1 w₂ h2_1] at hEq
      have a := hR0 w₁ h1_0; rw [hEq] at a; linarith [hΘs_gt58 w₂ h2_1 h2_58]
    · exfalso; have e1 : φ_pre w₁ = D₀ w₁ := ite_eq_left h1_0
      rw [e1, hφpre_U2 w₂ h2_2] at hEq
      have a := hR0 w₁ h1_0; rw [hEq] at a; linarith [hΘe_gt58 w₂ h2_2 h2_58]
    · exfalso; have e2 : φ_pre w₂ = D₀ w₂ := ite_eq_left h2_0
      rw [hφpre_U1 w₁ h1_1, e2] at hEq
      have b := hR0 w₂ h2_0; rw [← hEq] at b; linarith [hΘs_gt58 w₁ h1_1 h1_58]
    · rw [hφpre_U1 w₁ h1_1, hφpre_U1 w₂ h2_1] at hEq
      exact hsc₁_bij.1 (hΘs_inj (hU₁_sc w₁ h1_1) (hU₁_sc w₂ h2_1) hEq)
    · exfalso; rw [hφpre_U1 w₁ h1_1, hφpre_U2 w₂ h2_2] at hEq
      have a := hR1_x w₁ h1_1; rw [hEq] at a; linarith [hR2_x w₂ h2_2]
    · exfalso; have e2 : φ_pre w₂ = D₀ w₂ := ite_eq_left h2_0
      rw [hφpre_U2 w₁ h1_2, e2] at hEq
      have b := hR0 w₂ h2_0; rw [← hEq] at b; linarith [hΘe_gt58 w₁ h1_2 h1_58]
    · exfalso; rw [hφpre_U2 w₁ h1_2, hφpre_U1 w₂ h2_1] at hEq
      have a := hR2_x w₁ h1_2; rw [hEq] at a; linarith [hR1_x w₂ h2_1]
    · rw [hφpre_U2 w₁ h1_2, hφpre_U2 w₂ h2_2] at hEq
      exact sub_left_inj.mp (hsc₁_bij.1 (hΘe_inj (hU₂_sc w₁ h1_2) (hU₂_sc w₂ h2_2) (add_left_cancel hEq)))
  -- Step 7: Compose `Γ ∘ S_both.symm ∘ J ∘ φ_pre`!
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
  have hSeL_out : ∀ z : Euc4, z ∉ Metric.ball axisL R_sh → S_eL.toEquiv z = z := fun z hz => by
    change S_e.toEquiv (z - axisL) + axisL = z
    rw [hSe_out _ (by rw [mem_ball_zero_iff]; simpa [Metric.mem_ball, dist_eq_norm] using hz), sub_add_cancel]
  have hSeL_fst : ∀ z : Euc4, euc4FstCLM (S_eL.toEquiv z) = euc4FstCLM z := fun z => by
    change euc4FstCLM (S_e.toEquiv (z - axisL) + axisL) = _
    rw [map_add, hSe_fst, map_sub, sub_add_cancel]
  have hSboth_fst : ∀ z : Euc4, euc4FstCLM (S_both.toEquiv z) = euc4FstCLM z := fun z => by
    change euc4FstCLM (S_eL.toEquiv (S_s.toEquiv z)) = _; rw [hSeL_fst, hSs_fst]
  have hSboth_symm_fst : ∀ z : Euc4, euc4FstCLM (S_both.toEquiv.symm z) = euc4FstCLM z := fun z => by
    have h := hSboth_fst (S_both.toEquiv.symm z); rw [Equiv.apply_symm_apply] at h; exact h.symm
  have hball_disj : ∀ z : Euc4, z ∈ Metric.ball (0 : Euc4) R_sh → z ∉ Metric.ball axisL R_sh := fun z hz hL' => by
    rw [mem_ball_zero_iff] at hz; rw [Metric.mem_ball, dist_eq_norm] at hL'
    have htri := norm_add_le (axisL - z) z
    rw [sub_add_cancel, haxisL_norm, norm_sub_rev] at htri; linarith [hRsh_L]
  have hSboth_symm_ball0 : ∀ w : Euc4, w ∈ Metric.ball (0 : Euc4) R_sh →
      S_both.toEquiv.symm w = S_s.toEquiv.symm w ∧ S_both.toEquiv.symm w ∈ Metric.ball (0 : Euc4) R_sh := fun w hw => by
    have hmem : S_s.toEquiv.symm w ∈ Metric.ball (0 : Euc4) R_sh := by
      by_contra hnot
      have h1 := hSs_out (S_s.toEquiv.symm w) hnot; rw [Equiv.apply_symm_apply] at h1; exact hnot (h1 ▸ hw)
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
      have h1 := hSeL_out (S_eL.toEquiv.symm w) hnot; rw [Equiv.apply_symm_apply] at h1; exact hnot (h1 ▸ hw)
    have happly : S_both.toEquiv (S_eL.toEquiv.symm w) = w := by
      change S_eL.toEquiv (S_s.toEquiv (S_eL.toEquiv.symm w)) = w
      rw [hSs_out _ (fun h0 => hball_disj _ h0 hmem), Equiv.apply_symm_apply]
    have heq : S_both.toEquiv.symm w = S_eL.toEquiv.symm w :=
      S_both.toEquiv.injective (by rw [Equiv.apply_symm_apply, happly])
    exact ⟨heq, heq ▸ hmem⟩
  have hSboth_symm_out : ∀ w : Euc4, w ∉ Metric.ball (0 : Euc4) R_sh →
      w ∉ Metric.ball axisL R_sh → S_both.toEquiv.symm w = w := fun w h0 hL' => by
    have happly : S_both.toEquiv w = w := by
      change S_eL.toEquiv (S_s.toEquiv w) = w; rw [hSs_out w h0, hSeL_out w hL']
    exact S_both.toEquiv.injective (by rw [Equiv.apply_symm_apply, happly])
  let φ_euc : Euc4 → Euc4 := fun w => Γ.toEquiv (S_both.toEquiv.symm (J (φ_pre w)))
  have hJ_bij : Function.Bijective J :=
    ⟨Function.LeftInverse.injective (tgRefl4D_invol true b_perp),
     Function.RightInverse.surjective (tgRefl4D_invol true b_perp)⟩
  have hφeuc_cd : ContDiffOn ℝ ∞ φ_euc U_tube :=
    Γ.contDiff_toFun.comp_contDiffOn (S_both.contDiff_invFun.comp_contDiffOn (J.contDiff.comp_contDiffOn hφpre_cd))
  have hφeuc_bij : ∀ w ∈ U_tube, Function.Bijective (fderiv ℝ φ_euc w) := fun w hw => by
    have h1 : HasFDerivAt Γ.toEquiv (fderiv ℝ Γ.toEquiv (S_both.toEquiv.symm (J (φ_pre w))))
        (S_both.toEquiv.symm (J (φ_pre w))) :=
      (Γ.contDiff_toFun.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt S_both.toEquiv.symm (fderiv ℝ S_both.toEquiv.symm (J (φ_pre w)))
        (J (φ_pre w)) :=
      (S_both.contDiff_invFun.differentiable (by simp) _).hasFDerivAt
    have h3 : HasFDerivAt (fun x => J (φ_pre x)) (J.comp (fderiv ℝ φ_pre w)) w :=
      J.hasFDerivAt.comp w ((hφpre_cd.contDiffAt (hUtube_open.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
    have htot : HasFDerivAt φ_euc
        ((fderiv ℝ Γ.toEquiv (S_both.toEquiv.symm (J (φ_pre w)))).comp
          ((fderiv ℝ S_both.toEquiv.symm (J (φ_pre w))).comp (J.comp (fderiv ℝ φ_pre w)))) w :=
      h1.comp w (h2.comp w h3)
    rw [htot.fderiv]
    exact (Γ.bijective_fderiv _).comp ((S_both.symm.bijective_fderiv _).comp (hJ_bij.comp (hφpre_bij w hw)))
  have hφeuc_inj : Set.InjOn φ_euc U_tube := fun w₁ hw₁ w₂ hw₂ hEq =>
    hφpre_inj hw₁ hw₂ (hJ_bij.1 (S_both.toEquiv.symm.injective (Γ.toEquiv.injective hEq)))
  -- `tubeNeck4D 1 L wScale '' K_ann_wide ⊆ U_tube`:
  have hTube_in : ∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 → tubeNeck4D 1 L wScale z ∈ U_tube := fun z hlo hhi hv => by
    set u := (euc4ToEuc2Prod z).1; set v := (euc4ToEuc2Prod z).2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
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
        exact ⟨by linarith only [h575], by linarith only [hhi], by nlinarith only [hv, hρ_pos]⟩
    · push Not at hhi78
      by_cases hlo58 : ‖u‖ ≤ 5 / 8
      · rw [tubeNeck4D_inner_collar hw_eq_ρ (by linarith only [hlo]) hlo58]
        have hu_pos : 0 < ‖u‖ := by linarith only [hlo]
        have hrad_eq : ‖((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u‖ = 3 / 2 - ‖u‖ := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith only [hhi]) (inv_nonneg.mpr hu_pos.le)),
            mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
        by_cases h575 : 3 / 2 - ‖u‖ < 58 / 64
        · exact Or.inl (Or.inl (by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ < 58 / 64; rwa [euc4ToEuc2Prod_euc2ProdToEuc4, hrad_eq]))
        · push Not at h575
          refine Or.inr ?_
          change 57 / 64 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ∧
            ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ < 65 / 64 ∧
            ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 - pL‖ < (5 / 4) * ρ
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, hrad_eq]
          have hsub : pL + ρ • tgReflX2D false v - pL = ρ • tgReflX2D false v := add_sub_cancel_left _ _
          change 57 / 64 < 3 / 2 - ‖u‖ ∧ 3 / 2 - ‖u‖ < 65 / 64 ∧ ‖pL + ρ • tgReflX2D false v - pL‖ < (5 / 4) * ρ
          rw [hsub, norm_smul, Real.norm_of_nonneg hρ_pos.le, tgReflX2D_norm]
          exact ⟨by linarith only [h575], by linarith only [hlo], by nlinarith only [hv, hρ_pos]⟩
      · push Not at hlo58
        have hmid := tubeNeck4D_mid_rad_bounds (L := L) (u := u) (v := v) hw0 hw_le_64 hlo58.le hhi78.le (by linarith only [hv])
        exact Or.inl (Or.inl (show tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v)) ∈ U₀ from by
          change ‖(euc4ToEuc2Prod (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v)))).1‖ < 58 / 64
          linarith only [hmid.2]))
  -- Helper: bound on `‖(φ_pre w).1‖` for `w = tubeNeck4D 1 L wScale z` on `K_ann_wide`!
  have hφpre_fst_le : ∀ w ∈ U_tube, ‖(euc4ToEuc2Prod w).1‖ ≤ 65 / 64 →
      ‖(euc4ToEuc2Prod (φ_pre w)).1‖ ≤ (261 / 256) * r := fun w hw h65 => by
    by_cases h58 : ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64
    · have e0 : φ_pre w = D₀ w := ite_eq_left h58
      rw [e0, hD₀_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr_pos.le]
      nlinarith only [h58, hr_pos]
    · push Not at h58
      rcases hw with (h0 | h1) | h2
      · exact False.elim (not_lt_of_ge h58.le h0)
      · rw [hφpre_U1 w h1]
        have hbd := (hΘs_bd _ (hU₁_sc w h1)).1
        rw [hsc₁_fst] at hbd
        have htri := norm_add_le ((euc4ToEuc2Prod (Θ_s (sc₁ w))).1 - r • (euc4ToEuc2Prod w).1) (r • (euc4ToEuc2Prod w).1)
        rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hr_pos.le] at htri
        nlinarith only [h65, hbd, htri, hr_pos]
      · rw [hφpre_U2 w h2]
        have hfst : (euc4ToEuc2Prod (axisL + Θ_e (sc₂ w))).1 = (euc4ToEuc2Prod (Θ_e (sc₂ w))).1 := by
          change euc4FstCLM (axisL + Θ_e (sc₂ w)) = _
          rw [map_add]; simp [axisL, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hfst]
        have hbd := (hΘe_bd _ (hU₂_sc w h2)).1
        rw [hsc₂_fst] at hbd
        have htri := norm_add_le ((euc4ToEuc2Prod (Θ_e (sc₂ w))).1 - r • (euc4ToEuc2Prod w).1) (r • (euc4ToEuc2Prod w).1)
        rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hr_pos.le] at htri
        nlinarith only [h65, hbd, htri, hr_pos]
  -- Helper: `J (Θ_s (sc₁ w)) ∈ ball 0 R_sh` for `w ∈ U₁`, and `J (axisL + Θ_e (sc₂ w)) ∈ ball axisL R_sh` for `w ∈ U₂`:
  have hU1_ball0 : ∀ w ∈ U₁, J (Θ_s (sc₁ w)) ∈ Metric.ball (0 : Euc4) R_sh := fun w hw => by
    rw [mem_ball_zero_iff, tgRefl4D_norm]
    have h1 := norm_euc2ProdToEuc4_le (euc4ToEuc2Prod (Θ_s (sc₁ w))).1 (euc4ToEuc2Prod (Θ_s (sc₁ w))).2
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    have hsc := hU₁_sc w hw
    have hbd := hΘs_bd _ hsc
    rw [hsc₁_fst] at hbd
    have htri := norm_add_le ((euc4ToEuc2Prod (Θ_s (sc₁ w))).1 - r • (euc4ToEuc2Prod w).1) (r • (euc4ToEuc2Prod w).1)
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hr_pos.le] at htri
    nlinarith only [hw.2.1, hbd.1, hbd.2, htri, h1, hr_pos, hr_Rsh, hρ_Cs, hRsh]
  have hU2_ballL : ∀ w ∈ U₂, J (axisL + Θ_e (sc₂ w)) ∈ Metric.ball axisL R_sh := fun w hw => by
    rw [map_add, tgRefl4D_fix_axis, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, tgRefl4D_norm]
    have h1 := norm_euc2ProdToEuc4_le (euc4ToEuc2Prod (Θ_e (sc₂ w))).1 (euc4ToEuc2Prod (Θ_e (sc₂ w))).2
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    have hsc := hU₂_sc w hw
    have hbd := hΘe_bd _ hsc
    rw [hsc₂_fst] at hbd
    have htri := norm_add_le ((euc4ToEuc2Prod (Θ_e (sc₂ w))).1 - r • (euc4ToEuc2Prod w).1) (r • (euc4ToEuc2Prod w).1)
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hr_pos.le] at htri
    nlinarith only [hw.2.1, hbd.1, hbd.2, htri, h1, hr_pos, hr_Rsh, hρ_Ce, hRsh]
  -- Exact outer collar match:
  have hOuter_match : ∀ u v : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ 129 / 128 → ‖v‖ ≤ 9 / 8 →
      φ_euc (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v))) =
        H_start (euc2ProdToEuc4 (r • u, ρ • v)) := fun u v hu1 hu2 hv => by
    rw [tubeNeck4D_outer_collar hw_eq_ρ (by linarith only [hu1])]
    have hwU₁ : euc2ProdToEuc4 (u, ρ • v) ∈ U₁ := by
      change 57 / 64 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, ρ • v))).1‖ ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, ρ • v))).1‖ < 65 / 64 ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, ρ • v))).2‖ < (5 / 4) * ρ
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρ_pos.le]
      exact ⟨by linarith only [hu1], by linarith only [hu2], by nlinarith only [hv, hρ_pos]⟩
    have hsc_eq : sc₁ (euc2ProdToEuc4 (u, ρ • v)) = euc2ProdToEuc4 (u, v) := by
      rw [hsc₁_apply, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
    dsimp only [φ_euc]
    rw [hφpre_U1 _ hwU₁, (hSboth_symm_ball0 _ (hU1_ball0 _ hwU₁)).1, hsc_eq,
      hΘs_hi u v hu1 (by linarith only [hu2]) (by linarith only [hv])]
    dsimp only [Hs_J, Ht_s, Function.comp_apply]
    rw [tgRefl4D_invol, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  -- Exact inner collar match:
  have hInner_match : ∀ u v : Euc 2, 63 / 128 ≤ ‖u‖ → ‖u‖ ≤ 65 / 128 → ‖v‖ ≤ 9 / 8 →
      φ_euc (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v))) =
        axisL + H_end (euc2ProdToEuc4 (r • tgReflX2D b_q (((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u),
          ρ • tgReflY2D sgnV1 (tgReflX2D false v))) := fun u v hu1 hu2 hv => by
    have hu_pos : 0 < ‖u‖ := by linarith only [hu1]
    rw [tubeNeck4D_inner_collar hw_eq_ρ hu_pos (by linarith only [hu2])]
    set u' : Euc 2 := ((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u
    have hu'_norm : ‖u'‖ = 3 / 2 - ‖u‖ := by
      dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith only [hu2]) (inv_nonneg.mpr hu_pos.le)),
        mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
    have hwU₂ : euc2ProdToEuc4 (u', pL + ρ • tgReflX2D false v) ∈ U₂ := by
      change 57 / 64 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ < 65 / 64 ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 - pL‖ < (5 / 4) * ρ
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu'_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hρ_pos.le, tgReflX2D_norm]
      exact ⟨by linarith only [hu2], by linarith only [hu1], by nlinarith only [hv, hρ_pos]⟩
    have hsc_eq : sc₂ (euc2ProdToEuc4 (u', pL + ρ • tgReflX2D false v)) =
        euc2ProdToEuc4 (u', tgReflX2D false v) := by
      rw [hsc₂_apply, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hρ_pos.ne', one_smul]
    dsimp only [φ_euc]
    rw [hφpre_U2 _ hwU₂, (hSboth_symm_ballL _ (hU2_ballL _ hwU₂)).1, hsc_eq,
      hΘe_hi u' (tgReflX2D false v) (by linarith only [hu'_norm, hu2]) (by linarith only [hu'_norm, hu1])
        (by rw [tgReflX2D_norm]; linarith only [hv])]
    change Γ.toEquiv (S_e.toEquiv.symm (J (axisL + He_J (euc2ProdToEuc4 (r • u', ρ • tgReflX2D false v))) - axisL) + axisL) = _
    rw [J.map_add, tgRefl4D_fix_axis, add_sub_cancel_left]
    dsimp only [He_J, Ht_e, Function.comp_apply]
    rw [tgRefl4D_invol, Equiv.symm_apply_apply, sub_add_cancel, Equiv.apply_symm_apply]
    have hJv_eq : J_q (J_v (euc2ProdToEuc4 (r • u', ρ • tgReflX2D false v))) =
        euc2ProdToEuc4 (r • tgReflX2D b_q u', ρ • tgReflY2D sgnV1 (tgReflX2D false v)) := by
      dsimp only [J_q, J_v]
      rw [tgRefl4D_apply, tgRefl4D_apply]
      congr 1; apply Prod.ext
      · dsimp only
        have h1 : tgReflX2D true u' = u' := by ext i; fin_cases i <;> simp [tgReflX2D]
        rw [map_smul, h1, map_smul]
      · dsimp only
        have h2 : tgReflY2D true (tgReflY2D sgnV1 (tgReflX2D false v)) = tgReflY2D sgnV1 (tgReflX2D false v) := by
          ext i; fin_cases i <;> simp [tgReflY2D]
        rw [map_smul, map_smul, h2]
    rw [hJv_eq]
  -- Box bounds & guide-arc avoidance:
  have hBox_bounds : ∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 →
      let p := φ_euc (tubeNeck4D 1 L wScale z)
      0 < ‖(euc4ToEuc2Prod p).1‖ ∧ ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
      |(euc4ToEuc2Prod p).2 1| ≤ ε_cap := by
    intro z hlo hhi hv
    set u := (euc4ToEuc2Prod z).1; set v := (euc4ToEuc2Prod z).2
    have hz_eq : z = euc2ProdToEuc4 (u, v) := (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    set w := tubeNeck4D 1 L wScale z
    have hw_U : w ∈ U_tube := hTube_in z hlo hhi hv
    have hw_rad : 0 < ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 65 / 64 := by
      dsimp only [w]; rw [hz_eq]
      by_cases h78 : 7 / 8 ≤ ‖u‖
      · rw [tubeNeck4D_outer_collar hw_eq_ρ h78, euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
      · by_cases h58 : ‖u‖ ≤ 5 / 8
        · rw [tubeNeck4D_inner_collar hw_eq_ρ (by linarith only [hlo]) h58, euc4ToEuc2Prod_euc2ProdToEuc4]
          have hu_pos : 0 < ‖u‖ := by linarith only [hlo]
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith only [hhi]) (inv_nonneg.mpr hu_pos.le)),
            mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
          exact ⟨by linarith only [hhi], by linarith only [hlo]⟩
        · have hmid := tubeNeck4D_mid_rad_bounds (L := L) (u := u) (v := v) hw0 hw_le_64 (le_of_not_ge h58) (le_of_not_ge h78) (by linarith only [hv])
          exact ⟨hmid.1, by linarith only [hmid.2]⟩
    have hw_snd : (euc4ToEuc2Prod w).2 0 ∈ Set.Icc (-2 * ρ) (L + 2 * ρ) ∧ |(euc4ToEuc2Prod w).2 1| ≤ 2 * ρ := by
      have hv0 : |v 0| ≤ 9 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
      have hv1 : |v 1| ≤ 9 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
      dsimp only [w]; rw [hz_eq]
      by_cases h78 : 7 / 8 ≤ ‖u‖
      · rw [tubeNeck4D_outer_collar hw_eq_ρ h78, euc4ToEuc2Prod_euc2ProdToEuc4]
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ_pos]
        exact ⟨⟨by nlinarith only [(abs_le.mp hv0).1, hρ_pos], by nlinarith only [(abs_le.mp hv0).2, hρ_pos, hL]⟩,
          by nlinarith only [hv1, hρ_pos]⟩
      · by_cases h58 : ‖u‖ ≤ 5 / 8
        · rw [tubeNeck4D_inner_collar hw_eq_ρ (by linarith only [hlo]) h58, euc4ToEuc2Prod_euc2ProdToEuc4]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tgReflX2D,
            LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
            abs_mul, abs_of_pos hρ_pos]
          exact ⟨⟨by nlinarith only [(abs_le.mp hv0).2, hρ_pos, hL], by nlinarith only [(abs_le.mp hv0).1, hρ_pos]⟩,
            by nlinarith only [hv1, hρ_pos]⟩
        · dsimp only [tubeNeck4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          have ht0 : 0 ≤ 2 * (1 - ‖u‖) := by linarith only [not_le.mp h78]
          have ht1 : 2 * (1 - ‖u‖) ≤ 1 := by linarith only [not_le.mp h58]
          have hS0 := tubeS0_bounds ht0 ht1
          have hcos : |Real.cos (tubeAngle (2 * (1 - ‖u‖)))| ≤ 1 := Real.abs_cos_le_one _
          have hterm : |(L / tubeHeight) * (wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖))))| ≤ (9 / 8) * ρ := by
            have heq : (L / tubeHeight) * (wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) =
                ρ * (v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) := by rw [← hw_eq_ρ]; ring
            rw [heq, abs_mul, abs_mul, abs_of_pos hρ_pos]
            nlinarith only [(mul_le_of_le_one_right (abs_nonneg _) hcos).trans hv0, hρ_pos]
          have hS_lo : 0 ≤ (L / tubeHeight) * tubeS0 (2 * (1 - ‖u‖)) := mul_nonneg (div_nonneg hL.le tubeHeight_pos.le) hS0.1
          have hS_hi : (L / tubeHeight) * tubeS0 (2 * (1 - ‖u‖)) ≤ L := by
            have := mul_le_mul_of_nonneg_left hS0.2 (div_nonneg hL.le tubeHeight_pos.le)
            rwa [div_mul_cancel₀ L tubeHeight_pos.ne'] at this
          have hs0_eq : (L / tubeHeight) * (tubeS0 (2 * (1 - ‖u‖)) + wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) =
              (L / tubeHeight) * tubeS0 (2 * (1 - ‖u‖)) + (L / tubeHeight) * (wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) := by ring
          constructor
          · change (L / tubeHeight) * (tubeS0 (2 * (1 - ‖u‖)) + wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) ∈ _
            rw [hs0_eq]
            exact ⟨by linarith only [(abs_le.mp hterm).1, hS_lo, hρ_pos], by linarith only [(abs_le.mp hterm).2, hS_hi, hρ_pos]⟩
          · change |(L / tubeHeight) * wScale * v 1| ≤ 2 * ρ
            rw [hw_eq_ρ, abs_mul, abs_of_pos hρ_pos]; nlinarith only [hv1, hρ_pos]
    -- First coordinate nonzero & `≤ R_cap`:
    have hpre_pos : 0 < ‖(euc4ToEuc2Prod (φ_pre w)).1‖ := by
      by_cases h58 : ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64
      · have e0 : φ_pre w = D₀ w := ite_eq_left h58
        rw [e0, hD₀_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr_pos.le]
        exact mul_pos hr_pos hw_rad.1
      · push Not at h58
        rcases hw_U with (h0 | h1) | h2
        · exact False.elim (not_lt_of_ge h58.le h0)
        · rw [hφpre_U1 w h1]; linarith only [hΘs_gt58 w h1 h58, hr_pos]
        · rw [hφpre_U2 w h2]; linarith only [hΘe_gt58 w h2 h58, hr_pos]
    have hpre_le := hφpre_fst_le w hw_U hw_rad.2
    have hq_fst : euc4FstCLM (S_both.toEquiv.symm (J (φ_pre w))) = euc4FstCLM (φ_pre w) := by
      rw [hSboth_symm_fst, hJ_fst]
    have hp_pos : 0 < ‖(euc4ToEuc2Prod (φ_euc w)).1‖ := by
      by_contra hle; push Not at hle
      have h0 : euc4FstCLM (φ_euc w) = 0 := norm_le_zero_iff.mp hle
      have hinv := (hΓ_norm (φ_euc w)).2
      rw [h0, norm_zero, mul_zero] at hinv
      dsimp only [φ_euc] at hinv
      rw [Equiv.symm_apply_apply, hq_fst] at hinv
      exact not_le_of_gt hpre_pos hinv
    have hp_le : ‖(euc4ToEuc2Prod (φ_euc w)).1‖ ≤ R_cap := by
      have h1 := (hΓ_norm (S_both.toEquiv.symm (J (φ_pre w)))).1
      rw [hq_fst] at h1
      have h2 : C_Γ * ‖euc4FstCLM (φ_pre w)‖ ≤ C_Γ * ((261 / 256) * r) :=
        mul_le_mul_of_nonneg_left hpre_le hCΓ_pos.le
      change ‖euc4FstCLM (φ_euc w)‖ ≤ R_cap
      dsimp only [φ_euc]
      nlinarith only [h1, h2, hr_Rcap, hCΓ_pos, hr_pos]
    -- Second coordinate (`Γ` fixes `snd` identically!):
    have hp_snd : (euc4ToEuc2Prod (φ_euc w)).2 = (euc4ToEuc2Prod (S_both.toEquiv.symm (J (φ_pre w)))).2 :=
      hΓ_snd _
    refine ⟨hp_pos, hp_le, ?_⟩
    rw [hp_snd]
    by_cases hb0 : J (φ_pre w) ∈ Metric.ball (0 : Euc4) R_sh
    · have hmem := (hSboth_symm_ball0 _ hb0).2; rw [mem_ball_zero_iff] at hmem
      have h20 : |(euc4ToEuc2Prod (S_both.toEquiv.symm (J (φ_pre w)))).2 0| ≤ ‖S_both.toEquiv.symm (J (φ_pre w))‖ :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (S_both.toEquiv.symm (J (φ_pre w)))).2 0).trans (norm_snd_le_euc4 _)
      have h21 : |(euc4ToEuc2Prod (S_both.toEquiv.symm (J (φ_pre w)))).2 1| ≤ ‖S_both.toEquiv.symm (J (φ_pre w))‖ :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (S_both.toEquiv.symm (J (φ_pre w)))).2 1).trans (norm_snd_le_euc4 _)
      exact ⟨⟨by linarith only [(abs_le.mp h20).1, hmem, hRsh_ε, hεcap], by linarith only [(abs_le.mp h20).2, hmem, hRsh_ε, hεcap, hL]⟩,
        by linarith only [h21, hmem, hRsh_ε, hεcap]⟩
    · by_cases hbL : J (φ_pre w) ∈ Metric.ball axisL R_sh
      · have hmem := (hSboth_symm_ballL _ hbL).2; rw [Metric.mem_ball, dist_eq_norm] at hmem
        have h20 : |(S_both.toEquiv.symm (J (φ_pre w)) - axisL) 2| ≤ ‖S_both.toEquiv.symm (J (φ_pre w)) - axisL‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (S_both.toEquiv.symm (J (φ_pre w)) - axisL) 2
        have h21 : |(S_both.toEquiv.symm (J (φ_pre w)) - axisL) 3| ≤ ‖S_both.toEquiv.symm (J (φ_pre w)) - axisL‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (S_both.toEquiv.symm (J (φ_pre w)) - axisL) 3
        have hc2 : (S_both.toEquiv.symm (J (φ_pre w)) - axisL) 2 =
            (euc4ToEuc2Prod (S_both.toEquiv.symm (J (φ_pre w)))).2 0 - L := by
          simp [axisL, pL, euc2ProdToEuc4, euc4ToEuc2Prod]
        have hc3 : (S_both.toEquiv.symm (J (φ_pre w)) - axisL) 3 =
            (euc4ToEuc2Prod (S_both.toEquiv.symm (J (φ_pre w)))).2 1 := by
          simp [axisL, pL, euc2ProdToEuc4, euc4ToEuc2Prod]
        rw [hc2] at h20; rw [hc3] at h21
        exact ⟨⟨by linarith only [(abs_le.mp h20).1, hmem, hRsh_ε, hεcap, hL], by linarith only [(abs_le.mp h20).2, hmem, hRsh_ε, hεcap]⟩,
          by linarith only [h21, hmem, hRsh_ε, hεcap]⟩
      · rw [hSboth_symm_out _ hb0 hbL]
        have h58 : ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64 := by
          by_contra hgt; push Not at hgt
          rcases hw_U with (h0 | h1) | h2
          · exact not_lt_of_ge hgt.le h0
          · exact hb0 (by rw [hφpre_U1 w h1]; exact hU1_ball0 w h1)
          · exact hbL (by rw [hφpre_U2 w h2]; exact hU2_ballL w h2)
        have e0 : φ_pre w = D₀ w := ite_eq_left h58
        rw [e0, hD₀_apply, tgRefl4D_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
        have h0 : (tgReflY2D b_perp (euc4ToEuc2Prod w).2) 0 = (euc4ToEuc2Prod w).2 0 := by cases b_perp <;> simp [tgReflY2D]
        have h1 : |(tgReflY2D b_perp (euc4ToEuc2Prod w).2) 1| = |(euc4ToEuc2Prod w).2 1| := by cases b_perp <;> simp [tgReflY2D]
        rw [h0, h1]
        exact ⟨⟨by linarith only [hw_snd.1.1, hρ_ε4, hρ_pos], by linarith only [hw_snd.1.2, hρ_ε4, hρ_pos]⟩,
          by linarith only [hw_snd.2, hρ_ε4, hρ_pos]⟩
  -- Step 8: Start-Sheet Disjointness (`1/2 ≤ ‖u‖ < 1`, `r ≤ ‖u_s‖ ≤ r_H / 2`, `‖w_s‖ ≤ ρ`)!
  have hStart_disj : ∀ u v u_s w_s : Euc 2, 1 / 2 ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ 1 →
      r ≤ ‖u_s‖ → ‖u_s‖ ≤ r_H / 2 → ‖w_s‖ ≤ ρ →
      φ_euc (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v))) ≠
        H_start (euc2ProdToEuc4 (u_s, w_s)) := by
    intro u v u_s w_s hu1 hu2 hv hus1 hus2 hws hEq
    set w := tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v))
    have hw_U : w ∈ U_tube := hTube_in (euc2ProdToEuc4 (u, v))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hu1])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hu2])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv])
    have hw_rad1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 := by
      dsimp only [w]
      by_cases h78 : 7 / 8 ≤ ‖u‖
      · rw [tubeNeck4D_outer_collar hw_eq_ρ h78, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hu2]
      · by_cases h58 : ‖u‖ ≤ 5 / 8
        · rw [tubeNeck4D_inner_collar hw_eq_ρ (by linarith only [hu1]) h58, euc4ToEuc2Prod_euc2ProdToEuc4]
          have hu_pos : 0 < ‖u‖ := by linarith only [hu1]
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith only [hu2]) (inv_nonneg.mpr hu_pos.le)),
            mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]; linarith only [hu1]
        · linarith only [(tubeNeck4D_mid_rad_bounds (L := L) (u := u) (v := v) hw0 hw_le_64
            (le_of_not_ge h58) (le_of_not_ge h78) (by linarith only [hv])).2]
    -- Case A: `r_sm_s / 2 ≤ ‖u_s‖ ≤ r_H / 2` — excluded by `c_ann_s`!
    by_cases hbig : r_sm_s / 2 ≤ ‖u_s‖
    · have hc := hcas_bd u_s w_s hbig hus2 (hws.trans hρ_as)
      have h1 := (hΓ_norm (S_both.toEquiv.symm (J (φ_pre w)))).1
      rw [hSboth_symm_fst, hJ_fst] at h1
      have hpre_le := hφpre_fst_le w hw_U (by linarith only [hw_rad1])
      have h2 : C_Γ * ‖euc4FstCLM (φ_pre w)‖ ≤ C_Γ * ((261 / 256) * r) :=
        mul_le_mul_of_nonneg_left hpre_le hCΓ_pos.le
      have hEq_fst : ‖euc4FstCLM (φ_euc w)‖ = ‖(euc4ToEuc2Prod (H_start (euc2ProdToEuc4 (u_s, w_s)))).1‖ :=
        congrArg (fun x => ‖(euc4ToEuc2Prod x).1‖) hEq
      nlinarith only [hc, h1, h2, hEq_fst, hr_cas, hCΓ_pos, hr_pos]
    · push Not at hbig
      -- Case B: `r ≤ ‖u_s‖ < r_sm_s / 2`! Apply `J ∘ S_both ∘ Γ⁻¹`:
      have hws_sm : ‖w_s‖ < r_sm_s := hws.trans_lt (by linarith only [hρ_sms, hrsm_s])
      have hHsJ_b := hHsJ_bd u_s w_s (by linarith only [hbig, hrsm_s]) hws_sm
      have hHsJ_fst_ge : (254 / 256) * r < ‖(euc4ToEuc2Prod (Hs_J (euc2ProdToEuc4 (u_s, w_s)))).1‖ := by
        have htri := norm_sub_norm_le u_s (euc4ToEuc2Prod (Hs_J (euc2ProdToEuc4 (u_s, w_s)))).1
        rw [norm_sub_rev] at htri
        have hCHw : C_Hs * ‖w_s‖ ≤ r / 1024 :=
          (mul_le_mul_of_nonneg_left hws hCHs_pos.le).trans hρ_CHs_r
        have h1 : (511 / 512) * ‖u_s‖ ≤ ‖(euc4ToEuc2Prod (Hs_J (euc2ProdToEuc4 (u_s, w_s)))).1‖ + r / 1024 := by
          linarith only [htri, hHsJ_b.1, hCHw]
        nlinarith only [h1, hus1, hr_pos]
      have hHsJ_snd_le : ‖(euc4ToEuc2Prod (Hs_J (euc2ProdToEuc4 (u_s, w_s)))).2‖ ≤ L / 4 :=
        hHsJ_b.2.trans ((mul_le_mul_of_nonneg_left hws hCHs_pos.le).trans hρ_CHs_L)
      have hSs_notL : S_s.toEquiv (Ht_s (euc2ProdToEuc4 (u_s, w_s))) ∉ Metric.ball axisL R_sh := by
        intro hmem
        rw [Metric.mem_ball, dist_eq_norm] at hmem
        have hJ_s : ‖(euc4ToEuc2Prod (S_s.toEquiv (Ht_s (euc2ProdToEuc4 (u_s, w_s))))).2‖ =
            ‖(euc4ToEuc2Prod (Hs_J (euc2ProdToEuc4 (u_s, w_s)))).2‖ := by
          dsimp only [Hs_J, Function.comp_apply]
          change ‖euc4SndCLM _‖ = ‖euc4SndCLM (J _)‖; rw [hJ_snd, tgReflY2D_norm]
        have h2 : |(S_s.toEquiv (Ht_s (euc2ProdToEuc4 (u_s, w_s))) - axisL) 2| ≤ R_sh :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (S_s.toEquiv (Ht_s (euc2ProdToEuc4 (u_s, w_s))) - axisL) 2).trans hmem.le
        have hc2 : (S_s.toEquiv (Ht_s (euc2ProdToEuc4 (u_s, w_s))) - axisL) 2 =
            (euc4ToEuc2Prod (S_s.toEquiv (Ht_s (euc2ProdToEuc4 (u_s, w_s))))).2 0 - L := by
          simp [axisL, pL, euc2ProdToEuc4, euc4ToEuc2Prod]
        rw [hc2] at h2
        have h0 : |(euc4ToEuc2Prod (S_s.toEquiv (Ht_s (euc2ProdToEuc4 (u_s, w_s))))).2 0| ≤ L / 4 := by
          exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (S_s.toEquiv (Ht_s (euc2ProdToEuc4 (u_s, w_s))))).2 0).trans (hJ_s.trans_le hHsJ_snd_le)
        linarith only [(abs_le.mp h2).1, (abs_le.mp h0).2, hRsh_L, hL]
      have hEq_pre : φ_pre w = Hs_J (euc2ProdToEuc4 (u_s, w_s)) := by
        have h1 : S_both.toEquiv.symm (J (φ_pre w)) = Ht_s (euc2ProdToEuc4 (u_s, w_s)) := by
          have := congrArg Γ.toEquiv.symm hEq
          simpa only [φ_euc, Ht_s, Equiv.symm_apply_apply] using this
        have h2 : J (φ_pre w) = S_both.toEquiv (Ht_s (euc2ProdToEuc4 (u_s, w_s))) := by
          rw [← h1, Equiv.apply_symm_apply]
        have h3 : S_both.toEquiv (Ht_s (euc2ProdToEuc4 (u_s, w_s))) = S_s.toEquiv (Ht_s (euc2ProdToEuc4 (u_s, w_s))) :=
          hSeL_out _ hSs_notL
        rw [h3] at h2
        have h4 := congrArg J h2
        rwa [tgRefl4D_invol] at h4
      by_cases h58 : ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64
      · have e0 : φ_pre w = D₀ w := ite_eq_left h58
        rw [e0, hD₀_apply] at hEq_pre
        have hnorm_lhs : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (r • (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2))).1‖ ≤ (58 / 64) * r := by
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith only [h58, hr_pos]
        rw [hEq_pre] at hnorm_lhs; linarith only [hnorm_lhs, hHsJ_fst_ge, hr_pos]
      · push Not at h58
        rcases hw_U with (h0 | h1) | h2
        · exact not_lt_of_ge h58.le h0
        · have h78 : 7 / 8 ≤ ‖u‖ := by
            by_contra hlt; push Not at hlt
            by_cases h58u : ‖u‖ ≤ 5 / 8
            · have hw_in : w = euc2ProdToEuc4 (((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u, pL + ρ • tgReflX2D false v) :=
                tubeNeck4D_inner_collar hw_eq_ρ (by linarith only [hu1]) h58u
              have hx0 := hU₁_x0 w h1
              rw [hw_in, euc4ToEuc2Prod_euc2ProdToEuc4] at hx0
              have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pL, tgReflX2D,
                LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
                Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero] at hx0
              nlinarith only [hx0, (abs_le.mp hv0).2, hρ_L16, hρ_pos, hL]
            · linarith only [h58, (tubeNeck4D_mid_rad_bounds (L := L) (u := u) (v := v) hw0 hw_le_64
                (le_of_not_ge h58u) hlt.le (by linarith only [hv])).2]
          have hw_eq : w = euc2ProdToEuc4 (u, ρ • v) := tubeNeck4D_outer_collar hw_eq_ρ h78
          rw [hφpre_U1 w h1] at hEq_pre
          by_cases h63 : ‖u‖ ≤ 63 / 64
          · have hbd := (hΘs_bd _ (hU₁_sc w h1)).1
            have hsc_fst : (euc4ToEuc2Prod (sc₁ w)).1 = u := by
              rw [hsc₁_fst, hw_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [hsc_fst, hEq_pre] at hbd
            have htri := norm_add_le ((euc4ToEuc2Prod (Θ_s (sc₁ w))).1 - r • u) (r • u)
            rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hr_pos.le, hEq_pre] at htri
            nlinarith only [hHsJ_fst_ge, hbd, htri, h63, hr_pos]
          · push Not at h63
            have hsc_eq : sc₁ w = euc2ProdToEuc4 (u, v) := by
              rw [hw_eq, hsc₁_apply, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
            rw [hsc_eq, hΘs_hi u v h63.le (by linarith only [hu2]) (by linarith only [hv])] at hEq_pre
            have hm1 : euc2ProdToEuc4 (r • u, ρ • v) ∈ Metric.ball (0 : Euc4) r_sm_s := by
              rw [mem_ball_zero_iff]
              have h1' := norm_euc2ProdToEuc4_le (r • u) (ρ • v)
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hr_pos.le, Real.norm_of_nonneg hρ_pos.le] at h1'
              nlinarith only [h1', hu2, hv, hr_sms, hρ_sms, hr_pos, hρ_pos]
            have hm2 : euc2ProdToEuc4 (u_s, w_s) ∈ Metric.ball (0 : Euc4) r_sm_s := by
              rw [mem_ball_zero_iff]
              exact (norm_euc2ProdToEuc4_le u_s w_s).trans_lt (by linarith only [hbig, hws, hρ_sms, hrsm_s])
            have hpt := hHsJ_inj hm1 hm2 hEq_pre
            have hfst := congrArg (fun z => ‖(euc4ToEuc2Prod z).1‖) hpt
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
              Real.norm_of_nonneg hr_pos.le] at hfst
            nlinarith only [hfst, hu2, hus1, hr_pos]
        · rw [hφpre_U2 w h2] at hEq_pre
          have h0 : |(euc4ToEuc2Prod (Θ_e (sc₂ w))).2 0| ≤ ‖(euc4ToEuc2Prod (Θ_e (sc₂ w))).2‖ :=
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (Θ_e (sc₂ w))).2 0
          have hadd : (euc4ToEuc2Prod (axisL + Θ_e (sc₂ w))).2 0 = L + (euc4ToEuc2Prod (Θ_e (sc₂ w))).2 0 := by
            change (euc4SndCLM (axisL + Θ_e (sc₂ w))) 0 = _
            rw [map_add]; simp [axisL, pL, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
          have hR2 : L / 2 < (euc4ToEuc2Prod (axisL + Θ_e (sc₂ w))).2 0 := by
            rw [hadd]; linarith only [(abs_le.mp h0).1, (hΘe_bd _ (hU₂_sc w h2)).2, hρ_Ce, hRsh_L, hL]
          have hR1 : (euc4ToEuc2Prod (Hs_J (euc2ProdToEuc4 (u_s, w_s)))).2 0 ≤ L / 4 :=
            (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (Hs_J (euc2ProdToEuc4 (u_s, w_s)))).2 0).trans hHsJ_snd_le)).2
          rw [hEq_pre] at hR2; linarith only [hR1, hR2, hL]
  -- Step 9: End-Sheet Disjointness (`1/2 < ‖u‖ ≤ 1`, `r ≤ ‖u_e‖ ≤ r_H / 2`, `‖w_e‖ ≤ ρ`)!
  have hEnd_disj : ∀ u v u_e w_e : Euc 2, 1 / 2 < ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      r ≤ ‖u_e‖ → ‖u_e‖ ≤ r_H / 2 → ‖w_e‖ ≤ ρ →
      φ_euc (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v))) ≠
        axisL + H_end (euc2ProdToEuc4 (u_e, w_e)) := by
    intro u v u_e w_e hu1 hu2 hv hue1 hue2 hwe hEq
    set w := tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v))
    have hw_U : w ∈ U_tube := hTube_in (euc2ProdToEuc4 (u, v))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hu1])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hu2])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv])
    have hw_rad1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 := by
      dsimp only [w]
      by_cases h78 : 7 / 8 ≤ ‖u‖
      · rw [tubeNeck4D_outer_collar hw_eq_ρ h78, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hu2]
      · by_cases h58 : ‖u‖ ≤ 5 / 8
        · rw [tubeNeck4D_inner_collar hw_eq_ρ (by linarith only [hu1]) h58, euc4ToEuc2Prod_euc2ProdToEuc4]
          have hu_pos : 0 < ‖u‖ := by linarith only [hu1]
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith only [hu2]) (inv_nonneg.mpr hu_pos.le)),
            mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]; linarith only [hu1]
        · linarith only [(tubeNeck4D_mid_rad_bounds (L := L) (u := u) (v := v) hw0 hw_le_64
            (le_of_not_ge h58) (le_of_not_ge h78) (by linarith only [hv])).2]
    -- Case A: `r_sm_e / 2 ≤ ‖u_e‖ ≤ r_H / 2` — excluded by `c_ann_e`!
    by_cases hbig : r_sm_e / 2 ≤ ‖u_e‖
    · have hc := hcae_bd u_e w_e hbig hue2 (hwe.trans hρ_ae)
      have h1 := (hΓ_norm (S_both.toEquiv.symm (J (φ_pre w)))).1
      rw [hSboth_symm_fst, hJ_fst] at h1
      have hpre_le := hφpre_fst_le w hw_U (by linarith only [hw_rad1])
      have h2 : C_Γ * ‖euc4FstCLM (φ_pre w)‖ ≤ C_Γ * ((261 / 256) * r) :=
        mul_le_mul_of_nonneg_left hpre_le hCΓ_pos.le
      have hEq_fst : ‖euc4FstCLM (φ_euc w)‖ = ‖(euc4ToEuc2Prod (H_end (euc2ProdToEuc4 (u_e, w_e)))).1‖ := by
        have h' := congrArg (fun x => ‖euc4FstCLM x‖) hEq
        rw [map_add] at h'
        have ha0 : euc4FstCLM axisL = 0 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, pL))).1 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [ha0, zero_add] at h'
        exact h'
      nlinarith only [hc, h1, h2, hEq_fst, hr_cae, hCΓ_pos, hr_pos]
    · push Not at hbig
      -- Case B: `r ≤ ‖u_e‖ < r_sm_e / 2`!
      set u_e' : Euc 2 := tgReflX2D b_q u_e
      set w_e' : Euc 2 := tgReflY2D sgnV1 w_e
      have hue'_norm : ‖u_e'‖ = ‖u_e‖ := tgReflX2D_norm b_q u_e
      have hwe'_norm : ‖w_e'‖ = ‖w_e‖ := tgReflY2D_norm sgnV1 w_e
      have hwe'_sm : ‖w_e'‖ < r_sm_e := by rw [hwe'_norm]; linarith only [hwe, hρ_sme, hrsm_e]
      have hHeJ_b := hHeJ_bd u_e' w_e' (by rw [hue'_norm]; linarith only [hbig, hrsm_e]) hwe'_sm
      have hHeJ_fst_ge : (254 / 256) * r < ‖(euc4ToEuc2Prod (He_J (euc2ProdToEuc4 (u_e', w_e')))).1‖ := by
        have htri := norm_sub_norm_le u_e' (euc4ToEuc2Prod (He_J (euc2ProdToEuc4 (u_e', w_e')))).1
        rw [norm_sub_rev] at htri
        have hCHw : C_He * ‖w_e'‖ ≤ r / 1024 := by
          rw [hwe'_norm]; exact (mul_le_mul_of_nonneg_left hwe hCHe_pos.le).trans hρ_CHe_r
        have h1 : (511 / 512) * ‖u_e'‖ ≤ ‖(euc4ToEuc2Prod (He_J (euc2ProdToEuc4 (u_e', w_e')))).1‖ + r / 1024 := by
          linarith only [htri, hHeJ_b.1, hCHw]
        rw [hue'_norm] at h1; nlinarith only [h1, hue1, hr_pos]
      have hHeJ_snd_le : ‖(euc4ToEuc2Prod (He_J (euc2ProdToEuc4 (u_e', w_e')))).2‖ ≤ L / 4 := by
        refine hHeJ_b.2.trans ?_; rw [hwe'_norm]
        exact (mul_le_mul_of_nonneg_left hwe hCHe_pos.le).trans hρ_CHe_L
      have hJqJv : J_q (J_v (euc2ProdToEuc4 (u_e', w_e'))) = euc2ProdToEuc4 (u_e, w_e) := by
        dsimp only [J_q, J_v, u_e', w_e']
        rw [tgRefl4D_apply, tgRefl4D_apply]
        congr 1; apply Prod.ext
        · have h1 : tgReflX2D true (tgReflX2D b_q u_e) = tgReflX2D b_q u_e := by
            ext i; fin_cases i <;> simp [tgReflX2D]
          rw [h1, tgReflX2D_invol]
        · have h2 : tgReflY2D true (tgReflY2D sgnV1 (tgReflY2D sgnV1 w_e)) = tgReflY2D sgnV1 (tgReflY2D sgnV1 w_e) := by
            ext i; fin_cases i <;> simp [tgReflY2D]
          rw [h2, tgReflY2D_invol]
      set z_e : Euc4 := Γ.toEquiv.symm (axisL + H_end (euc2ProdToEuc4 (u_e, w_e)))
      have hze_sub : z_e - axisL = Ht_e (J_v (euc2ProdToEuc4 (u_e', w_e'))) := by
        dsimp only [z_e, Ht_e]; rw [hJqJv]
      have hze_not0 : z_e ∉ Metric.ball (0 : Euc4) R_sh := by
        by_cases hsub : z_e - axisL ∈ Metric.ball (0 : Euc4) R_sh
        · exact fun h0 => hball_disj z_e h0 (by simpa [Metric.mem_ball, dist_eq_norm] using hsub)
        · intro h0
          have hSe_fix : S_e.toEquiv (z_e - axisL) = z_e - axisL := hSe_out _ hsub
          have hJ_s : ‖(euc4ToEuc2Prod (z_e - axisL)).2‖ =
              ‖(euc4ToEuc2Prod (He_J (euc2ProdToEuc4 (u_e', w_e')))).2‖ := by
            change ‖euc4SndCLM (z_e - axisL)‖ = ‖euc4SndCLM (J (S_e.toEquiv (Ht_e (J_v (euc2ProdToEuc4 (u_e', w_e'))))))‖
            rw [hJ_snd, tgReflY2D_norm, ← hze_sub, hSe_fix]
          have h20 : |(euc4ToEuc2Prod (z_e - axisL)).2 0| ≤ L / 4 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (z_e - axisL)).2 0).trans (hJ_s.trans_le hHeJ_snd_le)
          have hz20 : |(euc4ToEuc2Prod z_e).2 0| ≤ R_sh :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z_e).2 0).trans ((norm_snd_le_euc4 z_e).trans (mem_ball_zero_iff.mp h0).le)
          have hc : (euc4ToEuc2Prod (z_e - axisL)).2 0 = (euc4ToEuc2Prod z_e).2 0 - L := by
            change (euc4SndCLM (z_e - axisL)) 0 = _
            rw [map_sub]; simp [axisL, pL, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hc] at h20
          linarith only [(abs_le.mp h20).1, (abs_le.mp hz20).2, hRsh_L, hL]
      have hEq_pre : φ_pre w = axisL + He_J (euc2ProdToEuc4 (u_e', w_e')) := by
        have h1 : S_both.toEquiv.symm (J (φ_pre w)) = z_e := by
          have := congrArg Γ.toEquiv.symm hEq
          simpa only [φ_euc, z_e, Equiv.symm_apply_apply] using this
        have h2 : J (φ_pre w) = S_both.toEquiv z_e := by rw [← h1, Equiv.apply_symm_apply]
        have h3 : S_both.toEquiv z_e = S_e.toEquiv (z_e - axisL) + axisL := by
          change S_e.toEquiv (S_s.toEquiv z_e - axisL) + axisL = _
          rw [hSs_out _ hze_not0]
        rw [h3, add_comm, hze_sub] at h2
        have h4 := congrArg J h2
        rw [tgRefl4D_invol, map_add, tgRefl4D_fix_axis] at h4
        exact h4
      by_cases h58 : ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64
      · have e0 : φ_pre w = D₀ w := ite_eq_left h58
        rw [e0, hD₀_apply] at hEq_pre
        have hnorm_lhs : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (r • (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2))).1‖ ≤ (58 / 64) * r := by
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith only [h58, hr_pos]
        have hfst_rhs : (euc4ToEuc2Prod (axisL + He_J (euc2ProdToEuc4 (u_e', w_e')))).1 =
            (euc4ToEuc2Prod (He_J (euc2ProdToEuc4 (u_e', w_e')))).1 := by
          change euc4FstCLM (axisL + _) = _; rw [map_add]; simp [axisL, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hEq_pre, hfst_rhs] at hnorm_lhs; linarith only [hnorm_lhs, hHeJ_fst_ge, hr_pos]
      · push Not at h58
        rcases hw_U with (h0 | h1) | h2
        · exact not_lt_of_ge h58.le h0
        · rw [hφpre_U1 w h1] at hEq_pre
          have h0 : |(euc4ToEuc2Prod (Θ_s (sc₁ w))).2 0| ≤ ‖(euc4ToEuc2Prod (Θ_s (sc₁ w))).2‖ :=
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (Θ_s (sc₁ w))).2 0
          have hR1 : (euc4ToEuc2Prod (Θ_s (sc₁ w))).2 0 < L / 2 := by
            linarith only [(abs_le.mp h0).2, (hΘs_bd _ (hU₁_sc w h1)).2, hρ_Cs, hRsh_L, hL]
          have hadd : (euc4ToEuc2Prod (axisL + He_J (euc2ProdToEuc4 (u_e', w_e')))).2 0 =
              L + (euc4ToEuc2Prod (He_J (euc2ProdToEuc4 (u_e', w_e')))).2 0 := by
            change (euc4SndCLM (axisL + _)) 0 = _
            rw [map_add]; simp [axisL, pL, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
          have hR2 : -(L / 4) ≤ (euc4ToEuc2Prod (He_J (euc2ProdToEuc4 (u_e', w_e')))).2 0 :=
            (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (He_J (euc2ProdToEuc4 (u_e', w_e')))).2 0).trans hHeJ_snd_le)).1
          rw [hEq_pre, hadd] at hR1; linarith only [hR1, hR2, hL]
        · have h58u : ‖u‖ ≤ 5 / 8 := by
            by_contra hgt; push Not at hgt
            by_cases h78u : 7 / 8 ≤ ‖u‖
            · have hw_out : w = euc2ProdToEuc4 (u, ρ • v) := tubeNeck4D_outer_collar hw_eq_ρ h78u
              have hx0 := hU₂_x0 w h2
              rw [hw_out, euc4ToEuc2Prod_euc2ProdToEuc4] at hx0
              have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
              simp only [PiLp.smul_apply, smul_eq_mul] at hx0
              nlinarith only [hx0, (abs_le.mp hv0).2, hρ_L16, hρ_pos, hL]
            · linarith only [h58, (tubeNeck4D_mid_rad_bounds (L := L) (u := u) (v := v) hw0 hw_le_64
                hgt.le (le_of_not_ge h78u) (by linarith only [hv])).2]
          have hu_pos : 0 < ‖u‖ := by linarith only [hu1]
          set u' : Euc 2 := ((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u
          have hu'_norm : ‖u'‖ = 3 / 2 - ‖u‖ := by
            dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith only [hu2]) (inv_nonneg.mpr hu_pos.le)),
              mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
          have hw_eq : w = euc2ProdToEuc4 (u', pL + ρ • tgReflX2D false v) :=
            tubeNeck4D_inner_collar hw_eq_ρ hu_pos h58u
          rw [hφpre_U2 w h2] at hEq_pre
          have hΘeq : Θ_e (sc₂ w) = He_J (euc2ProdToEuc4 (u_e', w_e')) := add_left_cancel hEq_pre
          have hsc_eq : sc₂ w = euc2ProdToEuc4 (u', tgReflX2D false v) := by
            rw [hw_eq, hsc₂_apply, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, smul_smul,
              inv_mul_cancel₀ hρ_pos.ne', one_smul]
          by_cases h63 : ‖u'‖ ≤ 63 / 64
          · have hbd := (hΘe_bd _ (hU₂_sc w h2)).1
            rw [hsc_eq, euc4ToEuc2Prod_euc2ProdToEuc4] at hbd
            rw [hsc_eq] at hΘeq
            rw [hΘeq] at hbd
            have htri := norm_add_le ((euc4ToEuc2Prod (Θ_e (euc2ProdToEuc4 (u', tgReflX2D false v)))).1 - r • u') (r • u')
            rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hr_pos.le, hΘeq] at htri
            nlinarith only [hHeJ_fst_ge, hbd, htri, h63, hr_pos]
          · push Not at h63
            rw [hsc_eq, hΘe_hi u' (tgReflX2D false v) h63.le (by linarith only [hu'_norm, hu1]) (by rw [tgReflX2D_norm]; linarith only [hv])] at hΘeq
            have hm1 : euc2ProdToEuc4 (r • u', ρ • tgReflX2D false v) ∈ Metric.ball (0 : Euc4) r_sm_e := by
              rw [mem_ball_zero_iff]
              have h1' := norm_euc2ProdToEuc4_le (r • u') (ρ • tgReflX2D false v)
              rw [norm_smul r u', norm_smul ρ (tgReflX2D false v), Real.norm_of_nonneg hr_pos.le, Real.norm_of_nonneg hρ_pos.le,
                tgReflX2D_norm, hu'_norm] at h1'
              nlinarith only [h1', hu1, hv, hr_sme, hρ_sme, hr_pos, hρ_pos]
            have hm2 : euc2ProdToEuc4 (u_e', w_e') ∈ Metric.ball (0 : Euc4) r_sm_e := by
              rw [mem_ball_zero_iff]
              exact (norm_euc2ProdToEuc4_le u_e' w_e').trans_lt (by rw [hue'_norm, hwe'_norm]; linarith only [hbig, hwe, hρ_sme, hrsm_e])
            have hpt := hHeJ_inj hm1 hm2 hΘeq
            have hfst := congrArg (fun z => ‖(euc4ToEuc2Prod z).1‖) hpt
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
              Real.norm_of_nonneg hr_pos.le, hu'_norm, hue'_norm] at hfst
            nlinarith only [hfst, hu1, hue1, hr_pos]
  -- Step 10: Monotone midpoint split of `s0 = (euc4ToEuc2Prod (φ_euc w)).2 0` at `‖u‖ = 3/4`!
  have hMono_s0 : ∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 →
      let p := φ_euc (tubeNeck4D 1 L wScale z)
      (3 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ → (euc4ToEuc2Prod p).2 0 ≤ L / 2 + ε_cap) ∧
      (‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 4 → L / 2 - ε_cap ≤ (euc4ToEuc2Prod p).2 0) := by
    intro z hlo hhi hv
    set u := (euc4ToEuc2Prod z).1; set v := (euc4ToEuc2Prod z).2
    have hz_eq : z = euc2ProdToEuc4 (u, v) := (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    set w := tubeNeck4D 1 L wScale z
    have hw_U : w ∈ U_tube := hTube_in z hlo hhi hv
    have hv0 : |v 0| ≤ 9 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
    have hp_snd : (euc4ToEuc2Prod (φ_euc w)).2 = (euc4ToEuc2Prod (S_both.toEquiv.symm (J (φ_pre w)))).2 :=
      hΓ_snd _
    have hcos_term : ∀ t : ℝ, |(L / tubeHeight) * (wScale * v 0 * Real.cos (tubeAngle t))| ≤ (9 / 8) * ρ := fun t => by
      have heq : (L / tubeHeight) * (wScale * v 0 * Real.cos (tubeAngle t)) =
          ρ * (v 0 * Real.cos (tubeAngle t)) := by rw [← hw_eq_ρ]; ring
      rw [heq, abs_mul, abs_mul, abs_of_pos hρ_pos]
      nlinarith only [(mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one (tubeAngle t))).trans hv0, hρ_pos]
    constructor
    · intro h34
      have hw_le : (euc4ToEuc2Prod w).2 0 ≤ L / 2 + (9 / 8) * ρ := by
        dsimp only [w]; rw [hz_eq]
        by_cases h78 : 7 / 8 ≤ ‖u‖
        · rw [tubeNeck4D_outer_collar hw_eq_ρ h78, euc4ToEuc2Prod_euc2ProdToEuc4]
          simp only [PiLp.smul_apply, smul_eq_mul]
          nlinarith only [(abs_le.mp hv0).2, hρ_pos, hL]
        · dsimp only [tubeNeck4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          have ht_le : 2 * (1 - ‖u‖) ≤ 1 / 2 := by linarith only [h34]
          have hS_le : (L / tubeHeight) * tubeS0 (2 * (1 - ‖u‖)) ≤ L / 2 := by
            have h1 := mul_le_mul_of_nonneg_left (tubeS0_mono ht_le) (div_nonneg hL.le tubeHeight_pos.le)
            rw [s24c_06c5_tubeS0_half] at h1
            have h2 : (L / tubeHeight) * (tubeHeight / 2) = L / 2 := by field_simp [tubeHeight_pos.ne']
            linarith only [h1, h2]
          have htm := (abs_le.mp (hcos_term (2 * (1 - ‖u‖)))).2
          change (L / tubeHeight) * (tubeS0 (2 * (1 - ‖u‖)) + wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) ≤ _
          have hexp : (L / tubeHeight) * (tubeS0 (2 * (1 - ‖u‖)) + wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) =
              (L / tubeHeight) * tubeS0 (2 * (1 - ‖u‖)) + (L / tubeHeight) * (wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) := by ring
          linarith only [hexp, hS_le, htm]
      change (euc4ToEuc2Prod (φ_euc w)).2 0 ≤ L / 2 + ε_cap
      rw [hp_snd]
      by_cases hb0 : J (φ_pre w) ∈ Metric.ball (0 : Euc4) R_sh
      · have hmem := (hSboth_symm_ball0 _ hb0).2; rw [mem_ball_zero_iff] at hmem
        have h20 : |(euc4ToEuc2Prod (S_both.toEquiv.symm (J (φ_pre w)))).2 0| ≤ ‖S_both.toEquiv.symm (J (φ_pre w))‖ :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (S_both.toEquiv.symm (J (φ_pre w)))).2 (0 : Fin 2)).trans
            (norm_snd_le_euc4 _)
        linarith only [(abs_le.mp h20).2, hmem, hRsh_L, hL, hεcap]
      · by_cases hbL : J (φ_pre w) ∈ Metric.ball axisL R_sh
        · exfalso
          by_cases h58 : ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64
          · have e0 : φ_pre w = D₀ w := ite_eq_left h58
            rw [e0] at hbL
            rw [Metric.mem_ball, dist_eq_norm] at hbL
            have h20 : |(J (D₀ w) - axisL) 2| ≤ ‖J (D₀ w) - axisL‖ :=
              Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (J (D₀ w) - axisL) 2
            have hc2 : (J (D₀ w) - axisL) 2 = (euc4ToEuc2Prod w).2 0 - L := by
              have hJ2 : (euc4ToEuc2Prod (J (D₀ w))).2 0 = (euc4ToEuc2Prod w).2 0 := by
                rw [hD₀_apply, tgRefl4D_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
                cases b_perp <;> simp [tgReflY2D]
              have : (J (D₀ w) - axisL) 2 = (euc4ToEuc2Prod (J (D₀ w))).2 0 - L := by
                simp [axisL, pL, euc2ProdToEuc4, euc4ToEuc2Prod]
              rw [this, hJ2]
            rw [hc2] at h20
            linarith only [(abs_le.mp h20).1, hbL, hw_le, hRsh_L, hρ_L16, hL]
          · rcases hw_U with (h0 | h1) | h2
            · exact h58 h0.le
            · exact hb0 (by rw [hφpre_U1 w h1]; exact hU1_ball0 w h1)
            · have h20 : |((euc4ToEuc2Prod w).2 - pL) 0| ≤ ‖(euc4ToEuc2Prod w).2 - pL‖ :=
                Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((euc4ToEuc2Prod w).2 - pL) 0
              have hc : ((euc4ToEuc2Prod w).2 - pL) 0 = (euc4ToEuc2Prod w).2 0 - L := by simp [pL]
              rw [hc] at h20
              linarith only [(abs_le.mp h20).1, h2.2.2, hw_le, hρ_L16, hL]
        · rw [hSboth_symm_out _ hb0 hbL]
          have h58 : ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64 := by
            by_contra hgt; push Not at hgt
            rcases hw_U with (h0 | h1) | h2
            · exact not_lt_of_ge hgt.le h0
            · exact hb0 (by rw [hφpre_U1 w h1]; exact hU1_ball0 w h1)
            · exact hbL (by rw [hφpre_U2 w h2]; exact hU2_ballL w h2)
          have e0 : φ_pre w = D₀ w := ite_eq_left h58
          rw [e0, hD₀_apply, tgRefl4D_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
          have h0 : (tgReflY2D b_perp (euc4ToEuc2Prod w).2) 0 = (euc4ToEuc2Prod w).2 0 := by cases b_perp <;> simp [tgReflY2D]
          rw [h0]; linarith only [hw_le, hρ_ε4, hρ_pos]
    · intro h34
      have hw_ge : L / 2 - (9 / 8) * ρ ≤ (euc4ToEuc2Prod w).2 0 := by
        dsimp only [w]; rw [hz_eq]
        by_cases h58 : ‖u‖ ≤ 5 / 8
        · rw [tubeNeck4D_inner_collar hw_eq_ρ (by linarith only [hlo]) h58, euc4ToEuc2Prod_euc2ProdToEuc4]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tgReflX2D,
            LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero]
          nlinarith only [(abs_le.mp hv0).2, hρ_pos, hL]
        · dsimp only [tubeNeck4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          have ht_ge : 1 / 2 ≤ 2 * (1 - ‖u‖) := by linarith only [h34]
          have hS_ge : L / 2 ≤ (L / tubeHeight) * tubeS0 (2 * (1 - ‖u‖)) := by
            have h1 := mul_le_mul_of_nonneg_left (tubeS0_mono ht_ge) (div_nonneg hL.le tubeHeight_pos.le)
            rw [s24c_06c5_tubeS0_half] at h1
            have h2 : (L / tubeHeight) * (tubeHeight / 2) = L / 2 := by field_simp [tubeHeight_pos.ne']
            linarith only [h1, h2]
          have htm := (abs_le.mp (hcos_term (2 * (1 - ‖u‖)))).1
          change L / 2 - (9 / 8) * ρ ≤
            (L / tubeHeight) * (tubeS0 (2 * (1 - ‖u‖)) + wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖))))
          have hexp : (L / tubeHeight) * (tubeS0 (2 * (1 - ‖u‖)) + wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) =
              (L / tubeHeight) * tubeS0 (2 * (1 - ‖u‖)) + (L / tubeHeight) * (wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) := by ring
          linarith only [hexp, hS_ge, htm]
      change L / 2 - ε_cap ≤ (euc4ToEuc2Prod (φ_euc w)).2 0
      rw [hp_snd]
      by_cases hb0 : J (φ_pre w) ∈ Metric.ball (0 : Euc4) R_sh
      · exfalso
        by_cases h58 : ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64
        · have e0 : φ_pre w = D₀ w := ite_eq_left h58
          rw [e0] at hb0
          rw [mem_ball_zero_iff] at hb0
          have h20 : |(euc4ToEuc2Prod (J (D₀ w))).2 0| ≤ ‖J (D₀ w)‖ :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (J (D₀ w))).2 (0 : Fin 2)).trans
              (norm_snd_le_euc4 _)
          have hJ2 : (euc4ToEuc2Prod (J (D₀ w))).2 0 = (euc4ToEuc2Prod w).2 0 := by
            rw [hD₀_apply, tgRefl4D_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
            cases b_perp <;> simp [tgReflY2D]
          rw [hJ2] at h20
          linarith only [(abs_le.mp h20).2, hb0, hw_ge, hRsh_L, hρ_L16, hL]
        · rcases hw_U with (h0 | h1) | h2
          · exact h58 h0.le
          · have h20 : |(euc4ToEuc2Prod w).2 0| ≤ ‖(euc4ToEuc2Prod w).2‖ :=
              Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w).2 0
            linarith only [(abs_le.mp h20).2, h1.2.2, hw_ge, hρ_L16, hL]
          · exact hball_disj _ hb0 (by rw [hφpre_U2 w h2]; exact hU2_ballL w h2)
      · by_cases hbL : J (φ_pre w) ∈ Metric.ball axisL R_sh
        · have hmem := (hSboth_symm_ballL _ hbL).2; rw [Metric.mem_ball, dist_eq_norm] at hmem
          have h20 : |(S_both.toEquiv.symm (J (φ_pre w)) - axisL) 2| ≤ ‖S_both.toEquiv.symm (J (φ_pre w)) - axisL‖ :=
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (S_both.toEquiv.symm (J (φ_pre w)) - axisL) 2
          have hc2 : (S_both.toEquiv.symm (J (φ_pre w)) - axisL) 2 =
              (euc4ToEuc2Prod (S_both.toEquiv.symm (J (φ_pre w)))).2 0 - L := by
            simp [axisL, pL, euc2ProdToEuc4, euc4ToEuc2Prod]
          rw [hc2] at h20
          linarith only [(abs_le.mp h20).1, hmem, hRsh_L, hL, hεcap]
        · rw [hSboth_symm_out _ hb0 hbL]
          have h58 : ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64 := by
            by_contra hgt; push Not at hgt
            rcases hw_U with (h0 | h1) | h2
            · exact not_lt_of_ge hgt.le h0
            · exact hb0 (by rw [hφpre_U1 w h1]; exact hU1_ball0 w h1)
            · exact hbL (by rw [hφpre_U2 w h2]; exact hU2_ballL w h2)
          have e0 : φ_pre w = D₀ w := ite_eq_left h58
          rw [e0, hD₀_apply, tgRefl4D_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
          have h0 : (tgReflY2D b_perp (euc4ToEuc2Prod w).2) 0 = (euc4ToEuc2Prod w).2 0 := by cases b_perp <;> simp [tgReflY2D]
          rw [h0]; linarith only [hw_ge, hρ_ε4, hρ_pos]
  -- Step 11: Entire first half `3/4 ≤ ‖u‖ ≤ 129/128` lands inside `O_half`!
  have hHalf_open : ∀ z : Euc4, 3 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 → φ_euc (tubeNeck4D 1 L wScale z) ∈ O_half := by
    intro z h34 hhi hv
    have hlo : 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ := by linarith only [h34]
    set u := (euc4ToEuc2Prod z).1; set v := (euc4ToEuc2Prod z).2
    have hz_eq : z = euc2ProdToEuc4 (u, v) := (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    set w := tubeNeck4D 1 L wScale z
    have hw_U : w ∈ U_tube := hTube_in z hlo hhi hv
    set q := J (φ_pre w)
    have hq_fst : (euc4ToEuc2Prod q).1 = (euc4ToEuc2Prod (φ_pre w)).1 := hJ_fst _
    have hq_snd : (euc4ToEuc2Prod q).2 = tgReflY2D b_perp (euc4ToEuc2Prod (φ_pre w)).2 := hJ_snd _
    have hv0 : |v 0| ≤ 9 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
    have hv1 : |v 1| ≤ 9 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
    have hcos_term : ∀ t : ℝ, |(L / tubeHeight) * (wScale * v 0 * Real.cos (tubeAngle t))| ≤ (9 / 8) * ρ := fun t => by
      have heq : (L / tubeHeight) * (wScale * v 0 * Real.cos (tubeAngle t)) =
          ρ * (v 0 * Real.cos (tubeAngle t)) := by rw [← hw_eq_ρ]; ring
      rw [heq, abs_mul, abs_mul, abs_of_pos hρ_pos]
      nlinarith only [(mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one (tubeAngle t))).trans hv0, hρ_pos]
    have hw_s0_ge : -(9 / 8) * ρ ≤ (euc4ToEuc2Prod w).2 0 := by
      dsimp only [w]; rw [hz_eq]
      by_cases h78 : 7 / 8 ≤ ‖u‖
      · rw [tubeNeck4D_outer_collar hw_eq_ρ h78, euc4ToEuc2Prod_euc2ProdToEuc4]
        simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith only [(abs_le.mp hv0).1, hρ_pos]
      · dsimp only [tubeNeck4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        have ht0 : 0 ≤ 2 * (1 - ‖u‖) := by linarith only [h78]
        have ht1 : 2 * (1 - ‖u‖) ≤ 1 := by linarith only [h34]
        have hS0 : 0 ≤ (L / tubeHeight) * tubeS0 (2 * (1 - ‖u‖)) :=
          mul_nonneg (div_nonneg hL.le tubeHeight_pos.le) (tubeS0_bounds ht0 ht1).1
        have htm := (abs_le.mp (hcos_term (2 * (1 - ‖u‖)))).1
        change -(9 / 8) * ρ ≤
          (L / tubeHeight) * (tubeS0 (2 * (1 - ‖u‖)) + wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖))))
        have hexp : (L / tubeHeight) * (tubeS0 (2 * (1 - ‖u‖)) + wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) =
            (L / tubeHeight) * tubeS0 (2 * (1 - ‖u‖)) + (L / tubeHeight) * (wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) := by ring
        linarith only [hexp, hS0, htm]
    have hw_s0_le : (euc4ToEuc2Prod w).2 0 ≤ L / 2 + (9 / 8) * ρ := by
      dsimp only [w]; rw [hz_eq]
      by_cases h78 : 7 / 8 ≤ ‖u‖
      · rw [tubeNeck4D_outer_collar hw_eq_ρ h78, euc4ToEuc2Prod_euc2ProdToEuc4]
        simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith only [(abs_le.mp hv0).2, hρ_pos, hL]
      · dsimp only [tubeNeck4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        have ht_le : 2 * (1 - ‖u‖) ≤ 1 / 2 := by linarith only [h34]
        have hS_le : (L / tubeHeight) * tubeS0 (2 * (1 - ‖u‖)) ≤ L / 2 := by
          have h1 := mul_le_mul_of_nonneg_left (tubeS0_mono ht_le) (div_nonneg hL.le tubeHeight_pos.le)
          rw [s24c_06c5_tubeS0_half] at h1
          have h2 : (L / tubeHeight) * (tubeHeight / 2) = L / 2 := by field_simp [tubeHeight_pos.ne']
          linarith only [h1, h2]
        have htm := (abs_le.mp (hcos_term (2 * (1 - ‖u‖)))).2
        change (L / tubeHeight) * (tubeS0 (2 * (1 - ‖u‖)) + wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) ≤ _
        have hexp : (L / tubeHeight) * (tubeS0 (2 * (1 - ‖u‖)) + wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) =
            (L / tubeHeight) * tubeS0 (2 * (1 - ‖u‖)) + (L / tubeHeight) * (wScale * v 0 * Real.cos (tubeAngle (2 * (1 - ‖u‖)))) := by ring
        linarith only [hexp, hS_le, htm]
    have hw_s1 : |(euc4ToEuc2Prod w).2 1| ≤ (9 / 8) * ρ := by
      dsimp only [w]; rw [hz_eq]
      by_cases h78 : 7 / 8 ≤ ‖u‖
      · rw [tubeNeck4D_outer_collar hw_eq_ρ h78, euc4ToEuc2Prod_euc2ProdToEuc4]
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ_pos]; nlinarith only [hv1, hρ_pos]
      · dsimp only [tubeNeck4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        change |(L / tubeHeight) * wScale * v 1| ≤ _
        have heq : (L / tubeHeight) * wScale * v 1 = ρ * v 1 := by rw [← hw_eq_ρ]
        rw [heq, abs_mul, abs_of_pos hρ_pos]; nlinarith only [hv1, hρ_pos]
    have hw_rad_lo : 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 129 / 128 := by
      dsimp only [w]; rw [hz_eq]
      by_cases h78 : 7 / 8 ≤ ‖u‖
      · rw [tubeNeck4D_outer_collar hw_eq_ρ h78, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨by linarith only [h78], hhi⟩
      · have hR0_lo : -(1 / 2 : ℝ) ≤ tubeR0 (2 * (1 - ‖u‖)) :=
          (tubeR0_bounds (by linarith only [h78]) (by linarith only [h34])).1
        have hsin : |Real.sin (tubeAngle (2 * (1 - ‖u‖)))| ≤ 1 := Real.abs_sin_le_one _
        have hterm : |wScale * v 0 * Real.sin (tubeAngle (2 * (1 - ‖u‖)))| ≤ 5 / 256 := by
          rw [abs_mul, abs_mul, abs_of_pos hw0]
          exact (mul_le_of_le_one_right (by positivity) hsin).trans (by nlinarith only [hw_le_64, hv0, hw0])
        set rad : ℝ := 1 + (1 / 2 : ℝ) * (tubeR0 (2 * (1 - ‖u‖)) + wScale * v 0 * Real.sin (tubeAngle (2 * (1 - ‖u‖))))
        have hrad_lo : 1 / 2 ≤ rad := by dsimp only [rad]; linarith only [hR0_lo, (abs_le.mp hterm).1]
        have hu_pos : 0 < ‖u‖ := by linarith only [h34]
        have hnorm : ‖(euc4ToEuc2Prod (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v)))).1‖ = rad := by
          dsimp only [tubeNeck4D]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          change ‖((rad * ‖u‖⁻¹) • u)‖ = rad
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith only [hrad_lo]) (inv_nonneg.mpr hu_pos.le)),
            mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
        have hmid := tubeNeck4D_mid_rad_bounds (L := L) (u := u) (v := v) hw0 hw_le_64
          (by linarith only [h34]) (le_of_not_ge h78) (by linarith only [hv])
        exact ⟨hnorm ▸ hrad_lo, hmid.2.le.trans (by norm_num)⟩
    have hw_not_U2 : w ∉ U₂ := fun h2 => by
      have h0 : |((euc4ToEuc2Prod w).2 - pL) 0| ≤ ‖(euc4ToEuc2Prod w).2 - pL‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((euc4ToEuc2Prod w).2 - pL) 0
      have hc : ((euc4ToEuc2Prod w).2 - pL) 0 = (euc4ToEuc2Prod w).2 0 - L := by simp [pL]
      rw [hc] at h0; linarith only [(abs_le.mp h0).1, h2.2.2, hw_s0_le, hρ_L16, hL]
    have hq_bounds : r / 4 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 2 * r ∧
        -(C_s + 2) * ρ ≤ (euc4ToEuc2Prod q).2 0 ∧ |(euc4ToEuc2Prod q).2 1| ≤ (C_s + 2) * ρ := by
      have hq1_le : ‖(euc4ToEuc2Prod q).1‖ ≤ 2 * r := by
        rw [hq_fst]; linarith only [hφpre_fst_le w hw_U (hw_rad_lo.2.trans (by norm_num)), hr_pos]
      by_cases h58 : ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64
      · have e0 : φ_pre w = D₀ w := ite_eq_left h58
        rw [hq_fst, hq_snd, e0, hD₀_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hq0 : (tgReflY2D b_perp (euc4ToEuc2Prod w).2) 0 = (euc4ToEuc2Prod w).2 0 := by cases b_perp <;> simp [tgReflY2D]
        have hq1 : |(tgReflY2D b_perp (euc4ToEuc2Prod w).2) 1| = |(euc4ToEuc2Prod w).2 1| := by
          cases b_perp <;> simp [tgReflY2D]
        refine ⟨by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith only [hw_rad_lo.1, hr_pos],
          by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith only [h58, hr_pos],
          by rw [hq0]; nlinarith only [hw_s0_ge, hCs, hρ_pos],
          by rw [hq1]; nlinarith only [hw_s1, hCs, hρ_pos]⟩
      · push Not at h58
        have hw1 : w ∈ U₁ := by
          rcases hw_U with (h0 | h1) | h2
          · exact False.elim (not_lt_of_ge h58.le h0)
          · exact h1
          · exact False.elim (hw_not_U2 h2)
        have e1 : φ_pre w = Θ_s (sc₁ w) := hφpre_U1 w hw1
        have hbd2 := (hΘs_bd _ (hU₁_sc w hw1)).2
        have hgt := hΘs_gt58 w hw1 h58
        have h2n : ‖(euc4ToEuc2Prod q).2‖ ≤ C_s * ρ := by
          rw [hq_snd, tgReflY2D_norm, e1]; exact hbd2
        have ha0 : |(euc4ToEuc2Prod q).2 0| ≤ C_s * ρ :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod q).2 0).trans h2n
        have ha1 : |(euc4ToEuc2Prod q).2 1| ≤ C_s * ρ :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod q).2 1).trans h2n
        refine ⟨by rw [hq_fst, e1]; nlinarith only [hgt, hr_pos], hq1_le,
          by nlinarith only [(abs_le.mp ha0).1, hρ_pos],
          by nlinarith only [ha1, hρ_pos]⟩
    have hq_not_ballL : q ∉ Metric.ball axisL R_sh := by
      intro hbL
      by_cases h58 : ‖(euc4ToEuc2Prod w).1‖ ≤ 58 / 64
      · have e0 : φ_pre w = D₀ w := ite_eq_left h58
        rw [Metric.mem_ball, dist_eq_norm] at hbL
        have h20 : |(q - axisL) 2| ≤ ‖q - axisL‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q - axisL) 2
        have hc2 : (q - axisL) 2 = (euc4ToEuc2Prod w).2 0 - L := by
          have hq0 : (euc4ToEuc2Prod q).2 0 = (euc4ToEuc2Prod w).2 0 := by
            rw [hq_snd, e0, hD₀_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; cases b_perp <;> simp [tgReflY2D]
          have : (q - axisL) 2 = (euc4ToEuc2Prod q).2 0 - L := by simp [axisL, pL, euc2ProdToEuc4, euc4ToEuc2Prod]
          rw [this, hq0]
        rw [hc2] at h20; linarith only [(abs_le.mp h20).1, hbL, hw_s0_le, hRsh_L, hρ_L16, hL]
      · push Not at h58
        rcases hw_U with (h0 | h1) | h2
        · exact not_lt_of_ge h58.le h0
        · exact hball_disj q (by dsimp only [q]; rw [hφpre_U1 w h1]; exact hU1_ball0 w h1) hbL
        · exact hw_not_U2 h2
    -- Split on `δ_g / 2 ≤ q.2 0` (Case A: inside `thickening r_seg K_seg`) vs `q.2 0 < δ_g / 2` (Case B: `0 < g p`):
    by_cases hq_big : δ_g / 2 ≤ (euc4ToEuc2Prod q).2 0
    · set p := φ_euc w
      have hp_s0_le : (euc4ToEuc2Prod p).2 0 ≤ L / 2 + ε_cap := (hMono_s0 z hlo hhi hv).1 h34
      have hp_fst_le : ‖(euc4ToEuc2Prod p).1‖ ≤ 2 * C_Γ * r := by
        have h1 : ‖(euc4ToEuc2Prod p).1‖ ≤ C_Γ * ‖(euc4ToEuc2Prod q).1‖ := by
          have h := (hΓ_norm (S_both.toEquiv.symm q)).1
          rwa [hSboth_symm_fst] at h
        have h2 := mul_le_mul_of_nonneg_left hq_bounds.2.1 hCΓ_pos.le
        linarith only [h1, h2]
      have hp_snd_diff : ‖(euc4ToEuc2Prod p).2 - (euc4ToEuc2Prod q).2‖ ≤ 2 * L_S * r := by
        have hp_s : (euc4ToEuc2Prod p).2 = (euc4ToEuc2Prod (S_both.toEquiv.symm q)).2 := hΓ_snd _
        rw [hp_s]
        by_cases hb0 : q ∈ Metric.ball (0 : Euc4) R_sh
        · rw [(hSboth_symm_ball0 q hb0).1]
          have hq0_cb : euc2ProdToEuc4 (0, (euc4ToEuc2Prod q).2) ∈ Metric.closedBall (0 : Euc4) R_sh := by
            rw [mem_closedBall_zero_iff]
            have h1 := norm_euc2ProdToEuc4_le 0 (euc4ToEuc2Prod q).2
            rw [norm_zero, zero_add] at h1
            exact h1.trans ((norm_snd_le_euc4 q).trans (mem_ball_zero_iff.mp hb0).le)
          have hlip := hSs_symm_lip q (Metric.ball_subset_closedBall hb0) _ hq0_cb
          rw [hSs_symm_axis] at hlip
          have hsub_q : q - euc2ProdToEuc4 (0, (euc4ToEuc2Prod q).2) = euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, 0) := by
            ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod]
          have hn_sub : ‖q - euc2ProdToEuc4 (0, (euc4ToEuc2Prod q).2)‖ = ‖(euc4ToEuc2Prod q).1‖ := by
            rw [hsub_q]; have hsq := norm_euc2ProdToEuc4_sq (euc4ToEuc2Prod q).1 0; simp at hsq; exact hsq
          rw [hn_sub] at hlip
          have h2 : ‖(euc4ToEuc2Prod (S_s.toEquiv.symm q)).2 - (euc4ToEuc2Prod q).2‖ ≤
              ‖S_s.toEquiv.symm q - euc2ProdToEuc4 (0, (euc4ToEuc2Prod q).2)‖ := by
            have he : (euc4ToEuc2Prod (S_s.toEquiv.symm q - euc2ProdToEuc4 (0, (euc4ToEuc2Prod q).2))).2 =
                (euc4ToEuc2Prod (S_s.toEquiv.symm q)).2 - (euc4ToEuc2Prod q).2 := by
              change euc4SndCLM (S_s.toEquiv.symm q - euc2ProdToEuc4 (0, (euc4ToEuc2Prod q).2)) = _
              rw [map_sub]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [← he]; exact norm_snd_le_euc4 _
          exact h2.trans (hlip.trans (by nlinarith only [hq_bounds.2.1, hLS_pos]))
        · rw [hSboth_symm_out q hb0 hq_not_ballL, sub_self, norm_zero]; positivity
      have hp_s0_ge : δ_pos ≤ (euc4ToEuc2Prod p).2 0 := by
        have h0 : |(euc4ToEuc2Prod p).2 0 - (euc4ToEuc2Prod q).2 0| ≤ 2 * L_S * r :=
          (show |(euc4ToEuc2Prod p).2 0 - (euc4ToEuc2Prod q).2 0| ≤ ‖(euc4ToEuc2Prod p).2 - (euc4ToEuc2Prod q).2‖ from
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((euc4ToEuc2Prod p).2 - (euc4ToEuc2Prod q).2) (0 : Fin 2)).trans hp_snd_diff
        have h2L : 2 * L_S * r ≤ δ_g / 4 := by
          have ha : 16 * (L_S * r) ≤ δ_g := by
            have he : 16 * L_S * r = 16 * (L_S * r) := by ring
            linarith only [hr_δg_LS, he]
          have hb : 2 * L_S * r = 2 * (L_S * r) := by ring
          linarith only [ha, hb, hδg_pos]
        dsimp only [δ_pos]; linarith only [(abs_le.mp h0).1, hq_big, h2L]
      have hp_s1_le : |(euc4ToEuc2Prod p).2 1| ≤ 2 * L_S * r + (C_s + 2) * ρ := by
        have h1 : |(euc4ToEuc2Prod p).2 1 - (euc4ToEuc2Prod q).2 1| ≤ 2 * L_S * r :=
          (show |(euc4ToEuc2Prod p).2 1 - (euc4ToEuc2Prod q).2 1| ≤ ‖(euc4ToEuc2Prod p).2 - (euc4ToEuc2Prod q).2‖ from
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((euc4ToEuc2Prod p).2 - (euc4ToEuc2Prod q).2) (1 : Fin 2)).trans hp_snd_diff
        have htri := abs_add_le ((euc4ToEuc2Prod p).2 1 - (euc4ToEuc2Prod q).2 1) ((euc4ToEuc2Prod q).2 1)
        rw [sub_add_cancel] at htri; linarith only [htri, h1, hq_bounds.2.2.2]
      refine hrseg_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (0, WithLp.toLp 2 ![(euc4ToEuc2Prod p).2 0, 0]),
        ⟨(euc4ToEuc2Prod p).2 0, ⟨hp_s0_ge, hp_s0_le⟩, rfl⟩, ?_⟩)
      rw [dist_eq_norm]
      have hsub_p : p - euc2ProdToEuc4 (0, WithLp.toLp 2 ![(euc4ToEuc2Prod p).2 0, 0]) =
          euc2ProdToEuc4 ((euc4ToEuc2Prod p).1, WithLp.toLp 2 ![0, (euc4ToEuc2Prod p).2 1]) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod]
      rw [hsub_p]
      have hle_p := norm_euc2ProdToEuc4_le (euc4ToEuc2Prod p).1 (WithLp.toLp 2 ![(0 : ℝ), (euc4ToEuc2Prod p).2 1])
      have hn_s1 : ‖(WithLp.toLp 2 ![(0 : ℝ), (euc4ToEuc2Prod p).2 1] : Euc 2)‖ = |(euc4ToEuc2Prod p).2 1| := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hn_s1] at hle_p
      have hLS1 : 1 ≤ L_S := le_max_left _ _
      have hCΓm : C_Γ ≤ max 1 C_Γ := le_max_right _ _
      have h1m : 1 ≤ max 1 C_Γ := le_max_left _ _
      have hm1 : 2 * C_Γ ≤ 2 * max 1 C_Γ * L_S := by nlinarith only [hCΓm, hLS1, h1m, hCΓ_pos]
      have hm2 : 2 * L_S ≤ 2 * max 1 C_Γ * L_S := by nlinarith only [h1m, hLS_pos]
      have hr1 : 2 * C_Γ * r ≤ r_seg / 8 :=
        (mul_le_mul_of_nonneg_right hm1 hr_pos.le).trans (by linarith only [hr_rseg_CΓ])
      have hr2 : 2 * L_S * r ≤ r_seg / 8 :=
        (mul_le_mul_of_nonneg_right hm2 hr_pos.le).trans (by linarith only [hr_rseg_CΓ])
      linarith only [hle_p, hp_fst_le, hp_s1_le, hr1, hr2, hρ_rseg, hrseg_pos]
    · push Not at hq_big
      have hq_norm_lt : ‖q‖ < δ_g := by
        have h1 := norm_euc2ProdToEuc4_le (euc4ToEuc2Prod q).1 (euc4ToEuc2Prod q).2
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
        have h2 : ‖(euc4ToEuc2Prod q).2‖ ≤ |(euc4ToEuc2Prod q).2 0| + |(euc4ToEuc2Prod q).2 1| :=
          s24c_euc2_norm_le_abs_sum (euc4ToEuc2Prod q).2
        have ha0 : |(euc4ToEuc2Prod q).2 0| ≤ max (δ_g / 2) ((C_s + 2) * ρ) := by
          rw [abs_le]; constructor
          · linarith only [hq_bounds.2.2.1, le_max_right (δ_g / 2) ((C_s + 2) * ρ)]
          · exact hq_big.le.trans (le_max_left _ _)
        have hLS1 : 1 ≤ L_S := le_max_left _ _
        have h2r : 2 * r ≤ δ_g / 8 := by nlinarith only [hr_δg_LS, hLS1, hr_pos]
        have hmax : max (δ_g / 2) ((C_s + 2) * ρ) ≤ δ_g / 2 := max_le le_rfl (by linarith only [hρ_δg, hδg_pos])
        linarith only [h1, h2, hq_bounds.2.1, ha0, hmax, hq_bounds.2.2.2, h2r, hρ_δg, hδg_pos]
      have hq_cb : q ∈ Metric.closedBall (0 : Euc4) δ_g := mem_closedBall_zero_iff.mpr hq_norm_lt.le
      have hq_ball0 : q ∈ Metric.ball (0 : Euc4) R_sh :=
        mem_ball_zero_iff.mpr (hq_norm_lt.trans_le (hδg_Rsh.trans (half_le_self hRsh.le)))
      have hp_eq_F0 : φ_euc w = F₀ q := by
        dsimp only [φ_euc, F₀, q]; rw [(hSboth_symm_ball0 q hq_ball0).1]
      have hp_in_rH : φ_euc w ∈ Metric.ball (0 : Euc4) r_H := by
        rw [hp_eq_F0]; exact hrF0_sub (mem_ball_zero_iff.mpr (hq_norm_lt.trans hδg_rF0))
      have hq1_Ar : (euc4ToEuc2Prod q).1 ∈ A_r := ⟨hq_bounds.1, hq_bounds.2.1⟩
      have hmr_le : m_r ≤ G_map (euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, 0)) := hmin_Ar hq1_Ar
      have hq10_cb : euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, 0) ∈ Metric.closedBall (0 : Euc4) δ_g := by
        rw [mem_closedBall_zero_iff]
        have hsq := norm_euc2ProdToEuc4_sq (euc4ToEuc2Prod q).1 0; simp at hsq; rw [hsq]
        have hLS1 : 1 ≤ L_S := le_max_left _ _
        nlinarith only [hq_bounds.2.1, hr_δg_LS, hLS1, hr_pos]
      have hGq_pos : 0 < G_map q := by
        by_cases hs0_nn : 0 ≤ (euc4ToEuc2Prod q).2 0
        · let q_base : Euc4 := euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, WithLp.toLp 2 ![0, (euc4ToEuc2Prod q).2 1])
          have hqb_cb : q_base ∈ Metric.closedBall (0 : Euc4) δ_g := by
            rw [mem_closedBall_zero_iff]
            have h1 := norm_euc2ProdToEuc4_le (euc4ToEuc2Prod q).1 (WithLp.toLp 2 ![(0 : ℝ), (euc4ToEuc2Prod q).2 1])
            have hn : ‖(WithLp.toLp 2 ![(0 : ℝ), (euc4ToEuc2Prod q).2 1] : Euc 2)‖ = |(euc4ToEuc2Prod q).2 1| := by
              rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp [Real.norm_eq_abs, sq_abs]
            rw [hn] at h1
            have hLS1 : 1 ≤ L_S := le_max_left _ _
            nlinarith only [h1, hq_bounds.2.1, hq_bounds.2.2.2, hr_δg_LS, hLS1, hρ_δg, hδg_pos, hr_pos]
          let line : ℝ → Euc4 := fun t => q_base + t • e_s0
          have hline_cb : ∀ t ∈ Set.Icc (0 : ℝ) ((euc4ToEuc2Prod q).2 0), line t ∈ Metric.closedBall (0 : Euc4) δ_g := by
            intro t ht
            have hline_eq : line t = euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, WithLp.toLp 2 ![t, (euc4ToEuc2Prod q).2 1]) := by
              ext i; fin_cases i <;> simp [line, q_base, e_s0, euc2ProdToEuc4, euc4ToEuc2Prod]
            rw [hline_eq, mem_closedBall_zero_iff]
            have h1 := norm_euc2ProdToEuc4_le (euc4ToEuc2Prod q).1 (WithLp.toLp 2 ![t, (euc4ToEuc2Prod q).2 1])
            have h2 : ‖(WithLp.toLp 2 ![t, (euc4ToEuc2Prod q).2 1] : Euc 2)‖ ≤ t + |(euc4ToEuc2Prod q).2 1| := by
              have h := s24c_euc2_norm_le_abs_sum (WithLp.toLp 2 ![t, (euc4ToEuc2Prod q).2 1] : Euc 2)
              simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, abs_of_nonneg ht.1] using h
            have hLS1 : 1 ≤ L_S := le_max_left _ _
            nlinarith only [h1, h2, hq_bounds.2.1, ht.2, hq_big, hq_bounds.2.2.2, hr_δg_LS, hLS1, hρ_δg, hδg_pos, hr_pos]
          have hmono : MonotoneOn (G_map ∘ line) (Set.Icc (0 : ℝ) ((euc4ToEuc2Prod q).2 0)) := by
            apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            · exact (hGmap_cd.continuousOn.mono (Metric.closedBall_subset_ball hδg_rF0)).comp
                (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hline_cb
            · intro t ht
              have hcb := hline_cb t (interior_subset ht)
              have hdg := (hGmap_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hδg_rF0 hcb))).differentiableAt (by simp)
              exact (hdg.comp t (differentiableAt_const _ |>.add (differentiableAt_id.smul_const e_s0))).differentiableWithinAt
            · intro t ht
              have hcb := hline_cb t (interior_subset ht)
              have hdg := (hGmap_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hδg_rF0 hcb))).differentiableAt (by simp)
              have hdl : HasDerivAt line e_s0 t := by
                have h1 : HasDerivAt (fun x : ℝ => q_base + x • e_s0) ((1 : ℝ) • e_s0) t :=
                  ((hasDerivAt_id t).smul_const e_s0).const_add q_base
                rwa [one_smul] at h1
              rw [(hdg.hasFDerivAt.comp_hasDerivAt t hdl).deriv]
              exact (hδg0_sub (hδg_cb_sub hcb)).2.le
          have hle_line : G_map q_base ≤ G_map q := by
            have h0 : line 0 = q_base := by simp [line]
            have h1 : line ((euc4ToEuc2Prod q).2 0) = q := by
              ext i; fin_cases i <;> simp [line, q_base, e_s0, euc2ProdToEuc4, euc4ToEuc2Prod]
            have hm := hmono ⟨le_rfl, hs0_nn⟩ ⟨hs0_nn, le_rfl⟩ hs0_nn
            change G_map (line 0) ≤ G_map (line ((euc4ToEuc2Prod q).2 0)) at hm
            rwa [h0, h1] at hm
          have hlip_b := hGmap_lip q_base hqb_cb _ hq10_cb
          have hsub_b : q_base - euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, 0) =
              euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, (euc4ToEuc2Prod q).2 1]) := by
            ext i; fin_cases i <;> simp [q_base, euc2ProdToEuc4, euc4ToEuc2Prod]
          have hn_b : ‖q_base - euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, 0)‖ = |(euc4ToEuc2Prod q).2 1| := by
            rw [hsub_b, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
            simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
          rw [hn_b] at hlip_b
          have hdiff_le : L_G * |(euc4ToEuc2Prod q).2 1| ≤ m_r / 8 := by
            nlinarith only [hq_bounds.2.2.2, hρ_mr, hLG_pos]
          linarith only [hle_line, (abs_le.mp hlip_b).1, hdiff_le, hmr_le, hmr_pos]
        · push Not at hs0_nn
          have hlip_q := hGmap_lip q hq_cb _ hq10_cb
          have hsub_q : q - euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, 0) = euc2ProdToEuc4 (0, (euc4ToEuc2Prod q).2) := by
            ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod]
          have hn_q : ‖q - euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, 0)‖ ≤ 2 * (C_s + 2) * ρ := by
            rw [hsub_q]; have hsq := norm_euc2ProdToEuc4_sq 0 (euc4ToEuc2Prod q).2; simp at hsq; rw [hsq]
            have h2 : ‖(euc4ToEuc2Prod q).2‖ ≤ |(euc4ToEuc2Prod q).2 0| + |(euc4ToEuc2Prod q).2 1| :=
              s24c_euc2_norm_le_abs_sum (euc4ToEuc2Prod q).2
            have ha0 : |(euc4ToEuc2Prod q).2 0| ≤ (C_s + 2) * ρ := by
              rw [abs_of_neg hs0_nn]; linarith only [hq_bounds.2.2.1]
            linarith only [h2, ha0, hq_bounds.2.2.2]
          have hdiff_le : L_G * ‖q - euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, 0)‖ ≤ m_r / 4 := by
            nlinarith only [hn_q, hρ_mr, hLG_pos]
          linarith only [(abs_le.mp hlip_q).1, hdiff_le, hmr_le, hmr_pos]
      exact hg_sub (φ_euc w) hp_in_rH (by rw [hp_eq_F0]; exact hGq_pos)
  exact ⟨b_q, sgnV1, r, ρ, wScale, U_tube, φ_euc,
    hr_pos, hr_smax, hr_emax, by linarith only [hr_rH8, hrH],
    hρ_pos, hρ_in, by linarith only [hρ_sms, hrsm_s_lt, hrHs_le, hrH],
    hw0, hw_le_max, hw_eq_ρ,
    hUtube_open, hφeuc_cd, hφeuc_bij, hφeuc_inj, hTube_in, hOuter_match, hInner_match, hBox_bounds,
    hStart_disj, hEnd_disj, hMono_s0, hHalf_open⟩

theorem s24c_06c5_exists_matched_tubeNeck4D_disj_mono
    {L R_cap ε_cap r_H r_start_max r_end_max ρ_max_in : ℝ}
    (hL : 0 < L) (hRcap : 0 < R_cap) (hεcap : 0 < ε_cap) (hrH : 0 < r_H)
    (hrs_max : 0 < r_start_max) (hre_max : 0 < r_end_max) (hρ_max_in : 0 < ρ_max_in)
    {H_start H_end : Euc4 → Euc4}
    (hHs_cd : ContDiffOn ℝ ∞ H_start (Metric.ball (0 : Euc4) r_H)) (hHs0 : H_start 0 = 0)
    (hHs_bij : Function.Bijective (fderiv ℝ H_start 0))
    (hAs_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_start 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hHs_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H_start (euc2ProdToEuc4 (u, 0)))).1 ≠ 0)
    (hHe_cd : ContDiffOn ℝ ∞ H_end (Metric.ball (0 : Euc4) r_H)) (hHe0 : H_end 0 = 0)
    (hHe_bij : Function.Bijective (fderiv ℝ H_end 0))
    (hAe_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_end 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hHe_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H_end (euc2ProdToEuc4 (u, 0)))).1 ≠ 0) :
    ∃ (b_q sgnV1 : Bool) (r ρ wScale : ℝ) (U_tube : Set Euc4) (φ_euc : Euc4 → Euc4),
      0 < r ∧ r ≤ r_start_max ∧ r ≤ r_end_max ∧ r < r_H / 4 ∧
      0 < ρ ∧ ρ ≤ ρ_max_in ∧ ρ < r_H / 4 ∧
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
          H_start (euc2ProdToEuc4 (r • u, ρ • v))) ∧
      (∀ u v : Euc 2, 63 / 128 ≤ ‖u‖ → ‖u‖ ≤ 65 / 128 → ‖v‖ ≤ 9 / 8 →
        φ_euc (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v))) =
          euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) +
            H_end (euc2ProdToEuc4 (r • tgReflX2D b_q (((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u),
              ρ • tgReflY2D sgnV1 (tgReflX2D false v)))) ∧
      (∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 →
        let p := φ_euc (tubeNeck4D 1 L wScale z)
        0 < ‖(euc4ToEuc2Prod p).1‖ ∧ ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
        (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
        |(euc4ToEuc2Prod p).2 1| ≤ ε_cap) ∧
      (∀ u v u_s w_s : Euc 2, 1 / 2 ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ 1 →
        r ≤ ‖u_s‖ → ‖u_s‖ ≤ r_H / 2 → ‖w_s‖ ≤ ρ →
        φ_euc (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v))) ≠
          H_start (euc2ProdToEuc4 (u_s, w_s))) ∧
      (∀ u v u_e w_e : Euc 2, 1 / 2 < ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        r ≤ ‖u_e‖ → ‖u_e‖ ≤ r_H / 2 → ‖w_e‖ ≤ ρ →
        φ_euc (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u, v))) ≠
          euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) +
            H_end (euc2ProdToEuc4 (u_e, w_e))) ∧
      (∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 →
        let p := φ_euc (tubeNeck4D 1 L wScale z)
        (3 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ → (euc4ToEuc2Prod p).2 0 ≤ L / 2 + ε_cap) ∧
        (‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 4 → L / 2 - ε_cap ≤ (euc4ToEuc2Prod p).2 0)) := by
  let g_exp : Euc4 → ℝ := fun z => Real.exp ((euc4ToEuc2Prod z).2 0)
  have hg_cd : ContDiffOn ℝ ∞ g_exp (Metric.ball (0 : Euc4) r_H) :=
    (Real.contDiff_exp.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff)).contDiffOn
  have hg_s0 : 0 < fderiv ℝ g_exp 0 (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0])) := by
    let L0 : Euc4 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM
    have hd : HasFDerivAt g_exp ((Real.exp (L0 0)) • L0) 0 :=
      (Real.hasDerivAt_exp (L0 0)).comp_hasFDerivAt 0 L0.hasFDerivAt
    rw [hd.fderiv]; simp [L0, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]; exact Real.exp_pos _
  obtain ⟨b_q, sgnV1, r, ρ, wScale, U_tube, φ_euc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, _⟩ :=
    s24c_06c5_exists_matched_tubeNeck4D_disj_mono_halfOpen hL hRcap hεcap hrH hrs_max hre_max hρ_max_in
      hHs_cd hHs0 hHs_bij hAs_bij hHs_axis hHe_cd hHe0 hHe_bij hAe_bij hHe_axis
      isOpen_univ (fun _ _ _ => Set.mem_univ _) hg_cd (fun _ _ _ => Set.mem_univ _)
      (fun _ _ _ => Real.exp_pos _) hg_s0
  exact ⟨b_q, sgnV1, r, ρ, wScale, U_tube, φ_euc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩

end DisjointMatchedTubeNeck

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.s24c_06c5_exists_matched_tubeNeck4D_disj_mono_halfOpen
#print axioms Poincare4DModern.Core.s24c_06c5_exists_matched_tubeNeck4D_disj_mono
