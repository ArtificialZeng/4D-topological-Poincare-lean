import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2A1_TorusChartAndStaircase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_21_BaseAnnulusCoordinates4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Exterior Annulus — Module 01A0: Turn & Lift Primitives
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01A0_TurnPrimitives4D`)

Core Euclidean primitives for resolving the endpoint framing gap (`Cdx25B_27_EndpointFramingGap4D`):
1. `childBAnnMat2` & `childBAnn_exists_gl2_pos_path`: explicit `C^∞` QR-factorization path
   `I₂ → M` in `GL⁺(2, ℝ)` with flat endpoints, pointwise bijectivity, and uniform norm bound.
2. `childBAnn_baseLift4D_regular`: universal 3D-to-4D rotational lift turning any smooth embedded
   3D tube `G : (r, w₀, w₁) ↦ (p₀, p₁, R)` (`R > 0`) into a smooth, `fderiv`-bijective,
   globally injective 4D annulus map in base-normal coordinates.
3. `childBAnn_verticalDrop3D_bij`: block-triangular 3D derivative criterion for vertical drops.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Explicit `GL⁺(2, ℝ)` Smooth Path -/

section GL2PosPath

/-- Construct a `2 × 2` continuous linear map `Euc 2 →L[ℝ] Euc 2` from its 4 entries. -/
def childBAnnMat2 (a b c d : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r u => by ext i; fin_cases i <;> simp <;> ring }

lemma childBAnnMat2_apply (a b c d : ℝ) (v : Euc 2) :
    childBAnnMat2 a b c d v = WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1] := rfl

lemma childBAnnMat2_contDiff {a b c d : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (fun t : ℝ => childBAnnMat2 (a t) (b t) (c t) (d t)) := by
  let E00 : Euc 2 →L[ℝ] Euc 2 := childBAnnMat2 1 0 0 0
  let E01 : Euc 2 →L[ℝ] Euc 2 := childBAnnMat2 0 1 0 0
  let E10 : Euc 2 →L[ℝ] Euc 2 := childBAnnMat2 0 0 1 0
  let E11 : Euc 2 →L[ℝ] Euc 2 := childBAnnMat2 0 0 0 1
  have hEq : (fun t : ℝ => childBAnnMat2 (a t) (b t) (c t) (d t)) =
      fun t => a t • E00 + b t • E01 + c t • E10 + d t • E11 := by
    ext t v i; fin_cases i <;> simp [childBAnnMat2_apply, E00, E01, E10, E11]
  rw [hEq]
  exact (((ha.smul contDiff_const).add (hb.smul contDiff_const)).add (hc.smul contDiff_const)).add
    (hd.smul contDiff_const)

lemma childBAnnMat2_bijective {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    Function.Bijective (childBAnnMat2 a b c d) := by
  let Δ := a * d - b * c
  have hΔ : Δ ≠ 0 := hdet
  let invM := childBAnnMat2 (d / Δ) (-b / Δ) (-c / Δ) (a / Δ)
  refine Function.bijective_iff_has_inverse.mpr ⟨invM, fun v => ?_, fun v => ?_⟩
  · ext i; fin_cases i
    · change (d / Δ) * (a * v 0 + b * v 1) + (-b / Δ) * (c * v 0 + d * v 1) = v 0
      field_simp [hΔ]; dsimp only [Δ]; ring
    · change (-c / Δ) * (a * v 0 + b * v 1) + (a / Δ) * (c * v 0 + d * v 1) = v 1
      field_simp [hΔ]; dsimp only [Δ]; ring
  · ext i; fin_cases i
    · change a * ((d / Δ) * v 0 + (-b / Δ) * v 1) + b * ((-c / Δ) * v 0 + (a / Δ) * v 1) = v 0
      field_simp [hΔ]; dsimp only [Δ]; ring
    · change c * ((d / Δ) * v 0 + (-b / Δ) * v 1) + d * ((-c / Δ) * v 0 + (a / Δ) * v 1) = v 1
      field_simp [hΔ]; dsimp only [Δ]; ring

/-- Explicit QR-factorization path `I₂ → M` in `GL⁺(2, ℝ)` with global smoothness,
pointwise bijectivity, flat endpoints, and uniform operator-norm bound. -/
theorem childBAnn_exists_gl2_pos_path
    (M : Euc 2 →L[ℝ] Euc 2) (hdet : 0 < LinearMap.det M.toLinearMap) :
    ∃ (A : ℝ → (Euc 2 →L[ℝ] Euc 2)) (C_A : ℝ),
      1 ≤ C_A ∧
      ContDiff ℝ ∞ A ∧
      (∀ t ≤ 0, A t = ContinuousLinearMap.id ℝ (Euc 2)) ∧
      (∀ t, 1 ≤ t → A t = M) ∧
      (∀ t, Function.Bijective (A t)) ∧
      (∀ t, ‖A t‖ ≤ C_A) := by
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e1 : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  let m00 : ℝ := M e0 0
  let m10 : ℝ := M e0 1
  let m01 : ℝ := M e1 0
  let m11 : ℝ := M e1 1
  have hM_eq : M = childBAnnMat2 m00 m01 m10 m11 := by
    ext v i
    have hv : v = v 0 • e0 + v 1 • e1 := by ext j; fin_cases j <;> simp [e0, e1]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    fin_cases i <;> (simp [childBAnnMat2_apply, m00, m01, m10, m11]; ring)
  have hdet_val : LinearMap.det M.toLinearMap = m00 * m11 - m01 * m10 := by
    let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hb0 : b2 0 = e0 := by
      ext i; fin_cases i <;> simp [b2, e0, EuclideanSpace.basisFun_apply]
    have hb1 : b2 1 = e1 := by
      ext i; fin_cases i <;> simp [b2, e1, EuclideanSpace.basisFun_apply]
    rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, b2]
    change M (b2 0) 0 * M (b2 1) 1 - M (b2 1) 0 * M (b2 0) 1 = m00 * m11 - m01 * m10
    rw [hb0, hb1]
  have hdet_pos : 0 < m00 * m11 - m01 * m10 := hdet_val ▸ hdet
  have ha_sq_pos : 0 < m00 ^ 2 + m10 ^ 2 := by
    by_contra hle; rw [not_lt] at hle
    have h0 : m00 = 0 := by nlinarith [sq_nonneg m00, sq_nonneg m10]
    have h1 : m10 = 0 := by nlinarith [sq_nonneg m00, sq_nonneg m10]
    rw [h0, h1] at hdet_pos; linarith
  let a : ℝ := Real.sqrt (m00 ^ 2 + m10 ^ 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr ha_sq_pos
  have ha_sq : a ^ 2 = m00 ^ 2 + m10 ^ 2 := Real.sq_sqrt ha_sq_pos.le
  let zc : ℂ := ⟨m00, m10⟩
  have hzc_ne : zc ≠ 0 := by
    intro h; have h1 := congrArg Complex.re h; have h2 := congrArg Complex.im h
    dsimp [zc] at h1 h2; rw [h1, h2] at ha_sq_pos; norm_num at ha_sq_pos
  have hzc_norm : ‖zc‖ = a := by
    rw [Complex.norm_def, Complex.normSq_apply]; dsimp [zc, a]; congr 1; ring
  let θ₀ : ℝ := Complex.arg zc
  have hcos : Real.cos θ₀ = m00 / a := by
    dsimp only [θ₀]; rw [Complex.cos_arg hzc_ne, hzc_norm]
  have hsin : Real.sin θ₀ = m10 / a := by
    dsimp only [θ₀]; rw [Complex.sin_arg, hzc_norm]
  let b : ℝ := (m00 * m01 + m10 * m11) / a
  let d : ℝ := (m00 * m11 - m01 * m10) / a
  have hd_pos : 0 < d := div_pos hdet_pos ha_pos
  let s : ℝ → ℝ := Real.smoothTransition
  have hs_cd : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  let a_t (t : ℝ) : ℝ := (1 - s t) + s t * a
  let b_t (t : ℝ) : ℝ := s t * b
  let d_t (t : ℝ) : ℝ := (1 - s t) + s t * d
  let c_t (t : ℝ) : ℝ := Real.cos (s t * θ₀)
  let si_t (t : ℝ) : ℝ := Real.sin (s t * θ₀)
  let A : ℝ → (Euc 2 →L[ℝ] Euc 2) := fun t =>
    childBAnnMat2 (c_t t * a_t t) (c_t t * b_t t - si_t t * d_t t)
                  (si_t t * a_t t) (si_t t * b_t t + c_t t * d_t t)
  have hA_cd : ContDiff ℝ ∞ A := by
    have ha_cd : ContDiff ℝ ∞ a_t := (contDiff_const.sub hs_cd).add (hs_cd.mul contDiff_const)
    have hb_cd : ContDiff ℝ ∞ b_t := hs_cd.mul contDiff_const
    have hd_cd : ContDiff ℝ ∞ d_t := (contDiff_const.sub hs_cd).add (hs_cd.mul contDiff_const)
    have hc_cd : ContDiff ℝ ∞ c_t := Real.contDiff_cos.comp (hs_cd.mul contDiff_const)
    have hsi_cd : ContDiff ℝ ∞ si_t := Real.contDiff_sin.comp (hs_cd.mul contDiff_const)
    exact childBAnnMat2_contDiff (hc_cd.mul ha_cd) ((hc_cd.mul hb_cd).sub (hsi_cd.mul hd_cd))
      (hsi_cd.mul ha_cd) ((hsi_cd.mul hb_cd).add (hc_cd.mul hd_cd))
  have hA_zero : ∀ t ≤ 0, A t = ContinuousLinearMap.id ℝ (Euc 2) := fun t ht => by
    have hs0 : s t = 0 := Real.smoothTransition.zero_of_nonpos ht
    ext v i; fin_cases i <;> simp [A, childBAnnMat2_apply, a_t, b_t, d_t, c_t, si_t, hs0]
  have hA_one : ∀ t, 1 ≤ t → A t = M := fun t ht => by
    have hs1 : s t = 1 := Real.smoothTransition.one_of_one_le ht
    rw [hM_eq]; ext v i; fin_cases i
    · simp [A, childBAnnMat2_apply, a_t, b_t, d_t, c_t, si_t, hs1, hcos, hsin, b, d]
      field_simp [ha_pos.ne']; linear_combination -(m01 * v 1) * ha_sq
    · simp [A, childBAnnMat2_apply, a_t, b_t, d_t, c_t, si_t, hs1, hcos, hsin, b, d]
      field_simp [ha_pos.ne']; linear_combination -(m11 * v 1) * ha_sq
  have hA_bij : ∀ t, Function.Bijective (A t) := fun t => by
    apply childBAnnMat2_bijective
    have ha_t_pos : 0 < a_t t := by
      by_cases h0 : s t = 0
      · simp [a_t, h0]
      · have hpos : 0 < s t := lt_of_le_of_ne (Real.smoothTransition.nonneg t) (Ne.symm h0)
        dsimp only [a_t]; nlinarith [Real.smoothTransition.le_one t]
    have hd_t_pos : 0 < d_t t := by
      by_cases h0 : s t = 0
      · simp [d_t, h0]
      · have hpos : 0 < s t := lt_of_le_of_ne (Real.smoothTransition.nonneg t) (Ne.symm h0)
        dsimp only [d_t]; nlinarith [Real.smoothTransition.le_one t]
    have hdet_eq : (c_t t * a_t t) * (si_t t * b_t t + c_t t * d_t t) -
        (c_t t * b_t t - si_t t * d_t t) * (si_t t * a_t t) = a_t t * d_t t := by
      linear_combination a_t t * d_t t * Real.cos_sq_add_sin_sq (s t * θ₀)
    rw [hdet_eq]; exact (mul_pos ha_t_pos hd_t_pos).ne'
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) (hA_cd.continuous.norm.continuousOn)
  let C_A : ℝ := max 1 ‖A t_max‖
  refine ⟨A, C_A, le_max_left _ _, hA_cd, hA_zero, hA_one, hA_bij, fun t => ?_⟩
  by_cases h0 : t ≤ 0
  · rw [hA_zero t h0, ← hA_zero 0 le_rfl]
    exact (ht_max ⟨le_rfl, zero_le_one⟩).trans (le_max_right _ _)
  · by_cases h1 : 1 ≤ t
    · rw [hA_one t h1, ← hA_one 1 le_rfl]
      exact (ht_max ⟨zero_le_one, le_rfl⟩).trans (le_max_right _ _)
    · exact (ht_max ⟨le_of_not_ge h0, le_of_not_ge h1⟩).trans (le_max_right _ _)

end GL2PosPath

/-! ## Section 2: Universal 3D-to-4D Base-Chart Lift & Vertical-Drop Regularity -/

section BaseLiftAndVerticalDrop

lemma childBAnn_hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 :=
  (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).congr_deriv (one_smul ℝ v)

lemma childBAnn_hasDerivAt_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x v : E} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have h1 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact h1.comp_hasDerivAt 0 (childBAnn_hasDerivAt_line x v)

lemma childBAnn_hasDerivAt_proj {n : ℕ} {γ : ℝ → Euc n} {v : Euc n} {t : ℝ}
    (hγ : HasDerivAt γ v t) (i : Fin n) :
    HasDerivAt (fun s : ℝ => (γ s) i) (v i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ

/-- **Universal 3D-to-4D Base-Chart Lift (`childBAnn_baseLift4D_regular`)**:
Lifts any smooth embedded 3D tube `G : Euc 3 → Euc 3` (`(r_ann, w₀, w₁) ↦ (p₀, p₁, R_norm)`) with
`R_norm > 0` into a smooth, `fderiv`-bijective, globally injective 4D annulus map
`Φ(u, w) = euc2ProdToEuc4 ((G (‖u‖, w₀, w₁))_{0,1}, (G (‖u‖, w₀, w₁))_2 • (‖u‖⁻¹ • u))`. -/
theorem childBAnn_baseLift4D_regular
    {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    {U_3 : Set (Euc 3)} {G : Euc 3 → Euc 3}
    (hU3_open : IsOpen U_3)
    (hU3_sub : {p : Euc 3 | a ≤ p 0 ∧ p 0 ≤ b ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} ⊆ U_3)
    (hG_cd : ContDiffOn ℝ ∞ G U_3)
    (hG_bij : ∀ p ∈ U_3, Function.Bijective (fderiv ℝ G p))
    (hG_inj : Set.InjOn G {p : Euc 3 | a ≤ p 0 ∧ p 0 ≤ b ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1})
    (hG_pos : ∀ p ∈ U_3, 0 < (G p) 2) :
    let toP3 : Euc4 → Euc 3 := fun z =>
      WithLp.toLp 2 ![‖(euc4ToEuc2Prod z).1‖, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1]
    let Φ : Euc4 → Euc4 := fun z =>
      let u := (euc4ToEuc2Prod z).1
      let g := G (toP3 z)
      euc2ProdToEuc4 (WithLp.toLp 2 ![g 0, g 1], ((g 2) / ‖u‖) • u)
    let U_4 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ toP3 ⁻¹' U_3
    IsOpen U_4 ∧
    {z : Euc4 | a ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ b ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_4 ∧
    ContDiffOn ℝ ∞ Φ U_4 ∧
    (∀ z ∈ U_4, Function.Bijective (fderiv ℝ Φ z)) ∧
    Set.InjOn Φ {z : Euc4 | a ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ b ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
  intro toP3 Φ U_4
  have hOpen_ne : IsOpen {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
    isOpen_ne.preimage euc4FstCLM.continuous
  have htoP3_cd : ContDiffOn ℝ ∞ toP3 {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := by
    have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖)
        {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := fun z hz =>
      ((contDiffAt_norm ℝ hz).comp z euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
    have hw0 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 0)
        {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
    have hw1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 1)
        {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i; exact hnorm; exact hw0; exact hw1
  have hU4_open : IsOpen U_4 := htoP3_cd.continuousOn.isOpen_inter_preimage hOpen_ne hU3_open
  have htoP3_mem : ∀ z : Euc4, a ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ b →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      toP3 z ∈ {p : Euc 3 | a ≤ p 0 ∧ p 0 ≤ b ∧ (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} :=
    fun z h1 h2 h3 => by
      refine ⟨h1, h2, ?_⟩
      have hsq := EuclideanSpace.norm_sq_eq (euc4ToEuc2Prod z).2
      rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      have hle1 : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (euc4ToEuc2Prod z).2]
      change ((euc4ToEuc2Prod z).2 0) ^ 2 + ((euc4ToEuc2Prod z).2 1) ^ 2 ≤ 1; linarith
  have hU4_sub : {z : Euc4 | a ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ b ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_4 := fun z hz =>
    ⟨norm_ne_zero_iff.mp (by linarith [ha, hz.1]), hU3_sub (htoP3_mem z hz.1 hz.2.1 hz.2.2)⟩
  have hΦ_cd : ContDiffOn ℝ ∞ Φ U_4 := by
    have hG_U4 : ContDiffOn ℝ ∞ (G ∘ toP3) U_4 :=
      hG_cd.comp (htoP3_cd.mono Set.inter_subset_left) (fun _ hz => hz.2)
    have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) U_4 := fun z hz =>
      ((contDiffAt_norm ℝ hz.1).comp z euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
    have hg0 : ContDiffOn ℝ ∞ (fun z : Euc4 => (G (toP3 z)) 0) U_4 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hG_U4
    have hg1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (G (toP3 z)) 1) U_4 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn hG_U4
    have hg2 : ContDiffOn ℝ ∞ (fun z : Euc4 => (G (toP3 z)) 2) U_4 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hG_U4
    have hpair1 : ContDiffOn ℝ ∞
        (fun z : Euc4 => (WithLp.toLp 2 ![(G (toP3 z)) 0, (G (toP3 z)) 1] : Euc 2)) U_4 :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => by
        fin_cases i; exact hg0; exact hg1)
    have hrat : ContDiffOn ℝ ∞ (fun z : Euc4 => (G (toP3 z)) 2 / ‖(euc4ToEuc2Prod z).1‖) U_4 :=
      hg2.div hnorm fun z hz => norm_ne_zero_iff.mpr hz.1
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (hpair1.prodMk (hrat.smul euc4FstCLM.contDiff.contDiffOn))
  have hΦ_bij : ∀ z ∈ U_4, Function.Bijective (fderiv ℝ Φ z) := fun z hz => by
    suffices hinj : Function.Injective (fderiv ℝ Φ z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hΦ_diff : DifferentiableAt ℝ Φ z :=
      (hΦ_cd.contDiffAt (hU4_open.mem_nhds hz)).differentiableAt (by simp)
    have hG_diff : DifferentiableAt ℝ G (toP3 z) :=
      (hG_cd.contDiffAt (hU3_open.mem_nhds hz.2)).differentiableAt (by simp)
    have hP_diff : DifferentiableAt ℝ toP3 z :=
      (htoP3_cd.contDiffAt (hOpen_ne.mem_nhds hz.1)).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := childBAnn_hasDerivAt_line z v
    have hΦγ : HasDerivAt (fun t : ℝ => Φ (z + t • v)) 0 0 :=
      hv ▸ childBAnn_hasDerivAt_comp_line hΦ_diff
    set dv3 : Euc 3 := fderiv ℝ toP3 z v
    have hPγ : HasDerivAt (fun t : ℝ => toP3 (z + t • v)) dv3 0 :=
      childBAnn_hasDerivAt_comp_line hP_diff
    have hGγ : HasDerivAt (fun t : ℝ => G (toP3 (z + t • v))) (fderiv ℝ G (toP3 z) dv3) 0 := by
      have hG0 : HasFDerivAt G (fderiv ℝ G (toP3 z)) (toP3 (z + (0 : ℝ) • v)) := by
        simpa using hG_diff.hasFDerivAt
      exact hG0.comp_hasDerivAt 0 hPγ
    have hd0 : (fderiv ℝ G (toP3 z) dv3) 0 = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (euc4FstCLM (Φ (z + t • v))) 0) 0 0 :=
        childBAnn_hasDerivAt_proj (euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hΦγ) 0
      have h1' : HasDerivAt (fun t : ℝ => (G (toP3 (z + t • v))) 0) 0 0 :=
        h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
          simp [Φ, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4])
      exact (childBAnn_hasDerivAt_proj hGγ 0).unique h1'
    have hd1 : (fderiv ℝ G (toP3 z) dv3) 1 = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (euc4FstCLM (Φ (z + t • v))) 1) 0 0 :=
        childBAnn_hasDerivAt_proj (euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hΦγ) 1
      have h1' : HasDerivAt (fun t : ℝ => (G (toP3 (z + t • v))) 1) 0 0 :=
        h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
          simp [Φ, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4])
      exact (childBAnn_hasDerivAt_proj hGγ 1).unique h1'
    have hSndγ : HasDerivAt (fun t : ℝ => euc4SndCLM (Φ (z + t • v))) 0 0 :=
      (euc4SndCLM.hasFDerivAt.comp_hasDerivAt 0 hΦγ).congr_deriv (map_zero euc4SndCLM)
    have hd2 : (fderiv ℝ G (toP3 z) dv3) 2 = 0 := by
      have hsq1 : HasDerivAt (fun t : ℝ =>
          inner ℝ (euc4SndCLM (Φ (z + t • v))) (euc4SndCLM (Φ (z + t • v)))) 0 0 :=
        (hSndγ.inner ℝ hSndγ).congr_deriv (by simp)
      have hsq2 : HasDerivAt (fun t : ℝ => ((G (toP3 (z + t • v))) 2) ^ 2)
          (2 * (G (toP3 z)) 2 * (fderiv ℝ G (toP3 z) dv3) 2) 0 :=
        ((childBAnn_hasDerivAt_proj hGγ 2).pow 2).congr_deriv (by simp)
      have hev : (fun t : ℝ => inner ℝ (euc4SndCLM (Φ (z + t • v))) (euc4SndCLM (Φ (z + t • v))))
          =ᶠ[𝓝 (0 : ℝ)] fun t => ((G (toP3 (z + t • v))) 2) ^ 2 := by
        have hopen0 : IsOpen ((fun t : ℝ => z + t • v) ⁻¹' U_4) :=
          hU4_open.preimage (continuous_const.add (continuous_id.smul continuous_const))
        filter_upwards [hopen0.mem_nhds (by simpa using hz)] with t ht
        rw [real_inner_self_eq_norm_sq]
        change ‖(euc4ToEuc2Prod (Φ (z + t • v))).2‖ ^ 2 = _
        dsimp only [Φ]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (norm_pos_iff.mpr ht.1), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ht.1), sq_abs]
      have hmul0 := hsq2.unique (hsq1.congr_of_eventuallyEq hev.symm)
      have hg2_pos := hG_pos (toP3 z) hz.2
      nlinarith
    have hdv3_zero : dv3 = 0 := (injective_iff_map_eq_zero _).mp (hG_bij (toP3 z) hz.2).1 dv3 (by
      ext i; fin_cases i; exact hd0; exact hd1; exact hd2)
    have hv_snd : (euc4ToEuc2Prod v).2 = 0 := by
      have hw0 : dv3 1 = (euc4ToEuc2Prod v).2 0 :=
        (childBAnn_hasDerivAt_proj hPγ 1).unique
          (childBAnn_hasDerivAt_proj (euc4SndCLM.hasFDerivAt.comp_hasDerivAt 0 hline) 0)
      have hw1 : dv3 2 = (euc4ToEuc2Prod v).2 1 :=
        (childBAnn_hasDerivAt_proj hPγ 2).unique
          (childBAnn_hasDerivAt_proj (euc4SndCLM.hasFDerivAt.comp_hasDerivAt 0 hline) 1)
      rw [hdv3_zero] at hw0 hw1; ext i; fin_cases i; exact hw0.symm; exact hw1.symm
    have hu_d : HasDerivAt (fun t : ℝ => (euc4ToEuc2Prod (z + t • v)).1) (euc4ToEuc2Prod v).1 0 :=
      euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hline
    have hnorm_d : HasDerivAt (fun t : ℝ => ‖(euc4ToEuc2Prod (z + t • v)).1‖) 0 0 :=
      (childBAnn_hasDerivAt_proj hPγ 0).congr_deriv (by simp [hdv3_zero])
    have hg2_d : HasDerivAt (fun t : ℝ => (G (toP3 (z + t • v))) 2) 0 0 :=
      (childBAnn_hasDerivAt_proj hGγ 2).congr_deriv hd2
    have hrat_d : HasDerivAt (fun t : ℝ =>
        (G (toP3 (z + t • v))) 2 / ‖(euc4ToEuc2Prod (z + t • v)).1‖) 0 0 := by
      have h := hg2_d.div hnorm_d (by simpa using norm_ne_zero_iff.mpr hz.1)
      exact h.congr_deriv (by simp)
    have hsm_d := (hrat_d.smul hu_d).congr_deriv (show
        ((G (toP3 (z + (0 : ℝ) • v))) 2 / ‖(euc4ToEuc2Prod (z + (0 : ℝ) • v)).1‖) • (euc4ToEuc2Prod v).1 +
        (0 : ℝ) • (euc4ToEuc2Prod (z + (0 : ℝ) • v)).1 =
        ((G (toP3 z)) 2 / ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod v).1 by simp)
    have hSndγ' := hSndγ.congr_of_eventuallyEq (show
      ((fun t : ℝ => (G (toP3 (z + t • v))) 2 / ‖(euc4ToEuc2Prod (z + t • v)).1‖) •
        (fun t : ℝ => (euc4ToEuc2Prod (z + t • v)).1)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => euc4SndCLM (Φ (z + t • v))) from
      Filter.Eventually.of_forall fun t => by simp [Φ, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4])
    have hsm0 : ((G (toP3 z)) 2 / ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod v).1 = 0 :=
      hsm_d.unique hSndγ'
    have hcoef : (G (toP3 z)) 2 / ‖(euc4ToEuc2Prod z).1‖ ≠ 0 :=
      div_ne_zero (hG_pos (toP3 z) hz.2).ne' (norm_ne_zero_iff.mpr hz.1)
    have hv_fst : (euc4ToEuc2Prod v).1 = 0 := (smul_eq_zero.mp hsm0).resolve_left hcoef
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod v,
      show euc4ToEuc2Prod v = (0, 0) from Prod.ext hv_fst hv_snd]
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  have hΦ_inj : Set.InjOn Φ {z : Euc4 | a ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ b ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have h0eq : (G (toP3 z₁)) 0 = (G (toP3 z₂)) 0 := by
      simpa [Φ, euc2ProdToEuc4] using congrArg (fun w : Euc4 => w 0) hEq
    have h1eq : (G (toP3 z₁)) 1 = (G (toP3 z₂)) 1 := by
      simpa [Φ, euc2ProdToEuc4] using congrArg (fun w : Euc4 => w 1) hEq
    have hveq : ((G (toP3 z₁)) 2 / ‖(euc4ToEuc2Prod z₁).1‖) • (euc4ToEuc2Prod z₁).1 =
        ((G (toP3 z₂)) 2 / ‖(euc4ToEuc2Prod z₂).1‖) • (euc4ToEuc2Prod z₂).1 := by
      simpa [Φ, euc4ToEuc2Prod_euc2ProdToEuc4] using
        congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).2) hEq
    have hg1 := hG_pos (toP3 z₁) (hU4_sub hz₁).2
    have hg2 := hG_pos (toP3 z₂) (hU4_sub hz₂).2
    have hu1 : 0 < ‖(euc4ToEuc2Prod z₁).1‖ := by linarith [ha, hz₁.1]
    have hu2 : 0 < ‖(euc4ToEuc2Prod z₂).1‖ := by linarith [ha, hz₂.1]
    have h2eq : (G (toP3 z₁)) 2 = (G (toP3 z₂)) 2 := by
      have hn := congrArg norm hveq
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hg1.le hu1.le),
        Real.norm_of_nonneg (div_nonneg hg2.le hu2.le),
        div_mul_cancel₀ _ hu1.ne', div_mul_cancel₀ _ hu2.ne'] at hn
      exact hn
    have hPeq : toP3 z₁ = toP3 z₂ :=
      hG_inj (htoP3_mem z₁ hz₁.1 hz₁.2.1 hz₁.2.2) (htoP3_mem z₂ hz₂.1 hz₂.2.1 hz₂.2.2)
        (by ext i; fin_cases i; exact h0eq; exact h1eq; exact h2eq)
    have hnorm_eq : ‖(euc4ToEuc2Prod z₁).1‖ = ‖(euc4ToEuc2Prod z₂).1‖ := by
      simpa [toP3] using congrArg (fun p : Euc 3 => p 0) hPeq
    have hw_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
      ext i; fin_cases i
      · simpa [toP3] using congrArg (fun p : Euc 3 => p 1) hPeq
      · simpa [toP3] using congrArg (fun p : Euc 3 => p 2) hPeq
    rw [h2eq, hnorm_eq] at hveq
    have hu_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
      smul_right_injective (Euc 2) (div_ne_zero hg2.ne' hu2.ne') hveq
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂,
      Prod.ext hu_eq hw_eq]
  exact ⟨hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj⟩

/-- Block-triangular 3D derivative criterion for vertical drops `G(s, w₀, w₁) = (H s (w₀, w₁), r s)`
with `r'(s) ≠ 0` and bijective 2D slice derivative `fderiv ℝ (H s) w`. -/
lemma childBAnn_verticalDrop3D_bij
    {H : ℝ → Euc 2 → Euc 2} {r : ℝ → ℝ} {p : Euc 3}
    (hG_diff : DifferentiableAt ℝ (fun q : Euc 3 =>
      (WithLp.toLp 2 ![(H (q 0) (WithLp.toLp 2 ![q 1, q 2])) 0,
                       (H (q 0) (WithLp.toLp 2 ![q 1, q 2])) 1, r (q 0)] : Euc 3)) p)
    {dr : ℝ} (hr : HasDerivAt r dr (p 0)) (hdr : dr ≠ 0)
    (hH_diff : DifferentiableAt ℝ (H (p 0)) (WithLp.toLp 2 ![p 1, p 2]))
    (hH_bij : Function.Bijective (fderiv ℝ (H (p 0)) (WithLp.toLp 2 ![p 1, p 2]))) :
    Function.Bijective (fderiv ℝ (fun q : Euc 3 =>
      (WithLp.toLp 2 ![(H (q 0) (WithLp.toLp 2 ![q 1, q 2])) 0,
                       (H (q 0) (WithLp.toLp 2 ![q 1, q 2])) 1, r (q 0)] : Euc 3)) p) := by
  suffices hinj : Function.Injective (fderiv ℝ _ p) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hγ : HasDerivAt (fun t : ℝ =>
      (WithLp.toLp 2 ![(H (p 0 + t * v 0) (WithLp.toLp 2 ![p 1 + t * v 1, p 2 + t * v 2])) 0,
                       (H (p 0 + t * v 0) (WithLp.toLp 2 ![p 1 + t * v 1, p 2 + t * v 2])) 1,
                       r (p 0 + t * v 0)] : Euc 3)) 0 0 := by
    have h1 := hv ▸ childBAnn_hasDerivAt_comp_line hG_diff
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)
  have h0_d : HasDerivAt (fun t : ℝ => r (p 0 + t * v 0)) (dr * v 0) 0 := by
    have ha : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
    exact HasDerivAt.comp (h₂ := r) 0 (by simpa using hr) ha
  have hv0 : v 0 = 0 := by
    have h2 : HasDerivAt (fun t : ℝ => r (p 0 + t * v 0)) 0 0 :=
      (childBAnn_hasDerivAt_proj hγ 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp)
    exact (mul_eq_zero.mp (h0_d.unique h2)).resolve_left hdr
  let w0 : Euc 2 := WithLp.toLp 2 ![p 1, p 2]
  let dw : Euc 2 := WithLp.toLp 2 ![v 1, v 2]
  have hHγ : HasDerivAt (fun t : ℝ => H (p 0) (w0 + t • dw)) (fderiv ℝ (H (p 0)) w0 dw) 0 :=
    childBAnn_hasDerivAt_comp_line hH_diff
  have hw_eq : ∀ t : ℝ, w0 + t • dw = WithLp.toLp 2 ![p 1 + t * v 1, p 2 + t * v 2] := fun t => by
    ext i; fin_cases i <;> simp [w0, dw]
  have hf0 : (fderiv ℝ (H (p 0)) w0 dw) 0 = 0 :=
    (childBAnn_hasDerivAt_proj hHγ 0).unique
      ((childBAnn_hasDerivAt_proj hγ 0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        simp [hv0, hw_eq]))
  have hf1 : (fderiv ℝ (H (p 0)) w0 dw) 1 = 0 :=
    (childBAnn_hasDerivAt_proj hHγ 1).unique
      ((childBAnn_hasDerivAt_proj hγ 1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        simp [hv0, hw_eq]))
  have hdw0 : dw = 0 := (injective_iff_map_eq_zero _).mp hH_bij.1 dw (by
    ext i; fin_cases i; exact hf0; exact hf1)
  have hv1 : v 1 = 0 := by simpa [dw] using congrArg (fun x : Euc 2 => x 0) hdw0
  have hv2 : v 2 = 0 := by simpa [dw] using congrArg (fun x : Euc 2 => x 1) hdw0
  ext i; fin_cases i; exact hv0; exact hv1; exact hv2

end BaseLiftAndVerticalDrop

#print axioms childBAnn_exists_gl2_pos_path
#print axioms childBAnn_baseLift4D_regular
#print axioms childBAnn_verticalDrop3D_bij

end Poincare4DModern.Core
