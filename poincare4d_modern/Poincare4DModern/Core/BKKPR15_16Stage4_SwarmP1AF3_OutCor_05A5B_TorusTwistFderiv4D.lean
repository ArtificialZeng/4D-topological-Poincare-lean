import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_05A5_TorusTwistDiffeo4D

/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_05A5B`: Spin-Oddness of Torus-Twist Jacobian Loop
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_05A5B_TorusTwistFderiv4D`)

Proves `outCorTwistTorus_fderiv_not_even`: the Jacobian loop of `outCorTwistTorus side false`
along `extBasisModel4D side ∘ outCorCircleEuc4` is block-lower-triangular in the orthogonal torus
frame `outCorTorusFrame` with positive `(0, 0), (1, 1)` entries and exact `2 × 2` rotation
`R(s(t))` (`s(0) = 0, s(1) = 2π`) in the normal block, hence **spin-odd**!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical BigOperators

private lemma outCor_mat_conj_entry (A : Matrix (Fin 4) (Fin 4) ℝ) (L : Euc4 →L[ℝ] Euc4) (i j : Fin 4) :
    (A.transpose * outCorCLMToMat4 L * A) i j = inner ℝ (outCorMatCol A i) (L (outCorMatCol A j)) := by
  rw [← outCorCLMToMat4_mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, outCorMatCol,
    Fin.sum_univ_four, star_trivial]
  ring

private lemma outCor_blockRot_homotopy_det_ne_zero (A : Matrix (Fin 4) (Fin 4) ℝ)
    (s : unitInterval) (a : ℝ)
    (h00 : 0 < A 0 0) (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) (h11 : 0 < A 1 1)
    (hc2 : ∀ i, A i 2 = ![0, 0, Real.cos a, Real.sin a] i)
    (hc3 : ∀ i, A i 3 = ![0, 0, -Real.sin a, Real.cos a] i) :
    ((1 - (s : ℝ)) • A + (s : ℝ) • outCorDiagNormalRot a).det ≠ 0 := by
  have hcs := Real.cos_sq_add_sin_sq a
  have hpos (d : ℝ) (hd : 0 < d) : 0 < (1 - (s : ℝ)) * d + (s : ℝ) := by
    by_cases h0 : (s : ℝ) = 0; · rw [h0]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [s.2.2]) hd.le)
        (lt_of_le_of_ne s.2.1 (Ne.symm h0))
  have hprod := mul_pos (hpos _ h00) (hpos _ h11)
  have hdet_eq : ((1 - (s : ℝ)) • A + (s : ℝ) • outCorDiagNormalRot a).det =
      ((1 - (s : ℝ)) * A 0 0 + (s : ℝ)) * ((1 - (s : ℝ)) * A 1 1 + (s : ℝ)) := by
    rw [outCor_det_fin4]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hc2, hc3, h10, h01]
    simp only [outCorDiagNormalRot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination ((1 - (s : ℝ)) * A 0 0 + (s : ℝ)) * ((1 - (s : ℝ)) * A 1 1 + (s : ℝ)) * hcs
  rw [hdet_eq]; exact hprod.ne'

private lemma outCor_extBasis_circle_eq (side : Bool) (t : unitInterval) :
    extBasisModel4D side (outCorCircleEuc4 t) =
      torusThickMap (if side then torusAntiE0 else outCorCirclePt t)
        (if side then outCorCirclePt t else torusAntiE0)
        (if side then torusAntiE0 else torusBaseE0) := by
  unfold extBasisModel4D outCorCircleEuc4
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  dsimp only [Prod.fst, Prod.snd]
  rw [outCorCirclePt_norm t]
  cases side <;> simp [rotAngle2D_zero, show (2 - 1 : ℝ) = 1 by norm_num]

private lemma outCor_twist_fderiv_col23 (side : Bool) (t : unitInterval) :
    let θ := if side then torusAntiE0 else outCorCirclePt t
    let φ := if side then outCorCirclePt t else torusAntiE0
    let O := outCorTorusFrame θ φ
    let α := outCorTwistAngle (outCorCirclePt t)
    fderiv ℝ (outCorTwistTorus side false) (extBasisModel4D side (outCorCircleEuc4 t)) (outCorMatCol O 2) =
      Real.cos α • outCorMatCol O 2 + Real.sin α • outCorMatCol O 3 ∧
    fderiv ℝ (outCorTwistTorus side false) (extBasisModel4D side (outCorCircleEuc4 t)) (outCorMatCol O 3) =
      (-Real.sin α) • outCorMatCol O 2 + Real.cos α • outCorMatCol O 3 := by
  dsimp only
  let θ := if side then torusAntiE0 else outCorCirclePt t
  let φ := if side then outCorCirclePt t else torusAntiE0
  let v0 := if side then torusAntiE0 else torusBaseE0
  let O := outCorTorusFrame θ φ
  let α := outCorTwistAngle (outCorCirclePt t)
  have hθn : ‖θ‖ = 1 := by dsimp only [θ]; cases side <;> [exact outCorCirclePt_norm t; exact norm_torusAntiE0]
  have hφn : ‖φ‖ = 1 := by dsimp only [φ]; cases side <;> [exact norm_torusAntiE0; exact outCorCirclePt_norm t]
  have hv0n : ‖v0‖ = 1 := by dsimp only [v0]; cases side <;> [exact norm_torusBaseE0; exact norm_torusAntiE0]
  have hp_eq : extBasisModel4D side (outCorCircleEuc4 t) = torusThickMap θ φ v0 := outCor_extBasis_circle_eq side t
  have hmem : torusThickMap θ φ v0 ∈ outCorTorusBallDom := by
    have h0 := torusThickInv_leftInverse hθn hφn hv0n.le
    exact ⟨torusThickMap_mem_openDom hθn hφn hv0n.le, by rw [h0.2.2, hv0n]; norm_num⟩
  have hDiff : DifferentiableAt ℝ (outCorTwistTorus side false) (torusThickMap θ φ v0) :=
    ((outCorTwistTorus_contDiffOn side false).contDiffAt (isOpen_outCorTorusBallDom.mem_nhds hmem)).differentiableAt (by simp)
  have hArg : (if side then φ else θ) = outCorCirclePt t := by dsimp only [θ, φ]; cases side <;> rfl
  have hrad (k : Fin 2) (w_dir : Euc 2) (hw_eq : ∀ s : ℝ,
      torusThickMap θ φ (v0 + (4 * s) • w_dir) =
        torusThickMap θ φ v0 + s • (if k = 0 then outCorMatCol O 2 else outCorMatCol O 3)) :
      fderiv ℝ (outCorTwistTorus side false) (extBasisModel4D side (outCorCircleEuc4 t))
          (if k = 0 then outCorMatCol O 2 else outCorMatCol O 3) =
        (rotAngle2D α w_dir 0) • outCorMatCol O 2 + (rotAngle2D α w_dir 1) • outCorMatCol O 3 := by
    let γ (s : ℝ) : Euc4 := torusThickMap θ φ (v0 + (4 * s) • w_dir)
    have hγd : HasDerivAt γ (if k = 0 then outCorMatCol O 2 else outCorMatCol O 3) 0 := by
      rw [show γ = fun s => torusThickMap θ φ v0 +
          s • (if k = 0 then outCorMatCol O 2 else outCorMatCol O 3) from funext hw_eq]
      exact (((hasDerivAt_id (0 : ℝ)).smul_const
        (if k = 0 then outCorMatCol O 2 else outCorMatCol O 3)).const_add
        (torusThickMap θ φ v0)).congr_deriv (one_smul ℝ _)
    have hγ0 : γ 0 = torusThickMap θ φ v0 := by simp [γ]
    have hd0 : DifferentiableAt ℝ (outCorTwistTorus side false) (γ 0) := by rw [hγ0]; exact hDiff
    have hcomp := hd0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγd
    rw [hγ0] at hcomp
    have hev : (outCorTwistTorus side false ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
        fun s => torusThickMap θ φ (rotAngle2D α v0) +
          s • ((rotAngle2D α w_dir 0) • outCorMatCol O 2 + (rotAngle2D α w_dir 1) • outCorMatCol O 3) := by
      have hopen : IsOpen {s : ℝ | ‖v0 + (4 * s) • w_dir‖ < 3 / 2} :=
        isOpen_lt (continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)).norm continuous_const
      filter_upwards [hopen.mem_nhds (by simp [hv0n]; norm_num : (‖v0 + (4 * (0 : ℝ)) • w_dir‖) < 3 / 2)] with s hs
      change outCorTwistTorus side false (torusThickMap θ φ (v0 + (4 * s) • w_dir)) = _
      rw [outCorTwistTorus_on_thick side false hθn hφn hs, hArg]
      have hlin : outCorTwistRot false (outCorCirclePt t) (v0 + (4 * s) • w_dir) =
          rotAngle2D α v0 + (4 * s) • rotAngle2D α w_dir := by
        ext i; fin_cases i <;> simp [outCorTwistRot, rotAngle2D, α] <;> ring
      rw [hlin]
      ext i; fin_cases i <;>
        simp [torusThickMap, euc2ProdToEuc4, mkEuc4, outCorMatCol, O, outCorTorusFrame] <;> ring
    have hd2 : HasDerivAt (fun s : ℝ => torusThickMap θ φ (rotAngle2D α v0) +
        s • ((rotAngle2D α w_dir 0) • outCorMatCol O 2 + (rotAngle2D α w_dir 1) • outCorMatCol O 3))
        ((rotAngle2D α w_dir 0) • outCorMatCol O 2 + (rotAngle2D α w_dir 1) • outCorMatCol O 3) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const
        ((rotAngle2D α w_dir 0) • outCorMatCol O 2 + (rotAngle2D α w_dir 1) • outCorMatCol O 3)).const_add
        (torusThickMap θ φ (rotAngle2D α v0))).congr_deriv (one_smul ℝ _)
    rw [hp_eq]
    exact hcomp.unique (hd2.congr_of_eventuallyEq hev)
  constructor
  · simpa [rotAngle2D] using hrad 0 (WithLp.toLp 2 ![1, 0]) (fun s => by
      ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4, mkEuc4, outCorMatCol, O, outCorTorusFrame] <;> ring)
  · simpa [rotAngle2D] using hrad 1 (WithLp.toLp 2 ![0, 1]) (fun s => by
      ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4, mkEuc4, outCorMatCol, O, outCorTorusFrame] <;> ring)

private lemma outCor_twist_fderiv_top (side : Bool) (t : unitInterval) :
    let θ := if side then torusAntiE0 else outCorCirclePt t
    let φ := if side then outCorCirclePt t else torusAntiE0
    let O := outCorTorusFrame θ φ
    let D := outCorCLMToMat4 (fderiv ℝ (outCorTwistTorus side false) (extBasisModel4D side (outCorCircleEuc4 t)))
    let M := O.transpose * D * O
    0 < M 0 0 ∧ M 1 0 = 0 ∧ M 0 1 = 0 ∧ 0 < M 1 1 := by
  dsimp only
  let θ := if side then torusAntiE0 else outCorCirclePt t
  let φ := if side then outCorCirclePt t else torusAntiE0
  let v0 := if side then torusAntiE0 else torusBaseE0
  let O := outCorTorusFrame θ φ
  let D := outCorCLMToMat4 (fderiv ℝ (outCorTwistTorus side false) (extBasisModel4D side (outCorCircleEuc4 t)))
  let M := O.transpose * D * O
  let α := outCorTwistAngle (outCorCirclePt t)
  have hθn : ‖θ‖ = 1 := by dsimp only [θ]; cases side <;> [exact outCorCirclePt_norm t; exact norm_torusAntiE0]
  have hφn : ‖φ‖ = 1 := by dsimp only [φ]; cases side <;> [exact norm_torusAntiE0; exact outCorCirclePt_norm t]
  have hv0n : ‖v0‖ = 1 := by dsimp only [v0]; cases side <;> [exact norm_torusBaseE0; exact norm_torusAntiE0]
  have hp_eq : extBasisModel4D side (outCorCircleEuc4 t) = torusThickMap θ φ v0 := outCor_extBasis_circle_eq side t
  have hmem : torusThickMap θ φ v0 ∈ outCorTorusBallDom := by
    have h0 := torusThickInv_leftInverse hθn hφn hv0n.le
    exact ⟨torusThickMap_mem_openDom hθn hφn hv0n.le, by rw [h0.2.2, hv0n]; norm_num⟩
  have hDiff : DifferentiableAt ℝ (outCorTwistTorus side false) (torusThickMap θ φ v0) :=
    ((outCorTwistTorus_contDiffOn side false).contDiffAt (isOpen_outCorTorusBallDom.mem_nhds hmem)).differentiableAt (by simp)
  have hArg : (if side then φ else θ) = outCorCirclePt t := by dsimp only [θ, φ]; cases side <;> rfl
  let r0 : ℝ := 1 + (1 / 4 : ℝ) * v0 0
  let r1 : ℝ := 1 + (1 / 4 : ℝ) * v0 1
  have hr0 : 0 < r0 := by
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v0 0).trans hv0n.le
    dsimp only [r0]; linarith [(abs_le.mp this).1]
  have hr1 : 0 < r1 := by
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v0 1).trans hv0n.le
    dsimp only [r1]; linarith [(abs_le.mp this).1]
  let v' := rotAngle2D α v0
  have hv'n : ‖v'‖ = 1 := by rw [norm_rotAngle2D, hv0n]
  let r0' : ℝ := 1 + (1 / 4 : ℝ) * v' 0
  let r1' : ℝ := 1 + (1 / 4 : ℝ) * v' 1
  have hr0' : 0 < r0' := by
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans hv'n.le
    dsimp only [r0']; linarith [(abs_le.mp this).1]
  have hr1' : 0 < r1' := by
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 1).trans hv'n.le
    dsimp only [r1']; linarith [(abs_le.mp this).1]
  have hdot_tang (γ : ℝ → Euc4) (j : Fin 4) (hγ0 : γ 0 = torusThickMap θ φ v0)
      (hγd : HasDerivAt γ (outCorMatCol O j) 0) (i : Fin 4) (val : ℝ)
      (hproj : HasDerivAt (fun s => inner ℝ (outCorMatCol O i) (outCorTwistTorus side false (γ s))) val 0) :
      M i j = val := by
    dsimp only [M, D]
    rw [outCor_mat_conj_entry O _ i j, hp_eq]
    have hd := hDiff
    rw [← hγ0] at hd ⊢
    have hc := hd.hasFDerivAt.comp_hasDerivAt 0 hγd
    exact ((innerSL ℝ (outCorMatCol O i)).hasFDerivAt.comp_hasDerivAt 0 hc).unique hproj
  let γ0 (s : ℝ) : Euc4 := torusThickMap (rotAngle2D (s / r0) θ) φ v0
  let γ1 (s : ℝ) : Euc4 := torusThickMap θ (rotAngle2D (-s / r1) φ) v0
  have hγ0d : HasDerivAt γ0 (outCorMatCol O 0) 0 := by
    have hpi : HasDerivAt (fun s : ℝ => fun i : Fin 4 => (γ0 s) i) (outCorMatCol O 0).ofLp 0 := by
      refine hasDerivAt_pi.mpr fun i => ?_
      fin_cases i
      · change HasDerivAt (fun s => r0 * (Real.cos (s / r0) * θ 0 - Real.sin (s / r0) * θ 1)) (-θ 1) 0
        have h := (((Real.hasDerivAt_cos ((0 : ℝ) / r0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const r0) |>.mul_const (θ 0)).sub
          ((Real.hasDerivAt_sin ((0 : ℝ) / r0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const r0) |>.mul_const (θ 1))).const_mul r0
        refine h.congr_deriv ?_
        simp only [zero_div, Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, one_mul]
        field_simp [hr0.ne']; ring
      · change HasDerivAt (fun s => r0 * (Real.sin (s / r0) * θ 0 + Real.cos (s / r0) * θ 1)) (θ 0) 0
        have h := (((Real.hasDerivAt_sin ((0 : ℝ) / r0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const r0) |>.mul_const (θ 0)).add
          ((Real.hasDerivAt_cos ((0 : ℝ) / r0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const r0) |>.mul_const (θ 1))).const_mul r0
        refine h.congr_deriv ?_
        simp only [zero_div, Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, add_zero, one_mul]
        field_simp [hr0.ne']
      · simpa [γ0, torusThickMap, euc2ProdToEuc4, mkEuc4, outCorMatCol, O, outCorTorusFrame] using hasDerivAt_const (0 : ℝ) _
      · simpa [γ0, torusThickMap, euc2ProdToEuc4, mkEuc4, outCorMatCol, O, outCorTorusFrame] using hasDerivAt_const (0 : ℝ) _
    exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hpi)
  have hγ1d : HasDerivAt γ1 (outCorMatCol O 1) 0 := by
    have hpi : HasDerivAt (fun s : ℝ => fun i : Fin 4 => (γ1 s) i) (outCorMatCol O 1).ofLp 0 := by
      refine hasDerivAt_pi.mpr fun i => ?_
      fin_cases i
      · simpa [γ1, torusThickMap, euc2ProdToEuc4, mkEuc4, outCorMatCol, O, outCorTorusFrame] using hasDerivAt_const (0 : ℝ) _
      · simpa [γ1, torusThickMap, euc2ProdToEuc4, mkEuc4, outCorMatCol, O, outCorTorusFrame] using hasDerivAt_const (0 : ℝ) _
      · change HasDerivAt (fun s => r1 * (Real.cos (-s / r1) * φ 0 - Real.sin (-s / r1) * φ 1)) (φ 1) 0
        have h := (((Real.hasDerivAt_cos (-(0 : ℝ) / r1)).comp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).neg).div_const r1) |>.mul_const (φ 0)).sub
          ((Real.hasDerivAt_sin (-(0 : ℝ) / r1)).comp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).neg).div_const r1) |>.mul_const (φ 1))).const_mul r1
        refine h.congr_deriv ?_
        simp only [neg_zero, zero_div, Real.sin_zero, Real.cos_zero, zero_mul, one_mul]
        field_simp [hr1.ne']; ring
      · change HasDerivAt (fun s => r1 * (Real.sin (-s / r1) * φ 0 + Real.cos (-s / r1) * φ 1)) (-φ 0) 0
        have h := (((Real.hasDerivAt_sin (-(0 : ℝ) / r1)).comp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).neg).div_const r1) |>.mul_const (φ 0)).add
          ((Real.hasDerivAt_cos (-(0 : ℝ) / r1)).comp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).neg).div_const r1) |>.mul_const (φ 1))).const_mul r1
        refine h.congr_deriv ?_
        simp only [neg_zero, zero_div, Real.sin_zero, Real.cos_zero, zero_mul, add_zero, one_mul]
        field_simp [hr1.ne']
    exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hpi)
  have hθsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθn] at this; simpa [Real.norm_eq_abs] using this.symm
  have hφsq : φ 0 ^ 2 + φ 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq φ; rw [Fin.sum_univ_two, hφn] at this; simpa [Real.norm_eq_abs] using this.symm
  have hM00 : M 0 0 = r0' / r0 := by
    refine hdot_tang γ0 0 (by simp [γ0, rotAngle2D_zero]) hγ0d 0 (r0' / r0) ?_
    let g0 (s : ℝ) : Euc 2 × Euc 2 := (if side then φ else rotAngle2D (s / r0) θ, v0)
    have harg_c : Continuous g0 := by
      dsimp only [g0]; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)).prodMk continuous_const
        fin_cases i
        · exact ((Real.continuous_cos.comp (continuous_id.div_const r0)).mul continuous_const).sub
            ((Real.continuous_sin.comp (continuous_id.div_const r0)).mul continuous_const)
        · exact ((Real.continuous_sin.comp (continuous_id.div_const r0)).mul continuous_const).add
            ((Real.continuous_cos.comp (continuous_id.div_const r0)).mul continuous_const)
      · exact continuous_const
    have hmem0 : g0 0 ∈ {u : Euc 2 | 1 / 2 < ‖u‖} ×ˢ Set.univ := by
      refine ⟨?_, trivial⟩
      simp only [g0, zero_div, rotAngle2D_zero, hArg]
      change (1 / 2 : ℝ) < ‖outCorCirclePt t‖
      rw [outCorCirclePt_norm]; norm_num
    have hrot_at := ContinuousAt.comp (f := g0)
      ((contDiffOn_outCorTwistRot false).continuousOn.continuousAt
        (((isOpen_lt continuous_const continuous_norm).prod isOpen_univ).mem_nhds hmem0))
      (harg_c.continuousAt (x := (0 : ℝ)))
    have h0c := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp hrot_at
    have hcont := (continuousAt_const (y := (1 : ℝ))).add ((continuousAt_const (y := (1 / 4 : ℝ))).mul h0c)
    have hsin : HasDerivAt (fun s => Real.sin (s / r0)) (1 / r0) 0 := by
      have hdiv : HasDerivAt (fun s : ℝ => s / r0) (1 / r0) 0 := (hasDerivAt_id (0 : ℝ)).div_const r0
      refine ((Real.hasDerivAt_sin ((0 : ℝ) / r0)).comp (0 : ℝ) hdiv).congr_deriv ?_
      simp only [zero_div, Real.cos_zero, one_mul]
    have hprod := outCor_hasDerivAt_mul_zero hcont hsin (by simp)
    have hf : (fun s => inner ℝ (outCorMatCol O 0) (outCorTwistTorus side false (γ0 s))) =
        fun s => (1 + (1 / 4 : ℝ) * (outCorTwistRot false (g0 s).1 (g0 s).2) 0) * Real.sin (s / r0) := by
      funext s
      rw [outCorTwistTorus_on_thick side false (by rw [norm_rotAngle2D, hθn]) hφn (by rw [hv0n]; norm_num),
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
      set vs := outCorTwistRot false (if side then φ else rotAngle2D (s / r0) θ) v0
      simp [outCorMatCol, O, outCorTorusFrame, torusThickMap, euc2ProdToEuc4, mkEuc4, rotAngle2D]
      linear_combination (1 + (1 / 4 : ℝ) * vs 0) * Real.sin (s / r0) * hθsq
    rw [hf]
    refine hprod.congr_deriv ?_
    have h0val : (1 + (1 / 4 : ℝ) * (outCorTwistRot false (g0 0).1 (g0 0).2) 0) = r0' := by
      simp [g0, zero_div, rotAngle2D_zero, hArg, r0', v', outCorTwistRot, α]
    change (1 + (1 / 4 : ℝ) * (outCorTwistRot false (g0 0).1 (g0 0).2) 0) * (1 / r0) = r0' / r0
    rw [h0val]; ring
  have hM10 : M 1 0 = 0 := by
    refine hdot_tang γ0 0 (by simp [γ0, rotAngle2D_zero]) hγ0d 1 0 ?_
    have hf : (fun s => inner ℝ (outCorMatCol O 1) (outCorTwistTorus side false (γ0 s))) = fun _ => 0 := by
      funext s
      rw [outCorTwistTorus_on_thick side false (by rw [norm_rotAngle2D, hθn]) hφn (by rw [hv0n]; norm_num),
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
      simp [outCorMatCol, O, outCorTorusFrame, torusThickMap, euc2ProdToEuc4, mkEuc4]; ring
    rw [hf]; exact hasDerivAt_const 0 0
  have hM01 : M 0 1 = 0 := by
    refine hdot_tang γ1 1 (by simp [γ1, rotAngle2D_zero]) hγ1d 0 0 ?_
    have hf : (fun s => inner ℝ (outCorMatCol O 0) (outCorTwistTorus side false (γ1 s))) = fun _ => 0 := by
      funext s
      rw [outCorTwistTorus_on_thick side false hθn (by rw [norm_rotAngle2D, hφn]) (by rw [hv0n]; norm_num),
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
      simp [outCorMatCol, O, outCorTorusFrame, torusThickMap, euc2ProdToEuc4, mkEuc4]; ring
    rw [hf]; exact hasDerivAt_const 0 0
  have hM11 : M 1 1 = r1' / r1 := by
    refine hdot_tang γ1 1 (by simp [γ1, rotAngle2D_zero]) hγ1d 1 (r1' / r1) ?_
    let g1 (s : ℝ) : Euc 2 × Euc 2 := (if side then rotAngle2D (-s / r1) φ else θ, v0)
    have harg_c : Continuous g1 := by
      dsimp only [g1]; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact continuous_const
      · refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)).prodMk continuous_const
        fin_cases i
        · exact ((Real.continuous_cos.comp (continuous_id.neg.div_const r1)).mul continuous_const).sub
            ((Real.continuous_sin.comp (continuous_id.neg.div_const r1)).mul continuous_const)
        · exact ((Real.continuous_sin.comp (continuous_id.neg.div_const r1)).mul continuous_const).add
            ((Real.continuous_cos.comp (continuous_id.neg.div_const r1)).mul continuous_const)
    have hmem1 : g1 0 ∈ {u : Euc 2 | 1 / 2 < ‖u‖} ×ˢ Set.univ := by
      refine ⟨?_, trivial⟩
      simp only [g1, neg_zero, zero_div, rotAngle2D_zero, hArg]
      change (1 / 2 : ℝ) < ‖outCorCirclePt t‖
      rw [outCorCirclePt_norm]; norm_num
    have hrot_at := ContinuousAt.comp (f := g1)
      ((contDiffOn_outCorTwistRot false).continuousOn.continuousAt
        (((isOpen_lt continuous_const continuous_norm).prod isOpen_univ).mem_nhds hmem1))
      (harg_c.continuousAt (x := (0 : ℝ)))
    have h1c := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp hrot_at
    have hcont := (continuousAt_const (y := (1 : ℝ))).add ((continuousAt_const (y := (1 / 4 : ℝ))).mul h1c)
    have hsin : HasDerivAt (fun s => Real.sin (s / r1)) (1 / r1) 0 := by
      have hdiv : HasDerivAt (fun s : ℝ => s / r1) (1 / r1) 0 := (hasDerivAt_id (0 : ℝ)).div_const r1
      refine ((Real.hasDerivAt_sin ((0 : ℝ) / r1)).comp (0 : ℝ) hdiv).congr_deriv ?_
      simp only [zero_div, Real.cos_zero, one_mul]
    have hprod := outCor_hasDerivAt_mul_zero hcont hsin (by simp)
    have hf : (fun s => inner ℝ (outCorMatCol O 1) (outCorTwistTorus side false (γ1 s))) =
        fun s => (1 + (1 / 4 : ℝ) * (outCorTwistRot false (g1 s).1 (g1 s).2) 1) * Real.sin (s / r1) := by
      funext s
      rw [outCorTwistTorus_on_thick side false hθn (by rw [norm_rotAngle2D, hφn]) (by rw [hv0n]; norm_num),
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
      set vs := outCorTwistRot false (if side then rotAngle2D (-s / r1) φ else θ) v0
      simp [outCorMatCol, O, outCorTorusFrame, torusThickMap, euc2ProdToEuc4, mkEuc4, rotAngle2D,
        neg_div, Real.cos_neg, Real.sin_neg]
      linear_combination (1 + (1 / 4 : ℝ) * vs 1) * Real.sin (s / r1) * hφsq
    rw [hf]
    refine hprod.congr_deriv ?_
    have h0val : (1 + (1 / 4 : ℝ) * (outCorTwistRot false (g1 0).1 (g1 0).2) 1) = r1' := by
      simp [g1, neg_zero, zero_div, rotAngle2D_zero, hArg, r1', v', outCorTwistRot, α]
    change (1 + (1 / 4 : ℝ) * (outCorTwistRot false (g1 0).1 (g1 0).2) 1) * (1 / r1) = r1' / r1
    rw [h0val]; ring
  exact ⟨by change 0 < M 0 0; rw [hM00]; exact div_pos hr0' hr0, hM10, hM01,
    by change 0 < M 1 1; rw [hM11]; exact div_pos hr1' hr1⟩

/-- The Jacobian loop of `outCorTwistTorus side false` along `extBasisModel4D side ∘ outCorCircleEuc4`
is **spin-odd** (`¬ OutCorGL4LoopEven`)! -/
theorem outCorTwistTorus_fderiv_not_even (side : Bool) :
    ¬ OutCorGL4LoopEven (fun t : unitInterval =>
      outCorCLMToMat4 (fderiv ℝ (outCorTwistTorus side false) (extBasisModel4D side (outCorCircleEuc4 t)))) := by
  let θ_of (t : unitInterval) : Euc 2 := if side then torusAntiE0 else outCorCirclePt t
  let φ_of (t : unitInterval) : Euc 2 := if side then outCorCirclePt t else torusAntiE0
  let v0 : Euc 2 := if side then torusAntiE0 else torusBaseE0
  have hθn (t : unitInterval) : ‖θ_of t‖ = 1 := by
    dsimp only [θ_of]; cases side <;> [exact outCorCirclePt_norm t; exact norm_torusAntiE0]
  have hφn (t : unitInterval) : ‖φ_of t‖ = 1 := by
    dsimp only [φ_of]; cases side <;> [exact norm_torusAntiE0; exact outCorCirclePt_norm t]
  have hv0n : ‖v0‖ = 1 := by dsimp only [v0]; cases side <;> [exact norm_torusBaseE0; exact norm_torusAntiE0]
  have hp_eq (t : unitInterval) : extBasisModel4D side (outCorCircleEuc4 t) = torusThickMap (θ_of t) (φ_of t) v0 :=
    outCor_extBasis_circle_eq side t
  have hp_mem (t : unitInterval) : extBasisModel4D side (outCorCircleEuc4 t) ∈ outCorTorusBallDom := by
    rw [hp_eq t]
    have h0 := torusThickInv_leftInverse (hθn t) (hφn t) hv0n.le
    exact ⟨torusThickMap_mem_openDom (hθn t) (hφn t) hv0n.le, by rw [h0.2.2, hv0n]; norm_num⟩
  let D (t : unitInterval) : Matrix (Fin 4) (Fin 4) ℝ :=
    outCorCLMToMat4 (fderiv ℝ (outCorTwistTorus side false) (extBasisModel4D side (outCorCircleEuc4 t)))
  let O (t : unitInterval) : Matrix (Fin 4) (Fin 4) ℝ := outCorTorusFrame (θ_of t) (φ_of t)
  let M (t : unitInterval) : Matrix (Fin 4) (Fin 4) ℝ := (O t).transpose * D t * O t
  have hcirc_c : Continuous outCorCirclePt :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
  have hθ_c : Continuous θ_of := by cases side <;> [exact hcirc_c; exact continuous_const]
  have hφ_c : Continuous φ_of := by cases side <;> [exact continuous_const; exact hcirc_c]
  have hθ0c : Continuous (fun t => θ_of t 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hθ_c
  have hθ1c : Continuous (fun t => θ_of t 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hθ_c
  have hφ0c : Continuous (fun t => φ_of t 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hφ_c
  have hφ1c : Continuous (fun t => φ_of t 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hφ_c
  have hOc : Continuous O := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> dsimp only [O, outCorTorusFrame]
    all_goals first | exact continuous_const | exact hθ0c | exact hθ1c | exact hθ1c.neg | exact hφ0c | exact hφ0c.neg | exact hφ1c
  have hOTc : Continuous (fun t => (O t).transpose) :=
    continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp ((continuous_apply j).comp hOc)
  have hpc : Continuous (fun t => extBasisModel4D side (outCorCircleEuc4 t)) := by
    have he : Continuous (fun t => torusThickMap (θ_of t) (φ_of t) v0) := by
      unfold torusThickMap
      exact contDiff_euc2ProdToEuc4.continuous.comp
        ((hθ_c.const_smul (1 + (1 / 4 : ℝ) * v0 0)).prodMk (hφ_c.const_smul (1 + (1 / 4 : ℝ) * v0 1)))
    exact he.congr fun t => (hp_eq t).symm
  have hDc' := continuous_outCorCLMToMat4.comp
    (((outCorTwistTorus_contDiffOn side false).continuousOn_fderiv_of_isOpen isOpen_outCorTorusBallDom (by simp)).comp_continuous
      hpc hp_mem)
  have hDc : Continuous D := hDc'
  have hDdet (t : unitInterval) : (D t).det ≠ 0 :=
    outCorCLMToMat4_det_ne_zero (outCorTwistTorus_bijective_fderiv side false (hp_mem t))
  have hOdet (t : unitInterval) : (O t).det ≠ 0 := by rw [(outCorTorusFrame_isSO4 (hθn t) (hφn t)).2]; exact one_ne_zero
  have hOTdet (t : unitInterval) : ((O t).transpose).det ≠ 0 := by rw [Matrix.det_transpose]; exact hOdet t
  have h10_circ : outCorCirclePt 1 = outCorCirclePt 0 := by
    ext i; fin_cases i <;> simp [outCorCirclePt, Real.cos_two_pi, Real.sin_two_pi]
  have hO10 : O 1 = O 0 := by dsimp only [O, θ_of, φ_of]; cases side <;> simp [h10_circ]
  have hD10 : D 1 = D 0 := by dsimp only [D]; rw [hp_eq 1, hp_eq 0]; dsimp only [θ_of, φ_of]; cases side <;> simp [h10_circ]
  have hO_inner (t : unitInterval) (i j : Fin 4) : inner ℝ (outCorMatCol (O t) i) (outCorMatCol (O t) j) = if i = j then 1 else 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simpa [outCorMatCol, mul_comm] using outCorIsSO4_col_inner (outCorTorusFrame_isSO4 (hθn t) (hφn t)) i j
  have hMcol2 (t : unitInterval) (i : Fin 4) :
      M t i 2 = ![0, 0, Real.cos (outCorTwistAngle (outCorCirclePt t)), Real.sin (outCorTwistAngle (outCorCirclePt t))] i := by
    dsimp only [M, D]
    rw [outCor_mat_conj_entry (O t) _ i 2, (outCor_twist_fderiv_col23 side t).1,
      inner_add_right, inner_smul_right, inner_smul_right, hO_inner, hO_inner]
    fin_cases i <;> simp
  have hMcol3 (t : unitInterval) (i : Fin 4) :
      M t i 3 = ![0, 0, -Real.sin (outCorTwistAngle (outCorCirclePt t)), Real.cos (outCorTwistAngle (outCorCirclePt t))] i := by
    dsimp only [M, D]
    rw [outCor_mat_conj_entry (O t) _ i 3, (outCor_twist_fderiv_col23 side t).2,
      inner_add_right, inner_smul_right, inner_smul_right, hO_inner, hO_inner]
    fin_cases i <;> simp
  obtain ⟨hlc, hl0, hl1, hltr⟩ := outCorTwistLiftAngle_props
  let H (q : unitInterval × unitInterval) : Matrix (Fin 4) (Fin 4) ℝ :=
    (1 - (q.1 : ℝ)) • M q.2 + (q.1 : ℝ) • outCorDiagNormalRot (outCorTwistLiftAngle q.2)
  have hMc : Continuous M := (hOTc.matrix_mul hDc).matrix_mul hOc
  have hDRc : Continuous (fun t => outCorDiagNormalRot (outCorTwistLiftAngle t)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> dsimp only [outCorDiagNormalRot]
    all_goals first | exact continuous_const | exact Real.continuous_cos.comp hlc |
      exact Real.continuous_sin.comp hlc | exact (Real.continuous_sin.comp hlc).neg
  have hHc : Continuous H :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hMc.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (hDRc.comp continuous_snd))
  have hHdet (q : unitInterval × unitInterval) : (H q).det ≠ 0 := by
    have ht := outCor_twist_fderiv_top side q.2
    have htr := hltr q.2
    exact outCor_blockRot_homotopy_det_ne_zero (M q.2) q.1 (outCorTwistLiftAngle q.2)
      ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
      (fun i => by rw [hMcol2 q.2 i, htr.1, htr.2])
      (fun i => by rw [hMcol3 q.2 i, htr.1, htr.2])
  have hHloop (s : unitInterval) : H (s, 1) = H (s, 0) := by
    have hM10 : M 1 = M 0 := by dsimp only [M]; rw [hO10, hD10]
    have hDR10 : outCorDiagNormalRot (outCorTwistLiftAngle 1) = outCorDiagNormalRot (outCorTwistLiftAngle 0) := by
      rw [hl1, hl0]; ext i j; fin_cases i <;> fin_cases j <;> simp [outCorDiagNormalRot, Real.cos_two_pi, Real.sin_two_pi]
    dsimp only [H]; rw [hM10, hDR10]
  have hM_odd : ¬ OutCorGL4LoopEven M := by
    have hhom := outCorGL4LoopEven_homotopy hHc hHdet hHloop
    have h0 : (fun t => H (0, t)) = M := funext fun t => by
      dsimp only [H]
      have h0' : ((0 : unitInterval) : ℝ) = 0 := rfl
      rw [h0', sub_zero, one_smul, zero_smul, add_zero]
    have h1 : (fun t => H (1, t)) = fun t => outCorDiagNormalRot (outCorTwistLiftAngle t) := funext fun t => by
      dsimp only [H]
      have h1' : ((1 : unitInterval) : ℝ) = 1 := rfl
      rw [h1', sub_self, zero_smul, zero_add, one_smul]
    rw [h0, h1] at hhom
    exact fun hMe => outCor_spin4_diagNormalRot_not_even hlc hl0 hl1 (hhom.mp hMe)
  intro hDe
  apply hM_odd
  have hOD_even := outCorGL4LoopEven_mul hOTc hOTdet (by rw [hO10]) hDc hDdet hD10
  have hM_even := outCorGL4LoopEven_mul (hOTc.matrix_mul hDc)
    (fun t => by rw [Matrix.det_mul]; exact mul_ne_zero (hOTdet t) (hDdet t))
    (by rw [hO10, hD10]) hOc hOdet hO10
  have hOT_O : OutCorGL4LoopEven (fun t => (O t).transpose) ↔ OutCorGL4LoopEven O := by
    have h1 := outCorGL4LoopEven_mul hOTc hOTdet (by rw [hO10]) hOc hOdet hO10
    have hprod : (fun t => (O t).transpose * O t) = fun _ => 1 := funext fun t => (outCorTorusFrame_isSO4 (hθn t) (hφn t)).1
    rw [hprod] at h1
    have h1e : OutCorGL4LoopEven (fun _ : unitInterval => (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
      have h1SO : OutCorIsSO4 (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
        rw [← outCorSpin4Mat_one]; exact outCorSpin4Mat_isSO4 outCorSpin4One
      unfold OutCorGL4LoopEven outCorAlignDet
      simp only [Matrix.det_one, one_pos, ↓reduceIte, outCorGramSchmidt4_eq_self h1SO]
      exact ⟨fun _ => outCorSpin4One, continuous_const, fun _ => outCorSpin4Mat_one, rfl⟩
    exact h1.mp h1e
  exact hM_even.mpr ⟨fun h => hOT_O.mp ((hOD_even.mp h).mpr hDe),
    fun h => hOD_even.mpr ⟨fun _ => hDe, fun _ => hOT_O.mpr h⟩⟩

#print axioms outCorTwistTorus_fderiv_not_even

end Poincare4DModern.Core
