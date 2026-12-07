import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_02A_UnifiedSpec4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1D_ManifoldRibbonPushoff4D

/-!
# AGY #69 — Frontier #2 Final M2 Module 01B: Cap Signs & Formal `northPoleS2` Obstruction

Proves exact cap decompositions, `swarmV5SphereCoreAt` orientation-sign formulas on Cap A and
Cap B, and the **formal `IsEmpty (SwarmV5FinalM2 fb pre)` obstruction**:
- `swarmV5FinalM2_northPole_sign_obstruction`
- `swarmV5FinalM2_northPole_oddHit_obstruction`

`SwarmV5FinalM2.sym_pair_fill_U` (and `sym_pair_fill_sym`) evaluates signs via
`swarmV5SphereCoreAt S u`, which uses `sphereReflectTo u`. Because `sphereReflectTo u` is a
Householder reflection (`det = -1`) for all `u ≠ northPoleS2` and `id` (`det = +1`) solely at
`u = northPoleS2 = symCapBPoint 0 true` (center `u = 0` of the `+B` cap), any hit of the
normal arc `t ↦ (pre.MB_par k).extMap (0, (0, +t))` with `swarmV5FinalUCore fb l b` flips sign
relative to all other `+B`-cap hits (`u ≠ 0`), changing zero net algebraic intersection number
to `2 * ∑_{u=0} sign ≠ 0` and obstructing any sign-reversing involution `inv`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section CapSignsAndObstruction

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Any two `SwarmW13SymContractionSphere`s with the same `(C, M_A, M_B, ε, η_M)` have identical
`.sphere.core` everywhere on `SphereS2` (independent of normal-fiber thickness `η`). -/
lemma swarmV5FinalM2_sym_core_eq_of_eps
    {K' : Set M} {C : SmoothChart4D M K'} {b_A b_B : FramedDiskBoundary M K'}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S₁ S₂ : SwarmW13SymContractionSphere C M_A M_B ε η_M) :
    S₁.sphere.core = S₂.sphere.core := by
  ext q
  let w0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
  change S₁.sphere.framing (q, w0) = S₂.sphere.framing (q, w0)
  by_cases hB : symRadSqB q.1 ≤ 1 / 128
  · rw [S₁.capB_agree q w0 (hB.trans (by norm_num)), S₂.capB_agree q w0 (hB.trans (by norm_num))]
    congr 1; unfold symCapArgB; rw [hcl0]
    ext i; fin_cases i <;> simp
  · push Not at hB
    by_cases hA : symRadSqA q.1 ≤ 1 / 128
    · rw [S₁.capA_agree q w0 (hA.trans (by norm_num)), S₂.capA_agree q w0 (hA.trans (by norm_num))]
      congr 1; unfold symCapArgA; rw [hcl0]
      ext i; fin_cases i <;> simp
    · push Not at hA
      rw [S₁.model_agree q w0 hB hA, S₂.model_agree q w0 hB hA, symModel_zero, symModel_zero]

lemma swarmV5FinalM2_symCapB_radSq (u : ClosedD2) (signPos : Bool) :
    symRadSqB (symCapBPoint u signPos).1 = ‖(u : Euc 2)‖ ^ 2 / 64 := by
  have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 ≤ 1 := by
    have h1 : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u.1, mem_closedBall_zero_iff.mp u.2]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  have hrad : (7 / 8 : ℝ) ^ 2 ≤ 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 := by nlinarith
  have hsq_ge : (7 / 8 : ℝ) ≤ Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) := by
    have := Real.sqrt_le_sqrt hrad; rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 8)] at this
  have habs : (7 / 8 : ℝ) ≤ |(symCapBPoint u signPos).1 2| := by
    change (7 / 8 : ℝ) ≤ |(if signPos then (1 : ℝ) else -1) * Real.sqrt _|
    cases signPos <;> simp [abs_of_nonneg (Real.sqrt_nonneg _), hsq_ge]
  have hax : symAxisB ((symCapBPoint u signPos).1 2) = 0 := by simp [symAxisB, symB2_eq_one habs]
  rw [symRadSqB, hax, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [symCapBPoint, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  ring

lemma swarmV5FinalM2_symCapA_radSq (u : ClosedD2) (signPos : Bool) :
    symRadSqA (symCapAPoint u signPos).1 = ‖(u : Euc 2)‖ ^ 2 / 64 := by
  have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 ≤ 1 := by
    have h1 : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u.1, mem_closedBall_zero_iff.mp u.2]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  have hrad : (7 / 8 : ℝ) ^ 2 ≤ 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 := by nlinarith
  have hsq_ge : (7 / 8 : ℝ) ≤ Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) := by
    have := Real.sqrt_le_sqrt hrad; rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 8)] at this
  have habs : (7 / 8 : ℝ) ≤ |(symCapAPoint u signPos).1 1| := by
    change (7 / 8 : ℝ) ≤ |(if signPos then (1 : ℝ) else -1) * Real.sqrt _|
    cases signPos <;> simp [abs_of_nonneg (Real.sqrt_nonneg _), hsq_ge]
  have hax : symAxisA ((symCapAPoint u signPos).1 1) = 0 := by simp [symAxisA, symB2_eq_one habs]
  rw [symRadSqA, hax, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [symCapAPoint, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val, sub_zero]
  ring

lemma swarmV5FinalM2_symCapB_decomp {q : SphereS2} (hB : symRadSqB q.1 ≤ 1 / 64) :
    ∃ (u : ClosedD2) (signPos : Bool),
      ‖(u : Euc 2)‖ ^ 2 = 64 * symRadSqB q.1 ∧ q = symCapBPoint u signPos := by
  obtain ⟨_, _, hrad⟩ := sphereS2_of_symRadSqB_le (hB.trans (by norm_num))
  let uv : Euc 2 := WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 1]
  have huv_sq : ‖uv‖ ^ 2 = 64 * symRadSqB q.1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hrad]
    simp only [uv, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  let u : ClosedD2 := ⟨uv, mem_closedBall_zero_iff.mpr (by nlinarith [norm_nonneg uv])⟩
  let sgn : Bool := decide (0 ≤ q.1 2)
  refine ⟨u, sgn, huv_sq, Subtype.ext ?_⟩
  have hsqS := sphereS2_coord_sq_sum q
  have hrad_eq : 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 = q.1 2 ^ 2 := by
    simp only [u, uv, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  ext i; fin_cases i
  · simp [symCapBPoint, u, uv]
  · simp [symCapBPoint, u, uv]
  · change q.1 2 = (if sgn then (1 : ℝ) else -1) * Real.sqrt _
    rw [hrad_eq, Real.sqrt_sq_eq_abs]
    by_cases h0 : 0 ≤ q.1 2
    · simp [sgn, h0, abs_of_nonneg h0]
    · push Not at h0; simp [sgn, not_le.mpr h0, abs_of_neg h0]

lemma swarmV5FinalM2_symCapA_decomp {q : SphereS2} (hA : symRadSqA q.1 ≤ 1 / 64) :
    ∃ (u : ClosedD2) (signPos : Bool),
      ‖(u : Euc 2)‖ ^ 2 = 64 * symRadSqA q.1 ∧ q = symCapAPoint u signPos := by
  obtain ⟨_, _, hrad⟩ := sphereS2_of_symRadSqA_le (hA.trans (by norm_num))
  let uv : Euc 2 := WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 2]
  have huv_sq : ‖uv‖ ^ 2 = 64 * symRadSqA q.1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hrad]
    simp only [uv, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  let u : ClosedD2 := ⟨uv, mem_closedBall_zero_iff.mpr (by nlinarith [norm_nonneg uv])⟩
  let sgn : Bool := decide (0 ≤ q.1 1)
  refine ⟨u, sgn, huv_sq, Subtype.ext ?_⟩
  have hsqS := sphereS2_coord_sq_sum q
  have hrad_eq : 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 = q.1 1 ^ 2 := by
    simp only [u, uv, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  ext i; fin_cases i
  · simp [symCapAPoint, u, uv]
  · change q.1 1 = (if sgn then (1 : ℝ) else -1) * Real.sqrt _
    rw [hrad_eq, Real.sqrt_sq_eq_abs]
    by_cases h0 : 0 ≤ q.1 1
    · simp [sgn, h0, abs_of_nonneg h0]
    · push Not at h0; simp [sgn, not_le.mpr h0, abs_of_neg h0]
  · simp [symCapAPoint, u, uv]

lemma swarmV5FinalM2_symCapB_core_eq
    {K' : Set M} {C : SmoothChart4D M K'} {b_A b_B : FramedDiskBoundary M K'}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M) (u : ClosedD2) (signPos : Bool) :
    S.sphere.core (symCapBPoint u signPos) =
      M_B.extMap (euc2ProdToEuc4 (u.1, (symSheetOffset hε0 hηM hεM signPos).1)) := by
  have hrad : symRadSqB (symCapBPoint u signPos).1 ≤ 1 / 64 := by
    rw [swarmV5FinalM2_symCapB_radSq]
    nlinarith [norm_nonneg u.1, mem_closedBall_zero_iff.mp u.2]
  obtain ⟨hz, hax, _⟩ := sphereS2_of_symRadSqB_le (hrad.trans (by norm_num))
  have hss : symSignSmooth ((symCapBPoint u signPos).1 2) = if signPos then 1 else -1 := by
    rw [symSignSmooth_eq_symSign (by linarith)]
    have hsq_pos : 0 < Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) := by
      have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 ≤ 1 := by
        have h1 : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u.1, mem_closedBall_zero_iff.mp u.2]
        rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
      exact Real.sqrt_pos.mpr (by nlinarith)
    cases signPos
    · exact symSign_neg (by change (-1 : ℝ) * Real.sqrt _ < 0; linarith)
    · exact symSign_pos (by change (1 : ℝ) * Real.sqrt _ > 0; linarith)
  have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
  change S.sphere.framing (symCapBPoint u signPos, ⟨0, mem_closedBall_self zero_le_one⟩) = _
  rw [S.capB_agree _ _ hrad]
  congr 1; unfold symCapArgB; rw [hax, hcl0, hss]
  ext i; fin_cases i <;> simp [symCapBPoint, symSheetOffset, euc2ProdToEuc4] <;> (try ring)

lemma swarmV5FinalM2_symCapA_core_eq
    {K' : Set M} {C : SmoothChart4D M K'} {b_A b_B : FramedDiskBoundary M K'}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M) (u : ClosedD2) (signPos : Bool) :
    S.sphere.core (symCapAPoint u signPos) =
      M_A.extMap (euc2ProdToEuc4 (u.1, (symSheetOffset hε0 hηM hεM signPos).1)) := by
  have hrad : symRadSqA (symCapAPoint u signPos).1 ≤ 1 / 64 := by
    rw [swarmV5FinalM2_symCapA_radSq]
    nlinarith [norm_nonneg u.1, mem_closedBall_zero_iff.mp u.2]
  obtain ⟨hy, hax, _⟩ := sphereS2_of_symRadSqA_le (hrad.trans (by norm_num))
  have hss : symSignSmooth ((symCapAPoint u signPos).1 1) = if signPos then 1 else -1 := by
    rw [symSignSmooth_eq_symSign (by linarith)]
    have hsq_pos : 0 < Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) := by
      have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 ≤ 1 := by
        have h1 : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u.1, mem_closedBall_zero_iff.mp u.2]
        rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
      exact Real.sqrt_pos.mpr (by nlinarith)
    cases signPos
    · exact symSign_neg (by change (-1 : ℝ) * Real.sqrt _ < 0; linarith)
    · exact symSign_pos (by change (1 : ℝ) * Real.sqrt _ > 0; linarith)
  have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
  change S.sphere.framing (symCapAPoint u signPos, ⟨0, mem_closedBall_self zero_le_one⟩) = _
  rw [S.capA_agree _ _ hrad]
  congr 1; unfold symCapArgA; rw [hax, hcl0, hss]
  ext i; fin_cases i <;> simp [symCapAPoint, symSheetOffset, euc2ProdToEuc4] <;> (try ring)

private def m2Obs_reflectCLM (q : SphereS2) : Euc 3 →L[ℝ] Euc 3 :=
  if q.1 = northPoleS2.1 then ContinuousLinearMap.id ℝ (Euc 3)
  else
    let w : Euc 3 := q.1 - northPoleS2.1
    ContinuousLinearMap.id ℝ (Euc 3) -
      (2 / ‖w‖ ^ 2) • (innerSL ℝ w).smulRight w

private lemma m2Obs_reflectCLM_apply (q : SphereS2) (v : Euc 3) :
    m2Obs_reflectCLM q v = sphereReflectTo q v := by
  unfold m2Obs_reflectCLM sphereReflectTo
  split_ifs
  · rfl
  · simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm]
    rw [smul_smul]; congr 1; ring

private def m2Obs_dHemi0 : Euc 2 →L[ℝ] Euc 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![2 * v 0, 2 * v 1, 0]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [mul_left_comm] }

private lemma m2Obs_hasFDerivAt_hemiPlus_zero :
    HasFDerivAt sphereS2HemispherePlus m2Obs_dHemi0 (0 : Euc 2) := by
  have hdiff : DifferentiableAt ℝ sphereS2HemispherePlus (0 : Euc 2) :=
    (contDiff_sphereS2HemispherePlus.differentiable (by simp)) 0
  have hfd_eq : fderiv ℝ sphereS2HemispherePlus (0 : Euc 2) = m2Obs_dHemi0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hsm : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
    have hline : HasDerivAt (fun t : ℝ => sphereS2HemispherePlus (t • v))
        (fderiv ℝ sphereS2HemispherePlus 0 v) 0 := by
      have hf : HasFDerivAt sphereS2HemispherePlus (fderiv ℝ sphereS2HemispherePlus 0) ((0 : ℝ) • v) := by
        simpa using hdiff.hasFDerivAt
      exact hf.comp_hasDerivAt 0 hsm
    have hsq : HasDerivAt (fun t : ℝ => t * t) 0 0 := by
      have h := (hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_id' (0 : ℝ))
      simpa using h
    have hden : HasDerivAt (fun t : ℝ => stereoDenom (t • v)) 0 0 := by
      have heq : (fun t : ℝ => stereoDenom (t • v)) = fun t => 1 + (v 0 ^ 2 + v 1 ^ 2) * (t * t) := by
        funext t; unfold stereoDenom; simp; ring
      rw [heq]
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hsq.const_mul (v 0 ^ 2 + v 1 ^ 2))
      simpa using h
    have hd1 : stereoDenom (0 : Euc 2) = 1 := by simp [stereoDenom]
    have hcomp_i : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => sphereS2HemispherePlus (t • v) i)
        (m2Obs_dHemi0 v i) 0 := fun i => by
      fin_cases i
      · have hn : HasDerivAt (fun t : ℝ => 2 * (t • v) 0) (2 * v 0) 0 := by
          have heq : (fun t : ℝ => 2 * (t • v) 0) = fun t => (2 * v 0) * t := by funext t; simp; ring
          rw [heq]; simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 * v 0)
        simpa [sphereS2HemispherePlus, m2Obs_dHemi0, hd1] using hn.fun_div hden (by simp [hd1])
      · have hn : HasDerivAt (fun t : ℝ => 2 * (t • v) 1) (2 * v 1) 0 := by
          have heq : (fun t : ℝ => 2 * (t • v) 1) = fun t => (2 * v 1) * t := by funext t; simp; ring
          rw [heq]; simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 * v 1)
        simpa [sphereS2HemispherePlus, m2Obs_dHemi0, hd1] using hn.fun_div hden (by simp [hd1])
      · have hn : HasDerivAt (fun t : ℝ => 1 - (t • v) 0 ^ 2 - (t • v) 1 ^ 2) 0 0 := by
          have heq : (fun t : ℝ => 1 - (t • v) 0 ^ 2 - (t • v) 1 ^ 2) =
              fun t => 1 - (v 0 ^ 2 + v 1 ^ 2) * (t * t) := by funext t; simp; ring
          rw [heq]
          simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hsq.const_mul (v 0 ^ 2 + v 1 ^ 2))
        simpa [sphereS2HemispherePlus, m2Obs_dHemi0, hd1] using hn.fun_div hden (by simp [hd1])
    ext i
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hline).unique (hcomp_i i)
  rw [← hfd_eq]; exact hdiff.hasFDerivAt

private lemma m2Obs_det_euc2 (L : Euc 2 →L[ℝ] Euc 2) :
    LinearMap.det L.toLinearMap =
      L (WithLp.toLp 2 ![1, 0]) 0 * L (WithLp.toLp 2 ![0, 1]) 1 -
      L (WithLp.toLp 2 ![0, 1]) 0 * L (WithLp.toLp 2 ![1, 0]) 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
  have hb0 : b.toBasis (0 : Fin 2) = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b.toBasis (1 : Fin 2) = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hb0, hb1, b,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]

private lemma m2Obs_sign_congr_left (orient : SmoothOrientation4D M)
    {α₁ α₂ β : Euc 2 → M} {x y : Euc 2} (h : α₁ =ᶠ[𝓝 x] α₂) :
    manifoldTransverseSign4D orient α₁ β x y = manifoldTransverseSign4D orient α₂ β x y := by
  have hval : α₁ x = α₂ x := h.eq_of_nhds
  unfold manifoldTransverseSign4D transverseSign
  dsimp only
  rw [hval]
  have hfd : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₁) x = fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₂) x :=
    (h.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq
  have htd : transverseDiffMap (by omega : 2 + 2 = 4) (chartAt Euc4 (α₂ x) ∘ α₁)
      (chartAt Euc4 (α₂ x) ∘ β) x y =
      transverseDiffMap (by omega : 2 + 2 = 4) (chartAt Euc4 (α₂ x) ∘ α₂)
        (chartAt Euc4 (α₂ x) ∘ β) x y := by
    ext v; simp [transverseDiffMap, hfd]
  rw [htd]

private def m2Obs_projB : Euc 3 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => WithLp.toLp 2 ![8 * q 0, 8 * q 1]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [mul_left_comm] }

private def m2Obs_projA : Euc 3 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => WithLp.toLp 2 ![8 * q 0, 8 * q 2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [mul_left_comm] }

/-- **Exact Orientation Sign of `swarmV5SphereCoreAt` on Cap B**:
for `p = symCapBPoint u signPos` (`‖u‖ < 1`), `p ≠ northPoleS2` gives `(if signPos then -1 else 1)`,
whereas at `p = northPoleS2` (`u = 0, signPos = true`), `sphereReflectTo northPoleS2 = id` flips
the sign from **`-1`** to **`+1`**! -/
theorem swarmV5FinalM2_symCapB_reflect_sign_eq
    (orient : SmoothOrientation4D M)
    {K' : Set M} {C : SmoothChart4D M K'} {b_A b_B : FramedDiskBoundary M K'}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (u : ClosedD2) (hu_lt : ‖(u : Euc 2)‖ < 1) (signPos : Bool)
    (β : Euc 2 → M) (y : Euc 2) :
    let p : SphereS2 := symCapBPoint u signPos
    let w : ClosedD2 := symSheetOffset hε0 hηM hεM signPos
    manifoldTransverseSign4D orient (swarmV5SphereCoreAt S.sphere p) β 0 y =
      (if p.1 = northPoleS2.1 then (1 : ℤ) else if signPos then -1 else 1) *
        manifoldTransverseSign4D orient (fun x => M_B.extMap (euc2ProdToEuc4 (x, w.1))) β u.1 y := by
  dsimp only
  set p : SphereS2 := symCapBPoint u signPos
  set w : ClosedD2 := symSheetOffset hε0 hηM hεM signPos
  let h : Euc 2 → Euc 2 := fun v => m2Obs_projB (m2Obs_reflectCLM p (sphereS2HemispherePlus v))
  have hs0 : sphereS2HemispherePlus 0 = northPoleS2.1 := by
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
  have hh0 : h 0 = u.1 := by
    change m2Obs_projB (m2Obs_reflectCLM p (sphereS2HemispherePlus 0)) = u.1
    rw [hs0, m2Obs_reflectCLM_apply, sphereReflectTo_northPole]
    ext i; fin_cases i <;> simp [m2Obs_projB, p, symCapBPoint] <;> ring
  have hp_rad : symRadSqB p.1 < 1 / 64 := by
    rw [swarmV5FinalM2_symCapB_radSq]; nlinarith [norm_nonneg u.1]
  have hp_z : 0 < (if signPos then (1 : ℝ) else -1) * p.1 2 := by
    have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 < 1 := by
      have h1 : ‖u.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg u.1]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
    have hsq := Real.sqrt_pos.mpr (show 0 < 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 by nlinarith)
    cases signPos <;> simp [p, symCapBPoint] <;> linarith
  let ψ : Euc 2 → SphereS2 := fun v =>
    ⟨sphereReflectTo p (sphereS2HemispherePlus v),
      sphereReflectTo_mem_sphere p (sphereS2HemispherePlus_mem_sphere v)⟩
  have hψ_cont : Continuous ψ := Continuous.subtype_mk
    ((continuous_sphereReflectTo p).comp contDiff_sphereS2HemispherePlus.continuous) _
  have hψ0 : ψ 0 = p := Subtype.ext (by simp [ψ, hs0, sphereReflectTo_northPole])
  have hev : swarmV5SphereCoreAt S.sphere p =ᶠ[𝓝 (0 : Euc 2)]
      (fun x => M_B.extMap (euc2ProdToEuc4 (x, w.1))) ∘ h := by
    have hopen : IsOpen {v : Euc 2 | symRadSqB (ψ v).1 < 1 / 64 ∧
        0 < (if signPos then (1 : ℝ) else -1) * (ψ v).1 2} :=
      (isOpen_lt (contDiff_symRadSqB.continuous.comp (continuous_subtype_val.comp hψ_cont))
        continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (continuous_subtype_val.comp hψ_cont))))
    have hmem0 : (0 : Euc 2) ∈ {v : Euc 2 | symRadSqB (ψ v).1 < 1 / 64 ∧
        0 < (if signPos then (1 : ℝ) else -1) * (ψ v).1 2} := by
      show symRadSqB (ψ 0).1 < 1 / 64 ∧ 0 < (if signPos then (1 : ℝ) else -1) * (ψ 0).1 2
      rw [hψ0]; exact ⟨hp_rad, hp_z⟩
    filter_upwards [hopen.mem_nhds hmem0] with v hv
    obtain ⟨hz, hax, _⟩ := sphereS2_of_symRadSqB_le (hv.1.le.trans (by norm_num))
    have hsgn : symSignSmooth ((ψ v).1 2) = if signPos then 1 else -1 := by
      rw [symSignSmooth_eq_symSign (by linarith)]
      have hv2 := hv.2
      cases signPos
      · simp only [Bool.false_eq_true, ↓reduceIte] at hv2 ⊢; exact symSign_neg (by linarith)
      · simp only [↓reduceIte] at hv2 ⊢; exact symSign_pos (by linarith)
    have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
    change S.sphere.extMap ((ψ v).1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) = _
    rw [S.sphere.extMap_eq (ψ v) ⟨0, mem_closedBall_self zero_le_one⟩, S.capB_agree _ _ hv.1.le]
    congr 1; unfold symCapArgB; rw [hax, hcl0, hsgn]
    ext i; fin_cases i <;>
      simp [h, m2Obs_projB, m2Obs_reflectCLM_apply, ψ, euc2ProdToEuc4, w, symSheetOffset]
  have hh_fd : HasFDerivAt h ((m2Obs_projB.comp (m2Obs_reflectCLM p)).comp m2Obs_dHemi0) 0 :=
    (m2Obs_projB.comp (m2Obs_reflectCLM p)).hasFDerivAt.comp 0 m2Obs_hasFDerivAt_hemiPlus_zero
  have hdet_eq : LinearMap.det (fderiv ℝ h 0).toLinearMap =
      if p.1 = northPoleS2.1 then 256 else -256 * p.1 2 := by
    rw [hh_fd.fderiv, m2Obs_det_euc2]
    have hd0 : m2Obs_dHemi0 (WithLp.toLp 2 ![1, 0]) = WithLp.toLp 2 ![2, 0, 0] := by
      ext i; fin_cases i <;> simp [m2Obs_dHemi0]
    have hd1 : m2Obs_dHemi0 (WithLp.toLp 2 ![0, 1]) = WithLp.toLp 2 ![0, 2, 0] := by
      ext i; fin_cases i <;> simp [m2Obs_dHemi0]
    change m2Obs_projB (m2Obs_reflectCLM p (m2Obs_dHemi0 (WithLp.toLp 2 ![1, 0]))) 0 *
        m2Obs_projB (m2Obs_reflectCLM p (m2Obs_dHemi0 (WithLp.toLp 2 ![0, 1]))) 1 -
      m2Obs_projB (m2Obs_reflectCLM p (m2Obs_dHemi0 (WithLp.toLp 2 ![0, 1]))) 0 *
        m2Obs_projB (m2Obs_reflectCLM p (m2Obs_dHemi0 (WithLp.toLp 2 ![1, 0]))) 1 = _
    rw [hd0, hd1, m2Obs_reflectCLM_apply, m2Obs_reflectCLM_apply]
    split_ifs with hnp
    · simp [sphereReflectTo, hnp, m2Obs_projB]; norm_num
    · have hp_sq := sphereS2_coord_sq_sum p
      have hc_lt : p.1 2 < 1 := by
        by_contra hge; push Not at hge
        have hc1 : p.1 2 = 1 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
        have ha0 : p.1 0 = 0 := by nlinarith [sq_nonneg (p.1 1)]
        have hb0 : p.1 1 = 0 := by nlinarith
        exact hnp (by ext i; fin_cases i <;> simp [northPoleS2, ha0, hb0, hc1])
      have h1c : 1 - p.1 2 ≠ 0 := by linarith
      set ww : Euc 3 := p.1 - northPoleS2.1
      have hww : ‖ww‖ ^ 2 = 2 * (1 - p.1 2) := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [ww, PiLp.sub_apply, northPoleS2, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
      have hi0 : inner ℝ (WithLp.toLp 2 ![2, 0, 0] : Euc 3) ww = 2 * p.1 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp [ww, northPoleS2]; ring
      have hi1 : inner ℝ (WithLp.toLp 2 ![0, 2, 0] : Euc 3) ww = 2 * p.1 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp [ww, northPoleS2]; ring
      simp only [sphereReflectTo, hnp, ↓reduceIte, show p.1 - northPoleS2.1 = ww from rfl,
        hi0, hi1, hww, m2Obs_projB, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hw0 : ww 0 = p.1 0 := by simp [ww, northPoleS2]
      have hw1 : ww 1 = p.1 1 := by simp [ww, northPoleS2]
      rw [hw0, hw1]; field_simp [h1c]; nlinarith
  have hdet_ne : LinearMap.det (fderiv ℝ h 0).toLinearMap ≠ 0 := by
    rw [hdet_eq]; split_ifs
    · norm_num
    · cases signPos <;> simp at hp_z <;> linarith
  have hα_diff : DifferentiableAt ℝ
      (chartAt Euc4 (M_B.extMap (euc2ProdToEuc4 (h 0, w.1))) ∘
        fun x => M_B.extMap (euc2ProdToEuc4 (x, w.1))) (h 0) := by
    have hsm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun x => M_B.extMap (euc2ProdToEuc4 (x, w.1))) :=
      M_B.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (h 0) hsm.contMDiffAt)).differentiableAt (by simp)
  rw [m2Obs_sign_congr_left orient hev,
    manifoldTransverseSign4D_comp_diffeo_left orient hα_diff hh_fd.differentiableAt hdet_ne, hh0, hdet_eq]
  congr 1; by_cases hnp : p.1 = northPoleS2.1
  · simp [hnp]
  · simp only [hnp, ↓reduceIte]
    cases signPos
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp_z ⊢
      exact ite_eq_left_iff.mpr fun h => (h (by linarith)).elim
    · simp only [↓reduceIte] at hp_z ⊢
      exact ite_eq_right_iff.mpr fun h => (by linarith : False).elim

/-- **Exact Orientation Sign of `swarmV5SphereCoreAt` on Cap A**:
constant `(if signPos then 1 else -1)` for all `u ∈ OpenD2` (Cap A never contains `northPoleS2`). -/
theorem swarmV5FinalM2_symCapA_reflect_sign_eq
    (orient : SmoothOrientation4D M)
    {K' : Set M} {C : SmoothChart4D M K'} {b_A b_B : FramedDiskBoundary M K'}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (u : ClosedD2) (hu_lt : ‖(u : Euc 2)‖ < 1) (signPos : Bool)
    (β : Euc 2 → M) (y : Euc 2) :
    let p : SphereS2 := symCapAPoint u signPos
    let w : ClosedD2 := symSheetOffset hε0 hηM hεM signPos
    manifoldTransverseSign4D orient (swarmV5SphereCoreAt S.sphere p) β 0 y =
      (if signPos then (1 : ℤ) else -1) *
        manifoldTransverseSign4D orient (fun x => M_A.extMap (euc2ProdToEuc4 (x, w.1))) β u.1 y := by
  dsimp only
  set p : SphereS2 := symCapAPoint u signPos
  set w : ClosedD2 := symSheetOffset hε0 hηM hεM signPos
  let h : Euc 2 → Euc 2 := fun v => m2Obs_projA (m2Obs_reflectCLM p (sphereS2HemispherePlus v))
  have hs0 : sphereS2HemispherePlus 0 = northPoleS2.1 := by
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
  have hh0 : h 0 = u.1 := by
    change m2Obs_projA (m2Obs_reflectCLM p (sphereS2HemispherePlus 0)) = u.1
    rw [hs0, m2Obs_reflectCLM_apply, sphereReflectTo_northPole]
    ext i; fin_cases i <;> simp [m2Obs_projA, p, symCapAPoint] <;> ring
  have hp_rad : symRadSqA p.1 < 1 / 64 := by
    rw [swarmV5FinalM2_symCapA_radSq]; nlinarith [norm_nonneg u.1]
  have hp_y : 0 < (if signPos then (1 : ℝ) else -1) * p.1 1 := by
    have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 < 1 := by
      have h1 : ‖u.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg u.1]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
    have hsq := Real.sqrt_pos.mpr (show 0 < 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 by nlinarith)
    cases signPos <;> simp [p, symCapAPoint] <;> linarith
  have hnp : p.1 ≠ northPoleS2.1 := fun heq => by
    have hy0 : p.1 1 = 0 := by rw [heq]; simp [northPoleS2]
    rw [hy0, mul_zero] at hp_y; linarith
  let ψ : Euc 2 → SphereS2 := fun v =>
    ⟨sphereReflectTo p (sphereS2HemispherePlus v),
      sphereReflectTo_mem_sphere p (sphereS2HemispherePlus_mem_sphere v)⟩
  have hψ_cont : Continuous ψ := Continuous.subtype_mk
    ((continuous_sphereReflectTo p).comp contDiff_sphereS2HemispherePlus.continuous) _
  have hψ0 : ψ 0 = p := Subtype.ext (by simp [ψ, hs0, sphereReflectTo_northPole])
  have hev : swarmV5SphereCoreAt S.sphere p =ᶠ[𝓝 (0 : Euc 2)]
      (fun x => M_A.extMap (euc2ProdToEuc4 (x, w.1))) ∘ h := by
    have hopen : IsOpen {v : Euc 2 | symRadSqA (ψ v).1 < 1 / 64 ∧
        0 < (if signPos then (1 : ℝ) else -1) * (ψ v).1 1} :=
      (isOpen_lt (contDiff_symRadSqA.continuous.comp (continuous_subtype_val.comp hψ_cont))
        continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp (continuous_subtype_val.comp hψ_cont))))
    have hmem0 : (0 : Euc 2) ∈ {v : Euc 2 | symRadSqA (ψ v).1 < 1 / 64 ∧
        0 < (if signPos then (1 : ℝ) else -1) * (ψ v).1 1} := by
      show symRadSqA (ψ 0).1 < 1 / 64 ∧ 0 < (if signPos then (1 : ℝ) else -1) * (ψ 0).1 1
      rw [hψ0]; exact ⟨hp_rad, hp_y⟩
    filter_upwards [hopen.mem_nhds hmem0] with v hv
    obtain ⟨hy, hax, _⟩ := sphereS2_of_symRadSqA_le (hv.1.le.trans (by norm_num))
    have hsgn : symSignSmooth ((ψ v).1 1) = if signPos then 1 else -1 := by
      rw [symSignSmooth_eq_symSign (by linarith)]
      have hv1 := hv.2
      cases signPos
      · simp only [Bool.false_eq_true, ↓reduceIte] at hv1 ⊢; exact symSign_neg (by linarith)
      · simp only [↓reduceIte] at hv1 ⊢; exact symSign_pos (by linarith)
    have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
    change S.sphere.extMap ((ψ v).1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) = _
    rw [S.sphere.extMap_eq (ψ v) ⟨0, mem_closedBall_self zero_le_one⟩, S.capA_agree _ _ hv.1.le]
    congr 1; unfold symCapArgA; rw [hax, hcl0, hsgn]
    ext i; fin_cases i <;>
      simp [h, m2Obs_projA, m2Obs_reflectCLM_apply, ψ, euc2ProdToEuc4, w, symSheetOffset]
  have hh_fd : HasFDerivAt h ((m2Obs_projA.comp (m2Obs_reflectCLM p)).comp m2Obs_dHemi0) 0 :=
    (m2Obs_projA.comp (m2Obs_reflectCLM p)).hasFDerivAt.comp 0 m2Obs_hasFDerivAt_hemiPlus_zero
  have hdet_eq : LinearMap.det (fderiv ℝ h 0).toLinearMap = 256 * p.1 1 := by
    rw [hh_fd.fderiv, m2Obs_det_euc2]
    have hd0 : m2Obs_dHemi0 (WithLp.toLp 2 ![1, 0]) = WithLp.toLp 2 ![2, 0, 0] := by
      ext i; fin_cases i <;> simp [m2Obs_dHemi0]
    have hd1 : m2Obs_dHemi0 (WithLp.toLp 2 ![0, 1]) = WithLp.toLp 2 ![0, 2, 0] := by
      ext i; fin_cases i <;> simp [m2Obs_dHemi0]
    change m2Obs_projA (m2Obs_reflectCLM p (m2Obs_dHemi0 (WithLp.toLp 2 ![1, 0]))) 0 *
        m2Obs_projA (m2Obs_reflectCLM p (m2Obs_dHemi0 (WithLp.toLp 2 ![0, 1]))) 1 -
      m2Obs_projA (m2Obs_reflectCLM p (m2Obs_dHemi0 (WithLp.toLp 2 ![0, 1]))) 0 *
        m2Obs_projA (m2Obs_reflectCLM p (m2Obs_dHemi0 (WithLp.toLp 2 ![1, 0]))) 1 = _
    rw [hd0, hd1, m2Obs_reflectCLM_apply, m2Obs_reflectCLM_apply]
    have hp_sq := sphereS2_coord_sq_sum p
    have hc_lt : p.1 2 < 1 := by
      by_contra hge; push Not at hge
      have hc1 : p.1 2 = 1 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
      have ha0 : p.1 0 = 0 := by nlinarith [sq_nonneg (p.1 1)]
      have hb0 : p.1 1 = 0 := by nlinarith
      exact hnp (by ext i; fin_cases i <;> simp [northPoleS2, ha0, hb0, hc1])
    have h1c : 1 - p.1 2 ≠ 0 := by linarith
    set ww : Euc 3 := p.1 - northPoleS2.1
    have hww : ‖ww‖ ^ 2 = 2 * (1 - p.1 2) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [ww, PiLp.sub_apply, northPoleS2, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    have hi0 : inner ℝ (WithLp.toLp 2 ![2, 0, 0] : Euc 3) ww = 2 * p.1 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [ww, northPoleS2]; ring
    have hi1 : inner ℝ (WithLp.toLp 2 ![0, 2, 0] : Euc 3) ww = 2 * p.1 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [ww, northPoleS2]; ring
    simp only [sphereReflectTo, hnp, ↓reduceIte, show p.1 - northPoleS2.1 = ww from rfl,
      hi0, hi1, hww, m2Obs_projA, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hw0 : ww 0 = p.1 0 := by simp [ww, northPoleS2]
    have hw2 : ww 2 = p.1 2 - 1 := by simp [ww, northPoleS2]
    rw [hw0, hw2]; field_simp [h1c]; nlinarith
  have hdet_ne : LinearMap.det (fderiv ℝ h 0).toLinearMap ≠ 0 := by
    rw [hdet_eq]; cases signPos <;> simp at hp_y <;> linarith
  have hα_diff : DifferentiableAt ℝ
      (chartAt Euc4 (M_A.extMap (euc2ProdToEuc4 (h 0, w.1))) ∘
        fun x => M_A.extMap (euc2ProdToEuc4 (x, w.1))) (h 0) := by
    have hsm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun x => M_A.extMap (euc2ProdToEuc4 (x, w.1))) :=
      M_A.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (h 0) hsm.contMDiffAt)).differentiableAt (by simp)
  rw [m2Obs_sign_congr_left orient hev,
    manifoldTransverseSign4D_comp_diffeo_left orient hα_diff hh_fd.differentiableAt hdet_ne, hh0, hdet_eq]
  congr 1; cases signPos
  · simp only [Bool.false_eq_true, ↓reduceIte] at hp_y ⊢; exact if_neg (by linarith)
  · simp only [↓reduceIte] at hp_y ⊢; exact if_pos (by linarith)

lemma swarmV5FinalM2_manifoldSign_pm_one (orient : SmoothOrientation4D M)
    {α β : Euc 2 → M} {x y : Euc 2}
    (hne : manifoldTransverseSign4D orient α β x y ≠ 0) :
    manifoldTransverseSign4D orient α β x y = 1 ∨ manifoldTransverseSign4D orient α β x y = -1 := by
  unfold manifoldTransverseSign4D transverseSign at hne ⊢
  dsimp only at hne ⊢
  have hc := orient.chartSign_eq_pm_one (chartAt Euc4 (α x))
    (IsManifold.chart_mem_maximalAtlas (α x)) (α x) (mem_chart_source Euc4 (α x))
  rcases hc with h1 | h1 <;> rw [h1] at hne ⊢ <;> split_ifs at hne ⊢ <;> omega

private lemma m2Obs_sum_eq_zero_of_sign_rev_invol {α : Type*} [Fintype α]
    (s : α → ℤ) (hs : ∀ p, s p = 1 ∨ s p = -1)
    (inv : α → α) (hinv : Function.Involutive inv)
    (hrev : ∀ p, decide (0 < s (inv p)) = !(decide (0 < s p))) :
    ∑ p : α, s p = 0 := by
  have hneg : ∀ p, s (inv p) = -s p := fun p => by
    have hr := hrev p
    rcases hs p with hp | hp <;> rcases hs (inv p) with hq | hq <;> simp [hp, hq] at hr ⊢
  have hsum : ∑ p : α, s (inv p) = ∑ p : α, s p :=
    Equiv.sum_comp (Equiv.mk inv inv hinv hinv) s
  have hsum_neg : ∑ p : α, s (inv p) = -(∑ p : α, s p) := by
    simp_rw [hneg, Finset.sum_neg_distrib]
  linarith

/-- Sheet hit set on `{u : ClosedD2 | ‖u‖² ≤ 1 / 2}` for a constant normal offset `w`. -/
def swarmV5FinalM2SheetHits {K' : Set M} {b_M : FramedDiskBoundary M K'}
    (M_cap : CInfFramedDisc b_M) (w : ClosedD2) (g : C(ClosedD2, M)) :
    Set (ClosedD2 × ClosedD2) :=
  {p | ‖(p.1 : Euc 2)‖ ^ 2 ≤ 1 / 2 ∧
    M_cap.extMap (euc2ProdToEuc4 (p.1.1, w.1)) = g p.2}

/-- **Formal Obstruction Theorem (`swarmV5FinalM2_northPole_sign_obstruction`)**:
Proves `IsEmpty (SwarmV5FinalM2 fb pre)` whenever some `(k, l, b)` has, for every admissible
`ε ∈ (0, min (1/64) (pre.ηM_sym k / 2)]`:
1. All 4 parallel cap sheets `(±MA_par k, ±MB_par k)` at normal offset `(0, ±ε / ηM_sym k)` have
   finite hit sets with `g := swarmV5FinalUCore fb l b` on `{‖u‖² ≤ 1/2}`, each with **zero**
   algebraic intersection sum (matching `pre.U_M_par_pair_fill`);
2. The single north-pole fiber hits `{x : ClosedD2 | (pre.MB_par k).extMap (0, (0, +ε / ηM_sym k)) = g x}`
   have **nonzero** algebraic intersection sum (e.g. a unique hit or odd multiplicity).

Because `swarmV5SphereCoreAt` uses `sphereReflectTo`, which flips orientation solely at the
isolated point `northPoleS2 = symCapBPoint 0 true`, the total `swarmV5SphereCoreAt` sign sum is
`2 * ∑_{u=0} sign ≠ 0`, directly contradicting `SwarmV5FinalM2.sym_pair_fill_U`! -/
theorem swarmV5FinalM2_northPole_sign_obstruction
    [SecondCountableTopology M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (k l : fb.B.S3.S.κ) (b : Bool)
    (hObs : ∀ (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 64) (hεM : ε ≤ pre.ηM_sym k / 2),
      let g : C(ClosedD2, M) := swarmV5FinalUCore fb l b
      let gMap : Euc 2 → M :=
        if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)
      let wOf : Bool → ClosedD2 := symSheetOffset hε0 (pre.hηM_pos k) hεM
      let sgnA (sp : Bool) (p : ClosedD2 × ClosedD2) : ℤ :=
        manifoldTransverseSign4D P.orient
          (fun x => (pre.MA_par k).extMap (euc2ProdToEuc4 (x, (wOf sp).1))) gMap p.1.1 p.2.1
      let sgnB (sp : Bool) (p : ClosedD2 × ClosedD2) : ℤ :=
        manifoldTransverseSign4D P.orient
          (fun x => (pre.MB_par k).extMap (euc2ProdToEuc4 (x, (wOf sp).1))) gMap p.1.1 p.2.1
      (∀ sp : Bool, ∃ hfin : (swarmV5FinalM2SheetHits (pre.MA_par k) (wOf sp) g).Finite,
        ∑ p ∈ hfin.toFinset, sgnA sp p = 0) ∧
      (∀ sp : Bool, ∃ hfin : (swarmV5FinalM2SheetHits (pre.MB_par k) (wOf sp) g).Finite,
        ∑ p ∈ hfin.toFinset, sgnB sp p = 0) ∧
      (∃ hfin0 : {x : ClosedD2 | (pre.MB_par k).extMap (euc2ProdToEuc4 (0, (wOf true).1)) = g x}.Finite,
        ∑ x ∈ hfin0.toFinset, sgnB true (⟨0, mem_closedBall_self zero_le_one⟩, x) ≠ 0)) :
    IsEmpty (SwarmV5FinalM2 fb pre) := by
  classical
  refine ⟨fun m2 => ?_⟩
  let ε := m2.ε_sym k
  have hε0 : 0 < ε := m2.hε_pos k
  have hε1 : ε ≤ 1 / 64 := m2.hε_le k
  have hεM : ε ≤ pre.ηM_sym k / 2 := m2.hε_le_ηM k
  obtain ⟨aux⟩ := pre.build_sym m2.ε_sym m2.hε_pos m2.hε_le
  have hcore_eq : (m2.sym k).sphere.core = (aux.sph k).sphere.core :=
    swarmV5FinalM2_sym_core_eq_of_eps (m2.sym k) (aux.sph k)
  let g : C(ClosedD2, M) := swarmV5FinalUCore fb l b
  let gMap : Euc 2 → M :=
    if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)
  let wOf : Bool → ClosedD2 := symSheetOffset hε0 (pre.hηM_pos k) hεM
  let sgnA (sp : Bool) (p : ClosedD2 × ClosedD2) : ℤ :=
    manifoldTransverseSign4D P.orient
      (fun x => (pre.MA_par k).extMap (euc2ProdToEuc4 (x, (wOf sp).1))) gMap p.1.1 p.2.1
  let sgnB (sp : Bool) (p : ClosedD2 × ClosedD2) : ℤ :=
    manifoldTransverseSign4D P.orient
      (fun x => (pre.MB_par k).extMap (euc2ProdToEuc4 (x, (wOf sp).1))) gMap p.1.1 p.2.1
  obtain ⟨hA_all, hB_all, hfin0, hsum0_ne⟩ := hObs ε hε0 hε1 hεM
  obtain ⟨hfinAT, hsumAT⟩ := hA_all true
  obtain ⟨hfinAF, hsumAF⟩ := hA_all false
  obtain ⟨hfinBT, hsumBT⟩ := hB_all true
  obtain ⟨hfinBF, hsumBF⟩ := hB_all false
  let X : Set (SphereS2 × ClosedD2) := {p | (m2.sym k).sphere.core p.1 = g p.2}
  let eAT : ClosedD2 × ClosedD2 → SphereS2 × ClosedD2 := fun p => (symCapAPoint p.1 true, p.2)
  let eAF : ClosedD2 × ClosedD2 → SphereS2 × ClosedD2 := fun p => (symCapAPoint p.1 false, p.2)
  let eBT : ClosedD2 × ClosedD2 → SphereS2 × ClosedD2 := fun p => (symCapBPoint p.1 true, p.2)
  let eBF : ClosedD2 × ClosedD2 → SphereS2 × ClosedD2 := fun p => (symCapBPoint p.1 false, p.2)
  have heA_inj : ∀ sp : Bool, Function.Injective (fun p : ClosedD2 × ClosedD2 => (symCapAPoint p.1 sp, p.2)) := by
    intro sp p₁ p₂ heq
    have hq := congrArg (fun r : SphereS2 × ClosedD2 => r.1) heq
    have h0 := congrArg (fun q : SphereS2 => q.1 0) hq
    have h2 := congrArg (fun q : SphereS2 => q.1 2) hq
    simp [symCapAPoint] at h0 h2
    exact Prod.ext (Subtype.ext (by ext i; fin_cases i <;> [exact h0; exact h2]))
      (congrArg (fun r : SphereS2 × ClosedD2 => r.2) heq)
  have heB_inj : ∀ sp : Bool, Function.Injective (fun p : ClosedD2 × ClosedD2 => (symCapBPoint p.1 sp, p.2)) := by
    intro sp p₁ p₂ heq
    have hq := congrArg (fun r : SphereS2 × ClosedD2 => r.1) heq
    have h0 := congrArg (fun q : SphereS2 => q.1 0) hq
    have h1 := congrArg (fun q : SphereS2 => q.1 1) hq
    simp [symCapBPoint] at h0 h1
    exact Prod.ext (Subtype.ext (by ext i; fin_cases i <;> [exact h0; exact h1]))
      (congrArg (fun r : SphereS2 × ClosedD2 => r.2) heq)
  let sAT := hfinAT.toFinset.image eAT
  let sAF := hfinAF.toFinset.image eAF
  let sBT := hfinBT.toFinset.image eBT
  let sBF := hfinBF.toFinset.image eBF
  let sAll : Finset (SphereS2 × ClosedD2) := sAT ∪ sAF ∪ sBT ∪ sBF
  have hX_eq : ∀ p : SphereS2 × ClosedD2, p ∈ sAll ↔ p ∈ X := fun p => by
    constructor
    · intro hp
      simp only [sAll, sAT, sAF, sBT, sBF, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset] at hp
      rcases hp with (((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
      · show (m2.sym k).sphere.core (symCapAPoint q.1 true) = g q.2
        rw [swarmV5FinalM2_symCapA_core_eq hε0 (pre.hηM_pos k) hεM]; exact hq.2
      · show (m2.sym k).sphere.core (symCapAPoint q.1 false) = g q.2
        rw [swarmV5FinalM2_symCapA_core_eq hε0 (pre.hηM_pos k) hεM]; exact hq.2
      · show (m2.sym k).sphere.core (symCapBPoint q.1 true) = g q.2
        rw [swarmV5FinalM2_symCapB_core_eq hε0 (pre.hηM_pos k) hεM]; exact hq.2
      · show (m2.sym k).sphere.core (symCapBPoint q.1 false) = g q.2
        rw [swarmV5FinalM2_symCapB_core_eq hε0 (pre.hηM_pos k) hεM]; exact hq.2
    · intro hp
      by_cases hB : symRadSqB p.1.1 ≤ 1 / 128
      · obtain ⟨u, sp, hu_sq, hq_eq⟩ := swarmV5FinalM2_symCapB_decomp (hB.trans (by norm_num))
        have hhit : (u, p.2) ∈ swarmV5FinalM2SheetHits (pre.MB_par k) (wOf sp) g := ⟨by linarith, by
          rw [← swarmV5FinalM2_symCapB_core_eq hε0 (pre.hηM_pos k) hεM (m2.sym k) u sp, ← hq_eq]; exact hp⟩
        simp only [sAll, sAT, sAF, sBT, sBF, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset]
        cases sp
        · exact Or.inr ⟨(u, p.2), hhit, Prod.ext hq_eq.symm rfl⟩
        · exact Or.inl (Or.inr ⟨(u, p.2), hhit, Prod.ext hq_eq.symm rfl⟩)
      · push Not at hB
        by_cases hA : symRadSqA p.1.1 ≤ 1 / 128
        · obtain ⟨u, sp, hu_sq, hq_eq⟩ := swarmV5FinalM2_symCapA_decomp (hA.trans (by norm_num))
          have hhit : (u, p.2) ∈ swarmV5FinalM2SheetHits (pre.MA_par k) (wOf sp) g := ⟨by linarith, by
            rw [← swarmV5FinalM2_symCapA_core_eq hε0 (pre.hηM_pos k) hεM (m2.sym k) u sp, ← hq_eq]; exact hp⟩
          simp only [sAll, sAT, sAF, sBT, sBF, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset]
          cases sp
          · exact Or.inl (Or.inl (Or.inr ⟨(u, p.2), hhit, Prod.ext hq_eq.symm rfl⟩))
          · exact Or.inl (Or.inl (Or.inl ⟨(u, p.2), hhit, Prod.ext hq_eq.symm rfl⟩))
        · push Not at hA
          exfalso
          have hmemU : (aux.sph k).sphere.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) ∈
              Set.range (if b then (fb.U.meridianB_tubed l).framing else (fb.U.meridianA_tubed l).framing) := by
            refine ⟨(p.2, ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
            have h1 : (aux.sph k).sphere.core p.1 = g p.2 := by rw [← hcore_eq]; exact hp
            cases b <;> exact h1.symm
          exact aux.model_disj_U k l b p.1 ⟨0, mem_closedBall_self zero_le_one⟩ hB hA hmemU
  have hsq_pos : ∀ u : ClosedD2, 0 < Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) := fun u => by
    have h1 : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u.1, mem_closedBall_zero_iff.mp u.2]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
    exact Real.sqrt_pos.mpr (by nlinarith)
  have hd_AT_AF : Disjoint sAT sAF := by
    rw [Finset.disjoint_left]; intro p h1 h2
    obtain ⟨q1, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨q2, _, he⟩ := Finset.mem_image.mp h2
    have hy := congrArg (fun r : SphereS2 × ClosedD2 => r.1.1 1) he
    simp [eAT, eAF, symCapAPoint] at hy; linarith [hsq_pos q1.1, hsq_pos q2.1]
  have hd_BT_BF : Disjoint sBT sBF := by
    rw [Finset.disjoint_left]; intro p h1 h2
    obtain ⟨q1, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨q2, _, he⟩ := Finset.mem_image.mp h2
    have hz := congrArg (fun r : SphereS2 × ClosedD2 => r.1.1 2) he
    simp [eBT, eBF, symCapBPoint] at hz; linarith [hsq_pos q1.1, hsq_pos q2.1]
  have hd_A_B : ∀ sp1 sp2 (u1 u2 : ClosedD2), symCapAPoint u1 sp1 ≠ symCapBPoint u2 sp2 := by
    intro sp1 sp2 u1 u2 he
    have hA : symRadSqA (symCapAPoint u1 sp1).1 ≤ 1 / 32 := by
      rw [swarmV5FinalM2_symCapA_radSq]; nlinarith [norm_nonneg u1.1, mem_closedBall_zero_iff.mp u1.2]
    have hB : symRadSqB (symCapBPoint u2 sp2).1 ≤ 1 / 32 := by
      rw [swarmV5FinalM2_symCapB_radSq]; nlinarith [norm_nonneg u2.1, mem_closedBall_zero_iff.mp u2.2]
    rw [he] at hA; exact symRadSq_disjoint _ hB hA
  have hd_ATAF_BT : Disjoint (sAT ∪ sAF) sBT := by
    rw [Finset.disjoint_left]; intro p h1 h2
    obtain ⟨q2, _, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with h1 | h1 <;>
      · obtain ⟨q1, _, he⟩ := Finset.mem_image.mp h1
        exact hd_A_B _ true q1.1 q2.1 (congrArg Prod.fst he)
  have hd_ATAFBT_BF : Disjoint (sAT ∪ sAF ∪ sBT) sBF := by
    rw [Finset.disjoint_left]; intro p h1 h2
    obtain ⟨q2, _, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rcases Finset.mem_union.mp h1 with h1 | h1 <;>
        · obtain ⟨q1, _, he⟩ := Finset.mem_image.mp h1
          exact hd_A_B _ false q1.1 q2.1 (congrArg Prod.fst he)
    · exact Finset.disjoint_left.mp hd_BT_BF h1 h2
  let sRefl : SphereS2 × ClosedD2 → ℤ := fun p =>
    manifoldTransverseSign4D P.orient (swarmV5SphereCoreAt (m2.sym k).sphere p.1) gMap 0 p.2.1
  have hX_fin : X.Finite := sAll.finite_toSet.subset fun p hp => (hX_eq p).mpr hp
  let _ : Fintype X := hX_fin.fintype
  have hs_pm : ∀ p : X, sRefl p.1 = 1 ∨ sRefl p.1 = -1 := fun p => by
    refine swarmV5FinalM2_manifoldSign_pm_one P.orient ?_
    refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient ?_).mpr
      (m2.sym_transverse_U_caps k l b p.1.1 p.1.2)
    have hs0 : sphereS2HemispherePlus 0 = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    have hL : swarmV5SphereCoreAt (m2.sym k).sphere p.1.1 0 = (m2.sym k).sphere.core p.1.1 := by
      unfold swarmV5SphereCoreAt; rw [hs0, sphereReflectTo_northPole]
      exact (m2.sym k).sphere.extMap_eq p.1.1 ⟨0, mem_closedBall_self zero_le_one⟩
    have hR : gMap p.1.2.1 = g p.1.2 := by cases b <;> exact discCoreMap4D_eq_core _ _
    rw [hL, hR]; exact p.2
  obtain ⟨inv, hinv, _, hrev, _⟩ := m2.sym_pair_fill_U k l b
  have hsum_zero : ∑ p ∈ sAll, sRefl p = 0 := by
    have h0 : ∑ p : X, sRefl p.1 = 0 := m2Obs_sum_eq_zero_of_sign_rev_invol
      (fun p : X => sRefl p.1) hs_pm inv hinv hrev
    have heq_fs : hX_fin.toFinset = sAll := by ext p; simp [hX_eq]
    rw [← heq_fs, ← Finset.sum_coe_sort hX_fin.toFinset sRefl]
    convert h0 using 1
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun p => Set.Finite.mem_toFinset hX_fin) _ _ (fun _ => rfl)
  have hu_lt1 : ∀ {u : ClosedD2}, ‖u.1‖ ^ 2 ≤ 1 / 2 → ‖u.1‖ < 1 := fun {u} h => by
    nlinarith [norm_nonneg u.1]
  have hsum_AT : ∑ p ∈ sAT, sRefl p = 0 := by
    rw [Finset.sum_image (fun _ _ _ _ he => heA_inj true he)]
    have : ∑ p ∈ hfinAT.toFinset, sRefl (eAT p) = ∑ p ∈ hfinAT.toFinset, sgnA true p :=
      Finset.sum_congr rfl fun p hp => by
        have hp' := (Set.Finite.mem_toFinset hfinAT).mp hp
        simpa [sRefl, eAT, sgnA] using
          swarmV5FinalM2_symCapA_reflect_sign_eq P.orient hε0 (pre.hηM_pos k) hεM
            (m2.sym k) p.1 (hu_lt1 hp'.1) true gMap p.2.1
    rw [this, hsumAT]
  have hsum_AF : ∑ p ∈ sAF, sRefl p = 0 := by
    rw [Finset.sum_image (fun _ _ _ _ he => heA_inj false he)]
    have : ∑ p ∈ hfinAF.toFinset, sRefl (eAF p) = -(∑ p ∈ hfinAF.toFinset, sgnA false p) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p hp => by
        have hp' := (Set.Finite.mem_toFinset hfinAF).mp hp
        simpa [sRefl, eAF, sgnA] using
          swarmV5FinalM2_symCapA_reflect_sign_eq P.orient hε0 (pre.hηM_pos k) hεM
            (m2.sym k) p.1 (hu_lt1 hp'.1) false gMap p.2.1
    rw [this, hsumAF, neg_zero]
  have hsum_BF : ∑ p ∈ sBF, sRefl p = 0 := by
    rw [Finset.sum_image (fun _ _ _ _ he => heB_inj false he)]
    have : ∑ p ∈ hfinBF.toFinset, sRefl (eBF p) = ∑ p ∈ hfinBF.toFinset, sgnB false p :=
      Finset.sum_congr rfl fun p hp => by
        have hp' := (Set.Finite.mem_toFinset hfinBF).mp hp
        have hne_np : (symCapBPoint p.1 false).1 ≠ northPoleS2.1 := fun he => by
          have hz := congrArg (fun v : Euc 3 => v 2) he
          simp [symCapBPoint, northPoleS2] at hz; linarith [hsq_pos p.1]
        have hs := swarmV5FinalM2_symCapB_reflect_sign_eq P.orient hε0 (pre.hηM_pos k) hεM
          (m2.sym k) p.1 (hu_lt1 hp'.1) false gMap p.2.1
        simpa [sRefl, eBF, sgnB, hne_np] using hs
    rw [this, hsumBF]
  have hnp_iff : ∀ u : ClosedD2, (symCapBPoint u true).1 = northPoleS2.1 ↔ u.1 = 0 := fun u => by
    constructor
    · intro he; ext i; fin_cases i
      · have h := congrArg (fun v : Euc 3 => v 0) he; simp [symCapBPoint, northPoleS2] at h; exact h
      · have h := congrArg (fun v : Euc 3 => v 1) he; simp [symCapBPoint, northPoleS2] at h; exact h
    · intro hu; ext i; fin_cases i <;> simp [symCapBPoint, northPoleS2, hu]
  have hsum_BT : ∑ p ∈ sBT, sRefl p =
      2 * ∑ x ∈ hfin0.toFinset, sgnB true (⟨0, mem_closedBall_self zero_le_one⟩, x) := by
    rw [Finset.sum_image (fun _ _ _ _ he => heB_inj true he)]
    have hsplit : ∑ p ∈ hfinBT.toFinset, sRefl (eBT p) =
        ∑ p ∈ hfinBT.toFinset, (-sgnB true p + if p.1.1 = 0 then 2 * sgnB true p else 0) :=
      Finset.sum_congr rfl fun p hp => by
        have hp' := (Set.Finite.mem_toFinset hfinBT).mp hp
        have hs := swarmV5FinalM2_symCapB_reflect_sign_eq P.orient hε0 (pre.hηM_pos k) hεM
          (m2.sym k) p.1 (hu_lt1 hp'.1) true gMap p.2.1
        change manifoldTransverseSign4D P.orient (swarmV5SphereCoreAt (m2.sym k).sphere (symCapBPoint p.1 true))
            gMap 0 p.2.1 = _
        rw [hs]
        by_cases hu0 : p.1.1 = 0
        · have hnp : (symCapBPoint p.1 true).1 = northPoleS2.1 := (hnp_iff p.1).mpr hu0
          simp only [hnp, hu0, ↓reduceIte, sgnB, wOf]; ring
        · have hnp : (symCapBPoint p.1 true).1 ≠ northPoleS2.1 := fun h => hu0 ((hnp_iff p.1).mp h)
          simp only [hnp, hu0, ↓reduceIte, sgnB, wOf]; ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib, hsumBT, neg_zero, zero_add]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    let emb : ClosedD2 → ClosedD2 × ClosedD2 := fun x => (⟨0, mem_closedBall_self zero_le_one⟩, x)
    have hfilt : hfinBT.toFinset.filter (fun p => p.1.1 = 0) = hfin0.toFinset.image emb := by
      ext p; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_image, emb,
        swarmV5FinalM2SheetHits, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨_, heq⟩, hu0⟩
        refine ⟨p.2, ?_, Prod.ext (Subtype.ext hu0.symm) rfl⟩
        simpa [hu0] using heq
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨by norm_num, hx⟩, rfl⟩
    rw [hfilt, Finset.sum_image (fun _ _ _ _ he => congrArg Prod.snd he)]
  have htot : ∑ p ∈ sAll, sRefl p =
      ∑ p ∈ sAT, sRefl p + ∑ p ∈ sAF, sRefl p + ∑ p ∈ sBT, sRefl p + ∑ p ∈ sBF, sRefl p := by
    simp only [sAll]
    rw [Finset.sum_union hd_ATAFBT_BF, Finset.sum_union hd_ATAF_BT, Finset.sum_union hd_AT_AF]
  rw [htot, hsum_AT, hsum_AF, hsum_BT, hsum_BF] at hsum_zero; exact hsum0_ne (by linarith)

/-- Odd-multiplicity corollary of `swarmV5FinalM2_northPole_sign_obstruction`: if the north-pole
normal arc `(pre.MB_par k).extMap (0, (0, +ε / ηM_sym k))` meets `swarmV5FinalUCore fb l b`
transversely an odd number of times (in particular uniquely, `card = 1`, e.g. in a 2-hit
cancelling pair `{(0, y₁), (u₂ ≠ 0, y₂)}`), then `IsEmpty (SwarmV5FinalM2 fb pre)`. -/
theorem swarmV5FinalM2_northPole_oddHit_obstruction
    [SecondCountableTopology M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (k l : fb.B.S3.S.κ) (b : Bool)
    (hObs : ∀ (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 64) (hεM : ε ≤ pre.ηM_sym k / 2),
      let g : C(ClosedD2, M) := swarmV5FinalUCore fb l b
      let gMap : Euc 2 → M :=
        if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)
      let wOf : Bool → ClosedD2 := symSheetOffset hε0 (pre.hηM_pos k) hεM
      let sgnA (sp : Bool) (p : ClosedD2 × ClosedD2) : ℤ :=
        manifoldTransverseSign4D P.orient
          (fun x => (pre.MA_par k).extMap (euc2ProdToEuc4 (x, (wOf sp).1))) gMap p.1.1 p.2.1
      let sgnB (sp : Bool) (p : ClosedD2 × ClosedD2) : ℤ :=
        manifoldTransverseSign4D P.orient
          (fun x => (pre.MB_par k).extMap (euc2ProdToEuc4 (x, (wOf sp).1))) gMap p.1.1 p.2.1
      (∀ sp : Bool, ∃ hfin : (swarmV5FinalM2SheetHits (pre.MA_par k) (wOf sp) g).Finite,
        ∑ p ∈ hfin.toFinset, sgnA sp p = 0) ∧
      (∀ sp : Bool, ∃ hfin : (swarmV5FinalM2SheetHits (pre.MB_par k) (wOf sp) g).Finite,
        ∑ p ∈ hfin.toFinset, sgnB sp p = 0) ∧
      (∃ hfin0 : {x : ClosedD2 | (pre.MB_par k).extMap (euc2ProdToEuc4 (0, (wOf true).1)) = g x}.Finite,
        Odd hfin0.toFinset.card ∧
        ∀ x ∈ hfin0.toFinset, sgnB true (⟨0, mem_closedBall_self zero_le_one⟩, x) ≠ 0)) :
    IsEmpty (SwarmV5FinalM2 fb pre) := by
  refine swarmV5FinalM2_northPole_sign_obstruction fb pre k l b fun ε hε0 hε1 hεM => ?_
  have hA_b := hObs ε hε0 hε1 hεM; obtain ⟨hA, hB, hfin0, hodd, hnz⟩ := hA_b
  refine ⟨hA, hB, hfin0, fun hzero => ?_⟩
  have hmod : ∀ (s : Finset ClosedD2) (f : ClosedD2 → ℤ),
      (∀ x ∈ s, f x = 1 ∨ f x = -1) → (∑ x ∈ s, f x) % 2 = (s.card : ℤ) % 2 := fun s f hf => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.card_cons, Nat.cast_succ]
      have h1 := ih (fun x hx => hf x (Finset.mem_cons_of_mem hx))
      rcases hf a (Finset.mem_cons_self a s) with hfa | hfa <;> omega
  have heq := hmod hfin0.toFinset _ fun x hx => swarmV5FinalM2_manifoldSign_pm_one P.orient (hnz x hx)
  rw [hzero] at heq; obtain ⟨m, hm⟩ := hodd; omega

end CapSignsAndObstruction

#print axioms swarmV5FinalM2_symCapB_reflect_sign_eq
#print axioms swarmV5FinalM2_symCapA_reflect_sign_eq
#print axioms swarmV5FinalM2_northPole_sign_obstruction
#print axioms swarmV5FinalM2_northPole_oddHit_obstruction

end Poincare4DModern.Core
