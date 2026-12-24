import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part2A_LocalPatchTransportAndR2Audit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6A3_UnifiedFourTubing4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 13 (Part 2C0b1) — Cap Decompositions & Exact Orientation Signs

Provides `symCap{B,A}_{decomp,radSq}`, `symSphere_core_cases64`, `sign_{swap,congr_left,congr_right}`,
`symCap{B,A}_reflect_sign_eq` (`swarmV5SphereCoreAt`, incl. the `northPoleS2` jump where
`sphereReflectTo northPoleS2 = id` has `det = +1` vs Householder `det = -1` elsewhere), and
`symCap{B,A}_local_sign_eq` (globally consistent `sphereLocalCoreMap4D` incl. `u = 0`).
All results depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section CapDecompAndSigns

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Exact inverse of `symCapBPoint` on `{q : SphereS2 | symRadSqB q.1 ≤ 1 / 64}`. -/
lemma swarmW13_part2C_symCapB_decomp {q : SphereS2} (hB : symRadSqB q.1 ≤ 1 / 64) :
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
  · change q.1 2 = (if sgn then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)
    rw [hrad_eq, Real.sqrt_sq_eq_abs]
    by_cases h0 : 0 ≤ q.1 2
    · simp [sgn, h0, abs_of_nonneg h0]
    · push Not at h0; simp [sgn, not_le.mpr h0, abs_of_neg h0]

/-- Exact inverse of `symCapAPoint` on `{q : SphereS2 | symRadSqA q.1 ≤ 1 / 64}`. -/
lemma swarmW13_part2C_symCapA_decomp {q : SphereS2} (hA : symRadSqA q.1 ≤ 1 / 64) :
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
  · change q.1 1 = (if sgn then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)
    rw [hrad_eq, Real.sqrt_sq_eq_abs]
    by_cases h0 : 0 ≤ q.1 1
    · simp [sgn, h0, abs_of_nonneg h0]
    · push Not at h0; simp [sgn, not_le.mpr h0, abs_of_neg h0]
  · simp [symCapAPoint, u, uv]

lemma swarmW13_part2C_symCapB_radSq (u : ClosedD2) (signPos : Bool) :
    symRadSqB (symCapBPoint u signPos).1 = ‖(u : Euc 2)‖ ^ 2 / 64 := by
  have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 ≤ 1 := by
    have h1 : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u.1, norm_le_one_of_closedD2 u]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  have hsq_gt : 7 / 8 < Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) := by
    have h1 : (7 / 8 : ℝ) ^ 2 < (Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)]
  have hge78 : 7 / 8 ≤ |(symCapBPoint u signPos).1 2| := by
    change 7 / 8 ≤ |(if signPos then (1 : ℝ) else -1) * Real.sqrt _|
    cases signPos <;> simp [abs_of_pos (by linarith : 0 < Real.sqrt _)] <;> linarith
  have hax : symAxisB ((symCapBPoint u signPos).1 2) = 0 := by
    unfold symAxisB; rw [symB2_eq_one hge78]; ring
  rw [symRadSqB, hax, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [symCapBPoint, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

lemma swarmW13_part2C_symCapA_radSq (u : ClosedD2) (signPos : Bool) :
    symRadSqA (symCapAPoint u signPos).1 = ‖(u : Euc 2)‖ ^ 2 / 64 := by
  have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 ≤ 1 := by
    have h1 : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u.1, norm_le_one_of_closedD2 u]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  have hsq_gt : 7 / 8 < Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) := by
    have h1 : (7 / 8 : ℝ) ^ 2 < (Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)]
  have hge78 : 7 / 8 ≤ |(symCapAPoint u signPos).1 1| := by
    change 7 / 8 ≤ |(if signPos then (1 : ℝ) else -1) * Real.sqrt _|
    cases signPos <;> simp [abs_of_pos (by linarith : 0 < Real.sqrt _)] <;> linarith
  have hax : symAxisA ((symCapAPoint u signPos).1 1) = 0 := by
    unfold symAxisA; rw [symB2_eq_one hge78]; ring
  rw [symRadSqA, hax, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change (u.1 0 / 8 - 0) ^ 2 + (u.1 1 / 8) ^ 2 = (‖u.1 0‖ ^ 2 + ‖u.1 1‖ ^ 2) / 64
  simp only [Real.norm_eq_abs, sq_abs]; ring

lemma swarmW13_part2C_symSheetOffset_norm {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2) (sgn : Bool) :
    ‖(symSheetOffset hε0 hηM hεM sgn : Euc 2)‖ = ε / η_M := by
  have hpos : 0 ≤ ε / η_M := div_nonneg hε0.le hηM.le
  have hsq : ‖(symSheetOffset hε0 hηM hεM sgn : Euc 2)‖ ^ 2 = (ε / η_M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖(0 : ℝ)‖ ^ 2 + ‖(if sgn then (1 : ℝ) else -1) * (ε / η_M)‖ ^ 2 = _
    cases sgn <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, norm_zero,
      Real.norm_eq_abs, sq_abs, neg_sq, zero_pow (by norm_num : 2 ≠ 0), zero_add]
  nlinarith [norm_nonneg (symSheetOffset hε0 hηM hεM sgn : Euc 2)]

/-- Every point `S.sphere.core q` lies in `M_A`, `M_B` (at normal radius `ε / η_M`), OR the
strict `1/64` model region `1/64 < symRadSqB q.1 ∧ 1/64 < symRadSqA q.1` (whose closure is
compact and strictly inside `{1/128 < symRadSqB ∧ 1/128 < symRadSqA}`)! -/
lemma swarmW13_part2C_symSphere_core_cases64
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M) (q : SphereS2) :
    S.sphere.core q ∈ M_A.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M} ∨
    S.sphere.core q ∈ M_B.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / η_M} ∨
    (1 / 64 < symRadSqB q.1 ∧ 1 / 64 < symRadSqA q.1 ∧
      S.sphere.core q = C.scaledEmbed (symCore ε q.1)) := by
  by_cases hB : symRadSqB q.1 ≤ 1 / 64
  · right; left
    obtain ⟨u, sgn, _, rfl⟩ := swarmW13_part2C_symCapB_decomp hB
    exact ⟨(u, symSheetOffset hε0 hηM hεM sgn),
      (swarmW13_part2C_symSheetOffset_norm hε0 hηM hεM sgn).le,
      (symCapBPoint_core_eq hε0 hηM hεM S u sgn).symm⟩
  · push Not at hB
    by_cases hA : symRadSqA q.1 ≤ 1 / 64
    · left
      obtain ⟨u, sgn, _, rfl⟩ := swarmW13_part2C_symCapA_decomp hA
      exact ⟨(u, symSheetOffset hε0 hηM hεM sgn),
        (swarmW13_part2C_symSheetOffset_norm hε0 hηM hεM sgn).le,
        (symCapAPoint_core_eq hε0 hηM hεM S u sgn).symm⟩
    · push Not at hA; right; right
      refine ⟨hB, hA, ?_⟩
      change S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [S.model_agree q ⟨0, mem_closedBall_self zero_le_one⟩ (by linarith) (by linarith), symModel_zero]

/-- `manifoldTransverseSign4D` is symmetric in dimension `4 = 2 + 2` (`(-1)^(2*2) = +1`). -/
lemma swarmW13_part2C_sign_swap (orient : SmoothOrientation4D M) {α β : Euc 2 → M} {x y : Euc 2}
    (hEq : α x = β y) : manifoldTransverseSign4D orient β α y x = manifoldTransverseSign4D orient α β x y :=
  manifoldTransverseSign4D_swap orient hEq

/-- `manifoldTransverseSign4D` obeys local equality of the left map near `x`. -/
lemma swarmW13_part2C_sign_congr_left
    (orient : SmoothOrientation4D M) {α₁ α₂ β : Euc 2 → M} {x y : Euc 2}
    (hev : α₁ =ᶠ[𝓝 x] α₂) :
    manifoldTransverseSign4D orient α₁ β x y = manifoldTransverseSign4D orient α₂ β x y := by
  unfold manifoldTransverseSign4D transverseSign transverseDiffMap
  have hx : α₁ x = α₂ x := hev.self_of_nhds
  dsimp only; rw [hx]
  have hfd : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₁) x = fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₂) x :=
    (hev.fun_comp _).fderiv_eq
  rw [hfd]

/-- `manifoldTransverseSign4D` obeys local equality of the right map near `y` (at a hit). -/
lemma swarmW13_part2C_sign_congr_right
    (orient : SmoothOrientation4D M) {α β₁ β₂ : Euc 2 → M} {x y : Euc 2}
    (hEq : α x = β₁ y) (hev : β₁ =ᶠ[𝓝 y] β₂) :
    manifoldTransverseSign4D orient α β₁ x y = manifoldTransverseSign4D orient α β₂ x y := by
  have hy : β₁ y = β₂ y := hev.self_of_nhds
  rw [← swarmW13_part2C_sign_swap orient hEq, swarmW13_part2C_sign_congr_left orient hev,
    swarmW13_part2C_sign_swap orient (hEq.trans hy)]

private lemma part2C_det_euc2 (L : Euc 2 →L[ℝ] Euc 2) :
    LinearMap.det L.toLinearMap =
      L (WithLp.toLp 2 ![1, 0]) 0 * L (WithLp.toLp 2 ![0, 1]) 1 -
      L (WithLp.toLp 2 ![0, 1]) 0 * L (WithLp.toLp 2 ![1, 0]) 1 := by
  let b2 : Module.Basis (Fin 2) ℝ (Euc 2) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
  have he0 : b2 0 = WithLp.toLp 2 ![1, 0] := by ext i; fin_cases i <;> simp [b2]
  have he1 : b2 1 = WithLp.toLp 2 ![0, 1] := by ext i; fin_cases i <;> simp [b2]
  have hrepr : ∀ (v : Euc 2) (i : Fin 2), b2.repr v i = v i := fun _ _ => rfl
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hrepr, he0, he1]

private def part2C_mkCLM2 (a00 a01 a10 a11 : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![a00 * v 0 + a01 * v 1, a10 * v 0 + a11 * v 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u => by ext i; fin_cases i <;> simp <;> ring }

private lemma part2C_det_mkCLM2 (a00 a01 a10 a11 : ℝ) :
    LinearMap.det (part2C_mkCLM2 a00 a01 a10 a11).toLinearMap = a00 * a11 - a01 * a10 := by
  rw [part2C_det_euc2]; simp [part2C_mkCLM2]

private lemma part2C_hasFDerivAt_euc2_mk {f0 f1 : Euc 2 → ℝ} {L0 L1 : Euc 2 →L[ℝ] ℝ} {u : Euc 2}
    (h0 : HasFDerivAt f0 L0 u) (h1 : HasFDerivAt f1 L1 u) :
    HasFDerivAt (fun z : Euc 2 => (WithLp.toLp 2 ![f0 z, f1 z] : Euc 2))
      (part2C_mkCLM2 (L0 (WithLp.toLp 2 ![1, 0])) (L0 (WithLp.toLp 2 ![0, 1]))
                     (L1 (WithLp.toLp 2 ![1, 0])) (L1 (WithLp.toLp 2 ![0, 1]))) u := by
  let eqv := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv
  have hpi : HasFDerivAt (fun z : Euc 2 => ![f0 z, f1 z])
      (ContinuousLinearMap.pi fun i : Fin 2 => match i with | 0 => L0 | 1 => L1) u :=
    hasFDerivAt_pi.mpr fun i => by fin_cases i <;> assumption
  let e0 : Euc 2 := WithLp.toLp 2 ![1, 0]
  let e1 : Euc 2 := WithLp.toLp 2 ![0, 1]
  have hcomp := eqv.toContinuousLinearMap.hasFDerivAt.comp u hpi
  have hL : eqv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 => match i with | 0 => L0 | 1 => L1) =
      part2C_mkCLM2 (L0 e0) (L0 e1) (L1 e0) (L1 e1) := by
    ext v i
    have hv : v = v 0 • e0 + v 1 • e1 := by ext j; fin_cases j <;> simp [e0, e1]
    fin_cases i
    · change L0 v = L0 e0 * v 0 + L0 e1 * v 1
      calc L0 v = L0 (v 0 • e0 + v 1 • e1) := congrArg L0 hv
        _ = L0 e0 * v 0 + L0 e1 * v 1 := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    · change L1 v = L1 e0 * v 0 + L1 e1 * v 1
      calc L1 v = L1 (v 0 • e0 + v 1 • e1) := congrArg L1 hv
        _ = L1 e0 * v 0 + L1 e1 * v 1 := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hL] at hcomp; exact hcomp

private lemma part2C_hasFDerivAt_div {f g : Euc 2 → ℝ} {Lf Lg : Euc 2 →L[ℝ] ℝ} {u : Euc 2}
    (hf : HasFDerivAt f Lf u) (hg : HasFDerivAt g Lg u) (hgn : g u ≠ 0) :
    HasFDerivAt (fun z => f z / g z)
      ((g u)⁻¹ • Lf - (f u * (g u ^ 2)⁻¹) • Lg) u := by
  have hinv : HasFDerivAt (fun z => (g z)⁻¹) ((-(g u ^ 2)⁻¹) • Lg) u :=
    (hasDerivAt_inv hgn).comp_hasFDerivAt u hg
  have hmul : HasFDerivAt (fun z => f z * (g z)⁻¹) (f u • ((-(g u ^ 2)⁻¹) • Lg) + (g u)⁻¹ • Lf) u :=
    hf.mul hinv
  have hfun : (fun z => f z / g z) = (fun z => f z * (g z)⁻¹) := funext fun z => div_eq_mul_inv _ _
  rw [hfun]
  convert hmul using 1
  ext v; simp [sub_eq_add_neg]; ring

private def part2C_dHemi0 : Euc 2 →L[ℝ] Euc 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v : Euc 2 => WithLp.toLp 2 ![2 * v 0, 2 * v 1, 0]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [mul_left_comm] }

private lemma part2C_hasFDerivAt_div_const {f : Euc 2 → ℝ} {Lf : Euc 2 →L[ℝ] ℝ} {u : Euc 2}
    (hf : HasFDerivAt f Lf u) (c : ℝ) :
    HasFDerivAt (fun z => f z / c) (c⁻¹ • Lf) u := by
  have heq : (fun z => f z / c) = fun z => c⁻¹ * f z := funext fun z => by ring
  rw [heq]; exact hf.const_mul c⁻¹

private lemma part2C_hemiPlus_mem (v : Euc 2) : sphereS2HemispherePlus v ∈ SphereS2 := by
  rw [SphereS2, mem_sphere_zero_iff_norm]
  have hd : stereoDenom v ≠ 0 := stereoDenom_ne_zero v
  have hsq : ‖sphereS2HemispherePlus v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [sphereS2HemispherePlus, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    unfold stereoDenom at hd ⊢; field_simp [hd]; ring
  nlinarith [norm_nonneg (sphereS2HemispherePlus v)]

private lemma part2C_hemiPlus_zero : sphereS2HemispherePlus 0 = northPoleS2.1 := by
  ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]

private lemma part2C_hasFDerivAt_hemiPlus_zero :
    HasFDerivAt sphereS2HemispherePlus part2C_dHemi0 0 := by
  let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hd_den : HasFDerivAt stereoDenom (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have h0 : HasFDerivAt (fun v : Euc 2 => v 0 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have ht := (hasDerivAt_pow 2 (0 : ℝ)).comp_hasFDerivAt 0 p0.hasFDerivAt
      have hL : ((↑(2 : ℕ) * (0 : ℝ) ^ (2 - 1)) • p0) = 0 := by simp
      rw [hL] at ht; exact ht
    have h1 : HasFDerivAt (fun v : Euc 2 => v 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have ht := (hasDerivAt_pow 2 (0 : ℝ)).comp_hasFDerivAt 0 p1.hasFDerivAt
      have hL : ((↑(2 : ℕ) * (0 : ℝ) ^ (2 - 1)) • p1) = 0 := by simp
      rw [hL] at ht; exact ht
    have ha := ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).add h0).add h1
    have hL : (0 : Euc 2 →L[ℝ] ℝ) + 0 + 0 = 0 := by simp
    rw [hL] at ha; exact ha
  have hden0 : stereoDenom 0 = 1 := by simp [stereoDenom]
  have h0 : HasFDerivAt (fun v : Euc 2 => 2 * v 0 / stereoDenom v) ((2 : ℝ) • p0) 0 := by
    have ht := part2C_hasFDerivAt_div (p0.hasFDerivAt.const_mul 2) hd_den (by rw [hden0]; norm_num)
    simpa [hden0, p0] using ht
  have h1 : HasFDerivAt (fun v : Euc 2 => 2 * v 1 / stereoDenom v) ((2 : ℝ) • p1) 0 := by
    have ht := part2C_hasFDerivAt_div (p1.hasFDerivAt.const_mul 2) hd_den (by rw [hden0]; norm_num)
    simpa [hden0, p1] using ht
  have h2 : HasFDerivAt (fun v : Euc 2 => (1 - v 0 ^ 2 - v 1 ^ 2) / stereoDenom v) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have hnum : HasFDerivAt (fun v : Euc 2 => 1 - v 0 ^ 2 - v 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have heq : (fun v : Euc 2 => 1 - v 0 ^ 2 - v 1 ^ 2) = fun v => 2 - stereoDenom v := by
        funext v; unfold stereoDenom; ring
      rw [heq]
      have hs := (hasFDerivAt_const (2 : ℝ) (0 : Euc 2)).sub hd_den
      have hL : (0 : Euc 2 →L[ℝ] ℝ) - 0 = 0 := by simp
      rw [hL] at hs; exact hs
    simpa [hden0] using part2C_hasFDerivAt_div hnum hd_den (by rw [hden0]; norm_num)
  let eqv := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv
  have hpi : HasFDerivAt
      (fun v : Euc 2 => ![2 * v 0 / stereoDenom v, 2 * v 1 / stereoDenom v,
        (1 - v 0 ^ 2 - v 1 ^ 2) / stereoDenom v])
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        match i with | 0 => (2 : ℝ) • p0 | 1 => (2 : ℝ) • p1 | 2 => 0) 0 :=
    hasFDerivAt_pi.mpr fun i => by fin_cases i <;> assumption
  have hcomp := eqv.toContinuousLinearMap.hasFDerivAt.comp 0 hpi
  have hL : eqv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        match i with | 0 => (2 : ℝ) • p0 | 1 => (2 : ℝ) • p1 | 2 => 0) = part2C_dHemi0 := by
    ext v i; fin_cases i <;> rfl
  rw [hL] at hcomp; exact hcomp

private def part2C_reflectCLM (p : SphereS2) : Euc 3 →L[ℝ] Euc 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := sphereReflectTo p
      map_add' := fun a b => by
        unfold sphereReflectTo; split_ifs
        · rfl
        · dsimp only; rw [inner_add_left, mul_add, add_div, add_smul]; abel
      map_smul' := fun c a => by
        unfold sphereReflectTo; split_ifs
        · rfl
        · dsimp only [RingHom.id_apply]; set ww : Euc 3 := p.1 - northPoleS2.1
          rw [real_inner_smul_left, smul_sub c a, smul_smul]; congr 2; ring }

private def part2C_projB : Euc 3 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => WithLp.toLp 2 ![8 * q 0, 8 * q 1]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [mul_left_comm] }

private def part2C_projA : Euc 3 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => WithLp.toLp 2 ![8 * q 0, 8 * q 2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [mul_left_comm] }

private lemma part2C_discSlice_diffAt {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (w u : Euc 2) :
    DifferentiableAt ℝ
      (chartAt Euc4 (D.extMap (euc2ProdToEuc4 (u, w))) ∘
        fun x => D.extMap (euc2ProdToEuc4 (x, w))) u := by
  have hsm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun x => D.extMap (euc2ProdToEuc4 (x, w))) :=
    D.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  exact (contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp u hsm.contMDiffAt)).differentiableAt (by simp)

/-- **Exact Orientation Sign of `swarmV5SphereCoreAt` on Cap B**:
- For `p ≠ northPoleS2` (`signPos = false`, or `signPos = true ∧ u ≠ 0`):
  `(-1 if signPos else +1) * sign(M_B(·, w), β)`.
- For `p = northPoleS2` (`signPos = true ∧ u = 0`):
  `+1 * sign(M_B(·, w), β)` (Householder reflection degenerates to `id`!). -/
theorem swarmW13_part2C_symCapB_reflect_sign_eq
    (orient : SmoothOrientation4D M)
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (u : ClosedD2) (hu_lt : ‖(u : Euc 2)‖ < 1) (signPos : Bool)
    (β : Euc 2 → M) (y : Euc 2) :
    let p : SphereS2 := symCapBPoint u signPos
    let w : ClosedD2 := symSheetOffset hε0 hηM hεM signPos
    manifoldTransverseSign4D orient (swarmV5SphereCoreAt S.sphere p) β 0 y =
      (if p.1 = northPoleS2.1 then (1 : ℤ) else if signPos then -1 else 1) *
        manifoldTransverseSign4D orient
          (fun x : Euc 2 => M_B.extMap (euc2ProdToEuc4 (x, w.1))) β u.1 y := by
  dsimp only
  set p : SphereS2 := symCapBPoint u signPos
  set w : ClosedD2 := symSheetOffset hε0 hηM hεM signPos
  let ψ : Euc 2 → SphereS2 := fun v =>
    ⟨sphereReflectTo p (sphereS2HemispherePlus v),
      sphereReflectTo_mem_sphere p (part2C_hemiPlus_mem v)⟩
  have hψ_cont : Continuous ψ :=
    ((continuous_sphereReflectTo p).comp contDiff_sphereS2HemispherePlus.continuous).subtype_mk _
  have hψ0 : ψ 0 = p := Subtype.ext (by
    change sphereReflectTo p (sphereS2HemispherePlus 0) = p.1
    rw [part2C_hemiPlus_zero, sphereReflectTo_northPole])
  have hp_rad : symRadSqB p.1 < 1 / 64 := by
    rw [swarmW13_part2C_symCapB_radSq]; nlinarith [norm_nonneg (u : Euc 2)]
  have hp_z : 0 < (if signPos then (1 : ℝ) else -1) * p.1 2 := by
    have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 < 1 := by
      have h1 : ‖u.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg u.1]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
    have hrt : 0 < Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    change 0 < (if signPos then (1 : ℝ) else -1) * ((if signPos then (1 : ℝ) else -1) * Real.sqrt _)
    cases signPos <;> simp <;> linarith
  let h : Euc 2 → Euc 2 := fun v => part2C_projB (part2C_reflectCLM p (sphereS2HemispherePlus v))
  have hh0 : h 0 = u.1 := by
    have hEq : part2C_reflectCLM p (sphereS2HemispherePlus 0) = p.1 := congrArg Subtype.val hψ0
    change part2C_projB _ = u.1; rw [hEq]
    ext i; fin_cases i
    · change 8 * (u.1 0 / 8) = u.1 0; ring
    · change 8 * (u.1 1 / 8) = u.1 1; ring
  let U : Set (Euc 2) := {v | symRadSqB (ψ v).1 < 1 / 64 ∧ 0 < (if signPos then (1 : ℝ) else -1) * (ψ v).1 2}
  have hU_open : IsOpen U :=
    (isOpen_lt (contDiff_symRadSqB.continuous.comp (continuous_subtype_val.comp hψ_cont)) continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (continuous_subtype_val.comp hψ_cont))))
  let α : Euc 2 → M := fun x => M_B.extMap (euc2ProdToEuc4 (x, w.1))
  have hev : swarmV5SphereCoreAt S.sphere p =ᶠ[𝓝 0] (α ∘ h) := by
    filter_upwards [hU_open.mem_nhds (by show _ ∧ _; rw [hψ0]; exact ⟨hp_rad, hp_z⟩)] with v hv
    obtain ⟨hge78, _, _⟩ := sphereS2_of_symRadSqB_le (hv.1.le.trans (by norm_num))
    have hax : symAxisB ((ψ v).1 2) = 0 := by unfold symAxisB; rw [symB2_eq_one hge78.le]; ring
    have hsgn : symSignSmooth ((ψ v).1 2) = if signPos then 1 else -1 := by
      rw [symSignSmooth_eq_symSign (by linarith)]
      have hhv2 : 0 < (if signPos then (1 : ℝ) else -1) * (ψ v).1 2 := hv.2
      cases signPos
      · simp only [Bool.false_eq_true, ↓reduceIte] at hhv2 ⊢; exact symSign_neg (by linarith)
      · simp only [↓reduceIte] at hhv2 ⊢; exact symSign_pos (by linarith)
    have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
    change S.sphere.extMap ((ψ v).1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) = α (h v)
    rw [S.sphere.extMap_eq (ψ v) ⟨0, mem_closedBall_self zero_le_one⟩, S.capB_agree _ _ hv.1.le]
    dsimp only [α]; congr 1; unfold symCapArgB; rw [hax, hcl0, hsgn]
    ext i; fin_cases i <;> simp [h, part2C_projB, part2C_reflectCLM, ψ, euc2ProdToEuc4, w, symSheetOffset]
  have hh_fd : HasFDerivAt h ((part2C_projB.comp (part2C_reflectCLM p)).comp part2C_dHemi0) 0 :=
    (part2C_projB.comp (part2C_reflectCLM p)).hasFDerivAt.comp (0 : Euc 2) part2C_hasFDerivAt_hemiPlus_zero
  have hdet_eq : LinearMap.det (fderiv ℝ h 0).toLinearMap =
      if p.1 = northPoleS2.1 then 256 else -256 * p.1 2 := by
    rw [hh_fd.fderiv, part2C_det_euc2]
    have hd0 : part2C_dHemi0 (WithLp.toLp 2 ![1, 0]) = WithLp.toLp 2 ![2, 0, 0] := by
      ext i; fin_cases i <;> simp [part2C_dHemi0]
    have hd1 : part2C_dHemi0 (WithLp.toLp 2 ![0, 1]) = WithLp.toLp 2 ![0, 2, 0] := by
      ext i; fin_cases i <;> simp [part2C_dHemi0]
    change part2C_projB (sphereReflectTo p (part2C_dHemi0 (WithLp.toLp 2 ![1, 0]))) 0 *
        part2C_projB (sphereReflectTo p (part2C_dHemi0 (WithLp.toLp 2 ![0, 1]))) 1 -
      part2C_projB (sphereReflectTo p (part2C_dHemi0 (WithLp.toLp 2 ![0, 1]))) 0 *
        part2C_projB (sphereReflectTo p (part2C_dHemi0 (WithLp.toLp 2 ![1, 0]))) 1 = _
    rw [hd0, hd1]
    split_ifs with hnp
    · simp [sphereReflectTo, hnp, part2C_projB]; norm_num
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
        hi0, hi1, hww, part2C_projB, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hw0 : ww 0 = p.1 0 := by simp [ww, northPoleS2]
      have hw1 : ww 1 = p.1 1 := by simp [ww, northPoleS2]
      rw [hw0, hw1]; field_simp [h1c]; nlinarith
  have hdet_ne : LinearMap.det (fderiv ℝ h 0).toLinearMap ≠ 0 := by
    rw [hdet_eq]; split_ifs
    · norm_num
    · cases signPos <;> simp at hp_z <;> linarith
  rw [swarmW13_part2C_sign_congr_left orient hev,
    manifoldTransverseSign4D_comp_diffeo_left orient (part2C_discSlice_diffAt M_B w.1 (h 0))
      hh_fd.differentiableAt hdet_ne, hh0, hdet_eq]
  have hsg : (if 0 < (if p.1 = northPoleS2.1 then (256 : ℝ) else -256 * p.1 2) then (1 : ℤ) else -1) =
      if p.1 = northPoleS2.1 then 1 else if signPos then -1 else 1 := by
    by_cases hnp : p.1 = northPoleS2.1
    · simp [hnp]
    · simp only [hnp, ↓reduceIte]; cases signPos
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hp_z ⊢; split_ifs <;> first | rfl | linarith
      · simp only [↓reduceIte, one_mul] at hp_z ⊢; split_ifs <;> first | rfl | linarith
  rw [hsg]

/-- **Exact Orientation Sign of `swarmV5SphereCoreAt` on Cap A** (never hits `northPoleS2`!):
`(+1 if signPos else -1) * sign(M_A(·, w), β)`. -/
theorem swarmW13_part2C_symCapA_reflect_sign_eq
    (orient : SmoothOrientation4D M)
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (u : ClosedD2) (hu_lt : ‖(u : Euc 2)‖ < 1) (signPos : Bool)
    (β : Euc 2 → M) (y : Euc 2) :
    let p : SphereS2 := symCapAPoint u signPos
    let w : ClosedD2 := symSheetOffset hε0 hηM hεM signPos
    manifoldTransverseSign4D orient (swarmV5SphereCoreAt S.sphere p) β 0 y =
      (if signPos then (1 : ℤ) else -1) *
        manifoldTransverseSign4D orient
          (fun x : Euc 2 => M_A.extMap (euc2ProdToEuc4 (x, w.1))) β u.1 y := by
  dsimp only
  set p : SphereS2 := symCapAPoint u signPos
  set w : ClosedD2 := symSheetOffset hε0 hηM hεM signPos
  let ψ : Euc 2 → SphereS2 := fun v =>
    ⟨sphereReflectTo p (sphereS2HemispherePlus v),
      sphereReflectTo_mem_sphere p (part2C_hemiPlus_mem v)⟩
  have hψ_cont : Continuous ψ :=
    ((continuous_sphereReflectTo p).comp contDiff_sphereS2HemispherePlus.continuous).subtype_mk _
  have hψ0 : ψ 0 = p := Subtype.ext (by
    change sphereReflectTo p (sphereS2HemispherePlus 0) = p.1
    rw [part2C_hemiPlus_zero, sphereReflectTo_northPole])
  have hp_rad : symRadSqA p.1 < 1 / 64 := by
    rw [swarmW13_part2C_symCapA_radSq]; nlinarith [norm_nonneg (u : Euc 2)]
  have hp_y : 0 < (if signPos then (1 : ℝ) else -1) * p.1 1 := by
    have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 < 1 := by
      have h1 : ‖u.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg u.1]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
    have hrt : 0 < Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    change 0 < (if signPos then (1 : ℝ) else -1) * ((if signPos then (1 : ℝ) else -1) * Real.sqrt _)
    cases signPos <;> simp <;> linarith
  have hnp : p.1 ≠ northPoleS2.1 := fun h => by
    have h1 : p.1 1 = 0 := by rw [h]; simp [northPoleS2]
    rw [h1, mul_zero] at hp_y; exact lt_irrefl 0 hp_y
  let h : Euc 2 → Euc 2 := fun v => part2C_projA (part2C_reflectCLM p (sphereS2HemispherePlus v))
  have hh0 : h 0 = u.1 := by
    have hEq : part2C_reflectCLM p (sphereS2HemispherePlus 0) = p.1 := congrArg Subtype.val hψ0
    change part2C_projA _ = u.1; rw [hEq]
    ext i; fin_cases i
    · change 8 * (u.1 0 / 8) = u.1 0; ring
    · change 8 * (u.1 1 / 8) = u.1 1; ring
  let U : Set (Euc 2) := {v | symRadSqA (ψ v).1 < 1 / 64 ∧ 0 < (if signPos then (1 : ℝ) else -1) * (ψ v).1 1}
  have hU_open : IsOpen U :=
    (isOpen_lt (contDiff_symRadSqA.continuous.comp (continuous_subtype_val.comp hψ_cont)) continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp (continuous_subtype_val.comp hψ_cont))))
  let α : Euc 2 → M := fun x => M_A.extMap (euc2ProdToEuc4 (x, w.1))
  have hev : swarmV5SphereCoreAt S.sphere p =ᶠ[𝓝 0] (α ∘ h) := by
    filter_upwards [hU_open.mem_nhds (by show _ ∧ _; rw [hψ0]; exact ⟨hp_rad, hp_y⟩)] with v hv
    obtain ⟨hge78, _, _⟩ := sphereS2_of_symRadSqA_le (hv.1.le.trans (by norm_num))
    have hax : symAxisA ((ψ v).1 1) = 0 := by unfold symAxisA; rw [symB2_eq_one hge78.le]; ring
    have hsgn : symSignSmooth ((ψ v).1 1) = if signPos then 1 else -1 := by
      rw [symSignSmooth_eq_symSign (by linarith)]
      have hhv1 : 0 < (if signPos then (1 : ℝ) else -1) * (ψ v).1 1 := hv.2
      cases signPos
      · simp only [Bool.false_eq_true, ↓reduceIte] at hhv1 ⊢; exact symSign_neg (by linarith)
      · simp only [↓reduceIte] at hhv1 ⊢; exact symSign_pos (by linarith)
    have hcl0 : swarmClamp2D (0 : Euc 2) = 0 := swarmClamp2D_eq_self (by simp)
    change S.sphere.extMap ((ψ v).1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) = α (h v)
    rw [S.sphere.extMap_eq (ψ v) ⟨0, mem_closedBall_self zero_le_one⟩, S.capA_agree _ _ hv.1.le]
    dsimp only [α]; congr 1; unfold symCapArgA; rw [hax, hcl0, hsgn]
    ext i; fin_cases i <;> simp [h, part2C_projA, part2C_reflectCLM, ψ, euc2ProdToEuc4, w, symSheetOffset]
  have hh_fd : HasFDerivAt h ((part2C_projA.comp (part2C_reflectCLM p)).comp part2C_dHemi0) 0 :=
    (part2C_projA.comp (part2C_reflectCLM p)).hasFDerivAt.comp (0 : Euc 2) part2C_hasFDerivAt_hemiPlus_zero
  have hdet_eq : LinearMap.det (fderiv ℝ h 0).toLinearMap = 256 * p.1 1 := by
    rw [hh_fd.fderiv, part2C_det_euc2]
    have hd0 : part2C_dHemi0 (WithLp.toLp 2 ![1, 0]) = WithLp.toLp 2 ![2, 0, 0] := by
      ext i; fin_cases i <;> simp [part2C_dHemi0]
    have hd1 : part2C_dHemi0 (WithLp.toLp 2 ![0, 1]) = WithLp.toLp 2 ![0, 2, 0] := by
      ext i; fin_cases i <;> simp [part2C_dHemi0]
    change part2C_projA (sphereReflectTo p (part2C_dHemi0 (WithLp.toLp 2 ![1, 0]))) 0 *
        part2C_projA (sphereReflectTo p (part2C_dHemi0 (WithLp.toLp 2 ![0, 1]))) 1 -
      part2C_projA (sphereReflectTo p (part2C_dHemi0 (WithLp.toLp 2 ![0, 1]))) 0 *
        part2C_projA (sphereReflectTo p (part2C_dHemi0 (WithLp.toLp 2 ![1, 0]))) 1 = _
    rw [hd0, hd1]
    have hp_sq := sphereS2_coord_sq_sum p
    have h1c : 1 - p.1 2 ≠ 0 := by
      intro h0; have hc1 : p.1 2 = 1 := by linarith
      have hb0 : p.1 1 = 0 := by nlinarith [sq_nonneg (p.1 0)]
      rw [hb0, mul_zero] at hp_y; exact lt_irrefl 0 hp_y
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
      hi0, hi1, hww, part2C_projA, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hw0 : ww 0 = p.1 0 := by simp [ww, northPoleS2]
    have hw2 : ww 2 = p.1 2 - 1 := by simp [ww, northPoleS2]
    rw [hw0, hw2]; field_simp [h1c]; ring
  have hdet_ne : LinearMap.det (fderiv ℝ h 0).toLinearMap ≠ 0 := by
    rw [hdet_eq]; cases signPos <;> simp at hp_y <;> linarith
  rw [swarmW13_part2C_sign_congr_left orient hev,
    manifoldTransverseSign4D_comp_diffeo_left orient (part2C_discSlice_diffAt M_A w.1 (h 0))
      hh_fd.differentiableAt hdet_ne, hh0, hdet_eq]
  congr 1; cases signPos
  · simp only [Bool.false_eq_true, ↓reduceIte] at hp_y ⊢
    have hneg : ¬ ((0 : ℝ) < 256 * p.1 1) := by linarith
    simp [hneg]
  · simp only [↓reduceIte] at hp_y ⊢
    have hpos : (0 : ℝ) < 256 * p.1 1 := by linarith
    simp [hpos]

private lemma part2C_sphereLocalCore_diffAt {K : Set M} (S : CInfFramedSphere M K) (p : SphereS2) :
    DifferentiableAt ℝ
      (chartAt Euc4 (sphereLocalCoreMap4D S p (sphereLocalCoord4D p)) ∘ sphereLocalCoreMap4D S p)
      (sphereLocalCoord4D p) := by
  have hp_sm : ContDiff ℝ ∞ (sphereLocalParam4D p) := by
    unfold sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · unfold sphereS2HemisphereMinusOriented
      refine contDiff_sphereS2HemisphereMinus.comp ?_
      exact (LinearMap.toContinuousLinearMap
        { toFun := fun u : Euc 2 => WithLp.toLp 2 ![u 0, -u 1]
          map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
          map_smul' := fun c a => by ext i; fin_cases i <;> simp }).contDiff
  have hsm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalCoreMap4D S p) :=
    S.contMDiff_extMap.comp (hp_sm.prodMk contDiff_const).contMDiff
  exact (contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp
      (sphereLocalCoord4D p) hsm.contMDiffAt)).differentiableAt (by simp)

private lemma part2C_hasFDerivAt_capSqrt {u : Euc 2} (hu_sq : u 0 ^ 2 + u 1 ^ 2 < 1) :
    let sFun : Euc 2 → ℝ := fun z => Real.sqrt (1 - (z 0 / 8) ^ 2 - (z 1 / 8) ^ 2)
    HasFDerivAt sFun
      ((-(u 0 / (64 * sFun u))) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
       (-(u 1 / (64 * sFun u))) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
  dsimp only
  let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hrad_pos : 0 < 1 - (u 0 / 8) ^ 2 - (u 1 / 8) ^ 2 := by nlinarith
  have hs_ne : Real.sqrt (1 - (u 0 / 8) ^ 2 - (u 1 / 8) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have h0 : HasFDerivAt (fun z : Euc 2 => (z 0 / 8) ^ 2) ((u 0 / 32) • p0) u := by
    have ht := (hasDerivAt_pow 2 (u 0 / 8)).comp_hasFDerivAt u (part2C_hasFDerivAt_div_const p0.hasFDerivAt 8)
    have hL : (↑(2 : ℕ) * (u 0 / 8) ^ (2 - 1)) • ((8 : ℝ)⁻¹ • p0) = (u 0 / 32) • p0 := by
      ext v; simp [smul_eq_mul]; ring
    rw [hL] at ht; exact ht
  have h1 : HasFDerivAt (fun z : Euc 2 => (z 1 / 8) ^ 2) ((u 1 / 32) • p1) u := by
    have ht := (hasDerivAt_pow 2 (u 1 / 8)).comp_hasFDerivAt u (part2C_hasFDerivAt_div_const p1.hasFDerivAt 8)
    have hL : (↑(2 : ℕ) * (u 1 / 8) ^ (2 - 1)) • ((8 : ℝ)⁻¹ • p1) = (u 1 / 32) • p1 := by
      ext v; simp [smul_eq_mul]; ring
    rw [hL] at ht; exact ht
  have hr : HasFDerivAt (fun z : Euc 2 => 1 - (z 0 / 8) ^ 2 - (z 1 / 8) ^ 2)
      (-((u 0 / 32) • p0) - (u 1 / 32) • p1) u := by
    have ht := ((hasFDerivAt_const (1 : ℝ) u).sub h0).sub h1
    have hL : (0 : Euc 2 →L[ℝ] ℝ) - (u 0 / 32) • p0 - (u 1 / 32) • p1 =
        -((u 0 / 32) • p0) - (u 1 / 32) • p1 := by simp
    rw [hL] at ht; exact ht
  have hsq := (Real.hasDerivAt_sqrt hrad_pos.ne').comp_hasFDerivAt u hr
  have hL : (1 / (2 * Real.sqrt (1 - (u 0 / 8) ^ 2 - (u 1 / 8) ^ 2))) •
      (-((u 0 / 32) • p0) - (u 1 / 32) • p1) =
      (-(u 0 / (64 * Real.sqrt (1 - (u 0 / 8) ^ 2 - (u 1 / 8) ^ 2)))) • p0 +
      (-(u 1 / (64 * Real.sqrt (1 - (u 0 / 8) ^ 2 - (u 1 / 8) ^ 2)))) • p1 := by
    ext v; change _ * (-((u 0 / 32) * v 0) - (u 1 / 32) * v 1) = _ * v 0 + _ * v 1
    field_simp [hs_ne]; ring
  rw [hL] at hsq; exact hsq

private lemma part2C_hemiPlus_stereo_inv {a b c : ℝ} (hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hc : -1 < c) :
    sphereS2HemispherePlus (WithLp.toLp 2 ![a / (1 + c), b / (1 + c)]) = WithLp.toLp 2 ![a, b, c] := by
  have h1c : 1 + c ≠ 0 := by linarith
  have hden : stereoDenom (WithLp.toLp 2 ![a / (1 + c), b / (1 + c)]) = 2 / (1 + c) := by
    unfold stereoDenom; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [h1c]; linarith
  ext i; fin_cases i
  · change 2 * (a / (1 + c)) / stereoDenom _ = a; rw [hden]; field_simp [h1c]
  · change 2 * (b / (1 + c)) / stereoDenom _ = b; rw [hden]; field_simp [h1c]
  · change (1 - (a / (1 + c)) ^ 2 - (b / (1 + c)) ^ 2) / stereoDenom _ = c
    rw [hden]; field_simp [h1c]; linarith

private lemma part2C_hemiMinusOr_stereo_inv {a b c : ℝ} (hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hc : c < 1) :
    sphereS2HemisphereMinusOriented (WithLp.toLp 2 ![a / (1 - c), -(b / (1 - c))]) = WithLp.toLp 2 ![a, b, c] := by
  have h1c : 1 - c ≠ 0 := by linarith
  have hden : stereoDenom (WithLp.toLp 2 ![a / (1 - c), b / (1 - c)]) = 2 / (1 - c) := by
    unfold stereoDenom; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [h1c]; linarith
  have harg : (WithLp.toLp 2 ![(WithLp.toLp 2 ![a / (1 - c), -(b / (1 - c))] : Euc 2) 0,
      -(WithLp.toLp 2 ![a / (1 - c), -(b / (1 - c))] : Euc 2) 1] : Euc 2) =
      WithLp.toLp 2 ![a / (1 - c), b / (1 - c)] := by
    ext j; fin_cases j <;> simp
  unfold sphereS2HemisphereMinusOriented; rw [harg]
  ext i; fin_cases i
  · change 2 * (a / (1 - c)) / stereoDenom _ = a; rw [hden]; field_simp [h1c]
  · change 2 * (b / (1 - c)) / stereoDenom _ = b; rw [hden]; field_simp [h1c]
  · change ((a / (1 - c)) ^ 2 + (b / (1 - c)) ^ 2 - 1) / stereoDenom _ = c
    rw [hden]; field_simp [h1c]; linarith

/-- **Globally Consistent Orientation Sign on Cap B (`sphereLocalCoreMap4D`, UNCONDITIONAL incl. `u = 0`)**:
`(+1 if signPos else -1) * sign(M_B(·, w), β)`. -/
theorem swarmW13_part2C_symCapB_local_sign_eq
    (orient : SmoothOrientation4D M)
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (u : ClosedD2) (hu_lt : ‖(u : Euc 2)‖ < 1) (signPos : Bool)
    (β : Euc 2 → M) (y : Euc 2) :
    let p : SphereS2 := symCapBPoint u signPos
    let w : ClosedD2 := symSheetOffset hε0 hηM hεM signPos
    manifoldTransverseSign4D orient (sphereLocalCoreMap4D S.sphere p) β (sphereLocalCoord4D p) y =
      (if signPos then (1 : ℤ) else -1) *
        manifoldTransverseSign4D orient
          (fun x : Euc 2 => M_B.extMap (euc2ProdToEuc4 (x, w.1))) β u.1 y := by
  dsimp only
  set p : SphereS2 := symCapBPoint u signPos
  set w : ClosedD2 := symSheetOffset hε0 hηM hεM signPos
  let σ : ℝ := if signPos then 1 else -1
  let sFun : Euc 2 → ℝ := fun z => Real.sqrt (1 - (z 0 / 8) ^ 2 - (z 1 / 8) ^ 2)
  let τ : Euc 2 → Euc 2 := fun z =>
    WithLp.toLp 2 ![(z 0 / 8) / (1 + sFun z), σ * ((z 1 / 8) / (1 + sFun z))]
  have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 < 1 := by
    have h1 : ‖u.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg u.1]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  have hs_pos : 0 < sFun u.1 := Real.sqrt_pos.mpr (by nlinarith)
  have h1s_pos : 0 < 1 + sFun u.1 := by linarith
  have hp2_sgn : (0 ≤ p.1 2) ↔ signPos = true := by
    change 0 ≤ σ * sFun u.1 ↔ signPos = true
    cases signPos <;> simp [σ, hs_pos.le, not_le.mpr (neg_lt_zero.mpr hs_pos)]
  have hτ_u : τ u.1 = sphereLocalCoord4D p := by
    unfold sphereLocalCoord4D; cases signPos
    · have hneg : ¬ (0 ≤ p.1 2) := by rw [hp2_sgn]; decide
      simp only [hneg, ↓reduceIte, τ, σ, Bool.false_eq_true, neg_one_mul]
      ext i; fin_cases i <;> simp [p, symCapBPoint, sFun, sub_neg_eq_add]
    · have hpos : 0 ≤ p.1 2 := hp2_sgn.mpr rfl
      simp only [hpos, ↓reduceIte, τ, σ, one_mul]
      ext i; fin_cases i <;> simp [p, symCapBPoint, sFun]
  have hev : (fun x : Euc 2 => M_B.extMap (euc2ProdToEuc4 (x, w.1))) =ᶠ[𝓝 u.1]
      (sphereLocalCoreMap4D S.sphere p ∘ τ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu_lt)] with z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let zD : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr hz_lt.le⟩
    have hz_sq : z 0 ^ 2 + z 1 ^ 2 < 1 := by
      have h1 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
    have hsz_pos : 0 < sFun z := Real.sqrt_pos.mpr (by nlinarith)
    have hsp : (z 0 / 8) ^ 2 + (z 1 / 8) ^ 2 + (σ * sFun z) ^ 2 = 1 := by
      have hσ2 : σ ^ 2 = 1 := by cases signPos <;> simp [σ]
      rw [mul_pow, hσ2, one_mul, Real.sq_sqrt (by nlinarith)]; ring
    have hparam : sphereLocalParam4D p (τ z) = (symCapBPoint zD signPos).1 := by
      unfold sphereLocalParam4D; cases signPos
      · have hneg : ¬ (0 ≤ p.1 2) := by rw [hp2_sgn]; decide
        simp only [hneg, ↓reduceIte, τ, σ, Bool.false_eq_true, neg_one_mul]
        have heq := part2C_hemiMinusOr_stereo_inv (a := z 0 / 8) (b := z 1 / 8) (c := -sFun z)
          (by simpa [σ] using hsp) (by linarith)
        simpa [sub_neg_eq_add, symCapBPoint, zD, sFun] using heq
      · have hpos : 0 ≤ p.1 2 := hp2_sgn.mpr rfl
        simp only [hpos, ↓reduceIte, τ, σ, one_mul]
        have heq := part2C_hemiPlus_stereo_inv (a := z 0 / 8) (b := z 1 / 8) (c := sFun z)
          (by simpa [σ] using hsp) (by linarith)
        simpa [symCapBPoint, zD, sFun] using heq
    change M_B.extMap (euc2ProdToEuc4 (zD.1, w.1)) = S.sphere.extMap (sphereLocalParam4D p (τ z), (0 : Euc 2))
    rw [hparam]; change M_B.extMap (handleToEuc4 (zD, w)) = _
    rw [M_B.extMap_eq (zD, w)]
    have h0 : S.sphere.extMap ((symCapBPoint zD signPos).1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) =
        S.sphere.core (symCapBPoint zD signPos) := S.sphere.extMap_eq _ _
    exact (symCapBPoint_core_eq hε0 hηM hεM S zD signPos).symm.trans h0.symm
  let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hds := part2C_hasFDerivAt_capSqrt hu_sq
  have hd_den : HasFDerivAt (fun z => 1 + sFun z) _ u.1 := (hasFDerivAt_const (1 : ℝ) u.1).add hds
  have hd0 := part2C_hasFDerivAt_div (part2C_hasFDerivAt_div_const p0.hasFDerivAt 8) hd_den h1s_pos.ne'
  have hd1 := (part2C_hasFDerivAt_div (part2C_hasFDerivAt_div_const p1.hasFDerivAt 8) hd_den h1s_pos.ne').const_mul σ
  have hτ_fd : HasFDerivAt τ _ u.1 := part2C_hasFDerivAt_euc2_mk hd0 hd1
  set s := sFun u.1
  have hdet : LinearMap.det (fderiv ℝ τ u.1).toLinearMap =
      σ * ((1 / (64 * (1 + s) ^ 2)) + (u.1 0 ^ 2 + u.1 1 ^ 2) / (4096 * s * (1 + s) ^ 3)) := by
    rw [hτ_fd.fderiv, part2C_det_mkCLM2]
    change (((1 + s)⁻¹ * (8⁻¹ * 1) - (u.1 0 / 8 * ((1 + s) ^ 2)⁻¹) * (0 + (-(u.1 0 / (64 * s)) * 1 + -(u.1 1 / (64 * s)) * 0))) *
        (σ * ((1 + s)⁻¹ * (8⁻¹ * 1) - (u.1 1 / 8 * ((1 + s) ^ 2)⁻¹) * (0 + (-(u.1 0 / (64 * s)) * 0 + -(u.1 1 / (64 * s)) * 1)))) -
      (((1 + s)⁻¹ * (8⁻¹ * 0) - (u.1 0 / 8 * ((1 + s) ^ 2)⁻¹) * (0 + (-(u.1 0 / (64 * s)) * 0 + -(u.1 1 / (64 * s)) * 1))) *
        (σ * ((1 + s)⁻¹ * (8⁻¹ * 0) - (u.1 1 / 8 * ((1 + s) ^ 2)⁻¹) * (0 + (-(u.1 0 / (64 * s)) * 1 + -(u.1 1 / (64 * s)) * 0)))))) = _
    field_simp [hs_pos.ne', h1s_pos.ne']; ring
  have hpos_fac : 0 < (1 / (64 * (1 + s) ^ 2)) + (u.1 0 ^ 2 + u.1 1 ^ 2) / (4096 * s * (1 + s) ^ 3) := by positivity
  have hdet_ne : LinearMap.det (fderiv ℝ τ u.1).toLinearMap ≠ 0 := by
    rw [hdet]; cases signPos
    · simp only [σ, Bool.false_eq_true, ↓reduceIte, neg_one_mul]; linarith
    · simp only [σ, ↓reduceIte, one_mul]; linarith
  have hcomp := manifoldTransverseSign4D_comp_diffeo_left orient (β := β) (y := y)
    (hτ_u.symm ▸ part2C_sphereLocalCore_diffAt S.sphere p) hτ_fd.differentiableAt hdet_ne
  rw [← swarmW13_part2C_sign_congr_left orient hev, hτ_u, hdet] at hcomp
  have hsgn_eq : (if 0 < σ * ((1 / (64 * (1 + s) ^ 2)) + (u.1 0 ^ 2 + u.1 1 ^ 2) / (4096 * s * (1 + s) ^ 3))
      then (1 : ℤ) else -1) = if signPos then 1 else -1 := by
    cases signPos <;> simp only [σ, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
      split_ifs <;> first | rfl | linarith
  rw [hsgn_eq] at hcomp
  cases signPos <;> simp at hcomp ⊢ <;> omega

/-- **Globally Consistent Orientation Sign on Cap A (`sphereLocalCoreMap4D`, UNCONDITIONAL)**:
`(-1 if signPos else +1) * sign(M_A(·, w), β)`. -/
theorem swarmW13_part2C_symCapA_local_sign_eq
    (orient : SmoothOrientation4D M)
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (u : ClosedD2) (hu_lt : ‖(u : Euc 2)‖ < 1) (signPos : Bool)
    (β : Euc 2 → M) (y : Euc 2) :
    let p : SphereS2 := symCapAPoint u signPos
    let w : ClosedD2 := symSheetOffset hε0 hηM hεM signPos
    manifoldTransverseSign4D orient (sphereLocalCoreMap4D S.sphere p) β (sphereLocalCoord4D p) y =
      (if signPos then (-1 : ℤ) else 1) *
        manifoldTransverseSign4D orient
          (fun x : Euc 2 => M_A.extMap (euc2ProdToEuc4 (x, w.1))) β u.1 y := by
  dsimp only
  set p : SphereS2 := symCapAPoint u signPos
  set w : ClosedD2 := symSheetOffset hε0 hηM hεM signPos
  let σ : ℝ := if signPos then 1 else -1
  let δ : ℝ := if 0 ≤ p.1 2 then 1 else -1
  let sFun : Euc 2 → ℝ := fun z => Real.sqrt (1 - (z 0 / 8) ^ 2 - (z 1 / 8) ^ 2)
  let τ : Euc 2 → Euc 2 := fun z =>
    WithLp.toLp 2 ![(z 0 / 8) / (1 + δ * (z 1 / 8)), (δ * σ) * (sFun z / (1 + δ * (z 1 / 8)))]
  have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 < 1 := by
    have h1 : ‖u.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg u.1]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  have hu1_abs : |u.1 1| < 1 := lt_of_le_of_lt
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u.1 1) hu_lt
  have hs_pos : 0 < sFun u.1 := Real.sqrt_pos.mpr (by nlinarith)
  have h1d_pos : 0 < 1 + δ * (u.1 1 / 8) := by
    rcases abs_lt.mp hu1_abs with ⟨hlo, hhi⟩
    by_cases hp2 : 0 ≤ p.1 2 <;> simp [δ, hp2] <;> linarith
  have hτ_u : τ u.1 = sphereLocalCoord4D p := by
    unfold sphereLocalCoord4D
    by_cases hp2 : 0 ≤ p.1 2
    · simp only [hp2, ↓reduceIte, τ, δ, one_mul]
      ext i; fin_cases i
      · rfl
      · change σ * (sFun u.1 / (1 + u.1 1 / 8)) = (σ * sFun u.1) / (1 + u.1 1 / 8); ring
    · simp only [hp2, ↓reduceIte, τ, δ, neg_one_mul]
      ext i; fin_cases i
      · change (u.1 0 / 8) / (1 + -(u.1 1 / 8)) = (u.1 0 / 8) / (1 - u.1 1 / 8); ring
      · change (-σ) * (sFun u.1 / (1 + -(u.1 1 / 8))) = -((σ * sFun u.1) / (1 - u.1 1 / 8)); ring
  have hev : (fun x : Euc 2 => M_A.extMap (euc2ProdToEuc4 (x, w.1))) =ᶠ[𝓝 u.1]
      (sphereLocalCoreMap4D S.sphere p ∘ τ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu_lt)] with z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let zD : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr hz_lt.le⟩
    have hz_sq : z 0 ^ 2 + z 1 ^ 2 < 1 := by
      have h1 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
    have hz1_abs : |z 1| < 1 := lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 1) hz_lt
    rcases abs_lt.mp hz1_abs with ⟨hlo, hhi⟩
    have hsp : (z 0 / 8) ^ 2 + (σ * sFun z) ^ 2 + (z 1 / 8) ^ 2 = 1 := by
      have hσ2 : σ ^ 2 = 1 := by cases signPos <;> simp [σ]
      rw [mul_pow, hσ2, one_mul, Real.sq_sqrt (by nlinarith)]; ring
    have hparam : sphereLocalParam4D p (τ z) = (symCapAPoint zD signPos).1 := by
      unfold sphereLocalParam4D; by_cases hp2 : 0 ≤ p.1 2
      · simp only [hp2, ↓reduceIte, τ, δ, one_mul]
        have heq := part2C_hemiPlus_stereo_inv hsp (by linarith)
        have harg : (WithLp.toLp 2 ![(z 0 / 8) / (1 + z 1 / 8), σ * (sFun z / (1 + z 1 / 8))] : Euc 2) =
            WithLp.toLp 2 ![(z 0 / 8) / (1 + z 1 / 8), (σ * sFun z) / (1 + z 1 / 8)] := by
          ext j; fin_cases j <;> simp [mul_div_assoc]
        rw [harg]; simpa [symCapAPoint, zD, sFun, σ] using heq
      · simp only [hp2, ↓reduceIte, τ, δ, neg_one_mul]
        have heq := part2C_hemiMinusOr_stereo_inv hsp (by linarith)
        have harg : (WithLp.toLp 2 ![(z 0 / 8) / (1 + -(z 1 / 8)), (-σ) * (sFun z / (1 + -(z 1 / 8)))] : Euc 2) =
            WithLp.toLp 2 ![(z 0 / 8) / (1 - z 1 / 8), -((σ * sFun z) / (1 - z 1 / 8))] := by
          ext j; fin_cases j <;> simp [← sub_eq_add_neg]; ring
        rw [harg]; simpa [symCapAPoint, zD, sFun, σ] using heq
    change M_A.extMap (euc2ProdToEuc4 (zD.1, w.1)) = S.sphere.extMap (sphereLocalParam4D p (τ z), (0 : Euc 2))
    rw [hparam]; change M_A.extMap (handleToEuc4 (zD, w)) = _
    rw [M_A.extMap_eq (zD, w)]
    have h0 : S.sphere.extMap ((symCapAPoint zD signPos).1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) =
        S.sphere.core (symCapAPoint zD signPos) := S.sphere.extMap_eq _ _
    exact (symCapAPoint_core_eq hε0 hηM hεM S zD signPos).symm.trans h0.symm
  let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hds := part2C_hasFDerivAt_capSqrt hu_sq
  have hd_den : HasFDerivAt (fun z : Euc 2 => 1 + δ * (z 1 / 8)) ((δ / 8) • p1) u.1 := by
    have ht := (hasFDerivAt_const (1 : ℝ) u.1).add ((part2C_hasFDerivAt_div_const p1.hasFDerivAt 8).const_mul δ)
    have hL : (0 : Euc 2 →L[ℝ] ℝ) + δ • ((8 : ℝ)⁻¹ • p1) = (δ / 8) • p1 := by
      ext v; simp [smul_eq_mul]; ring
    rw [hL] at ht; exact ht
  have hd0 := part2C_hasFDerivAt_div (part2C_hasFDerivAt_div_const p0.hasFDerivAt 8) hd_den h1d_pos.ne'
  have hd1 := (part2C_hasFDerivAt_div hds hd_den h1d_pos.ne').const_mul (δ * σ)
  have hτ_fd : HasFDerivAt τ _ u.1 := part2C_hasFDerivAt_euc2_mk hd0 hd1
  set s := sFun u.1
  have hs_sq : s ^ 2 = 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 := Real.sq_sqrt (by nlinarith)
  have hδ_sq : δ ^ 2 = 1 := by by_cases hp2 : 0 ≤ p.1 2 <;> simp [δ, hp2]
  have hdet : LinearMap.det (fderiv ℝ τ u.1).toLinearMap =
      (-σ) / (64 * s * (1 + δ * (u.1 1 / 8)) ^ 2) := by
    rw [hτ_fd.fderiv, part2C_det_mkCLM2]
    set x := u.1 0; set y := u.1 1; set d := 1 + δ * (y / 8)
    have hs0 : s ≠ 0 := hs_pos.ne'
    have hd0' : d ≠ 0 := h1d_pos.ne'
    change ((d⁻¹ * (8⁻¹ * 1) - (x / 8 * (d ^ 2)⁻¹) * (δ / 8 * 0)) *
        ((δ * σ) * (d⁻¹ * (-(x / (64 * s)) * 0 + -(y / (64 * s)) * 1) - (s * (d ^ 2)⁻¹) * (δ / 8 * 1))) -
      (d⁻¹ * (8⁻¹ * 0) - (x / 8 * (d ^ 2)⁻¹) * (δ / 8 * 1)) *
        ((δ * σ) * (d⁻¹ * (-(x / (64 * s)) * 1 + -(y / (64 * s)) * 0) - (s * (d ^ 2)⁻¹) * (δ / 8 * 0)))) =
      (-σ) / (64 * s * d ^ 2)
    have hkey : (δ * σ) * (-((y / 8) * d) - δ * s ^ 2 - δ * (x / 8) ^ 2) = (-σ) * d := by
      dsimp only [d]; linear_combination (-(δ ^ 2 * σ)) * hs_sq + (-σ) * hδ_sq
    simp only [mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_sub]
    field_simp [hs0, hd0']
    linear_combination (64 : ℝ) * hkey
  have hpos_den : 0 < 64 * s * (1 + δ * (u.1 1 / 8)) ^ 2 := by positivity
  have hdet_ne : LinearMap.det (fderiv ℝ τ u.1).toLinearMap ≠ 0 := by
    rw [hdet]; refine div_ne_zero ?_ hpos_den.ne'
    cases signPos <;> simp [σ]
  have hcomp := manifoldTransverseSign4D_comp_diffeo_left orient (β := β) (y := y)
    (hτ_u.symm ▸ part2C_sphereLocalCore_diffAt S.sphere p) hτ_fd.differentiableAt hdet_ne
  rw [← swarmW13_part2C_sign_congr_left orient hev, hτ_u, hdet] at hcomp
  have hsgn_eq : (if 0 < (-σ) / (64 * s * (1 + δ * (u.1 1 / 8)) ^ 2) then (1 : ℤ) else -1) =
      if signPos then -1 else 1 := by
    cases signPos
    · have hp : 0 < (1 : ℝ) / (64 * s * (1 + δ * (u.1 1 / 8)) ^ 2) := div_pos zero_lt_one hpos_den
      simp only [σ, Bool.false_eq_true, ↓reduceIte, neg_neg, hp]
    · have hn : ¬ (0 < (-1 : ℝ) / (64 * s * (1 + δ * (u.1 1 / 8)) ^ 2)) :=
        not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hpos_den.le)
      simp only [σ, ↓reduceIte, hn]
  rw [hsgn_eq] at hcomp
  cases signPos <;> simp at hcomp ⊢ <;> omega

end CapDecompAndSigns

end Poincare4DModern.Core
