import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_A4_PreparedObstruction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3FineInput4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16UnconditionalProp16_1And16_2
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step34_CliffordDualsAndDET5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A4 Compiled Refutation of `P1AWhitneyCompletionHyp_prepared` and `P1AWhitneyCompletionHyp_fineTorus`

Using the universal structural obstruction `preparedStage3Output_disjoint_distinct_disc_cores`
from `BKKPR15_16_A4_PreparedObstruction4D.lean`, this file constructs a concrete, faithful,
immersion-regular, opposite-sign intersecting `ι = Fin 2` input
`a4WitnessDETInput δ : TwoScaleGenuineSmoothCInfDETInput (shellControlAt a4ShellRadius) δ ∅ (Fin 2)`
and matching `Stage3CassonGeometricData` (`a4WitnessCassonData`) on `Euc4` whose two framed discs
`(A.F 0).core` and `(A.F 1).core` intersect transversely at `xPosEuc4` (`+1`) and `xNegEuc4` (`-1`).

Evaluating either `P1AWhitneyCompletionHyp_prepared` or `P1AWhitneyCompletionHyp_fineTorus`
on `(constControlRadius 1 one_pos, a4WitnessDETInput _, a4WitnessCassonData _ _)` yields
`Q : P1APreparedStage3Output _ _` with `(Q.S.F' i).core = (A.F i).core`, contradicting
`preparedStage3Output_disjoint_distinct_disc_cores Q (by decide : (0 : Fin 2) ≠ 1)`.

Hence BOTH `P1AWhitneyCompletionHyp_prepared` AND `P1AWhitneyCompletionHyp_fineTorus` are
provably FALSE as typed!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section A4Refutation

/-! ### Part 1 — Standard Orientation & 4×4 Determinant Computations on `Euc4` -/

/-- Base chart sign of `Outer.SmoothOrientation.euclidean 4` at the identity chart and origin. -/
def a4Euc4Sign0 : ℤ :=
  (Outer.SmoothOrientation.euclidean 4).chartSign (OpenPartialHomeomorph.refl Euc4) 0

lemma a4Euc4Sign0_eq_pm_one : a4Euc4Sign0 = 1 ∨ a4Euc4Sign0 = -1 :=
  (Outer.SmoothOrientation.euclidean 4).chartSign_eq_pm_one
    (OpenPartialHomeomorph.refl Euc4) (IsManifold.chart_mem_maximalAtlas (0 : Euc4)) 0 trivial

/-- Canonical smooth orientation on `Euc4` normalized so `chartSign (chartAt Euc4 p) p = 1`. -/
def a4Euc4Orientation : SmoothOrientation4D Euc4 where
  chartSign e p := a4Euc4Sign0 * (Outer.SmoothOrientation.euclidean 4).chartSign e p
  chartSign_eq_pm_one e he p hp := by
    rcases a4Euc4Sign0_eq_pm_one with h0 | h0 <;>
      rcases (Outer.SmoothOrientation.euclidean 4).chartSign_eq_pm_one e he p hp with h1 | h1 <;>
      simp [h0, h1]
  chartSign_compat e₁ he₁ e₂ he₂ p hp₁ hp₂ := by
    rw [(Outer.SmoothOrientation.euclidean 4).chartSign_compat e₁ he₁ e₂ he₂ p hp₁ hp₂]
    ring
  chartSign_locallyConstant e he p hp := by
    filter_upwards [(Outer.SmoothOrientation.euclidean 4).chartSign_locallyConstant e he p hp] with q hq
    exact congrArg (a4Euc4Sign0 * ·) hq

lemma a4Euc4Orientation_chartAt_eq_one (p : Euc4) :
    a4Euc4Orientation.chartSign (chartAt Euc4 p) p = 1 := by
  have hlc : IsLocallyConstant (fun q : Euc4 =>
      (Outer.SmoothOrientation.euclidean 4).chartSign (OpenPartialHomeomorph.refl Euc4) q) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro q
    exact (Outer.SmoothOrientation.euclidean 4).chartSign_locallyConstant
      (OpenPartialHomeomorph.refl Euc4) (IsManifold.chart_mem_maximalAtlas (0 : Euc4)) q trivial
  have hconst : (Outer.SmoothOrientation.euclidean 4).chartSign (OpenPartialHomeomorph.refl Euc4) p =
      a4Euc4Sign0 := hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ p) (mem_univ 0)
  change a4Euc4Sign0 *
      (Outer.SmoothOrientation.euclidean 4).chartSign (OpenPartialHomeomorph.refl Euc4) p = 1
  rw [hconst]
  rcases a4Euc4Sign0_eq_pm_one with h0 | h0 <;> simp [h0]

private lemma a4_det_eq_matrix_det (L : Euc4 →L[ℝ] Euc4) :
    LinearMap.det L.toLinearMap =
      Matrix.det (Matrix.of fun i j : Fin 4 => ((L (EuclideanSpace.single j (1 : ℝ))) i : ℝ)) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h1 : LinearMap.det L.toLinearMap = Matrix.det (LinearMap.toMatrix b b L.toLinearMap) := by
    rw [LinearMap.det_toMatrix]
  rw [h1]
  congr 1

private lemma a4_fderiv_bentDiffeoEuc4_hasFDeriv (p : Euc4) :
    HasFDerivAt bentDiffeoEuc4
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4),
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4),
            EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) +
              (2 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4),
            EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4) +
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)])) p := by
  let c : Fin 4 → (Euc4 →L[ℝ] ℝ) := fun k => EuclideanSpace.proj (𝕜 := ℝ) k
  have heq : bentDiffeoEuc4 = fun z : Euc4 =>
      WithLp.toLp 2 (fun k : Fin 4 => ![z 0, z 1, z 2 + z 1 ^ 2 - 1 / 4, z 3 + z 0] k) := by
    funext z; ext k; fin_cases k <;> simp [bentDiffeoEuc4] <;> ring
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp p
    (hasFDerivAt_pi.mpr fun k => ?_)
  fin_cases k
  · exact (c 0).hasFDerivAt
  · exact (c 1).hasFDerivAt
  · have hsq : HasFDerivAt (fun z : Euc4 => z 1 ^ 2) ((2 * p 1) • c 1) p := by
      have hraw := ((c 1).hasFDerivAt (x := p)).pow 2
      have hder : ((2 : ℕ) • p 1 ^ (2 - 1)) • c 1 = (2 * p 1) • c 1 := by
        ext v; simp [c]
      exact hder ▸ hraw
    have hadd := ((c 2).hasFDerivAt (x := p)).add hsq
    have hsub := hadd.sub (hasFDerivAt_const (1 / 4 : ℝ) p)
    convert hsub using 1
    · funext z; rfl
    · simp [c]
  · exact ((c 3).hasFDerivAt (x := p)).add ((c 0).hasFDerivAt (x := p))

lemma a4_det_fderiv_bentDiffeoEuc4 (p : Euc4) :
    LinearMap.det (fderiv ℝ bentDiffeoEuc4 p).toLinearMap = 1 := by
  rw [(a4_fderiv_bentDiffeoEuc4_hasFDeriv p).fderiv, a4_det_eq_matrix_det]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, EuclideanSpace.single]

private lemma a4_fderiv_discCore0 (u : Euc 2) :
    HasFDerivAt (discCoreMap4D witnessDisc0)
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2),
            0, 0])) u := by
  let c : Fin 2 → (Euc 2 →L[ℝ] ℝ) := fun k => EuclideanSpace.proj (𝕜 := ℝ) k
  have heq : discCoreMap4D witnessDisc0 = fun w : Euc 2 =>
      WithLp.toLp 2 (fun k : Fin 4 => ![w 0, w 1, (0 : ℝ), (0 : ℝ)] k) := by
    funext w; ext k; fin_cases k <;> simp [discCoreMap4D, witnessDisc0, scaleNorm16CLE, euc2ProdToEuc4]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp u
    (hasFDerivAt_pi.mpr fun k => ?_)
  fin_cases k
  · exact (c 0).hasFDerivAt
  · exact (c 1).hasFDerivAt
  · exact hasFDerivAt_const (0 : ℝ) u
  · exact hasFDerivAt_const (0 : ℝ) u

private lemma a4_fderiv_discCore1 (u : Euc 2) :
    HasFDerivAt (discCoreMap4D witnessDisc1)
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2),
            (2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2),
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)])) u := by
  let c : Fin 2 → (Euc 2 →L[ℝ] ℝ) := fun k => EuclideanSpace.proj (𝕜 := ℝ) k
  have heq : discCoreMap4D witnessDisc1 = fun w : Euc 2 =>
      WithLp.toLp 2 (fun k : Fin 4 => ![w 0, w 1, w 1 ^ 2 - 1 / 4, w 0] k) := by
    funext w; ext k; fin_cases k <;>
      simp [discCoreMap4D, witnessDisc1, scaleNorm16CLE, bentDiffeoEuc4, euc2ProdToEuc4]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp u
    (hasFDerivAt_pi.mpr fun k => ?_)
  fin_cases k
  · exact (c 0).hasFDerivAt
  · exact (c 1).hasFDerivAt
  · have hsq : HasFDerivAt (fun w : Euc 2 => w 1 ^ 2) ((2 * u 1) • c 1) u := by
      have hraw := ((c 1).hasFDerivAt (x := u)).pow 2
      have hder : ((2 : ℕ) • u 1 ^ (2 - 1)) • c 1 = (2 * u 1) • c 1 := by
        ext v; simp [c]
      exact hder ▸ hraw
    convert hsq.sub (hasFDerivAt_const (1 / 4 : ℝ) u) using 1
    · funext w; rfl
    · simp [c]
  · exact (c 0).hasFDerivAt

private lemma a4_det_disc0_disc1 (u v : Euc 2) :
    LinearMap.det
      (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1) u v).toLinearMap =
      -(2 * v 1) := by
  rw [transverseDiffMap, (a4_fderiv_discCore0 u).fderiv, (a4_fderiv_discCore1 v).fderiv,
    a4_det_eq_matrix_det, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    projLeft, projRight, prodEucEquiv, EuclideanSpace.single]

lemma a4_disc0_disc1_sign_xPos :
    manifoldTransverseSign4D a4Euc4Orientation
      (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1) xPosEuc4.1 xPosEuc4.1 = 1 := by
  unfold manifoldTransverseSign4D; dsimp only
  rw [a4Euc4Orientation_chartAt_eq_one, one_mul]
  change transverseSign (show 2 + 2 = 4 by norm_num)
    (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1) xPosEuc4.1 xPosEuc4.1 = 1
  unfold transverseSign
  rw [a4_det_disc0_disc1]
  have hv : -(2 * xPosEuc4.1 1) = 1 := by simp [xPosEuc4]; ring
  rw [hv]; norm_num

lemma a4_disc0_disc1_sign_xNeg :
    manifoldTransverseSign4D a4Euc4Orientation
      (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1) xNegEuc4.1 xNegEuc4.1 = -1 := by
  unfold manifoldTransverseSign4D; dsimp only
  rw [a4Euc4Orientation_chartAt_eq_one, one_mul]
  change transverseSign (show 2 + 2 = 4 by norm_num)
    (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1) xNegEuc4.1 xNegEuc4.1 = -1
  unfold transverseSign
  rw [a4_det_disc0_disc1]
  have hv : -(2 * xNegEuc4.1 1) = -1 := by simp [xNegEuc4]
  rw [hv]; norm_num

lemma a4_disc1_disc0_sign_xPos :
    manifoldTransverseSign4D a4Euc4Orientation
      (discCoreMap4D witnessDisc1) (discCoreMap4D witnessDisc0) xPosEuc4.1 xPosEuc4.1 = 1 := by
  unfold manifoldTransverseSign4D; dsimp only
  rw [a4Euc4Orientation_chartAt_eq_one, one_mul]
  change transverseSign (show 2 + 2 = 4 by norm_num)
    (discCoreMap4D witnessDisc1) (discCoreMap4D witnessDisc0) xPosEuc4.1 xPosEuc4.1 = 1
  unfold transverseSign
  rw [det_transverseDiffMap_swap (show 2 + 2 = 4 by norm_num) (show 2 + 2 = 4 by norm_num),
    a4_det_disc0_disc1]
  have hv : (-1 : ℝ) ^ (2 * 2) * -(2 * xPosEuc4.1 1) = 1 := by simp [xPosEuc4]; ring
  rw [hv]; norm_num

lemma a4_disc1_disc0_sign_xNeg :
    manifoldTransverseSign4D a4Euc4Orientation
      (discCoreMap4D witnessDisc1) (discCoreMap4D witnessDisc0) xNegEuc4.1 xNegEuc4.1 = -1 := by
  unfold manifoldTransverseSign4D; dsimp only
  rw [a4Euc4Orientation_chartAt_eq_one, one_mul]
  change transverseSign (show 2 + 2 = 4 by norm_num)
    (discCoreMap4D witnessDisc1) (discCoreMap4D witnessDisc0) xNegEuc4.1 xNegEuc4.1 = -1
  unfold transverseSign
  rw [det_transverseDiffMap_swap (show 2 + 2 = 4 by norm_num) (show 2 + 2 = 4 by norm_num),
    a4_det_disc0_disc1]
  have hv : (-1 : ℝ) ^ (2 * 2) * -(2 * xNegEuc4.1 1) = -1 := by simp [xNegEuc4]; ring
  rw [hv]; norm_num

/-! ### Part 2 — Proper Boundary Disjointness for `witnessDisc` and `witnessBoundary` -/

private lemma a4_closedD2_coord_abs_le_one (u : ClosedD2) (k : Fin 2) : |(u : Euc 2) k| ≤ 1 := by
  have h1 : ‖(u : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 u
  have h2 := EuclideanSpace.norm_sq_eq (u : Euc 2)
  rw [Fin.sum_univ_two] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  have hsq : (u : Euc 2) k ^ 2 ≤ 1 := by
    fin_cases k
    · change (u : Euc 2) 0 ^ 2 ≤ 1
      nlinarith [h1, norm_nonneg (u : Euc 2), sq_nonneg ((u : Euc 2) 0), sq_nonneg ((u : Euc 2) 1)]
    · change (u : Euc 2) 1 ^ 2 ≤ 1
      nlinarith [h1, norm_nonneg (u : Euc 2), sq_nonneg ((u : Euc 2) 0), sq_nonneg ((u : Euc 2) 1)]
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg ((u : Euc 2) k)]

private lemma a4_sphereS2_coord_abs_le_one (x : SphereS2) (k : Fin 3) : |x.1 k| ≤ 1 := by
  have h1 : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
  simp only [Real.norm_eq_abs, sq_abs] at h1
  have hsq : x.1 k ^ 2 ≤ 1 := by
    fin_cases k
    · change x.1 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 2)]
    · change x.1 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 2)]
    · change x.1 2 ^ 2 ≤ 1; nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 2)]
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (x.1 k)]

lemma a4_witnessDisc_disjoint_bdy_ne (i j : Fin 2) (hij : i ≠ j) :
    Disjoint (Set.range (witnessDisc i).framing) (Set.range (witnessBoundary j).map) := by
  have h01 : Disjoint (Set.range witnessDisc0.framing) (Set.range witnessBoundary1.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have hq' : witnessDisc0.framing p = witnessBoundary1.map q := hq.symm
    have h2 : (1 / 16 : ℝ) * (p.2 : Euc 2) 0 =
        (q.1.1 : Euc 2) 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * (q.1.2 : Euc 2) 0 := by
      simpa [witnessDisc0, witnessBoundary1, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4,
        euc2ProdToEuc4] using congrArg (fun v : Euc4 => v 2) hq'
    have h3 : (1 / 16 : ℝ) * (p.2 : Euc 2) 1 =
        (q.1.1 : Euc 2) 0 + (1 / 16 : ℝ) * (q.1.2 : Euc 2) 1 := by
      simpa [witnessDisc0, witnessBoundary1, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4,
        euc2ProdToEuc4] using congrArg (fun v : Euc4 => v 3) hq'
    have hp0 := abs_le.mp (a4_closedD2_coord_abs_le_one p.2 0)
    have hp1 := abs_le.mp (a4_closedD2_coord_abs_le_one p.2 1)
    have hq0 := abs_le.mp (a4_closedD2_coord_abs_le_one q.1.2 0)
    have hq1 := abs_le.mp (a4_closedD2_coord_abs_le_one q.1.2 1)
    have hq_norm1 : (q.1.1 : Euc 2) 0 ^ 2 + (q.1.1 : Euc 2) 1 ^ 2 = 1 := by
      have h1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
      have hsq : ‖(q.1.1 : Euc 2)‖ ^ 2 = 1 := by rw [h1, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hq0_sq : (q.1.1 : Euc 2) 0 ^ 2 ≤ 1 / 64 := by nlinarith
    have hq1_sq : (q.1.1 : Euc 2) 1 ^ 2 ≤ 3 / 8 := by linarith
    linarith
  have h10 : Disjoint (Set.range witnessDisc1.framing) (Set.range witnessBoundary0.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have hq' : witnessDisc1.framing p = witnessBoundary0.map q := hq.symm
    have h0 : (p.1 : Euc 2) 0 = (q.1.1 : Euc 2) 0 := by
      simpa [witnessDisc1, witnessBoundary0, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4,
        euc2ProdToEuc4] using congrArg (fun v : Euc4 => v 0) hq'
    have h1 : (p.1 : Euc 2) 1 = (q.1.1 : Euc 2) 1 := by
      simpa [witnessDisc1, witnessBoundary0, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4,
        euc2ProdToEuc4] using congrArg (fun v : Euc4 => v 1) hq'
    have h2 : (p.1 : Euc 2) 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0 =
        (1 / 16 : ℝ) * (q.1.2 : Euc 2) 0 := by
      simpa [witnessDisc1, witnessBoundary0, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4,
        euc2ProdToEuc4] using congrArg (fun v : Euc4 => v 2) hq'
    have h3 : (p.1 : Euc 2) 0 + (1 / 16 : ℝ) * (p.2 : Euc 2) 1 =
        (1 / 16 : ℝ) * (q.1.2 : Euc 2) 1 := by
      simpa [witnessDisc1, witnessBoundary0, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4,
        euc2ProdToEuc4] using congrArg (fun v : Euc4 => v 3) hq'
    have hp0 := abs_le.mp (a4_closedD2_coord_abs_le_one p.2 0)
    have hp1 := abs_le.mp (a4_closedD2_coord_abs_le_one p.2 1)
    have hq0 := abs_le.mp (a4_closedD2_coord_abs_le_one q.1.2 0)
    have hq1 := abs_le.mp (a4_closedD2_coord_abs_le_one q.1.2 1)
    have hq_norm1 : (q.1.1 : Euc 2) 0 ^ 2 + (q.1.1 : Euc 2) 1 ^ 2 = 1 := by
      have hn : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
      have hsq : ‖(q.1.1 : Euc 2)‖ ^ 2 = 1 := by rw [hn, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    rw [h0] at h3; rw [h1] at h2
    have hq0_sq : (q.1.1 : Euc 2) 0 ^ 2 ≤ 1 / 64 := by nlinarith
    have hq1_sq : (q.1.1 : Euc 2) 1 ^ 2 ≤ 3 / 8 := by linarith
    linarith
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact h01
  · exact h10
  · exact False.elim (hij rfl)

lemma a4_witnessDisc_int_disjoint_bdy (i : Fin 2) :
    Disjoint ((witnessDisc i).framing '' handleInterior) (Set.range (witnessBoundary i).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp_int, rfl⟩ ⟨q, hq⟩
  have hpq : p = q.1 := by
    fin_cases i
    · exact isEmbedding_handleToEuc4.injective (scaleNorm16CLE.injective hq.symm)
    · exact isEmbedding_handleToEuc4.injective
        (scaleNorm16CLE.injective (bentDiffeoEuc4_injective hq.symm))
  have hlt : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp_int.1
  have heq : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  rw [hpq] at hlt
  linarith

/-! ### Part 3 — Immersion-Regular Thinned Dual Spheres `a4WitnessDual` -/

/-- Explicit smooth thickening `a4Dual0Ext ε : Euc 3 × Euc 2 → Euc4` matching `witnessDual0.core`
identically at `v = 0` for every `ε`. -/
def a4Dual0Ext (ε : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  WithLp.toLp 2 ![
    1 / 2 + dualBump (p.1 2) + (ε * p.2 0) * p.1 2,
    ε * p.2 1,
    (1 / 8 + (1 / 2 : ℝ) * (ε * p.2 0) * deriv dualBump (p.1 2)) * p.1 0,
    (1 / 8 + (1 / 2 : ℝ) * (ε * p.2 0) * deriv dualBump (p.1 2)) * p.1 1]

lemma a4_contDiff_a4Dual0Ext (ε : ℝ) : ContDiff ℝ ∞ (a4Dual0Ext ε) := by
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.1 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have hv : ∀ i : Fin 2, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.2 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hpi : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => fun i : Fin 4 =>
      ![1 / 2 + dualBump (p.1 2) + (ε * p.2 0) * p.1 2,
        ε * p.2 1,
        (1 / 8 + (1 / 2 : ℝ) * (ε * p.2 0) * deriv dualBump (p.1 2)) * p.1 0,
        (1 / 8 + (1 / 2 : ℝ) * (ε * p.2 0) * deriv dualBump (p.1 2)) * p.1 1] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (contDiff_const.add (contDiff_dualBump.comp (hx 2))).add
        ((contDiff_const.mul (hv 0)).mul (hx 2))
    · exact contDiff_const.mul (hv 1)
    · exact (contDiff_const.add ((contDiff_const.mul (contDiff_const.mul (hv 0))).mul
        (contDiff_deriv_dualBump.comp (hx 2)))).mul (hx 0)
    · exact (contDiff_const.add ((contDiff_const.mul (contDiff_const.mul (hv 0))).mul
        (contDiff_deriv_dualBump.comp (hx 2)))).mul (hx 1)
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

private lemma a4_dual0Ext_zero (ε : ℝ) (x : SphereS2) :
    a4Dual0Ext ε (x.1, 0) = witnessDual0.core x := by
  rw [witnessDual0_core_eq]
  ext k; fin_cases k <;> simp [a4Dual0Ext]

private lemma a4_dual0Ext_scale (ε : ℝ) (x : Euc 3) (v : Euc 2) :
    a4Dual0Ext ε (x, v) = a4Dual0Ext 1 (x, ε • v) := by
  ext k; fin_cases k <;> simp [a4Dual0Ext]

private def a4StereoProjPlus (x : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![x 0 / (1 + x 2), x 1 / (1 + x 2)]

private def a4StereoProjMinus (x : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![x 0 / (1 - x 2), -(x 1 / (1 - x 2))]

private lemma a4_stereoProjPlus_leftInv (u : Euc 2) :
    a4StereoProjPlus (sphereS2HemispherePlus u) = u := by
  have hden : stereoDenom u ≠ 0 := stereoDenom_ne_zero u
  have h1 : 1 + (sphereS2HemispherePlus u) 2 = 2 / stereoDenom u := by
    change 1 + (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = 2 / stereoDenom u
    dsimp [stereoDenom] at hden ⊢
    field_simp [hden]; ring
  ext k; fin_cases k
  · change (2 * u 0 / stereoDenom u) / (1 + (sphereS2HemispherePlus u) 2) = u 0
    rw [h1]; field_simp [hden]
  · change (2 * u 1 / stereoDenom u) / (1 + (sphereS2HemispherePlus u) 2) = u 1
    rw [h1]; field_simp [hden]

private lemma a4_stereoProjMinus_leftInv (u : Euc 2) :
    a4StereoProjMinus (sphereS2HemisphereMinusOriented u) = u := by
  have hden : stereoDenom (WithLp.toLp 2 ![u 0, -u 1] : Euc 2) = stereoDenom u := by
    simp [stereoDenom]
  have hden_ne : stereoDenom u ≠ 0 := stereoDenom_ne_zero u
  have h1 : 1 - (sphereS2HemisphereMinusOriented u) 2 = 2 / stereoDenom u := by
    change 1 - (u 0 ^ 2 + (-u 1) ^ 2 - 1) / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) = 2 / stereoDenom u
    rw [hden]; dsimp [stereoDenom] at hden_ne ⊢
    field_simp [hden_ne]; ring
  ext k; fin_cases k
  · change (2 * u 0 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1])) /
      (1 - (sphereS2HemisphereMinusOriented u) 2) = u 0
    rw [hden, h1]; field_simp [hden_ne]
  · change -((2 * (-u 1) / stereoDenom (WithLp.toLp 2 ![u 0, -u 1])) /
      (1 - (sphereS2HemisphereMinusOriented u) 2)) = u 1
    rw [hden, h1]; field_simp [hden_ne]

private lemma a4_contDiffAt_stereoProjPlus {x : Euc 3} (hx : 1 + x 2 ≠ 0) :
    ContDiffAt ℝ ∞ a4StereoProjPlus x := by
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun y : Euc 3 => y i) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hden : ContDiffAt ℝ ∞ (fun y : Euc 3 => 1 + y 2) x := contDiffAt_const.add (hc 2)
  have hpi : ContDiffAt ℝ ∞ (fun y : Euc 3 => fun k : Fin 2 =>
      ![y 0 / (1 + y 2), y 1 / (1 + y 2)] k) x := by
    refine contDiffAt_pi.mpr fun k => ?_
    fin_cases k
    · exact (hc 0).div hden hx
    · exact (hc 1).div hden hx
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp x hpi

private lemma a4_contDiffAt_stereoProjMinus {x : Euc 3} (hx : 1 - x 2 ≠ 0) :
    ContDiffAt ℝ ∞ a4StereoProjMinus x := by
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun y : Euc 3 => y i) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hden : ContDiffAt ℝ ∞ (fun y : Euc 3 => 1 - y 2) x := contDiffAt_const.sub (hc 2)
  have hpi : ContDiffAt ℝ ∞ (fun y : Euc 3 => fun k : Fin 2 =>
      ![y 0 / (1 - y 2), -(y 1 / (1 - y 2))] k) x := by
    refine contDiffAt_pi.mpr fun k => ?_
    fin_cases k
    · exact (hc 0).div hden hx
    · exact ((hc 1).div hden hx).neg
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp x hpi

private lemma a4_sphereParam_fderiv_inj_and_tang
    (σ : Euc 2 → Euc 3) (hσ_cd : ContDiff ℝ ∞ σ)
    (hσ_S2 : ∀ u, σ u ∈ SphereS2)
    (π : Euc 3 → Euc 2) (hπ_left : ∀ u, π (σ u) = u)
    (hπ_cd : ∀ u, ContDiffAt ℝ ∞ π (σ u)) (u : Euc 2) :
    Function.Injective (fderiv ℝ σ u) ∧
    ∀ h : Euc 2,
      (σ u 0) * ((fderiv ℝ σ u h) 0) + (σ u 1) * ((fderiv ℝ σ u h) 1) +
        (σ u 2) * ((fderiv ℝ σ u h) 2) = 0 := by
  have hdσ := (hσ_cd.differentiable (by simp) u).hasFDerivAt
  have hdπ := ((hπ_cd u).differentiableAt (by simp)).hasFDerivAt
  constructor
  · have hcomp := hdπ.comp u hdσ
    have hid : π ∘ σ = id := funext hπ_left
    rw [hid] at hcomp
    have heq := hcomp.unique (hasFDerivAt_id u)
    intro a b hab
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) heq
    have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, hab]
  · intro h
    let g : Euc 2 → ℝ := fun w => σ w 0 ^ 2 + σ w 1 ^ 2 + σ w 2 ^ 2
    have hg_const : g = fun _ => (1 : ℝ) := by
      funext w
      have h1 : ‖σ w‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp (hσ_S2 w), one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
      simpa [g, Real.norm_eq_abs, sq_abs] using h1
    have hcoord : ∀ k : Fin 3,
        HasFDerivAt (fun w : Euc 2 => σ w k)
          ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ σ u)) u := fun k =>
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := σ u)).comp u hdσ
    have hsq : ∀ k : Fin 3,
        HasFDerivAt (fun w : Euc 2 => σ w k ^ 2)
          ((2 * σ u k) • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ σ u))) u := fun k => by
      have hraw := (hcoord k).pow 2
      have hder : ((2 : ℕ) • σ u k ^ (2 - 1)) • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ σ u)) =
          (2 * σ u k) • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ σ u)) := by
        ext v; simp
      exact hder ▸ hraw
    have hg_deriv := ((hsq 0).add (hsq 1)).add (hsq 2)
    have hg_zero : HasFDerivAt g (0 : Euc 2 →L[ℝ] ℝ) u := by
      rw [hg_const]; exact hasFDerivAt_const (1 : ℝ) u
    have hEq := hg_deriv.unique hg_zero
    have heval := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L h) hEq
    change 2 * σ u 0 * (fderiv ℝ σ u h) 0 + 2 * σ u 1 * (fderiv ℝ σ u h) 1 +
      2 * σ u 2 * (fderiv ℝ σ u h) 2 = 0 at heval
    linarith

private lemma a4_dualParam_fderiv_bijective_at_zero
    (σ : Euc 2 → Euc 3) (hσ_cd : ContDiff ℝ ∞ σ)
    (hσ_S2 : ∀ u, σ u ∈ SphereS2)
    (π : Euc 3 → Euc 2) (hπ_left : ∀ u, π (σ u) = u)
    (hπ_cd : ∀ u, ContDiffAt ℝ ∞ π (σ u)) (u : Euc 2) :
    LinearMap.det
      (fderiv ℝ (fun z : Euc4 => a4Dual0Ext 1 (σ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (u, 0))).toLinearMap ≠ 0 := by
  let F : Euc4 → Euc4 := fun z => a4Dual0Ext 1 (σ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let p0 : Euc4 := euc2ProdToEuc4 (u, 0)
  let x : Euc 3 := σ u
  let dσ : Euc 2 →L[ℝ] Euc 3 := fderiv ℝ σ u
  let dφ : ℝ := deriv dualBump (x 2)
  have hS2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h1 : ‖x‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp (hσ_S2 u), one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  obtain ⟨hdσ_inj, hdσ_tang⟩ := a4_sphereParam_fderiv_inj_and_tang σ hσ_cd hσ_S2 π hπ_left hπ_cd u
  let pu : Euc4 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi
        ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4), EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)])
  let pv : Euc4 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi
        ![EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4), EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)])
  have hpu_eq : (fun z : Euc4 => (euc4ToEuc2Prod z).1) = pu := by
    funext z; ext k; fin_cases k <;> simp [euc4ToEuc2Prod, pu]
  have hpv_eq : (fun z : Euc4 => (euc4ToEuc2Prod z).2) = pv := by
    funext z; ext k; fin_cases k <;> simp [euc4ToEuc2Prod, pv]
  have hp0u : pu p0 = u := by ext k; fin_cases k <;> simp [pu, p0, euc2ProdToEuc4]
  have hp0v : pv p0 = 0 := by ext k; fin_cases k <;> simp [pv, p0, euc2ProdToEuc4]
  have hσ_u : HasFDerivAt (fun z : Euc4 => σ (pu z)) (dσ.comp pu) p0 := by
    have h1 : HasFDerivAt σ dσ (pu p0) := by
      rw [hp0u]; exact (hσ_cd.differentiable (by simp) u).hasFDerivAt
    exact h1.comp p0 pu.hasFDerivAt
  have hxk : ∀ k : Fin 3,
      HasFDerivAt (fun z : Euc4 => σ (pu z) k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (dσ.comp pu)) p0 := fun k => by
    change HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) k ∘ fun z : Euc4 => σ (pu z)) _ p0
    exact ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := σ (pu p0))).comp p0 hσ_u
  have hvk : ∀ k : Fin 2,
      HasFDerivAt (fun z : Euc4 => pv z k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp pv) p0 := fun k => by
    change HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) k ∘ pv) _ p0
    exact ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := pv p0)).comp p0 pv.hasFDerivAt
  have hdb_diff : DifferentiableAt ℝ dualBump (x 2) :=
    contDiff_dualBump.differentiable (by simp) (x 2)
  have hddb_diff : DifferentiableAt ℝ (deriv dualBump) (x 2) :=
    contDiff_deriv_dualBump.differentiable (by simp) (x 2)
  have hL0 : HasFDerivAt
      (fun z : Euc4 => 1 / 2 + dualBump (σ (pu z) 2) + (1 * pv z 0) * σ (pu z) 2)
      (dφ • ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (dσ.comp pu)) +
        (x 2) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pv)) p0 := by
    have ha : HasFDerivAt (fun z : Euc4 => dualBump (σ (pu z) 2))
        (dφ • ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (dσ.comp pu))) p0 := by
      have h1 : HasDerivAt dualBump dφ (σ (pu p0) 2) := by
        rw [hp0u]; exact hdb_diff.hasDerivAt
      change HasFDerivAt (dualBump ∘ fun z : Euc4 => σ (pu z) 2) _ p0
      exact h1.comp_hasFDerivAt p0 (hxk 2)
    have ha' : HasFDerivAt (fun z : Euc4 => 1 / 2 + dualBump (σ (pu z) 2))
        (dφ • ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (dσ.comp pu))) p0 := by
      convert (hasFDerivAt_const (1 / 2 : ℝ) p0).add ha using 1
      simp
    have hb : HasFDerivAt (fun z : Euc4 => (1 * pv z 0) * σ (pu z) 2)
        ((x 2) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pv)) p0 := by
      have hraw := ((hvk 0).const_mul (1 : ℝ)).mul (hxk 2)
      convert hraw using 1
      ext w
      simp [hp0u, hp0v, x]
    exact ha'.add hb
  have hL1 : HasFDerivAt (fun z : Euc4 => (1 : ℝ) * pv z 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp pv) p0 := by
    convert (hvk 1).const_mul (1 : ℝ) using 1
    ext w; simp
  have hfac : HasFDerivAt
      (fun z : Euc4 => (1 / 8 : ℝ) + (1 / 2 : ℝ) * (1 * pv z 0) * deriv dualBump (σ (pu z) 2))
      (((1 / 2 : ℝ) * dφ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pv)) p0 := by
    have hddb : HasFDerivAt (fun z : Euc4 => deriv dualBump (σ (pu z) 2))
        ((deriv (deriv dualBump) (x 2)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (dσ.comp pu))) p0 := by
      have h1 : HasDerivAt (deriv dualBump) (deriv (deriv dualBump) (x 2)) (σ (pu p0) 2) := by
        rw [hp0u]; exact hddb_diff.hasDerivAt
      change HasFDerivAt ((deriv dualBump) ∘ fun z : Euc4 => σ (pu z) 2) _ p0
      exact h1.comp_hasFDerivAt p0 (hxk 2)
    have hmul_raw := (((hvk 0).const_mul (1 : ℝ)).const_mul (1 / 2 : ℝ)).mul hddb
    have hmul : HasFDerivAt
        (fun z : Euc4 => (1 / 2 : ℝ) * (1 * pv z 0) * deriv dualBump (σ (pu z) 2))
        (((1 / 2 : ℝ) * dφ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pv)) p0 := by
      convert hmul_raw using 1
      ext w; simp [hp0u, hp0v, dφ, x]; ring
    convert (hasFDerivAt_const (1 / 8 : ℝ) p0).add hmul using 1
    simp
  have hL2 : HasFDerivAt
      (fun z : Euc4 => ((1 / 8 : ℝ) + (1 / 2 : ℝ) * (1 * pv z 0) * deriv dualBump (σ (pu z) 2)) *
        σ (pu z) 0)
      ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (dσ.comp pu)) +
        ((1 / 2 : ℝ) * dφ * x 0) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pv)) p0 := by
    have hraw := hfac.mul (hxk 0)
    convert hraw using 1
    ext w; simp [hp0u, hp0v, x]; ring
  have hL3 : HasFDerivAt
      (fun z : Euc4 => ((1 / 8 : ℝ) + (1 / 2 : ℝ) * (1 * pv z 0) * deriv dualBump (σ (pu z) 2)) *
        σ (pu z) 1)
      ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (dσ.comp pu)) +
        ((1 / 2 : ℝ) * dφ * x 1) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pv)) p0 := by
    have hraw := hfac.mul (hxk 1)
    convert hraw using 1
    ext w; simp [hp0u, hp0v, x]; ring
  let L : Euc4 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi
        ![dφ • ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (dσ.comp pu)) +
            (x 2) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pv),
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp pv,
          (1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (dσ.comp pu)) +
            ((1 / 2 : ℝ) * dφ * x 0) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pv),
          (1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (dσ.comp pu)) +
            ((1 / 2 : ℝ) * dφ * x 1) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pv)])
  have hF_deriv : HasFDerivAt F L p0 := by
    have hpu_z : ∀ z, (euc4ToEuc2Prod z).1 = pu z := fun z => congrFun hpu_eq z
    have hpv_z : ∀ z, (euc4ToEuc2Prod z).2 = pv z := fun z => congrFun hpv_eq z
    have hFeq : F = fun z : Euc4 => WithLp.toLp 2 (fun k : Fin 4 =>
        ![1 / 2 + dualBump (σ (pu z) 2) + (1 * pv z 0) * σ (pu z) 2,
          (1 : ℝ) * pv z 1,
          ((1 / 8 : ℝ) + (1 / 2 : ℝ) * (1 * pv z 0) * deriv dualBump (σ (pu z) 2)) * σ (pu z) 0,
          ((1 / 8 : ℝ) + (1 / 2 : ℝ) * (1 * pv z 0) * deriv dualBump (σ (pu z) 2)) * σ (pu z) 1] k) := by
      funext z; ext k; fin_cases k <;> simp [F, a4Dual0Ext, hpu_z, hpv_z]
    rw [hFeq]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp p0
      (hasFDerivAt_pi.mpr fun k => ?_)
    fin_cases k
    · exact hL0
    · exact hL1
    · exact hL2
    · exact hL3
  rw [hF_deriv.fderiv, det_ne_zero_iff_range_eq_top, LinearMap.range_eq_top]
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl]
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro h hh
  have hzero : L h = 0 := hh
  let hu : Euc 2 := pu h
  let hv : Euc 2 := pv h
  let w : Euc 3 := dσ hu
  have he0 : dφ * w 2 + x 2 * hv 0 = 0 := by
    have := congrArg (fun v : Euc4 => v 0) hzero
    simpa [L, hu, hv, w] using this
  have he1 : hv 1 = 0 := by
    have := congrArg (fun v : Euc4 => v 1) hzero
    simpa [L, hv] using this
  have he2 : (1 / 8 : ℝ) * w 0 + ((1 / 2 : ℝ) * dφ * x 0) * hv 0 = 0 := by
    have := congrArg (fun v : Euc4 => v 2) hzero
    simpa [L, hu, hv, w] using this
  have he3 : (1 / 8 : ℝ) * w 1 + ((1 / 2 : ℝ) * dφ * x 1) * hv 0 = 0 := by
    have := congrArg (fun v : Euc4 => v 3) hzero
    simpa [L, hu, hv, w] using this
  have htang : x 0 * w 0 + x 1 * w 1 + x 2 * w 2 = 0 := hdσ_tang hu
  have hw0 : w 0 = -4 * dφ * x 0 * hv 0 := by linarith
  have hw1 : w 1 = -4 * dφ * x 1 * hv 0 := by linarith
  have hsub : -4 * dφ * (x 0 ^ 2 + x 1 ^ 2) * hv 0 + x 2 * w 2 = 0 := by
    rw [hw0, hw1] at htang; linarith
  have hcoeff_pos : 0 < 4 * dφ ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2 := by
    by_cases hz : x 2 = 0
    · have h01 : x 0 ^ 2 + x 1 ^ 2 = 1 := by nlinarith only [hS2, hz]
      have hdφ_ne : dφ ≠ 0 := by
        change deriv dualBump (x 2) ≠ 0; rw [hz]; exact deriv_dualBump_zero_ne
      have hdφ_pos : 0 < dφ ^ 2 := sq_pos_of_ne_zero hdφ_ne
      nlinarith only [h01, hdφ_pos, hz]
    · have hz_pos : 0 < x 2 ^ 2 := sq_pos_of_ne_zero hz
      have hnn : 0 ≤ 4 * dφ ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by positivity
      linarith only [hz_pos, hnn]
  have hcomb : (4 * dφ ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2) * hv 0 = 0 := by
    calc (4 * dφ ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2) * hv 0
        = -(dφ * (-4 * dφ * (x 0 ^ 2 + x 1 ^ 2) * hv 0 + x 2 * w 2)) +
          x 2 * (dφ * w 2 + x 2 * hv 0) := by ring
      _ = 0 := by rw [hsub, he0]; ring
  have hhv0 : hv 0 = 0 := (mul_eq_zero.mp hcomb).resolve_left hcoeff_pos.ne'
  have hhw0 : w 0 = 0 := by rw [hhv0] at hw0; linarith
  have hhw1 : w 1 = 0 := by rw [hhv0] at hw1; linarith
  have hhw2 : w 2 = 0 := by
    rw [hhv0] at he0; rw [hhw0, hhw1] at htang
    by_cases hz : x 2 = 0
    · have hdφ_ne : dφ ≠ 0 := by
        change deriv dualBump (x 2) ≠ 0; rw [hz]; exact deriv_dualBump_zero_ne
      exact (mul_eq_zero.mp (by linarith : dφ * w 2 = 0)).resolve_left hdφ_ne
    · exact (mul_eq_zero.mp (by linarith : x 2 * w 2 = 0)).resolve_left hz
  have hw_zero : dσ hu = 0 := by ext k; fin_cases k <;> assumption
  have hhu_zero : hu = 0 := hdσ_inj (by rw [hw_zero, map_zero])
  ext k; fin_cases k
  · exact congrArg (fun a : Euc 2 => a 0) hhu_zero
  · exact congrArg (fun a : Euc 2 => a 1) hhu_zero
  · exact hhv0
  · exact he1

private lemma a4_witnessDual0_core_disjoint_bdy :
    Disjoint (Set.range witnessDual0.core)
      (Set.range witnessBoundary0.map ∪ Set.range witnessBoundary1.map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ (⟨q, hq⟩ | ⟨q, hq⟩)
  · have hq' : witnessDual0.core x = witnessBoundary0.map q := hq.symm
    rw [witnessDual0_core_eq] at hq'
    have h0 : 1 / 2 + dualBump (x.1 2) = (q.1.1 : Euc 2) 0 := by
      simpa [witnessBoundary0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun v : Euc4 => v 0) hq'
    have h1 : (0 : ℝ) = (q.1.1 : Euc 2) 1 := by
      simpa [witnessBoundary0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun v : Euc4 => v 1) hq'
    have h2 : (1 / 8 : ℝ) * x.1 0 = (1 / 16 : ℝ) * (q.1.2 : Euc 2) 0 := by
      simpa [witnessBoundary0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun v : Euc4 => v 2) hq'
    have h3 : (1 / 8 : ℝ) * x.1 1 = (1 / 16 : ℝ) * (q.1.2 : Euc 2) 1 := by
      simpa [witnessBoundary0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun v : Euc4 => v 3) hq'
    have hq_norm : (q.1.1 : Euc 2) 0 ^ 2 + (q.1.1 : Euc 2) 1 ^ 2 = 1 := by
      have hn : ‖(q.1.1 : Euc 2)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hdb_nn := dualBump_nonneg (x.1 2)
    have hq0_eq : (q.1.1 : Euc 2) 0 = 1 := by nlinarith
    have hdb_half : dualBump (x.1 2) = 1 / 2 := by linarith
    have hq2 := abs_le.mp (a4_closedD2_coord_abs_le_one q.1.2 0)
    have hq3 := abs_le.mp (a4_closedD2_coord_abs_le_one q.1.2 1)
    have hx0_sq : x.1 0 ^ 2 ≤ 1 / 4 := by nlinarith
    have hx1_sq : x.1 1 ^ 2 ≤ 1 / 4 := by nlinarith
    have hx_norm : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
      have hn : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hx2_sq : 1 / 2 ≤ x.1 2 ^ 2 := by linarith
    rcases le_or_gt (1 / 2 : ℝ) (x.1 2) with hge | hlt
    · rw [dualBump_eq_zero_of_ge hge] at hdb_half; norm_num at hdb_half
    · have hle : x.1 2 ≤ -1 / 2 := by nlinarith
      have hp : 0 < 1 / 2 - x.1 2 := by linarith
      have hge1 : 1 ≤ 1 / 2 - x.1 2 := by linarith
      have hinv : (1 / 2 - x.1 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
      have hdb_ge : 10 * Real.exp (-1) ≤ dualBump (x.1 2) := by
        have hdef : dualBump (x.1 2) = 10 * Real.exp (-((1 / 2 - x.1 2)⁻¹)) := by
          unfold dualBump expNegInvGlue; rw [ite_eq_right (not_le.mpr hp)]
        rw [hdef]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hexp_inv : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        have hsq : (1 / 2 : ℝ) ^ 2 ≤ Real.exp (-1 / 2) ^ 2 := by nlinarith
        have h2 : Real.exp (-1 / 2) ^ 2 = Real.exp (-1) := by
          rw [sq, ← Real.exp_add]; norm_num
        linarith
      linarith
  · have hq' : witnessDual0.core x = witnessBoundary1.map q := hq.symm
    rw [witnessDual0_core_eq] at hq'
    have h0 : 1 / 2 + dualBump (x.1 2) = (q.1.1 : Euc 2) 0 := by
      simpa [witnessBoundary1, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun v : Euc4 => v 0) hq'
    have h1 : (0 : ℝ) = (q.1.1 : Euc 2) 1 := by
      simpa [witnessBoundary1, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun v : Euc4 => v 1) hq'
    have h3 : (1 / 8 : ℝ) * x.1 1 = (q.1.1 : Euc 2) 0 + (1 / 16 : ℝ) * (q.1.2 : Euc 2) 1 := by
      simpa [witnessBoundary1, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun v : Euc4 => v 3) hq'
    have hq_norm : (q.1.1 : Euc 2) 0 ^ 2 + (q.1.1 : Euc 2) 1 ^ 2 = 1 := by
      have hn : ‖(q.1.1 : Euc 2)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hdb_nn := dualBump_nonneg (x.1 2)
    have hq0_eq : (q.1.1 : Euc 2) 0 = 1 := by nlinarith
    have hx1 := (abs_le.mp (a4_sphereS2_coord_abs_le_one x 1)).2
    have hq3 := (abs_le.mp (a4_closedD2_coord_abs_le_one q.1.2 1)).1
    linarith

private lemma a4_witnessDual1_core_disjoint_bdy :
    Disjoint (Set.range witnessDual1.core)
      (Set.range witnessBoundary0.map ∪ Set.range witnessBoundary1.map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ (⟨q, hq⟩ | ⟨q, hq⟩)
  · have hq' : witnessDual1.core x = witnessBoundary0.map q := hq.symm
    rw [witnessDual1_core_eq, witnessDual0_core_eq] at hq'
    have h3 : 1 / 2 + dualBump (x.1 2) + (1 / 8 : ℝ) * x.1 1 = (1 / 16 : ℝ) * (q.1.2 : Euc 2) 1 := by
      simpa [witnessBoundary0, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun v : Euc4 => v 3) hq'
    have hdb_nn := dualBump_nonneg (x.1 2)
    have hx1 := (abs_le.mp (a4_sphereS2_coord_abs_le_one x 1)).1
    have hq3 := (abs_le.mp (a4_closedD2_coord_abs_le_one q.1.2 1)).2
    linarith
  · have hq0 : witnessDual0.core x = witnessBoundary0.map q := bentDiffeoEuc4_injective hq.symm
    exact Set.disjoint_left.mp a4_witnessDual0_core_disjoint_bdy ⟨x, rfl⟩ (Or.inl ⟨q, hq0.symm⟩)

private lemma a4_exists_dualEps :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∀ (u : ClosedD2) (v : ClosedD2),
        LinearMap.det
          (fderiv ℝ (fun z : Euc4 => a4Dual0Ext 1 (sphereS2HemispherePlus (euc4ToEuc2Prod z).1,
            (euc4ToEuc2Prod z).2)) (euc2ProdToEuc4 (u.1, ε • v.1))).toLinearMap ≠ 0) ∧
      (∀ (u : ClosedD2) (v : ClosedD2),
        LinearMap.det
          (fderiv ℝ (fun z : Euc4 => a4Dual0Ext 1 (sphereS2HemisphereMinusOriented (euc4ToEuc2Prod z).1,
            (euc4ToEuc2Prod z).2)) (euc2ProdToEuc4 (u.1, ε • v.1))).toLinearMap ≠ 0) ∧
      (∀ (x : SphereS2) (v : ClosedD2),
        a4Dual0Ext ε (x.1, v.1) ∉ Set.range witnessBoundary0.map ∪ Set.range witnessBoundary1.map ∧
        bentDiffeoEuc4 (a4Dual0Ext ε (x.1, v.1)) ∉
          Set.range witnessBoundary0.map ∪ Set.range witnessBoundary1.map) := by
  have hcptD2 : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hcptS2 : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hcptAtt : CompactSpace attachingRegion := by
    have hsub : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hsub.isCompact
  have hB_closed : IsClosed (Set.range witnessBoundary0.map ∪ Set.range witnessBoundary1.map) :=
    (isCompact_range witnessBoundary0.isEmbedding.continuous).isClosed.union
      (isCompact_range witnessBoundary1.isEmbedding.continuous).isClosed
  have hdet_cont : Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
    have hEq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
        fun L => Matrix.det (fun i j : Fin 4 => (L (EuclideanSpace.single j (1 : ℝ))) i) :=
      funext a4_det_eq_matrix_det
    rw [hEq]
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.single j (1 : ℝ))).continuous)
  have htube_open : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X]
      (U : Set (X × Euc 2)), IsOpen U → (∀ x : X, (x, (0 : Euc 2)) ∈ U) →
      ∃ r : ℝ, 0 < r ∧ ∀ (x : X) (v : Euc 2), ‖v‖ ≤ r → (x, v) ∈ U := by
    intro X _ _ U hU_open hU0
    have hrad : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
        ∃ δ : ℝ, 0 < δ ∧ W ×ˢ Metric.ball (0 : Euc 2) δ ⊆ U := fun x => by
      obtain ⟨W, V, hWo, hVo, hxW, h0V, hWV⟩ := isOpen_prod_iff.mp hU_open x 0 (hU0 x)
      obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp hVo 0 h0V
      exact ⟨W, hWo, hxW, δ, hδ, (Set.prod_mono_right hBδ).trans hWV⟩
    choose W hWo hxW δ hδ hsub using hrad
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover W hWo
      (fun x _ => mem_iUnion.mpr ⟨x, hxW x⟩)
    by_cases hFe : F.Nonempty
    · refine ⟨(F.inf' hFe δ) / 2, half_pos ((Finset.lt_inf'_iff hFe).mpr fun x _ => hδ x), ?_⟩
      intro x v hv
      rcases mem_iUnion₂.mp (hF (mem_univ x)) with ⟨x₀, hx₀F, hxW₀⟩
      have hle : F.inf' hFe δ ≤ δ x₀ := Finset.inf'_le δ hx₀F
      have hv_ball : v ∈ Metric.ball (0 : Euc 2) (δ x₀) := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [hδ x₀]
      exact hsub x₀ ⟨hxW₀, hv_ball⟩
    · refine ⟨1, zero_lt_one, fun x _ _ => ?_⟩
      rcases mem_iUnion₂.mp (hF (mem_univ x)) with ⟨x₀, hx₀F, _⟩
      exact False.elim (hFe ⟨x₀, hx₀F⟩)
  -- Tube 1: positive hemisphere `F_plus`
  let Fp : Euc4 → Euc4 := fun z =>
    a4Dual0Ext 1 (sphereS2HemispherePlus (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hFp_cd : ContDiff ℝ ∞ Fp :=
    (a4_contDiff_a4Dual0Ext 1).comp
      ((contDiff_sphereS2HemispherePlus.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).prodMk
        (contDiff_snd.comp contDiff_euc4ToEuc2Prod))
  let Up : Set (ClosedD2 × Euc 2) :=
    {p | LinearMap.det (fderiv ℝ Fp (euc2ProdToEuc4 (p.1.1, p.2))).toLinearMap ≠ 0}
  have hUp_open : IsOpen Up := by
    have hcont : Continuous (fun p : ClosedD2 × Euc 2 =>
        LinearMap.det (fderiv ℝ Fp (euc2ProdToEuc4 (p.1.1, p.2))).toLinearMap) :=
      hdet_cont.comp (((hFp_cd.continuous_fderiv (by simp)).comp
        (contDiff_euc2ProdToEuc4.continuous.comp
          (continuous_subtype_val.prodMap continuous_id))))
    exact isOpen_ne.preimage hcont
  obtain ⟨rp, hrp_pos, hrp⟩ := htube_open (X := ↥ClosedD2) Up hUp_open (fun (u : ClosedD2) =>
    a4_dualParam_fderiv_bijective_at_zero sphereS2HemispherePlus contDiff_sphereS2HemispherePlus
      sphereS2HemispherePlus_mem_sphere a4StereoProjPlus a4_stereoProjPlus_leftInv
      (fun w => a4_contDiffAt_stereoProjPlus (by
        change 1 + (1 - w 0 ^ 2 - w 1 ^ 2) / stereoDenom w ≠ 0
        have hden := stereoDenom_pos w
        have h1 : 1 + (1 - w 0 ^ 2 - w 1 ^ 2) / stereoDenom w = 2 / stereoDenom w := by
          dsimp [stereoDenom] at hden ⊢; field_simp [hden.ne']; ring
        rw [h1]; exact div_ne_zero two_ne_zero hden.ne')) u.1)
  -- Tube 2: southern hemisphere `F_minus`
  let Fm : Euc4 → Euc4 := fun z =>
    a4Dual0Ext 1 (sphereS2HemisphereMinusOriented (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hFm_cd : ContDiff ℝ ∞ Fm :=
    (a4_contDiff_a4Dual0Ext 1).comp
      ((contDiff_sphereS2HemisphereMinusOriented.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).prodMk
        (contDiff_snd.comp contDiff_euc4ToEuc2Prod))
  let Um : Set (ClosedD2 × Euc 2) :=
    {p | LinearMap.det (fderiv ℝ Fm (euc2ProdToEuc4 (p.1.1, p.2))).toLinearMap ≠ 0}
  have hUm_open : IsOpen Um := by
    have hcont : Continuous (fun p : ClosedD2 × Euc 2 =>
        LinearMap.det (fderiv ℝ Fm (euc2ProdToEuc4 (p.1.1, p.2))).toLinearMap) :=
      hdet_cont.comp (((hFm_cd.continuous_fderiv (by simp)).comp
        (contDiff_euc2ProdToEuc4.continuous.comp
          (continuous_subtype_val.prodMap continuous_id))))
    exact isOpen_ne.preimage hcont
  obtain ⟨rm, hrm_pos, hrm⟩ := htube_open Um hUm_open (fun u =>
    a4_dualParam_fderiv_bijective_at_zero sphereS2HemisphereMinusOriented
      contDiff_sphereS2HemisphereMinusOriented sphereS2HemisphereMinusOriented_mem_sphere
      a4StereoProjMinus a4_stereoProjMinus_leftInv
      (fun w => a4_contDiffAt_stereoProjMinus (by
        have hden := stereoDenom_pos w
        have hden_eq : stereoDenom (WithLp.toLp 2 ![w 0, -w 1] : Euc 2) = stereoDenom w := by
          simp [stereoDenom]
        have h1 : 1 - (sphereS2HemisphereMinusOriented w) 2 = 2 / stereoDenom w := by
          change 1 - (w 0 ^ 2 + (-w 1) ^ 2 - 1) / stereoDenom (WithLp.toLp 2 ![w 0, -w 1]) = 2 / stereoDenom w
          rw [hden_eq]; dsimp [stereoDenom] at hden ⊢; field_simp [hden.ne']; ring
        rw [h1]; exact div_ne_zero two_ne_zero hden.ne')) u.1)
  -- Tube 3: boundary disjointness of `a4Dual0Ext 1` and `bentDiffeoEuc4 ∘ a4Dual0Ext 1`
  let Ub : Set (SphereS2 × Euc 2) :=
    {p | a4Dual0Ext 1 (p.1.1, p.2) ∉ Set.range witnessBoundary0.map ∪ Set.range witnessBoundary1.map ∧
         bentDiffeoEuc4 (a4Dual0Ext 1 (p.1.1, p.2)) ∉
           Set.range witnessBoundary0.map ∪ Set.range witnessBoundary1.map}
  have hUb_open : IsOpen Ub := by
    have hc1 : Continuous (fun p : SphereS2 × Euc 2 => a4Dual0Ext 1 (p.1.1, p.2)) :=
      (a4_contDiff_a4Dual0Ext 1).continuous.comp (continuous_subtype_val.prodMap continuous_id)
    exact (hB_closed.isOpen_compl.preimage hc1).inter
      (hB_closed.isOpen_compl.preimage (contDiff_bentDiffeoEuc4.continuous.comp hc1))
  obtain ⟨rb, hrb_pos, hrb⟩ := htube_open Ub hUb_open (fun x => by
    refine ⟨?_, ?_⟩
    · rw [a4_dual0Ext_zero]
      exact Set.disjoint_left.mp a4_witnessDual0_core_disjoint_bdy ⟨x, rfl⟩
    · rw [a4_dual0Ext_zero]
      exact Set.disjoint_left.mp a4_witnessDual1_core_disjoint_bdy ⟨x, rfl⟩)
  let ε : ℝ := min (min rp rm) (min rb 1)
  have hε_pos : 0 < ε := lt_min (lt_min hrp_pos hrm_pos) (lt_min hrb_pos zero_lt_one)
  have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hεv : ∀ v : ClosedD2, ‖ε • (v : Euc 2)‖ ≤ ε := fun v => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    exact mul_le_of_le_one_right hε_pos.le (norm_le_one_of_closedD2 v)
  refine ⟨ε, hε_pos, hε_le1, ?_, ?_, ?_⟩
  · intro u v
    exact hrp u (ε • v.1) ((hεv v).trans ((min_le_left _ _).trans (min_le_left _ _)))
  · intro u v
    exact hrm u (ε • v.1) ((hεv v).trans ((min_le_left _ _).trans (min_le_right _ _)))
  · intro x v
    rw [a4_dual0Ext_scale]
    exact hrb x (ε • v.1) ((hεv v).trans ((min_le_right _ _).trans (min_le_left _ _)))

def a4DualEps : ℝ := Classical.choose a4_exists_dualEps

lemma a4DualEps_pos : 0 < a4DualEps := (Classical.choose_spec a4_exists_dualEps).1

private lemma a4_sphereLocalCoord4D_mem_closedD2 (x : SphereS2) :
    sphereLocalCoord4D x ∈ ClosedD2 := by
  have hS2 : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h1 : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  rw [ClosedD2, mem_closedBall_zero_iff]
  unfold sphereLocalCoord4D
  split_ifs with h
  · have hpos : 0 < 1 + x.1 2 := by linarith
    have hsq : ‖(WithLp.toLp 2 ![x.1 0 / (1 + x.1 2), x.1 1 / (1 + x.1 2)] : Euc 2)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hpos)]
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![x.1 0 / (1 + x.1 2), x.1 1 / (1 + x.1 2)] : Euc 2)]
  · have hpos : 0 < 1 - x.1 2 := by linarith
    have hsq : ‖(WithLp.toLp 2 ![x.1 0 / (1 - x.1 2), -(x.1 1 / (1 - x.1 2))] : Euc 2)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, neg_sq]
      rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hpos)]
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![x.1 0 / (1 - x.1 2), -(x.1 1 / (1 - x.1 2))] : Euc 2)]

private lemma a4_dual0_bijective_fderiv (x : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (fun z : Euc4 => a4Dual0Ext a4DualEps
        (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  let S : Euc4 ≃L[ℝ] Euc4 :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun z => WithLp.toLp 2 ![z 0, z 1, a4DualEps * z 2, a4DualEps * z 3]
        invFun := fun z => WithLp.toLp 2 ![z 0, z 1, a4DualEps⁻¹ * z 2, a4DualEps⁻¹ * z 3]
        left_inv := fun z => by
          ext k; fin_cases k <;> simp [inv_mul_cancel_left₀ a4DualEps_pos.ne']
        right_inv := fun z => by
          ext k; fin_cases k <;> simp [mul_inv_cancel_left₀ a4DualEps_pos.ne']
        map_add' := fun a b => by ext k; fin_cases k <;> simp <;> ring
        map_smul' := fun c a => by ext k; fin_cases k <;> simp <;> ring }
  let uCl : ClosedD2 := ⟨sphereLocalCoord4D x, a4_sphereLocalCoord4D_mem_closedD2 x⟩
  have hS_pt : S (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)) =
      euc2ProdToEuc4 (uCl.1, a4DualEps • v.1) := by
    ext k; fin_cases k <;> simp [S, uCl, euc2ProdToEuc4]
  let F1 : Euc4 → Euc4 := fun z =>
    a4Dual0Ext 1 (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hcomp_eq : (fun z : Euc4 => a4Dual0Ext a4DualEps
      (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) = F1 ∘ S := by
    funext z
    change a4Dual0Ext a4DualEps (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) =
      a4Dual0Ext 1 (sphereLocalParam4D x (euc4ToEuc2Prod (S z)).1, (euc4ToEuc2Prod (S z)).2)
    rw [a4_dual0Ext_scale]
    have h1 : (euc4ToEuc2Prod z).1 = (euc4ToEuc2Prod (S z)).1 := by
      ext k; fin_cases k <;> simp [S, euc4ToEuc2Prod]
    have h2 : a4DualEps • (euc4ToEuc2Prod z).2 = (euc4ToEuc2Prod (S z)).2 := by
      ext k; fin_cases k <;> simp [S, euc4ToEuc2Prod]
    rw [h1, h2]
  have hF1_cd : ContDiff ℝ ∞ F1 := by
    have hσ_cd : ContDiff ℝ ∞ (sphereLocalParam4D x) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinusOriented
    exact (a4_contDiff_a4Dual0Ext 1).comp
      ((hσ_cd.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).prodMk
        (contDiff_snd.comp contDiff_euc4ToEuc2Prod))
  have hd1 := (hF1_cd.differentiable (by simp) (S (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))).hasFDerivAt
  have hdS := S.toContinuousLinearMap.hasFDerivAt (x := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))
  rw [hcomp_eq, (hd1.comp _ hdS).fderiv]
  have hdet_ne : LinearMap.det (fderiv ℝ F1 (S (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))).toLinearMap ≠ 0 := by
    rw [hS_pt]
    unfold F1 sphereLocalParam4D
    split_ifs with hx
    · exact (Classical.choose_spec a4_exists_dualEps).2.2.1 uCl v
    · exact (Classical.choose_spec a4_exists_dualEps).2.2.2.1 uCl v
  have hF1_surj : Function.Surjective (fderiv ℝ F1 (S (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))).toLinearMap := by
    rw [← LinearMap.range_eq_top]
    exact (det_ne_zero_iff_range_eq_top _).mp hdet_ne
  have hF1_bij : Function.Bijective (fderiv ℝ F1 (S (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) :=
    ⟨LinearMap.injective_iff_surjective.mpr hF1_surj, hF1_surj⟩
  exact hF1_bij.comp S.bijective

private lemma a4_sphereLocalParam4D_of_stereoProj (x₀ : SphereS2) (x : SphereS2)
    (hx : if 0 ≤ x₀.1 2 then 1 + x.1 2 ≠ 0 else 1 - x.1 2 ≠ 0) :
    sphereLocalParam4D x₀ (if 0 ≤ x₀.1 2 then a4StereoProjPlus x.1 else a4StereoProjMinus x.1) = x.1 := by
  have hS2 : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h1 : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  unfold sphereLocalParam4D
  split_ifs with h0
  · rw [ite_eq_left h0] at hx
    have hden : stereoDenom (a4StereoProjPlus x.1) = 2 / (1 + x.1 2) := by
      simp only [stereoDenom, a4StereoProjPlus, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 - x.1 2 ^ 2 := by linarith
      field_simp [hx]; nlinarith
    ext k; fin_cases k
    · change 2 * (x.1 0 / (1 + x.1 2)) / stereoDenom (a4StereoProjPlus x.1) = x.1 0
      rw [hden]; field_simp [hx]
    · change 2 * (x.1 1 / (1 + x.1 2)) / stereoDenom (a4StereoProjPlus x.1) = x.1 1
      rw [hden]; field_simp [hx]
    · change (1 - (x.1 0 / (1 + x.1 2)) ^ 2 - (x.1 1 / (1 + x.1 2)) ^ 2) /
        stereoDenom (a4StereoProjPlus x.1) = x.1 2
      rw [hden]; field_simp [hx]; nlinarith
  · rw [ite_eq_right h0] at hx
    have hden : stereoDenom (WithLp.toLp 2 ![(a4StereoProjMinus x.1) 0, -((a4StereoProjMinus x.1) 1)]) =
        2 / (1 - x.1 2) := by
      simp only [stereoDenom, a4StereoProjMinus, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, neg_neg]
      field_simp [hx]; nlinarith
    ext k; fin_cases k
    · change 2 * (x.1 0 / (1 - x.1 2)) /
        stereoDenom (WithLp.toLp 2 ![(a4StereoProjMinus x.1) 0, -((a4StereoProjMinus x.1) 1)]) = x.1 0
      rw [hden]; field_simp [hx]
    · change 2 * (-(-(x.1 1 / (1 - x.1 2)))) /
        stereoDenom (WithLp.toLp 2 ![(a4StereoProjMinus x.1) 0, -((a4StereoProjMinus x.1) 1)]) = x.1 1
      rw [hden]; field_simp [hx]
    · change ((x.1 0 / (1 - x.1 2)) ^ 2 + (-(-(x.1 1 / (1 - x.1 2)))) ^ 2 - 1) /
        stereoDenom (WithLp.toLp 2 ![(a4StereoProjMinus x.1) 0, -((a4StereoProjMinus x.1) 1)]) = x.1 2
      rw [hden]; field_simp [hx]; nlinarith

/-- Immersion-regular thinned `C^∞` framed dual 2-sphere `i = 0` on `Euc4` with identical core to
`witnessDual0`, disjoint from all boundaries, and bijective 4D differential everywhere! -/
def a4WitnessDual0 : CInfFramedSphere Euc4 (∅ : Set Euc4) where
  framing := ⟨fun p => a4Dual0Ext a4DualEps (p.1.1, p.2.1),
    (a4_contDiff_a4Dual0Ext a4DualEps).continuous.comp
      (continuous_subtype_val.prodMap continuous_subtype_val)⟩
  disjoint_K := disjoint_empty _
  locally_injective p := by
    rcases p with ⟨x₀, v₀⟩
    let F : Euc4 → Euc4 := fun z =>
      a4Dual0Ext a4DualEps (sphereLocalParam4D x₀ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    have hσ_cd : ContDiff ℝ ∞ (sphereLocalParam4D x₀) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinusOriented
    have hF_cd : ContDiff ℝ ∞ F :=
      (a4_contDiff_a4Dual0Ext a4DualEps).comp
        ((hσ_cd.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).prodMk
          (contDiff_snd.comp contDiff_euc4ToEuc2Prod))
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x₀, v₀.1)
    have hbij := a4_dual0_bijective_fderiv x₀ v₀
    let eL : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ F z₀).toLinearMap hbij).toContinuousLinearEquiv
    have hStrict : HasStrictFDerivAt F (eL : Euc4 →L[ℝ] Euc4) z₀ := by
      have hs := (hF_cd.contDiffAt (x := z₀)).hasStrictFDerivAt_fderiv (by simp)
      have heq : (eL : Euc4 →L[ℝ] Euc4) = fderiv ℝ F z₀ := by ext w; rfl
      rw [heq]; exact hs
    let Φ := hStrict.toOpenPartialHomeomorph F
    let π : Euc 3 → Euc 2 := fun y => if 0 ≤ x₀.1 2 then a4StereoProjPlus y else a4StereoProjMinus y
    let H : Set SphereS2 :=
      {x : SphereS2 | if 0 ≤ x₀.1 2 then 1 + x.1 2 ≠ 0 else 1 - x.1 2 ≠ 0}
    have hH_open : IsOpen H := by
      dsimp [H]; split_ifs
      · exact isOpen_ne.preimage (continuous_const.add
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val))
      · exact isOpen_ne.preimage (continuous_const.sub
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val))
    have hx₀H : x₀ ∈ H := by
      dsimp [H]; split_ifs with h0
      · linarith
      · linarith
    have hπ_contOn : ContinuousOn (fun x : SphereS2 => π x.1) H := by
      intro x hx
      dsimp [π, H] at hx ⊢
      split_ifs with h0
      · rw [ite_eq_left h0] at hx
        exact ((a4_contDiffAt_stereoProjPlus hx).continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
      · rw [ite_eq_right h0] at hx
        exact ((a4_contDiffAt_stereoProjMinus hx).continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
    let ψ : SphereS2 × ClosedD2 → Euc4 := fun q => euc2ProdToEuc4 (π q.1.1, q.2.1)
    have hψ_pt : ψ (x₀, v₀) = z₀ := by
      dsimp [ψ, z₀, π, sphereLocalCoord4D]
      split_ifs <;> rfl
    have hψ_contAt : ContinuousAt ψ (x₀, v₀) := by
      have h1 : ContinuousAt (fun q : SphereS2 × ClosedD2 => π q.1.1) (x₀, v₀) := by
        have hπ₀ : ContinuousAt (fun x : SphereS2 => π x.1) x₀ :=
          hπ_contOn.continuousAt (hH_open.mem_nhds hx₀H)
        exact ContinuousAt.comp (g := fun x : SphereS2 => π x.1) (f := Prod.fst) hπ₀
          (continuous_fst (X := SphereS2) (Y := ClosedD2)).continuousAt
      exact contDiff_euc2ProdToEuc4.continuous.continuousAt.comp
        (h1.prodMk (continuous_subtype_val.continuousAt.comp continuous_snd.continuousAt))
    let U : Set (SphereS2 × ClosedD2) := (H ×ˢ Set.univ) ∩ (ψ ⁻¹' Φ.source)
    have hU_mem : U ∈ 𝓝 (x₀, v₀) :=
      Filter.inter_mem
        ((hH_open.prod isOpen_univ).mem_nhds ⟨hx₀H, trivial⟩)
        (hψ_contAt.preimage_mem_nhds (Φ.open_source.mem_nhds
          (hψ_pt.symm ▸ hStrict.mem_toOpenPartialHomeomorph_source)))
    refine ⟨U, hU_mem, fun a ha b hb hEq => ?_⟩
    have hFa : F (ψ a) = a4Dual0Ext a4DualEps (a.1.1, a.2.1) := by
      dsimp [F, ψ, π]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact congrArg (fun y => a4Dual0Ext a4DualEps (y, a.2.1))
        (a4_sphereLocalParam4D_of_stereoProj x₀ a.1 ha.1.1)
    have hFb : F (ψ b) = a4Dual0Ext a4DualEps (b.1.1, b.2.1) := by
      dsimp [F, ψ, π]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact congrArg (fun y => a4Dual0Ext a4DualEps (y, b.2.1))
        (a4_sphereLocalParam4D_of_stereoProj x₀ b.1 hb.1.1)
    have hψ_eq : ψ a = ψ b := Φ.injOn ha.2 hb.2 (by
      change F (ψ a) = F (ψ b); rw [hFa, hFb]; exact hEq)
    have hpair : (π a.1.1, a.2.1) = (π b.1.1, b.2.1) := by
      have := congrArg euc4ToEuc2Prod hψ_eq
      simpa [ψ] using this
    have hx_eq : a.1 = b.1 := by
      apply Subtype.ext
      rw [← a4_sphereLocalParam4D_of_stereoProj x₀ a.1 ha.1.1,
          ← a4_sphereLocalParam4D_of_stereoProj x₀ b.1 hb.1.1]
      exact congrArg (sphereLocalParam4D x₀) (congrArg Prod.fst hpair)
    have hv_eq : a.2 = b.2 := Subtype.ext (congrArg Prod.snd hpair)
    exact Prod.ext hx_eq hv_eq
  extMap := a4Dual0Ext a4DualEps
  contMDiff_extMap := (a4_contDiff_a4Dual0Ext a4DualEps).contMDiff
  extMap_eq _ _ := rfl

/-- Immersion-regular thinned `C^∞` framed dual 2-sphere `i = 1` on `Euc4` (`bentDiffeoEuc4 ∘ a4WitnessDual0`). -/
def a4WitnessDual1 : CInfFramedSphere Euc4 (∅ : Set Euc4) where
  framing := ⟨fun p => bentDiffeoEuc4 (a4WitnessDual0.framing p),
    contDiff_bentDiffeoEuc4.continuous.comp a4WitnessDual0.framing.continuous⟩
  disjoint_K := disjoint_empty _
  locally_injective p := by
    obtain ⟨U, hU, hinj⟩ := a4WitnessDual0.locally_injective p
    exact ⟨U, hU, fun a ha b hb hEq => hinj ha hb (bentDiffeoEuc4_injective hEq)⟩
  extMap p := bentDiffeoEuc4 (a4WitnessDual0.extMap p)
  contMDiff_extMap := (contDiff_bentDiffeoEuc4.comp (a4_contDiff_a4Dual0Ext a4DualEps)).contMDiff
  extMap_eq _ _ := rfl

def a4WitnessDual : Fin 2 → CInfFramedSphere Euc4 (∅ : Set Euc4)
  | ⟨0, _⟩ => a4WitnessDual0
  | ⟨1, _⟩ => a4WitnessDual1

lemma a4WitnessDual0_core_eq : a4WitnessDual0.core = witnessDual0.core := by
  ext x; exact congrArg (fun v : Euc4 => v _) (a4_dual0Ext_zero a4DualEps x)

lemma a4WitnessDual1_core_eq : a4WitnessDual1.core = witnessDual1.core := by
  ext x
  have h : bentDiffeoEuc4 (a4Dual0Ext a4DualEps (x.1, 0)) = bentDiffeoEuc4 (witnessDual0.core x) := by
    rw [a4_dual0Ext_zero]
  exact congrArg (fun v : Euc4 => v _) h

lemma a4WitnessDual_core_eq (i : Fin 2) : (a4WitnessDual i).core = (witnessDual i).core := by
  fin_cases i
  · exact a4WitnessDual0_core_eq
  · exact a4WitnessDual1_core_eq

lemma a4WitnessDual_core_injective (i : Fin 2) : Function.Injective (a4WitnessDual i).core := by
  rw [a4WitnessDual_core_eq]; exact witnessDual_core_injective i

lemma a4_disc_inter_a4Dual_unique (i : Fin 2) (u : ClosedD2) (x : SphereS2) :
    (witnessDisc i).core u = (a4WitnessDual i).core x ↔ u = witnessHitD2 ∧ x = northPoleS2 := by
  rw [a4WitnessDual_core_eq]
  fin_cases i
  · exact witnessDisc0_inter_witnessDual0_unique u x
  · exact witnessDisc1_inter_witnessDual1_unique u x

lemma a4WitnessDual_disjoint_bdy (i j : Fin 2) :
    Disjoint (Set.range (a4WitnessDual i).framing) (Set.range (witnessBoundary j).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨x, v⟩, rfl⟩ hmem
  have hspec := (Classical.choose_spec a4_exists_dualEps).2.2.2.2 x v
  fin_cases i <;> fin_cases j
  · exact hspec.1 (Or.inl hmem)
  · exact hspec.1 (Or.inr hmem)
  · exact hspec.2 (Or.inl hmem)
  · exact hspec.2 (Or.inr hmem)

lemma a4WitnessDual_bijective_fderiv (i : Fin 2) (x : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((a4WitnessDual i).framing (x, v)) ∘
        sphereLocalFramedMap4D (a4WitnessDual i) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  have hch : chartAt Euc4 ((a4WitnessDual i).framing (x, v)) ∘
      sphereLocalFramedMap4D (a4WitnessDual i) x = sphereLocalFramedMap4D (a4WitnessDual i) x := rfl
  rw [hch]
  fin_cases i
  · exact a4_dual0_bijective_fderiv x v
  · have hσ_cd : ContDiff ℝ ∞ (sphereLocalParam4D x) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinusOriented
    have hF0_cd : ContDiff ℝ ∞ (sphereLocalFramedMap4D a4WitnessDual0 x) :=
      (a4_contDiff_a4Dual0Ext a4DualEps).comp
        ((hσ_cd.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).prodMk
          (contDiff_snd.comp contDiff_euc4ToEuc2Prod))
    let z0 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
    have hcomp_eq : sphereLocalFramedMap4D a4WitnessDual1 x =
        bentDiffeoEuc4 ∘ sphereLocalFramedMap4D a4WitnessDual0 x := rfl
    have hd1 := (contDiff_bentDiffeoEuc4.differentiable (by simp)
      (sphereLocalFramedMap4D a4WitnessDual0 x z0)).hasFDerivAt
    have hd0 := (hF0_cd.differentiable (by simp) z0).hasFDerivAt
    change Function.Bijective (fderiv ℝ (sphereLocalFramedMap4D a4WitnessDual1 x) z0)
    rw [hcomp_eq, (hd1.comp z0 hd0).fderiv]
    exact (fderiv_bentDiffeoEuc4_bijective _).comp (a4_dual0_bijective_fderiv x v)

private lemma a4_fderiv_dualCore0_northPole :
    HasFDerivAt (sphereLocalCoreMap4D a4WitnessDual0 northPoleS2)
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![0, 0,
            (1 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
            (1 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)])) 0 := by
  let c : Fin 2 → (Euc 2 →L[ℝ] ℝ) := fun k => EuclideanSpace.proj (𝕜 := ℝ) k
  let g0_loc : Euc 2 → Euc4 := fun v =>
    WithLp.toLp 2 ![1 / 2, (0 : ℝ), (1 / 4 : ℝ) * (v 0 / stereoDenom v),
      (1 / 4 : ℝ) * (v 1 / stereoDenom v)]
  have hev : sphereLocalCoreMap4D a4WitnessDual0 northPoleS2 =ᶠ[𝓝 (0 : Euc 2)] g0_loc := by
    filter_upwards [Metric.ball_mem_nhds (0 : Euc 2) (by norm_num : (0 : ℝ) < 1 / 2)] with v hv
    have hvn : ‖v‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hvsq : v 0 ^ 2 + v 1 ^ 2 < 1 / 4 := by
      have h1 : ‖v‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [norm_nonneg v]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1; linarith
    have hge12 : 1 / 2 ≤ (sphereS2HemispherePlus v) 2 := by
      change 1 / 2 ≤ (1 - v 0 ^ 2 - v 1 ^ 2) / stereoDenom v
      rw [le_div_iff₀ (stereoDenom_pos v)]; dsimp [stereoDenom]; linarith
    have hdb0 : dualBump ((sphereS2HemispherePlus v) 2) = 0 := dualBump_eq_zero_of_ge hge12
    have hnp_ge : 0 ≤ northPoleS2.1 2 := by simp [northPoleS2]
    have hparam : sphereLocalParam4D northPoleS2 v = sphereS2HemispherePlus v := by
      unfold sphereLocalParam4D; rw [ite_eq_left hnp_ge]
    change a4Dual0Ext a4DualEps (sphereLocalParam4D northPoleS2 v, 0) = g0_loc v
    rw [hparam]
    ext k; fin_cases k
    · simp [a4Dual0Ext, g0_loc, hdb0]
    · simp [a4Dual0Ext, g0_loc]
    · simp [a4Dual0Ext, g0_loc, sphereS2HemispherePlus]; ring
    · simp [a4Dual0Ext, g0_loc, sphereS2HemispherePlus]; ring
  have hden_deriv : HasFDerivAt stereoDenom (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have hc0 : HasFDerivAt (fun v : Euc 2 => v 0) (c 0) (0 : Euc 2) := (c 0).hasFDerivAt
    have hc1 : HasFDerivAt (fun v : Euc 2 => v 1) (c 1) (0 : Euc 2) := (c 1).hasFDerivAt
    have h0 : HasFDerivAt (fun v : Euc 2 => v 0 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      convert hc0.pow 2 using 1; ext w; simp [c]
    have h1 : HasFDerivAt (fun v : Euc 2 => v 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      convert hc1.pow 2 using 1; ext w; simp [c]
    have hsum := ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).add h0).add h1
    convert hsum using 1
    · funext w; rfl
    · simp
  have hq_deriv : ∀ j : Fin 2, HasFDerivAt (fun v : Euc 2 => v j / stereoDenom v) (c j) 0 := fun j => by
    have hcj : HasFDerivAt (fun v : Euc 2 => v j) (c j) (0 : Euc 2) := (c j).hasFDerivAt
    have hinv : HasFDerivAt (fun v : Euc 2 => (stereoDenom v)⁻¹) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have h := (hasDerivAt_inv (stereoDenom_ne_zero 0)).comp_hasFDerivAt (0 : Euc 2) hden_deriv
      convert h using 1
      · funext v; rfl
      · simp
    have hmul := hcj.mul hinv
    convert hmul using 1
    · funext v; exact div_eq_mul_inv (v j) (stereoDenom v)
    · ext w; simp [stereoDenom, c]
  have hloc : HasFDerivAt g0_loc
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![0, 0, (1 / 4 : ℝ) • c 0, (1 / 4 : ℝ) • c 1])) 0 := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp 0
      (hasFDerivAt_pi.mpr fun k => ?_)
    fin_cases k
    · exact hasFDerivAt_const (1 / 2 : ℝ) 0
    · exact hasFDerivAt_const (0 : ℝ) 0
    · exact (hq_deriv 0).const_mul (1 / 4 : ℝ)
    · exact (hq_deriv 1).const_mul (1 / 4 : ℝ)
  exact hloc.congr_of_eventuallyEq hev

lemma a4_disc_dual_sign_eq_one (i : Fin 2) :
    manifoldTransverseSign4D a4Euc4Orientation
      (discCoreMap4D (witnessDisc i))
      (sphereLocalCoreMap4D (a4WitnessDual i) northPoleS2)
      witnessHitD2.1 (sphereLocalCoord4D northPoleS2) = 1 := by
  have hcoord : sphereLocalCoord4D northPoleS2 = 0 := by
    ext k; fin_cases k <;> simp [sphereLocalCoord4D, northPoleS2]
  rw [hcoord]
  unfold manifoldTransverseSign4D; dsimp only
  rw [a4Euc4Orientation_chartAt_eq_one, one_mul]
  change transverseSign (show 2 + 2 = 4 by norm_num)
    (discCoreMap4D (witnessDisc i)) (sphereLocalCoreMap4D (a4WitnessDual i) northPoleS2)
    witnessHitD2.1 0 = 1
  unfold transverseSign
  have hdet0 : LinearMap.det
      (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (discCoreMap4D witnessDisc0) (sphereLocalCoreMap4D a4WitnessDual0 northPoleS2)
        witnessHitD2.1 0).toLinearMap = 1 / 16 := by
    rw [transverseDiffMap, (a4_fderiv_discCore0 witnessHitD2.1).fderiv,
      a4_fderiv_dualCore0_northPole.fderiv, a4_det_eq_matrix_det,
      Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
      projLeft, projRight, prodEucEquiv, EuclideanSpace.single]
    norm_num
  fin_cases i
  · change (let d := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (discCoreMap4D witnessDisc0) (sphereLocalCoreMap4D a4WitnessDual0 northPoleS2)
      witnessHitD2.1 0).toLinearMap; if 0 < d then 1 else if d < 0 then -1 else 0) = 1
    rw [hdet0]; norm_num
  · have hpt_eq : sphereLocalCoreMap4D a4WitnessDual0 northPoleS2 0 =
        discCoreMap4D witnessDisc0 witnessHitD2.1 := by
      have hnp : sphereLocalParam4D northPoleS2 0 = northPoleS2.1 := by
        have hge : 0 ≤ northPoleS2.1 2 := by simp [northPoleS2]
        unfold sphereLocalParam4D; rw [ite_eq_left hge]
        ext k; fin_cases k <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
      change a4Dual0Ext a4DualEps (sphereLocalParam4D northPoleS2 0, 0) = witnessDisc0.core witnessHitD2
      rw [hnp, a4_dual0Ext_zero]
      exact ((witnessDisc0_inter_witnessDual0_unique witnessHitD2 northPoleS2).mpr ⟨rfl, rfl⟩).symm
    let p0 := discCoreMap4D witnessDisc0 witnessHitD2.1
    have hDb := (contDiff_bentDiffeoEuc4.differentiable (by simp) p0).hasFDerivAt
    have hf1 : HasFDerivAt (discCoreMap4D witnessDisc1)
        ((fderiv ℝ bentDiffeoEuc4 p0).comp (fderiv ℝ (discCoreMap4D witnessDisc0) witnessHitD2.1))
        witnessHitD2.1 := by
      change HasFDerivAt (bentDiffeoEuc4 ∘ discCoreMap4D witnessDisc0) _ _
      exact hDb.comp witnessHitD2.1 ((a4_fderiv_discCore0 witnessHitD2.1).fderiv ▸ a4_fderiv_discCore0 witnessHitD2.1)
    have hg1 : HasFDerivAt (sphereLocalCoreMap4D a4WitnessDual1 northPoleS2)
        ((fderiv ℝ bentDiffeoEuc4 p0).comp (fderiv ℝ (sphereLocalCoreMap4D a4WitnessDual0 northPoleS2) 0)) 0 := by
      change HasFDerivAt (bentDiffeoEuc4 ∘ sphereLocalCoreMap4D a4WitnessDual0 northPoleS2) _ _
      have hDb' : HasFDerivAt bentDiffeoEuc4 (fderiv ℝ bentDiffeoEuc4 p0)
          (sphereLocalCoreMap4D a4WitnessDual0 northPoleS2 0) := hpt_eq ▸ hDb
      exact hDb'.comp 0 (a4_fderiv_dualCore0_northPole.fderiv ▸ a4_fderiv_dualCore0_northPole)
    have hcomp_td : transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (discCoreMap4D witnessDisc1) (sphereLocalCoreMap4D a4WitnessDual1 northPoleS2)
        witnessHitD2.1 0 =
        (fderiv ℝ bentDiffeoEuc4 p0).comp
          (transverseDiffMap (show 2 + 2 = 4 by norm_num)
            (discCoreMap4D witnessDisc0) (sphereLocalCoreMap4D a4WitnessDual0 northPoleS2)
            witnessHitD2.1 0) := by
      ext z
      simp [transverseDiffMap, hf1.fderiv, hg1.fderiv]
    change (let d := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (discCoreMap4D witnessDisc1) (sphereLocalCoreMap4D a4WitnessDual1 northPoleS2)
      witnessHitD2.1 0).toLinearMap; if 0 < d then 1 else if d < 0 then -1 else 0) = 1
    rw [hcomp_td]
    change (let d := LinearMap.det ((fderiv ℝ bentDiffeoEuc4 p0).toLinearMap.comp
      (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (discCoreMap4D witnessDisc0) (sphereLocalCoreMap4D a4WitnessDual0 northPoleS2)
        witnessHitD2.1 0).toLinearMap); if 0 < d then 1 else if d < 0 then -1 else 0) = 1
    rw [LinearMap.det_comp, a4_det_fderiv_bentDiffeoEuc4, hdet0]
    norm_num

/-! ### Part 4 — Bounding Shell Radius & Complement `one_connected_compl_all` -/

private lemma a4_exists_shellRadius :
    ∃ R : ℝ, 8 ≤ R ∧
      (∀ i : Fin 2, Set.range (witnessDisc i).framing ⊆ Metric.ball (0 : Euc4) R) ∧
      (∀ i : Fin 2, Set.range (a4WitnessDual i).framing ⊆ Metric.ball (0 : Euc4) R) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let U : Set Euc4 :=
    (⋃ i : Fin 2, Set.range (witnessDisc i).framing) ∪
    (⋃ i : Fin 2, Set.range (a4WitnessDual i).framing)
  have hU_cpt : IsCompact U :=
    (isCompact_iUnion fun i => isCompact_range (witnessDisc i).framing.continuous).union
      (isCompact_iUnion fun i => isCompact_range (a4WitnessDual i).framing.continuous)
  obtain ⟨B, hB⟩ := hU_cpt.isBounded.subset_closedBall (0 : Euc4)
  refine ⟨max B 8 + 1, by linarith [le_max_right B 8], ?_, ?_⟩
  · intro i y hy
    have hb := hB (Or.inl (mem_iUnion.mpr ⟨i, hy⟩))
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hb
    linarith [le_max_left B 8]
  · intro i y hy
    have hb := hB (Or.inr (mem_iUnion.mpr ⟨i, hy⟩))
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hb
    linarith [le_max_left B 8]

def a4ShellRadius : ℝ := Classical.choose a4_exists_shellRadius

lemma a4ShellRadius_ge_eight : 8 ≤ a4ShellRadius :=
  (Classical.choose_spec a4_exists_shellRadius).1

lemma a4ShellRadius_pos : 0 < a4ShellRadius := by linarith [a4ShellRadius_ge_eight]

lemma a4_witnessDisc_subset_shellBall (i : Fin 2) :
    Set.range (witnessDisc i).framing ⊆ Metric.ball (0 : Euc4) a4ShellRadius :=
  (Classical.choose_spec a4_exists_shellRadius).2.1 i

lemma a4_witnessDual_subset_shellBall (i : Fin 2) :
    Set.range (a4WitnessDual i).framing ⊆ Metric.ball (0 : Euc4) a4ShellRadius :=
  (Classical.choose_spec a4_exists_shellRadius).2.2 i

private lemma a4_witnessBoundary_subset_shellBall (i : Fin 2) :
    Set.range (witnessBoundary i).map ⊆ Metric.ball (0 : Euc4) a4ShellRadius := by
  rintro _ ⟨q, rfl⟩
  exact a4_witnessDisc_subset_shellBall i ⟨q.1, (witnessDisc i).agrees_boundary q⟩

private lemma a4_isPreconnected_univ_boundaryS1 : IsPreconnected (Set.univ : Set BoundaryS1) := by
  let g : ℝ → BoundaryS1 := fun t =>
    ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t], by
      rw [BoundaryS1, mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![Real.cos t, Real.sin t] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        exact Real.cos_sq_add_sin_sq t
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos t, Real.sin t] : Euc 2)]⟩
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  have hsurj : g '' Set.univ = Set.univ := by
    ext z; simp only [mem_image, mem_univ, true_and, iff_true]
    have hsq : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by
      have h1 : ‖z.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp z.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have h0_le : -1 ≤ z.1 0 ∧ z.1 0 ≤ 1 := by
      have : z.1 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z.1 1)]
      exact ⟨by nlinarith, by nlinarith⟩
    have hsin_eq : Real.sin (Real.arccos (z.1 0)) = |z.1 1| := by
      rw [Real.sin_arccos, show 1 - z.1 0 ^ 2 = z.1 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 (z.1 1) with hpos | hneg
    · refine ⟨Real.arccos (z.1 0), Subtype.ext ?_⟩
      ext k; fin_cases k
      · exact Real.cos_arccos h0_le.1 h0_le.2
      · change Real.sin (Real.arccos (z.1 0)) = z.1 1
        rw [hsin_eq, abs_of_nonneg hpos]
    · refine ⟨-Real.arccos (z.1 0), Subtype.ext ?_⟩
      ext k; fin_cases k
      · change Real.cos (-Real.arccos (z.1 0)) = z.1 0
        rw [Real.cos_neg]; exact Real.cos_arccos h0_le.1 h0_le.2
      · change Real.sin (-Real.arccos (z.1 0)) = z.1 1
        rw [Real.sin_neg, hsin_eq, abs_of_neg hneg, neg_neg]
  rw [← hsurj]
  exact isPreconnected_univ.image g hg_cont.continuousOn

private lemma a4_hasControlDiameter_of_range_Icc_boundaryS1 {X : Type*} [TopologicalSpace X]
    {r : X → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    (γ : C(BoundaryS1, X)) (hγ : HasControlDiameter r δ (Set.range γ))
    (F : C(ClosedD2, X)) (z_min z_max : BoundaryS1)
    (hF_bounds : ∀ x : ClosedD2, (r (γ z_min)).1 ≤ (r (F x)).1 ∧ (r (F x)).1 ≤ (r (γ z_max)).1) :
    HasControlDiameter r δ (Set.range F) := by
  have hpre : IsPreconnected (Set.range (fun z : BoundaryS1 => (r (γ z)).1)) := by
    rw [← Set.image_univ]
    exact a4_isPreconnected_univ_boundaryS1.image _
      (continuous_subtype_val.comp (hr.comp γ.continuous)).continuousOn
  have hIcc : Set.Icc (r (γ z_min)).1 (r (γ z_max)).1 ⊆
      Set.range (fun z : BoundaryS1 => (r (γ z)).1) :=
    hpre.Icc_subset ⟨z_min, rfl⟩ ⟨z_max, rfl⟩
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
  obtain ⟨z₁, hz₁⟩ := hIcc (hF_bounds x₁)
  obtain ⟨z₂, hz₂⟩ := hIcc (hF_bounds x₂)
  have h1 : r (γ z₁) = r (F x₁) := Subtype.ext hz₁
  have h2 : r (γ z₂) = r (F x₂) := Subtype.ext hz₂
  rw [← h1, ← h2]
  exact hγ (γ z₁) ⟨z₁, rfl⟩ (γ z₂) ⟨z₂, rfl⟩

/-- Explicit open circle-tube neighborhoods around `witnessBoundary0` and `witnessBoundary1`
of radial thickness `ρ ∈ (0, 1/16]`, used with `Outer.exists_disc_avoid_codim3_circleTubes_4d`. -/
private def a4BdyTube0 (ρ : ℝ) (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) : Euc4 :=
  WithLp.toLp 2 ![
    (1 + ρ * p.2.1 0) * p.1.1 0,
    (1 + ρ * p.2.1 0) * p.1.1 1,
    (1 / 16 : ℝ) * p.2.1 1,
    (1 / 16 : ℝ) * p.2.1 2]

private def a4BdyTube (ρ : ℝ) : Fin 2 → BoundaryS1 × Outer.Q3Open (1 + 1 / 64) → Euc4
  | ⟨0, _⟩ => a4BdyTube0 ρ
  | ⟨1, _⟩ => fun p => bentDiffeoEuc4 (a4BdyTube0 ρ p)

private lemma a4_isOpenEmbedding_bdyTube0 {ρ : ℝ} (hρ0 : 0 < ρ) (hρle : ρ ≤ 1 / 16) :
    Topology.IsOpenEmbedding (a4BdyTube0 ρ) := by
  let R : ℝ := 1 + 1 / 64
  let rad : Euc4 → ℝ := fun z => Real.sqrt (z 0 ^ 2 + z 1 ^ 2)
  have hrad_cont : Continuous rad :=
    Real.continuous_sqrt.comp ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).pow 2))
  let U : Set Euc4 :=
    {z : Euc4 | |rad z - 1| < ρ * R ∧ Real.sqrt ((16 * z 2) ^ 2 + (16 * z 3) ^ 2) < R}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_abs.comp (hrad_cont.sub continuous_const)) continuous_const).inter
      (isOpen_lt (Real.continuous_sqrt.comp
        (((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).pow 2).add
         ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous).pow 2)))
        continuous_const)
  have hrad_pos : ∀ z ∈ U, 0 < rad z := fun z hz => by
    have h1 : -(ρ * R) < rad z - 1 := (abs_lt.mp hz.1).1
    have hρR : ρ * R < 1 / 8 := by dsimp [R]; nlinarith
    have h2 : 1 - ρ * R < rad z := by linarith only [h1]
    have h3 : (1 : ℝ) - 1 / 8 < 1 - ρ * R := sub_lt_sub_left hρR 1
    exact lt_trans (by norm_num : (0 : ℝ) < 1 - 1 / 8) (lt_trans h3 h2)
  let invFun : U → BoundaryS1 × Outer.Q3Open R := fun z =>
    ((⟨WithLp.toLp 2 ![z.1 0 / rad z.1, z.1 1 / rad z.1], by
        rw [BoundaryS1, mem_sphere_zero_iff_norm]
        have hrp := hrad_pos z.1 z.2
        have hsq : ‖(WithLp.toLp 2 ![z.1 0 / rad z.1, z.1 1 / rad z.1] : Euc 2)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity : 0 ≤ z.1 0 ^ 2 + z.1 1 ^ 2)]
          have hpos2 : z.1 0 ^ 2 + z.1 1 ^ 2 ≠ 0 := by
            have : rad z.1 ^ 2 = z.1 0 ^ 2 + z.1 1 ^ 2 := Real.sq_sqrt (by positivity)
            nlinarith
          exact div_self hpos2
        nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1 0 / rad z.1, z.1 1 / rad z.1] : Euc 2)]⟩ : BoundaryS1),
     (⟨WithLp.toLp 2 ![(rad z.1 - 1) / ρ, 16 * z.1 2, 16 * z.1 3], by
        change Outer.q3Gauge _ < R
        unfold Outer.q3Gauge
        refine max_lt ?_ ?_
        · change |(rad z.1 - 1) / ρ| < R
          rw [abs_div, abs_of_pos hρ0, div_lt_iff₀ hρ0]
          simpa [mul_comm] using z.2.1
        · exact z.2.2⟩ : Outer.Q3Open R))
  have hinv_cont : Continuous invFun := by
    have hz : ∀ k : Fin 4, Continuous (fun z : U => z.1 k) := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val
    have hrz : Continuous (fun z : U => rad z.1) := hrad_cont.comp continuous_subtype_val
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
      fin_cases k
      · exact (hz 0).div hrz (fun z => (hrad_pos z.1 z.2).ne')
      · exact (hz 1).div hrz (fun z => (hrad_pos z.1 z.2).ne')
    · refine Continuous.subtype_mk ?_ _
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
      fin_cases k
      · exact (hrz.sub continuous_const).div_const ρ
      · exact continuous_const.mul (hz 2)
      · exact continuous_const.mul (hz 3)
  have hmemU : ∀ p : BoundaryS1 × Outer.Q3Open R, a4BdyTube0 ρ p ∈ U := fun p => by
    have hq : Outer.q3Gauge p.2.1 < R := p.2.2
    have h0 : |p.2.1 0| < R := lt_of_le_of_lt (le_max_left _ _) hq
    have h12 : Real.sqrt (p.2.1 1 ^ 2 + p.2.1 2 ^ 2) < R := lt_of_le_of_lt (le_max_right _ _) hq
    have hfac_pos : 0 < 1 + ρ * p.2.1 0 := by
      have h1 := (abs_lt.mp h0).1; dsimp [R] at h1; nlinarith
    have hθsq : p.1.1 0 ^ 2 + p.1.1 1 ^ 2 = 1 := by
      have hn : ‖p.1.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.1.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hrad_eq : rad (a4BdyTube0 ρ p) = 1 + ρ * p.2.1 0 := by
      dsimp [rad, a4BdyTube0]
      have hsq : ((1 + ρ * p.2.1 0) * p.1.1 0) ^ 2 + ((1 + ρ * p.2.1 0) * p.1.1 1) ^ 2 =
          (1 + ρ * p.2.1 0) ^ 2 := by
        calc _ = (1 + ρ * p.2.1 0) ^ 2 * (p.1.1 0 ^ 2 + p.1.1 1 ^ 2) := by ring
          _ = (1 + ρ * p.2.1 0) ^ 2 := by rw [hθsq, mul_one]
      rw [hsq, Real.sqrt_sq hfac_pos.le]
    refine ⟨?_, ?_⟩
    · rw [hrad_eq, add_sub_cancel_left, abs_mul, abs_of_pos hρ0]
      exact mul_lt_mul_of_pos_left h0 hρ0
    · simpa [a4BdyTube0] using h12
  have hcont0 : Continuous (a4BdyTube0 ρ) := by
    have hθ : ∀ k : Fin 2, Continuous (fun p : BoundaryS1 × Outer.Q3Open R => p.1.1 k) := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (continuous_subtype_val.comp continuous_fst)
    have hy : ∀ k : Fin 3, Continuous (fun p : BoundaryS1 × Outer.Q3Open R => p.2.1 k) := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (continuous_subtype_val.comp continuous_snd)
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
    fin_cases k
    · exact (continuous_const.add (continuous_const.mul (hy 0))).mul (hθ 0)
    · exact (continuous_const.add (continuous_const.mul (hy 0))).mul (hθ 1)
    · exact continuous_const.mul (hy 1)
    · exact continuous_const.mul (hy 2)
  let eH : BoundaryS1 × Outer.Q3Open R ≃ₜ U :=
    { toFun := fun p => ⟨a4BdyTube0 ρ p, hmemU p⟩
      invFun := invFun
      left_inv := fun p => by
        have hq : Outer.q3Gauge p.2.1 < R := p.2.2
        have h0 : |p.2.1 0| < R := lt_of_le_of_lt (le_max_left _ _) hq
        have hfac_pos : 0 < 1 + ρ * p.2.1 0 := by
          have h1 := (abs_lt.mp h0).1; dsimp [R] at h1; nlinarith
        have hθsq : p.1.1 0 ^ 2 + p.1.1 1 ^ 2 = 1 := by
          have hn : ‖p.1.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.1.2, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
          simpa [Real.norm_eq_abs, sq_abs] using hn
        have hrad_eq : rad (a4BdyTube0 ρ p) = 1 + ρ * p.2.1 0 := by
          dsimp [rad, a4BdyTube0]
          have hsq : ((1 + ρ * p.2.1 0) * p.1.1 0) ^ 2 + ((1 + ρ * p.2.1 0) * p.1.1 1) ^ 2 =
              (1 + ρ * p.2.1 0) ^ 2 := by
            calc _ = (1 + ρ * p.2.1 0) ^ 2 * (p.1.1 0 ^ 2 + p.1.1 1 ^ 2) := by ring
              _ = (1 + ρ * p.2.1 0) ^ 2 := by rw [hθsq, mul_one]
          rw [hsq, Real.sqrt_sq hfac_pos.le]
        apply Prod.ext
        · apply Subtype.ext; ext k; fin_cases k
          · change ((1 + ρ * p.2.1 0) * p.1.1 0) / rad (a4BdyTube0 ρ p) = p.1.1 0
            rw [hrad_eq]; field_simp [hfac_pos.ne']
          · change ((1 + ρ * p.2.1 0) * p.1.1 1) / rad (a4BdyTube0 ρ p) = p.1.1 1
            rw [hrad_eq]; field_simp [hfac_pos.ne']
        · apply Subtype.ext; ext k; fin_cases k
          · change (rad (a4BdyTube0 ρ p) - 1) / ρ = p.2.1 0
            rw [hrad_eq]; field_simp [hρ0.ne']; ring
          · change 16 * ((1 / 16 : ℝ) * p.2.1 1) = p.2.1 1; ring
          · change 16 * ((1 / 16 : ℝ) * p.2.1 2) = p.2.1 2; ring
      right_inv := fun z => by
        have hrp := hrad_pos z.1 z.2
        apply Subtype.ext; ext k; fin_cases k
        · change (1 + ρ * ((rad z.1 - 1) / ρ)) * (z.1 0 / rad z.1) = z.1 0
          field_simp [hρ0.ne', hrp.ne']; ring
        · change (1 + ρ * ((rad z.1 - 1) / ρ)) * (z.1 1 / rad z.1) = z.1 1
          field_simp [hρ0.ne', hrp.ne']; ring
        · change (1 / 16 : ℝ) * (16 * z.1 2) = z.1 2; ring
        · change (1 / 16 : ℝ) * (16 * z.1 3) = z.1 3; ring
      continuous_toFun := hcont0.subtype_mk hmemU
      continuous_invFun := hinv_cont }
  exact hU_open.isOpenEmbedding_subtypeVal.comp eH.isOpenEmbedding

private lemma a4_isOpenEmbedding_bdyTube {ρ : ℝ} (hρ0 : 0 < ρ) (hρle : ρ ≤ 1 / 16) (k : Fin 2) :
    Topology.IsOpenEmbedding (a4BdyTube ρ k) := by
  fin_cases k
  · exact a4_isOpenEmbedding_bdyTube0 hρ0 hρle
  · let eBent : Euc4 ≃ₜ Euc4 :=
      { toFun := bentDiffeoEuc4
        invFun := bentDiffeoInvEuc4
        left_inv := bentDiffeoInvEuc4_left
        right_inv := bentDiffeoInvEuc4_right
        continuous_toFun := contDiff_bentDiffeoEuc4.continuous
        continuous_invFun := contDiff_bentDiffeoInvEuc4.continuous }
    exact eBent.isOpenEmbedding.comp (a4_isOpenEmbedding_bdyTube0 hρ0 hρle)

private lemma a4_bdyTube_pairwise_disjoint {ρ : ℝ} (hρ0 : 0 < ρ) (hρle : ρ ≤ 1 / 16) :
    Pairwise (Disjoint on fun k : Fin 2 => Set.range (a4BdyTube ρ k)) := by
  have h01 : Disjoint (Set.range (a4BdyTube0 ρ)) (Set.range (fun p => bentDiffeoEuc4 (a4BdyTube0 ρ p))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have hq' : a4BdyTube0 ρ p = bentDiffeoEuc4 (a4BdyTube0 ρ q) := hq.symm
    have hbounds : ∀ (w : Outer.Q3Open (1 + 1 / 64)),
        |w.1 0| < 9 / 8 ∧ |w.1 1| < 9 / 8 ∧ |w.1 2| < 9 / 8 := fun w => by
      have hw : Outer.q3Gauge w.1 < 1 + 1 / 64 := w.2
      have h0 : |w.1 0| < 9 / 8 := lt_trans (lt_of_le_of_lt (le_max_left _ _) hw) (by norm_num)
      have h12 : Real.sqrt (w.1 1 ^ 2 + w.1 2 ^ 2) < 9 / 8 :=
        lt_trans (lt_of_le_of_lt (le_max_right _ _) hw) (by norm_num)
      have hsq : w.1 1 ^ 2 + w.1 2 ^ 2 < (9 / 8 : ℝ) ^ 2 := by
        have := Real.sq_sqrt (by positivity : 0 ≤ w.1 1 ^ 2 + w.1 2 ^ 2)
        nlinarith [Real.sqrt_nonneg (w.1 1 ^ 2 + w.1 2 ^ 2)]
      have h1 : |w.1 1| < 9 / 8 := by
        have : w.1 1 ^ 2 < (9 / 8 : ℝ) ^ 2 := by linarith [sq_nonneg (w.1 2)]
        rw [← sq_abs] at this; nlinarith [abs_nonneg (w.1 1)]
      have h2 : |w.1 2| < 9 / 8 := by
        have : w.1 2 ^ 2 < (9 / 8 : ℝ) ^ 2 := by linarith [sq_nonneg (w.1 1)]
        rw [← sq_abs] at this; nlinarith [abs_nonneg (w.1 2)]
      exact ⟨h0, h1, h2⟩
    obtain ⟨_, hp1, hp2⟩ := hbounds p.2
    obtain ⟨hq0, hq1, hq2⟩ := hbounds q.2
    let r_q : ℝ := 1 + ρ * q.2.1 0
    have hrq_gt : 7 / 8 < r_q := by
      have := (abs_lt.mp hq0).1; dsimp [r_q]; nlinarith
    let u0 : ℝ := r_q * q.1.1 0
    let u1 : ℝ := r_q * q.1.1 1
    have hθsq : q.1.1 0 ^ 2 + q.1.1 1 ^ 2 = 1 := by
      have hn : ‖q.1.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.1.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have husq : 49 / 64 < u0 ^ 2 + u1 ^ 2 := by
      have heq : u0 ^ 2 + u1 ^ 2 = r_q ^ 2 := by
        calc u0 ^ 2 + u1 ^ 2 = r_q ^ 2 * (q.1.1 0 ^ 2 + q.1.1 1 ^ 2) := by ring
          _ = r_q ^ 2 := by rw [hθsq, mul_one]
      rw [heq]; nlinarith
    have h2 : (1 / 16 : ℝ) * p.2.1 1 = u1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * q.2.1 1 := by
      simpa [a4BdyTube0, bentDiffeoEuc4, u1, r_q] using congrArg (fun v : Euc4 => v 2) hq'
    have h3 : (1 / 16 : ℝ) * p.2.1 2 = u0 + (1 / 16 : ℝ) * q.2.1 2 := by
      simpa [a4BdyTube0, bentDiffeoEuc4, u0, r_q] using congrArg (fun v : Euc4 => v 3) hq'
    have hp1' := abs_lt.mp hp1; have hp2' := abs_lt.mp hp2
    have hq1' := abs_lt.mp hq1; have hq2' := abs_lt.mp hq2
    have hu0_sq : u0 ^ 2 < 1 / 32 := by nlinarith
    have hu1_sq : u1 ^ 2 < 1 / 2 := by linarith
    linarith
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact h01
  · exact h01.symm
  · exact False.elim (hij rfl)

private lemma a4_bdyTube_subset_shellClosedBall {ρ : ℝ} (hρ0 : 0 < ρ) (hρle : ρ ≤ 1 / 16) (k : Fin 2) :
    Set.range (a4BdyTube ρ k) ⊆ Metric.closedBall (0 : Euc4) a4ShellRadius := by
  rintro _ ⟨p, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hw : Outer.q3Gauge p.2.1 < 1 + 1 / 64 := p.2.2
  have h0 : |p.2.1 0| < 9 / 8 := lt_trans (lt_of_le_of_lt (le_max_left _ _) hw) (by norm_num)
  have h12 : Real.sqrt (p.2.1 1 ^ 2 + p.2.1 2 ^ 2) < 9 / 8 :=
    lt_trans (lt_of_le_of_lt (le_max_right _ _) hw) (by norm_num)
  have hsq12 : p.2.1 1 ^ 2 + p.2.1 2 ^ 2 < (9 / 8 : ℝ) ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ p.2.1 1 ^ 2 + p.2.1 2 ^ 2)
    nlinarith [Real.sqrt_nonneg (p.2.1 1 ^ 2 + p.2.1 2 ^ 2)]
  have hθsq : p.1.1 0 ^ 2 + p.1.1 1 ^ 2 = 1 := by
    have hn : ‖p.1.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.1.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  have hr_abs : |1 + ρ * p.2.1 0| < 2 := by
    have := abs_lt.mp h0; rw [abs_lt]; constructor <;> nlinarith
  have hnorm0_sq : ‖a4BdyTube0 ρ p‖ ^ 2 < 5 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    have hc0 : a4BdyTube0 ρ p 0 = (1 + ρ * p.2.1 0) * p.1.1 0 := rfl
    have hc1 : a4BdyTube0 ρ p 1 = (1 + ρ * p.2.1 0) * p.1.1 1 := rfl
    have hc2 : a4BdyTube0 ρ p 2 = (1 / 16 : ℝ) * p.2.1 1 := rfl
    have hc3 : a4BdyTube0 ρ p 3 = (1 / 16 : ℝ) * p.2.1 2 := rfl
    rw [hc0, hc1, hc2, hc3]
    have h01 : ((1 + ρ * p.2.1 0) * p.1.1 0) ^ 2 + ((1 + ρ * p.2.1 0) * p.1.1 1) ^ 2 =
        (1 + ρ * p.2.1 0) ^ 2 := by
      calc _ = (1 + ρ * p.2.1 0) ^ 2 * (p.1.1 0 ^ 2 + p.1.1 1 ^ 2) := by ring
        _ = (1 + ρ * p.2.1 0) ^ 2 := by rw [hθsq, mul_one]
    have hr_sq : (1 + ρ * p.2.1 0) ^ 2 < 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (1 + ρ * p.2.1 0)]
    nlinarith
  have hR := a4ShellRadius_ge_eight
  fin_cases k
  · change ‖a4BdyTube0 ρ p‖ ≤ a4ShellRadius
    nlinarith [norm_nonneg (a4BdyTube0 ρ p)]
  · change ‖bentDiffeoEuc4 (a4BdyTube0 ρ p)‖ ≤ a4ShellRadius
    set z := a4BdyTube0 ρ p
    have hzsq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 < 5 := by
      have hsq := EuclideanSpace.norm_sq_eq z
      rw [Fin.sum_univ_four] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      linarith
    have hz0 : z 0 ^ 2 < 5 := by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
    have hz1 : z 1 ^ 2 < 5 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 2), sq_nonneg (z 3)]
    have hz2 : z 2 ^ 2 < 1 := by
      have hc2 : z 2 = (1 / 16 : ℝ) * p.2.1 1 := rfl
      rw [hc2]; nlinarith [sq_nonneg (p.2.1 2)]
    have hz3 : z 3 ^ 2 < 1 := by
      have hc3 : z 3 = (1 / 16 : ℝ) * p.2.1 2 := rfl
      rw [hc3]; nlinarith [sq_nonneg (p.2.1 1)]
    have hnorm1_sq : ‖bentDiffeoEuc4 z‖ ^ 2 < 64 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
      have hb0 : bentDiffeoEuc4 z 0 = z 0 := rfl
      have hb1 : bentDiffeoEuc4 z 1 = z 1 := rfl
      have hb2 : bentDiffeoEuc4 z 2 = z 1 ^ 2 - 1 / 4 + z 2 := rfl
      have hb3 : bentDiffeoEuc4 z 3 = z 0 + z 3 := rfl
      rw [hb0, hb1, hb2, hb3]
      have h2_lo : -1 < z 2 := by nlinarith only [hz2]
      have h2_hi : z 2 < 1 := by nlinarith only [hz2]
      have h2_bound : (z 1 ^ 2 - 1 / 4 + z 2) ^ 2 < 36 := by
        have hlo : -2 < z 1 ^ 2 - 1 / 4 + z 2 := by linarith only [sq_nonneg (z 1), h2_lo]
        have hhi : z 1 ^ 2 - 1 / 4 + z 2 < 6 := by linarith only [hz1, h2_hi]
        nlinarith only [hlo, hhi]
      have h3_bound : (z 0 + z 3) ^ 2 < 12 := by
        nlinarith only [hz0, hz3, sq_nonneg (z 0 - z 3)]
      linarith only [hz0, hz1, h2_bound, h3_bound]
    nlinarith only [hnorm1_sq, hR, norm_nonneg (bentDiffeoEuc4 z)]

private lemma a4_exists_pos_dist_of_compact_disjoint {S T : Set Euc4}
    (hS : IsCompact S) (hT : IsCompact T) (hST : Disjoint S T) (hSne : S.Nonempty) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ S, ∀ b ∈ T, d ≤ dist y b := by
  by_cases hTne : T.Nonempty
  · obtain ⟨y0, hy0, hmin⟩ :=
      hS.exists_isMinOn hSne (Metric.continuous_infDist_pt T).continuousOn
    have hy0_notT : y0 ∉ T := Set.disjoint_left.mp hST hy0
    have hpos : 0 < Metric.infDist y0 T :=
      (hT.isClosed.notMem_iff_infDist_pos hTne).mp hy0_notT
    exact ⟨Metric.infDist y0 T, hpos, fun y hy b hb =>
      (hmin hy).trans (Metric.infDist_le_dist_of_mem hb)⟩
  · exact ⟨1, zero_lt_one, fun _ _ b hb => False.elim (hTne ⟨b, hb⟩)⟩

lemma a4_one_connected_compl_all (ρ : ControlRadius) :
    IsDeltaEtaOneConnected
      (fun x : {y : Euc4 // y ∉ (∅ : Set Euc4) ∪ ⋃ i : Fin 2, Set.range (witnessBoundary i).map} =>
        shellControlAt a4ShellRadius x.1)
      (chainControlRadius ρ 2 (by omega)) ρ := by
  let B : Set Euc4 := (∅ : Set Euc4) ∪ ⋃ i : Fin 2, Set.range (witnessBoundary i).map
  let rSub : {y : Euc4 // y ∉ B} → HalfLine := fun x => shellControlAt a4ShellRadius x.1
  have hrSub_cont : Continuous rSub :=
    (continuous_shellControlAt a4ShellRadius).comp continuous_subtype_val
  intro γ hγ_small
  have hcptS1 : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hneS1 : (Set.univ : Set BoundaryS1).Nonempty :=
    ⟨⟨WithLp.toLp 2 ![1, 0], by
      rw [BoundaryS1, mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![1, 0] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : Euc 2)]⟩, mem_univ _⟩
  let γM : C(BoundaryS1, Euc4) := ⟨fun z => (γ z).1, continuous_subtype_val.comp γ.continuous⟩
  let fR : BoundaryS1 → ℝ := fun z => (rSub (γ z)).1
  have hfR_cont : Continuous fR := continuous_subtype_val.comp (hrSub_cont.comp γ.continuous)
  obtain ⟨z_min, _, hz_min⟩ := isCompact_univ.exists_isMinOn hneS1 hfR_cont.continuousOn
  obtain ⟨z_max, _, hz_max⟩ := isCompact_univ.exists_isMaxOn hneS1 hfR_cont.continuousOn
  by_cases hmin0 : fR z_min = 0
  · -- Case 1: `r_min = 0` — radial cone `D₀` followed by codim-3 boundary-tube avoidance!
    let projS1 : {x : ClosedD2 // (x : Euc 2) ≠ 0} → BoundaryS1 := fun x =>
      ⟨‖(x.1 : Euc 2)‖⁻¹ • (x.1 : Euc 2), by
        rw [BoundaryS1, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr x.2), inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]⟩
    have hproj_cont : Continuous projS1 :=
      (((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀
        fun x => norm_ne_zero_iff.mpr x.2).smul
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    let D0_fun : ClosedD2 → Euc4 := fun x =>
      if hx : (x : Euc 2) = 0 then 0 else ‖(x : Euc 2)‖ • γM (projS1 ⟨x, hx⟩)
    obtain ⟨Mγ, hMγ⟩ := isCompact_univ.exists_bound_of_continuousOn (f := γM) γM.continuous.continuousOn
    have hD0_cont : Continuous D0_fun := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx0 : (x : Euc 2) = 0
      · rw [Metric.continuousAt_iff]
        intro ε hε
        let M1 : ℝ := max Mγ 1
        have hM1 : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        refine ⟨ε / M1, div_pos hε hM1, fun y hy => ?_⟩
        have hDx0 : D0_fun x = 0 := by dsimp [D0_fun]; rw [dite_eq_left hx0]
        rw [hDx0, dist_zero_right]
        dsimp [D0_fun]
        by_cases hy0 : (y : Euc 2) = 0
        · rw [dite_eq_left hy0, norm_zero]; exact hε
        · rw [dite_eq_right hy0, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          have hy_lt : ‖(y : Euc 2)‖ < ε / M1 := by
            simpa [Subtype.dist_eq, hx0, dist_zero_right] using hy
          have hγle : ‖γM (projS1 ⟨y, hy0⟩)‖ ≤ M1 :=
            (hMγ _ (mem_univ _)).trans (le_max_left _ _)
          calc ‖(y : Euc 2)‖ * ‖γM (projS1 ⟨y, hy0⟩)‖
              ≤ ‖(y : Euc 2)‖ * M1 := mul_le_mul_of_nonneg_left hγle (norm_nonneg _)
            _ < (ε / M1) * M1 := mul_lt_mul_of_pos_right hy_lt hM1
            _ = ε := div_mul_cancel₀ ε hM1.ne'
      · let U : Set ClosedD2 := {y : ClosedD2 | (y : Euc 2) ≠ 0}
        have hU_open : IsOpen U := isOpen_ne.preimage continuous_subtype_val
        have hContOn : ContinuousOn D0_fun U := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hg : Continuous (fun y : U => ‖(y.1 : Euc 2)‖ • γM (projS1 y)) :=
            (continuous_subtype_val.comp continuous_subtype_val).norm.smul
              (γM.continuous.comp hproj_cont)
          convert hg using 1
          funext y; dsimp [Set.domRestrict, D0_fun]; exact dite_eq_right y.2
        exact hContOn.continuousAt (hU_open.mem_nhds hx0)
    let D0 : C(ClosedD2, Euc4) := ⟨D0_fun, hD0_cont⟩
    have hD0_bdy : ∀ z : BoundaryS1, D0 (boundaryS1ToD2 z) = γM z := fun z => by
      have hz1 : ‖((boundaryS1ToD2 z) : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
      have hne : ((boundaryS1ToD2 z) : Euc 2) ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at hz1; norm_num at hz1
      have hproj_eq : projS1 ⟨boundaryS1ToD2 z, hne⟩ = z := by
        apply Subtype.ext
        change ‖(z : Euc 2)‖⁻¹ • (z : Euc 2) = (z : Euc 2)
        rw [norm_eq_one_of_boundaryS1 z, inv_one, one_smul]
      change D0_fun (boundaryS1ToD2 z) = γM z
      dsimp [D0_fun]; rw [dite_eq_right hne, hz1, one_smul, hproj_eq]
    have hD0_le : ∀ x : ClosedD2, (shellControlAt a4ShellRadius (D0 x)).1 ≤ fR z_max := fun x => by
      change (shellControlAt a4ShellRadius (D0_fun x)).1 ≤ fR z_max
      dsimp [D0_fun]
      by_cases hx0 : (x : Euc 2) = 0
      · rw [dite_eq_left hx0]
        have h0 : (shellControlAt a4ShellRadius 0).1 = 0 := by
          rw [shellControlAt_eq_zero_of_norm_le (by rw [norm_zero]; exact a4ShellRadius_pos.le)]
        rw [h0]; exact (rSub (γ z_max)).2
      · rw [dite_eq_right hx0]
        set z := projS1 ⟨x, hx0⟩
        have hnorm_le : ‖‖(x : Euc 2)‖ • γM z‖ ≤ ‖γM z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_closedD2 x)
        have hle_z : (shellControlAt a4ShellRadius (‖(x : Euc 2)‖ • γM z)).1 ≤ fR z :=
          max_le_max_left 0 (sub_le_sub_right hnorm_le a4ShellRadius)
        exact hle_z.trans (hz_max (mem_univ z))
    -- Separate compact `Set.range γM` from compact `B` by a positive distance `d_gap > 0`!
    have hcptAtt : CompactSpace attachingRegion := by
      have hsub : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
        isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
      exact isCompact_iff_compactSpace.mp hsub.isCompact
    have hB_cpt : IsCompact B := by
      dsimp [B]; rw [empty_union]
      exact isCompact_iUnion fun i => isCompact_range (witnessBoundary i).isEmbedding.continuous
    have hγM_cpt : IsCompact (Set.range γM) := isCompact_range γM.continuous
    have hγM_disj_B : Disjoint (Set.range γM) B := by
      rw [Set.disjoint_left]; rintro _ ⟨z, rfl⟩ hzB; exact (γ z).2 hzB
    obtain ⟨d_gap, hd_gap_pos, hd_gap⟩ :=
      a4_exists_pos_dist_of_compact_disjoint hγM_cpt hB_cpt hγM_disj_B
        ⟨γM hneS1.choose, hneS1.choose, rfl⟩
    let ρt : ℝ := min (1 / 16) (d_gap / 8)
    have hρt_pos : 0 < ρt := lt_min (by norm_num) (by positivity)
    have hρt_le : ρt ≤ 1 / 16 := min_le_left _ _
    let Core : Fin 2 → Set Euc4 := fun k =>
      a4BdyTube ρt k '' {p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64) | Outer.q3Gauge p.2.1 ≤ 1}
    have hB_sub_Core : B ⊆ ⋃ k : Fin 2, Core k := by
      rintro x (hx | hx)
      · exact False.elim hx
      · rcases mem_iUnion.mp hx with ⟨i, q, rfl⟩
        let θ : BoundaryS1 := ⟨q.1.1, q.2⟩
        let y : Outer.Q3Open (1 + 1 / 64) :=
          ⟨WithLp.toLp 2 ![(0 : ℝ), (q.1.2 : Euc 2) 0, (q.1.2 : Euc 2) 1], by
            change Outer.q3Gauge _ < 1 + 1 / 64
            unfold Outer.q3Gauge
            have hnorm_le : Real.sqrt ((q.1.2 : Euc 2) 0 ^ 2 + (q.1.2 : Euc 2) 1 ^ 2) ≤ 1 := by
              have h1 := norm_le_one_of_closedD2 q.1.2
              have hsq := EuclideanSpace.norm_sq_eq (q.1.2 : Euc 2)
              rw [Fin.sum_univ_two] at hsq
              simp only [Real.norm_eq_abs, sq_abs] at hsq
              rw [← hsq, Real.sqrt_sq (norm_nonneg _)]; exact h1
            exact max_lt (by norm_num) (lt_of_le_of_lt hnorm_le (by norm_num))⟩
        have hy_le : Outer.q3Gauge y.1 ≤ 1 := by
          unfold Outer.q3Gauge
          have hnorm_le : Real.sqrt ((q.1.2 : Euc 2) 0 ^ 2 + (q.1.2 : Euc 2) 1 ^ 2) ≤ 1 := by
            have h1 := norm_le_one_of_closedD2 q.1.2
            have hsq := EuclideanSpace.norm_sq_eq (q.1.2 : Euc 2)
            rw [Fin.sum_univ_two] at hsq
            simp only [Real.norm_eq_abs, sq_abs] at hsq
            rw [← hsq, Real.sqrt_sq (norm_nonneg _)]; exact h1
          exact max_le (by change |(0 : ℝ)| ≤ 1; norm_num) hnorm_le
        refine mem_iUnion.mpr ⟨i, (θ, y), hy_le, ?_⟩
        fin_cases i
        · ext k; fin_cases k <;>
            simp [a4BdyTube, a4BdyTube0, witnessBoundary, witnessBoundary0,
              scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4, θ, y]
        · change bentDiffeoEuc4 (a4BdyTube0 ρt (θ, y)) = witnessBoundary1.map q
          congr 1; ext k; fin_cases k <;>
            simp [a4BdyTube0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4, θ, y]
    have hD0_bdy_disj : Disjoint (Set.range (fun z : BoundaryS1 => D0 (boundaryS1ToD2 z)))
        (⋃ k : Fin 2, Core k) := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, rfl⟩ hmem
      dsimp only at hmem
      rw [hD0_bdy z] at hmem
      rcases mem_iUnion.mp hmem with ⟨k, ⟨θ, y⟩, hy_le, hEq⟩
      have hy0 : |y.1 0| ≤ 1 := (le_max_left _ _).trans hy_le
      have hy12 : Real.sqrt (y.1 1 ^ 2 + y.1 2 ^ 2) ≤ 1 := (le_max_right _ _).trans hy_le
      have hv_mem : (WithLp.toLp 2 ![y.1 1, y.1 2] : Euc 2) ∈ ClosedD2 := by
        rw [ClosedD2, mem_closedBall_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![y.1 1, y.1 2] : Euc 2)‖ ^ 2 = y.1 1 ^ 2 + y.1 2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
        have hle1 : y.1 1 ^ 2 + y.1 2 ^ 2 ≤ 1 := by
          have := Real.sq_sqrt (by positivity : 0 ≤ y.1 1 ^ 2 + y.1 2 ^ 2)
          nlinarith [Real.sqrt_nonneg (y.1 1 ^ 2 + y.1 2 ^ 2)]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![y.1 1, y.1 2] : Euc 2)]
      let q : attachingRegion := ⟨(boundaryS1ToD2 θ, ⟨WithLp.toLp 2 ![y.1 1, y.1 2], hv_mem⟩), θ.2⟩
      have hb_in : (witnessBoundary k).map q ∈ B :=
        Or.inr (mem_iUnion.mpr ⟨k, q, rfl⟩)
      have hdist_ge : d_gap ≤ dist (γM z) ((witnessBoundary k).map q) :=
        hd_gap (γM z) ⟨z, rfl⟩ _ hb_in
      have hdist_le : dist (a4BdyTube ρt k (θ, y)) ((witnessBoundary k).map q) ≤ 4 * ρt := by
        rw [dist_eq_norm]
        have hθsq : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
          have hn : ‖θ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
          simpa [Real.norm_eq_abs, sq_abs] using hn
        have hθ0 : |θ.1 0| ≤ 1 := by nlinarith [sq_nonneg (θ.1 1), sq_abs (θ.1 0), abs_nonneg (θ.1 0)]
        have hθ1 : |θ.1 1| ≤ 1 := by nlinarith [sq_nonneg (θ.1 0), sq_abs (θ.1 1), abs_nonneg (θ.1 1)]
        fin_cases k
        · change ‖a4BdyTube0 ρt (θ, y) - witnessBoundary0.map q‖ ≤ 4 * ρt
          have hsq : ‖a4BdyTube0 ρt (θ, y) - witnessBoundary0.map q‖ ^ 2 = (ρt * y.1 0) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
            simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
            have ha0 : a4BdyTube0 ρt (θ, y) 0 = (1 + ρt * y.1 0) * θ.1 0 := rfl
            have ha1 : a4BdyTube0 ρt (θ, y) 1 = (1 + ρt * y.1 0) * θ.1 1 := rfl
            have ha2 : a4BdyTube0 ρt (θ, y) 2 = (1 / 16 : ℝ) * y.1 1 := rfl
            have ha3 : a4BdyTube0 ρt (θ, y) 3 = (1 / 16 : ℝ) * y.1 2 := rfl
            have hb0 : witnessBoundary0.map q 0 = θ.1 0 := rfl
            have hb1 : witnessBoundary0.map q 1 = θ.1 1 := rfl
            have hb2 : witnessBoundary0.map q 2 = (1 / 16 : ℝ) * y.1 1 := rfl
            have hb3 : witnessBoundary0.map q 3 = (1 / 16 : ℝ) * y.1 2 := rfl
            rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
            calc ((1 + ρt * y.1 0) * θ.1 0 - θ.1 0) ^ 2 +
                 ((1 + ρt * y.1 0) * θ.1 1 - θ.1 1) ^ 2 +
                 ((1 / 16 : ℝ) * y.1 1 - (1 / 16 : ℝ) * y.1 1) ^ 2 +
                 ((1 / 16 : ℝ) * y.1 2 - (1 / 16 : ℝ) * y.1 2) ^ 2
                = (ρt * y.1 0) ^ 2 * (θ.1 0 ^ 2 + θ.1 1 ^ 2) := by ring
              _ = (ρt * y.1 0) ^ 2 := by rw [hθsq, mul_one]
          have hle : (ρt * y.1 0) ^ 2 ≤ (4 * ρt) ^ 2 := by
            have hy0_sq : y.1 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (y.1 0)]
            nlinarith [sq_nonneg ρt]
          nlinarith only [hsq, hle, hρt_pos, norm_nonneg (a4BdyTube0 ρt (θ, y) - witnessBoundary0.map q)]
        · change ‖bentDiffeoEuc4 (a4BdyTube0 ρt (θ, y)) - bentDiffeoEuc4 (witnessBoundary0.map q)‖ ≤ 4 * ρt
          let a := a4BdyTube0 ρt (θ, y)
          let b := witnessBoundary0.map q
          have hd0 : a 0 - b 0 = (ρt * y.1 0) * θ.1 0 := by
            change (1 + ρt * y.1 0) * θ.1 0 - θ.1 0 = _; ring
          have hd1 : a 1 - b 1 = (ρt * y.1 0) * θ.1 1 := by
            change (1 + ρt * y.1 0) * θ.1 1 - θ.1 1 = _; ring
          have hd2 : a 2 = b 2 := rfl
          have hd3 : a 3 = b 3 := rfl
          have hab1 : |a 1 + b 1| ≤ 3 := by
            have ha1 : a 1 = (1 + ρt * y.1 0) * θ.1 1 := rfl
            have hb1 : b 1 = θ.1 1 := rfl
            rw [ha1, hb1]
            have h1 := abs_le.mp hy0; have h2 := abs_le.mp hθ1
            have hρy1 : -1 ≤ ρt * y.1 0 := by nlinarith only [hρt_pos, hρt_le, h1.1]
            have hρy2 : ρt * y.1 0 ≤ 1 := by nlinarith only [hρt_pos, hρt_le, h1.2]
            have hfac1 : 0 ≤ 1 + ρt * y.1 0 := by linarith only [hρy1]
            have hfac2 : 1 + ρt * y.1 0 ≤ 2 := by linarith only [hρy2]
            rw [abs_le]; constructor <;> nlinarith only [hfac1, hfac2, h2.1, h2.2]
          have hsq : ‖bentDiffeoEuc4 a - bentDiffeoEuc4 b‖ ^ 2 ≤ (4 * ρt) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
            simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
            have hba0 : bentDiffeoEuc4 a 0 = a 0 := rfl
            have hba1 : bentDiffeoEuc4 a 1 = a 1 := rfl
            have hba2 : bentDiffeoEuc4 a 2 = a 1 ^ 2 - 1 / 4 + a 2 := rfl
            have hba3 : bentDiffeoEuc4 a 3 = a 0 + a 3 := rfl
            have hbb0 : bentDiffeoEuc4 b 0 = b 0 := rfl
            have hbb1 : bentDiffeoEuc4 b 1 = b 1 := rfl
            have hbb2 : bentDiffeoEuc4 b 2 = b 1 ^ 2 - 1 / 4 + b 2 := rfl
            have hbb3 : bentDiffeoEuc4 b 3 = b 0 + b 3 := rfl
            rw [hba0, hba1, hba2, hba3, hbb0, hbb1, hbb2, hbb3]
            have h2diff : a 1 ^ 2 - 1 / 4 + a 2 - (b 1 ^ 2 - 1 / 4 + b 2) =
                (a 1 - b 1) * (a 1 + b 1) := by rw [hd2]; ring
            have h3diff : a 0 + a 3 - (b 0 + b 3) = a 0 - b 0 := by rw [hd3]; ring
            rw [h2diff, h3diff, hd0, hd1]
            have hy0_sq : y.1 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hy0, abs_nonneg (y.1 0)]
            have hθ0_sq : θ.1 0 ^ 2 ≤ 1 := by nlinarith only [hθsq, sq_nonneg (θ.1 1)]
            have hθ1_sq : θ.1 1 ^ 2 ≤ 1 := by nlinarith only [hθsq, sq_nonneg (θ.1 0)]
            have hab1_sq : (a 1 + b 1) ^ 2 ≤ 9 := by rw [← sq_abs]; nlinarith only [hab1, abs_nonneg (a 1 + b 1)]
            have hρy_sq : (ρt * y.1 0) ^ 2 ≤ ρt ^ 2 := by rw [mul_pow]; nlinarith only [hy0_sq, sq_nonneg ρt]
            have ht1 : (ρt * y.1 0 * θ.1 0) ^ 2 ≤ ρt ^ 2 := by rw [mul_pow]; nlinarith only [hρy_sq, hθ0_sq, sq_nonneg (ρt * y.1 0)]
            have ht2 : (ρt * y.1 0 * θ.1 1) ^ 2 ≤ ρt ^ 2 := by rw [mul_pow]; nlinarith only [hρy_sq, hθ1_sq, sq_nonneg (ρt * y.1 0)]
            have ht3 : (ρt * y.1 0 * θ.1 1 * (a 1 + b 1)) ^ 2 ≤ 9 * ρt ^ 2 := by
              rw [mul_pow]; nlinarith only [ht2, hab1_sq, sq_nonneg (ρt * y.1 0 * θ.1 1)]
            linarith only [ht1, ht2, ht3, sq_nonneg ρt]
          exact le_of_sq_le_sq hsq (by positivity)
      rw [hEq] at hdist_le
      have hρt_gap : 4 * ρt ≤ d_gap / 2 := by linarith [min_le_right (1 / 16 : ℝ) (d_gap / 8)]
      linarith
    obtain ⟨E, hE_disj, hE_bdy, hE_move⟩ :=
      Outer.exists_disc_avoid_codim3_circleTubes_4d (a4BdyTube ρt)
        (a4_isOpenEmbedding_bdyTube hρt_pos hρt_le)
        (a4_bdyTube_pairwise_disjoint hρt_pos hρt_le)
        (locallyFinite_of_finite _) D0 hD0_bdy_disj
    have hE_notB : ∀ x : ClosedD2, E x ∉ B := fun x hxB =>
      Set.disjoint_left.mp hE_disj ⟨x, rfl⟩ (hB_sub_Core hxB)
    let E_sub : C(ClosedD2, {y : Euc4 // y ∉ B}) :=
      ⟨fun x => ⟨E x, hE_notB x⟩, E.continuous.subtype_mk hE_notB⟩
    refine ⟨E_sub, fun z => Subtype.ext ((hE_bdy z).trans (hD0_bdy z)), ?_⟩
    have hdiam_chain : HasControlDiameter rSub (chainControlRadius ρ 2 (by omega)) (Set.range E_sub) :=
      a4_hasControlDiameter_of_range_Icc_boundaryS1 hrSub_cont γ hγ_small E_sub z_min z_max fun x => by
        refine ⟨?_, ?_⟩
        · change fR z_min ≤ (shellControlAt a4ShellRadius (E x)).1
          rw [hmin0]; exact (shellControlAt a4ShellRadius (E x)).2
        · change (shellControlAt a4ShellRadius (E x)).1 ≤ fR z_max
          rcases hE_move x with hEq | ⟨k, _, hEk⟩
          · rw [hEq]; exact hD0_le x
          · have hmem : E x ∈ Metric.closedBall (0 : Euc4) a4ShellRadius :=
              a4_bdyTube_subset_shellClosedBall hρt_pos hρt_le k hEk
            have h0 : (shellControlAt a4ShellRadius (E x)).1 = 0 :=
              congrArg Subtype.val (shellControlAt_eq_zero_of_norm_le
                (by simpa [Metric.mem_closedBall, dist_zero_right] using hmem))
            rw [h0]; exact (rSub (γ z_max)).2
    exact hasControlDiameter_mono_radius (fun t => chainControlRadius_le_self ρ (by omega) t) hdiam_chain
  · -- Case 2: `0 < r_min` — `‖γ z‖ ∈ [R + r_min, R + r_max]`, spherical-shell contraction avoids `B`!
    have hmin_pos : 0 < fR z_min := lt_of_le_of_ne (rSub (γ z_min)).2 (Ne.symm hmin0)
    have hγ_shell : ∀ z : BoundaryS1,
        a4ShellRadius + fR z_min ≤ ‖γM z‖ ∧ ‖γM z‖ ≤ a4ShellRadius + fR z_max := fun z => by
      have hge : fR z_min ≤ fR z := hz_min (mem_univ z)
      have hle : fR z ≤ fR z_max := hz_max (mem_univ z)
      have hpos_z : 0 < fR z := lt_of_lt_of_le hmin_pos hge
      have hmax_eq : fR z = ‖γM z‖ - a4ShellRadius := by
        dsimp [fR, rSub, γM, shellControlAt] at hpos_z ⊢
        rcases le_total 0 (‖(γ z).1‖ - a4ShellRadius) with h | h
        · exact max_eq_right h
        · rw [max_eq_left h] at hpos_z; exact False.elim (lt_irrefl 0 hpos_z)
      exact ⟨by linarith, by linarith⟩
    have hmin_le_max : fR z_min ≤ fR z_max := hz_min (mem_univ z_max)
    obtain ⟨F_raw, hF_bdy, hF_shell⟩ := exists_spherical_shell_nullhomotopy_euc4
      (by linarith [a4ShellRadius_pos] : 0 < a4ShellRadius + fR z_min)
      (by linarith : a4ShellRadius + fR z_min ≤ a4ShellRadius + fR z_max) γM hγ_shell
    have hF_notB : ∀ x : ClosedD2, F_raw x ∉ B := fun x hxB => by
      rcases hxB with hx | hx
      · exact hx
      · rcases mem_iUnion.mp hx with ⟨i, hi⟩
        have hlt : ‖F_raw x‖ < a4ShellRadius := by
          simpa [Metric.mem_ball, dist_zero_right] using a4_witnessBoundary_subset_shellBall i hi
        linarith [(hF_shell x).1]
    let F_sub : C(ClosedD2, {y : Euc4 // y ∉ B}) :=
      ⟨fun x => ⟨F_raw x, hF_notB x⟩, F_raw.continuous.subtype_mk hF_notB⟩
    refine ⟨F_sub, fun z => Subtype.ext (hF_bdy z), ?_⟩
    have hdiam_chain : HasControlDiameter rSub (chainControlRadius ρ 2 (by omega)) (Set.range F_sub) :=
      a4_hasControlDiameter_of_range_Icc_boundaryS1 hrSub_cont γ hγ_small F_sub z_min z_max fun x => by
        have h1 := (hF_shell x).1
        have h2 := (hF_shell x).2
        have hmax_eq : (rSub (F_sub x)).1 = ‖F_raw x‖ - a4ShellRadius :=
          max_eq_right (by change 0 ≤ ‖F_raw x‖ - a4ShellRadius; linarith only [h1, hmin_pos])
        change fR z_min ≤ (rSub (F_sub x)).1 ∧ (rSub (F_sub x)).1 ≤ fR z_max
        rw [hmax_eq]; exact ⟨by linarith, by linarith⟩
    exact hasControlDiameter_mono_radius (fun t => chainControlRadius_le_self ρ (by omega) t) hdiam_chain

/-! ### Part 5 — Concrete `TwoScaleGenuineSmoothCInfDETInput`, `Stage3CassonGeometricData`, and Refutations -/

private lemma a4_exists_diagChart (δ : ControlRadius) (i : Fin 2) :
    Nonempty (SmoothTransverseChart (shellControlAt a4ShellRadius) δ
      ((∅ : Set Euc4) ∪ ⋃ l : Fin 2, Set.range (witnessBoundary l).map)
      (Set.range (witnessDisc i).core) (Set.range (a4WitnessDual i).core)
      ((witnessDisc i).core witnessHitD2)) := by
  have hcptAtt : CompactSpace attachingRegion := by
    have hsub : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hsub.isCompact
  have hB_closed : IsClosed ((∅ : Set Euc4) ∪ ⋃ l : Fin 2, Set.range (witnessBoundary l).map) :=
    isClosed_empty.union
      (isClosed_iUnion_of_finite fun l => (isCompact_range (witnessBoundary l).isEmbedding.continuous).isClosed)
  have hhit_notB : (witnessDisc i).core witnessHitD2 ∉
      ((∅ : Set Euc4) ∪ ⋃ l : Fin 2, Set.range (witnessBoundary l).map) := by
    rintro (h0 | hmem)
    · exact h0
    · rcases mem_iUnion.mp hmem with ⟨l, hl⟩
      by_cases hli : l = i
      · subst hli
        have hint : (witnessDisc l).core witnessHitD2 ∈ (witnessDisc l).framing '' handleInterior :=
          ⟨(witnessHitD2, ⟨0, mem_closedBall_self zero_le_one⟩),
            ⟨witnessHitD2_mem_openD2, Metric.mem_ball_self zero_lt_one⟩, rfl⟩
        exact Set.disjoint_left.mp (a4_witnessDisc_int_disjoint_bdy l) hint hl
      · exact Set.disjoint_left.mp (a4_witnessDisc_disjoint_bdy_ne i l (Ne.symm hli))
          ⟨(witnessHitD2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ hl
  have hEq_pt : discCoreMap4D (witnessDisc i) witnessHitD2.1 =
      sphereLocalCoreMap4D (a4WitnessDual i) northPoleS2 0 := by
    have hnp : sphereLocalParam4D northPoleS2 0 = northPoleS2.1 := by
      have hge : 0 ≤ northPoleS2.1 2 := by simp [northPoleS2]
      unfold sphereLocalParam4D; rw [ite_eq_left hge]
      ext k; fin_cases k <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    have hL : discCoreMap4D (witnessDisc i) witnessHitD2.1 = (witnessDisc i).core witnessHitD2 :=
      (witnessDisc i).extMap_eq (witnessHitD2, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hR : sphereLocalCoreMap4D (a4WitnessDual i) northPoleS2 0 = (a4WitnessDual i).core northPoleS2 := by
      change (a4WitnessDual i).extMap (sphereLocalParam4D northPoleS2 0, 0) = _
      rw [hnp]; exact (a4WitnessDual i).extMap_eq northPoleS2 ⟨0, mem_closedBall_self zero_le_one⟩
    rw [hL, hR]
    exact (a4_disc_inter_a4Dual_unique i _ _).mpr ⟨rfl, rfl⟩
  have htrans : IsManifoldTransverseAt 4 (discCoreMap4D (witnessDisc i))
      (sphereLocalCoreMap4D (a4WitnessDual i) northPoleS2) witnessHitD2.1 0 := by
    intro _
    have hsgn := a4_disc_dual_sign_eq_one i
    have hcoord : sphereLocalCoord4D northPoleS2 = 0 := by
      ext k; fin_cases k <;> simp [sphereLocalCoord4D, northPoleS2]
    rw [hcoord] at hsgn
    unfold manifoldTransverseSign4D at hsgn; dsimp only at hsgn
    rw [a4Euc4Orientation_chartAt_eq_one, one_mul] at hsgn
    have hdet_ne : LinearMap.det
        (transverseDiffMap (show 2 + 2 = 4 by norm_num)
          (discCoreMap4D (witnessDisc i))
          (sphereLocalCoreMap4D (a4WitnessDual i) northPoleS2)
          witnessHitD2.1 0).toLinearMap ≠ 0 := by
      intro h0
      change transverseSign (show 2 + 2 = 4 by norm_num)
        (discCoreMap4D (witnessDisc i))
        (sphereLocalCoreMap4D (a4WitnessDual i) northPoleS2)
        witnessHitD2.1 0 = 1 at hsgn
      unfold transverseSign at hsgn
      rw [h0] at hsgn; norm_num at hsgn
    exact (transverseDiffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num) _ _ _ _).mp hdet_ne
  have hf_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (witnessDisc i)) OpenD2 := by
    have hcd0 : ContDiff ℝ ∞ (fun u : Euc 2 => euc2ProdToEuc4 (u, (0 : Euc 2))) :=
      contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)
    exact ((witnessDisc i).contMDiff_extMap.comp hcd0.contMDiff).contMDiffOn
  have hg_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (sphereLocalCoreMap4D (a4WitnessDual i) northPoleS2) OpenD2 := by
    have hσ_cd : ContDiff ℝ ∞ (sphereLocalParam4D northPoleS2) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinusOriented
    exact ((a4WitnessDual i).contMDiff_extMap.comp
      (hσ_cd.prodMk contDiff_const).contMDiff).contMDiffOn
  have hnotB' : discCoreMap4D (witnessDisc i) witnessHitD2.1 ∉
      ((∅ : Set Euc4) ∪ ⋃ l : Fin 2, Set.range (witnessBoundary l).map) := by
    change (witnessDisc i).extMap (handleToEuc4 (witnessHitD2, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ _
    rwa [(witnessDisc i).extMap_eq (witnessHitD2, ⟨0, mem_closedBall_self zero_le_one⟩)]
  obtain ⟨T⟩ := exists_smoothTransverseChart_of_manifold_transverse
    (continuous_shellControlAt a4ShellRadius) δ hB_closed
    Metric.isOpen_ball Metric.isOpen_ball hf_sm hg_sm
    witnessHitD2_mem_openD2 (Metric.mem_ball_self zero_lt_one) hEq_pt hnotB' htrans
  have hA_sub : discCoreMap4D (witnessDisc i) '' OpenD2 ⊆ Set.range (witnessDisc i).core := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨u, Metric.ball_subset_closedBall hu⟩,
      ((witnessDisc i).extMap_eq (⟨u, Metric.ball_subset_closedBall hu⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
  have hB_sub : sphereLocalCoreMap4D (a4WitnessDual i) northPoleS2 '' OpenD2 ⊆
      Set.range (a4WitnessDual i).core := by
    rintro _ ⟨v, _, rfl⟩
    have hge : 0 ≤ northPoleS2.1 2 := by simp [northPoleS2]
    have hS2 : sphereLocalParam4D northPoleS2 v ∈ SphereS2 := by
      unfold sphereLocalParam4D; rw [ite_eq_left hge]; exact sphereS2HemispherePlus_mem_sphere v
    exact ⟨⟨sphereLocalParam4D northPoleS2 v, hS2⟩,
      ((a4WitnessDual i).extMap_eq ⟨sphereLocalParam4D northPoleS2 v, hS2⟩
        ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩
  exact ⟨{
    chart := T.chart
    center_eq := by
      rw [T.center_eq]
      exact (witnessDisc i).extMap_eq (witnessHitD2, ⟨0, mem_closedBall_self zero_le_one⟩)
    scale_four := T.scale_four
    imgBall_small := T.imgBall_small
    planeA_subset := T.planeA_subset.trans hA_sub
    planeB_subset := T.planeB_subset.trans hB_sub }⟩

private def a4DiagDual (δ : ControlRadius) (i : Fin 2) :
    SignedDeltaAlgebraicallyDual (shellControlAt a4ShellRadius) δ
      ((∅ : Set Euc4) ∪ ⋃ l : Fin 2, Set.range (witnessBoundary l).map)
      (witnessDisc i).core (a4WitnessDual i).core where
  points := {p : ClosedD2 × SphereS2 | (witnessDisc i).core p.1 = (a4WitnessDual i).core p.2}
  finite := by
    refine ({(witnessHitD2, northPoleS2)} : Set (ClosedD2 × SphereS2)).toFinite.subset ?_
    rintro ⟨u, x⟩ hux
    rw [a4WitnessDual_core_eq] at hux
    fin_cases i
    · rcases (witnessDisc0_inter_witnessDual0_unique u x).mp hux with ⟨rfl, rfl⟩; rfl
    · rcases (witnessDisc1_inter_witnessDual1_unique u x).mp hux with ⟨rfl, rfl⟩; rfl
  eq_coincidence := rfl
  sign := fun _ => true
  distinguished := ⟨(witnessHitD2, northPoleS2), by
    rw [a4WitnessDual_core_eq]
    fin_cases i
    · exact (witnessDisc0_inter_witnessDual0_unique _ _).mpr ⟨rfl, rfl⟩
    · exact (witnessDisc1_inter_witnessDual1_unique _ _).mpr ⟨rfl, rfl⟩⟩
  distinguished_pos := rfl
  restInvolution := fun p => False.elim (by
    apply p.2; apply Subtype.ext; rcases p with ⟨⟨⟨u, x⟩, hux⟩, _⟩
    rw [a4WitnessDual_core_eq] at hux
    fin_cases i
    · rcases (witnessDisc0_inter_witnessDual0_unique u x).mp hux with ⟨rfl, rfl⟩; rfl
    · rcases (witnessDisc1_inter_witnessDual1_unique u x).mp hux with ⟨rfl, rfl⟩; rfl)
  rest_involutive := fun p => False.elim (by
    apply p.2; apply Subtype.ext; rcases p with ⟨⟨⟨u, x⟩, hux⟩, _⟩
    rw [a4WitnessDual_core_eq] at hux
    fin_cases i
    · rcases (witnessDisc0_inter_witnessDual0_unique u x).mp hux with ⟨rfl, rfl⟩; rfl
    · rcases (witnessDisc1_inter_witnessDual1_unique u x).mp hux with ⟨rfl, rfl⟩; rfl)
  rest_no_fixed := fun p => False.elim (by
    apply p.2; apply Subtype.ext; rcases p with ⟨⟨⟨u, x⟩, hux⟩, _⟩
    rw [a4WitnessDual_core_eq] at hux
    fin_cases i
    · rcases (witnessDisc0_inter_witnessDual0_unique u x).mp hux with ⟨rfl, rfl⟩; rfl
    · rcases (witnessDisc1_inter_witnessDual1_unique u x).mp hux with ⟨rfl, rfl⟩; rfl)
  rest_opposite_sign := fun p => False.elim (by
    apply p.2; apply Subtype.ext; rcases p with ⟨⟨⟨u, x⟩, hux⟩, _⟩
    rw [a4WitnessDual_core_eq] at hux
    fin_cases i
    · rcases (witnessDisc0_inter_witnessDual0_unique u x).mp hux with ⟨rfl, rfl⟩; rfl
    · rcases (witnessDisc1_inter_witnessDual1_unique u x).mp hux with ⟨rfl, rfl⟩; rfl)
  rest_whitney := fun p => False.elim (by
    apply p.2; apply Subtype.ext; rcases p with ⟨⟨⟨u, x⟩, hux⟩, _⟩
    rw [a4WitnessDual_core_eq] at hux
    fin_cases i
    · rcases (witnessDisc0_inter_witnessDual0_unique u x).mp hux with ⟨rfl, rfl⟩; rfl
    · rcases (witnessDisc1_inter_witnessDual1_unique u x).mp hux with ⟨rfl, rfl⟩; rfl)

/-- Concrete faithful `TwoScaleGenuineSmoothCInfDETInput (shellControlAt a4ShellRadius) δ ∅ (Fin 2)`
for ANY control radius `δ : ControlRadius`, with genuinely intersecting discs `witnessDisc 0, 1`! -/
def a4WitnessDETInput (δ : ControlRadius) :
    TwoScaleGenuineSmoothCInfDETInput (shellControlAt a4ShellRadius) δ (∅ : Set Euc4) (Fin 2) where
  K_closed := ∅
  isClosed_K_closed := isClosed_empty
  K_closed_subset := Subset.rfl
  orient := a4Euc4Orientation
  proper_r := proper_shellControlAt a4ShellRadius
  continuous_r := continuous_shellControlAt a4ShellRadius
  boundary := witnessBoundary
  isClosed_K_union_bdy := by
    have hcptAtt : CompactSpace attachingRegion := by
      have hsub : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
        isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
      exact isCompact_iff_compactSpace.mp hsub.isCompact
    exact isClosed_empty.union
      (isClosed_iUnion_of_finite fun l => (isCompact_range (witnessBoundary l).isEmbedding.continuous).isClosed)
  pairwise_disjoint_boundary := witnessBoundary_pairwise_disjoint
  one_connected_all := fun ρ _ =>
    isDeltaEtaOneConnected_mono
      (isDeltaOneConnected_shellControlAt a4ShellRadius a4ShellRadius_pos ρ)
      (fun t => chainControlRadius_le_self ρ (by omega) t) (fun _ => le_rfl)
  one_connected_compl_all := fun ρ _ => a4_one_connected_compl_all ρ
  discCInf := witnessDisc
  disc_small := fun i => hasControlDiameter_shellControlAt_of_subset_closedBall δ
    ((a4_witnessDisc_subset_shellBall i).trans Metric.ball_subset_closedBall)
  disc_bijective_fderiv := fun i p => witnessDisc_bijective_fderiv i (handleToEuc4 p)
  disc_dp_open := fun i x y hne hEq => False.elim (hne (by
    fin_cases i
    · exact witnessDisc0_core_injective hEq
    · exact witnessDisc1_core_injective hEq))
  disc_finite_dp := fun i => Set.finite_empty.subset (by
    rintro ⟨x, y⟩ ⟨hne, hEq⟩
    exact hne (by
      fin_cases i
      · exact witnessDisc0_core_injective hEq
      · exact witnessDisc1_core_injective hEq))
  disc_disjoint_bdy_ne := a4_witnessDisc_disjoint_bdy_ne
  disc_int_disjoint_bdy := a4_witnessDisc_int_disjoint_bdy
  dualCInf := a4WitnessDual
  dual_small := fun i => hasControlDiameter_shellControlAt_of_subset_closedBall δ
    ((a4_witnessDual_subset_shellBall i).trans Metric.ball_subset_closedBall)
  dual_disjoint_bdy := a4WitnessDual_disjoint_bdy
  dual_bijective_fderiv := a4WitnessDual_bijective_fderiv
  locally_finite := locallyFinite_of_finite _
  diag_dual := a4DiagDual δ
  off_diag_trivial := fun i j hij => signedDeltaAlgebraicallyTrivial_of_disjoint (by
    rw [a4WitnessDual_core_eq]
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact witnessDisc0_disjoint_witnessDual1
    · exact witnessDisc1_disjoint_witnessDual0
    · exact False.elim (hij rfl))
  dual_off_diag_trivial := fun i j hij => signedDeltaAlgebraicallyTrivial_of_disjoint (by
    rw [a4WitnessDual_core_eq, a4WitnessDual_core_eq]
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact witnessDual0_disjoint_witnessDual1
    · exact witnessDual0_disjoint_witnessDual1.symm
    · exact False.elim (hij rfl))
  dual_self_trivial := fun i =>
    { finite_self := Set.finite_empty.subset (by
        rintro ⟨x, y⟩ ⟨hne, hEq⟩
        exact hne (a4WitnessDual_core_injective i hEq))
      sign := fun p => False.elim (p.2.1 (a4WitnessDual_core_injective i p.2.2))
      inv := fun p => False.elim (p.2.1 (a4WitnessDual_core_injective i p.2.2))
      involutive := fun p => False.elim (p.2.1 (a4WitnessDual_core_injective i p.2.2))
      no_fixed := fun p => False.elim (p.2.1 (a4WitnessDual_core_injective i p.2.2))
      opposite_sign := fun p => False.elim (p.2.1 (a4WitnessDual_core_injective i p.2.2))
      controlled_whitney := fun p => False.elim (p.2.1 (a4WitnessDual_core_injective i p.2.2)) }
  diag_sign_eq := fun i p => by
    rcases p with ⟨⟨u, x⟩, hux⟩
    rcases (a4_disc_inter_a4Dual_unique i u x).mp hux with ⟨rfl, rfl⟩
    change signToInt true = manifoldTransverseSign4D a4Euc4Orientation
      (discCoreMap4D (witnessDisc i)) (sphereLocalCoreMap4D (a4WitnessDual i) northPoleS2)
      witnessHitD2.1 (sphereLocalCoord4D northPoleS2)
    rw [a4_disc_dual_sign_eq_one i]
    rfl
  off_diag_sign_eq := fun _ _ _ p => False.elim p.2
  dual_off_diag_sign_eq := fun _ _ _ p => False.elim p.2
  dual_self_sign_eq := fun i p => False.elim (p.2.1 (a4WitnessDual_core_injective i p.2.2))
  diag_charts := fun i p =>
    let hp1 : p.1.1 = witnessHitD2 := ((a4_disc_inter_a4Dual_unique i p.1.1 p.1.2).mp p.2).1
    let T := Classical.choice (a4_exists_diagChart δ i)
    { chart := T.chart
      center_eq := by rw [T.center_eq, hp1]
      scale_four := T.scale_four
      imgBall_small := T.imgBall_small
      planeA_subset := T.planeA_subset
      planeB_subset := T.planeB_subset }
  off_diag_charts := fun _ _ _ p => False.elim p.2
  dual_off_diag_charts := fun _ _ _ p => False.elim p.2
  dual_self_charts := fun i p => False.elim (p.2.1 (a4WitnessDual_core_injective i p.2.2))

/-- Concrete `Stage3CassonGeometricData (a4WitnessDETInput δ_geom) δ_casson` whose two framed discs
intersect transversely in the opposite-sign pair `{(xPosEuc4, xPosEuc4), (xNegEuc4, xNegEuc4)}`. -/
def a4WitnessCassonData (δ_geom δ_casson : ControlRadius) :
    Stage3CassonGeometricData (a4WitnessDETInput δ_geom) δ_casson where
  F := witnessDisc
  G := a4WitnessDual
  F_small := fun i => hasControlDiameter_shellControlAt_of_subset_closedBall δ_casson
    ((a4_witnessDisc_subset_shellBall i).trans Metric.ball_subset_closedBall)
  G_small := fun i => hasControlDiameter_shellControlAt_of_subset_closedBall δ_casson
    ((a4_witnessDual_subset_shellBall i).trans Metric.ball_subset_closedBall)
  FG_lf := locallyFinite_of_finite _
  F_int_disj_bdy := a4_witnessDisc_int_disjoint_bdy
  F_disj_bdy_ne := a4_witnessDisc_disjoint_bdy_ne
  G_disj_bdy := a4WitnessDual_disjoint_bdy
  F_bij := fun i p => witnessDisc_bijective_fderiv i (handleToEuc4 p)
  G_bij := a4WitnessDual_bijective_fderiv
  F_dp_open := fun i x y hne hEq => False.elim (hne (by
    fin_cases i
    · exact witnessDisc0_core_injective hEq
    · exact witnessDisc1_core_injective hEq))
  diag := fun i => ⟨witnessHitD2, northPoleS2, by
    rw [a4WitnessDual_core_eq]
    fin_cases i
    · exact (witnessDisc0_inter_witnessDual0_unique _ _).mpr ⟨rfl, rfl⟩
    · exact (witnessDisc1_inter_witnessDual1_unique _ _).mpr ⟨rfl, rfl⟩⟩
  diag_unique := fun i x₁ x₂ u₁ u₂ h1 h2 => by
    rw [a4WitnessDual_core_eq] at h1 h2
    fin_cases i
    · rcases (witnessDisc0_inter_witnessDual0_unique x₁ u₁).mp h1 with ⟨rfl, rfl⟩
      rcases (witnessDisc0_inter_witnessDual0_unique x₂ u₂).mp h2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rcases (witnessDisc1_inter_witnessDual1_unique x₁ u₁).mp h1 with ⟨rfl, rfl⟩
      rcases (witnessDisc1_inter_witnessDual1_unique x₂ u₂).mp h2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  off_diag := fun i j hij => by
    rw [a4WitnessDual_core_eq]
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact witnessDisc0_disjoint_witnessDual1
    · exact witnessDisc1_disjoint_witnessDual0
    · exact False.elim (hij rfl)
  FG_transv := fun i j x u hEq => by
    have hEq' := hEq
    rw [a4WitnessDual_core_eq] at hEq'
    fin_cases i <;> fin_cases j
    · rcases (witnessDisc0_inter_witnessDual0_unique x u).mp hEq' with ⟨rfl, rfl⟩
      change manifoldTransverseSign4D a4Euc4Orientation
        (discCoreMap4D (witnessDisc 0)) (sphereLocalCoreMap4D (a4WitnessDual 0) northPoleS2)
        witnessHitD2.1 (sphereLocalCoord4D northPoleS2) ≠ 0
      rw [a4_disc_dual_sign_eq_one 0]; norm_num
    · exact False.elim (Set.disjoint_left.mp witnessDisc0_disjoint_witnessDual1 ⟨x, rfl⟩ ⟨u, hEq'.symm⟩)
    · exact False.elim (Set.disjoint_left.mp witnessDisc1_disjoint_witnessDual0 ⟨x, rfl⟩ ⟨u, hEq'.symm⟩)
    · rcases (witnessDisc1_inter_witnessDual1_unique x u).mp hEq' with ⟨rfl, rfl⟩
      change manifoldTransverseSign4D a4Euc4Orientation
        (discCoreMap4D (witnessDisc 1)) (sphereLocalCoreMap4D (a4WitnessDual 1) northPoleS2)
        witnessHitD2.1 (sphereLocalCoord4D northPoleS2) ≠ 0
      rw [a4_disc_dual_sign_eq_one 1]; norm_num
  FF_ne_balanced := fun i j hij => by
    have hpair : ∀ (sgn : ClosedD2 × ClosedD2 → ℤ),
        sgn (xPosEuc4, xPosEuc4) = 1 → sgn (xNegEuc4, xNegEuc4) = -1 →
        IsAlgebraicallyBalanced
          ({(xPosEuc4, xPosEuc4), (xNegEuc4, xNegEuc4)} : Set (ClosedD2 × ClosedD2)) sgn := by
      intro sgn hpos hneg
      refine ⟨Set.toFinite _, ?_, ⟨?_⟩⟩
      · rintro p (rfl | rfl)
        · exact Or.inl hpos
        · exact Or.inr hneg
      · exact
          { toFun := fun _ => ⟨(xNegEuc4, xNegEuc4), Or.inr rfl, hneg⟩
            invFun := fun _ => ⟨(xPosEuc4, xPosEuc4), Or.inl rfl, hpos⟩
            left_inv := fun ⟨p, hp, hs⟩ => by
              apply Subtype.ext
              rcases hp with rfl | rfl
              · rfl
              · rw [hneg] at hs; norm_num at hs
            right_inv := fun ⟨p, hp, hs⟩ => by
              apply Subtype.ext
              rcases hp with rfl | rfl
              · rw [hpos] at hs; norm_num at hs
              · rfl }
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · change IsAlgebraicallyBalanced
        {p : ClosedD2 × ClosedD2 | witnessDisc0.core p.1 = witnessDisc1.core p.2}
        (fun p => manifoldTransverseSign4D a4Euc4Orientation
          (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1) p.1.1 p.2.1)
      have hset : {p : ClosedD2 × ClosedD2 | witnessDisc0.core p.1 = witnessDisc1.core p.2} =
          {(xPosEuc4, xPosEuc4), (xNegEuc4, xNegEuc4)} := by
        ext ⟨x, y⟩; simp [witnessDisc0_inter_witnessDisc1_exact, Prod.ext_iff]
      rw [hset]
      exact hpair _ a4_disc0_disc1_sign_xPos a4_disc0_disc1_sign_xNeg
    · change IsAlgebraicallyBalanced
        {p : ClosedD2 × ClosedD2 | witnessDisc1.core p.1 = witnessDisc0.core p.2}
        (fun p => manifoldTransverseSign4D a4Euc4Orientation
          (discCoreMap4D witnessDisc1) (discCoreMap4D witnessDisc0) p.1.1 p.2.1)
      have hset : {p : ClosedD2 × ClosedD2 | witnessDisc1.core p.1 = witnessDisc0.core p.2} =
          {(xPosEuc4, xPosEuc4), (xNegEuc4, xNegEuc4)} := by
        ext ⟨x, y⟩
        constructor
        · intro h
          rcases (witnessDisc0_inter_witnessDisc1_exact y x).mp h.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (h | h)
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ((witnessDisc0_inter_witnessDisc1_exact xPosEuc4 xPosEuc4).mpr (Or.inl ⟨rfl, rfl⟩)).symm
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ((witnessDisc0_inter_witnessDisc1_exact xNegEuc4 xNegEuc4).mpr (Or.inr ⟨rfl, rfl⟩)).symm
      rw [hset]
      exact hpair _ a4_disc1_disc0_sign_xPos a4_disc1_disc0_sign_xNeg
    · exact False.elim (hij rfl)
  FF_self_balanced := fun i => by
    change IsAlgebraicallyBalanced
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (witnessDisc i).core p.1 = (witnessDisc i).core p.2} _
    have hemp : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (witnessDisc i).core p.1 = (witnessDisc i).core p.2} = ∅ := by
      ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hne hEq; exact hne (by fin_cases i; exact witnessDisc0_core_injective hEq; exact witnessDisc1_core_injective hEq)
    rw [hemp]; exact IsAlgebraicallyBalanced.empty _
  GG_ne_balanced := fun i j hij => by
    have hemp : {p : SphereS2 × SphereS2 | (a4WitnessDual i).core p.1 = (a4WitnessDual j).core p.2} = ∅ := by
      ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hEq; rw [a4WitnessDual_core_eq, a4WitnessDual_core_eq] at hEq
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact Set.disjoint_left.mp witnessDual0_disjoint_witnessDual1 ⟨x, rfl⟩ ⟨y, hEq.symm⟩
      · exact Set.disjoint_left.mp witnessDual0_disjoint_witnessDual1 ⟨y, rfl⟩ ⟨x, hEq⟩
      · exact hij rfl
    rw [hemp]; exact IsAlgebraicallyBalanced.empty _
  GG_self_balanced := fun i => by
    have hemp : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (a4WitnessDual i).core p.1 = (a4WitnessDual i).core p.2} = ∅ := by
      ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hne hEq; exact hne (a4WitnessDual_core_injective i hEq)
    rw [hemp]; exact IsAlgebraicallyBalanced.empty _
  no_triple := fun a b c hab hac hbc hEq_ab hEq_ac => by
    have hhit_ne_dp : ∀ (x : ClosedD2), x = xPosEuc4 ∨ x = xNegEuc4 → x ≠ witnessHitD2 := fun x hx hEq => by
      rcases hx with rfl | rfl
      · have := congrArg (fun u : ClosedD2 => (u : Euc 2) 0) hEq; simp [xPosEuc4, witnessHitD2] at this
      · have := congrArg (fun u : ClosedD2 => (u : Euc 2) 0) hEq; simp [xNegEuc4, witnessHitD2] at this
    have hF0_ne_G1 : ∀ u y, witnessDisc0.core u ≠ a4WitnessDual1.core y := fun u y h => by
      rw [a4WitnessDual1_core_eq] at h
      exact Set.disjoint_left.mp witnessDisc0_disjoint_witnessDual1 ⟨u, rfl⟩ ⟨y, h.symm⟩
    have hF1_ne_G0 : ∀ u y, witnessDisc1.core u ≠ a4WitnessDual0.core y := fun u y h => by
      rw [a4WitnessDual0_core_eq] at h
      exact Set.disjoint_left.mp witnessDisc1_disjoint_witnessDual0 ⟨u, rfl⟩ ⟨y, h.symm⟩
    have hG0_ne_G1 : ∀ y₁ y₂, a4WitnessDual0.core y₁ ≠ a4WitnessDual1.core y₂ := fun y₁ y₂ h => by
      rw [a4WitnessDual0_core_eq, a4WitnessDual1_core_eq] at h
      exact Set.disjoint_left.mp witnessDual0_disjoint_witnessDual1 ⟨y₁, rfl⟩ ⟨y₂, h.symm⟩
    have hF0F1_G0 : ∀ u₀ u₁ y₀, witnessDisc0.core u₀ = witnessDisc1.core u₁ →
        witnessDisc0.core u₀ ≠ a4WitnessDual0.core y₀ := fun u₀ u₁ y₀ h01 h0g => by
      rw [a4WitnessDual0_core_eq] at h0g
      have hhit := ((witnessDisc0_inter_witnessDual0_unique u₀ y₀).mp h0g).1
      rcases (witnessDisc0_inter_witnessDisc1_exact u₀ u₁).mp h01 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hhit_ne_dp xPosEuc4 (Or.inl rfl) hhit
      · exact hhit_ne_dp xNegEuc4 (Or.inr rfl) hhit
    have hF0F1_G1 : ∀ u₀ u₁ y₁, witnessDisc0.core u₀ = witnessDisc1.core u₁ →
        witnessDisc0.core u₀ ≠ a4WitnessDual1.core y₁ := fun u₀ _ y₁ _ => hF0_ne_G1 u₀ y₁
    have hG0_inj : Function.Injective a4WitnessDual0.core := a4WitnessDual_core_injective 0
    have hG1_inj : Function.Injective a4WitnessDual1.core := a4WitnessDual_core_injective 1
    rcases a with ⟨ia, xa⟩ | ⟨ia, ya⟩ <;> rcases b with ⟨ib, xb⟩ | ⟨ib, yb⟩ <;>
      rcases c with ⟨ic, xc⟩ | ⟨ic, yc⟩ <;>
      simp only [sheetCore] at hEq_ab hEq_ac <;>
      fin_cases ia <;> fin_cases ib <;> fin_cases ic
    · exact hab (congrArg Sum.inl (Prod.ext rfl (witnessDisc0_core_injective hEq_ab)))
    · exact hab (congrArg Sum.inl (Prod.ext rfl (witnessDisc0_core_injective hEq_ab)))
    · exact hac (congrArg Sum.inl (Prod.ext rfl (witnessDisc0_core_injective hEq_ac)))
    · exact hbc (congrArg Sum.inl (Prod.ext rfl (witnessDisc1_core_injective (hEq_ab.symm.trans hEq_ac))))
    · exact hbc (congrArg Sum.inl (Prod.ext rfl (witnessDisc0_core_injective (hEq_ab.symm.trans hEq_ac))))
    · exact hac (congrArg Sum.inl (Prod.ext rfl (witnessDisc1_core_injective hEq_ac)))
    · exact hab (congrArg Sum.inl (Prod.ext rfl (witnessDisc1_core_injective hEq_ab)))
    · exact hab (congrArg Sum.inl (Prod.ext rfl (witnessDisc1_core_injective hEq_ab)))
    · exact hab (congrArg Sum.inl (Prod.ext rfl (witnessDisc0_core_injective hEq_ab)))
    · exact hab (congrArg Sum.inl (Prod.ext rfl (witnessDisc0_core_injective hEq_ab)))
    · exact hF0F1_G0 xa xb yc hEq_ab hEq_ac
    · exact hF0F1_G1 xa xb yc hEq_ab hEq_ac
    · exact hF1_ne_G0 xa yc hEq_ac
    · exact hF0F1_G1 xb xa yc hEq_ab.symm (hEq_ab.symm.trans hEq_ac)
    · exact hab (congrArg Sum.inl (Prod.ext rfl (witnessDisc1_core_injective hEq_ab)))
    · exact hab (congrArg Sum.inl (Prod.ext rfl (witnessDisc1_core_injective hEq_ab)))
    · exact hac (congrArg Sum.inl (Prod.ext rfl (witnessDisc0_core_injective hEq_ac)))
    · exact hF0F1_G0 xa xc yb hEq_ac hEq_ab
    · exact hF0_ne_G1 xa yb hEq_ab
    · exact hF0_ne_G1 xa yb hEq_ab
    · exact hF1_ne_G0 xa yb hEq_ab
    · exact hF1_ne_G0 xa yb hEq_ab
    · exact hF0F1_G1 xc xa yb hEq_ac.symm (hEq_ac.symm.trans hEq_ab)
    · exact hac (congrArg Sum.inl (Prod.ext rfl (witnessDisc1_core_injective hEq_ac)))
    · exact hbc (congrArg Sum.inr (Prod.ext rfl (hG0_inj (hEq_ab.symm.trans hEq_ac))))
    · exact hG0_ne_G1 yb yc (hEq_ab.symm.trans hEq_ac)
    · exact hF0_ne_G1 xa yb hEq_ab
    · exact hF0_ne_G1 xa yb hEq_ab
    · exact hF1_ne_G0 xa yb hEq_ab
    · exact hF1_ne_G0 xa yb hEq_ab
    · exact hG0_ne_G1 yc yb (hEq_ac.symm.trans hEq_ab)
    · exact hbc (congrArg Sum.inr (Prod.ext rfl (hG1_inj (hEq_ab.symm.trans hEq_ac))))
    · exact hbc (congrArg Sum.inl (Prod.ext rfl (witnessDisc0_core_injective (hEq_ab.symm.trans hEq_ac))))
    · exact hF0F1_G0 xb xc ya (hEq_ab.symm.trans hEq_ac) hEq_ab.symm
    · exact hF1_ne_G0 xb ya hEq_ab.symm
    · exact hF1_ne_G0 xb ya hEq_ab.symm
    · exact hF0_ne_G1 xb ya hEq_ab.symm
    · exact hF0_ne_G1 xb ya hEq_ab.symm
    · exact hF0F1_G1 xc xb ya (hEq_ac.symm.trans hEq_ab) hEq_ac.symm
    · exact hbc (congrArg Sum.inl (Prod.ext rfl (witnessDisc1_core_injective (hEq_ab.symm.trans hEq_ac))))
    · exact hac (congrArg Sum.inr (Prod.ext rfl (hG0_inj hEq_ac)))
    · exact hG0_ne_G1 ya yc hEq_ac
    · exact hF1_ne_G0 xb ya hEq_ab.symm
    · exact hF1_ne_G0 xb ya hEq_ab.symm
    · exact hF0_ne_G1 xb ya hEq_ab.symm
    · exact hF0_ne_G1 xb ya hEq_ab.symm
    · exact hG0_ne_G1 yc ya hEq_ac.symm
    · exact hac (congrArg Sum.inr (Prod.ext rfl (hG1_inj hEq_ac)))
    · exact hab (congrArg Sum.inr (Prod.ext rfl (hG0_inj hEq_ab)))
    · exact hab (congrArg Sum.inr (Prod.ext rfl (hG0_inj hEq_ab)))
    · exact hG0_ne_G1 ya yb hEq_ab
    · exact hG0_ne_G1 ya yb hEq_ab
    · exact hG0_ne_G1 yb ya hEq_ab.symm
    · exact hG0_ne_G1 yb ya hEq_ab.symm
    · exact hab (congrArg Sum.inr (Prod.ext rfl (hG1_inj hEq_ab)))
    · exact hab (congrArg Sum.inr (Prod.ext rfl (hG1_inj hEq_ab)))
    · exact hab (congrArg Sum.inr (Prod.ext rfl (hG0_inj hEq_ab)))
    · exact hab (congrArg Sum.inr (Prod.ext rfl (hG0_inj hEq_ab)))
    · exact hG0_ne_G1 ya yb hEq_ab
    · exact hG0_ne_G1 ya yb hEq_ab
    · exact hG0_ne_G1 yb ya hEq_ab.symm
    · exact hG0_ne_G1 yb ya hEq_ab.symm
    · exact hab (congrArg Sum.inr (Prod.ext rfl (hG1_inj hEq_ab)))
    · exact hab (congrArg Sum.inr (Prod.ext rfl (hG1_inj hEq_ab)))

/-- **COMPILED REFUTATION OF `P1AWhitneyCompletionHyp_prepared`**:
The original prepared Whitney completion target (`BKKPR15_16Stage4PreparedReduction4D.lean:364`)
is **FALSE as typed** because any `Q : P1APreparedStage3Output η_fill P` must have pairwise
disjoint distinct disc cores (`preparedStage3Output_disjoint_distinct_disc_cores`), whereas
`a4WitnessCassonData` has genuinely intersecting discs `(A.F 0).core xPosEuc4 = (A.F 1).core xPosEuc4`! -/
theorem not_p1aWhitneyCompletionHyp_prepared :
    ¬ P1AWhitneyCompletionHyp_prepared := by
  intro hW
  let η : ControlRadius := constControlRadius 1 one_pos
  let P := a4WitnessDETInput (p1aGeometricRadius η)
  let A := a4WitnessCassonData (p1aGeometricRadius η) (p1aCassonRadius η)
  obtain ⟨Q, hF_eq, _⟩ := hW η P A
  have hdisj := preparedStage3Output_disjoint_distinct_disc_cores Q (by decide : (0 : Fin 2) ≠ 1)
  have h0 : (Q.S.F' 0).core xPosEuc4 = (witnessDisc 0).core xPosEuc4 :=
    congrArg (fun f : C(ClosedD2, Euc4) => f xPosEuc4) (hF_eq 0)
  have h1 : (Q.S.F' 1).core xPosEuc4 = (witnessDisc 1).core xPosEuc4 :=
    congrArg (fun f : C(ClosedD2, Euc4) => f xPosEuc4) (hF_eq 1)
  have hhit : (witnessDisc 0).core xPosEuc4 = (witnessDisc 1).core xPosEuc4 :=
    (witnessDisc0_inter_witnessDisc1_exact xPosEuc4 xPosEuc4).mpr (Or.inl ⟨rfl, rfl⟩)
  exact Set.disjoint_left.mp hdisj ⟨xPosEuc4, h0⟩ ⟨xPosEuc4, h1.trans hhit.symm⟩

/-- **COMPILED REFUTATION OF `P1AWhitneyCompletionHyp_fineTorus`**:
The adopted V3 fine-scale Whitney completion residual (`BKKPR15_16Stage4V3FineInput4D.lean:103`)
is ALSO **FALSE as typed** for the exact same structural obstruction! -/
theorem not_p1aWhitneyCompletionHyp_fineTorus :
    ¬ P1AWhitneyCompletionHyp_fineTorus := by
  intro hW
  let η : ControlRadius := constControlRadius 1 one_pos
  let P := a4WitnessDETInput (p1aPreparedGeometricRadius η)
  let A := a4WitnessCassonData (p1aPreparedGeometricRadius η) (p1aPreparedCassonRadius η)
  obtain ⟨Q, hF_eq, _⟩ := hW η P A
  have hdisj := preparedStage3Output_disjoint_distinct_disc_cores Q (by decide : (0 : Fin 2) ≠ 1)
  have h0 : (Q.S.F' 0).core xPosEuc4 = (witnessDisc 0).core xPosEuc4 :=
    congrArg (fun f : C(ClosedD2, Euc4) => f xPosEuc4) (hF_eq 0)
  have h1 : (Q.S.F' 1).core xPosEuc4 = (witnessDisc 1).core xPosEuc4 :=
    congrArg (fun f : C(ClosedD2, Euc4) => f xPosEuc4) (hF_eq 1)
  have hhit : (witnessDisc 0).core xPosEuc4 = (witnessDisc 1).core xPosEuc4 :=
    (witnessDisc0_inter_witnessDisc1_exact xPosEuc4 xPosEuc4).mpr (Or.inl ⟨rfl, rfl⟩)
  exact Set.disjoint_left.mp hdisj ⟨xPosEuc4, h0⟩ ⟨xPosEuc4, h1.trans hhit.symm⟩

end A4Refutation

#print axioms Poincare4DModern.Core.not_p1aWhitneyCompletionHyp_prepared
#print axioms Poincare4DModern.Core.not_p1aWhitneyCompletionHyp_fineTorus

end Poincare4DModern.Core
