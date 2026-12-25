import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_A3_EuclideanHeight2Model4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Explicit Embedded Height-1 Model Grope Inside `StandardHandle` (Helper Lane A3)

Constructs a genuine embedded genus-1 height-1 `SmoothModelGrope4D standardUnitBoundaryA3 1`
living **entirely inside `Set.range handleToEuc4`**, with:
- boundary literally `standardUnitBoundaryA3` (`p ↦ handleToEuc4 p.1`),
- `bodyCarrier \ Set.range standardUnitBoundaryA3.map ⊆ handleToEuc4 '' {p | (p.1 : Euc2) ∈ OpenD2}`,
- `capsCarrier ⊆ handleToEuc4 '' handleInterior`,
- injective, pairwise disjoint, zero-double-point basis caps (`childA` and `childB`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section UnitHandleGrope_A3

/-- Canonical standard unit boundary `p ↦ handleToEuc4 p.1` in `Euc4` with empty obstacle. -/
def standardUnitBoundaryA3 : FramedDiskBoundary Euc4 ∅ where
  map p := handleToEuc4 p.1
  isEmbedding := isEmbedding_handleToEuc4.comp IsEmbedding.subtypeVal
  disjoint_obstacle := disjoint_empty _

@[simp] lemma standardUnitBoundaryA3_map (p : attachingRegion) :
    standardUnitBoundaryA3.map p = handleToEuc4 p.1 := rfl

private lemma euc4ToEuc2Prod_euc2ProdToEuc4CLM (p : Euc2 × Euc2) :
    euc4ToEuc2Prod (euc2ProdToEuc4CLM p) = p := euc4ToEuc2Prod_euc2ProdToEuc4 p

private lemma euc4FstCLM_euc2ProdToEuc4 (p : Euc2 × Euc2) :
    euc4FstCLM (euc2ProdToEuc4 p) = p.1 := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 p)).1 = p.1
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma euc4SndCLM_euc2ProdToEuc4 (p : Euc2 × Euc2) :
    euc4SndCLM (euc2ProdToEuc4 p) = p.2 := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 p)).2 = p.2
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma euc4FstCLM_handleToEuc4 (p : StandardHandle) :
    euc4FstCLM (handleToEuc4 p) = (p.1 : Euc2) := euc4FstCLM_euc2ProdToEuc4 _

private lemma euc4SndCLM_handleToEuc4 (p : StandardHandle) :
    euc4SndCLM (handleToEuc4 p) = (p.2 : Euc2) := euc4SndCLM_euc2ProdToEuc4 _

/-! ### Section 1: Rational affine straightening `lAffMapA3` and `C^2` chord error `errChA3` -/

private def qRatA3 (v : Euc2) : Euc2 :=
  WithLp.toLp 2 ![v 0 - v 1, v 0 + v 1]

private def qRatInvA3 (w : Euc2) : Euc2 :=
  WithLp.toLp 2 ![(w 0 + w 1) / 2, (w 1 - w 0) / 2]

private def qRatInvCLMA3 : Euc2 →L[ℝ] Euc2 :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
    ({ toFun := fun w => ![(w 0 + w 1) / 2, (w 1 - w 0) / 2]
       map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
       map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring } :
      Euc2 →ₗ[ℝ] (Fin 2 → ℝ))).toContinuousLinearMap

private lemma qRatInvCLMA3_apply (w : Euc2) : qRatInvCLMA3 w = qRatInvA3 w := by
  ext i; fin_cases i <;> rfl

private lemma norm_qRatInvA3 (w : Euc2) : ‖qRatInvA3 w‖ ≤ ‖w‖ := by
  have hsq : ‖qRatInvA3 w‖ ^ 2 = ‖w‖ ^ 2 / 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp [qRatInvA3]; ring
  nlinarith [norm_nonneg (qRatInvA3 w), norm_nonneg w]

private def flipV0A3 (v : Euc2) : Euc2 :=
  WithLp.toLp 2 ![-(v 0), v 1]

private def flipV0CLMA3 : Euc2 →L[ℝ] Euc2 :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp
    ({ toFun := fun v => ![-(v 0), v 1]
       map_add' := fun x y => by
         ext i; fin_cases i
         · simp; ring
         · simp
       map_smul' := fun c x => by ext i; fin_cases i <;> simp } :
      Euc2 →ₗ[ℝ] (Fin 2 → ℝ))).toContinuousLinearMap

private lemma flipV0CLMA3_apply (v : Euc2) : flipV0CLMA3 v = flipV0A3 v := by
  ext i; fin_cases i <;> rfl

private lemma norm_flipV0A3 (v : Euc2) : ‖flipV0A3 v‖ = ‖v‖ := by
  have hsq : ‖flipV0A3 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp [flipV0A3]
  nlinarith [norm_nonneg (flipV0A3 v), norm_nonneg v]

private lemma rot3pi4_flipV2_eq_qRatInv_flipV0 (v : Euc2) :
    (Real.sqrt 2)⁻¹ • rotAngle2D (3 * Real.pi / 4) (flipV2 v) = qRatInvA3 (flipV0A3 v) := by
  have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i; fin_cases i
  · change (Real.sqrt 2)⁻¹ * (Real.cos (3 * Real.pi / 4) * v 0 - Real.sin (3 * Real.pi / 4) * -(v 1)) =
      (-(v 0) + v 1) / 2
    rw [hcos, hsin]; field_simp [hs2]; ring
  · change (Real.sqrt 2)⁻¹ * (Real.sin (3 * Real.pi / 4) * v 0 + Real.cos (3 * Real.pi / 4) * -(v 1)) =
      (v 1 - -(v 0)) / 2
    rw [hcos, hsin]; field_simp [hs2]; ring

private lemma norm_euc4FstCLM_le (z : Euc4) : ‖euc4FstCLM z‖ ≤ ‖z‖ := by
  have hsq : ‖euc4FstCLM z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [euc2_norm_sq_expand, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
  nlinarith [norm_nonneg (euc4FstCLM z), norm_nonneg z]

private lemma norm_euc4SndCLM_le (z : Euc4) : ‖euc4SndCLM z‖ ≤ ‖z‖ := by
  have hsq : ‖euc4SndCLM z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [euc2_norm_sq_expand, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  nlinarith [norm_nonneg (euc4SndCLM z), norm_nonneg z]

private lemma norm_euc2ProdToEuc4_sq (u v : Euc2) :
    ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
  simp only [euc2ProdToEuc4, mkEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.norm_eq_abs, sq_abs]
  ring

private def lAffMapA3 (z : Euc4) : Euc4 :=
  let p := euc4ToEuc2Prod z
  euc2ProdToEuc4
    (WithLp.toLp 2 ![p.1 1, p.2 1],
     WithLp.toLp 2 ![4 * (p.1 0 - 1) - 4 * (p.2 0 - 1), 4 * (p.1 0 - 1) + 4 * (p.2 0 - 1)])

private def lAffInvMapA3 (w : Euc4) : Euc4 :=
  let p := euc4ToEuc2Prod w
  euc2ProdToEuc4
    (WithLp.toLp 2 ![1 + (p.2 0 + p.2 1) / 8, p.1 0],
     WithLp.toLp 2 ![1 + (p.2 1 - p.2 0) / 8, p.1 1])

private def lAffLinCLMA3 : Euc4 →L[ℝ] Euc4 :=
  ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap.comp
    ({ toFun := fun z => ![z 1, z 3, 4 * z 0 - 4 * z 2, 4 * z 0 + 4 * z 2]
       map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
       map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring } :
      Euc4 →ₗ[ℝ] (Fin 4 → ℝ))).toContinuousLinearMap

private def lAffBasePtA3 : Euc4 := euc2ProdToEuc4 (torusBaseE0, torusBaseE0)

private lemma lAffMapA3_eq_lin (z : Euc4) :
    lAffMapA3 z = lAffLinCLMA3 (z - lAffBasePtA3) := by
  ext i; fin_cases i <;>
    simp [lAffMapA3, lAffLinCLMA3, lAffBasePtA3, euc4ToEuc2Prod, euc2ProdToEuc4,
      mkEuc4, mkEuc2, torusBaseE0]

private lemma lAffMapA3_leftInv (z : Euc4) : lAffInvMapA3 (lAffMapA3 z) = z := by
  ext i; fin_cases i <;>
    simp [lAffMapA3, lAffInvMapA3, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc4, mkEuc2] <;> ring

private lemma lAffMapA3_rightInv (w : Euc4) : lAffMapA3 (lAffInvMapA3 w) = w := by
  ext i; fin_cases i <;>
    simp [lAffMapA3, lAffInvMapA3, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc4, mkEuc2] <;> ring

private lemma contDiff_lAffMapA3 : ContDiff ℝ ∞ lAffMapA3 := by
  have heq : lAffMapA3 = fun z => lAffLinCLMA3 (z - lAffBasePtA3) := funext lAffMapA3_eq_lin
  rw [heq]; exact lAffLinCLMA3.contDiff.comp (contDiff_id.sub contDiff_const)

private lemma contDiff_lAffInvMapA3 : ContDiff ℝ ∞ lAffInvMapA3 := by
  let L : Euc4 →L[ℝ] Euc4 :=
    ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap.comp
      ({ toFun := fun w => ![(w 2 + w 3) / 8, w 0, (w 3 - w 2) / 8, w 1]
         map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
         map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring } :
        Euc4 →ₗ[ℝ] (Fin 4 → ℝ))).toContinuousLinearMap
  have heq : lAffInvMapA3 = fun w => lAffBasePtA3 + L w := by
    funext w; ext i; fin_cases i <;>
      simp [lAffInvMapA3, lAffBasePtA3, L, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc4, mkEuc2, torusBaseE0]
  rw [heq]; exact contDiff_const.add L.contDiff

private def lAffDiffeoA3 : SmoothDiffeo4D Euc4 where
  toHomeomorph := ⟨⟨lAffMapA3, lAffInvMapA3, lAffMapA3_leftInv, lAffMapA3_rightInv⟩,
    contDiff_lAffMapA3.continuous, contDiff_lAffInvMapA3.continuous⟩
  contMDiff_fwd := contDiff_lAffMapA3.contMDiff
  contMDiff_bwd := contDiff_lAffInvMapA3.contMDiff

private lemma lAffMapA3_bijective_fderiv (z : Euc4) : Bijective (fderiv ℝ lAffMapA3 z) :=
  bijective_fderiv_of_local_leftInverse_A3
    (contDiff_lAffMapA3.differentiable (by simp) z)
    (contDiff_lAffInvMapA3.differentiable (by simp) (lAffMapA3 z))
    (Filter.Eventually.of_forall lAffMapA3_leftInv)

private lemma lAffMapA3_norm_bound {z : Euc4} (hz : ‖z‖ ≤ 2) : ‖lAffMapA3 z‖ < 25 := by
  have hc (i : Fin 4) : |z i| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z i).trans hz
  have h0 := abs_le.mp (hc 0); have h1 := abs_le.mp (hc 1)
  have h2 := abs_le.mp (hc 2); have h3 := abs_le.mp (hc 3)
  have hsq : ‖lAffMapA3 z‖ ^ 2 =
      z 1 ^ 2 + z 3 ^ 2 + (4 * (z 0 - 1) - 4 * (z 2 - 1)) ^ 2 +
        (4 * (z 0 - 1) + 4 * (z 2 - 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [lAffMapA3, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc4, mkEuc2]
  have h1s : z 1 ^ 2 ≤ 4 := by nlinarith
  have h3s : z 3 ^ 2 ≤ 4 := by nlinarith
  have h0s : (z 0 - 1) ^ 2 ≤ 9 := by nlinarith
  have h2s : (z 2 - 1) ^ 2 ≤ 9 := by nlinarith
  have hsum : (4 * (z 0 - 1) - 4 * (z 2 - 1)) ^ 2 + (4 * (z 0 - 1) + 4 * (z 2 - 1)) ^ 2 =
      32 * (z 0 - 1) ^ 2 + 32 * (z 2 - 1) ^ 2 := by ring
  nlinarith [norm_nonneg (lAffMapA3 z)]

private def phiChA3 (z : Euc4) : Euc4 :=
  lAffMapA3 (torusChordMap (euc2ProdToEuc4 (euc4FstCLM z, qRatInvA3 (euc4SndCLM z))))

private def errChA3 (z : Euc4) : Euc4 := phiChA3 z - z

private lemma phiChA3_zero : phiChA3 0 = 0 := by
  ext i; fin_cases i <;>
    simp [phiChA3, lAffMapA3, torusChordMap, torusThickMap, chordS1, qRatInvA3,
      euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc4, mkEuc2]

private lemma errChA3_zero : errChA3 0 = 0 := by simp [errChA3, phiChA3_zero]

private lemma phiChA3_smooth : ContDiffOn ℝ ∞ phiChA3 (Metric.ball (0 : Euc4) (1 / 2)) := by
  let L_gA : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (qRatInvCLMA3.comp euc4SndCLM))
  have harg : (fun z : Euc4 => euc2ProdToEuc4 (euc4FstCLM z, qRatInvA3 (euc4SndCLM z))) = L_gA := by
    funext z; simp [L_gA, qRatInvCLMA3_apply]; rfl
  have hmaps : MapsTo L_gA (Metric.ball 0 (1 / 2)) chordDomA3 := fun z hz => by
    have hzn : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
    have h1 := norm_euc4FstCLM_le z
    have h2 := norm_euc4SndCLM_le z
    refine ⟨?_, ?_⟩
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4CLM _)).1‖ < 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4CLM]
      change ‖euc4FstCLM z‖ < 1; linarith
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4CLM _)).2‖ < 3 / 2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4CLM]
      change ‖qRatInvCLMA3 (euc4SndCLM z)‖ < 3 / 2
      rw [qRatInvCLMA3_apply]
      exact (norm_qRatInvA3 _).trans_lt (by linarith)
  have hEq : phiChA3 = lAffMapA3 ∘ torusChordMap ∘ L_gA := by
    funext z; simp only [phiChA3, Function.comp_apply]
    have hz := congrFun harg z; rw [hz]
  rw [hEq]
  exact contDiff_lAffMapA3.comp_contDiffOn (chordMap_smooth_A3.comp L_gA.contDiff.contDiffOn hmaps)

private lemma errChA3_smooth : ContDiffOn ℝ ∞ errChA3 (Metric.ball (0 : Euc4) (1 / 2)) :=
  phiChA3_smooth.sub contDiffOn_id

private lemma hasDerivAt_chordS1_zero :
    HasDerivAt chordS1 (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc2) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2) 0 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp)).congr_deriv (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => t * Real.sqrt (1 - t ^ 2 / 4)) 1 0 := by
    have hsq : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 4) 0 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (((hasDerivAt_id (0 : ℝ)).pow 2).div_const 4)
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp)).congr_deriv (by norm_num)
    have hrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2 / 4)) 0 0 := by
      have h := (Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) - (0 : ℝ) ^ 2 / 4 ≠ 0)).comp (0 : ℝ) hsq
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun t => rfl)).congr_deriv (by norm_num)
    have hm := (hasDerivAt_id (0 : ℝ)).mul hrt
    exact (hm.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp)).congr_deriv (by norm_num)
  have hpi : HasDerivAt (fun t : ℝ => ![1 - t ^ 2 / 2, t * Real.sqrt (1 - t ^ 2 / 4)])
      ![(0 : ℝ), 1] 0 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa using h0
    · simpa using h1
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hpi

private lemma fderiv_phiChA3_zero : fderiv ℝ phiChA3 0 = ContinuousLinearMap.id ℝ Euc4 := by
  have hproj (i : Fin 2) (v : Euc2) : EuclideanSpace.proj (𝕜 := ℝ) i v = v i := rfl
  let L_gA : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (qRatInvCLMA3.comp euc4SndCLM))
  have hsc (i : Fin 2) : HasFDerivAt (fun z : Euc4 => 1 + (1 / 4 : ℝ) * euc4SndCLM z i)
      ((1 / 4 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp euc4SndCLM)) 0 := by
    have h := (hasFDerivAt_const (1 : ℝ) (0 : Euc4)).add
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).comp euc4SndCLM).hasFDerivAt (x := (0 : Euc4))).const_mul (1 / 4 : ℝ))
    have h' : HasFDerivAt (fun z : Euc4 => 1 + (1 / 4 : ℝ) * euc4SndCLM z i)
        (0 + (1 / 4 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp euc4SndCLM)) 0 :=
      h.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [hproj])
    rwa [zero_add] at h'
  have hch (i : Fin 2) : HasFDerivAt (fun z : Euc4 => chordS1 (euc4FstCLM z i))
      (((EuclideanSpace.proj (𝕜 := ℝ) i).comp euc4FstCLM).smulRight
        (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc2)) 0 := by
    have h0 : euc4FstCLM (0 : Euc4) i = 0 := by simp
    have h1 : HasFDerivAt chordS1 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc2)) (euc4FstCLM (0 : Euc4) i) := by
      rw [h0]; exact hasDerivAt_chordS1_zero.hasFDerivAt
    have h := h1.comp (0 : Euc4) (((EuclideanSpace.proj (𝕜 := ℝ) i).comp euc4FstCLM).hasFDerivAt (x := (0 : Euc4)))
    have hL : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc2) ∘L
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp euc4FstCLM) =
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp euc4FstCLM).smulRight (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc2) := by
      ext v j; simp [hproj]
    rw [hL] at h
    exact h
  have hfac (i : Fin 2) : HasFDerivAt
      (fun z : Euc4 => (1 + (1 / 4 : ℝ) * euc4SndCLM z i) • chordS1 (euc4FstCLM z i))
      ((((1 / 4 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp euc4SndCLM)).smulRight
          (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)) +
       (((EuclideanSpace.proj (𝕜 := ℝ) i).comp euc4FstCLM).smulRight
          (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc2))) 0 := by
    have hm := (hsc i).smul (hch i)
    have h1 : 1 + (1 / 4 : ℝ) * euc4SndCLM (0 : Euc4) i = 1 := by simp
    have h2 : chordS1 (euc4FstCLM (0 : Euc4) i) = (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2) := by
      ext j; fin_cases j <;> simp [chordS1]
    rw [h1, h2, one_smul, add_comm] at hm
    exact hm
  have htor_eq : torusChordMap =
      ⇑euc2ProdToEuc4CLM ∘ fun x : Euc4 =>
        ((1 + (1 / 4 : ℝ) * euc4SndCLM x 0) • chordS1 (euc4FstCLM x 0),
         (1 + (1 / 4 : ℝ) * euc4SndCLM x 1) • chordS1 (euc4FstCLM x 1)) := by
    funext x; rfl
  have htor_at := euc2ProdToEuc4CLM.hasFDerivAt.comp (0 : Euc4) ((hfac 0).prodMk (hfac 1))
  rw [← htor_eq] at htor_at
  have hlAff_at : HasFDerivAt lAffMapA3 lAffLinCLMA3 (torusChordMap 0) := by
    have heq : lAffMapA3 = fun z => lAffLinCLMA3 (z - lAffBasePtA3) := funext lAffMapA3_eq_lin
    rw [heq]
    have h := (lAffLinCLMA3.hasFDerivAt (x := torusChordMap 0 - lAffBasePtA3)).comp (torusChordMap 0)
      ((hasFDerivAt_id (torusChordMap 0)).sub (hasFDerivAt_const lAffBasePtA3 (torusChordMap 0)))
    have hL : lAffLinCLMA3.comp (ContinuousLinearMap.id ℝ Euc4 - 0) = lAffLinCLMA3 := by ext v; simp
    rw [hL] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)
  have h0 : L_gA 0 = 0 := map_zero L_gA
  have htor_at' : HasFDerivAt torusChordMap (fderiv ℝ torusChordMap 0) (L_gA 0) := by
    rw [h0, htor_at.fderiv]; exact htor_at
  have h1 := htor_at'.comp 0 L_gA.hasFDerivAt
  have h2 : phiChA3 = lAffMapA3 ∘ (torusChordMap ∘ L_gA) := by
    funext z; simp [phiChA3, L_gA, qRatInvCLMA3_apply]; rfl
  have hlAff_at' : HasFDerivAt lAffMapA3 lAffLinCLMA3 ((torusChordMap ∘ L_gA) 0) := by
    simpa [h0] using hlAff_at
  have hcomp : HasFDerivAt phiChA3 (lAffLinCLMA3.comp ((fderiv ℝ torusChordMap 0).comp L_gA)) 0 := by
    rw [h2]; exact hlAff_at'.comp 0 h1
  rw [hcomp.fderiv, htor_at.fderiv]
  ext v i; fin_cases i <;>
    simp [lAffLinCLMA3, L_gA, qRatInvCLMA3_apply, qRatInvA3, euc4FstCLM, euc4SndCLM,
      euc4ToEuc2Prod, euc2ProdToEuc4, euc2ProdToEuc4CLM, mkEuc4, mkEuc2, hproj] <;> ring

private lemma fderiv_errChA3_zero : fderiv ℝ errChA3 0 = 0 := by
  have h1 : HasFDerivAt phiChA3 (ContinuousLinearMap.id ℝ Euc4) 0 := by
    rw [← fderiv_phiChA3_zero]
    exact ((phiChA3_smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).differentiableAt
      (by simp)).hasFDerivAt
  have h2 := h1.sub (hasFDerivAt_id (0 : Euc4))
  rw [sub_self] at h2
  exact h2.fderiv

private lemma exists_errChA3_taylor_bound :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ z ∈ Metric.closedBall (0 : Euc4) (1 / 4),
        ‖fderiv ℝ errChA3 z‖ ≤ C₂ * ‖z‖ ∧ ‖errChA3 z‖ ≤ C₂ * ‖z‖ ^ 2 := by
  have hcd2 : ContDiffOn ℝ 2 errChA3 (Metric.ball 0 (1 / 2)) := errChA3_smooth.of_le (by simp)
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ errChA3) (Metric.ball 0 (1 / 2)) :=
    hcd2.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hfd2_cont : ContinuousOn (fun z => ‖fderiv ℝ (fderiv ℝ errChA3) z‖)
      (Metric.closedBall (0 : Euc4) (1 / 4)) := by
    have hcd0 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ errChA3)) (Metric.ball 0 (1 / 2)) :=
      hfd_cd.fderiv_of_isOpen isOpen_ball le_rfl
    exact hcd0.continuousOn.norm.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc4) (1 / 4)).exists_bound_of_continuousOn hfd2_cont
  let C₂ : ℝ := max M 1
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hC₂_ge : ∀ z ∈ Metric.closedBall (0 : Euc4) (1 / 4), ‖fderiv ℝ (fderiv ℝ errChA3) z‖ ≤ C₂ := fun z hz => by
    have h1 := hM z hz; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1; exact h1.trans (le_max_left M 1)
  refine ⟨C₂, hC₂_pos, fun z hz => ?_⟩
  have hfd_bound : ∀ w ∈ Metric.closedBall (0 : Euc4) (1 / 4), ‖fderiv ℝ errChA3 w‖ ≤ C₂ * ‖w‖ := fun w hw => by
    have hdiff : ∀ x ∈ Metric.closedBall (0 : Euc4) (1 / 4), DifferentiableAt ℝ (fderiv ℝ errChA3) x := fun x hx =>
      (hfd_cd.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hx))).differentiableAt (by simp)
    have hmv := (convex_closedBall (0 : Euc4) (1 / 4)).norm_image_sub_le_of_norm_fderiv_le
      hdiff hC₂_ge (mem_closedBall_self (by norm_num)) hw
    simpa [fderiv_errChA3_zero] using hmv
  refine ⟨hfd_bound z hz, ?_⟩
  have hdiffE : ∀ x ∈ Metric.closedBall (0 : Euc4) ‖z‖, DifferentiableAt ℝ errChA3 x := fun x hx => by
    have hx4 : x ∈ Metric.closedBall (0 : Euc4) (1 / 4) :=
      mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans (mem_closedBall_zero_iff.mp hz))
    exact (errChA3_smooth.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hx4))).differentiableAt (by simp)
  by_cases hz0 : z = 0
  · subst hz0; simp [errChA3_zero]
  · have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hmv := (convex_closedBall (0 : Euc4) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
      hdiffE
      (fun x hx => by
        have hx4 : x ∈ Metric.closedBall (0 : Euc4) (1 / 4) :=
          mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans (mem_closedBall_zero_iff.mp hz))
        exact (hfd_bound x hx4).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hC₂_pos.le))
      (mem_closedBall_self hzp.le) (mem_closedBall_zero_iff.mpr le_rfl)
    simp only [errChA3_zero, sub_zero] at hmv; nlinarith

/-! ### Section 2: Tube radial bound `rad ≤ 1` -/

private lemma tubeR0_le_neg_quarter {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 3 / 4) :
    tubeR0 t ≤ -(1 / 4 : ℝ) := by
  have hanti : AntitoneOn tubeR0 (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      contDiff_tubeR0.continuous.continuousOn
      (fun x _ => (hasDerivAt_tubeR0 x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hasDerivAt_tubeR0 x).deriv]
    have hx12 : x ≤ 1 / 2 := (interior_subset hx).2
    have hle : tubeAngle x ≤ Real.pi / 2 := by
      have hm := tubeAngle_mono hx12
      have hmid : tubeAngle (1 / 2) = Real.pi / 2 := by
        have := tubeAngle_symm (1 / 2); norm_num at this; linarith only [this]
      linarith only [hm, hmid]
    have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [(tubeAngle_bounds x).1, Real.pi_pos], hle⟩
    linarith
  by_cases hmid : t ≤ 1 / 2
  · have h := hanti ⟨le_rfl, by norm_num⟩ ⟨h1, hmid⟩ h1
    rw [tubeR0_eq_neg_of_le_quarter le_rfl] at h; exact h
  · rw [← tubeR0_symm t]
    have h1t : (1 / 4 : ℝ) ≤ 1 - t := by linarith
    have h2t : 1 - t ≤ 1 / 2 := by linarith
    have h := hanti ⟨le_rfl, by norm_num⟩ ⟨h1t, h2t⟩ h1t
    rw [tubeR0_eq_neg_of_le_quarter le_rfl] at h; exact h

private lemma tubeNeck4D_rad_le_one {L wScale : ℝ} (hw0 : 0 < wScale) (hw : wScale ≤ tubeMaxWidth)
    {z : Euc4} (hr1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hr2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    ‖(euc4ToEuc2Prod (tubeNeck4D 1 L wScale z)).1‖ ≤ 1 ∧
      (1 / 2 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 →
        ‖(euc4ToEuc2Prod (tubeNeck4D 1 L wScale z)).1‖ < 1) := by
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  set t := 2 * (1 - ‖u‖)
  set rad := (1 : ℝ) + ((1 : ℝ) / 2) * (tubeR0 t + wScale * v 0 * Real.sin (tubeAngle t))
  have hrad_pos : 0 < rad := by
    have h := tubeNeck4D_rad_pos zero_lt_one hw0 hw hr1 hr2 hv
    dsimp only [rad, t, u, v]; linarith
  have hnorm_eq : ‖(euc4ToEuc2Prod (tubeNeck4D 1 L wScale z)).1‖ = rad := by
    have hu_pos : 0 < ‖u‖ := by linarith
    dsimp only [tubeNeck4D, rad, t, u, v]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hrad_pos (inv_pos.mpr hu_pos)), mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
  rw [hnorm_eq]
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
  have hw8 : wScale ≤ 1 / 8 := hw.trans tubeMaxWidth_le
  have hterm_le : |wScale * v 0 * Real.sin (tubeAngle t)| ≤ 1 / 8 := by
    rw [abs_mul, abs_mul, abs_of_pos hw0]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans (by nlinarith)
  have hcore : tubeR0 t + wScale * v 0 * Real.sin (tubeAngle t) ≤ 0 ∧
      (0 < t → t < 1 → tubeR0 t + wScale * v 0 * Real.sin (tubeAngle t) < 0) := by
    by_cases h1 : t ≤ 1 / 4
    · rw [tubeAngle_eq_zero h1, Real.sin_zero, mul_zero, add_zero, tubeR0_eq_neg_of_le_quarter h1]
      exact ⟨by dsimp [t]; linarith, fun ht0 _ => by linarith⟩
    · by_cases h2 : 3 / 4 ≤ t
      · rw [tubeAngle_eq_pi h2, Real.sin_pi, mul_zero, add_zero, tubeR0_eq_sub_one_of_ge_three_quarters h2]
        exact ⟨by dsimp [t]; linarith, fun _ ht1 => by linarith⟩
      · have hR := tubeR0_le_neg_quarter (le_of_not_ge h1) (le_of_not_ge h2)
        have hlt : tubeR0 t + wScale * v 0 * Real.sin (tubeAngle t) < 0 := by linarith [(abs_le.mp hterm_le).2]
        exact ⟨hlt.le, fun _ _ => hlt⟩
  exact ⟨by dsimp [rad]; linarith [hcore.1],
    fun hgt hlt => by dsimp [rad]; linarith [hcore.2 (by dsimp [t]; linarith) (by dsimp [t]; linarith)]⟩

/-! ### Section 3: Explicit constants, scaling diffeomorphisms, and collar `fColA3` -/

private def c2A3 : ℝ := exists_errChA3_taylor_bound.choose
private lemma c2A3_pos : 0 < c2A3 := exists_errChA3_taylor_bound.choose_spec.1
private lemma errChA3_taylor {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) (1 / 4)) :
    ‖fderiv ℝ errChA3 z‖ ≤ c2A3 * ‖z‖ ∧ ‖errChA3 z‖ ≤ c2A3 * ‖z‖ ^ 2 :=
  exists_errChA3_taylor_bound.choose_spec.2 z hz

private def mPhiA3 : ℝ := exists_smoothTransition_deriv_bound.choose
private lemma mPhiA3_pos : 0 < mPhiA3 := exists_smoothTransition_deriv_bound.choose_spec.1
private lemma abs_deriv_st_le_mPhi (t : ℝ) : |deriv Real.smoothTransition t| ≤ mPhiA3 :=
  exists_smoothTransition_deriv_bound.choose_spec.2 t

private def kLipA3 : ℝ := 32 * mPhiA3 * c2A3 + 4 * c2A3 + 1
private lemma kLipA3_pos : 0 < kLipA3 := by unfold kLipA3; linarith [mul_pos mPhiA3_pos c2A3_pos, c2A3_pos]

private def rBA3 : ℝ := min (1 / 512 : ℝ) (1 / (100 * kLipA3))
private lemma rBA3_pos : 0 < rBA3 := lt_min (by norm_num) (one_div_pos.mpr (by linarith [kLipA3_pos]))
private lemma rBA3_le512 : rBA3 ≤ 1 / 512 := min_le_left _ _
private lemma rBA3_le256 : rBA3 ≤ 1 / 256 := rBA3_le512.trans (by norm_num)
private lemma rBA3_leK : rBA3 ≤ 1 / (100 * kLipA3) := min_le_right _ _

private def rAA3 : ℝ := rBA3 / 2
private def rInA3 : ℝ := rBA3 / 4
private lemma rAA3_pos : 0 < rAA3 := by unfold rAA3; linarith [rBA3_pos]
private lemma rInA3_pos : 0 < rInA3 := by unfold rInA3; linarith [rBA3_pos]

private def dScMapA3 (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (rInA3⁻¹ • euc4FstCLM z, rBA3⁻¹ • euc4SndCLM z)

private def dScInvA3 (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (rInA3 • euc4FstCLM z, rBA3 • euc4SndCLM z)

private lemma dScA3_left (z : Euc4) : dScInvA3 (dScMapA3 z) = z := by
  unfold dScInvA3 dScMapA3
  change euc2ProdToEuc4 (rInA3 • (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
    rBA3 • (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = z
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, smul_smul,
    mul_inv_cancel₀ rInA3_pos.ne', mul_inv_cancel₀ rBA3_pos.ne', one_smul, one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

private lemma dScA3_right (z : Euc4) : dScMapA3 (dScInvA3 z) = z := by
  unfold dScInvA3 dScMapA3
  change euc2ProdToEuc4 (rInA3⁻¹ • (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
    rBA3⁻¹ • (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = z
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, smul_smul,
    inv_mul_cancel₀ rInA3_pos.ne', inv_mul_cancel₀ rBA3_pos.ne', one_smul, one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

private lemma dScMapA3_cd : ContDiff ℝ ∞ dScMapA3 :=
  (euc2ProdToEuc4CLM.comp ((rInA3⁻¹ • euc4FstCLM).prod (rBA3⁻¹ • euc4SndCLM))).contDiff

private lemma dScInvA3_cd : ContDiff ℝ ∞ dScInvA3 :=
  (euc2ProdToEuc4CLM.comp ((rInA3 • euc4FstCLM).prod (rBA3 • euc4SndCLM))).contDiff

private def dScDiffeoA3 : SmoothDiffeo4D Euc4 where
  toHomeomorph := ⟨⟨dScMapA3, dScInvA3, dScA3_left, dScA3_right⟩,
    dScMapA3_cd.continuous, dScInvA3_cd.continuous⟩
  contMDiff_fwd := dScMapA3_cd.contMDiff
  contMDiff_bwd := dScInvA3_cd.contMDiff

private def r0A3 : ℝ := 25 * (rInA3⁻¹ + rBA3⁻¹) + 1
private lemma r0A3_pos : 0 < r0A3 := by unfold r0A3; linarith [inv_pos.mpr rInA3_pos, inv_pos.mpr rBA3_pos]

private lemma dScMapA3_bound {z : Euc4} (hz : ‖z‖ ≤ 25) : ‖dScMapA3 z‖ < r0A3 := by
  have h1 : ‖euc4FstCLM z‖ ≤ 25 := (norm_euc4FstCLM_le z).trans hz
  have h2 : ‖euc4SndCLM z‖ ≤ 25 := (norm_euc4SndCLM_le z).trans hz
  have hnorm : ‖dScMapA3 z‖ ^ 2 = (rInA3⁻¹ * ‖euc4FstCLM z‖) ^ 2 + (rBA3⁻¹ * ‖euc4SndCLM z‖) ^ 2 := by
    unfold dScMapA3
    rw [norm_euc2ProdToEuc4_sq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr rInA3_pos), abs_of_pos (inv_pos.mpr rBA3_pos)]
  have ha : rInA3⁻¹ * ‖euc4FstCLM z‖ ≤ 25 * rInA3⁻¹ := by nlinarith [inv_pos.mpr rInA3_pos]
  have hb : rBA3⁻¹ * ‖euc4SndCLM z‖ ≤ 25 * rBA3⁻¹ := by nlinarith [inv_pos.mpr rBA3_pos]
  have ha0 : 0 ≤ rInA3⁻¹ * ‖euc4FstCLM z‖ := mul_nonneg (inv_pos.mpr rInA3_pos).le (norm_nonneg _)
  have hb0 : 0 ≤ rBA3⁻¹ * ‖euc4SndCLM z‖ := mul_nonneg (inv_pos.mpr rBA3_pos).le (norm_nonneg _)
  unfold r0A3
  nlinarith [norm_nonneg (dScMapA3 z), sq_nonneg (25 * rInA3⁻¹), sq_nonneg (25 * rBA3⁻¹),
    inv_pos.mpr rInA3_pos, inv_pos.mpr rBA3_pos]

private def epsGA3 : ℝ := min (1 / 8 : ℝ) (min (1 / (8 * r0A3)) (tubeMaxWidth / (4 * tubeHeight)))
private lemma epsGA3_pos : 0 < epsGA3 :=
  lt_min (by norm_num) (lt_min (one_div_pos.mpr (by linarith [r0A3_pos]))
    (div_pos tubeMaxWidth_pos (by linarith [tubeHeight_pos])))
private lemma epsGA3_le8 : epsGA3 ≤ 1 / 8 := min_le_left _ _
private lemma epsGA3_r0 : epsGA3 * r0A3 ≤ 1 / 8 := by
  have h1 : epsGA3 ≤ 1 / (8 * r0A3) := (min_le_right _ _).trans (min_le_left _ _)
  calc epsGA3 * r0A3 ≤ 1 / (8 * r0A3) * r0A3 := mul_le_mul_of_nonneg_right h1 r0A3_pos.le
    _ = 1 / 8 := by field_simp [r0A3_pos.ne']

private def wScaleA3 : ℝ := epsGA3 * tubeHeight / (1 / 2)
private lemma wScaleA3_pos : 0 < wScaleA3 := div_pos (mul_pos epsGA3_pos tubeHeight_pos) (by norm_num)
private lemma wScaleA3_two_le : 2 * wScaleA3 ≤ tubeMaxWidth := by
  have h1 : epsGA3 ≤ tubeMaxWidth / (4 * tubeHeight) := (min_le_right _ _).trans (min_le_right _ _)
  have h2 : 2 * wScaleA3 = 4 * tubeHeight * epsGA3 := by unfold wScaleA3; ring
  rw [h2]; exact (le_div_iff₀' (by linarith [tubeHeight_pos])).mp h1
private lemma wScaleA3_le : wScaleA3 ≤ tubeMaxWidth := by linarith [wScaleA3_two_le, wScaleA3_pos]
private lemma half_div_height_wScaleA3 : ((1 / 2 : ℝ) / tubeHeight) * wScaleA3 = epsGA3 := by
  unfold wScaleA3; field_simp [tubeHeight_pos.ne']

private def shiftLA3 : Euc2 := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
private lemma norm_shiftLA3 : ‖shiftLA3‖ = 1 / 2 := by
  have hsq : ‖shiftLA3‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [shiftLA3]
  nlinarith [norm_nonneg shiftLA3]

private def sSmallMapA3 (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (epsGA3 • euc4FstCLM z, shiftLA3 + epsGA3 • euc4SndCLM z)

private def sSmallInvA3 (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (epsGA3⁻¹ • euc4FstCLM z, epsGA3⁻¹ • (euc4SndCLM z - shiftLA3))

private lemma sSmallA3_left (z : Euc4) : sSmallInvA3 (sSmallMapA3 z) = z := by
  unfold sSmallInvA3 sSmallMapA3
  change euc2ProdToEuc4 (epsGA3⁻¹ • (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
    epsGA3⁻¹ • ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 - shiftLA3)) = z
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, smul_smul, smul_smul,
    inv_mul_cancel₀ epsGA3_pos.ne', one_smul, one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

private lemma sSmallA3_right (z : Euc4) : sSmallMapA3 (sSmallInvA3 z) = z := by
  unfold sSmallInvA3 sSmallMapA3
  change euc2ProdToEuc4 (epsGA3 • (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
    shiftLA3 + epsGA3 • (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = z
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, smul_smul,
    mul_inv_cancel₀ epsGA3_pos.ne', one_smul, one_smul, add_sub_cancel]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

private lemma sSmallMapA3_cd : ContDiff ℝ ∞ sSmallMapA3 :=
  euc2ProdToEuc4CLM.contDiff.comp ((epsGA3 • euc4FstCLM).contDiff.prodMk
    (contDiff_const.add (epsGA3 • euc4SndCLM).contDiff))

private lemma sSmallInvA3_cd : ContDiff ℝ ∞ sSmallInvA3 :=
  euc2ProdToEuc4CLM.contDiff.comp ((epsGA3⁻¹ • euc4FstCLM).contDiff.prodMk
    ((epsGA3⁻¹ • ContinuousLinearMap.id ℝ Euc2).contDiff.comp (euc4SndCLM.contDiff.sub contDiff_const)))

private def sSmallDiffeoA3 : SmoothDiffeo4D Euc4 where
  toHomeomorph := ⟨⟨sSmallMapA3, sSmallInvA3, sSmallA3_left, sSmallA3_right⟩,
    sSmallMapA3_cd.continuous, sSmallInvA3_cd.continuous⟩
  contMDiff_fwd := sSmallMapA3_cd.contMDiff
  contMDiff_bwd := sSmallInvA3_cd.contMDiff

private def phiAffDiffeoA3 : SmoothDiffeo4D Euc4 :=
  lAffDiffeoA3.trans (dScDiffeoA3.trans sSmallDiffeoA3)

private lemma phiAffDiffeoA3_apply (z : Euc4) :
    phiAffDiffeoA3 z = sSmallMapA3 (dScMapA3 (lAffMapA3 z)) := rfl

private lemma phiAffDiffeoA3_bijective_fderiv (z : Euc4) : Bijective (fderiv ℝ phiAffDiffeoA3 z) :=
  bijective_fderiv_of_local_leftInverse_A3
    ((contMDiff_iff_contDiff.mp phiAffDiffeoA3.contMDiff_fwd).differentiable (by simp) z)
    ((contMDiff_iff_contDiff.mp phiAffDiffeoA3.contMDiff_bwd).differentiable (by simp) (phiAffDiffeoA3 z))
    (Filter.Eventually.of_forall phiAffDiffeoA3.toHomeomorph.left_inv)

private lemma sSmall_dSc_bounds {w : Euc4} (hw : ‖w‖ ≤ 25) :
    ‖(euc4ToEuc2Prod (sSmallMapA3 (dScMapA3 w))).1‖ < 1 / 4 ∧
    1 / 4 < (euc4ToEuc2Prod (sSmallMapA3 (dScMapA3 w))).2 0 ∧
    ‖(euc4ToEuc2Prod (sSmallMapA3 (dScMapA3 w))).2‖ < 3 / 4 := by
  have h1 : ‖dScMapA3 w‖ < r0A3 := dScMapA3_bound hw
  have hfst := norm_euc4FstCLM_le (dScMapA3 w)
  have hsnd := norm_euc4SndCLM_le (dScMapA3 w)
  have hsnd0 : |euc4SndCLM (dScMapA3 w) 0| < r0A3 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM (dScMapA3 w)) (0 : Fin 2)).trans hsnd).trans_lt h1
  refine ⟨?_, ?_, ?_⟩
  · unfold sSmallMapA3; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos epsGA3_pos]
    nlinarith [epsGA3_r0, epsGA3_pos]
  · unfold sSmallMapA3; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change 1 / 4 < (1 / 2 : ℝ) + epsGA3 * euc4SndCLM (dScMapA3 w) 0
    nlinarith [epsGA3_r0, epsGA3_pos, (abs_lt.mp hsnd0).1]
  · unfold sSmallMapA3; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    calc ‖shiftLA3 + epsGA3 • euc4SndCLM (dScMapA3 w)‖
        ≤ ‖shiftLA3‖ + ‖epsGA3 • euc4SndCLM (dScMapA3 w)‖ := norm_add_le _ _
      _ = 1 / 2 + epsGA3 * ‖euc4SndCLM (dScMapA3 w)‖ := by
          rw [norm_shiftLA3, norm_smul, Real.norm_eq_abs, abs_of_pos epsGA3_pos]
      _ < 3 / 4 := by nlinarith [epsGA3_r0, epsGA3_pos]

private lemma phiAffDiffeoA3_ball2_bounds {z : Euc4} (hz : ‖z‖ ≤ 2) :
    ‖(euc4ToEuc2Prod (phiAffDiffeoA3 z)).1‖ < 1 / 4 ∧
    1 / 4 < (euc4ToEuc2Prod (phiAffDiffeoA3 z)).2 0 ∧
    ‖(euc4ToEuc2Prod (phiAffDiffeoA3 z)).2‖ < 3 / 4 :=
  sSmall_dSc_bounds (lAffMapA3_norm_bound hz).le

/-! ### Section 4: Inner blend `psiBlendA3`, outer rotation `matMA3`, and collar `fColA3` -/

private def phiCutA3 (r : ℝ) : ℝ := Real.smoothTransition ((r - rAA3) / (rBA3 - rAA3))

private lemma phiCutA3_cd : ContDiff ℝ ∞ phiCutA3 :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma phiCutA3_bounds (r : ℝ) : 0 ≤ phiCutA3 r ∧ phiCutA3 r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma phiCutA3_zero {r : ℝ} (hr : r ≤ rAA3) : phiCutA3 r = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by unfold rAA3; linarith [rBA3_pos]))

private lemma phiCutA3_one {r : ℝ} (hr : rBA3 ≤ r) : phiCutA3 r = 1 :=
  Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ (by unfold rAA3; linarith [rBA3_pos])]; unfold rAA3; linarith)

private lemma phiCutA3_deriv (r : ℝ) : |deriv phiCutA3 r| ≤ 2 * mPhiA3 / rBA3 := by
  have hba : 0 < rBA3 - rAA3 := by unfold rAA3; linarith [rBA3_pos]
  have hd : HasDerivAt phiCutA3 (deriv Real.smoothTransition ((r - rAA3) / (rBA3 - rAA3)) * (1 / (rBA3 - rAA3))) r := by
    have h1 : HasDerivAt (fun x : ℝ => (x - rAA3) / (rBA3 - rAA3)) (1 / (rBA3 - rAA3)) r :=
      ((hasDerivAt_id r).sub_const rAA3).div_const (rBA3 - rAA3)
    exact ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp r h1
  rw [hd.deriv, abs_mul, abs_of_pos (one_div_pos.mpr hba)]
  have h1 : 1 / (rBA3 - rAA3) = 2 / rBA3 := by unfold rAA3; field_simp [rBA3_pos.ne']; ring
  rw [h1]
  have h2 := mul_le_mul_of_nonneg_right
    (abs_deriv_st_le_mPhi ((r - rAA3) / (rBA3 - rAA3))) (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) rBA3_pos.le)
  linarith [show mPhiA3 * (2 / rBA3) = 2 * mPhiA3 / rBA3 by ring]

private def phiNormA3 (z : Euc4) : ℝ := phiCutA3 ‖euc4FstCLM z‖

private lemma phiNormA3_cd : ContDiff ℝ ∞ phiNormA3 := by
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases h0 : ‖euc4FstCLM z‖ < rAA3
  · exact contDiffAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds h0)
        fun y hy => phiCutA3_zero (le_of_lt hy))
  · have hne : euc4FstCLM z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le rAA3_pos (not_lt.mp h0))
    exact phiCutA3_cd.contDiffAt.comp z ((contDiffAt_norm ℝ hne).comp z euc4FstCLM.contDiff.contDiffAt)

private lemma phiNormA3_fderiv_le (z : Euc4) : ‖fderiv ℝ phiNormA3 z‖ ≤ 2 * mPhiA3 / rBA3 := by
  by_cases h0 : ‖euc4FstCLM z‖ < rAA3
  · have hev : phiNormA3 =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds h0)
        fun y hy => phiCutA3_zero (le_of_lt hy)
    rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), norm_zero]
    exact div_nonneg (by linarith [mPhiA3_pos]) rBA3_pos.le
  · have hne : euc4FstCLM z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le rAA3_pos (not_lt.mp h0))
    have hnorm_at : HasFDerivAt (fun x : Euc4 => ‖euc4FstCLM x‖)
        ((‖euc4FstCLM z‖⁻¹ • innerSL ℝ (euc4FstCLM z)).comp euc4FstCLM) z := by
      have h1 : HasFDerivAt (fun u : Euc2 => ‖u‖) (‖euc4FstCLM z‖⁻¹ • innerSL ℝ (euc4FstCLM z)) (euc4FstCLM z) := by
        have hpos : 0 < ‖euc4FstCLM z‖ := norm_pos_iff.mpr hne
        have hsq := hasFDerivAt_norm_sq_euc (euc4FstCLM z)
        have hrt := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').hasFDerivAt.comp (euc4FstCLM z) hsq
        have hfun : (Real.sqrt ∘ fun u : Euc2 => ‖u‖ ^ 2) = fun u => ‖u‖ :=
          funext fun u => Real.sqrt_sq (norm_nonneg u)
        rw [hfun, Real.sqrt_sq hpos.le] at hrt
        have hL : ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * ‖euc4FstCLM z‖)) ∘L ((2 : ℝ) • innerSL ℝ (euc4FstCLM z)) =
            ‖euc4FstCLM z‖⁻¹ • innerSL ℝ (euc4FstCLM z) := by
          ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
            smul_apply, innerSL_apply_apply, smul_eq_mul]
          field_simp [hpos.ne']
        rwa [hL] at hrt
      exact h1.comp z euc4FstCLM.hasFDerivAt
    have hdc : HasDerivAt phiCutA3 (deriv phiCutA3 ‖euc4FstCLM z‖) ‖euc4FstCLM z‖ :=
      (phiCutA3_cd.differentiable (by simp) _).hasDerivAt
    have hcomp : HasFDerivAt phiNormA3
        (deriv phiCutA3 ‖euc4FstCLM z‖ • ((‖euc4FstCLM z‖⁻¹ • innerSL ℝ (euc4FstCLM z)).comp euc4FstCLM)) z := by
      have h := hdc.hasFDerivAt.comp z hnorm_at
      have hL : ContinuousLinearMap.toSpanSingleton ℝ (deriv phiCutA3 ‖euc4FstCLM z‖) ∘L
          ((‖euc4FstCLM z‖⁻¹ • innerSL ℝ (euc4FstCLM z)).comp euc4FstCLM) =
          deriv phiCutA3 ‖euc4FstCLM z‖ • ((‖euc4FstCLM z‖⁻¹ • innerSL ℝ (euc4FstCLM z)).comp euc4FstCLM) := by
        ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
      rw [hL] at h; exact h
    rw [hcomp.fderiv, norm_smul, Real.norm_eq_abs]
    have hL_le1 : ‖(‖euc4FstCLM z‖⁻¹ • innerSL ℝ (euc4FstCLM z)).comp euc4FstCLM‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
        Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv, abs_norm, one_mul]
      have hcs := abs_real_inner_le_norm (euc4FstCLM z) (euc4FstCLM v)
      have hne0 : 0 < ‖euc4FstCLM z‖ := norm_pos_iff.mpr hne
      calc ‖euc4FstCLM z‖⁻¹ * |@inner ℝ Euc2 _ (euc4FstCLM z) (euc4FstCLM v)|
          ≤ ‖euc4FstCLM z‖⁻¹ * (‖euc4FstCLM z‖ * ‖euc4FstCLM v‖) :=
            mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hne0.le)
        _ = ‖euc4FstCLM v‖ := inv_mul_cancel_left₀ hne0.ne' _
        _ ≤ ‖v‖ := norm_euc4FstCLM_le v
    calc |deriv phiCutA3 ‖euc4FstCLM z‖| * ‖(‖euc4FstCLM z‖⁻¹ • innerSL ℝ (euc4FstCLM z)).comp euc4FstCLM‖
        ≤ |deriv phiCutA3 ‖euc4FstCLM z‖| * 1 := mul_le_mul_of_nonneg_left hL_le1 (abs_nonneg _)
      _ ≤ 2 * mPhiA3 / rBA3 := by rw [mul_one]; exact phiCutA3_deriv _

private def psiBlendA3 (z : Euc4) : Euc4 := z + phiNormA3 z • errChA3 z
private def psiBoxA3 : Set Euc4 := Metric.ball (0 : Euc4) (4 * rBA3)

private lemma psiBoxA3_sub4 : psiBoxA3 ⊆ Metric.closedBall (0 : Euc4) (1 / 4) := fun _ hz =>
  mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hz, rBA3_le256])

private lemma psiBoxA3_sub2 : psiBoxA3 ⊆ Metric.ball (0 : Euc4) (1 / 2) := fun _ hz =>
  mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hz, rBA3_le256])

private lemma psiBlendA3_cd : ContDiffOn ℝ ∞ psiBlendA3 psiBoxA3 :=
  contDiffOn_id.add (phiNormA3_cd.contDiffOn.smul (errChA3_smooth.mono psiBoxA3_sub2))

private lemma psiRemA3_fderiv {z : Euc4} (hz : z ∈ psiBoxA3) :
    ‖fderiv ℝ (fun x => phiNormA3 x • errChA3 x) z‖ ≤ 1 / 100 := by
  have hz4 : z ∈ Metric.closedBall (0 : Euc4) (1 / 4) := psiBoxA3_sub4 hz
  have hzn : ‖z‖ < 4 * rBA3 := mem_ball_zero_iff.mp hz
  have hE_diff : DifferentiableAt ℝ errChA3 z :=
    (errChA3_smooth.contDiffAt (isOpen_ball.mem_nhds (psiBoxA3_sub2 hz))).differentiableAt (by simp)
  have hφ_diff : DifferentiableAt ℝ phiNormA3 z := phiNormA3_cd.differentiable (by simp) z
  have hfd : fderiv ℝ (fun x => phiNormA3 x • errChA3 x) z =
      (fderiv ℝ phiNormA3 z).smulRight (errChA3 z) + phiNormA3 z • fderiv ℝ errChA3 z :=
    (hφ_diff.hasFDerivAt.smul hE_diff.hasFDerivAt).fderiv.trans (add_comm _ _)
  rw [hfd]
  obtain ⟨hTE1, hTE2⟩ := errChA3_taylor hz4
  have hnorm1 : ‖(fderiv ℝ phiNormA3 z).smulRight (errChA3 z)‖ ≤ (2 * mPhiA3 / rBA3) * (c2A3 * (4 * rBA3) ^ 2) := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have hsq : ‖z‖ ^ 2 ≤ (4 * rBA3) ^ 2 := by nlinarith [norm_nonneg z]
    exact mul_le_mul (phiNormA3_fderiv_le z) (hTE2.trans (mul_le_mul_of_nonneg_left hsq c2A3_pos.le))
      (norm_nonneg _) (div_nonneg (by linarith [mPhiA3_pos]) rBA3_pos.le)
  have hnorm2 : ‖phiNormA3 z • fderiv ℝ errChA3 z‖ ≤ 4 * c2A3 * rBA3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ phiNormA3 z from (phiCutA3_bounds _).1)]
    have h1 := mul_le_mul (show phiNormA3 z ≤ 1 from (phiCutA3_bounds _).2)
      (hTE1.trans (show c2A3 * ‖z‖ ≤ c2A3 * (4 * rBA3) by nlinarith [c2A3_pos]))
      (norm_nonneg _) zero_le_one
    linarith
  have hsimp : (2 * mPhiA3 / rBA3) * (c2A3 * (4 * rBA3) ^ 2) = 32 * mPhiA3 * c2A3 * rBA3 := by
    field_simp [rBA3_pos.ne']; ring
  rw [hsimp] at hnorm1
  have hle : rBA3 * (100 * kLipA3) ≤ 1 := (le_div_iff₀ (by linarith [kLipA3_pos])).mp rBA3_leK
  unfold kLipA3 at hle
  calc ‖(fderiv ℝ phiNormA3 z).smulRight (errChA3 z) + phiNormA3 z • fderiv ℝ errChA3 z‖
      ≤ ‖(fderiv ℝ phiNormA3 z).smulRight (errChA3 z)‖ + ‖phiNormA3 z • fderiv ℝ errChA3 z‖ := norm_add_le _ _
    _ ≤ 32 * mPhiA3 * c2A3 * rBA3 + 4 * c2A3 * rBA3 := add_le_add hnorm1 hnorm2
    _ ≤ 1 / 100 := by nlinarith [rBA3_pos]

private lemma psiBlendA3_inj : InjOn psiBlendA3 psiBoxA3 := fun x hx y hy hxy => by
  have hdiff : ∀ z ∈ psiBoxA3, DifferentiableAt ℝ (fun w => phiNormA3 w • errChA3 w) z := fun z hz =>
    (phiNormA3_cd.differentiable (by simp) z).smul
      ((errChA3_smooth.contDiffAt (isOpen_ball.mem_nhds (psiBoxA3_sub2 hz))).differentiableAt (by simp))
  have hmv := (convex_ball (0 : Euc4) (4 * rBA3)).norm_image_sub_le_of_norm_fderiv_le
    hdiff (fun z hz => psiRemA3_fderiv hz) hy hx
  have hsub : x - y = -(phiNormA3 x • errChA3 x - phiNormA3 y • errChA3 y) := by
    unfold psiBlendA3 at hxy
    have h1 : (x - y) + (phiNormA3 x • errChA3 x - phiNormA3 y • errChA3 y) = 0 := by
      calc (x - y) + (phiNormA3 x • errChA3 x - phiNormA3 y • errChA3 y)
          = (x + phiNormA3 x • errChA3 x) - (y + phiNormA3 y • errChA3 y) := by abel
        _ = 0 := sub_eq_zero.mpr hxy
    exact eq_neg_of_add_eq_zero_left h1
  have hnorm : ‖x - y‖ ≤ (1 / 100 : ℝ) * ‖x - y‖ := by
    calc ‖x - y‖ = ‖phiNormA3 x • errChA3 x - phiNormA3 y • errChA3 y‖ := by rw [hsub, norm_neg]
      _ ≤ (1 / 100 : ℝ) * ‖x - y‖ := hmv
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x - y)]))

private lemma psiBlendA3_bij {z : Euc4} (hz : z ∈ psiBoxA3) : Bijective (fderiv ℝ psiBlendA3 z) := by
  have hdiff : DifferentiableAt ℝ (fun w => phiNormA3 w • errChA3 w) z :=
    (phiNormA3_cd.differentiable (by simp) z).smul
      ((errChA3_smooth.contDiffAt (isOpen_ball.mem_nhds (psiBoxA3_sub2 hz))).differentiableAt (by simp))
  have hfd : fderiv ℝ psiBlendA3 z = ContinuousLinearMap.id ℝ Euc4 + fderiv ℝ (fun w => phiNormA3 w • errChA3 w) z :=
    ((hasFDerivAt_id z).add hdiff.hasFDerivAt).fderiv
  have hinj : Injective (fderiv ℝ psiBlendA3 z) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    rw [hfd, add_apply, ContinuousLinearMap.id_apply] at hv
    have h1 : ‖v‖ = ‖fderiv ℝ (fun w => phiNormA3 w • errChA3 w) z v‖ := by
      conv_lhs => rw [show v = -(fderiv ℝ (fun w => phiNormA3 w • errChA3 w) z v) from eq_neg_of_add_eq_zero_left hv]
      rw [norm_neg]
    have h2 : ‖fderiv ℝ (fun w => phiNormA3 w • errChA3 w) z v‖ ≤ (1 / 100 : ℝ) * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (psiRemA3_fderiv hz) (norm_nonneg v))
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma psiBlendA3_err {z : Euc4} (hz : z ∈ psiBoxA3) : ‖psiBlendA3 z - z‖ ≤ (1 / 20 : ℝ) * rBA3 := by
  have h1 : psiBlendA3 z - z = phiNormA3 z • errChA3 z := by simp [psiBlendA3]
  rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ phiNormA3 z from (phiCutA3_bounds _).1)]
  have hzn : ‖z‖ < 4 * rBA3 := mem_ball_zero_iff.mp hz
  have hE := (errChA3_taylor (psiBoxA3_sub4 hz)).2
  have hsq : ‖z‖ ^ 2 ≤ 16 * rBA3 ^ 2 := by nlinarith [norm_nonneg z]
  have hle : rBA3 * (100 * kLipA3) ≤ 1 := (le_div_iff₀ (by linarith [kLipA3_pos])).mp rBA3_leK
  unfold kLipA3 at hle
  have hcr : 16 * c2A3 * rBA3 ≤ 1 / 20 := by nlinarith [rBA3_pos, mPhiA3_pos, c2A3_pos]
  calc phiNormA3 z * ‖errChA3 z‖ ≤ 1 * (c2A3 * (16 * rBA3 ^ 2)) :=
        mul_le_mul (show phiNormA3 z ≤ 1 from (phiCutA3_bounds _).2)
          (hE.trans (mul_le_mul_of_nonneg_left hsq c2A3_pos.le))
          (norm_nonneg _) zero_le_one
    _ = (16 * c2A3 * rBA3) * rBA3 := by ring
    _ ≤ (1 / 20 : ℝ) * rBA3 := mul_le_mul_of_nonneg_right hcr rBA3_pos.le

private def alphaCA3 (r : ℝ) : ℝ :=
  1 - Real.smoothTransition ((r - 2 * rBA3) / (1 / 64 - 2 * rBA3))

private lemma den_alphaCA3_pos : 0 < (1 / 64 : ℝ) - 2 * rBA3 := by linarith [rBA3_le256]

private lemma alphaCA3_cd : ContDiff ℝ ∞ alphaCA3 :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

private lemma alphaCA3_bounds (r : ℝ) : 0 ≤ alphaCA3 r ∧ alphaCA3 r ≤ 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
   sub_le_self 1 (Real.smoothTransition.nonneg _)⟩

private lemma alphaCA3_one {r : ℝ} (hr : r ≤ 2 * rBA3) : alphaCA3 r = 1 := by
  unfold alphaCA3
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) den_alphaCA3_pos.le), sub_zero]

private lemma alphaCA3_zero {r : ℝ} (hr : 1 / 64 ≤ r) : alphaCA3 r = 0 := by
  unfold alphaCA3
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ den_alphaCA3_pos]; linarith), sub_self]

private def scaleMA3 (t : ℝ) : ℝ := (1 - t) + t * (rBA3 / Real.sqrt 2)

private lemma scaleMA3_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < scaleMA3 t := by
  unfold scaleMA3
  have hs2 : 0 < rBA3 / Real.sqrt 2 := div_pos rBA3_pos (Real.sqrt_pos.mpr (by norm_num))
  by_cases ht : t = 0
  · subst ht; norm_num
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht); nlinarith

private lemma scaleMA3_le1 {t : ℝ} (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) : scaleMA3 t ≤ 1 := by
  unfold scaleMA3
  have hs2 : rBA3 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith [rBA3_le256]
  nlinarith

private def matMA3 (t : ℝ) (v : Euc2) : Euc2 :=
  scaleMA3 t • rotAngle2D (t * (3 * Real.pi / 4)) v

private def matMInvA3 (t : ℝ) (v : Euc2) : Euc2 :=
  (scaleMA3 t)⁻¹ • rotAngle2D (-(t * (3 * Real.pi / 4))) v

private lemma rotAngle2D_neg_cancel (a : ℝ) (v : Euc2) : rotAngle2D (-a) (rotAngle2D a v) = v := by
  ext i; fin_cases i
  · simp [rotAngle2D, Real.cos_neg, Real.sin_neg]; linear_combination v 0 * Real.cos_sq_add_sin_sq a
  · simp [rotAngle2D, Real.cos_neg, Real.sin_neg]; linear_combination v 1 * Real.cos_sq_add_sin_sq a

private lemma matMA3_left {t : ℝ} (v : Euc2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    matMInvA3 t (matMA3 t v) = v := by
  unfold matMInvA3 matMA3
  have hrot_smul (a c : ℝ) (w : Euc2) : rotAngle2D a (c • w) = c • rotAngle2D a w := by
    ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
  rw [hrot_smul, rotAngle2D_neg_cancel, smul_smul, inv_mul_cancel₀ (scaleMA3_pos ht0 ht1).ne', one_smul]

private lemma matMA3_norm {t : ℝ} (v : Euc2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ‖matMA3 t v‖ ≤ ‖v‖ := by
  unfold matMA3
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (scaleMA3_pos ht0 ht1), norm_rotAngle2D]
  exact mul_le_of_le_one_left (norm_nonneg v) (scaleMA3_le1 ht0 ht1)

private lemma matMA3_zero (v : Euc2) : matMA3 0 v = v := by simp [matMA3, scaleMA3, rotAngle2D_zero]

private lemma matMA3_one (v : Euc2) : matMA3 1 (flipV2 v) = rBA3 • qRatInvA3 (flipV0A3 v) := by
  unfold matMA3 scaleMA3
  rw [sub_self, zero_add, one_mul, one_mul, div_eq_mul_inv, mul_smul, rot3pi4_flipV2_eq_qRatInv_flipV0]

private def aInCLMA3 : Euc4 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (rBA3 • (flipV0CLMA3.comp euc4SndCLM)))

private lemma aInCLMA3_apply (z : Euc4) :
    aInCLMA3 z = euc2ProdToEuc4 (euc4FstCLM z, rBA3 • flipV0A3 (euc4SndCLM z)) := by
  simp [aInCLMA3, flipV0CLMA3_apply]; rfl

private lemma aInCLMA3_maps_box {z : Euc4} (h1 : ‖euc4FstCLM z‖ < 2 * rBA3) (h2 : ‖euc4SndCLM z‖ < 5 / 4) :
    aInCLMA3 z ∈ psiBoxA3 := by
  rw [psiBoxA3, mem_ball_zero_iff, aInCLMA3_apply]
  have hsq : ‖euc2ProdToEuc4 (euc4FstCLM z, rBA3 • flipV0A3 (euc4SndCLM z))‖ ^ 2 =
      ‖euc4FstCLM z‖ ^ 2 + (rBA3 * ‖euc4SndCLM z‖) ^ 2 := by
    rw [norm_euc2ProdToEuc4_sq, norm_smul, Real.norm_eq_abs, abs_of_pos rBA3_pos, norm_flipV0A3]
  have hsq1 : ‖euc4FstCLM z‖ ^ 2 < 4 * rBA3 ^ 2 := by nlinarith [norm_nonneg (euc4FstCLM z), rBA3_pos]
  have hsq2 : (rBA3 * ‖euc4SndCLM z‖) ^ 2 < (5 / 4 * rBA3) ^ 2 := by
    have hm : rBA3 * ‖euc4SndCLM z‖ < 5 / 4 * rBA3 := by nlinarith [rBA3_pos]
    nlinarith [mul_nonneg rBA3_pos.le (norm_nonneg (euc4SndCLM z)), rBA3_pos]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (euc4FstCLM z, rBA3 • flipV0A3 (euc4SndCLM z))), rBA3_pos]

private lemma aInCLMA3_bij : Bijective aInCLMA3 := by
  let aInInv : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (rBA3⁻¹ • (flipV0CLMA3.comp euc4SndCLM)))
  have hL (z : Euc4) : aInInv (aInCLMA3 z) = z := by
    ext i; fin_cases i <;>
      simp [aInInv, aInCLMA3, flipV0CLMA3_apply, flipV0A3, euc4FstCLM, euc4SndCLM,
        euc4ToEuc2Prod, euc2ProdToEuc4, euc2ProdToEuc4CLM, mkEuc4, mkEuc2, inv_mul_cancel_left₀ rBA3_pos.ne']
  have hR (z : Euc4) : aInCLMA3 (aInInv z) = z := by
    ext i; fin_cases i <;>
      simp [aInInv, aInCLMA3, flipV0CLMA3_apply, flipV0A3, euc4FstCLM, euc4SndCLM,
        euc4ToEuc2Prod, euc2ProdToEuc4, euc2ProdToEuc4CLM, mkEuc4, mkEuc2, mul_inv_cancel_left₀ rBA3_pos.ne']
  exact ⟨Function.LeftInverse.injective hL, Function.RightInverse.surjective hR⟩

private def gOuterA3 (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (euc4FstCLM z, matMA3 (alphaCA3 ‖euc4FstCLM z‖) (flipV2 (euc4SndCLM z)))

private def gOuterInvA3 (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (euc4FstCLM z, flipV2 (matMInvA3 (alphaCA3 ‖euc4FstCLM z‖) (euc4SndCLM z)))

private lemma gOuterA3_left (z : Euc4) : gOuterInvA3 (gOuterA3 z) = z := by
  unfold gOuterInvA3 gOuterA3
  have hf1 : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, matMA3 (alphaCA3 ‖euc4FstCLM z‖) (flipV2 (euc4SndCLM z)))) =
      euc4FstCLM z := by simp [euc4FstCLM]
  have hf2 : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z, matMA3 (alphaCA3 ‖euc4FstCLM z‖) (flipV2 (euc4SndCLM z)))) =
      matMA3 (alphaCA3 ‖euc4FstCLM z‖) (flipV2 (euc4SndCLM z)) := by simp [euc4SndCLM]
  rw [hf1, hf2, matMA3_left _ (alphaCA3_bounds _).1 (alphaCA3_bounds _).2, flipV2_invol]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

private def uColDomA3 : Set Euc4 :=
  {z : Euc4 | 0 < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 1 / 2 ∧ ‖euc4SndCLM z‖ < 5 / 4}

private lemma isOpen_uColDomA3 : IsOpen uColDomA3 :=
  (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))

private lemma gOuterA3_maps_chord {z : Euc4} (hz : z ∈ uColDomA3) : gOuterA3 z ∈ chordDomA3 := by
  refine ⟨?_, ?_⟩
  · unfold gOuterA3; rw [euc4FstCLM_euc2ProdToEuc4]; linarith [hz.2.1]
  · unfold gOuterA3; rw [euc4SndCLM_euc2ProdToEuc4]
    calc ‖matMA3 (alphaCA3 ‖euc4FstCLM z‖) (flipV2 (euc4SndCLM z))‖
        ≤ ‖flipV2 (euc4SndCLM z)‖ := matMA3_norm _ (alphaCA3_bounds _).1 (alphaCA3_bounds _).2
      _ = ‖euc4SndCLM z‖ := norm_flipV2 _
      _ < 3 / 2 := by linarith [hz.2.2]

private lemma gOuterA3_cd : ContDiffOn ℝ ∞ gOuterA3 {z : Euc4 | 0 < ‖euc4FstCLM z‖} := by
  have hA : ContDiffOn ℝ ∞ (fun z : Euc4 => alphaCA3 ‖euc4FstCLM z‖) {z : Euc4 | 0 < ‖euc4FstCLM z‖} := fun z hz =>
    (alphaCA3_cd.contDiffAt.comp z ((contDiffAt_norm ℝ (norm_pos_iff.mp hz)).comp z
      euc4FstCLM.contDiff.contDiffAt)).contDiffWithinAt
  have hS : ContDiffOn ℝ ∞ (fun z : Euc4 => scaleMA3 (alphaCA3 ‖euc4FstCLM z‖)) {z : Euc4 | 0 < ‖euc4FstCLM z‖} :=
    (contDiffOn_const.sub hA).add (hA.mul contDiffOn_const)
  have hT : ContDiffOn ℝ ∞ (fun z : Euc4 => alphaCA3 ‖euc4FstCLM z‖ * (3 * Real.pi / 4))
      {z : Euc4 | 0 < ‖euc4FstCLM z‖} := hA.mul contDiffOn_const
  have hV : ContDiffOn ℝ ∞ (fun z : Euc4 => flipV2 (euc4SndCLM z)) {z : Euc4 | 0 < ‖euc4FstCLM z‖} :=
    (contDiff_flipV2.comp euc4SndCLM.contDiff).contDiffOn
  have hR : ContDiffOn ℝ ∞ (fun z : Euc4 => rotAngle2D (alphaCA3 ‖euc4FstCLM z‖ * (3 * Real.pi / 4))
      (flipV2 (euc4SndCLM z))) {z : Euc4 | 0 < ‖euc4FstCLM z‖} := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr; intro i; fin_cases i
    · exact ((Real.contDiff_cos.comp_contDiffOn hT).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hV)).sub
        ((Real.contDiff_sin.comp_contDiffOn hT).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hV))
    · exact ((Real.contDiff_sin.comp_contDiffOn hT).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hV)).add
        ((Real.contDiff_cos.comp_contDiffOn hT).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hV))
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (euc4FstCLM.contDiff.contDiffOn.prodMk (hS.smul hR))

private lemma gOuterInvA3_cd : ContDiffOn ℝ ∞ gOuterInvA3 {z : Euc4 | 0 < ‖euc4FstCLM z‖} := by
  have hA : ContDiffOn ℝ ∞ (fun z : Euc4 => alphaCA3 ‖euc4FstCLM z‖) {z : Euc4 | 0 < ‖euc4FstCLM z‖} := fun z hz =>
    (alphaCA3_cd.contDiffAt.comp z ((contDiffAt_norm ℝ (norm_pos_iff.mp hz)).comp z
      euc4FstCLM.contDiff.contDiffAt)).contDiffWithinAt
  have hS : ContDiffOn ℝ ∞ (fun z : Euc4 => (scaleMA3 (alphaCA3 ‖euc4FstCLM z‖))⁻¹)
      {z : Euc4 | 0 < ‖euc4FstCLM z‖} :=
    ((contDiffOn_const.sub hA).add (hA.mul contDiffOn_const)).inv fun z _ =>
      (scaleMA3_pos (alphaCA3_bounds _).1 (alphaCA3_bounds _).2).ne'
  have hT : ContDiffOn ℝ ∞ (fun z : Euc4 => -(alphaCA3 ‖euc4FstCLM z‖ * (3 * Real.pi / 4)))
      {z : Euc4 | 0 < ‖euc4FstCLM z‖} := (hA.mul contDiffOn_const).neg
  have hR : ContDiffOn ℝ ∞ (fun z : Euc4 => rotAngle2D (-(alphaCA3 ‖euc4FstCLM z‖ * (3 * Real.pi / 4)))
      (euc4SndCLM z)) {z : Euc4 | 0 < ‖euc4FstCLM z‖} := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr; intro i; fin_cases i
    · exact ((Real.contDiff_cos.comp_contDiffOn hT).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn).sub
        ((Real.contDiff_sin.comp_contDiffOn hT).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn)
    · exact ((Real.contDiff_sin.comp_contDiffOn hT).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn).add
        ((Real.contDiff_cos.comp_contDiffOn hT).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn)
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (euc4FstCLM.contDiff.contDiffOn.prodMk (contDiff_flipV2.comp_contDiffOn (hS.smul hR)))

private def fColA3 (z : Euc4) : Euc4 :=
  if ‖euc4FstCLM z‖ < 2 * rBA3 then
    psiBlendA3 (aInCLMA3 z)
  else
    lAffMapA3 (torusChordMap (gOuterA3 z))

private lemma fColA3_inner {z : Euc4} (hz : ‖euc4FstCLM z‖ < 2 * rBA3) :
    fColA3 z = psiBlendA3 (aInCLMA3 z) :=
  ite_eq_left_iff.mpr fun h => (h hz).elim

private lemma fColA3_outer {z : Euc4} (hz : rBA3 ≤ ‖euc4FstCLM z‖) :
    fColA3 z = lAffMapA3 (torusChordMap (gOuterA3 z)) := by
  unfold fColA3; split_ifs with hlt
  · rw [aInCLMA3_apply]
    have hphi1 : phiNormA3 (euc2ProdToEuc4 (euc4FstCLM z, rBA3 • flipV0A3 (euc4SndCLM z))) = 1 := by
      unfold phiNormA3
      have h1 : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, rBA3 • flipV0A3 (euc4SndCLM z))) = euc4FstCLM z := by simp [euc4FstCLM]
      rw [h1]; exact phiCutA3_one hz
    have ha1 : alphaCA3 ‖euc4FstCLM z‖ = 1 := alphaCA3_one hlt.le
    unfold psiBlendA3 errChA3 phiChA3 gOuterA3
    rw [hphi1, one_smul, add_sub_cancel, ha1, matMA3_one]
    have hf1 : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, rBA3 • flipV0A3 (euc4SndCLM z))) = euc4FstCLM z := by simp [euc4FstCLM]
    have hf2 : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z, rBA3 • flipV0A3 (euc4SndCLM z))) = rBA3 • flipV0A3 (euc4SndCLM z) := by simp [euc4SndCLM]
    rw [hf1, hf2, ← qRatInvCLMA3_apply, ← qRatInvCLMA3_apply, map_smul]
  · rfl

private lemma fColA3_flat {z : Euc4} (hz : ‖euc4FstCLM z‖ ≤ rAA3) :
    fColA3 z = aInCLMA3 z := by
  rw [fColA3_inner (by unfold rAA3 at hz; linarith [rBA3_pos]), aInCLMA3_apply]
  unfold psiBlendA3 phiNormA3
  have hf1 : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, rBA3 • flipV0A3 (euc4SndCLM z))) = euc4FstCLM z := by simp [euc4FstCLM]
  rw [hf1, phiCutA3_zero hz, zero_smul, add_zero]

private lemma fColA3_cd : ContDiffOn ℝ ∞ fColA3 uColDomA3 := fun z hz => by
  by_cases hlt : ‖euc4FstCLM z‖ < 2 * rBA3
  · have hev : fColA3 =ᶠ[𝓝 z] (psiBlendA3 ∘ aInCLMA3) :=
      Filter.eventually_of_mem ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hlt)
        fun x hx => fColA3_inner hx
    exact (((psiBlendA3_cd.contDiffAt (isOpen_ball.mem_nhds (aInCLMA3_maps_box hlt hz.2.2))).comp z
      aInCLMA3.contDiff.contDiffAt).congr_of_eventuallyEq hev).contDiffWithinAt
  · have hgt : rBA3 < ‖euc4FstCLM z‖ := by linarith [not_lt.mp hlt, rBA3_pos]
    have hev : fColA3 =ᶠ[𝓝 z] (lAffMapA3 ∘ torusChordMap ∘ gOuterA3) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hgt)
        fun x hx => fColA3_outer (le_of_lt hx)
    exact ((contDiff_lAffMapA3.contDiffAt.comp z
      ((chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds (gOuterA3_maps_chord hz))).comp z
        (gOuterA3_cd.contDiffAt ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hz.1)))).congr_of_eventuallyEq hev).contDiffWithinAt

private lemma fColA3_bij {z : Euc4} (hz : z ∈ uColDomA3) : Bijective (fderiv ℝ fColA3 z) := by
  by_cases hlt : ‖euc4FstCLM z‖ < 2 * rBA3
  · have hev : fColA3 =ᶠ[𝓝 z] (psiBlendA3 ∘ aInCLMA3) :=
      Filter.eventually_of_mem ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hlt)
        fun x hx => fColA3_inner hx
    rw [hev.fderiv_eq, fderiv_comp z
      ((psiBlendA3_cd.contDiffAt (isOpen_ball.mem_nhds (aInCLMA3_maps_box hlt hz.2.2))).differentiableAt (by simp))
      aInCLMA3.differentiableAt, aInCLMA3.fderiv]
    exact (psiBlendA3_bij (aInCLMA3_maps_box hlt hz.2.2)).comp aInCLMA3_bij
  · have hgt : rBA3 < ‖euc4FstCLM z‖ := by linarith [not_lt.mp hlt, rBA3_pos]
    have hev : fColA3 =ᶠ[𝓝 z] (lAffMapA3 ∘ (torusChordMap ∘ gOuterA3)) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hgt)
        fun x hx => fColA3_outer (le_of_lt hx)
    have hG_diff : DifferentiableAt ℝ gOuterA3 z :=
      (gOuterA3_cd.contDiffAt ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hz.1)).differentiableAt (by simp)
    have hGI_diff : DifferentiableAt ℝ gOuterInvA3 (gOuterA3 z) :=
      (gOuterInvA3_cd.contDiffAt ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds
        (by simpa [gOuterA3, euc4FstCLM] using hz.1))).differentiableAt (by simp)
    have hG_bij := bijective_fderiv_of_local_leftInverse_A3 hG_diff hGI_diff (Filter.Eventually.of_forall gOuterA3_left)
    have hT_diff : DifferentiableAt ℝ torusChordMap (gOuterA3 z) :=
      (chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds (gOuterA3_maps_chord hz))).differentiableAt (by simp)
    rw [hev.fderiv_eq, fderiv_comp z (contDiff_lAffMapA3.differentiable (by simp) _) (hT_diff.comp z hG_diff),
      fderiv_comp z hT_diff hG_diff]
    exact (lAffMapA3_bijective_fderiv _).comp ((chordMap_bijective_fderiv_A3 _ (gOuterA3_maps_chord hz)).comp hG_bij)

private lemma lAff_chord_fst_lower {q v : Euc2} (hq : ‖q‖ ≤ 1 / 4) (hv : ‖v‖ ≤ 1) :
    (5 / 8 : ℝ) * ‖q‖ ≤ ‖(euc4ToEuc2Prod (lAffMapA3 (torusChordMap (euc2ProdToEuc4 (q, v))))).1‖ := by
  have hq_i (i : Fin 2) : |q i| ≤ 1 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q i).trans hq
  have hv_i (i : Fin 2) : |v i| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv
  have hfac (i : Fin 2) : (5 / 8 : ℝ) ≤ (1 + (1 / 4 : ℝ) * v i) * Real.sqrt (1 - q i ^ 2 / 4) := by
    have hq2 : q i ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [hq_i i, abs_nonneg (q i)]
    have hrt : (7 / 8 : ℝ) ≤ Real.sqrt (1 - q i ^ 2 / 4) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hvlo : (3 / 4 : ℝ) ≤ 1 + (1 / 4 : ℝ) * v i := by linarith [(abs_le.mp (hv_i i)).1]
    nlinarith
  have hsq : ‖(euc4ToEuc2Prod (lAffMapA3 (torusChordMap (euc2ProdToEuc4 (q, v))))).1‖ ^ 2 =
      ((1 + (1 / 4 : ℝ) * v 0) * Real.sqrt (1 - q 0 ^ 2 / 4) * q 0) ^ 2 +
      ((1 + (1 / 4 : ℝ) * v 1) * Real.sqrt (1 - q 1 ^ 2 / 4) * q 1) ^ 2 := by
    rw [euc2_norm_sq_expand]
    simp only [lAffMapA3, torusChordMap, torusThickMap, chordS1, euc4ToEuc2Prod_euc2ProdToEuc4,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hqsq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := euc2_norm_sq_expand q
  have h0 : ((5 / 8 : ℝ) * |q 0|) ^ 2 ≤ ((1 + (1 / 4 : ℝ) * v 0) * Real.sqrt (1 - q 0 ^ 2 / 4) * q 0) ^ 2 := by
    simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hfac 0) (abs_nonneg (q 0))) 2
  have h1 : ((5 / 8 : ℝ) * |q 1|) ^ 2 ≤ ((1 + (1 / 4 : ℝ) * v 1) * Real.sqrt (1 - q 1 ^ 2 / 4) * q 1) ^ 2 := by
    simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hfac 1) (abs_nonneg (q 1))) 2
  nlinarith [norm_nonneg q, norm_nonneg (euc4ToEuc2Prod (lAffMapA3 (torusChordMap (euc2ProdToEuc4 (q, v))))).1,
    sq_abs (q 0), sq_abs (q 1)]

private lemma fColA3_fst_gt_rin {z : Euc4} (hlo : rInA3 < ‖euc4FstCLM z‖) (hhi : ‖euc4FstCLM z‖ ≤ 1 / 4)
    (hv : ‖euc4SndCLM z‖ ≤ 1) : rInA3 < ‖(euc4ToEuc2Prod (fColA3 z)).1‖ := by
  by_cases h1 : ‖euc4FstCLM z‖ ≤ rAA3
  · rw [fColA3_flat h1, aInCLMA3_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hlo
  · by_cases h2 : ‖euc4FstCLM z‖ < 2 * rBA3
    · rw [fColA3_inner h2]
      have herr := psiBlendA3_err (aInCLMA3_maps_box h2 (by linarith))
      have hfst_err : ‖(euc4ToEuc2Prod (psiBlendA3 (aInCLMA3 z))).1 - euc4FstCLM z‖ ≤ (1 / 20 : ℝ) * rBA3 := by
        have heq : (euc4ToEuc2Prod (psiBlendA3 (aInCLMA3 z))).1 - euc4FstCLM z =
            euc4FstCLM (psiBlendA3 (aInCLMA3 z) - aInCLMA3 z) := by rw [map_sub, aInCLMA3_apply]; simp [euc4FstCLM]
        rw [heq]; exact (norm_euc4FstCLM_le _).trans herr
      have htri := norm_sub_norm_le (euc4FstCLM z) (euc4ToEuc2Prod (psiBlendA3 (aInCLMA3 z))).1
      rw [norm_sub_rev] at htri
      unfold rInA3 at *; unfold rAA3 at h1; linarith
    · rw [fColA3_outer (by linarith [not_lt.mp h2, rBA3_pos])]
      have hvn : ‖matMA3 (alphaCA3 ‖euc4FstCLM z‖) (flipV2 (euc4SndCLM z))‖ ≤ 1 :=
        (matMA3_norm _ (alphaCA3_bounds _).1 (alphaCA3_bounds _).2).trans ((norm_flipV2 _).le.trans hv)
      have hl := lAff_chord_fst_lower hhi hvn
      unfold gOuterA3 rInA3; linarith [not_lt.mp h2, rBA3_pos]

private lemma fColA3_small_bounds {z : Euc4} (hlt : ‖euc4FstCLM z‖ < rBA3) (hv : ‖euc4SndCLM z‖ ≤ 1) :
    ‖(euc4ToEuc2Prod (fColA3 z)).1‖ < (5 / 4 : ℝ) * rBA3 ∧
    |(euc4ToEuc2Prod (fColA3 z)).2 1| < 1 / 32 := by
  rw [fColA3_inner (by linarith [rBA3_pos])]
  have herr := psiBlendA3_err (aInCLMA3_maps_box (by linarith [rBA3_pos]) (by linarith))
  have h1 : ‖(euc4ToEuc2Prod (psiBlendA3 (aInCLMA3 z))).1 - euc4FstCLM z‖ ≤ (1 / 20 : ℝ) * rBA3 := by
    have heq : (euc4ToEuc2Prod (psiBlendA3 (aInCLMA3 z))).1 - euc4FstCLM z =
        euc4FstCLM (psiBlendA3 (aInCLMA3 z) - aInCLMA3 z) := by rw [map_sub, aInCLMA3_apply]; simp [euc4FstCLM]
    rw [heq]; exact (norm_euc4FstCLM_le _).trans herr
  have h2 : ‖(euc4ToEuc2Prod (psiBlendA3 (aInCLMA3 z))).2 - rBA3 • flipV0A3 (euc4SndCLM z)‖ ≤ (1 / 20 : ℝ) * rBA3 := by
    have heq : (euc4ToEuc2Prod (psiBlendA3 (aInCLMA3 z))).2 - rBA3 • flipV0A3 (euc4SndCLM z) =
        euc4SndCLM (psiBlendA3 (aInCLMA3 z) - aInCLMA3 z) := by rw [map_sub, aInCLMA3_apply]; simp [euc4SndCLM]
    rw [heq]; exact (norm_euc4SndCLM_le _).trans herr
  constructor
  · linarith [norm_sub_norm_le (euc4ToEuc2Prod (psiBlendA3 (aInCLMA3 z))).1 (euc4FstCLM z), rBA3_pos]
  · have htri := norm_sub_norm_le (euc4ToEuc2Prod (psiBlendA3 (aInCLMA3 z))).2 (rBA3 • flipV0A3 (euc4SndCLM z))
    have hrn : ‖rBA3 • flipV0A3 (euc4SndCLM z)‖ ≤ rBA3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos rBA3_pos, norm_flipV0A3]; nlinarith [rBA3_pos]
    have hcoord : |(euc4ToEuc2Prod (psiBlendA3 (aInCLMA3 z))).2 1| ≤ ‖(euc4ToEuc2Prod (psiBlendA3 (aInCLMA3 z))).2‖ :=
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((euc4ToEuc2Prod (psiBlendA3 (aInCLMA3 z))).2) (1 : Fin 2)
    linarith [rBA3_le256]

private lemma fColA3_norm_le25 {z : Euc4} (hq : ‖euc4FstCLM z‖ ≤ 1 / 4) (hv : ‖euc4SndCLM z‖ ≤ 1) :
    ‖fColA3 z‖ ≤ 25 := by
  by_cases hlt : ‖euc4FstCLM z‖ < 2 * rBA3
  · rw [fColA3_inner hlt]
    have hbox := aInCLMA3_maps_box hlt (by linarith)
    have herr := psiBlendA3_err hbox
    have hnormA : ‖aInCLMA3 z‖ < 4 * rBA3 := mem_ball_zero_iff.mp hbox
    calc ‖psiBlendA3 (aInCLMA3 z)‖ ≤ ‖psiBlendA3 (aInCLMA3 z) - aInCLMA3 z‖ + ‖aInCLMA3 z‖ := by
          simpa using norm_add_le (psiBlendA3 (aInCLMA3 z) - aInCLMA3 z) (aInCLMA3 z)
      _ ≤ (1 / 20 : ℝ) * rBA3 + 4 * rBA3 := by linarith
      _ ≤ 25 := by linarith [rBA3_le256]
  · rw [fColA3_outer (by linarith [not_lt.mp hlt, rBA3_pos])]
    have hvn : ‖matMA3 (alphaCA3 ‖euc4FstCLM z‖) (flipV2 (euc4SndCLM z))‖ ≤ 1 :=
      (matMA3_norm _ (alphaCA3_bounds _).1 (alphaCA3_bounds _).2).trans ((norm_flipV2 _).le.trans hv)
    let c := chordPairA3 (euc4FstCLM z) (by linarith)
    have htor2 : ‖torusChordMap (gOuterA3 z)‖ < 2 := by
      have heq : torusChordMap (gOuterA3 z) =
          torusThickMap c.1.1 c.2.1 (matMA3 (alphaCA3 ‖euc4FstCLM z‖) (flipV2 (euc4SndCLM z))) := by
        simp [gOuterA3, torusChordMap, c, chordPairA3]
      rw [heq]
      exact mem_ball_zero_iff.mp (torusThickMap_mem_ball_two_A3
        (mem_sphere_zero_iff_norm.mp c.1.2) (mem_sphere_zero_iff_norm.mp c.2.2) hvn)
    exact (lAffMapA3_norm_bound htor2.le).le

private lemma fColA3_inj : InjOn fColA3 {z : Euc4 | 0 < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 / 4 ∧ ‖euc4SndCLM z‖ ≤ 1} := by
  rintro x ⟨hx0, hxq, hxv⟩ y ⟨hy0, hyq, hyv⟩ hxy
  by_cases hx1 : ‖euc4FstCLM x‖ < 2 * rBA3 <;> by_cases hy1 : ‖euc4FstCLM y‖ < 2 * rBA3
  · rw [fColA3_inner hx1, fColA3_inner hy1] at hxy
    exact aInCLMA3_bij.1 (psiBlendA3_inj (aInCLMA3_maps_box hx1 (by linarith)) (aInCLMA3_maps_box hy1 (by linarith)) hxy)
  · by_cases hx2 : ‖euc4FstCLM x‖ < rBA3
    · have hxl := (fColA3_small_bounds hx2 hxv).1
      have hy_out : fColA3 y = lAffMapA3 (torusChordMap (gOuterA3 y)) :=
        fColA3_outer (by linarith [not_lt.mp hy1, rBA3_pos])
      have hvn : ‖matMA3 (alphaCA3 ‖euc4FstCLM y‖) (flipV2 (euc4SndCLM y))‖ ≤ 1 :=
        (matMA3_norm _ (alphaCA3_bounds _).1 (alphaCA3_bounds _).2).trans ((norm_flipV2 _).le.trans hyv)
      have hyl : (5 / 8 : ℝ) * ‖euc4FstCLM y‖ ≤ ‖(euc4ToEuc2Prod (fColA3 y)).1‖ := by
        rw [hy_out]; exact lAff_chord_fst_lower hyq hvn
      rw [← hxy] at hyl; linarith [not_lt.mp hy1]
    · rw [fColA3_outer (not_lt.mp hx2), fColA3_outer (by linarith [not_lt.mp hy1, rBA3_pos])] at hxy
      have hg := congrArg chord4DInvA3 (lAffDiffeoA3.injective hxy)
      rw [chordMap_leftInverse_A3 _ (gOuterA3_maps_chord ⟨hx0, by linarith, by linarith⟩),
        chordMap_leftInverse_A3 _ (gOuterA3_maps_chord ⟨hy0, by linarith, by linarith⟩)] at hg
      exact (gOuterA3_left x).symm.trans ((congrArg gOuterInvA3 hg).trans (gOuterA3_left y))
  · by_cases hy2 : ‖euc4FstCLM y‖ < rBA3
    · have hyl := (fColA3_small_bounds hy2 hyv).1
      have hx_out : fColA3 x = lAffMapA3 (torusChordMap (gOuterA3 x)) :=
        fColA3_outer (by linarith [not_lt.mp hx1, rBA3_pos])
      have hvn : ‖matMA3 (alphaCA3 ‖euc4FstCLM x‖) (flipV2 (euc4SndCLM x))‖ ≤ 1 :=
        (matMA3_norm _ (alphaCA3_bounds _).1 (alphaCA3_bounds _).2).trans ((norm_flipV2 _).le.trans hxv)
      have hxl : (5 / 8 : ℝ) * ‖euc4FstCLM x‖ ≤ ‖(euc4ToEuc2Prod (fColA3 x)).1‖ := by
        rw [hx_out]; exact lAff_chord_fst_lower hxq hvn
      rw [hxy] at hxl; linarith [not_lt.mp hx1]
    · rw [fColA3_outer (by linarith [not_lt.mp hx1, rBA3_pos]), fColA3_outer (not_lt.mp hy2)] at hxy
      have hg := congrArg chord4DInvA3 (lAffDiffeoA3.injective hxy)
      rw [chordMap_leftInverse_A3 _ (gOuterA3_maps_chord ⟨hx0, by linarith, by linarith⟩),
        chordMap_leftInverse_A3 _ (gOuterA3_maps_chord ⟨hy0, by linarith, by linarith⟩)] at hg
      exact (gOuterA3_left x).symm.trans ((congrArg gOuterInvA3 hg).trans (gOuterA3_left y))
  · rw [fColA3_outer (by linarith [not_lt.mp hx1, rBA3_pos]),
      fColA3_outer (by linarith [not_lt.mp hy1, rBA3_pos])] at hxy
    have hg := congrArg chord4DInvA3 (lAffDiffeoA3.injective hxy)
    rw [chordMap_leftInverse_A3 _ (gOuterA3_maps_chord ⟨hx0, by linarith, by linarith⟩),
      chordMap_leftInverse_A3 _ (gOuterA3_maps_chord ⟨hy0, by linarith, by linarith⟩)] at hg
    exact (gOuterA3_left x).symm.trans ((congrArg gOuterInvA3 hg).trans (gOuterA3_left y))

/-! ### Section 5: Radial map `radMapA3`, thinning `fThinA3`, tube `fTubeA3`, and base `fUnitA3` -/

private def cRhoA3 : ℝ := 1 / 4 - (11 / 8 : ℝ) * rInA3
private lemma cRhoA3_pos : 0 < cRhoA3 := by unfold cRhoA3 rInA3; linarith [rBA3_le256]

private def rhoFunA3 (r : ℝ) : ℝ :=
  rInA3 * (3 / 2 - r) + cRhoA3 * Real.smoothTransition (4 * (1 / 2 - r))

private lemma rhoFunA3_cd : ContDiff ℝ ∞ rhoFunA3 :=
  (contDiff_const.mul (contDiff_const.sub contDiff_id)).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))))

private lemma rhoFunA3_deriv (r : ℝ) :
    HasDerivAt rhoFunA3 (-rInA3 - 4 * cRhoA3 * deriv Real.smoothTransition (4 * (1 / 2 - r))) r := by
  have h1 : HasDerivAt (fun x : ℝ => rInA3 * (3 / 2 - x)) (-rInA3) r := by
    have h := ((hasDerivAt_const r (3 / 2 : ℝ)).sub (hasDerivAt_id r)).const_mul rInA3
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => 4 * (1 / 2 - x)) (-4) r := by
    have h := ((hasDerivAt_const r (1 / 2 : ℝ)).sub (hasDerivAt_id r)).const_mul 4
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun x : ℝ => cRhoA3 * Real.smoothTransition (4 * (1 / 2 - x)))
      (-(4 * cRhoA3 * deriv Real.smoothTransition (4 * (1 / 2 - r)))) r := by
    have h := (((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp r h2).const_mul cRhoA3
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
  exact ((h1.add h3).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)

private lemma rhoFunA3_deriv_neg (r : ℝ) : deriv rhoFunA3 r ≤ -rInA3 := by
  rw [(rhoFunA3_deriv r).deriv]
  nlinarith [Real.smoothTransition.monotone.deriv_nonneg (x := 4 * (1 / 2 - r)), cRhoA3_pos]

private lemma rhoFunA3_strictAnti : StrictAnti rhoFunA3 :=
  strictAnti_of_deriv_neg fun r => lt_of_le_of_lt (rhoFunA3_deriv_neg r) (by linarith [rInA3_pos])

private lemma rhoFunA3_ge_half {r : ℝ} (hr : 1 / 2 ≤ r) : rhoFunA3 r = rInA3 * (3 / 2 - r) := by
  unfold rhoFunA3; rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

private lemma rhoFunA3_le_quarter {r : ℝ} (hr : r ≤ 1 / 4) : rhoFunA3 r = rInA3 * (3 / 2 - r) + cRhoA3 := by
  unfold rhoFunA3; rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private lemma rhoFunA3_eighth : rhoFunA3 (1 / 8) = 1 / 4 := by
  rw [rhoFunA3_le_quarter (by norm_num)]; unfold cRhoA3; ring

private lemma rhoFunA3_half : rhoFunA3 (1 / 2) = rInA3 := by
  rw [rhoFunA3_ge_half le_rfl]; ring

private lemma rhoFunA3_range {r : ℝ} (h1 : 1 / 16 < r) (h2 : r < 5 / 8) :
    0 < rhoFunA3 r ∧ rhoFunA3 r < 1 / 2 := by
  have hlo : rInA3 * (7 / 8 : ℝ) < rhoFunA3 r := by
    have := rhoFunA3_strictAnti h2; rw [rhoFunA3_ge_half (by norm_num)] at this; linarith
  have hhi : rhoFunA3 r < rhoFunA3 (1 / 16) := rhoFunA3_strictAnti h1
  have h16 : rhoFunA3 (1 / 16) = rInA3 * (3 / 2 - 1 / 16) + cRhoA3 := rhoFunA3_le_quarter (by norm_num)
  rw [h16] at hhi
  unfold cRhoA3 rInA3 at hhi
  exact ⟨by linarith [rInA3_pos], by linarith [rBA3_le256]⟩

private def radMapA3 (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((rhoFunA3 (‖euc4FstCLM z‖ / epsGA3) * ‖euc4FstCLM z‖⁻¹) • euc4FstCLM z, euc4SndCLM z)

private lemma radMapA3_norm {z : Euc4} (h1 : (1 / 16 : ℝ) * epsGA3 < ‖euc4FstCLM z‖)
    (h2 : ‖euc4FstCLM z‖ < (5 / 8 : ℝ) * epsGA3) :
    ‖euc4FstCLM (radMapA3 z)‖ = rhoFunA3 (‖euc4FstCLM z‖ / epsGA3) := by
  have hu_pos : 0 < ‖euc4FstCLM z‖ := by linarith [epsGA3_pos]
  have hrp := (rhoFunA3_range ((lt_div_iff₀ epsGA3_pos).mpr h1) ((div_lt_iff₀ epsGA3_pos).mpr h2)).1
  unfold radMapA3
  change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos hrp (inv_pos.mpr hu_pos)), mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]

private lemma radMapA3_cd : ContDiffOn ℝ ∞ radMapA3 {z : Euc4 | 0 < ‖euc4FstCLM z‖} := by
  have hn : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) {z : Euc4 | 0 < ‖euc4FstCLM z‖} := fun z hz =>
    ((contDiffAt_norm ℝ (norm_pos_iff.mp hz)).comp z euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hr : ContDiffOn ℝ ∞ (fun z : Euc4 => rhoFunA3 (‖euc4FstCLM z‖ / epsGA3)) {z : Euc4 | 0 < ‖euc4FstCLM z‖} :=
    rhoFunA3_cd.comp_contDiffOn (hn.div_const epsGA3)
  have hinv : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖⁻¹) {z : Euc4 | 0 < ‖euc4FstCLM z‖} :=
    hn.inv fun z hz => ne_of_gt hz
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (((hr.mul hinv).smul euc4FstCLM.contDiff.contDiffOn).prodMk euc4SndCLM.contDiff.contDiffOn)

private lemma radMapA3_bij {z : Euc4} (h1 : (1 / 16 : ℝ) * epsGA3 < ‖euc4FstCLM z‖)
    (h2 : ‖euc4FstCLM z‖ < (5 / 8 : ℝ) * epsGA3) : Bijective (fderiv ℝ radMapA3 z) := by
  let r0 : ℝ := ‖euc4FstCLM z‖ / epsGA3
  have hd0 : deriv rhoFunA3 r0 ≠ 0 := ne_of_lt (lt_of_le_of_lt (rhoFunA3_deriv_neg r0) (by linarith [rInA3_pos]))
  have hstrict := rhoFunA3_cd.contDiffAt.hasStrictDerivAt' (rhoFunA3_deriv r0) (by simp)
  have hsd : HasStrictDerivAt rhoFunA3 (deriv rhoFunA3 r0) r0 := by rw [(rhoFunA3_deriv r0).deriv]; exact hstrict
  let gRho := hsd.localInverse rhoFunA3 (deriv rhoFunA3 r0) r0 hd0
  let invMap : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 ((epsGA3 * gRho ‖euc4FstCLM w‖ * ‖euc4FstCLM w‖⁻¹) • euc4FstCLM w, euc4SndCLM w)
  have hUopen : IsOpen {x : Euc4 | (1 / 16 : ℝ) * epsGA3 < ‖euc4FstCLM x‖ ∧ ‖euc4FstCLM x‖ < (5 / 8 : ℝ) * epsGA3} :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
  have hcontR : Continuous (fun x : Euc4 => ‖euc4FstCLM x‖ / epsGA3) := euc4FstCLM.continuous.norm.div_const epsGA3
  have hEv : invMap ∘ radMapA3 =ᶠ[𝓝 z] id := by
    filter_upwards [hUopen.mem_nhds ⟨h1, h2⟩,
      hcontR.continuousAt (show {t | gRho (rhoFunA3 t) = t} ∈ 𝓝 r0 from hsd.eventually_left_inverse hd0)] with x hx hgx
    have hxn := radMapA3_norm hx.1 hx.2
    have hxp : 0 < ‖euc4FstCLM x‖ := by linarith [hx.1, epsGA3_pos]
    have hrp := (rhoFunA3_range ((lt_div_iff₀ epsGA3_pos).mpr hx.1) ((div_lt_iff₀ epsGA3_pos).mpr hx.2)).1
    change euc2ProdToEuc4 ((epsGA3 * gRho ‖euc4FstCLM (radMapA3 x)‖ * ‖euc4FstCLM (radMapA3 x)‖⁻¹) •
      euc4FstCLM (radMapA3 x), euc4SndCLM (radMapA3 x)) = x
    rw [hxn, hgx]
    have hf1 : euc4FstCLM (radMapA3 x) = (rhoFunA3 (‖euc4FstCLM x‖ / epsGA3) * ‖euc4FstCLM x‖⁻¹) • euc4FstCLM x := by
      simp [radMapA3, euc4FstCLM]
    have hf2 : euc4SndCLM (radMapA3 x) = euc4SndCLM x := by simp [radMapA3, euc4SndCLM]
    rw [hf1, hf2, smul_smul]
    have hc : epsGA3 * (‖euc4FstCLM x‖ / epsGA3) * (rhoFunA3 (‖euc4FstCLM x‖ / epsGA3))⁻¹ *
        (rhoFunA3 (‖euc4FstCLM x‖ / epsGA3) * ‖euc4FstCLM x‖⁻¹) = 1 := by
      field_simp [epsGA3_pos.ne', hxp.ne', hrp.ne']
    rw [hc, one_smul]; exact euc2ProdToEuc4_euc4ToEuc2Prod x
  have hdiff1 : DifferentiableAt ℝ radMapA3 z :=
    (radMapA3_cd.contDiffAt ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds
      (show (0 : ℝ) < ‖euc4FstCLM z‖ by linarith [epsGA3_pos]))).differentiableAt (by simp)
  have hrn_pos : 0 < ‖euc4FstCLM (radMapA3 z)‖ := by
    rw [radMapA3_norm h1 h2]
    exact (rhoFunA3_range ((lt_div_iff₀ epsGA3_pos).mpr h1) ((div_lt_iff₀ epsGA3_pos).mpr h2)).1
  have hdn : DifferentiableAt ℝ (fun w : Euc4 => ‖euc4FstCLM w‖) (radMapA3 z) :=
    ((contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp hrn_pos)).comp _ euc4FstCLM.contDiff.contDiffAt).differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ gRho ‖euc4FstCLM (radMapA3 z)‖ := by
    rw [radMapA3_norm h1 h2]; exact (hsd.to_localInverse hd0).hasDerivAt.differentiableAt
  have hdiff2 : DifferentiableAt ℝ invMap (radMapA3 z) :=
    euc2ProdToEuc4CLM.differentiableAt.comp _
      ((((hdg.comp (radMapA3 z) hdn).const_mul epsGA3).mul (hdn.inv hrn_pos.ne')).smul euc4FstCLM.differentiableAt |>.prodMk
        euc4SndCLM.differentiableAt)
  exact bijective_fderiv_of_local_leftInverse_A3 hdiff1 hdiff2 hEv

private lemma radMapA3_inj :
    InjOn radMapA3 {z : Euc4 | (1 / 16 : ℝ) * epsGA3 < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < (5 / 8 : ℝ) * epsGA3} := by
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ hxy
  have hrho_eq : rhoFunA3 (‖euc4FstCLM x‖ / epsGA3) = rhoFunA3 (‖euc4FstCLM y‖ / epsGA3) := by
    rw [← radMapA3_norm hx1 hx2, ← radMapA3_norm hy1 hy2, hxy]
  have hnorm_eq : ‖euc4FstCLM x‖ = ‖euc4FstCLM y‖ :=
    (div_left_inj' epsGA3_pos.ne').mp (rhoFunA3_strictAnti.injective hrho_eq)
  have hfst : (rhoFunA3 (‖euc4FstCLM x‖ / epsGA3) * ‖euc4FstCLM x‖⁻¹) • euc4FstCLM x =
      (rhoFunA3 (‖euc4FstCLM y‖ / epsGA3) * ‖euc4FstCLM y‖⁻¹) • euc4FstCLM y := by
    simpa [radMapA3, euc4FstCLM] using congrArg euc4FstCLM hxy
  have hsnd : euc4SndCLM x = euc4SndCLM y := by
    simpa [radMapA3, euc4SndCLM] using congrArg euc4SndCLM hxy
  rw [hnorm_eq] at hfst
  have hc_ne : rhoFunA3 (‖euc4FstCLM y‖ / epsGA3) * ‖euc4FstCLM y‖⁻¹ ≠ 0 :=
    mul_ne_zero (rhoFunA3_range ((lt_div_iff₀ epsGA3_pos).mpr hy1) ((div_lt_iff₀ epsGA3_pos).mpr hy2)).1.ne'
      (inv_ne_zero (by linarith [epsGA3_pos]))
  exact (euc2ProdToEuc4_euc4ToEuc2Prod x).symm.trans
    ((congrArg euc2ProdToEuc4 (Prod.ext (smul_right_injective Euc2 hc_ne hfst) hsnd)).trans
      (euc2ProdToEuc4_euc4ToEuc2Prod y))

private def thetaFunA3 (r : ℝ) : ℝ := epsGA3 + (1 - epsGA3) * Real.smoothTransition (4 * r - 2)

private lemma thetaFunA3_cd : ContDiff ℝ ∞ thetaFunA3 :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)))

private lemma thetaFunA3_bounds (r : ℝ) : epsGA3 ≤ thetaFunA3 r ∧ thetaFunA3 r ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg (4 * r - 2)
  have h1 := Real.smoothTransition.le_one (4 * r - 2)
  unfold thetaFunA3; constructor <;> nlinarith [epsGA3_le8]

private lemma thetaFunA3_eq_eps {r : ℝ} (hr : r ≤ 1 / 2) : thetaFunA3 r = epsGA3 := by
  unfold thetaFunA3; rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

private lemma thetaFunA3_eq_one {r : ℝ} (hr : 3 / 4 ≤ r) : thetaFunA3 r = 1 := by
  unfold thetaFunA3; rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]; ring

private def fThinA3 (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (euc4FstCLM z, thetaFunA3 ‖euc4FstCLM z‖ • euc4SndCLM z)

private def fThinInvA3 (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (euc4FstCLM z, (thetaFunA3 ‖euc4FstCLM z‖)⁻¹ • euc4SndCLM z)

private lemma fThinA3_left (z : Euc4) : fThinInvA3 (fThinA3 z) = z := by
  unfold fThinInvA3 fThinA3
  have hf1 : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, thetaFunA3 ‖euc4FstCLM z‖ • euc4SndCLM z)) = euc4FstCLM z := by simp [euc4FstCLM]
  have hf2 : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z, thetaFunA3 ‖euc4FstCLM z‖ • euc4SndCLM z)) =
      thetaFunA3 ‖euc4FstCLM z‖ • euc4SndCLM z := by simp [euc4SndCLM]
  rw [hf1, hf2, smul_smul, inv_mul_cancel₀ (lt_of_lt_of_le epsGA3_pos (thetaFunA3_bounds _).1).ne', one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

private lemma fThinA3_cd : ContDiffOn ℝ ∞ fThinA3 {z : Euc4 | 0 < ‖euc4FstCLM z‖} := by
  have hn : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) {z : Euc4 | 0 < ‖euc4FstCLM z‖} := fun z hz =>
    ((contDiffAt_norm ℝ (norm_pos_iff.mp hz)).comp z euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (euc4FstCLM.contDiff.contDiffOn.prodMk ((thetaFunA3_cd.comp_contDiffOn hn).smul euc4SndCLM.contDiff.contDiffOn))

private lemma fThinInvA3_cd : ContDiffOn ℝ ∞ fThinInvA3 {z : Euc4 | 0 < ‖euc4FstCLM z‖} := by
  have hn : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) {z : Euc4 | 0 < ‖euc4FstCLM z‖} := fun z hz =>
    ((contDiffAt_norm ℝ (norm_pos_iff.mp hz)).comp z euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (euc4FstCLM.contDiff.contDiffOn.prodMk
      (((thetaFunA3_cd.comp_contDiffOn hn).inv fun z _ => (lt_of_lt_of_le epsGA3_pos (thetaFunA3_bounds _).1).ne').smul
        euc4SndCLM.contDiff.contDiffOn))

private def phiTubeCLMA3 : Euc4 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp ((epsGA3 • euc4FstCLM).prod euc4SndCLM)

private def scaleUInvCLMA3 : Euc4 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp ((epsGA3⁻¹ • euc4FstCLM).prod euc4SndCLM)

private def halfScaleCLMA3 : Euc4 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp ((epsGA3⁻¹ • euc4FstCLM).prod ((1 / 2 : ℝ) • euc4SndCLM))

private lemma phiTubeCLMA3_fst (w : Euc4) : (euc4ToEuc2Prod (phiTubeCLMA3 w)).1 = epsGA3 • euc4FstCLM w := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4CLM (epsGA3 • euc4FstCLM w, euc4SndCLM w))).1 = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4CLM]

private lemma phiTubeCLMA3_snd (w : Euc4) : (euc4ToEuc2Prod (phiTubeCLMA3 w)).2 = euc4SndCLM w := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4CLM (epsGA3 • euc4FstCLM w, euc4SndCLM w))).2 = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4CLM]

private lemma scaleUInvCLMA3_fst (z : Euc4) : (euc4ToEuc2Prod (scaleUInvCLMA3 z)).1 = epsGA3⁻¹ • euc4FstCLM z := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4CLM (epsGA3⁻¹ • euc4FstCLM z, euc4SndCLM z))).1 = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4CLM]

private lemma scaleUInvCLMA3_snd (z : Euc4) : (euc4ToEuc2Prod (scaleUInvCLMA3 z)).2 = euc4SndCLM z := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4CLM (epsGA3⁻¹ • euc4FstCLM z, euc4SndCLM z))).2 = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4CLM]

private lemma halfScaleCLMA3_fst (z : Euc4) : (euc4ToEuc2Prod (halfScaleCLMA3 z)).1 = epsGA3⁻¹ • euc4FstCLM z := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4CLM (epsGA3⁻¹ • euc4FstCLM z, (1 / 2 : ℝ) • euc4SndCLM z))).1 = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4CLM]

private lemma halfScaleCLMA3_snd (z : Euc4) : (euc4ToEuc2Prod (halfScaleCLMA3 z)).2 = (1 / 2 : ℝ) • euc4SndCLM z := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4CLM (epsGA3⁻¹ • euc4FstCLM z, (1 / 2 : ℝ) • euc4SndCLM z))).2 = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4CLM]

private def fTubeA3 (z : Euc4) : Euc4 :=
  phiTubeCLMA3 (tubeNeck4D 1 (1 / 2) wScaleA3 (scaleUInvCLMA3 z))

private lemma phiTubeCLMA3_bij : Bijective phiTubeCLMA3 :=
  ⟨Function.LeftInverse.injective (g := scaleUInvCLMA3) fun x => by
    ext i; fin_cases i
    · change epsGA3⁻¹ * (epsGA3 * x 0) = x 0; exact inv_mul_cancel_left₀ epsGA3_pos.ne' _
    · change epsGA3⁻¹ * (epsGA3 * x 1) = x 1; exact inv_mul_cancel_left₀ epsGA3_pos.ne' _
    · rfl
    · rfl,
   Function.RightInverse.surjective (g := scaleUInvCLMA3) fun x => by
    ext i; fin_cases i
    · change epsGA3 * (epsGA3⁻¹ * x 0) = x 0; exact mul_inv_cancel_left₀ epsGA3_pos.ne' _
    · change epsGA3 * (epsGA3⁻¹ * x 1) = x 1; exact mul_inv_cancel_left₀ epsGA3_pos.ne' _
    · rfl
    · rfl⟩

private lemma halfScaleCLMA3_bij : Bijective halfScaleCLMA3 := by
  let invC : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((epsGA3 • euc4FstCLM).prod ((2 : ℝ) • euc4SndCLM))
  exact ⟨Function.LeftInverse.injective (g := invC) fun x => by
    ext i; fin_cases i
    · change epsGA3 * (epsGA3⁻¹ * x 0) = x 0; exact mul_inv_cancel_left₀ epsGA3_pos.ne' _
    · change epsGA3 * (epsGA3⁻¹ * x 1) = x 1; exact mul_inv_cancel_left₀ epsGA3_pos.ne' _
    · change 2 * ((1 / 2 : ℝ) * x 2) = x 2; ring
    · change 2 * ((1 / 2 : ℝ) * x 3) = x 3; ring,
   Function.RightInverse.surjective (g := invC) fun x => by
    ext i; fin_cases i
    · change epsGA3⁻¹ * (epsGA3 * x 0) = x 0; exact inv_mul_cancel_left₀ epsGA3_pos.ne' _
    · change epsGA3⁻¹ * (epsGA3 * x 1) = x 1; exact inv_mul_cancel_left₀ epsGA3_pos.ne' _
    · change (1 / 2 : ℝ) * (2 * x 2) = x 2; ring
    · change (1 / 2 : ℝ) * (2 * x 3) = x 3; ring⟩

private lemma fTubeA3_eq_halfV :
    fTubeA3 = phiTubeCLMA3 ∘ tubeNeck4D 1 (1 / 2) (2 * wScaleA3) ∘ halfScaleCLMA3 := by
  funext z
  simp only [Function.comp_apply]
  unfold fTubeA3 tubeNeck4D; dsimp only
  rw [scaleUInvCLMA3_fst, scaleUInvCLMA3_snd, halfScaleCLMA3_fst, halfScaleCLMA3_snd]
  apply congrArg phiTubeCLMA3; apply congrArg euc2ProdToEuc4; apply Prod.ext <;> dsimp only
  · congr 1
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  · ext i; fin_cases i
    · change ((1 / 2 : ℝ) / tubeHeight) * (tubeS0 _ + wScaleA3 * (euc4SndCLM z) 0 * Real.cos (tubeAngle _)) =
        ((1 / 2 : ℝ) / tubeHeight) * (tubeS0 _ + (2 * wScaleA3) * ((1 / 2 : ℝ) * (euc4SndCLM z) 0) * Real.cos (tubeAngle _))
      ring
    · change ((1 / 2 : ℝ) / tubeHeight) * wScaleA3 * (euc4SndCLM z) 1 =
        ((1 / 2 : ℝ) / tubeHeight) * (2 * wScaleA3) * ((1 / 2 : ℝ) * (euc4SndCLM z) 1)
      ring

private lemma fTubeA3_outer_overlap {z : Euc4} (h1 : (7 / 8 : ℝ) * epsGA3 ≤ ‖euc4FstCLM z‖)
    (_h2 : ‖euc4FstCLM z‖ ≤ epsGA3) :
    fTubeA3 z = euc2ProdToEuc4 (euc4FstCLM z, epsGA3 • euc4SndCLM z) := by
  have hu_pos : 0 < ‖euc4FstCLM z‖ := by linarith [epsGA3_pos]
  have hfst_sc := scaleUInvCLMA3_fst z
  have hsnd_sc := scaleUInvCLMA3_snd z
  have hn_sc : ‖(euc4ToEuc2Prod (scaleUInvCLMA3 z)).1‖ = ‖euc4FstCLM z‖ / epsGA3 := by
    rw [hfst_sc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr epsGA3_pos), inv_mul_eq_div]
  have ht_le : 2 * (1 - ‖(euc4ToEuc2Prod (scaleUInvCLMA3 z)).1‖) ≤ 1 / 4 := by
    rw [hn_sc]; have := (le_div_iff₀ epsGA3_pos).mpr h1; linarith
  unfold fTubeA3 tubeNeck4D; dsimp only
  rw [tubeAngle_eq_zero ht_le, Real.sin_zero, Real.cos_zero,
    tubeR0_eq_neg_of_le_quarter ht_le, tubeS0_eq_zero_of_le_quarter ht_le, hn_sc, hfst_sc, hsnd_sc]
  change euc2ProdToEuc4 (epsGA3 • (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
    (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  apply congrArg euc2ProdToEuc4; apply Prod.ext
  · rw [smul_smul, smul_smul]
    have hc : epsGA3 * ((1 + 1 / 2 * (-(2 * (1 - ‖euc4FstCLM z‖ / epsGA3)) + wScaleA3 * euc4SndCLM z 0 * 0)) *
        (‖euc4FstCLM z‖ / epsGA3)⁻¹) * epsGA3⁻¹ = 1 := by field_simp [epsGA3_pos.ne', hu_pos.ne']; ring
    rw [hc, one_smul]
  · ext i; fin_cases i
    · change ((1 / 2 : ℝ) / tubeHeight) * (0 + wScaleA3 * euc4SndCLM z 0 * 1) = epsGA3 * euc4SndCLM z 0
      rw [zero_add, mul_one, ← mul_assoc, half_div_height_wScaleA3]
    · change ((1 / 2 : ℝ) / tubeHeight) * wScaleA3 * euc4SndCLM z 1 = epsGA3 * euc4SndCLM z 1
      rw [half_div_height_wScaleA3]

private lemma fTubeA3_inner_overlap {z : Euc4} (h1 : (1 / 2 : ℝ) * epsGA3 ≤ ‖euc4FstCLM z‖)
    (h2 : ‖euc4FstCLM z‖ ≤ (5 / 8 : ℝ) * epsGA3) :
    fTubeA3 z = sSmallMapA3 (dScMapA3 (fColA3 (radMapA3 z))) := by
  have hu_pos : 0 < ‖euc4FstCLM z‖ := by linarith [epsGA3_pos]
  have hr_lo : 1 / 2 ≤ ‖euc4FstCLM z‖ / epsGA3 := (le_div_iff₀ epsGA3_pos).mpr h1
  have hr_hi : ‖euc4FstCLM z‖ / epsGA3 ≤ 5 / 8 := (div_le_iff₀ epsGA3_pos).mpr h2
  have ht_ge : 3 / 4 ≤ 2 * (1 - ‖euc4FstCLM z‖ / epsGA3) := by linarith
  have hrho_val : rhoFunA3 (‖euc4FstCLM z‖ / epsGA3) = rInA3 * (3 / 2 - ‖euc4FstCLM z‖ / epsGA3) :=
    rhoFunA3_ge_half hr_lo
  have hrad_n : ‖euc4FstCLM (radMapA3 z)‖ = rInA3 * (3 / 2 - ‖euc4FstCLM z‖ / epsGA3) := by
    have hpos : 0 < rInA3 * (3 / 2 - ‖euc4FstCLM z‖ / epsGA3) := mul_pos rInA3_pos (by linarith)
    unfold radMapA3; change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hrho_val, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hpos (inv_pos.mpr hu_pos)), mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
  have hrad_le_ra : ‖euc4FstCLM (radMapA3 z)‖ ≤ rAA3 := by
    rw [hrad_n]; unfold rInA3 rAA3; nlinarith [rBA3_pos]
  rw [fColA3_flat hrad_le_ra, aInCLMA3_apply]
  have hfst_sc := scaleUInvCLMA3_fst z
  have hsnd_sc := scaleUInvCLMA3_snd z
  have hn_sc : ‖(euc4ToEuc2Prod (scaleUInvCLMA3 z)).1‖ = ‖euc4FstCLM z‖ / epsGA3 := by
    rw [hfst_sc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr epsGA3_pos), inv_mul_eq_div]
  unfold fTubeA3 tubeNeck4D; dsimp only
  rw [hn_sc, tubeAngle_eq_pi ht_ge, Real.sin_pi, Real.cos_pi,
    tubeR0_eq_sub_one_of_ge_three_quarters ht_ge, tubeS0_eq_height_of_ge_three_quarters ht_ge, hfst_sc, hsnd_sc]
  change euc2ProdToEuc4 (epsGA3 • (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
    (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  unfold sSmallMapA3 dScMapA3 radMapA3
  rw [hrho_val]
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4]
  apply congrArg euc2ProdToEuc4; apply Prod.ext <;> dsimp only
  · rw [smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    have hu_ne : ‖(euc4ToEuc2Prod z).1‖ ≠ 0 := hu_pos.ne'
    field_simp [epsGA3_pos.ne', hu_ne, rInA3_pos.ne']; ring
  · ext i; fin_cases i
    · change ((1 / 2 : ℝ) / tubeHeight) * (tubeHeight + wScaleA3 * (euc4ToEuc2Prod z).2 0 * -1) =
        (1 / 2 : ℝ) + epsGA3 * (rBA3⁻¹ * (rBA3 * -((euc4ToEuc2Prod z).2 0)))
      rw [mul_add, mul_neg_one, div_mul_cancel₀ (1 / 2 : ℝ) tubeHeight_pos.ne', mul_neg, ← mul_assoc,
        half_div_height_wScaleA3, inv_mul_cancel_left₀ rBA3_pos.ne']; ring
    · change ((1 / 2 : ℝ) / tubeHeight) * wScaleA3 * (euc4ToEuc2Prod z).2 1 =
        0 + epsGA3 * (rBA3⁻¹ * (rBA3 * (euc4ToEuc2Prod z).2 1))
      rw [half_div_height_wScaleA3, inv_mul_cancel_left₀ rBA3_pos.ne', zero_add]

private def fUnitA3 (z : Euc4) : Euc4 :=
  if (7 / 8 : ℝ) * epsGA3 < ‖euc4FstCLM z‖ then fThinA3 z
  else if (1 / 2 : ℝ) * epsGA3 < ‖euc4FstCLM z‖ then fTubeA3 z
  else sSmallMapA3 (dScMapA3 (fColA3 (radMapA3 z)))

private def uUnitDomA3 : Set Euc4 :=
  {z : Euc4 | (1 / 16 : ℝ) * epsGA3 < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 2 ∧ ‖euc4SndCLM z‖ < 5 / 4}

private lemma isOpen_uUnitDomA3 : IsOpen uUnitDomA3 :=
  (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))

private lemma fUnitA3_zone1 {z : Euc4} (h : (7 / 8 : ℝ) * epsGA3 < ‖euc4FstCLM z‖) :
    fUnitA3 z = fThinA3 z := ite_eq_left_iff.mpr fun hc => (hc h).elim

private lemma fUnitA3_zone2 {z : Euc4} (h1 : (1 / 2 : ℝ) * epsGA3 < ‖euc4FstCLM z‖)
    (h2 : ‖euc4FstCLM z‖ < epsGA3) : fUnitA3 z = fTubeA3 z := by
  unfold fUnitA3; split_ifs with hgt
  · rw [fTubeA3_outer_overlap hgt.le h2.le]
    unfold fThinA3; rw [thetaFunA3_eq_eps (by linarith [epsGA3_le8])]
  · rfl

private lemma fUnitA3_zone3 {z : Euc4} (h1 : (1 / 16 : ℝ) * epsGA3 < ‖euc4FstCLM z‖)
    (h2 : ‖euc4FstCLM z‖ < (5 / 8 : ℝ) * epsGA3) :
    fUnitA3 z = sSmallMapA3 (dScMapA3 (fColA3 (radMapA3 z))) := by
  unfold fUnitA3; split_ifs with hgt1 hgt2
  · linarith [epsGA3_pos]
  · exact fTubeA3_inner_overlap hgt2.le h2.le
  · rfl

private lemma fUnitA3_cd : ContDiffOn ℝ ∞ fUnitA3 uUnitDomA3 := fun z hz => by
  by_cases h1 : (7 / 8 : ℝ) * epsGA3 < ‖euc4FstCLM z‖
  · have hev : fUnitA3 =ᶠ[𝓝 z] fThinA3 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds h1)
        fun x hx => fUnitA3_zone1 hx
    exact ((fThinA3_cd.contDiffAt ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds
      (show (0 : ℝ) < ‖euc4FstCLM z‖ by linarith [epsGA3_pos]))).congr_of_eventuallyEq hev).contDiffWithinAt
  · by_cases h2 : (1 / 2 : ℝ) * epsGA3 < ‖euc4FstCLM z‖
    · have hlt : ‖euc4FstCLM z‖ < epsGA3 := by linarith [not_lt.mp h1, epsGA3_pos]
      have hU : IsOpen {x : Euc4 | (1 / 2 : ℝ) * epsGA3 < ‖euc4FstCLM x‖ ∧ ‖euc4FstCLM x‖ < epsGA3} :=
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
          (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
      have hev : fUnitA3 =ᶠ[𝓝 z] fTubeA3 :=
        Filter.eventually_of_mem (hU.mem_nhds ⟨h2, hlt⟩) fun x hx => fUnitA3_zone2 hx.1 hx.2
      have hne : (euc4ToEuc2Prod (scaleUInvCLMA3 z)).1 ≠ 0 := by
        rw [scaleUInvCLMA3_fst]
        exact smul_ne_zero (inv_ne_zero epsGA3_pos.ne') (norm_pos_iff.mp (by linarith [epsGA3_pos]))
      have hcd : ContDiffAt ℝ ∞ fTubeA3 z :=
        phiTubeCLMA3.contDiff.contDiffAt.comp z
          (((tubeNeck4D_contDiffOn 1 (1 / 2) wScaleA3).contDiffAt
            ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hne)).comp z scaleUInvCLMA3.contDiff.contDiffAt)
      exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hlt : ‖euc4FstCLM z‖ < (5 / 8 : ℝ) * epsGA3 := by linarith [not_lt.mp h2, epsGA3_pos]
      have hU : IsOpen {x : Euc4 | (1 / 16 : ℝ) * epsGA3 < ‖euc4FstCLM x‖ ∧ ‖euc4FstCLM x‖ < (5 / 8 : ℝ) * epsGA3} :=
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
          (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
      have hev : fUnitA3 =ᶠ[𝓝 z] (sSmallMapA3 ∘ dScMapA3 ∘ fColA3 ∘ radMapA3) :=
        Filter.eventually_of_mem (hU.mem_nhds ⟨hz.1, hlt⟩) fun x hx => fUnitA3_zone3 hx.1 hx.2
      have hrm_mem : radMapA3 z ∈ uColDomA3 := by
        have hr := rhoFunA3_range ((lt_div_iff₀ epsGA3_pos).mpr hz.1) ((div_lt_iff₀ epsGA3_pos).mpr hlt)
        refine ⟨by rw [radMapA3_norm hz.1 hlt]; exact hr.1,
          by rw [radMapA3_norm hz.1 hlt]; exact hr.2,
          by simpa [radMapA3, euc4SndCLM] using hz.2.2⟩
      have hcd : ContDiffAt ℝ ∞ (sSmallMapA3 ∘ dScMapA3 ∘ fColA3 ∘ radMapA3) z :=
        sSmallMapA3_cd.contDiffAt.comp z (dScMapA3_cd.contDiffAt.comp z
          ((fColA3_cd.contDiffAt (isOpen_uColDomA3.mem_nhds hrm_mem)).comp z
            (radMapA3_cd.contDiffAt ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds
              (show (0 : ℝ) < ‖euc4FstCLM z‖ by linarith [hz.1, epsGA3_pos])))))
      exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma fUnitA3_bij {z : Euc4} (hz : z ∈ uUnitDomA3) : Bijective (fderiv ℝ fUnitA3 z) := by
  by_cases h1 : (7 / 8 : ℝ) * epsGA3 < ‖euc4FstCLM z‖
  · have hev : fUnitA3 =ᶠ[𝓝 z] fThinA3 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds h1)
        fun x hx => fUnitA3_zone1 hx
    rw [hev.fderiv_eq]
    exact bijective_fderiv_of_local_leftInverse_A3
      ((fThinA3_cd.contDiffAt ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds
        (show (0 : ℝ) < ‖euc4FstCLM z‖ by linarith [epsGA3_pos]))).differentiableAt (by simp))
      ((fThinInvA3_cd.contDiffAt ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds
        (by simpa [fThinA3, euc4FstCLM] using show (0 : ℝ) < ‖euc4FstCLM z‖ by linarith [epsGA3_pos]))).differentiableAt (by simp))
      (Filter.Eventually.of_forall fThinA3_left)
  · by_cases h2 : (1 / 2 : ℝ) * epsGA3 < ‖euc4FstCLM z‖
    · have hlt : ‖euc4FstCLM z‖ < epsGA3 := by linarith [not_lt.mp h1, epsGA3_pos]
      have hU : IsOpen {x : Euc4 | (1 / 2 : ℝ) * epsGA3 < ‖euc4FstCLM x‖ ∧ ‖euc4FstCLM x‖ < epsGA3} :=
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
          (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
      have hev : fUnitA3 =ᶠ[𝓝 z] fTubeA3 :=
        Filter.eventually_of_mem (hU.mem_nhds ⟨h2, hlt⟩) fun x hx => fUnitA3_zone2 hx.1 hx.2
      rw [hev.fderiv_eq, fTubeA3_eq_halfV]
      have hhs_fst := halfScaleCLMA3_fst z
      have hhs_snd := halfScaleCLMA3_snd z
      have hhs_r1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod (halfScaleCLMA3 z)).1‖ := by
        rw [hhs_fst, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr epsGA3_pos), inv_mul_eq_div, le_div_iff₀ epsGA3_pos]
        linarith
      have hhs_r2 : ‖(euc4ToEuc2Prod (halfScaleCLMA3 z)).1‖ ≤ 1 := by
        rw [hhs_fst, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr epsGA3_pos), inv_mul_eq_div, div_le_one epsGA3_pos]
        linarith
      have hhs_v : ‖(euc4ToEuc2Prod (halfScaleCLMA3 z)).2‖ ≤ 1 := by
        rw [hhs_snd, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [hz.2.2]
      have hne : (euc4ToEuc2Prod (halfScaleCLMA3 z)).1 ≠ 0 := norm_pos_iff.mp (by linarith)
      have htn_diff : DifferentiableAt ℝ (tubeNeck4D 1 (1 / 2) (2 * wScaleA3)) (halfScaleCLMA3 z) :=
        ((tubeNeck4D_contDiffOn 1 (1 / 2) (2 * wScaleA3)).contDiffAt
          ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hne)).differentiableAt (by simp)
      rw [fderiv_comp z phiTubeCLMA3.differentiableAt (htn_diff.comp z halfScaleCLMA3.differentiableAt),
        fderiv_comp z htn_diff halfScaleCLMA3.differentiableAt, phiTubeCLMA3.fderiv, halfScaleCLMA3.fderiv]
      exact phiTubeCLMA3_bij.comp ((tubeNeck4D_bijective_fderiv zero_lt_one (by norm_num)
        (by linarith [wScaleA3_pos]) wScaleA3_two_le hhs_r1 hhs_r2 hhs_v).comp halfScaleCLMA3_bij)
    · have hlt : ‖euc4FstCLM z‖ < (5 / 8 : ℝ) * epsGA3 := by linarith [not_lt.mp h2, epsGA3_pos]
      have hU : IsOpen {x : Euc4 | (1 / 16 : ℝ) * epsGA3 < ‖euc4FstCLM x‖ ∧ ‖euc4FstCLM x‖ < (5 / 8 : ℝ) * epsGA3} :=
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
          (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
      have hev : fUnitA3 =ᶠ[𝓝 z] (sSmallMapA3 ∘ dScMapA3 ∘ fColA3 ∘ radMapA3) :=
        Filter.eventually_of_mem (hU.mem_nhds ⟨hz.1, hlt⟩) fun x hx => fUnitA3_zone3 hx.1 hx.2
      have hrm_mem : radMapA3 z ∈ uColDomA3 := by
        have hr := rhoFunA3_range ((lt_div_iff₀ epsGA3_pos).mpr hz.1) ((div_lt_iff₀ epsGA3_pos).mpr hlt)
        refine ⟨by rw [radMapA3_norm hz.1 hlt]; exact hr.1,
          by rw [radMapA3_norm hz.1 hlt]; exact hr.2,
          by simpa [radMapA3, euc4SndCLM] using hz.2.2⟩
      have h1 : DifferentiableAt ℝ radMapA3 z :=
        (radMapA3_cd.contDiffAt ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds
          (show (0 : ℝ) < ‖euc4FstCLM z‖ by linarith [hz.1, epsGA3_pos]))).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ fColA3 (radMapA3 z) :=
        (fColA3_cd.contDiffAt (isOpen_uColDomA3.mem_nhds hrm_mem)).differentiableAt (by simp)
      have h3 : DifferentiableAt ℝ dScMapA3 (fColA3 (radMapA3 z)) := dScMapA3_cd.differentiable (by simp) _
      have h4 : DifferentiableAt ℝ sSmallMapA3 (dScMapA3 (fColA3 (radMapA3 z))) := sSmallMapA3_cd.differentiable (by simp) _
      have hdSc_bij := bijective_fderiv_of_local_leftInverse_A3 h3 (dScInvA3_cd.differentiable (by simp) _)
        (Filter.Eventually.of_forall dScA3_left)
      have hsSmall_bij := bijective_fderiv_of_local_leftInverse_A3 h4 (sSmallInvA3_cd.differentiable (by simp) _)
        (Filter.Eventually.of_forall sSmallA3_left)
      rw [hev.fderiv_eq, fderiv_comp z h4 (h3.comp z (h2.comp z h1)),
        fderiv_comp z h3 (h2.comp z h1), fderiv_comp z h2 h1]
      exact hsSmall_bij.comp (hdSc_bij.comp ((fColA3_bij hrm_mem).comp (radMapA3_bij hz.1 hlt)))

private lemma zone3A3_bounds {z : Euc4} (hlo : (1 / 8 : ℝ) * epsGA3 ≤ ‖euc4FstCLM z‖)
    (hhi : ‖euc4FstCLM z‖ < (1 / 2 : ℝ) * epsGA3) (hv : ‖euc4SndCLM z‖ ≤ 1) :
    epsGA3 < ‖(euc4ToEuc2Prod (fUnitA3 z)).1‖ ∧
    ‖(euc4ToEuc2Prod (fUnitA3 z)).1‖ < 1 / 4 ∧
    1 / 4 < (euc4ToEuc2Prod (fUnitA3 z)).2 0 ∧
    ‖(euc4ToEuc2Prod (fUnitA3 z)).2‖ < 3 / 4 := by
  have hrm1 : (1 / 16 : ℝ) * epsGA3 < ‖euc4FstCLM z‖ := by linarith [epsGA3_pos]
  have hrm2 : ‖euc4FstCLM z‖ < (5 / 8 : ℝ) * epsGA3 := by linarith [epsGA3_pos]
  rw [fUnitA3_zone3 hrm1 hrm2]
  have hrad_lo : rInA3 < ‖euc4FstCLM (radMapA3 z)‖ := by
    rw [radMapA3_norm hrm1 hrm2, ← rhoFunA3_half]; exact rhoFunA3_strictAnti ((div_lt_iff₀ epsGA3_pos).mpr hhi)
  have hrad_hi : ‖euc4FstCLM (radMapA3 z)‖ ≤ 1 / 4 := by
    rw [radMapA3_norm hrm1 hrm2, ← rhoFunA3_eighth]; exact rhoFunA3_strictAnti.antitone ((le_div_iff₀ epsGA3_pos).mpr hlo)
  have hrad_v : ‖euc4SndCLM (radMapA3 z)‖ ≤ 1 := by simpa [radMapA3, euc4SndCLM] using hv
  have hcol_gt := fColA3_fst_gt_rin hrad_lo hrad_hi hrad_v
  obtain ⟨hb1, hb2, hb3⟩ := sSmall_dSc_bounds (fColA3_norm_le25 hrad_hi hrad_v)
  refine ⟨?_, hb1, hb2, hb3⟩
  unfold sSmallMapA3 dScMapA3; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4FstCLM_euc2ProdToEuc4]
  change epsGA3 < ‖epsGA3 • (rInA3⁻¹ • (euc4ToEuc2Prod (fColA3 (radMapA3 z))).1)‖
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos epsGA3_pos, abs_of_pos (inv_pos.mpr rInA3_pos)]
  have h1 : 1 < rInA3⁻¹ * ‖(euc4ToEuc2Prod (fColA3 (radMapA3 z))).1‖ := by
    rw [inv_mul_eq_div, one_lt_div rInA3_pos]; exact hcol_gt
  nlinarith [epsGA3_pos]

private lemma zone2A3_bounds {z : Euc4} (hlo : (1 / 2 : ℝ) * epsGA3 ≤ ‖euc4FstCLM z‖)
    (hhi : ‖euc4FstCLM z‖ < epsGA3) (hv : ‖euc4SndCLM z‖ ≤ 1) :
    ‖(euc4ToEuc2Prod (fUnitA3 z)).1‖ ≤ epsGA3 ∧
    ((1 / 2 : ℝ) * epsGA3 < ‖euc4FstCLM z‖ → ‖(euc4ToEuc2Prod (fUnitA3 z)).1‖ < epsGA3) ∧
    (‖euc4FstCLM z‖ = (1 / 2 : ℝ) * epsGA3 → 1 / 4 < (euc4ToEuc2Prod (fUnitA3 z)).2 0) ∧
    ‖(euc4ToEuc2Prod (fUnitA3 z)).2‖ < 3 / 4 ∧
    -(1 : ℝ) ≤ (euc4ToEuc2Prod (sSmallInvA3 (fUnitA3 z))).2 1 ∧
    ‖(euc4ToEuc2Prod (sSmallInvA3 (fUnitA3 z))).1‖ ≤ 1 := by
  have hfEq : fUnitA3 z = fTubeA3 z := by
    rcases lt_or_eq_of_le hlo with hgt | heq
    · exact fUnitA3_zone2 hgt hhi
    · rw [fUnitA3_zone3 (by linarith [epsGA3_pos]) (by linarith [epsGA3_pos])]
      exact (fTubeA3_inner_overlap hlo (by linarith [epsGA3_pos])).symm
  rw [hfEq]
  have hfst_sc := scaleUInvCLMA3_fst z
  have hsnd_sc := scaleUInvCLMA3_snd z
  have hsc1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod (scaleUInvCLMA3 z)).1‖ := by
    rw [hfst_sc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr epsGA3_pos), inv_mul_eq_div, le_div_iff₀ epsGA3_pos]; exact hlo
  have hsc2 : ‖(euc4ToEuc2Prod (scaleUInvCLMA3 z)).1‖ < 1 := by
    rw [hfst_sc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr epsGA3_pos), inv_mul_eq_div, div_lt_one epsGA3_pos]; exact hhi
  have hscv : ‖(euc4ToEuc2Prod (scaleUInvCLMA3 z)).2‖ ≤ 1 := by rw [hsnd_sc]; exact hv
  obtain ⟨hrad_le, hrad_lt⟩ := tubeNeck4D_rad_le_one (L := 1 / 2) wScaleA3_pos wScaleA3_le hsc1 hsc2.le hscv
  have ht0 : 0 ≤ 2 * (1 - ‖(euc4ToEuc2Prod (scaleUInvCLMA3 z)).1‖) := by linarith
  have ht1 : 2 * (1 - ‖(euc4ToEuc2Prod (scaleUInvCLMA3 z)).1‖) ≤ 1 := by linarith
  have hS0 := tubeS0_bounds ht0 ht1
  have hv0 : |euc4SndCLM z 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) (0 : Fin 2)).trans hv
  have hv1 : |euc4SndCLM z 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) (1 : Fin 2)).trans hv
  have hpt_fst (w : Euc4) : (euc4ToEuc2Prod (phiTubeCLMA3 w)).1 = epsGA3 • (euc4ToEuc2Prod w).1 := phiTubeCLMA3_fst w
  have hpt_snd (w : Euc4) : (euc4ToEuc2Prod (phiTubeCLMA3 w)).2 = (euc4ToEuc2Prod w).2 := phiTubeCLMA3_snd w
  have hs0_bound : |(euc4ToEuc2Prod (fTubeA3 z)).2 0| ≤ 5 / 8 := by
    unfold fTubeA3; rw [hpt_snd]
    unfold tubeNeck4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change |((1 / 2 : ℝ) / tubeHeight) * (tubeS0 (2 * (1 - ‖(euc4ToEuc2Prod (scaleUInvCLMA3 z)).1‖)) +
      wScaleA3 * (euc4ToEuc2Prod (scaleUInvCLMA3 z)).2 0 * Real.cos (tubeAngle _))| ≤ 5 / 8
    rw [hsnd_sc, mul_add]
    have hA : |((1 / 2 : ℝ) / tubeHeight) * tubeS0 (2 * (1 - ‖(euc4ToEuc2Prod (scaleUInvCLMA3 z)).1‖))| ≤ 1 / 2 := by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg (by norm_num) tubeHeight_pos.le) hS0.1)]
      calc ((1 / 2 : ℝ) / tubeHeight) * tubeS0 (2 * (1 - ‖(euc4ToEuc2Prod (scaleUInvCLMA3 z)).1‖))
          ≤ ((1 / 2 : ℝ) / tubeHeight) * tubeHeight :=
            mul_le_mul_of_nonneg_left hS0.2 (div_nonneg (by norm_num) tubeHeight_pos.le)
        _ = 1 / 2 := div_mul_cancel₀ _ tubeHeight_pos.ne'
    have hB : |((1 / 2 : ℝ) / tubeHeight) * (wScaleA3 * euc4SndCLM z 0 *
        Real.cos (tubeAngle (2 * (1 - ‖(euc4ToEuc2Prod (scaleUInvCLMA3 z)).1‖))))| ≤ 1 / 8 := by
      rw [← mul_assoc, ← mul_assoc, half_div_height_wScaleA3, abs_mul, abs_mul, abs_of_pos epsGA3_pos]
      exact (mul_le_of_le_one_right (mul_nonneg epsGA3_pos.le (abs_nonneg _))
        (Real.abs_cos_le_one (tubeAngle (2 * (1 - ‖(euc4ToEuc2Prod (scaleUInvCLMA3 z)).1‖))))).trans
        (by nlinarith [epsGA3_le8])
    exact (abs_add_le _ _).trans (by linarith)
  have hs1_eq : (euc4ToEuc2Prod (fTubeA3 z)).2 1 = epsGA3 * euc4SndCLM z 1 := by
    unfold fTubeA3; rw [hpt_snd]
    unfold tubeNeck4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change ((1 / 2 : ℝ) / tubeHeight) * wScaleA3 * (euc4ToEuc2Prod (scaleUInvCLMA3 z)).2 1 = epsGA3 * euc4SndCLM z 1
    rw [hsnd_sc, half_div_height_wScaleA3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fTubeA3; rw [hpt_fst, norm_smul, Real.norm_eq_abs, abs_of_pos epsGA3_pos]
    exact mul_le_of_le_one_right epsGA3_pos.le hrad_le
  · intro hgt
    have hsc1' : 1 / 2 < ‖(euc4ToEuc2Prod (scaleUInvCLMA3 z)).1‖ := by
      rw [hfst_sc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr epsGA3_pos), inv_mul_eq_div, lt_div_iff₀ epsGA3_pos]; exact hgt
    unfold fTubeA3; rw [hpt_fst, norm_smul, Real.norm_eq_abs, abs_of_pos epsGA3_pos]
    nlinarith [hrad_lt hsc1' hsc2, epsGA3_pos]
  · intro heq
    have hsc_half : ‖(euc4ToEuc2Prod (scaleUInvCLMA3 z)).1‖ = 1 / 2 := by
      rw [hfst_sc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr epsGA3_pos), heq]; field_simp [epsGA3_pos.ne']
    unfold fTubeA3; rw [hpt_snd, tubeNeck4D_inner_seam 1 (1 / 2) wScaleA3 hsc_half, euc4ToEuc2Prod_euc2ProdToEuc4]
    change 1 / 4 < (1 / 2 : ℝ) - ((1 / 2 : ℝ) / tubeHeight) * wScaleA3 * (euc4ToEuc2Prod (scaleUInvCLMA3 z)).2 0
    rw [hsnd_sc, half_div_height_wScaleA3]; nlinarith [(abs_le.mp hv0).2, epsGA3_le8, epsGA3_pos]
  · have hs1_le : |(euc4ToEuc2Prod (fTubeA3 z)).2 1| ≤ 1 / 8 := by
      rw [hs1_eq, abs_mul, abs_of_pos epsGA3_pos]; nlinarith [epsGA3_le8]
    have hsq : ‖(euc4ToEuc2Prod (fTubeA3 z)).2‖ ^ 2 ≤ (5 / 8 : ℝ) ^ 2 + (1 / 8 : ℝ) ^ 2 := by
      rw [euc2_norm_sq_expand]
      have h1 : (euc4ToEuc2Prod (fTubeA3 z)).2 0 ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((euc4ToEuc2Prod (fTubeA3 z)).2 0)]
      have h2 : (euc4ToEuc2Prod (fTubeA3 z)).2 1 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((euc4ToEuc2Prod (fTubeA3 z)).2 1)]
      linarith
    nlinarith [norm_nonneg (euc4ToEuc2Prod (fTubeA3 z)).2]
  · unfold sSmallInvA3; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change -(1 : ℝ) ≤ epsGA3⁻¹ * ((euc4ToEuc2Prod (fTubeA3 z)).2 1 - 0)
    rw [sub_zero, hs1_eq, inv_mul_cancel_left₀ epsGA3_pos.ne']; exact (abs_le.mp hv1).1
  · unfold sSmallInvA3 fTubeA3; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change ‖epsGA3⁻¹ • (euc4ToEuc2Prod (phiTubeCLMA3 (tubeNeck4D 1 (1 / 2) wScaleA3 (scaleUInvCLMA3 z)))).1‖ ≤ 1
    rw [hpt_fst, smul_smul, inv_mul_cancel₀ epsGA3_pos.ne', one_smul]; exact hrad_le

private def pBaseUnitA3 : Set StandardHandle :=
  {p : StandardHandle | ∀ _ : Fin 1, (1 / 8 : ℝ) * epsGA3 ≤ ‖(p.1 : Euc2) - 0‖}

private lemma fUnitA3_inj : InjOn fUnitA3 (handleToEuc4 '' pBaseUnitA3) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
  have hp_lo : (1 / 8 : ℝ) * epsGA3 ≤ ‖euc4FstCLM (handleToEuc4 p)‖ := by simpa [pBaseUnitA3, handleToEuc4, euc4FstCLM] using hp 0
  have hq_lo : (1 / 8 : ℝ) * epsGA3 ≤ ‖euc4FstCLM (handleToEuc4 q)‖ := by simpa [pBaseUnitA3, handleToEuc4, euc4FstCLM] using hq 0
  have hp_v : ‖euc4SndCLM (handleToEuc4 p)‖ ≤ 1 := by simpa [handleToEuc4, euc4SndCLM] using mem_closedBall_zero_iff.mp p.2.2
  have hq_v : ‖euc4SndCLM (handleToEuc4 q)‖ ≤ 1 := by simpa [handleToEuc4, euc4SndCLM] using mem_closedBall_zero_iff.mp q.2.2
  have hZ1_disj : ∀ {x : Euc4}, epsGA3 ≤ ‖euc4FstCLM x‖ → ‖euc4SndCLM x‖ ≤ 1 →
      ‖(euc4ToEuc2Prod (fUnitA3 x)).1‖ < 1 / 4 → (euc4ToEuc2Prod (fUnitA3 x)).2 0 ≤ 1 / 8 := fun {x} hx1 hxv hlt => by
    rw [fUnitA3_zone1 (by linarith [epsGA3_pos])] at hlt ⊢
    have hx_half : ‖euc4FstCLM x‖ ≤ 1 / 2 := by
      simpa [fThinA3, euc4FstCLM] using hlt.le.trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    unfold fThinA3; rw [thetaFunA3_eq_eps hx_half, euc4ToEuc2Prod_euc2ProdToEuc4]
    change epsGA3 * euc4SndCLM x 0 ≤ 1 / 8
    have h0 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM x) (0 : Fin 2)).trans hxv)).2
    nlinarith [epsGA3_le8, epsGA3_pos]
  by_cases hp1 : epsGA3 ≤ ‖euc4FstCLM (handleToEuc4 p)‖ <;> by_cases hq1 : epsGA3 ≤ ‖euc4FstCLM (handleToEuc4 q)‖
  · rw [fUnitA3_zone1 (by linarith [epsGA3_pos]), fUnitA3_zone1 (by linarith [epsGA3_pos])] at hpq
    exact (fThinA3_left _).symm.trans ((congrArg fThinInvA3 hpq).trans (fThinA3_left _))
  · exfalso
    by_cases hq2 : (1 / 2 : ℝ) * epsGA3 ≤ ‖euc4FstCLM (handleToEuc4 q)‖
    · obtain ⟨_, hq_lt, hq_eq, _, _, _⟩ := zone2A3_bounds hq2 (not_le.mp hq1) hq_v
      have hp_n : ‖(euc4ToEuc2Prod (fUnitA3 (handleToEuc4 p))).1‖ = ‖euc4FstCLM (handleToEuc4 p)‖ := by
        rw [fUnitA3_zone1 (by linarith [epsGA3_pos])]; simp [fThinA3, euc4FstCLM]
      rcases lt_or_eq_of_le hq2 with hgt | heq
      · linarith [hq_lt hgt, hp_n, hp1, congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hpq]
      · have h1 := hq_eq heq.symm
        have hlt4 : ‖(euc4ToEuc2Prod (fUnitA3 (handleToEuc4 p))).1‖ < 1 / 4 := by
          rw [hpq]; linarith [(zone2A3_bounds hq2 (not_le.mp hq1) hq_v).1, epsGA3_le8]
        have h2 := hZ1_disj hp1 hp_v hlt4; rw [hpq] at h2; linarith
    · obtain ⟨_, hq_lt4, hq_s0, _⟩ := zone3A3_bounds hq_lo (not_le.mp hq2) hq_v
      have h2 := hZ1_disj hp1 hp_v (hpq ▸ hq_lt4); rw [hpq] at h2; linarith
  · exfalso
    by_cases hp2 : (1 / 2 : ℝ) * epsGA3 ≤ ‖euc4FstCLM (handleToEuc4 p)‖
    · obtain ⟨_, hp_lt, hp_eq, _, _, _⟩ := zone2A3_bounds hp2 (not_le.mp hp1) hp_v
      have hq_n : ‖(euc4ToEuc2Prod (fUnitA3 (handleToEuc4 q))).1‖ = ‖euc4FstCLM (handleToEuc4 q)‖ := by
        rw [fUnitA3_zone1 (by linarith [epsGA3_pos])]; simp [fThinA3, euc4FstCLM]
      rcases lt_or_eq_of_le hp2 with hgt | heq
      · linarith [hp_lt hgt, hq_n, hq1, congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hpq]
      · have h1 := hp_eq heq.symm
        have hlt4 : ‖(euc4ToEuc2Prod (fUnitA3 (handleToEuc4 q))).1‖ < 1 / 4 := by
          rw [← hpq]; linarith [(zone2A3_bounds hp2 (not_le.mp hp1) hp_v).1, epsGA3_le8]
        have h2 := hZ1_disj hq1 hq_v hlt4; rw [← hpq] at h2; linarith
    · obtain ⟨_, hp_lt4, hp_s0, _⟩ := zone3A3_bounds hp_lo (not_le.mp hp2) hp_v
      have h2 := hZ1_disj hq1 hq_v (hpq.symm ▸ hp_lt4); rw [← hpq] at h2; linarith
  · by_cases hp2 : (1 / 2 : ℝ) * epsGA3 ≤ ‖euc4FstCLM (handleToEuc4 p)‖ <;>
      by_cases hq2 : (1 / 2 : ℝ) * epsGA3 ≤ ‖euc4FstCLM (handleToEuc4 q)‖
    · have hpEq : fUnitA3 (handleToEuc4 p) = fTubeA3 (handleToEuc4 p) := by
        rcases lt_or_eq_of_le hp2 with hgt | heq
        · exact fUnitA3_zone2 hgt (not_le.mp hp1)
        · rw [fUnitA3_zone3 (by linarith [epsGA3_pos]) (by linarith [epsGA3_pos])]
          exact (fTubeA3_inner_overlap hp2 (by linarith [epsGA3_pos])).symm
      have hqEq : fUnitA3 (handleToEuc4 q) = fTubeA3 (handleToEuc4 q) := by
        rcases lt_or_eq_of_le hq2 with hgt | heq
        · exact fUnitA3_zone2 hgt (not_le.mp hq1)
        · rw [fUnitA3_zone3 (by linarith [epsGA3_pos]) (by linarith [epsGA3_pos])]
          exact (fTubeA3_inner_overlap hq2 (by linarith [epsGA3_pos])).symm
      rw [hpEq, hqEq] at hpq
      have hsc_mem (x : Euc4) (h1 : (1 / 2 : ℝ) * epsGA3 ≤ ‖euc4FstCLM x‖) (h2 : ‖euc4FstCLM x‖ < epsGA3)
          (hv : ‖euc4SndCLM x‖ ≤ 1) :
          1 / 2 ≤ ‖(euc4ToEuc2Prod (scaleUInvCLMA3 x)).1‖ ∧ ‖(euc4ToEuc2Prod (scaleUInvCLMA3 x)).1‖ ≤ 1 ∧
          ‖(euc4ToEuc2Prod (scaleUInvCLMA3 x)).2‖ ≤ 1 := by
        have hf := scaleUInvCLMA3_fst x
        have hs := scaleUInvCLMA3_snd x
        rw [hf, hs, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr epsGA3_pos), inv_mul_eq_div]
        exact ⟨(le_div_iff₀ epsGA3_pos).mpr h1, (div_le_one epsGA3_pos).mpr h2.le, hv⟩
      have htn := tubeNeck4D_injOn zero_lt_one (by norm_num) wScaleA3_pos wScaleA3_le
        (hsc_mem _ hp2 (not_le.mp hp1) hp_v) (hsc_mem _ hq2 (not_le.mp hq1) hq_v) (phiTubeCLMA3_bij.1 hpq)
      exact phiTubeCLMA3_bij.1 (by
        have h1 := congrArg phiTubeCLMA3 htn
        have hcomp (x : Euc4) : phiTubeCLMA3 (scaleUInvCLMA3 x) = x := by
          ext i; fin_cases i
          · change epsGA3 * (epsGA3⁻¹ * x 0) = x 0; exact mul_inv_cancel_left₀ epsGA3_pos.ne' _
          · change epsGA3 * (epsGA3⁻¹ * x 1) = x 1; exact mul_inv_cancel_left₀ epsGA3_pos.ne' _
          · rfl
          · rfl
        rw [hcomp, hcomp] at h1; exact congrArg phiTubeCLMA3 h1)
    · exfalso
      have hp_le := (zone2A3_bounds hp2 (not_le.mp hp1) hp_v).1
      have hq_gt := (zone3A3_bounds hq_lo (not_le.mp hq2) hq_v).1
      rw [hpq] at hp_le; linarith
    · exfalso
      have hq_le := (zone2A3_bounds hq2 (not_le.mp hq1) hq_v).1
      have hp_gt := (zone3A3_bounds hp_lo (not_le.mp hp2) hp_v).1
      rw [hpq] at hp_gt; linarith
    · rw [fUnitA3_zone3 (by linarith [epsGA3_pos]) (by linarith [epsGA3_pos]),
        fUnitA3_zone3 (by linarith [epsGA3_pos]) (by linarith [epsGA3_pos])] at hpq
      have hfc := dScDiffeoA3.injective (sSmallDiffeoA3.injective hpq)
      have hrm_mem (x : Euc4) (h1 : (1 / 8 : ℝ) * epsGA3 ≤ ‖euc4FstCLM x‖) (h2 : ‖euc4FstCLM x‖ < (1 / 2 : ℝ) * epsGA3)
          (hv : ‖euc4SndCLM x‖ ≤ 1) :
          0 < ‖euc4FstCLM (radMapA3 x)‖ ∧ ‖euc4FstCLM (radMapA3 x)‖ ≤ 1 / 4 ∧ ‖euc4SndCLM (radMapA3 x)‖ ≤ 1 := by
        rw [radMapA3_norm (by linarith [epsGA3_pos]) (by linarith [epsGA3_pos])]
        refine ⟨(rhoFunA3_range ((lt_div_iff₀ epsGA3_pos).mpr (by linarith [epsGA3_pos]))
            ((div_lt_iff₀ epsGA3_pos).mpr (by linarith [epsGA3_pos]))).1,
          by rw [← rhoFunA3_eighth]; exact rhoFunA3_strictAnti.antitone ((le_div_iff₀ epsGA3_pos).mpr h1),
          by simpa [radMapA3, euc4SndCLM] using hv⟩
      exact radMapA3_inj ⟨by linarith [epsGA3_pos], by linarith [epsGA3_pos]⟩
        ⟨by linarith [epsGA3_pos], by linarith [epsGA3_pos]⟩
        (fColA3_inj (hrm_mem _ hp_lo (not_le.mp hp2) hp_v) (hrm_mem _ hq_lo (not_le.mp hq2) hq_v) hfc)

/-! ### Section 6: Torus gluing and main theorem `exists_unitHandle_height1_modelGrope_A3` -/

private def torusMapUnitA3 : Euc4 → Euc4 := phiAffDiffeoA3 ∘ invPhiRad4D

private lemma torusMapUnitA3_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusMapUnitA3 torusThickOpenDom :=
  phiAffDiffeoA3.contMDiff_fwd.comp_contMDiffOn contDiffOn_invPhiRad4D.contMDiffOn

private lemma torusMapUnitA3_bij (x : Euc4) (hx : x ∈ torusThickOpenDom) :
    Bijective (fderiv ℝ (chartAt Euc4 (torusMapUnitA3 x) ∘ torusMapUnitA3) x) := by
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_comp]
  rw [show torusMapUnitA3 = phiAffDiffeoA3 ∘ invPhiRad4D from rfl,
    fderiv_comp x ((contMDiff_iff_contDiff.mp phiAffDiffeoA3.contMDiff_fwd).differentiable (by simp) _)
      ((contDiffOn_invPhiRad4D.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hx)).differentiableAt (by simp))]
  exact (phiAffDiffeoA3_bijective_fderiv _).comp (invPhiRad4D_bijective_fderiv hx)

private lemma modelPuncturedTorus4D_sub_openDom : modelPuncturedTorus4D ⊆ torusThickOpenDom := fun _ hz => by
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
  have hv := mem_closedBall_zero_iff.mp v.2
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans hv)
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans hv)
  have hpos0 : 0 < 1 + (1 / 4 : ℝ) * v.1 0 := by linarith
  have hpos1 : 0 < 1 + (1 / 4 : ℝ) * v.1 1 := by linarith
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ.1 φ.1 v.1)).1‖ = 1 + (1 / 4 : ℝ) * v.1 0 := by
    rw [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hpos0,
      mem_sphere_zero_iff_norm.mp θ.2, mul_one]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ.1 φ.1 v.1)).2‖ = 1 + (1 / 4 : ℝ) * v.1 1 := by
    rw [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hpos1,
      mem_sphere_zero_iff_norm.mp φ.2, mul_one]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma torusMapUnitA3_inj : InjOn torusMapUnitA3 modelPuncturedTorus4D := fun x hx y hy hxy => by
  have h2 := congrArg invPhiRad4D (phiAffDiffeoA3.injective hxy)
  rwa [invPhiRad4D_invol (modelPuncturedTorus4D_sub_openDom hx),
    invPhiRad4D_invol (modelPuncturedTorus4D_sub_openDom hy)] at h2

private lemma torusMapUnitA3_image_eq :
    torusMapUnitA3 '' modelPuncturedTorus4D = phiAffDiffeoA3 '' modelPuncturedTorus4D := by
  change (phiAffDiffeoA3 ∘ invPhiRad4D) '' modelPuncturedTorus4D = _
  rw [Set.image_comp, invPhiRad4D_image_modelPuncturedTorus4D]

private lemma lAff_halfspace_of_sum {z : Euc4}
    (hsum : ((euc4ToEuc2Prod z).1 0 - 1) + ((euc4ToEuc2Prod z).2 0 - 1) < -(1 / 2 : ℝ)) :
    (euc4ToEuc2Prod (lAffMapA3 z)).2 1 < -2 := by
  change 4 * ((euc4ToEuc2Prod z).1 0 - 1) + 4 * ((euc4ToEuc2Prod z).2 0 - 1) < -2; linarith

private lemma torus_halfspace_A3 {z : Euc4} (hz : z ∈ modelPuncturedTorus4D)
    (h1 : ‖(euc4ToEuc2Prod (lAffMapA3 z)).1‖ ≤ 1 / 256) :
    (euc4ToEuc2Prod (lAffMapA3 z)).2 1 < -2 := by
  have hz1 : |(euc4ToEuc2Prod z).1 1| ≤ 1 / 256 := by
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (lAffMapA3 z)).1 (0 : Fin 2)).trans h1
    simpa [lAffMapA3, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  have hz2 : |(euc4ToEuc2Prod z).2 1| ≤ 1 / 256 := by
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (lAffMapA3 z)).1 (1 : Fin 2)).trans h1
    simpa [lAffMapA3, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  apply lAff_halfspace_of_sum
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθφ, -⟩, rfl⟩
  have hv := mem_closedBall_zero_iff.mp v.2
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans hv)
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans hv)
  have hθ1 : |θ.1 1| ≤ 1 / 192 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul] at hz1
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + (1 / 4 : ℝ) * v.1 0)] at hz1; nlinarith
  have hφ1 : |φ.1 1| ≤ 1 / 192 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul] at hz2
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + (1 / 4 : ℝ) * v.1 1)] at hz2; nlinarith
  have hθsq : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
    have := euc2_norm_sq_expand θ.1; rw [mem_sphere_zero_iff_norm.mp θ.2] at this; linarith
  have hφsq : φ.1 0 ^ 2 + φ.1 1 ^ 2 = 1 := by
    have := euc2_norm_sq_expand φ.1; rw [mem_sphere_zero_iff_norm.mp φ.2] at this; linarith
  have hθabs : (99 / 100 : ℝ) < |θ.1 0| := by
    have : θ.1 1 ^ 2 ≤ (1 / 192 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (θ.1 1)]
    rw [← sq_abs (θ.1 0)] at hθsq; nlinarith [abs_nonneg (θ.1 0)]
  have hφabs : (99 / 100 : ℝ) < |φ.1 0| := by
    have : φ.1 1 ^ 2 ≤ (1 / 192 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (φ.1 1)]
    rw [← sq_abs (φ.1 0)] at hφsq; nlinarith [abs_nonneg (φ.1 0)]
  have hnotBoth : ¬ (0 < θ.1 0 ∧ 0 < φ.1 0) := by
    rintro ⟨hθp, hφp⟩
    have hθ0 : (99 / 100 : ℝ) < θ.1 0 := by rwa [abs_of_pos hθp] at hθabs
    have hφ0 : (99 / 100 : ℝ) < φ.1 0 := by rwa [abs_of_pos hφp] at hφabs
    have h1 : ‖θ.1 - torusBaseE0‖ ^ 2 = 2 - 2 * θ.1 0 := by rw [euc2_norm_sq_expand]; simp [torusBaseE0]; linarith
    have h2 : ‖φ.1 - torusBaseE0‖ ^ 2 = 2 - 2 * φ.1 0 := by rw [euc2_norm_sq_expand]; simp [torusBaseE0]; linarith
    change 1 / 16 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 at hθφ; linarith
  have hθle1 : θ.1 0 ≤ 1 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le θ.1 (0 : Fin 2)).trans_eq (mem_sphere_zero_iff_norm.mp θ.2))).2
  have hφle1 : φ.1 0 ≤ 1 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le φ.1 (0 : Fin 2)).trans_eq (mem_sphere_zero_iff_norm.mp φ.2))).2
  simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
  by_cases hθp : 0 < θ.1 0
  · have hφneg : φ.1 0 < -(99 / 100 : ℝ) := by
      rw [abs_of_nonpos (not_lt.mp fun hφp => hnotBoth ⟨hθp, hφp⟩)] at hφabs; linarith
    nlinarith
  · have hθneg : θ.1 0 < -(99 / 100 : ℝ) := by rw [abs_of_nonpos (not_lt.mp hθp)] at hθabs; linarith
    nlinarith

private lemma phiAff_disj_Z12_of_halfspace {z : Euc4} (hz2 : ‖z‖ ≤ 2)
    (hhalf : ‖(euc4ToEuc2Prod (lAffMapA3 z)).1‖ ≤ 1 / 256 → (euc4ToEuc2Prod (lAffMapA3 z)).2 1 < -2)
    {p : StandardHandle} (hp : (1 / 2 : ℝ) * epsGA3 ≤ ‖(p.1 : Euc2)‖) :
    phiAffDiffeoA3 z ≠ fUnitA3 (handleToEuc4 p) := by
  intro heq
  obtain ⟨hza1, hza2, _⟩ := phiAffDiffeoA3_ball2_bounds hz2
  by_cases hp1 : epsGA3 ≤ ‖(p.1 : Euc2)‖
  · rw [fUnitA3_zone1 (by rw [euc4FstCLM_handleToEuc4]; linarith [epsGA3_pos])] at heq
    have hpf : ‖(p.1 : Euc2)‖ < 1 / 4 := by
      rw [heq] at hza1
      unfold fThinA3 at hza1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4FstCLM_handleToEuc4] at hza1
      exact hza1
    have hps : (euc4ToEuc2Prod (fThinA3 (handleToEuc4 p))).2 0 ≤ 1 / 8 := by
      unfold fThinA3
      rw [euc4FstCLM_handleToEuc4, euc4SndCLM_handleToEuc4,
        thetaFunA3_eq_eps (hpf.le.trans (by norm_num)), euc4ToEuc2Prod_euc2ProdToEuc4]
      change epsGA3 * (p.2 : Euc2) 0 ≤ 1 / 8
      have h0 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) (0 : Fin 2)).trans
        (mem_closedBall_zero_iff.mp p.2.2))).2
      nlinarith [epsGA3_le8, epsGA3_pos]
    rw [heq] at hza2; linarith
  · obtain ⟨_, _, _, _, hge_neg1, hle_1⟩ := zone2A3_bounds
      (by rw [euc4FstCLM_handleToEuc4]; exact hp)
      (by rw [euc4FstCLM_handleToEuc4]; exact not_le.mp hp1)
      (by rw [euc4SndCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
    rw [← heq, phiAffDiffeoA3_apply, sSmallA3_left] at hge_neg1 hle_1
    have hl1 : ‖(euc4ToEuc2Prod (lAffMapA3 z)).1‖ ≤ 1 / 256 := by
      unfold dScMapA3 at hle_1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr rInA3_pos),
        inv_mul_eq_div, div_le_one rInA3_pos] at hle_1
      exact hle_1.trans (by unfold rInA3; linarith [rBA3_le256])
    have hl2 := hhalf hl1
    unfold dScMapA3 at hge_neg1; rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hge_neg1
    change -(1 : ℝ) ≤ rBA3⁻¹ * (euc4ToEuc2Prod (lAffMapA3 z)).2 1 at hge_neg1
    have : rBA3⁻¹ * (euc4ToEuc2Prod (lAffMapA3 z)).2 1 < -2 * rBA3⁻¹ := by nlinarith [inv_pos.mpr rBA3_pos]
    have : (256 : ℝ) ≤ rBA3⁻¹ := by rw [le_inv_comm₀ (by norm_num) rBA3_pos]; linarith [rBA3_le256]
    linarith

private lemma seam_glue_unitA3 (_ : Fin 1) (p : attachingRegion) :
    fUnitA3 (handleToEuc4 (⟨(0 : Euc2) + ((1 / 8 : ℝ) * epsGA3) • (p.1.1 : Euc2), by
      rw [mem_closedBall_zero_iff, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [epsGA3_pos]),
        mem_sphere_zero_iff_norm.mp p.2, mul_one]; linarith [epsGA3_le8]⟩, p.1.2)) =
    torusMapUnitA3 (torusThickMap
      (genusOneSeamHomeomorphA3 ⟨p.1.1.1, p.2⟩).1.1.1
      (genusOneSeamHomeomorphA3 ⟨p.1.1.1, p.2⟩).1.2.1
      p.1.2.1) := by
  let u0 : Euc2 := ((1 / 8 : ℝ) * epsGA3) • (p.1.1 : Euc2)
  have hu0_norm : ‖u0‖ = (1 / 8 : ℝ) * epsGA3 := by
    dsimp only [u0]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [epsGA3_pos]),
      mem_sphere_zero_iff_norm.mp p.2, mul_one]
  let z0 : Euc4 := euc2ProdToEuc4 (u0, p.1.2.1)
  have hz0_eq : handleToEuc4 (⟨(0 : Euc2) + u0, by
      rw [mem_closedBall_zero_iff, zero_add, hu0_norm]; linarith [epsGA3_le8]⟩, p.1.2) = z0 := by
    simp [handleToEuc4, z0]
  rw [hz0_eq, fUnitA3_zone3 (by simpa [z0, euc4FstCLM, hu0_norm] using show (1/16:ℝ)*epsGA3 < (1/8:ℝ)*epsGA3 by linarith [epsGA3_pos])
    (by simpa [z0, euc4FstCLM, hu0_norm] using show (1/8:ℝ)*epsGA3 < (5/8:ℝ)*epsGA3 by linarith [epsGA3_pos])]
  have hrad0 : radMapA3 z0 = euc2ProdToEuc4 ((1 / 4 : ℝ) • p.1.1.1, p.1.2.1) := by
    unfold radMapA3; simp only [z0, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hu0_norm]
    rw [mul_div_cancel_right₀ (1 / 8 : ℝ) epsGA3_pos.ne', rhoFunA3_eighth]
    congr 1; apply Prod.ext
    · dsimp only [u0]; rw [smul_smul]; congr 1; field_simp [epsGA3_pos.ne']
    · rfl
  have hq_norm : ‖euc4FstCLM (euc2ProdToEuc4 ((1 / 4 : ℝ) • p.1.1.1, p.1.2.1))‖ = 1 / 4 := by
    rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      mem_sphere_zero_iff_norm.mp p.2, mul_one]
  rw [hrad0, fColA3_outer (by rw [hq_norm]; linarith [rBA3_le256])]
  unfold gOuterA3
  rw [hq_norm, alphaCA3_zero (by norm_num), matMA3_zero]
  have hS (a : BoundaryS1) : genusOneSeamHomeomorphA3 a = genusOneSeamA3 a := rfl
  have hphi_norm : ‖(genusOneSeamA3 ⟨p.1.1.1, p.2⟩).1.2.1‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (genusOneSeamA3 ⟨p.1.1.1, p.2⟩).1.2.2
  rw [hS, show torusMapUnitA3 = phiAffDiffeoA3 ∘ invPhiRad4D from rfl, Function.comp_apply,
    invPhiRad4D_torusThickMap hphi_norm (mem_closedBall_zero_iff.mp p.1.2.2), phiAffDiffeoA3_apply]
  congr 3

private lemma base_inter_torus_unitA3 :
    (fUnitA3 '' (handleToEuc4 '' pBaseUnitA3)) ∩ (torusMapUnitA3 '' modelPuncturedTorus4D) =
      fUnitA3 '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - 0‖ = (1 / 8 : ℝ) * epsGA3}) := by
  rw [torusMapUnitA3_image_eq]; ext y; constructor
  · rintro ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, ⟨z, hzT, hzeq⟩⟩
    have hp_lo : (1 / 8 : ℝ) * epsGA3 ≤ ‖(p.1 : Euc2)‖ := by simpa [pBaseUnitA3] using hp 0
    have hz2 : ‖z‖ < 2 := by
      rcases hzT with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
      exact mem_ball_zero_iff.mp (torusThickMap_mem_ball_two_A3
        (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2))
    by_cases hp_half : (1 / 2 : ℝ) * epsGA3 ≤ ‖(p.1 : Euc2)‖
    · exact (phiAff_disj_Z12_of_halfspace hz2.le (torus_halfspace_A3 hzT) hp_half hzeq).elim
    · have hrm1 : (1 / 16 : ℝ) * epsGA3 < ‖euc4FstCLM (handleToEuc4 p)‖ := by simpa [handleToEuc4, euc4FstCLM] using by linarith [epsGA3_pos]
      have hrm2 : ‖euc4FstCLM (handleToEuc4 p)‖ < (5 / 8 : ℝ) * epsGA3 := by simpa [handleToEuc4, euc4FstCLM] using by linarith [not_le.mp hp_half, epsGA3_pos]
      rw [fUnitA3_zone3 hrm1 hrm2] at hzeq
      have hlEq : lAffMapA3 z = fColA3 (radMapA3 (handleToEuc4 p)) := dScDiffeoA3.injective (sSmallDiffeoA3.injective hzeq)
      have hrv : ‖euc4SndCLM (radMapA3 (handleToEuc4 p))‖ ≤ 1 := by
        simpa [radMapA3, handleToEuc4, euc4SndCLM] using mem_closedBall_zero_iff.mp p.2.2
      have hr_hi : ‖euc4FstCLM (radMapA3 (handleToEuc4 p))‖ ≤ 1 / 4 := by
        rw [radMapA3_norm hrm1 hrm2, ← rhoFunA3_eighth]
        exact rhoFunA3_strictAnti.antitone ((le_div_iff₀ epsGA3_pos).mpr (by simpa [handleToEuc4, euc4FstCLM] using hp_lo))
      by_cases hlt : ‖euc4FstCLM (radMapA3 (handleToEuc4 p))‖ < rBA3
      · obtain ⟨h1, h2⟩ := fColA3_small_bounds hlt hrv
        rw [← hlEq] at h1 h2
        have h1' : ‖(euc4ToEuc2Prod (lAffMapA3 z)).1‖ ≤ 1 / 256 := by linarith [rBA3_le512]
        linarith [torus_halfspace_A3 hzT h1', (abs_lt.mp h2).1]
      · rw [fColA3_outer (not_lt.mp hlt)] at hlEq
        have hzEq : z = torusChordMap (gOuterA3 (radMapA3 (handleToEuc4 p))) := lAffDiffeoA3.injective hlEq
        have hvn : ‖matMA3 (alphaCA3 ‖euc4FstCLM (radMapA3 (handleToEuc4 p))‖) (flipV2 (euc4SndCLM (radMapA3 (handleToEuc4 p))))‖ ≤ 1 :=
          (matMA3_norm _ (alphaCA3_bounds _).1 (alphaCA3_bounds _).2).trans ((norm_flipV2 _).le.trans hrv)
        rw [hzEq] at hzT
        have hge4 := (chordMap_model_iff_A3 (by linarith) ⟨_, mem_closedBall_zero_iff.mpr hvn⟩).mp hzT
        have hq_eq4 : ‖euc4FstCLM (radMapA3 (handleToEuc4 p))‖ = 1 / 4 := le_antisymm hr_hi hge4
        rw [radMapA3_norm hrm1 hrm2, ← rhoFunA3_eighth] at hq_eq4
        have hp_eq : ‖(p.1 : Euc2)‖ = (1 / 8 : ℝ) * epsGA3 := by
          have h1 : ‖(p.1 : Euc2)‖ / epsGA3 = 1 / 8 := by simpa [handleToEuc4, euc4FstCLM] using rhoFunA3_strictAnti.injective hq_eq4
          rwa [div_eq_iff epsGA3_pos.ne'] at h1
        exact ⟨handleToEuc4 p, ⟨p, by simpa using hp_eq, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hp_eq : ‖(p.1 : Euc2)‖ = (1 / 8 : ℝ) * epsGA3 := by simpa using hp
    refine ⟨⟨handleToEuc4 p, ⟨p, fun _ => by simp [hp_eq], rfl⟩, rfl⟩, ?_⟩
    let θ : BoundaryS1 := ⟨((1 / 8 : ℝ) * epsGA3)⁻¹ • (p.1 : Euc2), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [epsGA3_pos]), hp_eq,
        inv_mul_cancel₀ (by linarith [epsGA3_pos])])⟩
    let q_att : attachingRegion := ⟨(⟨θ.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θ.2).le⟩, p.2), θ.2⟩
    have hpeq : (⟨(0 : Euc2) + ((1 / 8 : ℝ) * epsGA3) • (q_att.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [epsGA3_pos]),
          mem_sphere_zero_iff_norm.mp q_att.2, mul_one]; linarith [epsGA3_le8]⟩, q_att.1.2) = p := by
      apply Prod.ext
      · apply Subtype.ext; change (0 : Euc2) + ((1 / 8 : ℝ) * epsGA3) • (((1 / 8 : ℝ) * epsGA3)⁻¹ • (p.1 : Euc2)) = p.1.1
        rw [zero_add, smul_smul, mul_inv_cancel₀ (by linarith [epsGA3_pos]), one_smul]
      · rfl
    rw [← hpeq, seam_glue_unitA3 0 q_att, ← torusMapUnitA3_image_eq]
    exact ⟨_, ⟨((genusOneSeamHomeomorphA3 ⟨q_att.1.1.1, q_att.2⟩).1, q_att.1.2),
      ⟨(genusOneSeamHomeomorphA3 ⟨q_att.1.1.1, q_att.2⟩).2.ge, trivial⟩, rfl⟩, rfl⟩

private lemma seam_open_unitA3 (_ : Fin 1) (p : StandardHandle)
    (hp : ‖(p.1 : Euc2) - 0‖ = (1 / 8 : ℝ) * epsGA3) (hv : (p.2 : Euc2) ∈ OpenD2) :
    ∃ W : Set Euc4, IsOpen W ∧ fUnitA3 (handleToEuc4 p) ∈ W ∧
      W ⊆ fUnitA3 '' (handleToEuc4 '' (handleInterior ∩
            {q : StandardHandle | ∀ _ : Fin 1, (1 / 8 : ℝ) * epsGA3 < ‖(q.1 : Euc2) - 0‖})) ∪
        (torusMapUnitA3 '' modelPuncturedTorus4DInt) ∪
        fUnitA3 '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - 0‖ = (1 / 8 : ℝ) * epsGA3} ∩
          {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2})) := by
  have hp_eq : ‖(p.1 : Euc2)‖ = (1 / 8 : ℝ) * epsGA3 := by simpa using hp
  let V : Set Euc4 := {x : Euc4 | (1 / 8 : ℝ) < ‖euc4FstCLM x‖ ∧ ‖euc4FstCLM x‖ < 1 / 2 ∧ ‖euc4SndCLM x‖ < 1}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hV_sub : V ⊆ chordDomA3 := fun x hx => ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hW_open : IsOpen (torusMapUnitA3 '' (torusChordMap '' V)) := by
    have h1 : IsOpen (torusChordMap '' V) :=
      isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_chordDomA3 chordMap_smooth_A3.contMDiffOn
        (fun z hz => by simpa [chartAt_self_eq] using chordMap_bijective_fderiv_A3 z hz) hV_open hV_sub
    have h2 : torusChordMap '' V ⊆ torusThickOpenDom := by
      rintro _ ⟨x, hx, rfl⟩
      have hb := (chordMap_bounds_A3 (q := euc4FstCLM x) (v := euc4SndCLM x)
        (by linarith [hx.2.1]) (by linarith [hx.2.2])).1
      change torusChordMap (euc2ProdToEuc4 (euc4ToEuc2Prod x)) ∈ torusThickOpenDom at hb
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at hb
    exact isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_torusThickOpenDom torusMapUnitA3_cd torusMapUnitA3_bij h1 h2
  refine ⟨torusMapUnitA3 '' (torusChordMap '' V), hW_open, ?_, ?_⟩
  · let θ : BoundaryS1 := ⟨((1 / 8 : ℝ) * epsGA3)⁻¹ • (p.1 : Euc2), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [epsGA3_pos]), hp_eq,
        inv_mul_cancel₀ (by linarith [epsGA3_pos])])⟩
    let x0 : Euc4 := euc2ProdToEuc4 ((1 / 4 : ℝ) • θ.1, p.2.1)
    have hx0_V : x0 ∈ V := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [x0]; rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          mem_sphere_zero_iff_norm.mp θ.2, mul_one]; norm_num
      · dsimp only [x0]; rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          mem_sphere_zero_iff_norm.mp θ.2, mul_one]; norm_num
      · dsimp only [x0]; rw [euc4SndCLM_euc2ProdToEuc4]; exact mem_ball_zero_iff.mp hv
    refine ⟨torusChordMap x0, ⟨x0, hx0_V, rfl⟩, ?_⟩
    let q_att : attachingRegion := ⟨(⟨θ.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θ.2).le⟩, p.2), θ.2⟩
    have hpeq : (⟨(0 : Euc2) + ((1 / 8 : ℝ) * epsGA3) • (q_att.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [epsGA3_pos]),
          mem_sphere_zero_iff_norm.mp q_att.2, mul_one]; linarith [epsGA3_le8]⟩, q_att.1.2) = p := by
      apply Prod.ext
      · apply Subtype.ext; change (0 : Euc2) + ((1 / 8 : ℝ) * epsGA3) • (((1 / 8 : ℝ) * epsGA3)⁻¹ • (p.1 : Euc2)) = p.1.1
        rw [zero_add, smul_smul, mul_inv_cancel₀ (by linarith [epsGA3_pos]), one_smul]
      · rfl
    rw [← hpeq, seam_glue_unitA3 0 q_att]; congr 1
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    let vx : ClosedD2 := ⟨euc4SndCLM x, mem_closedBall_zero_iff.mpr hx.2.2.le⟩
    by_cases hout : 1 / 4 < ‖euc4FstCLM x‖
    · refine Or.inl (Or.inr ⟨torusChordMap x, ?_, rfl⟩)
      have h1 := chordMap_mem_modelInt_A3 (by linarith [hx.2.1] : ‖euc4FstCLM x‖ < 1) hout vx (mem_ball_zero_iff.mpr hx.2.2)
      change torusChordMap (euc2ProdToEuc4 (euc4ToEuc2Prod x)) ∈ modelPuncturedTorus4DInt at h1
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    · have hle4 : ‖euc4FstCLM x‖ ≤ 1 / 4 := not_lt.mp hout
      have hgt8 : 1 / 8 < ‖euc4FstCLM x‖ := hx.1
      have hmem_Icc : ‖euc4FstCLM x‖ ∈ Set.Icc (rhoFunA3 (1 / 2)) (rhoFunA3 (1 / 8)) := by
        rw [rhoFunA3_half, rhoFunA3_eighth]; exact ⟨by unfold rInA3; linarith [rBA3_le256], hle4⟩
      obtain ⟨r, ⟨hr1, hr2⟩, hrr⟩ := intermediate_value_Icc' (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2)
        rhoFunA3_cd.continuous.continuousOn hmem_Icc
      let ux : Euc2 := ((r * epsGA3) * ‖euc4FstCLM x‖⁻¹) • euc4FstCLM x
      have hux_norm : ‖ux‖ = r * epsGA3 := by
        dsimp only [ux]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (by nlinarith [epsGA3_pos]) (inv_pos.mpr (by linarith))),
          mul_assoc, inv_mul_cancel₀ (by linarith : ‖euc4FstCLM x‖ ≠ 0), mul_one]
      have hux_lt1 : ‖ux‖ < 1 := by rw [hux_norm]; nlinarith [epsGA3_le8, epsGA3_pos]
      let q : StandardHandle := (⟨ux, mem_closedBall_zero_iff.mpr hux_lt1.le⟩, vx)
      have hfUnit_q : fUnitA3 (handleToEuc4 q) = torusMapUnitA3 (torusChordMap x) := by
        rw [fUnitA3_zone3 (by rw [euc4FstCLM_handleToEuc4]; change (1 / 16 : ℝ) * epsGA3 < ‖ux‖; rw [hux_norm]; nlinarith [epsGA3_pos])
          (by rw [euc4FstCLM_handleToEuc4]; change ‖ux‖ < (5 / 8 : ℝ) * epsGA3; rw [hux_norm]; nlinarith [epsGA3_pos])]
        have hrad_q : radMapA3 (handleToEuc4 q) = x := by
          unfold radMapA3
          have hf1 : euc4FstCLM (handleToEuc4 q) = ux := by simp [handleToEuc4, euc4FstCLM, q]
          have hf2 : euc4SndCLM (handleToEuc4 q) = euc4SndCLM x := by simp [handleToEuc4, euc4SndCLM, q, vx]
          rw [hf1, hf2, hux_norm, mul_div_cancel_right₀ r epsGA3_pos.ne', hrr]
          have hux_eq : (‖euc4FstCLM x‖ * (r * epsGA3)⁻¹) • ux = euc4FstCLM x := by
            dsimp only [ux]; rw [smul_smul]
            have hc : ‖euc4FstCLM x‖ * (r * epsGA3)⁻¹ * (r * epsGA3 * ‖euc4FstCLM x‖⁻¹) = 1 := by
              field_simp [epsGA3_pos.ne', (show r ≠ 0 by linarith), (show ‖euc4FstCLM x‖ ≠ 0 by linarith)]
            rw [hc, one_smul]
          rw [hux_eq]; exact euc2ProdToEuc4_euc4ToEuc2Prod x
        rw [hrad_q, fColA3_outer (by linarith [rBA3_le256])]
        unfold gOuterA3
        rw [alphaCA3_zero (by linarith), matMA3_zero]
        let c := chordPairA3 (euc4FstCLM x) (by linarith)
        have hinv : invPhiRad4D (torusChordMap x) =
            torusChordMap (euc2ProdToEuc4 (euc4FstCLM x, flipV2 (euc4SndCLM x))) := by
          have h1 : torusChordMap x = torusThickMap c.1.1 c.2.1 (euc4SndCLM x) := by
            simp [torusChordMap, c, chordPairA3, euc4FstCLM, euc4SndCLM]
          have h2 : torusChordMap (euc2ProdToEuc4 (euc4FstCLM x, flipV2 (euc4SndCLM x))) =
              torusThickMap c.1.1 c.2.1 (flipV2 (euc4SndCLM x)) := by
            simp [torusChordMap, c, chordPairA3, euc4FstCLM, euc4SndCLM]
          rw [h1, h2]
          exact invPhiRad4D_torusThickMap (mem_sphere_zero_iff_norm.mp c.2.2) hx.2.2.le
        rw [show torusMapUnitA3 = phiAffDiffeoA3 ∘ invPhiRad4D from rfl, Function.comp_apply, hinv, phiAffDiffeoA3_apply]
      rcases lt_or_eq_of_le hr1 with hgt | rfl
      · exact Or.inl (Or.inl ⟨handleToEuc4 q, ⟨q, ⟨⟨mem_ball_zero_iff.mpr hux_lt1, mem_ball_zero_iff.mpr hx.2.2⟩,
          fun _ => by change (1 / 8 : ℝ) * epsGA3 < ‖ux - 0‖; rw [sub_zero, hux_norm]; nlinarith [epsGA3_pos]⟩, rfl⟩, hfUnit_q⟩)
      · exact Or.inr ⟨handleToEuc4 q, ⟨q, ⟨by change ‖ux - 0‖ = (1 / 8 : ℝ) * epsGA3; rw [sub_zero, hux_norm],
          mem_ball_zero_iff.mpr hx.2.2⟩, rfl⟩, hfUnit_q⟩

/-- **Embedded Genus-1 Height-1 Model Grope Inside `StandardHandle`**:
Produces `G : SmoothModelGrope4D standardUnitBoundaryA3 1` lying **entirely inside**
`Set.range handleToEuc4`, with:
- `G.stage.toThickened.genus = 1`,
- `G.carrier ⊆ Set.range handleToEuc4`,
- `G.bodyCarrier \ Set.range standardUnitBoundaryA3.map ⊆ handleToEuc4 '' {p | (p.1 : Euc2) ∈ OpenD2}`,
- `G.capsCarrier ⊆ handleToEuc4 '' handleInterior`,
- injective, pairwise disjoint, zero-double-point basis caps `G.childA` and `G.childB`! -/
theorem exists_unitHandle_height1_modelGrope_A3 :
    ∃ (G : SmoothModelGrope4D standardUnitBoundaryA3 1),
      G.stage.toThickened.genus = 1 ∧
      G.carrier ⊆ Set.range handleToEuc4 ∧
      G.bodyCarrier \ Set.range standardUnitBoundaryA3.map ⊆
        handleToEuc4 '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      G.capsCarrier ⊆ handleToEuc4 '' handleInterior ∧
      (∀ j, Injective (G.childA j).disc.framing) ∧
      (∀ j, Injective (G.childB j).disc.framing) ∧
      (∀ j, (G.childA j).disc.doublePoints = ∅) ∧
      (∀ j, (G.childB j).disc.doublePoints = ∅) ∧
      (∀ j l, Disjoint (Set.range (G.childA j).disc.framing) (Set.range (G.childB l).disc.framing)) := by
  classical
  obtain ⟨bA, CA, hMapA, hInjA, _, hRadA, hBallA, hSepA⟩ :=
    exists_euclidean_framed_basisA_cap_ball_two_A3
  obtain ⟨bB, CB, hMapB, hInjB, _, hRadB, hBallB, hSepB⟩ :=
    exists_euclidean_framed_basisB_cap_radial_ball_two_A3
  let S_pair := SmoothModelSurfaceStage4D.ofMultiPuncturedBase (g := 1) (b := standardUnitBoundaryA3)
    (by omega) (fun _ => (0 : Euc2)) (fun _ => (1 / 8 : ℝ) * epsGA3)
    (fun _ => by linarith [epsGA3_pos]) (fun _ => by simp; linarith [epsGA3_le8])
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
    fUnitA3 uUnitDomA3 isOpen_uUnitDomA3 fUnitA3_cd.contMDiffOn
    (fun z hz => by simpa [chartAt_self_eq] using fUnitA3_bij hz)
    (by
      rintro _ ⟨p, hp, rfl⟩
      have hp1 : (1 / 8 : ℝ) * epsGA3 ≤ ‖(p.1 : Euc2)‖ := by simpa using hp 0
      exact ⟨by rw [euc4FstCLM_handleToEuc4]; linarith [epsGA3_pos],
        by rw [euc4FstCLM_handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2],
        by rw [euc4SndCLM_handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    fUnitA3_inj (disjoint_empty _)
    (fun p => by
      have hnorm : ‖euc4FstCLM (handleToEuc4 p.1)‖ = 1 := by
        simpa [handleToEuc4, euc4FstCLM] using mem_sphere_zero_iff_norm.mp p.2
      rw [fUnitA3_zone1 (by linarith [epsGA3_le8])]
      unfold fThinA3; rw [hnorm, thetaFunA3_eq_one (by norm_num), one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod (handleToEuc4 p.1))
    (fun _ => torusMapUnitA3) (fun _ => torusThickOpenDom)
    (fun _ => isOpen_torusThickOpenDom) (fun _ => torusMapUnitA3_cd) (fun _ => torusMapUnitA3_bij)
    (fun _ => modelPuncturedTorus4D_sub_openDom) (fun _ => torusMapUnitA3_inj)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => disjoint_empty _)
    (fun _ => genusOneSeamHomeomorphA3) seam_glue_unitA3 (fun _ => base_inter_torus_unitA3) seam_open_unitA3
  let S : SmoothModelSurfaceStage4D standardUnitBoundaryA3 := S_pair.val
  obtain ⟨hGenus, hThick, hBasA, hBasB⟩ := S_pair.property
  let CA_push := CA.flipV.mapDiffeo phiAffDiffeoA3 (disjoint_empty _)
  let CB_push := CB.flipV.mapDiffeo phiAffDiffeoA3 (disjoint_empty _)
  have hCA_bdy : ∀ (j : Fin S.toThickened.genus) (p : attachingRegion),
      (bA.flipV.mapDiffeo phiAffDiffeoA3 (disjoint_empty _)).map p = (S.toThickened.basisA j).map p := fun j p => by
    have hj : j = (0 : Fin 1).cast hGenus.symm := by
      have hlt : j.val < 1 := hGenus ▸ j.isLt
      exact Fin.ext (by simp; omega)
    subst hj; rw [hBasA 0 p]
    change phiAffDiffeoA3 (bA.map (flipVAttachingCoord p)) = phiAffDiffeoA3 (invPhiRad4D (torusBasisAMap p))
    rw [hMapA, invPhiRad4D_torusBasisAMap]
  have hCB_bdy : ∀ (j : Fin S.toThickened.genus) (p : attachingRegion),
      (bB.flipV.mapDiffeo phiAffDiffeoA3 (disjoint_empty _)).map p = (S.toThickened.basisB j).map p := fun j p => by
    have hj : j = (0 : Fin 1).cast hGenus.symm := by
      have hlt : j.val < 1 := hGenus ▸ j.isLt
      exact Fin.ext (by simp; omega)
    subst hj; rw [hBasB 0 p]
    change phiAffDiffeoA3 (bB.map (flipVAttachingCoord p)) = phiAffDiffeoA3 (invPhiRad4D (torusBasisBMap p))
    rw [hMapB, invPhiRad4D_torusBasisBMap]
  let capA : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisA j) :=
    fun j => CA_push.retagBoundary (hCA_bdy j)
  let capB : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisB j) :=
    fun j => CB_push.retagBoundary (hCB_bdy j)
  have hcapA_range : ∀ j, Set.range (capA j).disc.framing = phiAffDiffeoA3 '' Set.range CA.disc.framing := fun j => by
    change Set.range (phiAffDiffeoA3 ∘ CA.flipV.disc.framing) = _; rw [Set.range_comp, CA.flipV_range_eq]
  have hcapB_range : ∀ j, Set.range (capB j).disc.framing = phiAffDiffeoA3 '' Set.range CB.disc.framing := fun j => by
    change Set.range (phiAffDiffeoA3 ∘ CB.flipV.disc.framing) = _; rw [Set.range_comp, CB.flipV_range_eq]
  have hcapA_open : ∀ j, (capA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      phiAffDiffeoA3 '' (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := fun j => by
    change (phiAffDiffeoA3 ∘ CA.flipV.disc.framing) '' _ = _; rw [Set.image_comp, CA.flipV_open_eq]
  have hcapB_open : ∀ j, (capB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      phiAffDiffeoA3 '' (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := fun j => by
    change (phiAffDiffeoA3 ∘ CB.flipV.disc.framing) '' _ = _; rw [Set.image_comp, CB.flipV_open_eq]
  have hCap_halfspace : ∀ {z : Euc4}, (z ∈ Set.range CA.disc.framing ∨ z ∈ Set.range CB.disc.framing) →
      (euc4ToEuc2Prod (lAffMapA3 z)).2 1 < -2 := by
    intro z hz; apply lAff_halfspace_of_sum
    rcases hz with hzA | hzB
    · have hBall := mem_ball_zero_iff.mp (hBallA hzA)
      have hz0 : (euc4ToEuc2Prod z).1 0 < 2 := by
        have : |(euc4ToEuc2Prod z).1 0| ≤ ‖z‖ := by
          change |z 0| ≤ ‖z‖; exact Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z (0 : Fin 4)
        linarith [(abs_le.mp this).2]
      linarith [(hSepA z hzA).2]
    · obtain ⟨_, hy, hx0⟩ := hSepB z hzB
      have hz20 : (euc4ToEuc2Prod z).2 0 ≤ 17 / 16 :=
        (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)).trans hy)).2
      linarith
  have hCap_disj_base : ∀ z : Euc4, (z ∈ Set.range CA.disc.framing ∨ z ∈ Set.range CB.disc.framing) →
      phiAffDiffeoA3 z ∉ fUnitA3 '' (handleToEuc4 '' pBaseUnitA3) := by
    intro z hz ⟨_, ⟨p, hp, rfl⟩, hpEq⟩
    have hp_lo : (1 / 8 : ℝ) * epsGA3 ≤ ‖(p.1 : Euc2)‖ := by simpa [pBaseUnitA3] using hp 0
    have hz2 : ‖z‖ < 2 := by
      rcases hz with hzA | hzB
      · exact mem_ball_zero_iff.mp (hBallA hzA)
      · exact mem_ball_zero_iff.mp (hBallB hzB)
    by_cases hp_half : (1 / 2 : ℝ) * epsGA3 ≤ ‖(p.1 : Euc2)‖
    · exact phiAff_disj_Z12_of_halfspace hz2.le (fun _ => hCap_halfspace hz) hp_half hpEq.symm
    · have hrm1 : (1 / 16 : ℝ) * epsGA3 < ‖euc4FstCLM (handleToEuc4 p)‖ := by simpa [handleToEuc4, euc4FstCLM] using by linarith [epsGA3_pos]
      have hrm2 : ‖euc4FstCLM (handleToEuc4 p)‖ < (5 / 8 : ℝ) * epsGA3 := by simpa [handleToEuc4, euc4FstCLM] using by linarith [not_le.mp hp_half, epsGA3_pos]
      rw [fUnitA3_zone3 hrm1 hrm2] at hpEq
      have hlEq : lAffMapA3 z = fColA3 (radMapA3 (handleToEuc4 p)) := dScDiffeoA3.injective (sSmallDiffeoA3.injective hpEq.symm)
      have hrv : ‖euc4SndCLM (radMapA3 (handleToEuc4 p))‖ ≤ 1 := by
        simpa [radMapA3, handleToEuc4, euc4SndCLM] using mem_closedBall_zero_iff.mp p.2.2
      have hr_hi : ‖euc4FstCLM (radMapA3 (handleToEuc4 p))‖ ≤ 1 / 4 := by
        rw [radMapA3_norm hrm1 hrm2, ← rhoFunA3_eighth]
        exact rhoFunA3_strictAnti.antitone ((le_div_iff₀ epsGA3_pos).mpr (by simpa [handleToEuc4, euc4FstCLM] using hp_lo))
      by_cases hlt : ‖euc4FstCLM (radMapA3 (handleToEuc4 p))‖ < rBA3
      · obtain ⟨_, h2⟩ := fColA3_small_bounds hlt hrv
        rw [← hlEq] at h2; linarith [hCap_halfspace hz, (abs_lt.mp h2).1]
      · rw [fColA3_outer (not_lt.mp hlt)] at hlEq
        have hzEq : z = torusChordMap (gOuterA3 (radMapA3 (handleToEuc4 p))) := lAffDiffeoA3.injective hlEq
        have hvn : ‖matMA3 (alphaCA3 ‖euc4FstCLM (radMapA3 (handleToEuc4 p))‖) (flipV2 (euc4SndCLM (radMapA3 (handleToEuc4 p))))‖ ≤ 1 :=
          (matMA3_norm _ (alphaCA3_bounds _).1 (alphaCA3_bounds _).2).trans ((norm_flipV2 _).le.trans hrv)
        have hpos_z : 0 < (euc4ToEuc2Prod z).1 0 ∧ 0 < (euc4ToEuc2Prod z).2 0 := by
          rw [hzEq]
          set q := euc4FstCLM (radMapA3 (handleToEuc4 p))
          set v := matMA3 (alphaCA3 ‖q‖) (flipV2 (euc4SndCLM (radMapA3 (handleToEuc4 p))))
          have hqi (i : Fin 2) : |q i| ≤ 1 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q i).trans hr_hi
          have hvi (i : Fin 2) : |v i| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hvn
          have hsq (i : Fin 2) : q i ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [hqi i, abs_nonneg (q i)]
          simp only [torusChordMap, torusThickMap, chordS1, gOuterA3, euc4ToEuc2Prod_euc2ProdToEuc4,
            PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
          exact ⟨mul_pos (by linarith [(abs_le.mp (hvi 0)).1]) (by linarith [hsq 0]),
            mul_pos (by linarith [(abs_le.mp (hvi 1)).1]) (by linarith [hsq 1])⟩
        rcases hz with hzA | hzB
        · linarith [(hSepA z hzA).2, hpos_z.2]
        · linarith [(hSepB z hzB).2.2, hpos_z.1]
  have hA_disj : ∀ j, Disjoint ((capA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening := fun j => by
    rw [hcapA_open j, hThick, Set.disjoint_left]
    rintro _ ⟨z, hzA, rfl⟩ (hB | hT)
    · exact hCap_disj_base z (Or.inl (image_subset_range _ _ hzA)) hB
    · rcases mem_iUnion.mp hT with ⟨_, hzT⟩
      rw [torusMapUnitA3_image_eq] at hzT; rcases hzT with ⟨w, hwT, hEq⟩
      have hzw : w = z := phiAffDiffeoA3.injective hEq; subst hzw
      exact not_lt_of_ge (torus_radial_sq_bound_A3 hwT) (hRadA w hzA)
  have hB_disj : ∀ j, Disjoint ((capB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening := fun j => by
    rw [hcapB_open j, hThick, Set.disjoint_left]
    rintro _ ⟨z, hzB, rfl⟩ (hBase | hT)
    · exact hCap_disj_base z (Or.inr (image_subset_range _ _ hzB)) hBase
    · rcases mem_iUnion.mp hT with ⟨_, hzT⟩
      rw [torusMapUnitA3_image_eq] at hzT; rcases hzT with ⟨w, hwT, hEq⟩
      have hzw : w = z := phiAffDiffeoA3.injective hEq; subst hzw
      exact not_lt_of_ge (torus_radial_sq_bound_A3 hwT) (hRadB w hzB)
  let G : SmoothModelGrope4D standardUnitBoundaryA3 1 :=
    smoothModelGropeOne_of_basis_caps S capA capB hA_disj hB_disj
  have hG_body : G.bodyCarrier = S.toThickened.thickening :=
    subset_antisymm
      (union_subset (union_subset Subset.rfl (iUnion_subset S.toThickened.basisA_subset))
        (iUnion_subset S.toThickened.basisB_subset))
      (subset_union_left.trans subset_union_left)
  have hG_caps : G.capsCarrier = phiAffDiffeoA3 '' Set.range CA.disc.framing ∪
      phiAffDiffeoA3 '' Set.range CB.disc.framing := by
    change (⋃ j, Set.range (capA j).disc.framing) ∪ (⋃ j, Set.range (capB j).disc.framing) = _
    have : Nonempty (Fin S.toThickened.genus) := ⟨⟨0, S.genus_pos⟩⟩
    simp only [hcapA_range, hcapB_range, Set.iUnion_const]
  have hMem_handleInt : ∀ w : Euc4, ‖(euc4ToEuc2Prod w).1‖ < 1 → ‖(euc4ToEuc2Prod w).2‖ < 1 →
      w ∈ handleToEuc4 '' handleInterior := fun w h1 h2 =>
    ⟨(⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr h2.le⟩),
      ⟨mem_ball_zero_iff.mpr h1, mem_ball_zero_iff.mpr h2⟩, euc2ProdToEuc4_euc4ToEuc2Prod w⟩
  have hCaps_in_int : G.capsCarrier ⊆ handleToEuc4 '' handleInterior := by
    rw [hG_caps]
    rintro _ (⟨z, hzA, rfl⟩ | ⟨z, hzB, rfl⟩)
    · obtain ⟨h1, _, h2⟩ := phiAffDiffeoA3_ball2_bounds (mem_ball_zero_iff.mp (hBallA hzA)).le
      exact hMem_handleInt _ (by linarith) (by linarith)
    · obtain ⟨h1, _, h2⟩ := phiAffDiffeoA3_ball2_bounds (mem_ball_zero_iff.mp (hBallB hzB)).le
      exact hMem_handleInt _ (by linarith) (by linarith)
  have hBody_sdiff : G.bodyCarrier \ Set.range standardUnitBoundaryA3.map ⊆
      handleToEuc4 '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rw [hG_body, hThick]
    rintro w ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hT, hw_nbdy⟩
    · have hp_lo : (1 / 8 : ℝ) * epsGA3 ≤ ‖(p.1 : Euc2)‖ := by simpa using hp 0
      have hp_v : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      by_cases hp1 : epsGA3 ≤ ‖(p.1 : Euc2)‖
      · rw [fUnitA3_zone1 (by rw [euc4FstCLM_handleToEuc4]; linarith [epsGA3_pos])]
        have hp_lt1 : ‖(p.1 : Euc2)‖ < 1 := by
          rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp p.1.2) with hlt | heq
          · exact hlt
          · exfalso; apply hw_nbdy; refine ⟨⟨p, mem_sphere_zero_iff_norm.mpr heq⟩, ?_⟩
            rw [standardUnitBoundaryA3_map, fUnitA3_zone1 (by rw [euc4FstCLM_handleToEuc4, heq]; linarith [epsGA3_le8])]
            unfold fThinA3
            rw [euc4FstCLM_handleToEuc4, euc4SndCLM_handleToEuc4,
              thetaFunA3_eq_one (by rw [heq]; norm_num), one_smul]
            rfl
        let v' : ClosedD2 := ⟨thetaFunA3 ‖(p.1 : Euc2)‖ • p.2.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
            abs_of_pos (lt_of_lt_of_le epsGA3_pos (thetaFunA3_bounds _).1)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (thetaFunA3_bounds _).2).trans hp_v⟩
        refine ⟨(p.1, v'), mem_ball_zero_iff.mpr hp_lt1, ?_⟩
        unfold fThinA3 handleToEuc4
        rw [euc4FstCLM_euc2ProdToEuc4, euc4SndCLM_euc2ProdToEuc4]
      · by_cases hp2 : (1 / 2 : ℝ) * epsGA3 ≤ ‖(p.1 : Euc2)‖
        · obtain ⟨h1, _, _, h2, _, _⟩ := zone2A3_bounds
            (by rw [euc4FstCLM_handleToEuc4]; exact hp2)
            (by rw [euc4FstCLM_handleToEuc4]; exact not_le.mp hp1)
            (by rw [euc4SndCLM_handleToEuc4]; exact hp_v)
          exact (Set.image_mono (fun q (hq : q ∈ handleInterior) => hq.1))
            (hMem_handleInt _ (by linarith [epsGA3_le8]) (by linarith))
        · obtain ⟨_, h1, _, h2⟩ := zone3A3_bounds
            (by rw [euc4FstCLM_handleToEuc4]; exact hp_lo)
            (by rw [euc4FstCLM_handleToEuc4]; exact not_le.mp hp2)
            (by rw [euc4SndCLM_handleToEuc4]; exact hp_v)
          exact (Set.image_mono (fun q (hq : q ∈ handleInterior) => hq.1))
            (hMem_handleInt _ (by linarith) (by linarith))
    · rcases mem_iUnion.mp hT with ⟨_, hzT⟩
      rw [torusMapUnitA3_image_eq] at hzT; rcases hzT with ⟨z, hzT, rfl⟩
      have hz2 : ‖z‖ < 2 := by
        rcases hzT with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
        exact mem_ball_zero_iff.mp (torusThickMap_mem_ball_two_A3
          (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2))
      obtain ⟨h1, _, h2⟩ := phiAffDiffeoA3_ball2_bounds hz2.le
      exact (Set.image_mono (fun q (hq : q ∈ handleInterior) => hq.1))
        (hMem_handleInt _ (by linarith) (by linarith))
  have hCar_sub : G.carrier ⊆ Set.range handleToEuc4 := by
    rw [SmoothModelGrope4D.carrier]
    refine union_subset (fun w hw => ?_) (hCaps_in_int.trans (Set.image_subset_range _ _))
    by_cases hb : w ∈ Set.range standardUnitBoundaryA3.map
    · rcases hb with ⟨p, rfl⟩; exact ⟨p.1, rfl⟩
    · exact Set.image_subset_range _ _ (hBody_sdiff ⟨hw, hb⟩)
  have hInj_flipV : ∀ {b' : FramedDiskBoundary Euc4 ∅} (C : SmoothCap4D b'),
      Injective C.disc.framing → Injective C.flipV.disc.framing := fun C hC p q hpq => by
    have h1 := hC hpq
    change (p.1, (⟨flipV2 p.2.1, _⟩ : ClosedD2)) = (q.1, (⟨flipV2 q.2.1, _⟩ : ClosedD2)) at h1
    refine Prod.ext (Prod.mk.inj h1).1 (Subtype.ext ?_)
    have h2 : flipV2 p.2.1 = flipV2 q.2.1 := congrArg Subtype.val (Prod.mk.inj h1).2
    simpa [flipV2_invol] using congrArg flipV2 h2
  refine ⟨G, hGenus, hCar_sub, hBody_sdiff, hCaps_in_int, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j l => ?_⟩
  · exact phiAffDiffeoA3.injective.comp (hInj_flipV CA hInjA)
  · exact phiAffDiffeoA3.injective.comp (hInj_flipV CB hInjB)
  · apply eq_empty_iff_forall_notMem.mpr; rintro ⟨p, q⟩ ⟨hne, heq⟩
    exact hne (congrArg Prod.fst ((phiAffDiffeoA3.injective.comp (hInj_flipV CA hInjA)) heq))
  · apply eq_empty_iff_forall_notMem.mpr; rintro ⟨p, q⟩ ⟨hne, heq⟩
    exact hne (congrArg Prod.fst ((phiAffDiffeoA3.injective.comp (hInj_flipV CB hInjB)) heq))
  · change Disjoint (Set.range (capA j).disc.framing) (Set.range (capB l).disc.framing)
    rw [hcapA_range j, hcapB_range l, Set.disjoint_left]
    rintro _ ⟨z, hzA, rfl⟩ ⟨w, hwB, hEq⟩
    have hzw : w = z := phiAffDiffeoA3.injective hEq; subst hzw
    obtain ⟨hAB | hAB, _⟩ := hSepA w hzA
    · linarith [(hSepB w hwB).1]
    · linarith [(hSepB w hwB).2.1]

end UnitHandleGrope_A3

section UnitHandleLocalTorus_A3

open Filter

private lemma invPhiRad4D_torusThickMap_wide {θ φ v : Euc2} (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 5 / 4) :
    invPhiRad4D (torusThickMap θ φ v) = torusThickMap θ φ (flipV2 v) := by
  have hv1 : |v 1| < 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_lt hv
  have hpos : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hwn : ‖(1 + (1 / 4 : ℝ) * v 1) • φ‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    rw [norm_smul, Real.norm_of_nonneg hpos.le, hφ, mul_one]
  unfold invPhiRad4D torusThickMap
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  dsimp only
  rw [hwn, smul_smul]
  apply congrArg euc2ProdToEuc4; apply Prod.ext
  · rfl
  · change ((2 - (1 + 1 / 4 * v 1)) * (1 + 1 / 4 * v 1)⁻¹ * (1 + 1 / 4 * v 1)) • φ =
      (1 + 1 / 4 * -(v 1)) • φ
    congr 1; rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]; ring

private def xiFunA3 (r : ℝ) : ℝ :=
  r - (1 / 4 : ℝ) * Real.smoothTransition (8 * (3 / 4 - r))

private lemma xiFunA3_cd : ContDiff ℝ ∞ xiFunA3 :=
  contDiff_id.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id))))

private lemma xiFunA3_deriv (r : ℝ) :
    HasDerivAt xiFunA3 (1 + 2 * deriv Real.smoothTransition (8 * (3 / 4 - r))) r := by
  have h1 : HasDerivAt (fun x : ℝ => 8 * (3 / 4 - x)) (-8) r := by
    have h := ((hasDerivAt_const r (3 / 4 : ℝ)).sub (hasDerivAt_id r)).const_mul 8
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => (1 / 4 : ℝ) * Real.smoothTransition (8 * (3 / 4 - x)))
      (-(2 * deriv Real.smoothTransition (8 * (3 / 4 - r)))) r := by
    have h := (((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp r h1).const_mul (1 / 4 : ℝ)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
  exact (((hasDerivAt_id r).sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)

private lemma xiFunA3_deriv_ge_one (r : ℝ) : 1 ≤ deriv xiFunA3 r := by
  rw [(xiFunA3_deriv r).deriv]
  linarith [Real.smoothTransition.monotone.deriv_nonneg (x := 8 * (3 / 4 - r))]

private lemma xiFunA3_strictMono : StrictMono xiFunA3 :=
  strictMono_of_deriv_pos fun r => lt_of_lt_of_le zero_lt_one (xiFunA3_deriv_ge_one r)

private lemma xiFunA3_le_five_eighths {r : ℝ} (hr : r ≤ 5 / 8) : xiFunA3 r = r - 1 / 4 := by
  unfold xiFunA3; rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private lemma xiFunA3_ge_three_quarters {r : ℝ} (hr : 3 / 4 ≤ r) : xiFunA3 r = r := by
  unfold xiFunA3; rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]

private lemma xiFunA3_quarter : xiFunA3 (1 / 4) = 0 := by
  rw [xiFunA3_le_five_eighths (by norm_num)]; norm_num

private lemma xiFunA3_half : xiFunA3 (1 / 2) = 1 / 4 := by
  rw [xiFunA3_le_five_eighths (by norm_num)]; norm_num

private def mSlopeA3 : ℝ := epsGA3 / rInA3

private lemma mSlopeA3_pos : 0 < mSlopeA3 := div_pos epsGA3_pos rInA3_pos

private lemma mSlopeA3_le : mSlopeA3 ≤ 1 / 200 := by
  have hr0 : 25 * rInA3⁻¹ ≤ r0A3 := by
    unfold r0A3; linarith [inv_pos.mpr rBA3_pos]
  have hmul : epsGA3 * (25 * rInA3⁻¹) ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left hr0 epsGA3_pos.le).trans epsGA3_r0
  unfold mSlopeA3; rw [div_eq_mul_inv]; linarith

private def linTailA3 (x : ℝ) : ℝ := (1 / 8 : ℝ) * epsGA3 + mSlopeA3 * (1 / 4 - x)

private def cUA3 : ℝ := 1 - linTailA3 0

private lemma cUA3_gt : (3 / 4 : ℝ) < cUA3 := by
  unfold cUA3 linTailA3; linarith [epsGA3_le8, mSlopeA3_le]

private def uFunA3 (x : ℝ) : ℝ :=
  linTailA3 x + cUA3 * Real.smoothTransition (8 * (1 / 8 - x))

private lemma uFunA3_cd : ContDiff ℝ ∞ uFunA3 :=
  (contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_id))).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))))

private lemma uFunA3_deriv (x : ℝ) :
    HasDerivAt uFunA3 (-mSlopeA3 - 8 * cUA3 * deriv Real.smoothTransition (8 * (1 / 8 - x))) x := by
  have h1 : HasDerivAt linTailA3 (-mSlopeA3) x := by
    have h := (hasDerivAt_const x ((1 / 8 : ℝ) * epsGA3)).add
      (((hasDerivAt_const x (1 / 4 : ℝ)).sub (hasDerivAt_id x)).const_mul mSlopeA3)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [linTailA3])).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => 8 * (1 / 8 - t)) (-8) x := by
    have h := ((hasDerivAt_const x (1 / 8 : ℝ)).sub (hasDerivAt_id x)).const_mul 8
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ => cUA3 * Real.smoothTransition (8 * (1 / 8 - t)))
      (-(8 * cUA3 * deriv Real.smoothTransition (8 * (1 / 8 - x)))) x := by
    have h := (((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp x h2).const_mul cUA3
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
  exact ((h1.add h3).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)

private lemma uFunA3_deriv_le (x : ℝ) : deriv uFunA3 x ≤ -mSlopeA3 := by
  rw [(uFunA3_deriv x).deriv]
  nlinarith [Real.smoothTransition.monotone.deriv_nonneg (x := 8 * (1 / 8 - x)), cUA3_gt]

private lemma uFunA3_strictAnti : StrictAnti uFunA3 :=
  strictAnti_of_deriv_neg fun x => lt_of_le_of_lt (uFunA3_deriv_le x) (by linarith [mSlopeA3_pos])

private lemma uFunA3_nonpos {x : ℝ} (hx : x ≤ 0) : uFunA3 x = 1 - mSlopeA3 * x := by
  unfold uFunA3; rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  unfold cUA3 linTailA3; ring

private lemma uFunA3_zero : uFunA3 0 = 1 := by
  rw [uFunA3_nonpos le_rfl]; ring

private lemma uFunA3_ge_eighth {x : ℝ} (hx : 1 / 8 ≤ x) : uFunA3 x = linTailA3 x := by
  unfold uFunA3; rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

private lemma uFunA3_quarter : uFunA3 (1 / 4) = (1 / 8 : ℝ) * epsGA3 := by
  rw [uFunA3_ge_eighth (by norm_num)]; unfold linTailA3; ring

private lemma radReparam_bij_A3 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : Euc4} (hx0 : 0 < ‖euc4FstCLM x‖) (hfx : 0 < f ‖euc4FstCLM x‖)
    (hdf : deriv f ‖euc4FstCLM x‖ ≠ 0) :
    Bijective (fderiv ℝ (fun w : Euc4 =>
      euc2ProdToEuc4 ((f ‖euc4FstCLM w‖ * ‖euc4FstCLM w‖⁻¹) • euc4FstCLM w, euc4SndCLM w)) x) := by
  let r0 : ℝ := ‖euc4FstCLM x‖
  let F : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 ((f ‖euc4FstCLM w‖ * ‖euc4FstCLM w‖⁻¹) • euc4FstCLM w, euc4SndCLM w)
  have hsd : HasStrictDerivAt f (deriv f r0) r0 :=
    hf.contDiffAt.hasStrictDerivAt' ((hf.differentiable (by simp) r0).hasDerivAt) (by simp)
  let g := hsd.localInverse f (deriv f r0) r0 hdf
  let G : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 ((g ‖euc4FstCLM w‖ * ‖euc4FstCLM w‖⁻¹) • euc4FstCLM w, euc4SndCLM w)
  have hU_open : IsOpen {w : Euc4 | 0 < ‖euc4FstCLM w‖ ∧ 0 < f ‖euc4FstCLM w‖} :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      (isOpen_lt continuous_const (hf.continuous.comp euc4FstCLM.continuous.norm))
  have hEv : G ∘ F =ᶠ[𝓝 x] id := by
    filter_upwards [hU_open.mem_nhds ⟨hx0, hfx⟩,
      euc4FstCLM.continuous.norm.continuousAt (show {t | g (f t) = t} ∈ 𝓝 r0 from hsd.eventually_left_inverse hdf)] with w hw hgw
    have hFn : ‖euc4FstCLM (F w)‖ = f ‖euc4FstCLM w‖ := by
      dsimp only [F]; rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hw.2 (inv_pos.mpr hw.1)), mul_assoc, inv_mul_cancel₀ hw.1.ne', mul_one]
    change euc2ProdToEuc4 ((g ‖euc4FstCLM (F w)‖ * ‖euc4FstCLM (F w)‖⁻¹) • euc4FstCLM (F w), euc4SndCLM (F w)) = w
    rw [hFn, hgw]
    have hf1 : euc4FstCLM (F w) = (f ‖euc4FstCLM w‖ * ‖euc4FstCLM w‖⁻¹) • euc4FstCLM w := by
      dsimp only [F]; exact euc4FstCLM_euc2ProdToEuc4 _
    have hf2 : euc4SndCLM (F w) = euc4SndCLM w := by
      dsimp only [F]; exact euc4SndCLM_euc2ProdToEuc4 _
    rw [hf1, hf2, smul_smul]
    have hc : ‖euc4FstCLM w‖ * (f ‖euc4FstCLM w‖)⁻¹ * (f ‖euc4FstCLM w‖ * ‖euc4FstCLM w‖⁻¹) = 1 := by
      field_simp [hw.1.ne', hw.2.ne']
    rw [hc, one_smul]; exact euc2ProdToEuc4_euc4ToEuc2Prod w
  have hdnx : DifferentiableAt ℝ (fun w : Euc4 => ‖euc4FstCLM w‖) x :=
    ((contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp hx0)).comp x euc4FstCLM.contDiff.contDiffAt).differentiableAt (by simp)
  have hdiffF : DifferentiableAt ℝ F x :=
    euc2ProdToEuc4CLM.differentiableAt.comp x
      ((((hf.differentiable (by simp) _).comp x hdnx).mul (hdnx.inv hx0.ne')).smul euc4FstCLM.differentiableAt |>.prodMk
        euc4SndCLM.differentiableAt)
  have hFxn : ‖euc4FstCLM (F x)‖ = f r0 := by
    dsimp only [F, r0]; rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hfx (inv_pos.mpr hx0)), mul_assoc, inv_mul_cancel₀ hx0.ne', mul_one]
  have hdnFx : DifferentiableAt ℝ (fun w : Euc4 => ‖euc4FstCLM w‖) (F x) :=
    ((contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp (hFxn ▸ hfx))).comp _ euc4FstCLM.contDiff.contDiffAt).differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ g ‖euc4FstCLM (F x)‖ := by
    rw [hFxn]; exact (hsd.to_localInverse hdf).hasDerivAt.differentiableAt
  have hdiffG : DifferentiableAt ℝ G (F x) :=
    euc2ProdToEuc4CLM.differentiableAt.comp _
      (((hdg.comp (F x) hdnFx).mul (hdnFx.inv (hFxn ▸ hfx).ne')).smul euc4FstCLM.differentiableAt |>.prodMk
        euc4SndCLM.differentiableAt)
  exact bijective_fderiv_of_local_leftInverse_A3 hdiffF hdiffG hEv

private def radToUnitA3 (x : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((uFunA3 (xiFunA3 ‖euc4FstCLM x‖) * ‖euc4FstCLM x‖⁻¹) • euc4FstCLM x, euc4SndCLM x)

private def radToChordA3 (x : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((xiFunA3 ‖euc4FstCLM x‖ * ‖euc4FstCLM x‖⁻¹) • euc4FstCLM x, euc4SndCLM x)

private def torusChordDistSqA3 (z : Euc4) : ℝ :=
  ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2

private lemma torusChordDistSqA3_cont : ContinuousOn torusChordDistSqA3 torusThickOpenDom := by
  have h := contDiffOn_torusThickInv.continuousOn
  exact (((h.fst.sub continuousOn_const).norm.pow 2).add ((h.snd.fst.sub continuousOn_const).norm.pow 2))

private def uLocTorDomA3 : Set Euc4 :=
  {z : Euc4 | z ∈ torusThickOpenDom ∧ (3 / 16 : ℝ) ^ 2 < torusChordDistSqA3 z ∧ ‖torusThickInvV z‖ < 5 / 4}

private lemma isOpen_uLocTorDomA3 : IsOpen uLocTorDomA3 := by
  have h1 : IsOpen {z : Euc4 | z ∈ torusThickOpenDom ∧ (3 / 16 : ℝ) ^ 2 < torusChordDistSqA3 z} :=
    torusChordDistSqA3_cont.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_lt continuous_const continuous_id)
  have h2 : IsOpen {z : Euc4 | z ∈ torusThickOpenDom ∧ ‖torusThickInvV z‖ < 5 / 4} :=
    contDiffOn_torusThickInv.continuousOn.snd.snd.norm.isOpen_inter_preimage isOpen_torusThickOpenDom
      (isOpen_lt continuous_id continuous_const)
  convert h1.inter h2 using 1; ext z; simp [uLocTorDomA3]

private lemma torusThickInv_norm_one_A3 {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    ‖torusThickInvTheta z‖ = 1 ∧ ‖torusThickInvPhi z‖ = 1 := by
  have h1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have h2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  constructor
  · unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1), inv_mul_cancel₀ h1.ne']
  · unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2), inv_mul_cancel₀ h2.ne']

private lemma chordDistSq_lt_one_pos_A3 {z : Euc4} (hz : z ∈ torusThickOpenDom)
    (hd : torusChordDistSqA3 z < 1) :
    (1 / 2 : ℝ) < (torusThickInvTheta z) 0 ∧ (1 / 2 : ℝ) < (torusThickInvPhi z) 0 := by
  obtain ⟨hθ, hφ⟩ := torusThickInv_norm_one_A3 hz
  have hsq (a : Euc2) (ha : ‖a‖ = 1) : ‖a - torusBaseE0‖ ^ 2 = 2 - 2 * a 0 := by
    have hu : a 0 ^ 2 + a 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, ha]; norm_num
    rw [euc2_norm_sq_expand]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    linarith
  have hd1 : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 < 1 := by
    unfold torusChordDistSqA3 at hd; linarith [sq_nonneg ‖torusThickInvPhi z - torusBaseE0‖]
  have hd2 : ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < 1 := by
    unfold torusChordDistSqA3 at hd; linarith [sq_nonneg ‖torusThickInvTheta z - torusBaseE0‖]
  rw [hsq _ hθ] at hd1; rw [hsq _ hφ] at hd2
  exact ⟨by linarith, by linarith⟩

private lemma chord4DInvA3_props_A3 {z : Euc4} (hz : z ∈ torusThickOpenDom)
    (hd : torusChordDistSqA3 z < 1) (hv : ‖torusThickInvV z‖ < 5 / 4) :
    chord4DInvA3 z ∈ chordDomA3 ∧
    ‖euc4FstCLM (chord4DInvA3 z)‖ ^ 2 = torusChordDistSqA3 z ∧
    euc4SndCLM (chord4DInvA3 z) = torusThickInvV z ∧
    torusChordMap (chord4DInvA3 z) = z ∧
    ContDiffAt ℝ ∞ chord4DInvA3 z ∧
    Bijective (fderiv ℝ chord4DInvA3 z) := by
  obtain ⟨hθ, hφ⟩ := torusThickInv_norm_one_A3 hz
  obtain ⟨hθ0, hφ0⟩ := chordDistSq_lt_one_pos_A3 hz hd
  have hqsq : ‖euc4FstCLM (chord4DInvA3 z)‖ ^ 2 = torusChordDistSqA3 z := by
    have hsq1 : chordInv (torusThickInvTheta z) ^ 2 = ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 := by
      have hu : (torusThickInvTheta z) 0 ^ 2 + (torusThickInvTheta z) 1 ^ 2 = 1 := by
        rw [← euc2_norm_sq_expand, hθ]; norm_num
      have hpos : (0 : ℝ) < (1 + (torusThickInvTheta z) 0) / 2 := by linarith
      rw [chordInv, div_pow, Real.sq_sqrt hpos.le, euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      have h1 : (torusThickInvTheta z 0 - 1) ^ 2 + (torusThickInvTheta z 1) ^ 2 =
          2 * (1 - torusThickInvTheta z 0) := by
        linarith [show (torusThickInvTheta z 0 - 1) ^ 2 =
          torusThickInvTheta z 0 ^ 2 - 2 * torusThickInvTheta z 0 + 1 by ring]
      rw [h1, div_eq_iff hpos.ne']
      linarith [show 2 * (1 - torusThickInvTheta z 0) * ((1 + torusThickInvTheta z 0) / 2) =
        1 - torusThickInvTheta z 0 ^ 2 by ring]
    have hsq2 : chordInv (torusThickInvPhi z) ^ 2 = ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 := by
      have hu : (torusThickInvPhi z) 0 ^ 2 + (torusThickInvPhi z) 1 ^ 2 = 1 := by
        rw [← euc2_norm_sq_expand, hφ]; norm_num
      have hpos : (0 : ℝ) < (1 + (torusThickInvPhi z) 0) / 2 := by linarith
      rw [chordInv, div_pow, Real.sq_sqrt hpos.le, euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      have h1 : (torusThickInvPhi z 0 - 1) ^ 2 + (torusThickInvPhi z 1) ^ 2 =
          2 * (1 - torusThickInvPhi z 0) := by
        linarith [show (torusThickInvPhi z 0 - 1) ^ 2 =
          torusThickInvPhi z 0 ^ 2 - 2 * torusThickInvPhi z 0 + 1 by ring]
      rw [h1, div_eq_iff hpos.ne']
      linarith [show 2 * (1 - torusThickInvPhi z 0) * ((1 + torusThickInvPhi z 0) / 2) =
        1 - torusThickInvPhi z 0 ^ 2 by ring]
    unfold chord4DInvA3 torusChordDistSqA3
    rw [euc4FstCLM_euc2ProdToEuc4, euc2_norm_sq_expand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsq1, hsq2]
  have hq_lt1 : ‖euc4FstCLM (chord4DInvA3 z)‖ < 1 := by
    nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z))]
  have hv_eq : euc4SndCLM (chord4DInvA3 z) = torusThickInvV z := by
    unfold chord4DInvA3; exact euc4SndCLM_euc2ProdToEuc4 _
  have hmem : chord4DInvA3 z ∈ chordDomA3 := ⟨hq_lt1, by change ‖euc4SndCLM (chord4DInvA3 z)‖ < 3 / 2; rw [hv_eq]; linarith⟩
  have hright : torusChordMap (chord4DInvA3 z) = z := by
    have h1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have h2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
    unfold torusChordMap chord4DInvA3
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [chordS1_chordInv hθ (by linarith), chordS1_chordInv hφ (by linarith)]
    unfold torusThickMap torusThickInvV torusThickInvTheta torusThickInvPhi
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
    have hc1 : (1 + 1 / 4 * (4 * (‖(euc4ToEuc2Prod z).1‖ - 1))) * ‖(euc4ToEuc2Prod z).1‖⁻¹ = 1 := by
      field_simp [h1.ne']; ring
    have hc2 : (1 + 1 / 4 * (4 * (‖(euc4ToEuc2Prod z).2‖ - 1))) * ‖(euc4ToEuc2Prod z).2‖⁻¹ = 1 := by
      field_simp [h2.ne']; ring
    rw [hc1, hc2, one_smul, one_smul]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hInv := contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz)
  have hCdTheta : ContDiffAt ℝ ∞ (chordInv ∘ torusThickInvTheta) z :=
    (contDiffOn_chordInv.contDiffAt
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds
        (by linarith : -1 < torusThickInvTheta z 0))).comp z hInv.fst
  have hCdPhi : ContDiffAt ℝ ∞ (chordInv ∘ torusThickInvPhi) z :=
    (contDiffOn_chordInv.contDiffAt
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds
        (by linarith : -1 < torusThickInvPhi z 0))).comp z hInv.snd.fst
  have hCd : ContDiffAt ℝ ∞ chord4DInvA3 z :=
    euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
      (((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp z
        (contDiffAt_pi.mpr fun i => by fin_cases i; exact hCdTheta; exact hCdPhi)).prodMk hInv.snd.snd)
  have hBij : Bijective (fderiv ℝ chord4DInvA3 z) := by
    have hU_open : IsOpen {x : Euc4 | x ∈ torusThickOpenDom ∧ torusChordDistSqA3 x < 1 ∧ ‖torusThickInvV x‖ < 5 / 4} := by
      have h1 := torusChordDistSqA3_cont.isOpen_inter_preimage isOpen_torusThickOpenDom
        (isOpen_Iio (a := (1 : ℝ)))
      have h2 := contDiffOn_torusThickInv.continuousOn.snd.snd.norm.isOpen_inter_preimage isOpen_torusThickOpenDom
        (isOpen_Iio (a := (5 / 4 : ℝ)))
      convert h1.inter h2 using 1; ext x; simp
    have hL : torusChordMap ∘ chord4DInvA3 =ᶠ[𝓝 z] id := by
      filter_upwards [hU_open.mem_nhds ⟨hz, hd, hv⟩] with x hx
      obtain ⟨hxθ, hxφ⟩ := torusThickInv_norm_one_A3 hx.1
      obtain ⟨hxθ0, hxφ0⟩ := chordDistSq_lt_one_pos_A3 hx.1 hx.2.1
      have h1 : 0 < ‖(euc4ToEuc2Prod x).1‖ := by linarith [hx.1.1]
      have h2 : 0 < ‖(euc4ToEuc2Prod x).2‖ := by linarith [hx.1.2.2.1]
      change torusChordMap (chord4DInvA3 x) = x
      unfold torusChordMap chord4DInvA3; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [chordS1_chordInv hxθ (by linarith), chordS1_chordInv hxφ (by linarith)]
      unfold torusThickMap torusThickInvV torusThickInvTheta torusThickInvPhi
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
      have hc1 : (1 + 1 / 4 * (4 * (‖(euc4ToEuc2Prod x).1‖ - 1))) * ‖(euc4ToEuc2Prod x).1‖⁻¹ = 1 := by
        field_simp [h1.ne']; ring
      have hc2 : (1 + 1 / 4 * (4 * (‖(euc4ToEuc2Prod x).2‖ - 1))) * ‖(euc4ToEuc2Prod x).2‖⁻¹ = 1 := by
        field_simp [h2.ne']; ring
      rw [hc1, hc2, one_smul, one_smul]; exact euc2ProdToEuc4_euc4ToEuc2Prod x
    exact bijective_fderiv_of_local_leftInverse_A3 (hCd.differentiableAt (by simp))
      ((chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds hmem)).differentiableAt (by simp)) hL
  exact ⟨hmem, hqsq, hv_eq, hright, hCd, hBij⟩

private lemma torusThickInv_torusThickMap_A3 {θ φ v : Euc2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv
  have hp0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_le.mp hv0).1]
  have hp1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_le.mp hv1).1]
  have hn0 : ‖(1 + (1 / 4 : ℝ) * v 0) • θ‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    rw [norm_smul, Real.norm_of_nonneg hp0.le, hθ, mul_one]
  have hn1 : ‖(1 + (1 / 4 : ℝ) * v 1) • φ‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    rw [norm_smul, Real.norm_of_nonneg hp1.le, hφ, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · unfold torusThickInvTheta torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hn0, smul_smul, inv_mul_cancel₀ hp0.ne', one_smul]
  · unfold torusThickInvPhi torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hn1, smul_smul, inv_mul_cancel₀ hp1.ne', one_smul]
  · ext i; fin_cases i
    · change 4 * (‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ - 1) = v 0
      unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hn0]; ring
    · change 4 * (‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ - 1) = v 1
      unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hn1]; ring

private lemma torusChordDistSq_chordMap_A3 {w : Euc4} (hw : w ∈ chordDomA3) :
    torusChordDistSqA3 (torusChordMap w) = ‖euc4FstCLM w‖ ^ 2 := by
  have hcb := chordMap_bounds_A3 hw.1 hw.2
  have heq : euc2ProdToEuc4 (euc4FstCLM w, euc4SndCLM w) = w := euc2ProdToEuc4_euc4ToEuc2Prod w
  have hθ : torusThickInvTheta (torusChordMap w) = chordS1 (euc4FstCLM w 0) := by
    simpa only [heq] using hcb.2.1
  have hφ : torusThickInvPhi (torusChordMap w) = chordS1 (euc4FstCLM w 1) := by
    simpa only [heq] using hcb.2.2.1
  have hsq (t : ℝ) (ht : |t| < 1) : ‖chordS1 t - torusBaseE0‖ ^ 2 = t ^ 2 := by
    have hnu : ‖chordS1 t‖ = 1 := norm_chordS1 (by linarith)
    have h2 : chordS1 t 0 ^ 2 + chordS1 t 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hnu]; norm_num
    have h0 : chordS1 t 0 = 1 - t ^ 2 / 2 := rfl
    rw [h0] at h2
    rw [euc2_norm_sq_expand]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    rw [h0]
    have : (chordS1 t 1) ^ 2 = 1 - (1 - t ^ 2 / 2) ^ 2 := by linarith
    rw [this]; ring
  unfold torusChordDistSqA3
  rw [hθ, hφ,
    hsq _ ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4FstCLM w) 0).trans_lt hw.1),
    hsq _ ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4FstCLM w) 1).trans_lt hw.1),
    ← euc2_norm_sq_expand]

private lemma modelPuncturedTorus4D_sub_uLocTorDomA3 : modelPuncturedTorus4D ⊆ uLocTorDomA3 := by
  rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθφ, -⟩, rfl⟩
  have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hφ : ‖φ.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
  have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  have hDom := torusThickMap_mem_openDom hθ hφ hv
  have hInv := torusThickInv_torusThickMap_A3 hθ hφ hv
  refine ⟨hDom, ?_, ?_⟩
  · unfold torusChordDistSqA3; rw [hInv.1, hInv.2.1]
    have hge : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hθφ
    linarith
  · rw [hInv.2.2]; linarith

private def localTorusUnitA3 (z : Euc4) : Euc4 :=
  if torusChordDistSqA3 z < (7 / 8 : ℝ) ^ 2 then
    let w := chord4DInvA3 z
    if ‖euc4FstCLM w‖ < 1 / 2 then
      fUnitA3 (radToUnitA3 w)
    else
      torusMapUnitA3 (torusChordMap (radToChordA3 w))
  else
    torusMapUnitA3 z

private lemma overlap_unit_chord_A3 {w : Euc4} (hlo : 1 / 2 - rInA3 / 16 < ‖euc4FstCLM w‖)
    (hhi : ‖euc4FstCLM w‖ < 1 / 2 + rInA3 / 32) (hv : ‖euc4SndCLM w‖ < 5 / 4) :
    fUnitA3 (radToUnitA3 w) = torusMapUnitA3 (torusChordMap (radToChordA3 w)) := by
  have hr_le : rInA3 ≤ 1 / 1024 := by unfold rInA3; linarith [rBA3_le256]
  have hq0 : 0 < ‖euc4FstCLM w‖ := by linarith
  have hq58 : ‖euc4FstCLM w‖ ≤ 5 / 8 := by linarith
  have hxi : xiFunA3 ‖euc4FstCLM w‖ = ‖euc4FstCLM w‖ - 1 / 4 := xiFunA3_le_five_eighths hq58
  have hx_lo : 1 / 4 - rInA3 / 16 < xiFunA3 ‖euc4FstCLM w‖ := by linarith
  have hx_hi : xiFunA3 ‖euc4FstCLM w‖ < 1 / 4 + rInA3 / 32 := by linarith
  have hx_ge8 : 1 / 8 ≤ xiFunA3 ‖euc4FstCLM w‖ := by linarith
  have hu_eq : uFunA3 (xiFunA3 ‖euc4FstCLM w‖) =
      ((1 / 8 : ℝ) + (1 / 4 - xiFunA3 ‖euc4FstCLM w‖) / rInA3) * epsGA3 := by
    rw [uFunA3_ge_eighth hx_ge8]; unfold linTailA3 mSlopeA3; field_simp [rInA3_pos.ne']
  have hu_lo : (3 / 32 : ℝ) * epsGA3 < uFunA3 (xiFunA3 ‖euc4FstCLM w‖) := by
    rw [hu_eq]
    have h1 : -(1 / 32 : ℝ) < (1 / 4 - xiFunA3 ‖euc4FstCLM w‖) / rInA3 := by
      rw [lt_div_iff₀ rInA3_pos]; linarith
    nlinarith [epsGA3_pos]
  have hu_hi : uFunA3 (xiFunA3 ‖euc4FstCLM w‖) < (3 / 16 : ℝ) * epsGA3 := by
    rw [hu_eq]
    have h1 : (1 / 4 - xiFunA3 ‖euc4FstCLM w‖) / rInA3 < 1 / 16 := by
      rw [div_lt_iff₀ rInA3_pos]; linarith
    nlinarith [epsGA3_pos]
  have hru_norm : ‖euc4FstCLM (radToUnitA3 w)‖ = uFunA3 (xiFunA3 ‖euc4FstCLM w‖) := by
    unfold radToUnitA3
    rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by linarith [epsGA3_pos]) (inv_pos.mpr hq0)),
      mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]
  rw [fUnitA3_zone3 (by rw [hru_norm]; linarith [epsGA3_pos]) (by rw [hru_norm]; linarith [epsGA3_pos])]
  have hrad_eq : radMapA3 (radToUnitA3 w) = radToChordA3 w := by
    have ht_le : uFunA3 (xiFunA3 ‖euc4FstCLM w‖) / epsGA3 ≤ 1 / 4 := by
      rw [div_le_iff₀ epsGA3_pos]; linarith [epsGA3_pos]
    have hrho : rhoFunA3 (uFunA3 (xiFunA3 ‖euc4FstCLM w‖) / epsGA3) = xiFunA3 ‖euc4FstCLM w‖ := by
      rw [rhoFunA3_le_quarter ht_le, hu_eq, mul_div_cancel_right₀ _ epsGA3_pos.ne']
      unfold cRhoA3; field_simp [rInA3_pos.ne']; ring
    unfold radMapA3 radToUnitA3 radToChordA3
    rw [euc4FstCLM_euc2ProdToEuc4, euc4SndCLM_euc2ProdToEuc4]
    have hn : ‖(uFunA3 (xiFunA3 ‖euc4FstCLM w‖) * ‖euc4FstCLM w‖⁻¹) • euc4FstCLM w‖ = uFunA3 (xiFunA3 ‖euc4FstCLM w‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith [epsGA3_pos]) (inv_pos.mpr hq0)),
        mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]
    rw [hn, hrho, smul_smul]
    congr 1; apply Prod.ext
    · congr 1; field_simp [(by linarith [epsGA3_pos] : uFunA3 (xiFunA3 ‖euc4FstCLM w‖) ≠ 0), hq0.ne']
    · rfl
  have hrc_norm : ‖euc4FstCLM (radToChordA3 w)‖ = xiFunA3 ‖euc4FstCLM w‖ := by
    unfold radToChordA3
    rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by linarith) (inv_pos.mpr hq0)), mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]
  rw [hrad_eq, fColA3_outer (by rw [hrc_norm]; unfold rInA3 at hx_lo; linarith [rBA3_le256])]
  unfold gOuterA3
  rw [hrc_norm, alphaCA3_zero (by linarith), matMA3_zero]
  let c := chordPairA3 (euc4FstCLM (radToChordA3 w)) (by rw [hrc_norm]; unfold rInA3 at hx_hi; linarith [rBA3_le256])
  have hinv : invPhiRad4D (torusChordMap (radToChordA3 w)) =
      torusChordMap (euc2ProdToEuc4 (euc4FstCLM (radToChordA3 w), flipV2 (euc4SndCLM (radToChordA3 w)))) := by
    have h1 : torusChordMap (radToChordA3 w) = torusThickMap c.1.1 c.2.1 (euc4SndCLM (radToChordA3 w)) := by
      simp [torusChordMap, c, chordPairA3, euc4FstCLM, euc4SndCLM]
    have h2 : torusChordMap (euc2ProdToEuc4 (euc4FstCLM (radToChordA3 w), flipV2 (euc4SndCLM (radToChordA3 w)))) =
        torusThickMap c.1.1 c.2.1 (flipV2 (euc4SndCLM (radToChordA3 w))) := by
      simp [torusChordMap, c, chordPairA3, euc4FstCLM, euc4SndCLM]
    rw [h1, h2]
    exact invPhiRad4D_torusThickMap_wide (mem_sphere_zero_iff_norm.mp c.2.2) (by simpa [radToChordA3, euc4SndCLM] using hv)
  rw [show torusMapUnitA3 = phiAffDiffeoA3 ∘ invPhiRad4D from rfl, Function.comp_apply, hinv, phiAffDiffeoA3_apply]

private lemma localTorusUnitA3_zone1 {z : Euc4} (hz : z ∈ uLocTorDomA3)
    (hlo : torusChordDistSqA3 z < (1 / 2 + rInA3 / 32) ^ 2) :
    localTorusUnitA3 z = fUnitA3 (radToUnitA3 (chord4DInvA3 z)) := by
  have hlt78 : torusChordDistSqA3 z < (7 / 8 : ℝ) ^ 2 := by
    have : 1 / 2 + rInA3 / 32 < 7 / 8 := by unfold rInA3; linarith [rBA3_le256]
    nlinarith [rInA3_pos]
  obtain ⟨_, hqsq, hv_eq, _, _, _⟩ := chord4DInvA3_props_A3 hz.1 (by linarith) hz.2.2
  unfold localTorusUnitA3; rw [ite_eq_left_iff.mpr fun h => (h hlt78).elim]; dsimp only
  split_ifs with hlt
  · rfl
  · have hq_ge : 1 / 2 ≤ ‖euc4FstCLM (chord4DInvA3 z)‖ := not_lt.mp hlt
    have hq_lt : ‖euc4FstCLM (chord4DInvA3 z)‖ < 1 / 2 + rInA3 / 32 := by
      nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z)), rInA3_pos]
    exact (overlap_unit_chord_A3 (by linarith [rInA3_pos]) hq_lt (by rw [hv_eq]; exact hz.2.2)).symm

private lemma localTorusUnitA3_zone2 {z : Euc4} (hz : z ∈ uLocTorDomA3)
    (hlo : (1 / 2 - rInA3 / 16) ^ 2 < torusChordDistSqA3 z)
    (hhi : torusChordDistSqA3 z < (7 / 8 : ℝ) ^ 2) :
    localTorusUnitA3 z = torusMapUnitA3 (torusChordMap (radToChordA3 (chord4DInvA3 z))) := by
  obtain ⟨_, hqsq, hv_eq, _, _, _⟩ := chord4DInvA3_props_A3 hz.1 (by linarith) hz.2.2
  unfold localTorusUnitA3; rw [ite_eq_left_iff.mpr fun h => (h hhi).elim]; dsimp only
  split_ifs with hlt
  · have hq_gt : 1 / 2 - rInA3 / 16 < ‖euc4FstCLM (chord4DInvA3 z)‖ := by
      have hpos : 0 ≤ 1 / 2 - rInA3 / 16 := by unfold rInA3; linarith [rBA3_le256]
      nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z))]
    exact overlap_unit_chord_A3 hq_gt (by linarith [rInA3_pos]) (by rw [hv_eq]; exact hz.2.2)
  · rfl

private lemma localTorusUnitA3_zone3 {z : Euc4} (hz : z ∈ uLocTorDomA3)
    (hlo : (3 / 4 : ℝ) ^ 2 < torusChordDistSqA3 z) :
    localTorusUnitA3 z = torusMapUnitA3 z := by
  unfold localTorusUnitA3
  by_cases h78 : torusChordDistSqA3 z < (7 / 8 : ℝ) ^ 2
  · rw [ite_eq_left_iff.mpr fun h => (h h78).elim]; dsimp only
    obtain ⟨_, hqsq, _, hright, _, _⟩ := chord4DInvA3_props_A3 hz.1 (by linarith) hz.2.2
    have hq_ge : 3 / 4 ≤ ‖euc4FstCLM (chord4DInvA3 z)‖ := by
      nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z))]
    rw [ite_eq_right_iff.mpr fun h => by linarith]
    have hrc : radToChordA3 (chord4DInvA3 z) = chord4DInvA3 z := by
      unfold radToChordA3; rw [xiFunA3_ge_three_quarters hq_ge, mul_inv_cancel₀ (by linarith), one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod _
    rw [hrc, hright]
  · rw [ite_eq_right_iff.mpr fun h => (h78 h).elim]

private lemma localTorusUnitA3_cd_and_bij {z : Euc4} (hz : z ∈ uLocTorDomA3) :
    ContDiffAt ℝ ∞ localTorusUnitA3 z ∧ Bijective (fderiv ℝ localTorusUnitA3 z) := by
  by_cases h1 : torusChordDistSqA3 z < (1 / 2 + rInA3 / 32) ^ 2
  · have hOpen : IsOpen {x : Euc4 | x ∈ uLocTorDomA3 ∧ torusChordDistSqA3 x < (1 / 2 + rInA3 / 32) ^ 2} :=
      (torusChordDistSqA3_cont.mono (by exact fun _ hx => (by exact hx.1))).isOpen_inter_preimage isOpen_uLocTorDomA3
        (isOpen_lt continuous_id continuous_const)
    have hEv : localTorusUnitA3 =ᶠ[𝓝 z] (fUnitA3 ∘ radToUnitA3 ∘ chord4DInvA3) :=
      Filter.eventually_of_mem (hOpen.mem_nhds ⟨hz, h1⟩) fun x hx => localTorusUnitA3_zone1 hx.1 hx.2
    have hlt78 : torusChordDistSqA3 z < (7 / 8 : ℝ) ^ 2 := by
      have : 1 / 2 + rInA3 / 32 < 7 / 8 := by unfold rInA3; linarith [rBA3_le256]
      nlinarith [rInA3_pos]
    obtain ⟨_, hqsq, hv_eq, _, hCdInv, hBijInv⟩ := chord4DInvA3_props_A3 hz.1 (by linarith) hz.2.2
    have hq_lo : 3 / 16 < ‖euc4FstCLM (chord4DInvA3 z)‖ := by
      nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z)), hz.2.1]
    have hq_hi : ‖euc4FstCLM (chord4DInvA3 z)‖ < 1 / 2 + rInA3 / 32 := by
      nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z)), rInA3_pos]
    have hxi_lo : -(1 / 16 : ℝ) < xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖ := by
      rw [xiFunA3_le_five_eighths (by unfold rInA3 at hq_hi; linarith [rBA3_le256])]; linarith
    have hxi_hi : xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖ < 1 / 4 + rInA3 / 32 := by
      rw [xiFunA3_le_five_eighths (by unfold rInA3 at hq_hi; linarith [rBA3_le256])]; linarith
    have hu_lo : (3 / 32 : ℝ) * epsGA3 < uFunA3 (xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖) := by
      have hcmp := uFunA3_strictAnti hxi_hi
      have h8 : uFunA3 (1 / 4 + rInA3 / 32) = linTailA3 (1 / 4 + rInA3 / 32) :=
        uFunA3_ge_eighth (by linarith [rInA3_pos])
      rw [h8] at hcmp; unfold linTailA3 mSlopeA3 at hcmp
      have hval : (1 / 8 : ℝ) * epsGA3 + epsGA3 / rInA3 * (1 / 4 - (1 / 4 + rInA3 / 32)) = (3 / 32 : ℝ) * epsGA3 := by
        field_simp [rInA3_pos.ne']; ring
      linarith
    have hu_hi : uFunA3 (xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖) < 2 := by
      have hcmp := uFunA3_strictAnti hxi_lo
      have h16 : uFunA3 (-(1 / 16 : ℝ)) = 1 - mSlopeA3 * (-(1 / 16 : ℝ)) := uFunA3_nonpos (by norm_num)
      rw [h16] at hcmp; linarith [mSlopeA3_le]
    have hru_mem : radToUnitA3 (chord4DInvA3 z) ∈ uUnitDomA3 := by
      have hru_n : ‖euc4FstCLM (radToUnitA3 (chord4DInvA3 z))‖ = uFunA3 (xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖) := by
        unfold radToUnitA3; rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (by linarith [epsGA3_pos]) (inv_pos.mpr (by linarith))),
          mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
      refine ⟨by rw [hru_n]; linarith [epsGA3_pos], by rw [hru_n]; exact hu_hi, ?_⟩
      unfold radToUnitA3; rw [euc4SndCLM_euc2ProdToEuc4, hv_eq]; exact hz.2.2
    have hCdRad : ContDiffAt ℝ ∞ radToUnitA3 (chord4DInvA3 z) := by
      have hn : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4FstCLM w‖) (chord4DInvA3 z) :=
        (contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith))).comp _ euc4FstCLM.contDiff.contDiffAt
      exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _
        ((((uFunA3_cd.comp xiFunA3_cd).contDiffAt.comp _ hn).mul (hn.inv (by linarith))).smul
          euc4FstCLM.contDiff.contDiffAt |>.prodMk euc4SndCLM.contDiff.contDiffAt)
    have hBijRad : Bijective (fderiv ℝ radToUnitA3 (chord4DInvA3 z)) := by
      apply radReparam_bij_A3 (uFunA3_cd.comp xiFunA3_cd) (by linarith)
        (show 0 < uFunA3 (xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖) by linarith [epsGA3_pos])
      have hd : HasDerivAt (uFunA3 ∘ xiFunA3) (deriv uFunA3 (xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖) *
          deriv xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖) ‖euc4FstCLM (chord4DInvA3 z)‖ :=
        (uFunA3_cd.differentiable (by simp) _).hasDerivAt.comp _ (xiFunA3_cd.differentiable (by simp) _).hasDerivAt
      rw [hd.deriv]
      exact mul_ne_zero (ne_of_lt (lt_of_le_of_lt (uFunA3_deriv_le _) (by linarith [mSlopeA3_pos])))
        (ne_of_gt (lt_of_lt_of_le zero_lt_one (xiFunA3_deriv_ge_one _)))
    have hCdF : ContDiffAt ℝ ∞ fUnitA3 (radToUnitA3 (chord4DInvA3 z)) :=
      fUnitA3_cd.contDiffAt (isOpen_uUnitDomA3.mem_nhds hru_mem)
    have hBijF : Bijective (fderiv ℝ fUnitA3 (radToUnitA3 (chord4DInvA3 z))) := fUnitA3_bij hru_mem
    refine ⟨(hCdF.comp z (hCdRad.comp z hCdInv)).congr_of_eventuallyEq hEv, ?_⟩
    rw [hEv.fderiv_eq, fderiv_comp z (hCdF.differentiableAt (by simp))
        ((hCdRad.differentiableAt (by simp)).comp z (hCdInv.differentiableAt (by simp))),
      fderiv_comp z (hCdRad.differentiableAt (by simp)) (hCdInv.differentiableAt (by simp))]
    exact hBijF.comp (hBijRad.comp hBijInv)
  · by_cases h2 : torusChordDistSqA3 z < (7 / 8 : ℝ) ^ 2
    · have hlo : (1 / 2 - rInA3 / 16) ^ 2 < torusChordDistSqA3 z := by
        have hlt : 1 / 2 - rInA3 / 16 < 1 / 2 + rInA3 / 32 := by linarith [rInA3_pos]
        have hnn : 0 ≤ 1 / 2 - rInA3 / 16 := by unfold rInA3; linarith [rBA3_le256]
        nlinarith [not_lt.mp h1]
      have hOpen : IsOpen {x : Euc4 | x ∈ uLocTorDomA3 ∧ (1 / 2 - rInA3 / 16) ^ 2 < torusChordDistSqA3 x ∧
          torusChordDistSqA3 x < (7 / 8 : ℝ) ^ 2} := by
        have ha := (torusChordDistSqA3_cont.mono (by exact fun _ hx => (by exact hx.1))).isOpen_inter_preimage isOpen_uLocTorDomA3
          (isOpen_Ioi (a := (1 / 2 - rInA3 / 16) ^ 2))
        have hb := (torusChordDistSqA3_cont.mono (by exact fun _ hx => (by exact hx.1))).isOpen_inter_preimage isOpen_uLocTorDomA3
          (isOpen_Iio (a := (7 / 8 : ℝ) ^ 2))
        convert ha.inter hb using 1; ext x; simp
      have hEv : localTorusUnitA3 =ᶠ[𝓝 z] (torusMapUnitA3 ∘ torusChordMap ∘ radToChordA3 ∘ chord4DInvA3) :=
        Filter.eventually_of_mem (hOpen.mem_nhds ⟨hz, hlo, h2⟩) fun x hx =>
          localTorusUnitA3_zone2 hx.1 hx.2.1 hx.2.2
      obtain ⟨_, hqsq, hv_eq, _, hCdInv, hBijInv⟩ := chord4DInvA3_props_A3 hz.1 (by linarith) hz.2.2
      have hq_lo : 1 / 2 - rInA3 / 16 < ‖euc4FstCLM (chord4DInvA3 z)‖ := by
        have hnn : 0 ≤ 1 / 2 - rInA3 / 16 := by unfold rInA3; linarith [rBA3_le256]
        nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z))]
      have hq_hi : ‖euc4FstCLM (chord4DInvA3 z)‖ < 7 / 8 := by
        nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z))]
      have hxi_lo : 0 < xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖ := by
        have hlt := xiFunA3_strictMono (show (1 / 4 : ℝ) < ‖euc4FstCLM (chord4DInvA3 z)‖ by unfold rInA3 at hq_lo; linarith [rBA3_le256])
        rwa [xiFunA3_quarter] at hlt
      have hxi_hi : xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖ < 7 / 8 := by
        have hlt := xiFunA3_strictMono hq_hi
        have h78' : xiFunA3 (7 / 8) = 7 / 8 := xiFunA3_ge_three_quarters (by norm_num)
        rwa [h78'] at hlt
      have hrc_mem : radToChordA3 (chord4DInvA3 z) ∈ chordDomA3 := by
        have hrc_n : ‖euc4FstCLM (radToChordA3 (chord4DInvA3 z))‖ = xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖ := by
          unfold radToChordA3; rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_of_pos (mul_pos hxi_lo (inv_pos.mpr (by unfold rInA3 at hq_lo; linarith [rBA3_le256]))),
            mul_assoc, inv_mul_cancel₀ (by unfold rInA3 at hq_lo; linarith [rBA3_le256]), mul_one]
        refine ⟨by rw [hrc_n]; linarith, ?_⟩
        change ‖euc4SndCLM (radToChordA3 (chord4DInvA3 z))‖ < 3 / 2
        unfold radToChordA3; rw [euc4SndCLM_euc2ProdToEuc4, hv_eq]; linarith [hz.2.2]
      have hCdRad : ContDiffAt ℝ ∞ radToChordA3 (chord4DInvA3 z) := by
        have hq0 : 0 < ‖euc4FstCLM (chord4DInvA3 z)‖ := by unfold rInA3 at hq_lo; linarith [rBA3_le256]
        have hn : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4FstCLM w‖) (chord4DInvA3 z) :=
          (contDiffAt_norm ℝ (norm_pos_iff.mp hq0)).comp _ euc4FstCLM.contDiff.contDiffAt
        exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _
          (((xiFunA3_cd.contDiffAt.comp _ hn).mul (hn.inv hq0.ne')).smul
            euc4FstCLM.contDiff.contDiffAt |>.prodMk euc4SndCLM.contDiff.contDiffAt)
      have hBijRad : Bijective (fderiv ℝ radToChordA3 (chord4DInvA3 z)) :=
        radReparam_bij_A3 xiFunA3_cd (by unfold rInA3 at hq_lo; linarith [rBA3_le256]) hxi_lo
          (ne_of_gt (lt_of_lt_of_le zero_lt_one (xiFunA3_deriv_ge_one _)))
      have hCdCh : ContDiffAt ℝ ∞ torusChordMap (radToChordA3 (chord4DInvA3 z)) :=
        chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds hrc_mem)
      have hBijCh : Bijective (fderiv ℝ torusChordMap (radToChordA3 (chord4DInvA3 z))) :=
        chordMap_bijective_fderiv_A3 _ hrc_mem
      have hTorDom : torusChordMap (radToChordA3 (chord4DInvA3 z)) ∈ torusThickOpenDom := by
        have h := (chordMap_bounds_A3 hrc_mem.1 hrc_mem.2).1
        rwa [show euc2ProdToEuc4 (euc4FstCLM (radToChordA3 (chord4DInvA3 z)),
            euc4SndCLM (radToChordA3 (chord4DInvA3 z))) = radToChordA3 (chord4DInvA3 z) from
          euc2ProdToEuc4_euc4ToEuc2Prod _] at h
      have hCdTor : ContDiffAt ℝ ∞ torusMapUnitA3 (torusChordMap (radToChordA3 (chord4DInvA3 z))) :=
        contMDiffAt_iff_contDiffAt.mp (torusMapUnitA3_cd.contMDiffAt (isOpen_torusThickOpenDom.mem_nhds hTorDom))
      have hBijTor : Bijective (fderiv ℝ torusMapUnitA3 (torusChordMap (radToChordA3 (chord4DInvA3 z)))) := by
        simpa [chartAt_self_eq] using torusMapUnitA3_bij _ hTorDom
      refine ⟨(hCdTor.comp z (hCdCh.comp z (hCdRad.comp z hCdInv))).congr_of_eventuallyEq hEv, ?_⟩
      have hdInv := hCdInv.differentiableAt (by simp)
      have hdRad := hCdRad.differentiableAt (by simp)
      have hdCh := hCdCh.differentiableAt (by simp)
      have hdTor := hCdTor.differentiableAt (by simp)
      have hd1 : DifferentiableAt ℝ (radToChordA3 ∘ chord4DInvA3) z := hdRad.comp z hdInv
      have hd2 : DifferentiableAt ℝ (torusChordMap ∘ (radToChordA3 ∘ chord4DInvA3)) z := hdCh.comp z hd1
      rw [hEv.fderiv_eq, fderiv_comp z hdTor hd2, fderiv_comp z hdCh hd1, fderiv_comp z hdRad hdInv]
      exact hBijTor.comp (hBijCh.comp (hBijRad.comp hBijInv))
    · have hlo : (3 / 4 : ℝ) ^ 2 < torusChordDistSqA3 z := by nlinarith [not_lt.mp h2]
      have hOpen : IsOpen {x : Euc4 | x ∈ uLocTorDomA3 ∧ (3 / 4 : ℝ) ^ 2 < torusChordDistSqA3 x} :=
        (torusChordDistSqA3_cont.mono (by exact fun _ hx => (by exact hx.1))).isOpen_inter_preimage isOpen_uLocTorDomA3
          (isOpen_lt continuous_const continuous_id)
      have hEv : localTorusUnitA3 =ᶠ[𝓝 z] torusMapUnitA3 :=
        Filter.eventually_of_mem (hOpen.mem_nhds ⟨hz, hlo⟩) fun x hx => localTorusUnitA3_zone3 hx.1 hx.2
      have hCdTor : ContDiffAt ℝ ∞ torusMapUnitA3 z :=
        contMDiffAt_iff_contDiffAt.mp (torusMapUnitA3_cd.contMDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1))
      have hBijTor : Bijective (fderiv ℝ torusMapUnitA3 z) := by
        simpa [chartAt_self_eq] using torusMapUnitA3_bij _ hz.1
      exact ⟨hCdTor.congr_of_eventuallyEq hEv, by rw [hEv.fderiv_eq]; exact hBijTor⟩

private lemma localTorusUnitA3_image_eq :
    localTorusUnitA3 '' modelPuncturedTorus4D =
      fUnitA3 '' (handleToEuc4 '' pBaseUnitA3) ∪ torusMapUnitA3 '' modelPuncturedTorus4D := by
  ext y; constructor
  · rintro ⟨z, hzT, rfl⟩
    have hzDom := modelPuncturedTorus4D_sub_uLocTorDomA3 hzT
    rcases hzT with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθφ, -⟩, rfl⟩
    have hθ := mem_sphere_zero_iff_norm.mp θ.2
    have hφ := mem_sphere_zero_iff_norm.mp φ.2
    have hv := mem_closedBall_zero_iff.mp v.2
    have hInv := torusThickInv_torusThickMap_A3 hθ hφ hv
    by_cases h78 : torusChordDistSqA3 (torusThickMap θ.1 φ.1 v.1) < (7 / 8 : ℝ) ^ 2
    · obtain ⟨_, hqsq, hv_eq, _, _, _⟩ := chord4DInvA3_props_A3 hzDom.1 (by linarith) hzDom.2.2
      have hq_ge4 : 1 / 4 ≤ ‖euc4FstCLM (chord4DInvA3 (torusThickMap θ.1 φ.1 v.1))‖ := by
        have hge : (1 / 4 : ℝ) ^ 2 ≤ torusChordDistSqA3 (torusThickMap θ.1 φ.1 v.1) := by
          unfold torusChordDistSqA3; rw [hInv.1, hInv.2.1]
          have hθφ' : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hθφ
          linarith
        nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 (torusThickMap θ.1 φ.1 v.1)))]
      unfold localTorusUnitA3; rw [ite_eq_left_iff.mpr fun h => (h h78).elim]; dsimp only
      split_ifs with hhalf
      · left
        have hxi_lo : 0 ≤ xiFunA3 ‖euc4FstCLM (chord4DInvA3 (torusThickMap θ.1 φ.1 v.1))‖ := by
          rw [xiFunA3_le_five_eighths (by linarith)]; linarith
        have hxi_hi : xiFunA3 ‖euc4FstCLM (chord4DInvA3 (torusThickMap θ.1 φ.1 v.1))‖ < 1 / 4 := by
          rw [xiFunA3_le_five_eighths (by linarith)]; linarith
        have hu_lo : (1 / 8 : ℝ) * epsGA3 < uFunA3 (xiFunA3 ‖euc4FstCLM (chord4DInvA3 (torusThickMap θ.1 φ.1 v.1))‖) := by
          rw [← uFunA3_quarter]; exact uFunA3_strictAnti hxi_hi
        have hu_hi : uFunA3 (xiFunA3 ‖euc4FstCLM (chord4DInvA3 (torusThickMap θ.1 φ.1 v.1))‖) ≤ 1 := by
          rw [← uFunA3_zero]; exact uFunA3_strictAnti.antitone hxi_lo
        let w := chord4DInvA3 (torusThickMap θ.1 φ.1 v.1)
        let u1 : Euc2 := (uFunA3 (xiFunA3 ‖euc4FstCLM w‖) * ‖euc4FstCLM w‖⁻¹) • euc4FstCLM w
        have hu1_n : ‖u1‖ = uFunA3 (xiFunA3 ‖euc4FstCLM w‖) := by
          dsimp only [u1]; rw [norm_smul, Real.norm_eq_abs,
            abs_of_pos (mul_pos (by linarith [epsGA3_pos]) (inv_pos.mpr (by linarith))),
            mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
        let p : StandardHandle := (⟨u1, mem_closedBall_zero_iff.mpr (hu1_n.le.trans hu_hi)⟩,
          ⟨euc4SndCLM w, mem_closedBall_zero_iff.mpr (by rw [hv_eq, hInv.2.2]; exact hv)⟩)
        exact ⟨handleToEuc4 p, ⟨p, fun _ => by change (1 / 8 : ℝ) * epsGA3 ≤ ‖u1 - 0‖; rw [sub_zero, hu1_n]; exact hu_lo.le, rfl⟩, rfl⟩
      · right
        let w := chord4DInvA3 (torusThickMap θ.1 φ.1 v.1)
        have hq_ge : 1 / 2 ≤ ‖euc4FstCLM w‖ := not_lt.mp hhalf
        have hq_lt : ‖euc4FstCLM w‖ < 7 / 8 := by nlinarith [norm_nonneg (euc4FstCLM w)]
        have hxi_ge : 1 / 4 ≤ xiFunA3 ‖euc4FstCLM w‖ := by
          rw [← xiFunA3_half]; exact xiFunA3_strictMono.monotone hq_ge
        have hxi_lt : xiFunA3 ‖euc4FstCLM w‖ < 7 / 8 := by
          rw [← xiFunA3_ge_three_quarters (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8)]; exact xiFunA3_strictMono hq_lt
        have hrc_n : ‖euc4FstCLM (radToChordA3 w)‖ = xiFunA3 ‖euc4FstCLM w‖ := by
          unfold radToChordA3; rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_of_pos (mul_pos (by linarith) (inv_pos.mpr (by linarith))),
            mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
        refine ⟨torusChordMap (radToChordA3 w), ?_, rfl⟩
        have hmem := (chordMap_model_iff_A3 (q := euc4FstCLM (radToChordA3 w)) (by rw [hrc_n]; linarith)
          ⟨euc4SndCLM (radToChordA3 w), mem_closedBall_zero_iff.mpr (by unfold radToChordA3; rw [euc4SndCLM_euc2ProdToEuc4, hv_eq, hInv.2.2]; exact hv)⟩).mpr (by rw [hrc_n]; exact hxi_ge)
        rwa [show euc2ProdToEuc4 (euc4FstCLM (radToChordA3 w), euc4SndCLM (radToChordA3 w)) = radToChordA3 w from
          euc2ProdToEuc4_euc4ToEuc2Prod _] at hmem
    · right; unfold localTorusUnitA3; rw [ite_eq_right_iff.mpr fun h => (h78 h).elim]
      exact ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨hθφ, trivial⟩, rfl⟩, rfl⟩
  · rintro (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨z, hzT, rfl⟩)
    · have hp_lo : (1 / 8 : ℝ) * epsGA3 ≤ ‖(p.1 : Euc2)‖ := by simpa [pBaseUnitA3] using hp 0
      have hp_hi : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
      have hmem : ‖(p.1 : Euc2)‖ ∈ Set.Icc (uFunA3 (1 / 4)) (uFunA3 0) := by
        rw [uFunA3_quarter, uFunA3_zero]; exact ⟨hp_lo, hp_hi⟩
      obtain ⟨x, ⟨hx0, hx4⟩, hux⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 4)
        uFunA3_cd.continuous.continuousOn hmem
      have hr_lo : 1 / 4 ≤ x + 1 / 4 := by linarith
      have hr_hi : x + 1 / 4 ≤ 1 / 2 := by linarith
      let q : Euc2 := ((x + 1 / 4) * ‖(p.1 : Euc2)‖⁻¹) • (p.1 : Euc2)
      have hq_n : ‖q‖ = x + 1 / 4 := by
        dsimp only [q]; rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (by linarith) (inv_pos.mpr (by linarith [epsGA3_pos]))),
          mul_assoc, inv_mul_cancel₀ (by linarith [epsGA3_pos]), mul_one]
      let w := euc2ProdToEuc4 (q, p.2.1)
      have hw_dom : w ∈ chordDomA3 := ⟨by rw [euc4FstCLM_euc2ProdToEuc4, hq_n]; linarith,
        by rw [euc4SndCLM_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]⟩
      have hz_T : torusChordMap w ∈ modelPuncturedTorus4D :=
        (chordMap_model_iff_A3 (by rw [hq_n]; linarith) p.2).mpr (by rw [hq_n]; exact hr_lo)
      have hz_dom := modelPuncturedTorus4D_sub_uLocTorDomA3 hz_T
      have hInv := chordMap_leftInverse_A3 w hw_dom
      have hdist : torusChordDistSqA3 (torusChordMap w) < (1 / 2 + rInA3 / 32) ^ 2 := by
        rw [torusChordDistSq_chordMap_A3 hw_dom, euc4FstCLM_euc2ProdToEuc4, hq_n]
        nlinarith [rInA3_pos]
      refine ⟨torusChordMap w, hz_T, ?_⟩
      rw [localTorusUnitA3_zone1 hz_dom hdist, hInv]
      congr 1; unfold radToUnitA3 handleToEuc4
      rw [euc4FstCLM_euc2ProdToEuc4, euc4SndCLM_euc2ProdToEuc4, hq_n,
        xiFunA3_le_five_eighths (by linarith), show x + 1 / 4 - 1 / 4 = x by ring, hux]
      dsimp only [q]; rw [smul_smul]
      have hc : ‖(p.1 : Euc2)‖ * (x + 1 / 4)⁻¹ * ((x + 1 / 4) * ‖(p.1 : Euc2)‖⁻¹) = 1 := by
        field_simp [(by linarith [epsGA3_pos] : ‖(p.1 : Euc2)‖ ≠ 0), (by linarith : x + 1 / 4 ≠ 0)]
      rw [hc, one_smul]
    · have hzDom := modelPuncturedTorus4D_sub_uLocTorDomA3 hzT
      by_cases h34 : (3 / 4 : ℝ) ^ 2 < torusChordDistSqA3 z
      · exact ⟨z, hzT, localTorusUnitA3_zone3 hzDom h34⟩
      · obtain ⟨_, hqsq, hv_eq, hright, _, _⟩ := chord4DInvA3_props_A3 hzDom.1 (by linarith) hzDom.2.2
        have hq_ge4 : 1 / 4 ≤ ‖euc4FstCLM (chord4DInvA3 z)‖ := by
          rcases hzT with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθφ, -⟩, rfl⟩
          have hInv := torusThickInv_torusThickMap_A3 (mem_sphere_zero_iff_norm.mp θ.2)
            (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
          have hge : (1 / 4 : ℝ) ^ 2 ≤ torusChordDistSqA3 (torusThickMap θ.1 φ.1 v.1) := by
            unfold torusChordDistSqA3; rw [hInv.1, hInv.2.1]
            have hθφ' : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hθφ
            linarith
          nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 (torusThickMap θ.1 φ.1 v.1)))]
        have hq_le34 : ‖euc4FstCLM (chord4DInvA3 z)‖ ≤ 3 / 4 := by
          nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z)), not_lt.mp h34]
        have hmem : ‖euc4FstCLM (chord4DInvA3 z)‖ ∈ Set.Icc (xiFunA3 (1 / 2)) (xiFunA3 (3 / 4)) := by
          rw [xiFunA3_half, xiFunA3_ge_three_quarters le_rfl]; exact ⟨hq_ge4, hq_le34⟩
        obtain ⟨r, ⟨hr1, hr2⟩, hxr⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
          xiFunA3_cd.continuous.continuousOn hmem
        let w0 := chord4DInvA3 z
        let q1 : Euc2 := (r * ‖euc4FstCLM w0‖⁻¹) • euc4FstCLM w0
        have hq1_n : ‖q1‖ = r := by
          dsimp only [q1]; rw [norm_smul, Real.norm_eq_abs,
            abs_of_pos (mul_pos (by linarith) (inv_pos.mpr (by linarith))),
            mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
        let w1 := euc2ProdToEuc4 (q1, euc4SndCLM w0)
        have hw1_dom : w1 ∈ chordDomA3 := ⟨by rw [euc4FstCLM_euc2ProdToEuc4, hq1_n]; linarith,
          by rw [euc4SndCLM_euc2ProdToEuc4, hv_eq]; linarith [hzDom.2.2]⟩
        have hv0_le : ‖euc4SndCLM w0‖ ≤ 1 := by
          rcases hzT with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
          rw [hv_eq, (torusThickInv_torusThickMap_A3 (mem_sphere_zero_iff_norm.mp θ.2)
            (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.2]
          exact mem_closedBall_zero_iff.mp v.2
        have hz1_T : torusChordMap w1 ∈ modelPuncturedTorus4D :=
          (chordMap_model_iff_A3 (by rw [hq1_n]; linarith) ⟨euc4SndCLM w0, mem_closedBall_zero_iff.mpr hv0_le⟩).mpr
            (by rw [hq1_n]; linarith)
        have hz1_dom := modelPuncturedTorus4D_sub_uLocTorDomA3 hz1_T
        have hInv1 := chordMap_leftInverse_A3 w1 hw1_dom
        have hdist1 : torusChordDistSqA3 (torusChordMap w1) = r ^ 2 := by
          rw [torusChordDistSq_chordMap_A3 hw1_dom, euc4FstCLM_euc2ProdToEuc4, hq1_n]
        refine ⟨torusChordMap w1, hz1_T, ?_⟩
        rw [localTorusUnitA3_zone2 hz1_dom (by
            rw [hdist1]
            have hnn : 0 ≤ 1 / 2 - rInA3 / 16 := by unfold rInA3; linarith [rBA3_le256]
            nlinarith [rInA3_pos, hr1])
          (by rw [hdist1]; nlinarith), hInv1]
        have hrc : radToChordA3 w1 = w0 := by
          unfold radToChordA3; dsimp only [w1]
          rw [euc4FstCLM_euc2ProdToEuc4, euc4SndCLM_euc2ProdToEuc4, hq1_n, hxr]
          dsimp only [q1]; rw [smul_smul]
          have hc : ‖euc4FstCLM w0‖ * r⁻¹ * (r * ‖euc4FstCLM w0‖⁻¹) = 1 := by
            field_simp [(by linarith : ‖euc4FstCLM w0‖ ≠ 0), (by linarith : r ≠ 0)]
          rw [hc, one_smul]; exact euc2ProdToEuc4_euc4ToEuc2Prod w0
        rw [hrc, hright]

private lemma localTorusUnitA3_inT_cross_false {z₁ z₂ : Euc4} (hd₁ : z₁ ∈ uLocTorDomA3)
    (h1 : (1 / 2 : ℝ) ^ 2 ≤ torusChordDistSqA3 z₁)
    (h78₁ : torusChordDistSqA3 z₁ < (7 / 8 : ℝ) ^ 2)
    (h78₂ : ¬ torusChordDistSqA3 z₂ < (7 / 8 : ℝ) ^ 2)
    (hEq : torusChordMap (radToChordA3 (chord4DInvA3 z₁)) = z₂) : False := by
  obtain ⟨_, hq1, hv1, _, _, _⟩ := chord4DInvA3_props_A3 hd₁.1 (by linarith) hd₁.2.2
  have hq1_ge : 1 / 2 ≤ ‖euc4FstCLM (chord4DInvA3 z₁)‖ :=
    le_of_sq_le_sq (by rw [hq1]; exact h1) (norm_nonneg _)
  have hq1_lt : ‖euc4FstCLM (chord4DInvA3 z₁)‖ < 7 / 8 := by
    by_contra h; push Not at h
    have hsq : (7 / 8 : ℝ) ^ 2 ≤ ‖euc4FstCLM (chord4DInvA3 z₁)‖ ^ 2 := by nlinarith
    linarith
  have hxi1_lt : xiFunA3 ‖euc4FstCLM (chord4DInvA3 z₁)‖ < 7 / 8 := by
    rw [← xiFunA3_ge_three_quarters (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8)]; exact xiFunA3_strictMono hq1_lt
  have hxi1_pos : 0 < xiFunA3 ‖euc4FstCLM (chord4DInvA3 z₁)‖ := by
    have h := xiFunA3_strictMono (show (1 / 4 : ℝ) < ‖euc4FstCLM (chord4DInvA3 z₁)‖ by linarith)
    rwa [xiFunA3_quarter] at h
  have hrc1_n : ‖euc4FstCLM (radToChordA3 (chord4DInvA3 z₁))‖ = xiFunA3 ‖euc4FstCLM (chord4DInvA3 z₁)‖ := by
    unfold radToChordA3; rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hxi1_pos (inv_pos.mpr (by linarith))),
      mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
  have hrc1_dom : radToChordA3 (chord4DInvA3 z₁) ∈ chordDomA3 :=
    ⟨by rw [hrc1_n]; linarith,
      by unfold radToChordA3; rw [euc4SndCLM_euc2ProdToEuc4, hv1]; linarith [hd₁.2.2]⟩
  have hd2_lt : torusChordDistSqA3 z₂ < (7 / 8 : ℝ) ^ 2 := by
    rw [← hEq, torusChordDistSq_chordMap_A3 hrc1_dom, hrc1_n]
    exact sq_lt_sq' (by linarith) hxi1_lt
  exact h78₂ hd2_lt

private lemma localTorusUnitA3_inT_both78 {z₁ z₂ : Euc4} (hd₁ : z₁ ∈ uLocTorDomA3) (hd₂ : z₂ ∈ uLocTorDomA3)
    (h1 : (1 / 2 : ℝ) ^ 2 ≤ torusChordDistSqA3 z₁) (h2 : (1 / 2 : ℝ) ^ 2 ≤ torusChordDistSqA3 z₂)
    (h78₁ : torusChordDistSqA3 z₁ < (7 / 8 : ℝ) ^ 2) (h78₂ : torusChordDistSqA3 z₂ < (7 / 8 : ℝ) ^ 2)
    (hz'Eq : torusChordMap (radToChordA3 (chord4DInvA3 z₁)) =
      torusChordMap (radToChordA3 (chord4DInvA3 z₂))) : z₁ = z₂ := by
  obtain ⟨_, hq1, hv1, hr1, _, _⟩ := chord4DInvA3_props_A3 hd₁.1 (by linarith) hd₁.2.2
  obtain ⟨_, hq2, hv2, hr2, _, _⟩ := chord4DInvA3_props_A3 hd₂.1 (by linarith) hd₂.2.2
  have hq1_ge : 1 / 2 ≤ ‖euc4FstCLM (chord4DInvA3 z₁)‖ :=
    le_of_sq_le_sq (by rw [hq1]; exact h1) (norm_nonneg _)
  have hq2_ge : 1 / 2 ≤ ‖euc4FstCLM (chord4DInvA3 z₂)‖ :=
    le_of_sq_le_sq (by rw [hq2]; exact h2) (norm_nonneg _)
  have hq1_lt : ‖euc4FstCLM (chord4DInvA3 z₁)‖ < 7 / 8 := by
    by_contra h; push Not at h
    have hsq : (7 / 8 : ℝ) ^ 2 ≤ ‖euc4FstCLM (chord4DInvA3 z₁)‖ ^ 2 := by nlinarith
    linarith
  have hq2_lt : ‖euc4FstCLM (chord4DInvA3 z₂)‖ < 7 / 8 := by
    by_contra h; push Not at h
    have hsq : (7 / 8 : ℝ) ^ 2 ≤ ‖euc4FstCLM (chord4DInvA3 z₂)‖ ^ 2 := by nlinarith
    linarith
  have hxi1_lo : 0 < xiFunA3 ‖euc4FstCLM (chord4DInvA3 z₁)‖ := by
    have h := xiFunA3_strictMono (show (1 / 4 : ℝ) < ‖euc4FstCLM (chord4DInvA3 z₁)‖ by linarith); rwa [xiFunA3_quarter] at h
  have hxi2_lo : 0 < xiFunA3 ‖euc4FstCLM (chord4DInvA3 z₂)‖ := by
    have h := xiFunA3_strictMono (show (1 / 4 : ℝ) < ‖euc4FstCLM (chord4DInvA3 z₂)‖ by linarith); rwa [xiFunA3_quarter] at h
  have hxi1_lt : xiFunA3 ‖euc4FstCLM (chord4DInvA3 z₁)‖ < 7 / 8 := by
    rw [← xiFunA3_ge_three_quarters (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8)]; exact xiFunA3_strictMono hq1_lt
  have hxi2_lt : xiFunA3 ‖euc4FstCLM (chord4DInvA3 z₂)‖ < 7 / 8 := by
    rw [← xiFunA3_ge_three_quarters (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8)]; exact xiFunA3_strictMono hq2_lt
  have hrc1_dom : radToChordA3 (chord4DInvA3 z₁) ∈ chordDomA3 := by
    refine ⟨?_, by unfold radToChordA3; rw [euc4SndCLM_euc2ProdToEuc4, hv1]; linarith [hd₁.2.2]⟩
    unfold radToChordA3; rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hxi1_lo (inv_pos.mpr (by linarith))), mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]; linarith
  have hrc2_dom : radToChordA3 (chord4DInvA3 z₂) ∈ chordDomA3 := by
    refine ⟨?_, by unfold radToChordA3; rw [euc4SndCLM_euc2ProdToEuc4, hv2]; linarith [hd₂.2.2]⟩
    unfold radToChordA3; rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hxi2_lo (inv_pos.mpr (by linarith))), mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]; linarith
  have hrcEq := (chordMap_leftInverse_A3 _ hrc1_dom).symm.trans ((congrArg chord4DInvA3 hz'Eq).trans (chordMap_leftInverse_A3 _ hrc2_dom))
  have hxiEq : xiFunA3 ‖euc4FstCLM (chord4DInvA3 z₁)‖ = xiFunA3 ‖euc4FstCLM (chord4DInvA3 z₂)‖ := by
    have h := congrArg (fun x => ‖euc4FstCLM x‖) hrcEq
    unfold radToChordA3 at h
    rw [euc4FstCLM_euc2ProdToEuc4, euc4FstCLM_euc2ProdToEuc4, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos hxi1_lo (inv_pos.mpr (by linarith))), abs_of_pos (mul_pos hxi2_lo (inv_pos.mpr (by linarith))),
      mul_assoc, mul_assoc, inv_mul_cancel₀ (by linarith), inv_mul_cancel₀ (by linarith), mul_one, mul_one] at h
    exact h
  have hnorm_eq : ‖euc4FstCLM (chord4DInvA3 z₁)‖ = ‖euc4FstCLM (chord4DInvA3 z₂)‖ := xiFunA3_strictMono.injective hxiEq
  have hfst : euc4FstCLM (chord4DInvA3 z₁) = euc4FstCLM (chord4DInvA3 z₂) := by
    have h := congrArg euc4FstCLM hrcEq
    unfold radToChordA3 at h; rw [euc4FstCLM_euc2ProdToEuc4, euc4FstCLM_euc2ProdToEuc4, hnorm_eq] at h
    exact smul_right_injective Euc2 (mul_ne_zero hxi2_lo.ne' (inv_ne_zero (by linarith))) h
  have hsnd : euc4SndCLM (chord4DInvA3 z₁) = euc4SndCLM (chord4DInvA3 z₂) := by
    have h := congrArg euc4SndCLM hrcEq
    unfold radToChordA3 at h; rwa [euc4SndCLM_euc2ProdToEuc4, euc4SndCLM_euc2ProdToEuc4] at h
  have hwEq : chord4DInvA3 z₁ = chord4DInvA3 z₂ :=
    (euc2ProdToEuc4_euc4ToEuc2Prod _).symm.trans ((congrArg euc2ProdToEuc4 (Prod.ext hfst hsnd)).trans (euc2ProdToEuc4_euc4ToEuc2Prod _))
  exact hr1.symm.trans ((congrArg torusChordMap hwEq).trans hr2)

private lemma localTorusUnitA3_inj : InjOn localTorusUnitA3 modelPuncturedTorus4D := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have hd₁ := modelPuncturedTorus4D_sub_uLocTorDomA3 hz₁
  have hd₂ := modelPuncturedTorus4D_sub_uLocTorDomA3 hz₂
  have hge4 : ∀ z ∈ modelPuncturedTorus4D, (1 / 4 : ℝ) ^ 2 ≤ torusChordDistSqA3 z ∧ ‖torusThickInvV z‖ ≤ 1 := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθφ, -⟩, rfl⟩
    have hInv := torusThickInv_torusThickMap_A3 (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
    refine ⟨?_, by rw [hInv.2.2]; exact mem_closedBall_zero_iff.mp v.2⟩
    unfold torusChordDistSqA3; rw [hInv.1, hInv.2.1]
    have hθφ' : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hθφ
    linarith
  have hInU : ∀ z ∈ modelPuncturedTorus4D, torusChordDistSqA3 z < (1 / 2 : ℝ) ^ 2 →
      ∃ p : StandardHandle, p ∈ pBaseUnitA3 ∧ (1 / 8 : ℝ) * epsGA3 < ‖(p.1 : Euc2)‖ ∧
        radToUnitA3 (chord4DInvA3 z) = handleToEuc4 p ∧ localTorusUnitA3 z = fUnitA3 (handleToEuc4 p) := by
    intro z hz hlt
    have hd := modelPuncturedTorus4D_sub_uLocTorDomA3 hz
    obtain ⟨_, hqsq, hv_eq, _, _, _⟩ := chord4DInvA3_props_A3 hd.1 (by linarith) hd.2.2
    have hq_lo : 1 / 4 ≤ ‖euc4FstCLM (chord4DInvA3 z)‖ := by nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z)), (hge4 z hz).1]
    have hq_hi : ‖euc4FstCLM (chord4DInvA3 z)‖ < 1 / 2 := by nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z))]
    have hxi_lo : 0 ≤ xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖ := by rw [xiFunA3_le_five_eighths (by linarith)]; linarith
    have hxi_hi : xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖ < 1 / 4 := by rw [xiFunA3_le_five_eighths (by linarith)]; linarith
    have hu_lo : (1 / 8 : ℝ) * epsGA3 < uFunA3 (xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖) := by
      rw [← uFunA3_quarter]; exact uFunA3_strictAnti hxi_hi
    have hu_hi : uFunA3 (xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖) ≤ 1 := by
      rw [← uFunA3_zero]; exact uFunA3_strictAnti.antitone hxi_lo
    let w := chord4DInvA3 z
    let u1 : Euc2 := (uFunA3 (xiFunA3 ‖euc4FstCLM w‖) * ‖euc4FstCLM w‖⁻¹) • euc4FstCLM w
    have hu1_n : ‖u1‖ = uFunA3 (xiFunA3 ‖euc4FstCLM w‖) := by
      dsimp only [u1]; rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (by linarith [epsGA3_pos]) (inv_pos.mpr (by linarith))),
        mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
    let p : StandardHandle := (⟨u1, mem_closedBall_zero_iff.mpr (hu1_n.le.trans hu_hi)⟩,
      ⟨euc4SndCLM w, mem_closedBall_zero_iff.mpr (by rw [hv_eq]; exact (hge4 z hz).2)⟩)
    refine ⟨p, fun _ => by change (1 / 8 : ℝ) * epsGA3 ≤ ‖u1 - 0‖; rw [sub_zero, hu1_n]; exact hu_lo.le,
      by change (1 / 8 : ℝ) * epsGA3 < ‖u1‖; rw [hu1_n]; exact hu_lo, rfl, ?_⟩
    rw [localTorusUnitA3_zone1 hd (by nlinarith [rInA3_pos])]; rfl
  have hInT : ∀ z ∈ modelPuncturedTorus4D, (1 / 2 : ℝ) ^ 2 ≤ torusChordDistSqA3 z →
      ∃ z' ∈ modelPuncturedTorus4D, localTorusUnitA3 z = torusMapUnitA3 z' ∧
        (torusChordDistSqA3 z < (7 / 8 : ℝ) ^ 2 → z' = torusChordMap (radToChordA3 (chord4DInvA3 z))) ∧
        ((7 / 8 : ℝ) ^ 2 ≤ torusChordDistSqA3 z → z' = z) := by
    intro z hz hge
    have hd := modelPuncturedTorus4D_sub_uLocTorDomA3 hz
    by_cases h78 : torusChordDistSqA3 z < (7 / 8 : ℝ) ^ 2
    · obtain ⟨_, hqsq, hv_eq, _, _, _⟩ := chord4DInvA3_props_A3 hd.1 (by linarith) hd.2.2
      have hq_ge : 1 / 2 ≤ ‖euc4FstCLM (chord4DInvA3 z)‖ := by nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z))]
      have hq_lt : ‖euc4FstCLM (chord4DInvA3 z)‖ < 7 / 8 := by nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z))]
      have hxi_ge : 1 / 4 ≤ xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖ := by rw [← xiFunA3_half]; exact xiFunA3_strictMono.monotone hq_ge
      have hxi_lt : xiFunA3 ‖euc4FstCLM (chord4DInvA3 z)‖ < 7 / 8 := by
        rw [← xiFunA3_ge_three_quarters (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8)]; exact xiFunA3_strictMono hq_lt
      let w := chord4DInvA3 z
      have hrc_n : ‖euc4FstCLM (radToChordA3 w)‖ = xiFunA3 ‖euc4FstCLM w‖ := by
        unfold radToChordA3; rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (by linarith) (inv_pos.mpr (by linarith))), mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
      have hmem : torusChordMap (radToChordA3 w) ∈ modelPuncturedTorus4D := by
        have h := (chordMap_model_iff_A3 (q := euc4FstCLM (radToChordA3 w)) (by rw [hrc_n]; linarith)
          ⟨euc4SndCLM (radToChordA3 w), mem_closedBall_zero_iff.mpr (by unfold radToChordA3; rw [euc4SndCLM_euc2ProdToEuc4, hv_eq]; exact (hge4 z hz).2)⟩).mpr (by rw [hrc_n]; exact hxi_ge)
        rwa [show euc2ProdToEuc4 (euc4FstCLM (radToChordA3 w), euc4SndCLM (radToChordA3 w)) = radToChordA3 w from euc2ProdToEuc4_euc4ToEuc2Prod _] at h
      refine ⟨torusChordMap (radToChordA3 w), hmem, ?_, fun _ => rfl, fun h => (not_lt.mpr h h78).elim⟩
      unfold localTorusUnitA3
      rw [ite_eq_left_iff.mpr fun h => (h h78).elim, ite_eq_right_iff.mpr fun h => (not_lt.mpr hq_ge h).elim]
    · refine ⟨z, hz, ?_, fun h => (h78 h).elim, fun _ => rfl⟩
      unfold localTorusUnitA3; rw [ite_eq_right_iff.mpr fun h => (h78 h).elim]
  by_cases h1 : torusChordDistSqA3 z₁ < (1 / 2 : ℝ) ^ 2 <;> by_cases h2 : torusChordDistSqA3 z₂ < (1 / 2 : ℝ) ^ 2
  · obtain ⟨p₁, hp₁, _, hru₁, he₁⟩ := hInU z₁ hz₁ h1
    obtain ⟨p₂, hp₂, _, hru₂, he₂⟩ := hInU z₂ hz₂ h2
    rw [he₁, he₂] at hEq
    have hpEq := fUnitA3_inj ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩ hEq
    rw [← hru₁, ← hru₂] at hpEq
    obtain ⟨_, hq1, _, hr1, _, _⟩ := chord4DInvA3_props_A3 hd₁.1 (by linarith) hd₁.2.2
    obtain ⟨_, hq2, _, hr2, _, _⟩ := chord4DInvA3_props_A3 hd₂.1 (by linarith) hd₂.2.2
    have hq1_pos : 0 < ‖euc4FstCLM (chord4DInvA3 z₁)‖ := by nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z₁)), (hge4 z₁ hz₁).1]
    have hq2_pos : 0 < ‖euc4FstCLM (chord4DInvA3 z₂)‖ := by nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z₂)), (hge4 z₂ hz₂).1]
    have hu1_pos : 0 < uFunA3 (xiFunA3 ‖euc4FstCLM (chord4DInvA3 z₁)‖) := by
      have : ‖euc4FstCLM (chord4DInvA3 z₁)‖ < 1 / 2 := by nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z₁))]
      have hlt := uFunA3_strictAnti (show xiFunA3 ‖euc4FstCLM (chord4DInvA3 z₁)‖ < 1 / 4 by rw [xiFunA3_le_five_eighths (by linarith)]; linarith)
      rw [uFunA3_quarter] at hlt; linarith [epsGA3_pos]
    have hu2_pos : 0 < uFunA3 (xiFunA3 ‖euc4FstCLM (chord4DInvA3 z₂)‖) := by
      have : ‖euc4FstCLM (chord4DInvA3 z₂)‖ < 1 / 2 := by nlinarith [norm_nonneg (euc4FstCLM (chord4DInvA3 z₂))]
      have hlt := uFunA3_strictAnti (show xiFunA3 ‖euc4FstCLM (chord4DInvA3 z₂)‖ < 1 / 4 by rw [xiFunA3_le_five_eighths (by linarith)]; linarith)
      rw [uFunA3_quarter] at hlt; linarith [epsGA3_pos]
    have hn_eq : uFunA3 (xiFunA3 ‖euc4FstCLM (chord4DInvA3 z₁)‖) = uFunA3 (xiFunA3 ‖euc4FstCLM (chord4DInvA3 z₂)‖) := by
      have h := congrArg (fun x => ‖euc4FstCLM x‖) hpEq
      unfold radToUnitA3 at h
      rw [euc4FstCLM_euc2ProdToEuc4, euc4FstCLM_euc2ProdToEuc4, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (mul_pos hu1_pos (inv_pos.mpr hq1_pos)), abs_of_pos (mul_pos hu2_pos (inv_pos.mpr hq2_pos)),
        mul_assoc, mul_assoc, inv_mul_cancel₀ hq1_pos.ne', inv_mul_cancel₀ hq2_pos.ne', mul_one, mul_one] at h
      exact h
    have hnorm_eq : ‖euc4FstCLM (chord4DInvA3 z₁)‖ = ‖euc4FstCLM (chord4DInvA3 z₂)‖ :=
      xiFunA3_strictMono.injective (uFunA3_strictAnti.injective hn_eq)
    have hfst : euc4FstCLM (chord4DInvA3 z₁) = euc4FstCLM (chord4DInvA3 z₂) := by
      have h := congrArg euc4FstCLM hpEq
      unfold radToUnitA3 at h; rw [euc4FstCLM_euc2ProdToEuc4, euc4FstCLM_euc2ProdToEuc4, hnorm_eq] at h
      exact smul_right_injective Euc2 (mul_ne_zero hu2_pos.ne' (inv_ne_zero hq2_pos.ne')) h
    have hsnd : euc4SndCLM (chord4DInvA3 z₁) = euc4SndCLM (chord4DInvA3 z₂) := by
      have h := congrArg euc4SndCLM hpEq
      unfold radToUnitA3 at h; rwa [euc4SndCLM_euc2ProdToEuc4, euc4SndCLM_euc2ProdToEuc4] at h
    have hwEq : chord4DInvA3 z₁ = chord4DInvA3 z₂ :=
      (euc2ProdToEuc4_euc4ToEuc2Prod _).symm.trans ((congrArg euc2ProdToEuc4 (Prod.ext hfst hsnd)).trans (euc2ProdToEuc4_euc4ToEuc2Prod _))
    exact hr1.symm.trans ((congrArg torusChordMap hwEq).trans hr2)
  · exfalso
    obtain ⟨p₁, hp₁, hgt₁, _, he₁⟩ := hInU z₁ hz₁ h1
    obtain ⟨z₂', hz₂', he₂, _, _⟩ := hInT z₂ hz₂ (not_lt.mp h2)
    have hInter : fUnitA3 (handleToEuc4 p₁) ∈ (fUnitA3 '' (handleToEuc4 '' pBaseUnitA3)) ∩ (torusMapUnitA3 '' modelPuncturedTorus4D) :=
      ⟨⟨handleToEuc4 p₁, ⟨p₁, hp₁, rfl⟩, rfl⟩, ⟨z₂', hz₂', he₂.symm.trans (hEq.symm.trans he₁)⟩⟩
    rw [base_inter_torus_unitA3] at hInter
    rcases hInter with ⟨_, ⟨q, hq, rfl⟩, hfq⟩
    have hpq := isEmbedding_handleToEuc4.injective (fUnitA3_inj ⟨q, fun _ => by simpa using hq.ge, rfl⟩ ⟨p₁, hp₁, rfl⟩ hfq)
    subst hpq; change ‖(q.1 : Euc2) - 0‖ = (1 / 8 : ℝ) * epsGA3 at hq; rw [sub_zero] at hq; linarith
  · exfalso
    obtain ⟨z₁', hz₁', he₁, _, _⟩ := hInT z₁ hz₁ (not_lt.mp h1)
    obtain ⟨p₂, hp₂, hgt₂, _, he₂⟩ := hInU z₂ hz₂ h2
    have hInter : fUnitA3 (handleToEuc4 p₂) ∈ (fUnitA3 '' (handleToEuc4 '' pBaseUnitA3)) ∩ (torusMapUnitA3 '' modelPuncturedTorus4D) :=
      ⟨⟨handleToEuc4 p₂, ⟨p₂, hp₂, rfl⟩, rfl⟩, ⟨z₁', hz₁', he₁.symm.trans (hEq.trans he₂)⟩⟩
    rw [base_inter_torus_unitA3] at hInter
    rcases hInter with ⟨_, ⟨q, hq, rfl⟩, hfq⟩
    have hpq := isEmbedding_handleToEuc4.injective (fUnitA3_inj ⟨q, fun _ => by simpa using hq.ge, rfl⟩ ⟨p₂, hp₂, rfl⟩ hfq)
    subst hpq; change ‖(q.1 : Euc2) - 0‖ = (1 / 8 : ℝ) * epsGA3 at hq; rw [sub_zero] at hq; linarith
  · obtain ⟨z₁', hz₁', he₁, ha₁, hb₁⟩ := hInT z₁ hz₁ (not_lt.mp h1)
    obtain ⟨z₂', hz₂', he₂, ha₂, hb₂⟩ := hInT z₂ hz₂ (not_lt.mp h2)
    rw [he₁, he₂] at hEq
    have hz'Eq : z₁' = z₂' := torusMapUnitA3_inj hz₁' hz₂' hEq
    by_cases h78₁ : torusChordDistSqA3 z₁ < (7 / 8 : ℝ) ^ 2 <;> by_cases h78₂ : torusChordDistSqA3 z₂ < (7 / 8 : ℝ) ^ 2
    · rw [ha₁ h78₁, ha₂ h78₂] at hz'Eq
      exact localTorusUnitA3_inT_both78 hd₁ hd₂ (not_lt.mp h1) (not_lt.mp h2) h78₁ h78₂ hz'Eq
    · rw [ha₁ h78₁, hb₂ (not_lt.mp h78₂)] at hz'Eq
      exact (localTorusUnitA3_inT_cross_false hd₁ (not_lt.mp h1) h78₁ h78₂ hz'Eq).elim
    · rw [hb₁ (not_lt.mp h78₁), ha₂ h78₂] at hz'Eq
      exact (localTorusUnitA3_inT_cross_false hd₂ (not_lt.mp h2) h78₂ h78₁ hz'Eq.symm).elim
    · rw [hb₁ (not_lt.mp h78₁), hb₂ (not_lt.mp h78₂)] at hz'Eq; exact hz'Eq

private lemma localTorusUnitA3_seam_glue (p : attachingRegion) :
    localTorusUnitA3 (torusThickMap
      (genusOneSeamHomeomorphA3 ⟨p.1.1.1, p.2⟩).1.1.1
      (genusOneSeamHomeomorphA3 ⟨p.1.1.1, p.2⟩).1.2.1
      p.1.2.1) = handleToEuc4 p.1 := by
  let w : Euc4 := euc2ProdToEuc4 ((1 / 4 : ℝ) • p.1.1.1, p.1.2.1)
  have hw_n : ‖euc4FstCLM w‖ = 1 / 4 := by
    dsimp only [w]; rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      mem_sphere_zero_iff_norm.mp p.2, mul_one]
  have hw_dom : w ∈ chordDomA3 :=
    ⟨by rw [hw_n]; norm_num, by dsimp only [w]; rw [euc4SndCLM_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2.2]⟩
  have hS : torusThickMap (genusOneSeamHomeomorphA3 ⟨p.1.1.1, p.2⟩).1.1.1
      (genusOneSeamHomeomorphA3 ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1 = torusChordMap w := by
    change torusThickMap (chordS1 ((1 / 4 : ℝ) * p.1.1.1 0)) (chordS1 ((1 / 4 : ℝ) * p.1.1.1 1)) p.1.2.1 = _
    simp [torusChordMap, w, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
  rw [hS]
  have hq_n : ‖(1 / 4 : ℝ) • p.1.1.1‖ = 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2, mul_one]
  have hzT : torusChordMap w ∈ modelPuncturedTorus4D :=
    (chordMap_model_iff_A3 (q := (1 / 4 : ℝ) • p.1.1.1) (by rw [hq_n]; norm_num) p.1.2).mpr
      (by rw [hq_n])
  have hzDom := modelPuncturedTorus4D_sub_uLocTorDomA3 hzT
  have hInv := chordMap_leftInverse_A3 w hw_dom
  have hdist : torusChordDistSqA3 (torusChordMap w) < (1 / 2 + rInA3 / 32) ^ 2 := by
    rw [torusChordDistSq_chordMap_A3 hw_dom, hw_n]
    nlinarith [rInA3_pos]
  rw [localTorusUnitA3_zone1 hzDom hdist, hInv]
  have hru : radToUnitA3 w = handleToEuc4 p.1 := by
    unfold radToUnitA3 handleToEuc4
    rw [hw_n, xiFunA3_quarter, uFunA3_zero]
    dsimp only [w]; rw [euc4FstCLM_euc2ProdToEuc4, euc4SndCLM_euc2ProdToEuc4, smul_smul]
    norm_num
  rw [hru, fUnitA3_zone1 (by rw [euc4FstCLM_handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]; linarith [epsGA3_le8])]
  unfold fThinA3; rw [euc4FstCLM_handleToEuc4, euc4SndCLM_handleToEuc4, mem_sphere_zero_iff_norm.mp p.2,
    thetaFunA3_eq_one (by norm_num), one_smul]; rfl

private lemma localTorusUnitA3_seam_open (p : StandardHandle)
    (hp1 : ‖(p.1 : Euc2)‖ = 1) (hp2 : (p.2 : Euc2) ∈ OpenD2) :
    ∃ W : Set Euc4, IsOpen W ∧ handleToEuc4 p ∈ W ∧
      W ⊆ {z : Euc4 | 1 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1} ∪
          (localTorusUnitA3 '' modelPuncturedTorus4DInt) ∪
          handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2)‖ = 1} ∩
            {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2}) := by
  let W : Set Euc4 := {z : Euc4 | 3 / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  refine ⟨W, (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const),
    ⟨by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith,
     by unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_ball_zero_iff.mp hp2⟩, ?_⟩
  rintro z ⟨hz1, hz2⟩
  rcases lt_trichotomy 1 ‖(euc4ToEuc2Prod z).1‖ with hgt | heq | hlt
  · exact Or.inl (Or.inl ⟨hgt, hz2⟩)
  · refine Or.inr ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr heq.symm.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2.le⟩),
      ⟨heq.symm, mem_ball_zero_iff.mpr hz2⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  · left; right
    have hmem : ‖(euc4ToEuc2Prod z).1‖ ∈ Set.Icc (uFunA3 (1 / 4)) (uFunA3 0) := by
      rw [uFunA3_quarter, uFunA3_zero]; exact ⟨by linarith [epsGA3_le8], hlt.le⟩
    obtain ⟨x, ⟨hx0, hx4⟩, hux⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 4)
      uFunA3_cd.continuous.continuousOn hmem
    have hx_pos : 0 < x := by
      rcases lt_or_eq_of_le hx0 with h | rfl
      · exact h
      · rw [uFunA3_zero] at hux; linarith
    have hx_lt4 : x < 1 / 4 := by
      rcases lt_or_eq_of_le hx4 with h | rfl
      · exact h
      · rw [uFunA3_quarter] at hux; linarith [epsGA3_le8]
    let q : Euc2 := ((x + 1 / 4) * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1
    have hq_n : ‖q‖ = x + 1 / 4 := by
      dsimp only [q]; rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (by linarith) (inv_pos.mpr (by linarith))),
        mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
    let w := euc2ProdToEuc4 (q, (euc4ToEuc2Prod z).2)
    have hw_dom : w ∈ chordDomA3 := ⟨by rw [euc4FstCLM_euc2ProdToEuc4, hq_n]; linarith,
      by rw [euc4SndCLM_euc2ProdToEuc4]; linarith⟩
    have hzInt : torusChordMap w ∈ modelPuncturedTorus4DInt :=
      chordMap_mem_modelInt_A3 (by rw [hq_n]; linarith) (by rw [hq_n]; linarith)
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2.le⟩ (mem_ball_zero_iff.mpr hz2)
    have hzT : torusChordMap w ∈ modelPuncturedTorus4D :=
      (chordMap_model_iff_A3 (by rw [hq_n]; linarith) ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2.le⟩).mpr
        (by rw [hq_n]; linarith)
    have hzDom := modelPuncturedTorus4D_sub_uLocTorDomA3 hzT
    have hInv := chordMap_leftInverse_A3 w hw_dom
    have hdist : torusChordDistSqA3 (torusChordMap w) < (1 / 2 + rInA3 / 32) ^ 2 := by
      rw [torusChordDistSq_chordMap_A3 hw_dom, euc4FstCLM_euc2ProdToEuc4, hq_n]
      nlinarith [rInA3_pos]
    refine ⟨torusChordMap w, hzInt, ?_⟩
    rw [localTorusUnitA3_zone1 hzDom hdist, hInv]
    have hru : radToUnitA3 w = z := by
      unfold radToUnitA3; dsimp only [w]
      rw [euc4FstCLM_euc2ProdToEuc4, euc4SndCLM_euc2ProdToEuc4, hq_n,
        xiFunA3_le_five_eighths (by linarith), show x + 1 / 4 - 1 / 4 = x by ring, hux]
      dsimp only [q]; rw [smul_smul]
      have hc : ‖(euc4ToEuc2Prod z).1‖ * (x + 1 / 4)⁻¹ * ((x + 1 / 4) * ‖(euc4ToEuc2Prod z).1‖⁻¹) = 1 := by
        field_simp [(by linarith : ‖(euc4ToEuc2Prod z).1‖ ≠ 0), (by linarith : x + 1 / 4 ≠ 0)]
      rw [hc, one_smul]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [hru, fUnitA3_zone1 (by change (7 / 8 : ℝ) * epsGA3 < ‖(euc4ToEuc2Prod z).1‖; linarith [epsGA3_le8])]
    unfold fThinA3; rw [thetaFunA3_eq_one (by change 3 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖; linarith), one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z

private lemma localTorusUnitA3_eq_torusMap_on_basis (p : attachingRegion) :
    localTorusUnitA3 (torusBasisAMap p) = torusMapUnitA3 (torusBasisAMap p) ∧
    localTorusUnitA3 (torusBasisBMap p) = torusMapUnitA3 (torusBasisBMap p) := by
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * p.1.2.1 0) := by
    have h0 : |p.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hsq : ((1 / 8 : ℝ) * p.1.2.1 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_abs (p.1.2.1 0), abs_nonneg (p.1.2.1 0)]
    linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * p.1.2.1 0)]
  let uRot : Euc2 := rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0
  have huRot_n : ‖uRot‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have huRot0 : uRot 0 < 0 := by
    simp only [uRot, rotAngle2D, torusAntiE0, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, sub_zero, mul_neg_one]; linarith
  have huRot_d : 1 < ‖uRot - torusBaseE0‖ ^ 2 := by
    have hu : uRot 0 ^ 2 + uRot 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, huRot_n]; norm_num
    rw [euc2_norm_sq_expand]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    linarith
  constructor
  · have hA_mem : torusBasisAMap p ∈ modelPuncturedTorus4D :=
      ⟨((⟨p.1.1.1, p.2⟩, ⟨uRot, mem_sphere_zero_iff_norm.mpr huRot_n⟩),
        ⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusBaseE0,
         mem_closedBall_zero_iff.mpr (le_of_eq (by rw [norm_rotAngle2D, norm_torusBaseE0]))⟩),
        ⟨by change (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖uRot - torusBaseE0‖ ^ 2
            linarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖], trivial⟩, rfl⟩
    have hA_dom : torusBasisAMap p ∈ uLocTorDomA3 := modelPuncturedTorus4D_sub_uLocTorDomA3 hA_mem
    have hInv := torusThickInv_torusThickMap_A3 (v := rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusBaseE0)
      (mem_sphere_zero_iff_norm.mp p.2) huRot_n
      (le_of_eq (by rw [norm_rotAngle2D, norm_torusBaseE0]))
    have hd : (3 / 4 : ℝ) ^ 2 < torusChordDistSqA3 (torusBasisAMap p) := by
      change (3 / 4 : ℝ) ^ 2 < ‖torusThickInvTheta (torusThickMap _ _ _) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torusThickMap _ _ _) - torusBaseE0‖ ^ 2
      rw [hInv.1, hInv.2.1]; linarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
    exact localTorusUnitA3_zone3 hA_dom hd
  · have hB_mem : torusBasisBMap p ∈ modelPuncturedTorus4D :=
      ⟨((⟨uRot, mem_sphere_zero_iff_norm.mpr huRot_n⟩, ⟨p.1.1.1, p.2⟩),
        ⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusAntiE0,
         mem_closedBall_zero_iff.mpr (le_of_eq (by rw [norm_rotAngle2D, norm_torusAntiE0]))⟩),
        ⟨by change (1 / 16 : ℝ) ≤ ‖uRot - torusBaseE0‖ ^ 2 + ‖p.1.1.1 - torusBaseE0‖ ^ 2
            linarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖], trivial⟩, rfl⟩
    have hB_dom : torusBasisBMap p ∈ uLocTorDomA3 := modelPuncturedTorus4D_sub_uLocTorDomA3 hB_mem
    have hInv := torusThickInv_torusThickMap_A3 (v := rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusAntiE0)
      huRot_n (mem_sphere_zero_iff_norm.mp p.2)
      (le_of_eq (by rw [norm_rotAngle2D, norm_torusAntiE0]))
    have hd : (3 / 4 : ℝ) ^ 2 < torusChordDistSqA3 (torusBasisBMap p) := by
      change (3 / 4 : ℝ) ^ 2 < ‖torusThickInvTheta (torusThickMap _ _ _) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torusThickMap _ _ _) - torusBaseE0‖ ^ 2
      rw [hInv.1, hInv.2.1]; linarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
    exact localTorusUnitA3_zone3 hB_dom hd

/-- **Self-Contained Local Punctured-Torus Chart + Embedded Basis Caps Inside `StandardHandle`**:
Produces a single smooth regular punctured-torus chart `torusMap` on `torusOpenDom ⊇ modelPuncturedTorus4D`
mapping `modelPuncturedTorus4D` injectively into `Set.range handleToEuc4`, gluing identically to `id` along
the outer boundary `S¹ × D²`, with open seam neighborhood, and carrying injective, pairwise-disjoint
smooth basis caps `CA, CB` strictly inside `handleToEuc4 '' handleInterior` whose open interiors avoid
`torusMap '' modelPuncturedTorus4D`. -/
theorem exists_unitHandle_localTorus_and_caps_A3 :
    ∃ (torusMap : Euc4 → Euc4) (torusOpenDom : Set Euc4)
      (bA bB : FramedDiskBoundary Euc4 ∅)
      (CA : SmoothCap4D bA) (CB : SmoothCap4D bB),
      IsOpen torusOpenDom ∧
      ContDiffOn ℝ ∞ torusMap torusOpenDom ∧
      (∀ z ∈ torusOpenDom, Bijective (fderiv ℝ torusMap z)) ∧
      modelPuncturedTorus4D ⊆ torusOpenDom ∧
      InjOn torusMap modelPuncturedTorus4D ∧
      torusMap '' modelPuncturedTorus4D ⊆ Set.range handleToEuc4 ∧
      (∀ p : attachingRegion,
        torusMap (torusThickMap
          (genusOneSeamHomeomorphA3 ⟨p.1.1.1, p.2⟩).1.1.1
          (genusOneSeamHomeomorphA3 ⟨p.1.1.1, p.2⟩).1.2.1
          p.1.2.1) = handleToEuc4 p.1) ∧
      torusMap '' modelPuncturedTorus4D ∩ {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖} =
        Set.range standardUnitBoundaryA3.map ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ = 1 → (p.2 : Euc2) ∈ OpenD2 →
        ∃ W : Set Euc4, IsOpen W ∧ handleToEuc4 p ∈ W ∧
          W ⊆ {z : Euc4 | 1 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1} ∪
              (torusMap '' modelPuncturedTorus4DInt) ∪
              handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2)‖ = 1} ∩
                {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2})) ∧
      (∀ p : attachingRegion, bA.map p = torusMap (torusBasisAMap p)) ∧
      (∀ p : attachingRegion, bB.map p = torusMap (torusBasisBMap p)) ∧
      Set.range CA.disc.framing ⊆ handleToEuc4 '' handleInterior ∧
      Set.range CB.disc.framing ⊆ handleToEuc4 '' handleInterior ∧
      Disjoint (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (torusMap '' modelPuncturedTorus4D) ∧
      Disjoint (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (torusMap '' modelPuncturedTorus4D) ∧
      Injective CA.disc.framing ∧
      Injective CB.disc.framing ∧
      Disjoint (Set.range CA.disc.framing) (Set.range CB.disc.framing) := by
  classical
  obtain ⟨bA0, CA0, hMapA, hInjA, _, hRadA, hBallA, hSepA⟩ :=
    exists_euclidean_framed_basisA_cap_ball_two_A3
  obtain ⟨bB0, CB0, hMapB, hInjB, _, hRadB, hBallB, hSepB⟩ :=
    exists_euclidean_framed_basisB_cap_radial_ball_two_A3
  let CA_push := CA0.flipV.mapDiffeo phiAffDiffeoA3 (disjoint_empty _)
  let CB_push := CB0.flipV.mapDiffeo phiAffDiffeoA3 (disjoint_empty _)
  have hCA_map : ∀ p : attachingRegion,
      (bA0.flipV.mapDiffeo phiAffDiffeoA3 (disjoint_empty _)).map p = localTorusUnitA3 (torusBasisAMap p) := fun p => by
    rw [(localTorusUnitA3_eq_torusMap_on_basis p).1]
    change phiAffDiffeoA3 (bA0.map (flipVAttachingCoord p)) = phiAffDiffeoA3 (invPhiRad4D (torusBasisAMap p))
    rw [hMapA, invPhiRad4D_torusBasisAMap]
  have hCB_map : ∀ p : attachingRegion,
      (bB0.flipV.mapDiffeo phiAffDiffeoA3 (disjoint_empty _)).map p = localTorusUnitA3 (torusBasisBMap p) := fun p => by
    rw [(localTorusUnitA3_eq_torusMap_on_basis p).2]
    change phiAffDiffeoA3 (bB0.map (flipVAttachingCoord p)) = phiAffDiffeoA3 (invPhiRad4D (torusBasisBMap p))
    rw [hMapB, invPhiRad4D_torusBasisBMap]
  have hMem_handleInt : ∀ w : Euc4, ‖(euc4ToEuc2Prod w).1‖ < 1 → ‖(euc4ToEuc2Prod w).2‖ < 1 →
      w ∈ handleToEuc4 '' handleInterior := fun w h1 h2 =>
    ⟨(⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr h2.le⟩),
      ⟨mem_ball_zero_iff.mpr h1, mem_ball_zero_iff.mpr h2⟩, euc2ProdToEuc4_euc4ToEuc2Prod w⟩
  have hImg_sub : localTorusUnitA3 '' modelPuncturedTorus4D ⊆ Set.range handleToEuc4 := by
    rw [localTorusUnitA3_image_eq]
    refine union_subset ?_ ?_
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hp_lo : (1 / 8 : ℝ) * epsGA3 ≤ ‖(p.1 : Euc2)‖ := by simpa [pBaseUnitA3] using hp 0
      have hp_v : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      by_cases hp1 : epsGA3 ≤ ‖(p.1 : Euc2)‖
      · rw [fUnitA3_zone1 (by rw [euc4FstCLM_handleToEuc4]; linarith [epsGA3_pos])]
        let v' : ClosedD2 := ⟨thetaFunA3 ‖(p.1 : Euc2)‖ • p.2.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
            abs_of_pos (lt_of_lt_of_le epsGA3_pos (thetaFunA3_bounds _).1)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (thetaFunA3_bounds _).2).trans hp_v⟩
        exact ⟨(p.1, v'), by unfold fThinA3 handleToEuc4; rw [euc4FstCLM_euc2ProdToEuc4, euc4SndCLM_euc2ProdToEuc4]⟩
      · by_cases hp2 : (1 / 2 : ℝ) * epsGA3 ≤ ‖(p.1 : Euc2)‖
        · obtain ⟨h1, _, _, h2, _, _⟩ := zone2A3_bounds (by rw [euc4FstCLM_handleToEuc4]; exact hp2)
            (by rw [euc4FstCLM_handleToEuc4]; exact not_le.mp hp1) (by rw [euc4SndCLM_handleToEuc4]; exact hp_v)
          exact Set.image_subset_range _ _ (hMem_handleInt _ (by linarith [epsGA3_le8]) (by linarith))
        · obtain ⟨_, h1, _, h2⟩ := zone3A3_bounds (by rw [euc4FstCLM_handleToEuc4]; exact hp_lo)
            (by rw [euc4FstCLM_handleToEuc4]; exact not_le.mp hp2) (by rw [euc4SndCLM_handleToEuc4]; exact hp_v)
          exact Set.image_subset_range _ _ (hMem_handleInt _ (by linarith) (by linarith))
    · rw [torusMapUnitA3_image_eq]
      rintro _ ⟨z, hzT, rfl⟩
      have hz2 : ‖z‖ < 2 := by
        rcases hzT with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
        exact mem_ball_zero_iff.mp (torusThickMap_mem_ball_two_A3
          (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2))
      obtain ⟨h1, _, h2⟩ := phiAffDiffeoA3_ball2_bounds hz2.le
      exact Set.image_subset_range _ _ (hMem_handleInt _ (by linarith) (by linarith))
  have hInter_bdy : localTorusUnitA3 '' modelPuncturedTorus4D ∩ {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖} =
      Set.range standardUnitBoundaryA3.map := by
    ext z; constructor
    · rintro ⟨hzImg, hz1⟩
      rw [localTorusUnitA3_image_eq] at hzImg
      rcases hzImg with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨w, hwT, rfl⟩
      · have hp_lo : (1 / 8 : ℝ) * epsGA3 ≤ ‖(p.1 : Euc2)‖ := by simpa [pBaseUnitA3] using hp 0
        have hp_v : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
        by_cases hp1 : epsGA3 ≤ ‖(p.1 : Euc2)‖
        · rw [fUnitA3_zone1 (by rw [euc4FstCLM_handleToEuc4]; linarith [epsGA3_pos])] at hz1 ⊢
          have hz1' : 1 ≤ ‖(p.1 : Euc2)‖ := by
            simpa [fThinA3, handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hz1
          have hp_eq1 : ‖(p.1 : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp p.1.2) hz1'
          let p_att : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp_eq1⟩
          refine ⟨p_att, ?_⟩
          change handleToEuc4 p = fThinA3 (handleToEuc4 p)
          unfold fThinA3; rw [euc4FstCLM_handleToEuc4, euc4SndCLM_handleToEuc4, hp_eq1,
            thetaFunA3_eq_one (by norm_num), one_smul]; rfl
        · exfalso
          by_cases hp2 : (1 / 2 : ℝ) * epsGA3 ≤ ‖(p.1 : Euc2)‖
          · obtain ⟨h1, _, _, _, _, _⟩ := zone2A3_bounds (by rw [euc4FstCLM_handleToEuc4]; exact hp2)
              (by rw [euc4FstCLM_handleToEuc4]; exact not_le.mp hp1) (by rw [euc4SndCLM_handleToEuc4]; exact hp_v)
            change 1 ≤ ‖(euc4ToEuc2Prod (fUnitA3 (handleToEuc4 p))).1‖ at hz1; linarith [epsGA3_le8]
          · obtain ⟨_, h1, _, _⟩ := zone3A3_bounds (by rw [euc4FstCLM_handleToEuc4]; exact hp_lo)
              (by rw [euc4FstCLM_handleToEuc4]; exact not_le.mp hp2) (by rw [euc4SndCLM_handleToEuc4]; exact hp_v)
            change 1 ≤ ‖(euc4ToEuc2Prod (fUnitA3 (handleToEuc4 p))).1‖ at hz1; linarith
      · exfalso
        have hw_im : torusMapUnitA3 w ∈ phiAffDiffeoA3 '' modelPuncturedTorus4D := by
          rw [← torusMapUnitA3_image_eq]; exact ⟨w, hwT, rfl⟩
        rcases hw_im with ⟨u, huT, hEq⟩
        have hu2 : ‖u‖ < 2 := by
          rcases huT with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
          exact mem_ball_zero_iff.mp (torusThickMap_mem_ball_two_A3
            (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2))
        obtain ⟨h1, _, _⟩ := phiAffDiffeoA3_ball2_bounds hu2.le
        rw [← hEq] at hz1; change 1 ≤ ‖(euc4ToEuc2Prod (phiAffDiffeoA3 u)).1‖ at hz1; linarith
    · rintro ⟨p, rfl⟩
      refine ⟨⟨_, ⟨((genusOneSeamHomeomorphA3 ⟨p.1.1.1, p.2⟩).1, p.1.2),
          ⟨(genusOneSeamHomeomorphA3 ⟨p.1.1.1, p.2⟩).2.ge, trivial⟩, rfl⟩,
        localTorusUnitA3_seam_glue p⟩, ?_⟩
      rw [standardUnitBoundaryA3_map]
      change 1 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp p.2]
  have hCap_halfspace : ∀ {z : Euc4}, (z ∈ Set.range CA0.disc.framing ∨ z ∈ Set.range CB0.disc.framing) →
      (euc4ToEuc2Prod (lAffMapA3 z)).2 1 < -2 := by
    intro z hz; apply lAff_halfspace_of_sum
    rcases hz with hzA | hzB
    · have hBall := mem_ball_zero_iff.mp (hBallA hzA)
      have hz0 : (euc4ToEuc2Prod z).1 0 < 2 := by
        have : |(euc4ToEuc2Prod z).1 0| ≤ ‖z‖ := by
          change |z 0| ≤ ‖z‖; exact Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z (0 : Fin 4)
        linarith [(abs_le.mp this).2]
      linarith [(hSepA z hzA).2]
    · obtain ⟨_, hy, hx0⟩ := hSepB z hzB
      have hz20 : (euc4ToEuc2Prod z).2 0 ≤ 17 / 16 :=
        (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)).trans hy)).2
      linarith
  have hCap_disj_base : ∀ z : Euc4, (z ∈ Set.range CA0.disc.framing ∨ z ∈ Set.range CB0.disc.framing) →
      phiAffDiffeoA3 z ∉ fUnitA3 '' (handleToEuc4 '' pBaseUnitA3) := by
    intro z hz ⟨_, ⟨p, hp, rfl⟩, hpEq⟩
    have hp_lo : (1 / 8 : ℝ) * epsGA3 ≤ ‖(p.1 : Euc2)‖ := by simpa [pBaseUnitA3] using hp 0
    have hz2 : ‖z‖ < 2 := by
      rcases hz with hzA | hzB
      · exact mem_ball_zero_iff.mp (hBallA hzA)
      · exact mem_ball_zero_iff.mp (hBallB hzB)
    by_cases hp_half : (1 / 2 : ℝ) * epsGA3 ≤ ‖(p.1 : Euc2)‖
    · exact phiAff_disj_Z12_of_halfspace hz2.le (fun _ => hCap_halfspace hz) hp_half hpEq.symm
    · have hrm1 : (1 / 16 : ℝ) * epsGA3 < ‖euc4FstCLM (handleToEuc4 p)‖ := by simpa [handleToEuc4, euc4FstCLM] using by linarith [epsGA3_pos]
      have hrm2 : ‖euc4FstCLM (handleToEuc4 p)‖ < (5 / 8 : ℝ) * epsGA3 := by simpa [handleToEuc4, euc4FstCLM] using by linarith [not_le.mp hp_half, epsGA3_pos]
      rw [fUnitA3_zone3 hrm1 hrm2] at hpEq
      have hlEq : lAffMapA3 z = fColA3 (radMapA3 (handleToEuc4 p)) := dScDiffeoA3.injective (sSmallDiffeoA3.injective hpEq.symm)
      have hrv : ‖euc4SndCLM (radMapA3 (handleToEuc4 p))‖ ≤ 1 := by
        simpa [radMapA3, handleToEuc4, euc4SndCLM] using mem_closedBall_zero_iff.mp p.2.2
      have hr_hi : ‖euc4FstCLM (radMapA3 (handleToEuc4 p))‖ ≤ 1 / 4 := by
        rw [radMapA3_norm hrm1 hrm2, ← rhoFunA3_eighth]
        exact rhoFunA3_strictAnti.antitone ((le_div_iff₀ epsGA3_pos).mpr (by simpa [handleToEuc4, euc4FstCLM] using hp_lo))
      by_cases hlt : ‖euc4FstCLM (radMapA3 (handleToEuc4 p))‖ < rBA3
      · obtain ⟨_, h2⟩ := fColA3_small_bounds hlt hrv
        rw [← hlEq] at h2; linarith [hCap_halfspace hz, (abs_lt.mp h2).1]
      · rw [fColA3_outer (not_lt.mp hlt)] at hlEq
        have hzEq : z = torusChordMap (gOuterA3 (radMapA3 (handleToEuc4 p))) := lAffDiffeoA3.injective hlEq
        have hvn : ‖matMA3 (alphaCA3 ‖euc4FstCLM (radMapA3 (handleToEuc4 p))‖) (flipV2 (euc4SndCLM (radMapA3 (handleToEuc4 p))))‖ ≤ 1 :=
          (matMA3_norm _ (alphaCA3_bounds _).1 (alphaCA3_bounds _).2).trans ((norm_flipV2 _).le.trans hrv)
        have hpos_z : 0 < (euc4ToEuc2Prod z).1 0 ∧ 0 < (euc4ToEuc2Prod z).2 0 := by
          rw [hzEq]
          set q := euc4FstCLM (radMapA3 (handleToEuc4 p))
          set v := matMA3 (alphaCA3 ‖q‖) (flipV2 (euc4SndCLM (radMapA3 (handleToEuc4 p))))
          have hqi (i : Fin 2) : |q i| ≤ 1 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q i).trans hr_hi
          have hvi (i : Fin 2) : |v i| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hvn
          have hsq (i : Fin 2) : q i ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [hqi i, abs_nonneg (q i)]
          simp only [torusChordMap, torusThickMap, chordS1, gOuterA3, euc4ToEuc2Prod_euc2ProdToEuc4,
            PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
          exact ⟨mul_pos (by linarith [(abs_le.mp (hvi 0)).1]) (by linarith [hsq 0]),
            mul_pos (by linarith [(abs_le.mp (hvi 1)).1]) (by linarith [hsq 1])⟩
        rcases hz with hzA | hzB
        · linarith [(hSepA z hzA).2, hpos_z.2]
        · linarith [(hSepB z hzB).2.2, hpos_z.1]
  have hInj_flipV : ∀ {b' : FramedDiskBoundary Euc4 ∅} (C : SmoothCap4D b'),
      Injective C.disc.framing → Injective C.flipV.disc.framing := fun C hC p q hpq => by
    have h1 := hC hpq
    change (p.1, (⟨flipV2 p.2.1, _⟩ : ClosedD2)) = (q.1, (⟨flipV2 q.2.1, _⟩ : ClosedD2)) at h1
    refine Prod.ext (Prod.mk.inj h1).1 (Subtype.ext ?_)
    have h2 : flipV2 p.2.1 = flipV2 q.2.1 := congrArg Subtype.val (Prod.mk.inj h1).2
    simpa [flipV2_invol] using congrArg flipV2 h2
  have hCA_range : Set.range CA_push.disc.framing = phiAffDiffeoA3 '' Set.range CA0.disc.framing := by
    change Set.range (phiAffDiffeoA3 ∘ CA0.flipV.disc.framing) = _; rw [Set.range_comp, CA0.flipV_range_eq]
  have hCB_range : Set.range CB_push.disc.framing = phiAffDiffeoA3 '' Set.range CB0.disc.framing := by
    change Set.range (phiAffDiffeoA3 ∘ CB0.flipV.disc.framing) = _; rw [Set.range_comp, CB0.flipV_range_eq]
  have hCA_open : CA_push.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      phiAffDiffeoA3 '' (CA0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    change (phiAffDiffeoA3 ∘ CA0.flipV.disc.framing) '' _ = _; rw [Set.image_comp, CA0.flipV_open_eq]
  have hCB_open : CB_push.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      phiAffDiffeoA3 '' (CB0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    change (phiAffDiffeoA3 ∘ CB0.flipV.disc.framing) '' _ = _; rw [Set.image_comp, CB0.flipV_open_eq]
  refine ⟨localTorusUnitA3, uLocTorDomA3, bA0.flipV.mapDiffeo phiAffDiffeoA3 (disjoint_empty _),
    bB0.flipV.mapDiffeo phiAffDiffeoA3 (disjoint_empty _), CA_push, CB_push,
    isOpen_uLocTorDomA3, fun z hz => (localTorusUnitA3_cd_and_bij hz).1.contDiffWithinAt,
    fun z hz => (localTorusUnitA3_cd_and_bij hz).2, modelPuncturedTorus4D_sub_uLocTorDomA3,
    localTorusUnitA3_inj, hImg_sub, localTorusUnitA3_seam_glue, hInter_bdy,
    localTorusUnitA3_seam_open, hCA_map, hCB_map, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hCA_range]; rintro _ ⟨z, hzA, rfl⟩
    obtain ⟨h1, _, h2⟩ := phiAffDiffeoA3_ball2_bounds (mem_ball_zero_iff.mp (hBallA hzA)).le
    exact hMem_handleInt _ (by linarith) (by linarith)
  · rw [hCB_range]; rintro _ ⟨z, hzB, rfl⟩
    obtain ⟨h1, _, h2⟩ := phiAffDiffeoA3_ball2_bounds (mem_ball_zero_iff.mp (hBallB hzB)).le
    exact hMem_handleInt _ (by linarith) (by linarith)
  · rw [hCA_open, localTorusUnitA3_image_eq, Set.disjoint_left]
    rintro _ ⟨z, hzA, rfl⟩ (hB | hT)
    · exact hCap_disj_base z (Or.inl (image_subset_range _ _ hzA)) hB
    · rw [torusMapUnitA3_image_eq] at hT; rcases hT with ⟨w, hwT, hEq⟩
      have hzw : w = z := phiAffDiffeoA3.injective hEq; subst hzw
      exact not_lt_of_ge (torus_radial_sq_bound_A3 hwT) (hRadA w hzA)
  · rw [hCB_open, localTorusUnitA3_image_eq, Set.disjoint_left]
    rintro _ ⟨z, hzB, rfl⟩ (hB | hT)
    · exact hCap_disj_base z (Or.inr (image_subset_range _ _ hzB)) hB
    · rw [torusMapUnitA3_image_eq] at hT; rcases hT with ⟨w, hwT, hEq⟩
      have hzw : w = z := phiAffDiffeoA3.injective hEq; subst hzw
      exact not_lt_of_ge (torus_radial_sq_bound_A3 hwT) (hRadB w hzB)
  · exact phiAffDiffeoA3.injective.comp (hInj_flipV CA0 hInjA)
  · exact phiAffDiffeoA3.injective.comp (hInj_flipV CB0 hInjB)
  · rw [hCA_range, hCB_range, Set.disjoint_left]
    rintro _ ⟨z, hzA, rfl⟩ ⟨w, hwB, hEq⟩
    have hzw : w = z := phiAffDiffeoA3.injective hEq; subst hzw
    obtain ⟨hAB | hAB, _⟩ := hSepA w hzA
    · linarith [(hSepB w hwB).1]
    · linarith [(hSepB w hwB).2.1]

end UnitHandleLocalTorus_A3

#print axioms exists_unitHandle_height1_modelGrope_A3
#print axioms exists_unitHandle_localTorus_and_caps_A3

end Poincare4DModern.Core
