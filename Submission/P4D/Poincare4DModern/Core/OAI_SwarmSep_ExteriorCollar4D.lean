import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18CapExitParent4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushOff4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_AsymTools4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Exterior Collar Model & Collar-Standardization Engine (`OAI_SwarmSep_ExteriorCollar4D`)

Provides the exact exterior normal-collar coordinate chart `extBasisModel4D` around a
`SmoothModelSurfaceStage4D` basis curve `basisA j` / `basisB j`, together with the
universal collar-blending theorem `exists_extCollar_blend_4d` and cap collar standardization
`exists_cap_standardized_extCollar_ST`:

1. **`extBasisModel4D side (u, w)`**:
   Maps `(u, w)` on `extBasisDom = {1/2 < ‖u‖ < 3/2, |w 0| < 2, |w 1| < 2}` into `torusThickOpenDom`
   with `‖torusThickInvV (extBasisModel4D side z)‖ = 2 - ‖u‖`:
   - `‖u‖ = 1`: agrees identically with `torusBasisAMap` (`side = false`) / `torusBasisBMap` (`side = true`),
   - `‖u‖ > 1`: lands inside `modelPuncturedTorus4DInt` (`‖v‖ < 1`),
   - `‖u‖ < 1`: lands strictly outside `modelPuncturedTorus4D` (`‖v‖ = 2 - ‖u‖ > 1`).
2. **`exists_extCollar_blend_4d`**:
   Given any regular `F_in` and `F_out` agreeing on `{‖u‖ = 1, ‖w‖ ≤ ρ}` with disjoint inward/outward
   halves, produces a globally injective collar blend matching `F_in` on `{‖u‖ ≤ 1 - δ}` and
   `F_out ∘ collarLinMap Λ` on `{1 - δ/4 ≤ ‖u‖ ≤ 1}`.
3. **`exists_cap_standardized_extCollar_ST`**:
   Standardizes any `SmoothCap4D` attached to `S.basis{A,B} j` on an arbitrarily tight clean outer collar
   `{1 - δ/4 ≤ ‖u‖ ≤ 1}` to equal `S.torusMap j ∘ extBasisModel4D side ∘ collarLinMap Λ`, preserving
   the attaching boundary `b_cap`, all interior double points, their exact transverse signs,
   `discSelfInterSignSum`, finiteness, triple-freeness, and avoidance of any closed set `A_avoid`
   disjoint from `range b_cap.map`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Part 1 — Exact Polar Exterior Basis Model `extBasisModel4D` -/

section ExtBasisModel

/-- Exact polar exterior basis model chart on `extBasisDom`:
`r = 2 - ‖u‖` sends `‖u‖ = 1` to `‖v‖ = 1` (`torusBasis{A,B}Map`),
`‖u‖ < 1` strictly outside `modelPuncturedTorus4D` (`‖v‖ = 2 - ‖u‖ > 1`), and
`‖u‖ > 1` into `modelPuncturedTorus4DInt` (`‖v‖ < 1`). -/
def extBasisModel4D (side : Bool) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let w := (euc4ToEuc2Prod z).2
  let r := 2 - ‖u‖
  let dir := ‖u‖⁻¹ • u
  let cross := rotAngle2D (w 0 / 8) torusAntiE0
  let v := r • rotAngle2D (w 1 / 8) (if side then torusAntiE0 else torusBaseE0)
  torusThickMap (if side then cross else dir) (if side then dir else cross) v

/-- Open regular domain of `extBasisModel4D`. -/
def extBasisDom : Set Euc4 :=
  {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
    |(euc4ToEuc2Prod z).2 0| < 2 ∧ |(euc4ToEuc2Prod z).2 1| < 2}

/-- Explicit `C^∞` left inverse of `extBasisModel4D side` on its image inside `torusThickOpenDom`. -/
def extBasisModelInv4D (side : Bool) (y : Euc4) : Euc4 :=
  let dir := if side then torusThickInvPhi y else torusThickInvTheta y
  let cross := if side then torusThickInvTheta y else torusThickInvPhi y
  let v := torusThickInvV y
  euc2ProdToEuc4
    ((2 - ‖v‖) • dir,
      WithLp.toLp 2 ![8 * torusUnitAngle cross, 8 * Real.arctan (v 1 / v 0)])

lemma isOpen_extBasisDom : IsOpen extBasisDom := by
  have h (i : Fin 2) : Continuous (fun z : Euc4 => (euc4ToEuc2Prod z).2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp euc4SndCLM.continuous
  exact (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      ((isOpen_lt (h 0).abs continuous_const).inter (isOpen_lt (h 1).abs continuous_const)))

lemma extBasisDom_of_band {z : Euc4} (hlo : 3 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖)
    (hhi : ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4) (hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    z ∈ extBasisDom := by
  have h0 : |(euc4ToEuc2Prod z).2 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 0).trans hw
  have h1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1).trans hw
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma extBasis_wide_torus_inv {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 2) :
    torusThickMap θ φ v ∈ torusThickOpenDom ∧
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc0, hθ, mul_one]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc1, hφ, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 1 / 2 < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ ∧
      ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ < 3 / 2 ∧
      1 / 2 < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ ∧
      ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ < 3 / 2
    rw [hn1, hn2]
    exact ⟨by linarith [(abs_lt.mp hv0).1], by linarith [(abs_lt.mp hv0).2],
      by linarith [(abs_lt.mp hv1).1], by linarith [(abs_lt.mp hv1).2]⟩
  · unfold torusThickInvTheta; rw [hn1]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi; rw [hn2]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc1.ne', one_smul]
  · unfold torusThickInvV; rw [hn1, hn2]
    ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

lemma extBasisModel4D_torusInv (side : Bool) {z : Euc4} (hz : z ∈ extBasisDom) :
    extBasisModel4D side z ∈ torusThickOpenDom ∧
    torusThickInvTheta (extBasisModel4D side z) =
      (if side then rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0
        else ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) ∧
    torusThickInvPhi (extBasisModel4D side z) =
      (if side then ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1
        else rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0) ∧
    torusThickInvV (extBasisModel4D side z) =
      (2 - ‖(euc4ToEuc2Prod z).1‖) •
        rotAngle2D ((euc4ToEuc2Prod z).2 1 / 8) (if side then torusAntiE0 else torusBaseE0) ∧
    ‖torusThickInvV (extBasisModel4D side z)‖ = 2 - ‖(euc4ToEuc2Prod z).1‖ := by
  have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hr_pos : 0 < 2 - ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.2.1]
  have hdir : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hcross : ‖rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hbase : ‖rotAngle2D ((euc4ToEuc2Prod z).2 1 / 8) (if side then torusAntiE0 else torusBaseE0)‖ = 1 := by
    rw [norm_rotAngle2D]; cases side <;> simp [norm_torusBaseE0, norm_torusAntiE0]
  have hv_norm : ‖(2 - ‖(euc4ToEuc2Prod z).1‖) •
      rotAngle2D ((euc4ToEuc2Prod z).2 1 / 8) (if side then torusAntiE0 else torusBaseE0)‖ =
      2 - ‖(euc4ToEuc2Prod z).1‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hbase, mul_one]
  have hinv := extBasis_wide_torus_inv
    (show ‖if side then rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0
      else ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 by cases side <;> simpa using ‹_›)
    (show ‖if side then ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1
      else rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0‖ = 1 by cases side <;> simpa using ‹_›)
    (show ‖(2 - ‖(euc4ToEuc2Prod z).1‖) •
      rotAngle2D ((euc4ToEuc2Prod z).2 1 / 8) (if side then torusAntiE0 else torusBaseE0)‖ < 2 by
        rw [hv_norm]; linarith [hz.1])
  unfold extBasisModel4D; dsimp only
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2, by rw [hinv.2.2.2, hv_norm]⟩

lemma extBasisModel4D_leftInv (side : Bool) {z : Euc4} (hz : z ∈ extBasisDom) :
    extBasisModelInv4D side (extBasisModel4D side z) = z := by
  obtain ⟨_, hθ, hφ, hv, hvn⟩ := extBasisModel4D_torusInv side hz
  have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hr_pos : 0 < 2 - ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.2.1]
  have hw0_lt : |(euc4ToEuc2Prod z).2 0 / 8| < Real.pi := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [hz.2.2.1, Real.two_le_pi]
  have hw1_lo : -(Real.pi / 2) < (euc4ToEuc2Prod z).2 1 / 8 := by
    linarith [(abs_lt.mp hz.2.2.2).1, Real.two_le_pi]
  have hw1_hi : (euc4ToEuc2Prod z).2 1 / 8 < Real.pi / 2 := by
    linarith [(abs_lt.mp hz.2.2.2).2, Real.two_le_pi]
  have hcos_pos : 0 < Real.cos ((euc4ToEuc2Prod z).2 1 / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨hw1_lo, hw1_hi⟩
  have hdir_eq : (if side then torusThickInvPhi (extBasisModel4D side z)
      else torusThickInvTheta (extBasisModel4D side z)) =
      ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 := by
    rw [hθ, hφ]; cases side <;> rfl
  have hcross_eq : (if side then torusThickInvTheta (extBasisModel4D side z)
      else torusThickInvPhi (extBasisModel4D side z)) =
      rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0 := by
    rw [hθ, hφ]; cases side <;> rfl
  have hdiv_tan : (torusThickInvV (extBasisModel4D side z)) 1 /
      (torusThickInvV (extBasisModel4D side z)) 0 = Real.tan ((euc4ToEuc2Prod z).2 1 / 8) := by
    rw [hv, Real.tan_eq_sin_div_cos]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, rotAngle2D_torusBaseE0,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hr_pos.ne', hcos_pos.ne']
    · simp only [↓reduceIte, rotAngle2D_torusAntiE0,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hr_pos.ne', hcos_pos.ne']
  unfold extBasisModelInv4D
  dsimp only
  rw [hdir_eq, hcross_eq, hvn, hdiv_tan, torusUnitAngle_rotAngle2D hw0_lt,
    Real.arctan_tan hw1_lo hw1_hi, smul_smul]
  have h1 : (2 - (2 - ‖(euc4ToEuc2Prod z).1‖)) * ‖(euc4ToEuc2Prod z).1‖⁻¹ = 1 := by
    field_simp [hu_pos.ne']; ring
  rw [h1, one_smul]
  have hw_eq : (WithLp.toLp 2 ![8 * ((euc4ToEuc2Prod z).2 0 / 8),
      8 * ((euc4ToEuc2Prod z).2 1 / 8)] : Euc2) = (euc4ToEuc2Prod z).2 := by
    ext i; fin_cases i <;> simp <;> ring
  rw [hw_eq, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma contDiffOn_extBasisModel4D (side : Bool) :
    ContDiffOn ℝ ∞ (extBasisModel4D side) extBasisDom := by
  intro z hz
  have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hn : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖) z :=
    (contDiffAt_norm ℝ (norm_ne_zero_iff.mp hu_pos.ne')).comp z euc4FstCLM.contDiff.contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖⁻¹ • (euc4ToEuc2Prod x).1) z :=
    (hn.inv hu_pos.ne').smul euc4FstCLM.contDiff.contDiffAt
  have hw (i : Fin 2) : ContDiff ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp euc4SndCLM.contDiff
  have hrotA : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusAntiE0) := by
    simp_rw [rotAngle2D_torusAntiE0]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.neg
    · exact Real.contDiff_sin.neg
  have hrotB : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    simp_rw [rotAngle2D_torusBaseE0]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
  have hcross : ContDiffAt ℝ ∞ (fun x : Euc4 => rotAngle2D ((euc4ToEuc2Prod x).2 0 / 8) torusAntiE0) z :=
    (hrotA.comp ((hw 0).div_const 8)).contDiffAt
  have hv_rot : ContDiffAt ℝ ∞ (fun x : Euc4 =>
      rotAngle2D ((euc4ToEuc2Prod x).2 1 / 8) (if side then torusAntiE0 else torusBaseE0)) z := by
    cases side
    · exact (hrotB.comp ((hw 1).div_const 8)).contDiffAt
    · exact (hrotA.comp ((hw 1).div_const 8)).contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun x : Euc4 =>
      (2 - ‖(euc4ToEuc2Prod x).1‖) •
        rotAngle2D ((euc4ToEuc2Prod x).2 1 / 8) (if side then torusAntiE0 else torusBaseE0)) z :=
    (contDiffAt_const.sub hn).smul hv_rot
  have hθ : ContDiffAt ℝ ∞ (fun x : Euc4 =>
      if side then rotAngle2D ((euc4ToEuc2Prod x).2 0 / 8) torusAntiE0
      else ‖(euc4ToEuc2Prod x).1‖⁻¹ • (euc4ToEuc2Prod x).1) z := by
    cases side
    · exact hd
    · exact hcross
  have hφ : ContDiffAt ℝ ∞ (fun x : Euc4 =>
      if side then ‖(euc4ToEuc2Prod x).1‖⁻¹ • (euc4ToEuc2Prod x).1
      else rotAngle2D ((euc4ToEuc2Prod x).2 0 / 8) torusAntiE0) z := by
    cases side
    · exact hcross
    · exact hd
  have hv0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z hv
  have hv1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z hv
  exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
    (((contDiffAt_const.add (contDiffAt_const.mul hv0)).smul hθ).prodMk
      ((contDiffAt_const.add (contDiffAt_const.mul hv1)).smul hφ))).contDiffWithinAt

lemma contDiffAt_extBasisModelInv4D (side : Bool) {z : Euc4} (hz : z ∈ extBasisDom) :
    ContDiffAt ℝ ∞ (extBasisModelInv4D side) (extBasisModel4D side z) := by
  set y := extBasisModel4D side z
  obtain ⟨hdom, hθ, hφ, hv, hvn⟩ := extBasisModel4D_torusInv side hz
  have hθ_at : ContDiffAt ℝ ∞ torusThickInvTheta y :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
  have hφ_at : ContDiffAt ℝ ∞ torusThickInvPhi y :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
      (isOpen_torusThickOpenDom.mem_nhds hdom)
  have hv_at : ContDiffAt ℝ ∞ torusThickInvV y :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
      (isOpen_torusThickOpenDom.mem_nhds hdom)
  have hdir_at : ContDiffAt ℝ ∞ (fun q => if side then torusThickInvPhi q else torusThickInvTheta q) y := by
    cases side <;> simpa using ‹_›
  have hcross_at : ContDiffAt ℝ ∞ (fun q => if side then torusThickInvTheta q else torusThickInvPhi q) y := by
    cases side <;> simpa using ‹_›
  have hv_ne : torusThickInvV y ≠ 0 := norm_ne_zero_iff.mp (by rw [hvn]; linarith [hz.2.1])
  have hvn_at : ContDiffAt ℝ ∞ (fun q => ‖torusThickInvV q‖) y :=
    (contDiffAt_norm ℝ hv_ne).comp y hv_at
  have hcos0_pos : 0 < Real.cos ((euc4ToEuc2Prod z).2 0 / 8) :=
    basisNormalRect_cos_pos hz.2.2.1
  have hcos1_pos : 0 < Real.cos ((euc4ToEuc2Prod z).2 1 / 8) :=
    basisNormalRect_cos_pos hz.2.2.2
  have hcross0_lt : (if side then torusThickInvTheta y else torusThickInvPhi y) 0 < 1 := by
    have heq : (if side then torusThickInvTheta y else torusThickInvPhi y) =
        rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0 := by
      rw [hθ, hφ]; cases side <;> rfl
    rw [heq, rotAngle2D_torusAntiE0]
    change -Real.cos ((euc4ToEuc2Prod z).2 0 / 8) < 1
    linarith
  have hv0_ne : (torusThickInvV y) 0 ≠ 0 := by
    rw [hv]
    have hr_pos : 0 < 2 - ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.2.1]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, rotAngle2D_torusBaseE0,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      exact (mul_pos hr_pos hcos1_pos).ne'
    · simp only [↓reduceIte, rotAngle2D_torusAntiE0,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_neg]
      exact neg_ne_zero.mpr (mul_pos hr_pos hcos1_pos).ne'
  have hang_at : ContDiffAt ℝ ∞ (fun q =>
      8 * torusUnitAngle (if side then torusThickInvTheta q else torusThickInvPhi q)) y := by
    refine contDiffAt_const.mul ((contDiffOn_torusUnitAngle.contDiffAt ?_).comp y hcross_at)
    exact (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous) continuous_const).mem_nhds hcross0_lt
  have hv0_at : ContDiffAt ℝ ∞ (fun q => (torusThickInvV q) 0) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp y hv_at
  have hv1_at : ContDiffAt ℝ ∞ (fun q => (torusThickInvV q) 1) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hv_at
  have harctan_at : ContDiffAt ℝ ∞ (fun q =>
      8 * Real.arctan ((torusThickInvV q) 1 / (torusThickInvV q) 0)) y :=
    contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp y (hv1_at.div hv0_at hv0_ne))
  have hw_at : ContDiffAt ℝ ∞ (fun q =>
      (WithLp.toLp 2 ![8 * torusUnitAngle (if side then torusThickInvTheta q else torusThickInvPhi q),
        8 * Real.arctan ((torusThickInvV q) 1 / (torusThickInvV q) 0)] : Euc2)) y := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact hang_at
    · exact harctan_at
  exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp y
    (((contDiffAt_const.sub hvn_at).smul hdir_at).prodMk hw_at)

lemma extBasisModel4D_injOn (side : Bool) : InjOn (extBasisModel4D side) extBasisDom := by
  intro x hx y hy h
  rw [← extBasisModel4D_leftInv side hx, ← extBasisModel4D_leftInv side hy, h]

lemma extBasisModel4D_bijective_fderiv (side : Bool) {z : Euc4} (hz : z ∈ extBasisDom) :
    Function.Bijective (fderiv ℝ (extBasisModel4D side) z) := by
  have hF := ((contDiffOn_extBasisModel4D side).contDiffAt
    (isOpen_extBasisDom.mem_nhds hz)).differentiableAt (by simp)
  have hG := (contDiffAt_extBasisModelInv4D side hz).differentiableAt (by simp)
  have hLeft : (extBasisModelInv4D side ∘ extBasisModel4D side) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_extBasisDom.mem_nhds hz] with w hw
    exact extBasisModel4D_leftInv side hw
  have h := hLeft.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hG hF, fderiv_id] at h
  have hi : Function.Injective (fderiv ℝ (extBasisModel4D side) z) := fun u v huv => by
    have ha (x : Euc4) : fderiv ℝ (extBasisModelInv4D side) (extBasisModel4D side z)
        (fderiv ℝ (extBasisModel4D side) z x) = x :=
      congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) h
    rw [← ha u, ← ha v, huv]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

/-- Exact agreement on the attaching region `S¹ × D²` with `torusBasisAMap` / `torusBasisBMap`. -/
lemma extBasisModel4D_seam (side : Bool) (p : attachingRegion) :
    extBasisModel4D side (handleToEuc4 p.1) =
      if side then torusBasisBMap p else torusBasisAMap p := by
  have hn : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  unfold extBasisModel4D
  rw [euc4ToEuc2Prod_handleToEuc4]
  simp only [hn, inv_one, one_smul, show (2 : ℝ) - 1 = 1 by norm_num]
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
    congr 1 <;> congr 1 <;> ring
  · simp only [↓reduceIte, torusBasisBMap]
    congr 1 <;> congr 1 <;> ring

lemma extBasisModel4D_mem_torus (side : Bool) {z : Euc4}
    (hlo : 1 ≤ ‖(euc4ToEuc2Prod z).1‖) (hhi : ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4)
    (hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    extBasisModel4D side z ∈ modelPuncturedTorus4D := by
  have hz := extBasisDom_of_band (by linarith) hhi hw
  obtain ⟨_, _, _, hv, hvn⟩ := extBasisModel4D_torusInv side hz
  have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  have hdir : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hcross : ‖rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hcos : 0 < Real.cos ((euc4ToEuc2Prod z).2 0 / 8) := basisNormalRect_cos_pos hz.2.2.1
  have hcross_dist : 1 ≤ ‖rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0 - torusBaseE0‖ := by
    have h0 := PiLp.norm_apply_le (rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0 - torusBaseE0) 0
    rw [Real.norm_eq_abs] at h0
    have hc : (rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0 - torusBaseE0) 0 < -1 := by
      rw [PiLp.sub_apply, rotAngle2D_torusAntiE0]
      change -Real.cos ((euc4ToEuc2Prod z).2 0 / 8) - 1 < -1; linarith
    exact (show 1 ≤ |(rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0 - torusBaseE0) 0| by
      rw [abs_of_neg (by linarith)]; linarith).trans h0
  have hv_le1 : ‖(2 - ‖(euc4ToEuc2Prod z).1‖) •
      rotAngle2D ((euc4ToEuc2Prod z).2 1 / 8) (if side then torusAntiE0 else torusBaseE0)‖ ≤ 1 := by
    rw [← hv, hvn]; linarith
  refine ⟨((⟨if side then rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0
        else ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1,
      mem_sphere_zero_iff_norm.mpr (by cases side <;> simpa using ‹_›)⟩,
    ⟨if side then ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1
        else rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by cases side <;> simpa using ‹_›)⟩),
    ⟨(2 - ‖(euc4ToEuc2Prod z).1‖) •
        rotAngle2D ((euc4ToEuc2Prod z).2 1 / 8) (if side then torusAntiE0 else torusBaseE0),
      mem_closedBall_zero_iff.mpr hv_le1⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    nlinarith [sq_nonneg ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 - torusBaseE0‖]

/-- Strictly inside `‖u‖ < 1`, `extBasisModel4D side z` has `‖v‖ = 2 - ‖u‖ > 1` and therefore
lies completely outside `modelPuncturedTorus4D`. -/
lemma extBasisModel4D_not_mem_torus (side : Bool) {z : Euc4} (hz : z ∈ extBasisDom)
    (hlt : ‖(euc4ToEuc2Prod z).1‖ < 1) :
    extBasisModel4D side z ∉ modelPuncturedTorus4D := by
  rintro ⟨⟨⟨θ, φ⟩, v⟩, -, hEq⟩
  have hvn := (extBasisModel4D_torusInv side hz).2.2.2.2
  have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
    (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
  have hv_eq : torusThickInvV (extBasisModel4D side z) = v.1 := by rw [← hEq]; exact hinv.2.2
  rw [hv_eq] at hvn
  have hv_le1 : ‖(v : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  linarith

end ExtBasisModel

/-! ## Part 2 — Globally Injective Exterior Collar Blending (`exists_extCollar_blend_4d`) -/

section ExtCollarBlend

/-- Exact composition law for `collarLinMap`: `collarLinMap Λ₀ (collarLinMap Λ z) = collarLinMap (Λ₀ * Λ) z`. -/
lemma collarLinMap_comp (Λ₀ Λ : ℝ) {z : Euc4}
    (hpos : 0 < ‖(euc4ToEuc2Prod z).1‖)
    (h1 : 0 < 1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖)) :
    collarLinMap Λ₀ (collarLinMap Λ z) = collarLinMap (Λ₀ * Λ) z := by
  unfold collarLinMap; dsimp only
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hnorm : ‖((1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖)) * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1‖ =
      1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos h1, abs_inv, abs_of_pos hpos,
      mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  rw [hnorm, smul_smul]
  congr 1; apply Prod.ext
  · congr 1
    field_simp [hpos.ne', h1.ne']
    ring
  · rfl

lemma collarLinMap_norm_fst {Λ : ℝ} {z : Euc4}
    (hpos : 0 < ‖(euc4ToEuc2Prod z).1‖)
    (h1 : 0 < 1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖)) :
    ‖(euc4ToEuc2Prod (collarLinMap Λ z)).1‖ = 1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖) := by
  unfold collarLinMap
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos h1,
    abs_inv, abs_of_pos hpos, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

lemma collarLinMap_snd (Λ : ℝ) (z : Euc4) :
    (euc4ToEuc2Prod (collarLinMap Λ z)).2 = (euc4ToEuc2Prod z).2 := by
  unfold collarLinMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma collarLinMap_contDiffOn (Λ : ℝ) :
    ContDiffOn ℝ ∞ (collarLinMap Λ) {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} := by
  let U : Set Euc4 := {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖}
  have hu : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) U := euc4FstCLM.contDiff.contDiffOn
  have hn : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) U :=
    hu.norm ℝ fun z hz => norm_ne_zero_iff.mp (ne_of_gt hz)
  have hsc : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      (1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖)) * ‖(euc4ToEuc2Prod z).1‖⁻¹) U :=
    (contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_const.sub hn))).mul
      (hn.inv fun _ hz => ne_of_gt hz)
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn ((hsc.smul hu).prodMk euc4SndCLM.contDiff.contDiffOn)

lemma collarLinMap_leftInv {Λ : ℝ} (hΛ : 0 < Λ) {z : Euc4}
    (hpos : 0 < ‖(euc4ToEuc2Prod z).1‖)
    (h1 : 0 < 1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖)) :
    collarLinMap Λ⁻¹ (collarLinMap Λ z) = z := by
  rw [collarLinMap_comp Λ⁻¹ Λ hpos h1, inv_mul_cancel₀ hΛ.ne']
  unfold collarLinMap; dsimp only
  have hcoeff : (1 - 1 * (1 - ‖(euc4ToEuc2Prod z).1‖)) * ‖(euc4ToEuc2Prod z).1‖⁻¹ = 1 := by
    field_simp [hpos.ne']; ring
  rw [hcoeff, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma collarLinMap_bijective_fderiv {Λ : ℝ} (hΛ : 0 < Λ) {z : Euc4}
    (hpos : 0 < ‖(euc4ToEuc2Prod z).1‖)
    (h1 : 0 < 1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖)) :
    Function.Bijective (fderiv ℝ (collarLinMap Λ) z) := by
  let U : Set Euc4 := {x : Euc4 | 0 < ‖(euc4ToEuc2Prod x).1‖ ∧
    0 < 1 - Λ * (1 - ‖(euc4ToEuc2Prod x).1‖)}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      (isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul
        (continuous_const.sub euc4FstCLM.continuous.norm))))
  have hF := ((collarLinMap_contDiffOn Λ).contDiffAt
    ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hpos)).differentiableAt (by simp)
  have hG_mem : 0 < ‖(euc4ToEuc2Prod (collarLinMap Λ z)).1‖ := by
    rw [collarLinMap_norm_fst hpos h1]; exact h1
  have hG := ((collarLinMap_contDiffOn Λ⁻¹).contDiffAt
    ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hG_mem)).differentiableAt (by simp)
  have hLeft : (collarLinMap Λ⁻¹ ∘ collarLinMap Λ) =ᶠ[𝓝 z] id := by
    filter_upwards [hU.mem_nhds ⟨hpos, h1⟩] with x hx
    exact collarLinMap_leftInv hΛ hx.1 hx.2
  have h := hLeft.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hG hF, fderiv_id] at h
  have hi : Function.Injective (fderiv ℝ (collarLinMap Λ) z) := fun u v huv => by
    have ha (x : Euc4) : fderiv ℝ (collarLinMap Λ⁻¹) (collarLinMap Λ z)
        (fderiv ℝ (collarLinMap Λ) z x) = x :=
      congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) h
    rw [← ha u, ← ha v, huv]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

set_option maxHeartbeats 2400000 in
/-- **Globally Injective Exterior Collar Blend (`exists_extCollar_blend_4d`)**:
Given regular maps `F_in` on `Uin` (injective on compact `K_in ⊇ {r_in ≤ ‖u‖ ≤ 1, ‖w‖ ≤ ρ}`) and
`F_out` on `Uout` (injective on `K_out = {1 ≤ ‖u‖ ≤ 1 + ε₀, ‖w‖ ≤ ρ}`), agreeing on `K_seam` with
disjoint inward/outward images, produces `δ ∈ (0, min (1/8) ((1 - r_in)/4)]`, `Λ ∈ (0, 1/2]`,
open `W` containing `K_in ∪ {z ∈ Uin | ‖u‖ ≤ 1 - δ}`, and `F_std : Euc4 → M` such that:
- `F_std = F_in` on `{‖u‖ ≤ 1 - δ}`,
- `F_std = F_out ∘ collarLinMap Λ` on `{1 - δ/4 ≤ ‖u‖ ≤ 1, ‖w‖ ≤ ρ}`,
- `F_std` maps `{1 - δ ≤ ‖u‖ ≤ 1, ‖w‖ ≤ ρ}` into `Vseam`,
- `F_std` maps `{1 - δ ≤ ‖u‖ < 1, ‖w‖ ≤ ρ}` into `F_out '' {q ∈ Uout | 1/2 < ‖q.1‖ ∧ ‖q.1‖ < 1 ∧ ‖q.2‖ < 3/2}`,
- **`Set.InjOn F_std K_in`** (global injectivity on all of `K_in`!). -/
theorem exists_extCollar_blend_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Uout Uin K_in : Set Euc4} {Vseam : Set M} {F_out F_in : Euc4 → M} {r_in ε₀ ρ : ℝ}
    (hrin0 : 0 ≤ r_in) (hrin1 : r_in < 1)
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hUout_open : IsOpen Uout) (hUin_open : IsOpen Uin) (hVseam_open : IsOpen Vseam)
    (hKin_cpt : IsCompact K_in) (hKin_sub : K_in ⊆ Uin)
    (hKin_le1 : ∀ z ∈ K_in, ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
    (hKin_v : ∀ z ∈ K_in, ‖(euc4ToEuc2Prod z).2‖ ≤ ρ)
    (hKin_collar : {z : Euc4 | r_in ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ K_in)
    (hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ Uout)
    (hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out Uout)
    (hFout_bij : ∀ z ∈ Uout, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z))
    (hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ})
    (hFin_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in Uin)
    (hFin_bij : ∀ z ∈ Uin, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in z) ∘ F_in) z))
    (hFin_inj : Set.InjOn F_in K_in)
    (hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ →
      F_in z = F_out z)
    (hDisj : Disjoint
      (F_in '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}))
    (hSeam_in_V : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ Vseam) :
    ∃ (δ Λ_eff : ℝ) (W : Set Euc4) (F_std : Euc4 → M),
      0 < δ ∧ δ ≤ 1 / 8 ∧ δ ≤ (1 - r_in) / 4 ∧
      0 < Λ_eff ∧ Λ_eff ≤ 1 / 2 ∧
      IsOpen W ∧
      (∀ z ∈ Uin, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ → z ∈ W) ∧
      K_in ⊆ W ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_std W ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_std z) ∘ F_std) z)) ∧
      (∀ z ∈ W, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ → F_std z = F_in z) ∧
      (∀ z, 1 - δ / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → F_std z = F_out (collarLinMap Λ_eff z)) ∧
      (∀ z, 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → F_std z ∈ Vseam) ∧
      (∀ z, 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ ρ →
        ∃ q ∈ Uout, 1 / 2 < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < 1 ∧
          ‖(euc4ToEuc2Prod q).2‖ < 3 / 2 ∧ F_std z = F_out q) ∧
      Set.InjOn F_std K_in := by
  classical
  let K_seam : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}
  let K_out : Set Euc4 := {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}
  have hKseam_sub_Kin : K_seam ⊆ K_in := fun z hz => hKin_collar ⟨by linarith [hz.1], hz.1.le, hz.2⟩
  have hKseam_sub_Kout : K_seam ⊆ K_out := fun z hz => ⟨hz.1.ge, by linarith [hz.1], hz.2⟩
  have hKseam_cpt : IsCompact K_seam := by
    have he : K_seam = euc2ProdToEuc4 '' (sphere (0 : Euc2) 1 ×ˢ closedBall (0 : Euc2) ρ) := by
      ext z; constructor
      · intro hz; exact ⟨euc4ToEuc2Prod z, ⟨mem_sphere_zero_iff_norm.mpr hz.1,
          mem_closedBall_zero_iff.mpr hz.2⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨p, ⟨hu, hv⟩, rfl⟩
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 p)).1‖ = 1 ∧ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 p)).2‖ ≤ ρ
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨mem_sphere_zero_iff_norm.mp hu, mem_closedBall_zero_iff.mp hv⟩
    rw [he]
    exact ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).image contDiff_euc2ProdToEuc4.continuous
  have hKseam_ne : K_seam.Nonempty := ⟨euc2ProdToEuc4 (torusBaseE0, 0), by
    simp [K_seam, euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0, hρ0.le]⟩
  have hKout_cpt : IsCompact K_out := by
    have hcl : IsClosed K_out :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    have hbd : Bornology.IsBounded K_out :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2 + ε₀ + ρ)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4ToEuc2Prod]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
          hz.1, hz.2.1, hz.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  -- Open diffeomorphism inverses for `F_out` on `K_out` (with `1/2 < ‖q.1‖` and `‖q.2‖ < 3/2`) and `F_in` on `K_in`:
  let Uout_box : Set Euc4 := Uout ∩ {q : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).2‖ < 3 / 2}
  have hUoutBox_open : IsOpen Uout_box :=
    hUout_open.inter ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hKout_UoutBox : K_out ⊆ Uout_box := fun z hz =>
    ⟨hOut_sub hz, by linarith [hz.1], by linarith [hz.2.2, hρ1]⟩
  obtain ⟨W_out0, inv_out0, hWout0_open, hKout_Wout0, hWout0_UoutBox, hFout_inj_W0, hFWout0_open,
    hinv0_cd, hinv0_left, hinv0_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUoutBox_open hKout_cpt hKout_UoutBox
      (hFout_cd.mono inter_subset_left) (fun z hz => hFout_bij z hz.1) hFout_inj
  have hWout0_Uout : W_out0 ⊆ Uout := hWout0_UoutBox.trans inter_subset_left
  obtain ⟨W_in, inv_in, hWin_open, hKin_Win, hWin_Uin, hFin_inj_W, hFWin_open,
    hinvIn_cd, hinvIn_left, hinvIn_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUin_open hKin_cpt hKin_sub hFin_cd hFin_bij hFin_inj
  -- Step 1: Initial transition `T₀ = inv_out0 ∘ F_in` has positive radial derivative on `K_seam`:
  let U_T0 : Set Euc4 := (Uin ∩ W_out0) ∩ (Uin ∩ F_in ⁻¹' (F_out '' W_out0))
  have hUT0_open : IsOpen U_T0 :=
    (hUin_open.inter hWout0_open).inter (hFin_cd.continuousOn.isOpen_inter_preimage hUin_open hFWout0_open)
  have hKseam_UT0 : K_seam ⊆ U_T0 := fun z hz =>
    ⟨⟨hKin_sub (hKseam_sub_Kin hz), hKout_Wout0 (hKseam_sub_Kout hz)⟩,
      ⟨hKin_sub (hKseam_sub_Kin hz),
        by rw [mem_preimage, hAgree z hz.1 hz.2]; exact ⟨z, hKout_Wout0 (hKseam_sub_Kout hz), rfl⟩⟩⟩
  let T₀ : Euc4 → Euc4 := inv_out0 ∘ F_in
  have hT0_cd : ContDiffOn ℝ ∞ T₀ U_T0 :=
    contMDiffOn_iff_contDiffOn.mp
      (hinv0_cd.comp (hFin_cd.mono (inter_subset_left.trans inter_subset_left)) (fun _ hz => hz.2.2))
  have hT0_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → T₀ z = z :=
    fun z h1 h2 => by
      change inv_out0 (F_in z) = z
      rw [hAgree z h1 h2, hinv0_left z (hKout_Wout0 (hKseam_sub_Kout ⟨h1, h2⟩))]
  have hT0_rad_pos : ∀ z ∈ K_seam,
      0 < inner ℝ (fderiv ℝ T₀ z (collarRadUnit z)) (collarRadUnit z) := by
    intro z hz
    have h1 := hz.1; have h2 := hz.2
    have hzUT0 : z ∈ U_T0 := hKseam_UT0 hz
    have her_norm : ‖collarRadUnit z‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp (by rw [h1]; norm_num))
    have hT0_bij : Function.Bijective (fderiv ℝ T₀ z) := by
      let e := chartAt Euc4 (F_in z)
      have hT_ev : T₀ =ᶠ[𝓝 z] (inv_out0 ∘ e.symm) ∘ (e ∘ F_in) := by
        have hopen1 : IsOpen (U_T0 ∩ F_in ⁻¹' e.source) :=
          (hFin_cd.continuousOn.mono (inter_subset_left.trans inter_subset_left)).isOpen_inter_preimage
            hUT0_open e.open_source
        filter_upwards [hopen1.mem_nhds ⟨hzUT0, mem_chart_source Euc4 (F_in z)⟩] with w hw
        change inv_out0 (F_in w) = inv_out0 (e.symm (e (F_in w)))
        rw [e.left_inv hw.2]
      have hFin_e : ContDiffAt ℝ ∞ (e ∘ F_in) z :=
        contMDiffAt_iff_contDiffAt.mp
          ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
            (mem_chart_source Euc4 _)).comp z (hFin_cd.contMDiffAt (hUin_open.mem_nhds hzUT0.1.1)))
      have hinv_e : ContDiffAt ℝ ∞ (inv_out0 ∘ e.symm) (e (F_in z)) :=
        contMDiffAt_iff_contDiffAt.mp
          ((hinv0_cd.contMDiffAt (hFWout0_open.mem_nhds
            (by rw [e.left_inv (mem_chart_source Euc4 _)]; exact hzUT0.2.2))).comp (e (F_in z))
            (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
              (e.map_source (mem_chart_source Euc4 _))))
      have hinv_bij : Function.Bijective (fderiv ℝ (inv_out0 ∘ e.symm) (e (F_in z))) := by
        have hFout_e : ContDiffAt ℝ ∞ (e ∘ F_out) z :=
          contMDiffAt_iff_contDiffAt.mp
            ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
              (by rw [← hAgree z h1 h2]; exact mem_chart_source Euc4 _)).comp z
              (hFout_cd.contMDiffAt (hUout_open.mem_nhds (hWout0_Uout hzUT0.1.2))))
        have hcomp_id : ((inv_out0 ∘ e.symm) ∘ (e ∘ F_out)) =ᶠ[𝓝 z] id := by
          have hopen2 : IsOpen (W_out0 ∩ F_out ⁻¹' e.source) :=
            (hFout_cd.continuousOn.mono hWout0_Uout).isOpen_inter_preimage hWout0_open e.open_source
          filter_upwards [hopen2.mem_nhds ⟨hzUT0.1.2, by
            rw [mem_preimage, ← hAgree z h1 h2]; exact mem_chart_source Euc4 _⟩] with w hw
          change inv_out0 (e.symm (e (F_out w))) = w
          rw [e.left_inv hw.2, hinv0_left w hw.1]
        have hval : (e ∘ F_out) z = e (F_in z) := congrArg e (hAgree z h1 h2).symm
        have hfd := fderiv_comp z (hval ▸ hinv_e.differentiableAt (by simp)) (hFout_e.differentiableAt (by simp))
        rw [hcomp_id.fderiv_eq, fderiv_id, hval] at hfd
        have hsurj : Function.Surjective (fderiv ℝ (inv_out0 ∘ e.symm) (e (F_in z))) := fun y =>
          ⟨fderiv ℝ (e ∘ F_out) z y, by
            have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
            simpa using this.symm⟩
        exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
      rw [hT_ev.fderiv_eq, fderiv_comp z (hinv_e.differentiableAt (by simp)) (hFin_e.differentiableAt (by simp))]
      exact hinv_bij.comp (hFin_bij z hzUT0.1.1)
    have hr_ne : inner ℝ (fderiv ℝ T₀ z (collarRadUnit z)) (collarRadUnit z) ≠ 0 := by
      intro hr0
      have hfv := fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2 hUT0_open hρ0 hKseam_UT0 hT0_cd hT0_id hz hr0
      have hEq : fderiv ℝ T₀ z (collarRadUnit z) = collarRadUnit z := hT0_bij.1 hfv
      rw [hEq, real_inner_self_eq_norm_sq, her_norm] at hr0; norm_num at hr0
    have hlt_rad : ∀ z' : Euc4, ‖(euc4ToEuc2Prod z').1‖ = 1 → ‖(euc4ToEuc2Prod z').2‖ < ρ →
        0 ≤ inner ℝ (fderiv ℝ T₀ z' (collarRadUnit z')) (collarRadUnit z') := by
      intro z' h1' h2'
      by_contra hneg'; push Not at hneg'
      have hz'UT0 : z' ∈ U_T0 := hKseam_UT0 ⟨h1', h2'.le⟩
      have hγ_d : HasDerivAt (fun t : ℝ => z' - t • collarRadUnit z') (-collarRadUnit z') 0 := by
        simpa [sub_eq_add_neg, smul_neg] using
          ((hasDerivAt_id (0 : ℝ)).smul_const (-collarRadUnit z')).const_add z'
      have hT_at : HasFDerivAt T₀ (fderiv ℝ T₀ z') (z' - (0 : ℝ) • collarRadUnit z') := by
        rw [zero_smul, sub_zero]
        exact ((hT0_cd.contDiffAt (hUT0_open.mem_nhds hz'UT0)).differentiableAt (by simp)).hasFDerivAt
      have hTγ_d : HasDerivAt (fun t : ℝ => T₀ (z' - t • collarRadUnit z'))
          (-(fderiv ℝ T₀ z' (collarRadUnit z'))) 0 :=
        (map_neg (fderiv ℝ T₀ z') (collarRadUnit z')) ▸ hT_at.comp_hasDerivAt 0 hγ_d
      let f_sq : ℝ → ℝ := fun t => ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).1‖ ^ 2
      have hf_sq_d : HasDerivAt f_sq (-2 * inner ℝ (fderiv ℝ T₀ z' (collarRadUnit z')) (collarRadUnit z')) 0 := by
        have h1d := euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hTγ_d
        have h2d := h1d.inner ℝ h1d
        rw [show (fun t => inner ℝ ((euc4FstCLM ∘ fun s => T₀ (z' - s • collarRadUnit z')) t)
            ((euc4FstCLM ∘ fun s => T₀ (z' - s • collarRadUnit z')) t)) = f_sq from
          funext fun t => real_inner_self_eq_norm_sq _] at h2d
        refine h2d.congr_deriv ?_
        have hTz' : T₀ z' = z' := hT0_id z' h1' h2'.le
        simp only [Function.comp_apply, zero_smul, sub_zero, hTz', ContinuousLinearMap.map_neg, euc4FstCLM,
          ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, inner_neg_left, inner_neg_right]
        have hin := inner_collarRadUnit z' (fderiv ℝ T₀ z' (collarRadUnit z'))
        simp only [h1', inv_one, one_smul] at hin
        rw [real_inner_comm (euc4ToEuc2Prod ((fderiv ℝ T₀ z') (collarRadUnit z'))).1 _, ← hin]; ring
      have hpos_d : 0 < -2 * inner ℝ (fderiv ℝ T₀ z' (collarRadUnit z')) (collarRadUnit z') := by linarith
      have hslope_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 < f_sq t := by
        filter_upwards [hf_sq_d.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos_d),
          self_mem_nhdsWithin] with t ht ht0
        have hf0 : f_sq 0 = 1 := by simp [f_sq, hT0_id z' h1' h2'.le, h1']
        have hgt : 0 < t⁻¹ * (f_sq t - 1) := by simpa [smul_eq_mul, hf0] using ht
        have := mul_pos (show 0 < t from ht0) hgt
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht0), one_mul] at this; linarith
      have hcont_Tγ : ContinuousAt (fun t : ℝ => T₀ (z' - t • collarRadUnit z')) 0 := hTγ_d.continuousAt
      have hmem_UT_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), z' - t • collarRadUnit z' ∈ U_T0 :=
        nhdsWithin_le_nhds (hγ_d.continuousAt.preimage_mem_nhds (by simpa using hUT0_open.mem_nhds hz'UT0))
      have hmem_v_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).2‖ < ρ :=
        nhdsWithin_le_nhds (((continuous_norm.comp euc4SndCLM.continuous).continuousAt.comp hcont_Tγ).preimage_mem_nhds
          (t := Iio ρ) (by
            simp only [Function.comp_apply, zero_smul, sub_zero, hT0_id z' h1' h2'.le, euc4SndCLM,
              ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
            exact Iio_mem_nhds h2'))
      have hmem_u_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).1‖ < 1 + ε₀ :=
        nhdsWithin_le_nhds (((continuous_norm.comp euc4FstCLM.continuous).continuousAt.comp hcont_Tγ).preimage_mem_nhds
          (t := Iio (1 + ε₀)) (by
            simp only [Function.comp_apply, zero_smul, sub_zero, hT0_id z' h1' h2'.le, euc4FstCLM,
              ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, h1']
            exact Iio_mem_nhds (by linarith)))
      have ht_small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 - r_in :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
      have hall_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 1 < f_sq t ∧ z' - t • collarRadUnit z' ∈ U_T0 ∧
          ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).2‖ < ρ ∧
          ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).1‖ < 1 + ε₀ ∧ t < 1 - r_in := by
        filter_upwards [self_mem_nhdsWithin, hslope_ev, hmem_UT_ev, hmem_v_ev, hmem_u_ev, ht_small] with
          t ht0 hgt1 htUT htv htu ht1
        exact ⟨ht0, hgt1, htUT, htv, htu, ht1⟩
      obtain ⟨t, ht0, hgt1, htUT, htv, htu, ht1⟩ := hall_ev.exists
      have hzt_u_eq : ‖(euc4ToEuc2Prod (z' - t • collarRadUnit z')).1‖ = 1 - t := by
        have hEq : (euc4ToEuc2Prod (z' - t • collarRadUnit z')).1 = (1 - t) • (euc4ToEuc2Prod z').1 := by
          have her' : collarRadUnit z' = euc2ProdToEuc4 ((euc4ToEuc2Prod z').1, 0) := by simp [collarRadUnit, h1']
          rw [her']; ext i; fin_cases i <;> simp [euc4ToEuc2Prod, euc2ProdToEuc4, sub_mul]
        rw [hEq, norm_smul, Real.norm_eq_abs, h1', mul_one, abs_of_pos (by linarith)]
      have hzt_v_eq : (euc4ToEuc2Prod (z' - t • collarRadUnit z')).2 = (euc4ToEuc2Prod z').2 := by
        have her' : collarRadUnit z' = euc2ProdToEuc4 ((euc4ToEuc2Prod z').1, 0) := by simp [collarRadUnit, h1']
        rw [her']; ext i; fin_cases i <;> simp [euc4ToEuc2Prod, euc2ProdToEuc4]
      have hzt_in : z' - t • collarRadUnit z' ∈ K_in ∩ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1} :=
        ⟨hKin_collar ⟨by linarith, by linarith [show 0 < t from ht0], by rw [hzt_v_eq]; exact h2'.le⟩,
          by change ‖(euc4ToEuc2Prod (z' - t • collarRadUnit z')).1‖ < 1; linarith [show 0 < t from ht0]⟩
      have hTzt_out : T₀ (z' - t • collarRadUnit z') ∈ K_out :=
        ⟨by nlinarith [norm_nonneg (euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).1, hgt1], htu.le, htv.le⟩
      exact Set.disjoint_left.mp hDisj ⟨_, hzt_in, rfl⟩
        ⟨_, hTzt_out, hinv0_right (F_in (z' - t • collarRadUnit z')) htUT.2.2⟩
    have hr_nonneg : 0 ≤ inner ℝ (fderiv ℝ T₀ z (collarRadUnit z)) (collarRadUnit z) := by
      let zn : ℕ → Euc4 := fun n =>
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (1 - 1 / ((n : ℝ) + 2)) • (euc4ToEuc2Prod z).2)
      have hzn_tend : Tendsto zn atTop (𝓝 z) := by
        have h10 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        have h2t : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • (euc4ToEuc2Prod z).2) atTop
            (𝓝 (euc4ToEuc2Prod z).2) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h10).smul (tendsto_const_nhds (x := (euc4ToEuc2Prod z).2))
        have h3 := (euc2ProdToEuc4CLM.continuous.tendsto _).comp
          ((tendsto_const_nhds (x := (euc4ToEuc2Prod z).1)).prodMk_nhds h2t)
        rwa [show euc2ProdToEuc4CLM ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) = z from euc2ProdToEuc4_euc4ToEuc2Prod z] at h3
      have hzn_nn : ∀ n : ℕ, 0 ≤ inner ℝ (fderiv ℝ T₀ (zn n) (collarRadUnit (zn n))) (collarRadUnit (zn n)) := fun n => by
        have hfac_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
          have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith
        have hfac_lt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
        refine hlt_rad (zn n) (by simp [zn, euc4ToEuc2Prod_euc2ProdToEuc4, h1]) ?_
        simp only [zn, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hfac_pos]
        nlinarith [h2, norm_nonneg (euc4ToEuc2Prod z).2]
      have hfd_cont : ContinuousAt (fderiv ℝ T₀) z :=
        (hT0_cd.continuousOn_fderiv_of_isOpen hUT0_open (by simp)).continuousAt (hUT0_open.mem_nhds hzUT0)
      have her_eq_zn : ∀ n : ℕ, collarRadUnit (zn n) = collarRadUnit z := fun n => by
        simp [collarRadUnit, zn, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hlim : Tendsto (fun n : ℕ => inner ℝ (fderiv ℝ T₀ (zn n) (collarRadUnit (zn n))) (collarRadUnit (zn n)))
          atTop (𝓝 (inner ℝ (fderiv ℝ T₀ z (collarRadUnit z)) (collarRadUnit z))) := by
        simp_rw [her_eq_zn]
        exact (((ContinuousLinearMap.apply ℝ Euc4 (collarRadUnit z)).continuous.tendsto _).comp
          (hfd_cont.tendsto.comp hzn_tend)).inner tendsto_const_nhds
      exact ge_of_tendsto hlim (Filter.Eventually.of_forall hzn_nn)
    exact lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
  -- Step 2: Rescale `F_out` by `collarLinMap Λ₀` so `inner (fderiv T z er) er ≥ 4` and `inner (fderiv S z er) er ≤ 1/4`:
  have hrad0_cont : ContinuousOn (fun z => inner ℝ (fderiv ℝ T₀ z (collarRadUnit z)) (collarRadUnit z)) K_seam := by
    have hfd_c := (hT0_cd.continuousOn_fderiv_of_isOpen hUT0_open (by simp)).mono hKseam_UT0
    have her_c : ContinuousOn collarRadUnit K_seam := by
      have hEq : Set.EqOn collarRadUnit (fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) K_seam :=
        fun z hz => by simp [collarRadUnit, hz.1]
      exact (euc2ProdToEuc4CLM.continuous.comp (euc4FstCLM.continuous.prodMk continuous_const)).continuousOn.congr hEq
    exact (hfd_c.clm_apply her_c).inner her_c
  obtain ⟨z_min, hz_min_K, hz_min⟩ := hKseam_cpt.exists_isMinOn hKseam_ne hrad0_cont
  let c_T : ℝ := inner ℝ (fderiv ℝ T₀ z_min (collarRadUnit z_min)) (collarRadUnit z_min)
  have hcT_pos : 0 < c_T := hT0_rad_pos z_min hz_min_K
  let Λ₀ : ℝ := min (c_T / 4) 1
  have hΛ₀_pos : 0 < Λ₀ := lt_min (by positivity) zero_lt_one
  have hΛ₀_le1 : Λ₀ ≤ 1 := min_le_right _ _
  have hΛ₀_le_c4 : Λ₀ ≤ c_T / 4 := min_le_left _ _
  let F_out' : Euc4 → M := F_out ∘ collarLinMap Λ₀
  let Uout' : Set Euc4 := {z : Euc4 | (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖} ∩ collarLinMap Λ₀ ⁻¹' W_out0
  have hUout'_open : IsOpen Uout' :=
    ((collarLinMap_contDiffOn Λ₀).mono (fun z hz => show 0 < ‖(euc4ToEuc2Prod z).1‖ by linarith [show 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ from hz])).continuousOn.isOpen_inter_preimage
      (isOpen_lt continuous_const euc4FstCLM.continuous.norm) hWout0_open
  have hL0_pos_norm : ∀ z : Euc4, 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ →
      0 < 1 - Λ₀ * (1 - ‖(euc4ToEuc2Prod z).1‖) := fun z hz => by nlinarith [hΛ₀_pos, hΛ₀_le1]
  have hKout_maps_Kout : ∀ z ∈ K_out, collarLinMap Λ₀ z ∈ K_out := fun z hz => by
    have hgt12 : (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    refine ⟨?_, ?_, ?_⟩
    · rw [collarLinMap_norm_fst (by linarith) (hL0_pos_norm z hgt12)]; nlinarith [hz.1, hΛ₀_pos]
    · rw [collarLinMap_norm_fst (by linarith) (hL0_pos_norm z hgt12)]; nlinarith [hz.1, hz.2.1, hΛ₀_pos, hΛ₀_le1]
    · rw [collarLinMap_snd]; exact hz.2.2
  have hKout_Uout' : K_out ⊆ Uout' := fun z hz =>
    ⟨show (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ by linarith [hz.1], hKout_Wout0 (hKout_maps_Kout z hz)⟩
  have hFout'_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out' Uout' :=
    (hFout_cd.mono hWout0_Uout).comp
      (((collarLinMap_contDiffOn Λ₀).mono fun z hz =>
        show 0 < ‖(euc4ToEuc2Prod z).1‖ by linarith [show (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ from hz]).contMDiffOn.mono inter_subset_left)
      inter_subset_right
  have hFout'_bij : ∀ z ∈ Uout', Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out' z) ∘ F_out') z) := fun z hz => by
    have hz12 : (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ := hz.1
    have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (F_out (collarLinMap Λ₀ z)) ∘ F_out) (collarLinMap Λ₀ z) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hFout_cd.contMDiffAt (hUout_open.mem_nhds (hWout0_Uout hz.2)))
    have hcd2 : ContDiffAt ℝ ∞ (collarLinMap Λ₀) z :=
      (collarLinMap_contDiffOn Λ₀).contDiffAt
        ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds (show (0 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ by linarith))
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_out (collarLinMap Λ₀ z)) ∘ F_out) ∘ collarLinMap Λ₀) z)
    rw [fderiv_comp z (hcd1.differentiableAt (by simp)) (hcd2.differentiableAt (by simp))]
    exact (hFout_bij _ (hWout0_Uout hz.2)).comp
      (collarLinMap_bijective_fderiv hΛ₀_pos (by linarith) (hL0_pos_norm z hz12))
  have hFout'_inj : Set.InjOn F_out' K_out := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := hFout_inj (hKout_maps_Kout z₁ hz₁) (hKout_maps_Kout z₂ hz₂) hEq
    have h2 := congrArg (collarLinMap Λ₀⁻¹) h1
    rwa [collarLinMap_leftInv hΛ₀_pos (by linarith [hz₁.1]) (hL0_pos_norm z₁ (by linarith [hz₁.1])),
      collarLinMap_leftInv hΛ₀_pos (by linarith [hz₂.1]) (hL0_pos_norm z₂ (by linarith [hz₂.1]))] at h2
  obtain ⟨W_out, inv_out, hWout_open, hKout_Wout, hWout_Uout', hFout'_inj_W, hFWout_open,
    hinvOut_cd, hinvOut_left, hinvOut_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUout'_open hKout_cpt hKout_Uout' hFout'_cd hFout'_bij hFout'_inj
  have hAgree' : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ →
      F_in z = F_out' z := fun z h1 h2 => by
    change F_in z = F_out (collarLinMap Λ₀ z)
    rw [show collarLinMap Λ₀ z = z by simp [collarLinMap, h1, euc2ProdToEuc4_euc4ToEuc2Prod]]
    exact hAgree z h1 h2
  -- Step 3: Common open domain `U_TS` for `T = inv_out ∘ F_in` and `S = inv_in ∘ F_out'`:
  let W_seam : Set Euc4 := W_out ∩ F_out' ⁻¹' (Vseam ∩ (F_in '' W_in))
  have hWseam_open : IsOpen W_seam :=
    (hFout'_cd.continuousOn.mono hWout_Uout').isOpen_inter_preimage hWout_open (hVseam_open.inter hFWin_open)
  have hKseam_Wseam : K_seam ⊆ W_seam := fun z hz =>
    ⟨hKout_Wout (hKseam_sub_Kout hz),
      ⟨hSeam_in_V ⟨z, hz, by rw [← hAgree z hz.1 hz.2, hAgree' z hz.1 hz.2]⟩,
        ⟨z, hKin_Win (hKseam_sub_Kin hz), hAgree' z hz.1 hz.2⟩⟩⟩
  have hFWseam_open : IsOpen (F_out' '' W_seam) :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hUout'_open hFout'_cd hFout'_bij
      hWseam_open (inter_subset_left.trans hWout_Uout')
  let U_TS : Set Euc4 := (W_in ∩ W_seam) ∩ (W_in ∩ F_in ⁻¹' (F_out' '' W_seam))
  have hUTS_open : IsOpen U_TS :=
    (hWin_open.inter hWseam_open).inter
      ((hFin_cd.continuousOn.mono hWin_Uin).isOpen_inter_preimage hWin_open hFWseam_open)
  have hKseam_UTS : K_seam ⊆ U_TS := fun z hz =>
    ⟨⟨hKin_Win (hKseam_sub_Kin hz), hKseam_Wseam hz⟩,
      ⟨hKin_Win (hKseam_sub_Kin hz), ⟨z, hKseam_Wseam hz, (hAgree' z hz.1 hz.2).symm⟩⟩⟩
  let T : Euc4 → Euc4 := inv_out ∘ F_in
  let S : Euc4 → Euc4 := inv_in ∘ F_out'
  have hT_cd : ContDiffOn ℝ ∞ T U_TS :=
    contMDiffOn_iff_contDiffOn.mp
      (hinvOut_cd.comp (hFin_cd.mono ((inter_subset_left.trans inter_subset_left).trans hWin_Uin))
        (fun _ hz => Set.image_mono inter_subset_left hz.2.2))
  have hS_cd : ContDiffOn ℝ ∞ S U_TS :=
    contMDiffOn_iff_contDiffOn.mp
      (hinvIn_cd.comp (hFout'_cd.mono ((inter_subset_left.trans (inter_subset_right.trans inter_subset_left)).trans hWout_Uout'))
        (fun _ hz => hz.1.2.2.2))
  have hT_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → T z = z :=
    fun z h1 h2 => by change inv_out (F_in z) = z; rw [hAgree' z h1 h2, hinvOut_left z (hKout_Wout (hKseam_sub_Kout ⟨h1, h2⟩))]
  have hS_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → S z = z :=
    fun z h1 h2 => by change inv_in (F_out' z) = z; rw [← hAgree' z h1 h2, hinvIn_left z (hKin_Win (hKseam_sub_Kin ⟨h1, h2⟩))]
  have hT_rad_ge4 : ∀ z ∈ K_seam, 4 ≤ inner ℝ (fderiv ℝ T z (collarRadUnit z)) (collarRadUnit z) := by
    intro z hz
    have hzUTS : z ∈ U_TS := hKseam_UTS hz
    have hcomp_ev : (collarLinMap Λ₀ ∘ T) =ᶠ[𝓝 z] T₀ := by
      have hO : IsOpen (U_TS ∩ T ⁻¹' W_out) := hT_cd.continuousOn.isOpen_inter_preimage hUTS_open hWout_open
      filter_upwards [hO.mem_nhds ⟨hzUTS, by rw [mem_preimage, hT_id z hz.1 hz.2]; exact hKout_Wout (hKseam_sub_Kout hz)⟩] with w hw
      have hFout_eq : F_out (collarLinMap Λ₀ (T w)) = F_in w :=
        hinvOut_right (F_in w) (Set.image_mono inter_subset_left hw.1.2.2)
      change collarLinMap Λ₀ (T w) = inv_out0 (F_in w)
      rw [← hFout_eq, hinv0_left _ (hWout_Uout' hw.2).2]
    have hL_cd : ContDiffOn ℝ ∞ (collarLinMap Λ₀) U_TS :=
      (collarLinMap_contDiffOn Λ₀).mono fun w hw => by
        have h12 : (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod w).1‖ := (hWout_Uout' hw.1.2.1).1
        show 0 < ‖(euc4ToEuc2Prod w).1‖; linarith
    have hL_id : ∀ x : Euc4, ‖(euc4ToEuc2Prod x).1‖ = 1 → ‖(euc4ToEuc2Prod x).2‖ ≤ ρ → collarLinMap Λ₀ x = x :=
      fun x h1 _ => by simp [collarLinMap, h1, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hfd_comp := fderiv_comp z
      ((hL_cd.contDiffAt (hUTS_open.mem_nhds (by rw [hT_id z hz.1 hz.2]; exact hzUTS))).differentiableAt (by simp))
      ((hT_cd.contDiffAt (hUTS_open.mem_nhds hzUTS)).differentiableAt (by simp))
    rw [hT_id z hz.1 hz.2, hcomp_ev.fderiv_eq] at hfd_comp
    let er := collarRadUnit z
    have her_norm : ‖er‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp (by rw [hz.1]; norm_num))
    let a : ℝ := inner ℝ (fderiv ℝ T z er) er
    let τ : Euc4 := fderiv ℝ T z er - a • er
    have hτ_perp : inner ℝ τ er = 0 := by
      dsimp only [τ, a]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, her_norm]; simp
    have hLτ : fderiv ℝ (collarLinMap Λ₀) z τ = τ :=
      fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2 hUTS_open hρ0 hKseam_UTS hL_cd hL_id hz hτ_perp
    have hLer : fderiv ℝ (collarLinMap Λ₀) z er = Λ₀ • er := fderiv_collarLinMap_radUnit Λ₀ hz.1
    have hEval : fderiv ℝ T₀ z er = (Λ₀ * a) • er + τ := by
      have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L er) hfd_comp
      simp only [ContinuousLinearMap.comp_apply] at this
      rw [this, show fderiv ℝ T z er = a • er + τ by dsimp only [τ]; abel,
        map_add, map_smul, hLer, hLτ, smul_smul, mul_comm a Λ₀]
    have hInner : inner ℝ (fderiv ℝ T₀ z er) er = Λ₀ * a := by
      rw [hEval, inner_add_left, inner_smul_left, hτ_perp, real_inner_self_eq_norm_sq, her_norm]; simp
    have hge_cT : c_T ≤ Λ₀ * a := by rw [← hInner]; exact hz_min hz
    nlinarith [hΛ₀_pos, hΛ₀_le_c4]
  have hS_rad_bounds : ∀ z ∈ K_seam,
      0 < inner ℝ (fderiv ℝ S z (collarRadUnit z)) (collarRadUnit z) ∧
      inner ℝ (fderiv ℝ S z (collarRadUnit z)) (collarRadUnit z) ≤ 1 / 4 := by
    intro z hz
    have hzUTS : z ∈ U_TS := hKseam_UTS hz
    have hST_ev : (S ∘ T) =ᶠ[𝓝 z] id := by
      have hO : IsOpen (U_TS ∩ T ⁻¹' U_TS) := hT_cd.continuousOn.isOpen_inter_preimage hUTS_open hUTS_open
      filter_upwards [hO.mem_nhds ⟨hzUTS, by rw [mem_preimage, hT_id z hz.1 hz.2]; exact hzUTS⟩] with w hw
      change inv_in (F_out' (inv_out (F_in w))) = w
      rw [hinvOut_right _ (Set.image_mono inter_subset_left hw.1.2.2), hinvIn_left _ hw.1.1.1]
    have hfd_comp := fderiv_comp z
      ((hS_cd.contDiffAt (hUTS_open.mem_nhds (by rw [hT_id z hz.1 hz.2]; exact hzUTS))).differentiableAt (by simp))
      ((hT_cd.contDiffAt (hUTS_open.mem_nhds hzUTS)).differentiableAt (by simp))
    rw [hT_id z hz.1 hz.2, hST_ev.fderiv_eq, fderiv_id] at hfd_comp
    let er := collarRadUnit z
    have her_norm : ‖er‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp (by rw [hz.1]; norm_num))
    let a : ℝ := inner ℝ (fderiv ℝ T z er) er
    have ha_ge4 : 4 ≤ a := hT_rad_ge4 z hz
    let τ : Euc4 := fderiv ℝ T z er - a • er
    have hτ_perp : inner ℝ τ er = 0 := by
      dsimp only [τ, a]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, her_norm]; simp
    have hSτ : fderiv ℝ S z τ = τ :=
      fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2 hUTS_open hρ0 hKseam_UTS hS_cd hS_id hz hτ_perp
    have hEval : a • fderiv ℝ S z er + τ = er := by
      have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L er) hfd_comp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
      rw [show fderiv ℝ T z er = a • er + τ by dsimp only [τ]; abel, map_add, map_smul, hSτ] at this
      exact this.symm
    have hProd : a * inner ℝ (fderiv ℝ S z er) er = 1 := by
      have := congrArg (fun x => inner ℝ x er) hEval
      rw [inner_add_left, inner_smul_left, hτ_perp, real_inner_self_eq_norm_sq, her_norm] at this
      simpa using this
    constructor <;> nlinarith
  -- Step 4: Compact thickening `B_η ⊆ U_TS` and Taylor bounds for `T` and `S`:
  obtain ⟨η, hη_pos, hη_sub⟩ : ∃ η > 0, {z : Euc4 | Metric.infDist z K_seam ≤ η} ⊆ U_TS := by
    obtain ⟨r_th, hr_pos, hr_sub⟩ := hKseam_cpt.exists_thickening_subset_open hUTS_open hKseam_UTS
    refine ⟨r_th / 2, half_pos hr_pos, fun z hz => hr_sub ?_⟩
    rw [Metric.mem_thickening_iff]
    obtain ⟨w, hwK, hdw⟩ := hKseam_cpt.exists_isMinOn hKseam_ne
      (f := fun q : Euc4 => dist z q) (continuous_const.dist continuous_id).continuousOn
    have hEq : Metric.infDist z K_seam = dist z w :=
      le_antisymm (Metric.infDist_le_dist_of_mem hwK) ((Metric.le_infDist hKseam_ne).mpr fun q hq => hdw hq)
    exact ⟨w, hwK, by linarith [show Metric.infDist z K_seam ≤ r_th / 2 from hz]⟩
  let B_η : Set Euc4 := {z : Euc4 | Metric.infDist z K_seam ≤ η}
  have hBη_cpt : IsCompact B_η := by
    have hcl : IsClosed B_η := isClosed_le (Metric.continuous_infDist_pt K_seam) continuous_const
    have hbd : Bornology.IsBounded B_η :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2 + ρ + η)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        obtain ⟨w, hwK, hdw⟩ := hKseam_cpt.exists_isMinOn hKseam_ne
          (f := fun q : Euc4 => dist z q) (continuous_const.dist continuous_id).continuousOn
        have hzw : dist z w ≤ η := by
          have hEq : Metric.infDist z K_seam = dist z w :=
            le_antisymm (Metric.infDist_le_dist_of_mem hwK) ((Metric.le_infDist hKseam_ne).mpr fun q hq => hdw hq)
          linarith [show Metric.infDist z K_seam ≤ η from hz]
        have hw_norm : ‖w‖ ≤ 2 + ρ := by
          have hsq : ‖w‖ ^ 2 = ‖(euc4ToEuc2Prod w).1‖ ^ 2 + ‖(euc4ToEuc2Prod w).2‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
              EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [euc4ToEuc2Prod]; ring
          nlinarith [norm_nonneg w, norm_nonneg (euc4ToEuc2Prod w).2, hwK.1, hwK.2]
        have htri : ‖z‖ ≤ dist z w + ‖w‖ := by rw [dist_eq_norm]; simpa using norm_add_le (z - w) w
        linarith
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hKseam_sub_Bη : K_seam ⊆ B_η := fun x hx => by
    change Metric.infDist x K_seam ≤ η; rw [Metric.infDist_zero_of_mem hx]; exact hη_pos.le
  have hBη_ne : B_η.Nonempty := hKseam_ne.mono hKseam_sub_Bη
  have hfdT_cd : ContDiffOn ℝ ∞ (fderiv ℝ T) U_TS := hT_cd.fderiv_of_isOpen hUTS_open (by simp)
  have hfdS_cd : ContDiffOn ℝ ∞ (fderiv ℝ S) U_TS := hS_cd.fderiv_of_isOpen hUTS_open (by simp)
  obtain ⟨x1T, _, hM1T_max⟩ := hBη_cpt.exists_isMaxOn hBη_ne
    (hT_cd.continuousOn_fderiv_of_isOpen hUTS_open (by simp) |>.mono hη_sub).norm
  obtain ⟨x1S, _, hM1S_max⟩ := hBη_cpt.exists_isMaxOn hBη_ne
    (hS_cd.continuousOn_fderiv_of_isOpen hUTS_open (by simp) |>.mono hη_sub).norm
  obtain ⟨x2T, _, hM2T_max⟩ := hBη_cpt.exists_isMaxOn hBη_ne
    (hfdT_cd.continuousOn_fderiv_of_isOpen hUTS_open (by simp) |>.mono hη_sub).norm
  obtain ⟨x2S, _, hM2S_max⟩ := hBη_cpt.exists_isMaxOn hBη_ne
    (hfdS_cd.continuousOn_fderiv_of_isOpen hUTS_open (by simp) |>.mono hη_sub).norm
  let M1T : ℝ := ‖fderiv ℝ T x1T‖ + 1
  let M1S : ℝ := ‖fderiv ℝ S x1S‖ + 1
  let M2T : ℝ := ‖fderiv ℝ (fderiv ℝ T) x2T‖ + 1
  let M2S : ℝ := ‖fderiv ℝ (fderiv ℝ S) x2S‖ + 1
  have hM1T_pos : 0 < M1T := by positivity
  have hM1S_pos : 0 < M1S := by positivity
  have hM2T_pos : 0 < M2T := by positivity
  have hM2S_pos : 0 < M2S := by positivity
  let C1 : ℝ := M1T + 2
  have hC1_pos : 0 < C1 := by positivity
  let C_rem : ℝ := M1S * M2T + M2S * C1 ^ 2
  have hCrem_pos : 0 < C_rem := by positivity
  let δ_max : ℝ := min (min (η / (2 * C1)) (1 / (8 * C_rem))) ((1 - r_in) / 4)
  have hδmax_pos : 0 < δ_max := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
  -- Step 5: Restrict `U_TS` to `U_blend` so `exists_smooth_collar_blend_4d` forces `δ < δ_max`:
  let U_blend : Set Euc4 := U_TS ∩ {z : Euc4 | 1 - δ_max < ‖(euc4ToEuc2Prod z).1‖}
  have hUblend_open : IsOpen U_blend :=
    hUTS_open.inter (isOpen_lt continuous_const euc4FstCLM.continuous.norm)
  have hKseam_Ublend : K_seam ⊆ U_blend := fun z hz =>
    ⟨hKseam_UTS hz, by change 1 - δ_max < ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1, hδmax_pos]⟩
  obtain ⟨δ, Λ, hδ_pos, hδ_le8, hΛ_pos, hΛ_le12, hTb_in, hTb_out,
    ⟨V_b, hVb_open, hA_Vb, hVb_Ublend, hTb_cd, hTb_bij⟩, hTb_injA, hTb_maps, hTb_lt1⟩ :=
    exists_smooth_collar_blend_4d hUblend_open hρ0 hρ1 hKseam_Ublend
      (hT_cd.mono inter_subset_left) hT_id
      (fun z h1 h2 => by
        have h := hT_rad_ge4 z ⟨h1, h2⟩
        have her : collarRadUnit z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) := by simp [collarRadUnit, h1]
        rw [← her]; linarith)
  have hδ_lt_max : δ < δ_max := by
    let z0 : Euc4 := euc2ProdToEuc4 ((1 - δ) • torusBaseE0, 0)
    have hz0_u : ‖(euc4ToEuc2Prod z0).1‖ = 1 - δ := by
      simp [z0, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (show 0 < 1 - δ by linarith), norm_torusBaseE0]
    have hz0_A : z0 ∈ {z : Euc4 | 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} :=
      ⟨by linarith, by linarith, by simp [z0, euc4ToEuc2Prod_euc2ProdToEuc4, hρ0.le]⟩
    have hz0_U : z0 ∈ U_blend := hVb_Ublend (hA_Vb hz0_A)
    have hgt : 1 - δ_max < ‖(euc4ToEuc2Prod z0).1‖ := hz0_U.2
    linarith
  have hδ_le_rin : δ ≤ (1 - r_in) / 4 := hδ_lt_max.le.trans (min_le_right _ _)
  -- Step 6: Define `F_std` on open `W = W_in' ∪ W_mid`:
  let F_std : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4 then F_in z
    else F_out' (collarBlendMap Λ δ T z)
  let W_in' : Set Euc4 := Uin ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4}
  let W_mid : Set Euc4 := (V_b ∩ {z : Euc4 | 1 - 2 * δ < ‖(euc4ToEuc2Prod z).1‖}) ∩
    collarBlendMap Λ δ T ⁻¹' W_seam
  have hWin'_open : IsOpen W_in' :=
    hUin_open.inter (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
  have hWmid_open : IsOpen W_mid :=
    (hTb_cd.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (hVb_open.inter (isOpen_lt continuous_const euc4FstCLM.continuous.norm)) hWseam_open
  let W : Set Euc4 := W_in' ∪ W_mid
  have hW_open : IsOpen W := hWin'_open.union hWmid_open
  have hFstd_Win : ∀ z ∈ W_in', F_std z = F_in z := fun z hz => by
    dsimp only [F_std]; exact ite_eq_left hz.2
  have hFstd_Wmid : ∀ z ∈ W_mid, F_std z = F_out' (collarBlendMap Λ δ T z) := fun z hz => by
    dsimp only [F_std]
    split_ifs with hlt
    · rw [hTb_in z (by linarith [show 1 - 2 * δ < ‖(euc4ToEuc2Prod z).1‖ from hz.1.2]) hlt.le]
      have hzUT : z ∈ U_TS := (hVb_Ublend hz.1.1).1
      exact (hinvOut_right (F_in z) (Set.image_mono inter_subset_left hzUT.2.2)).symm
    · rfl
  have hUin_W : ∀ z ∈ Uin, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ → z ∈ W := fun z hz hu =>
    Or.inl ⟨hz, by change ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4; linarith⟩
  have hKin_W : K_in ⊆ W := fun z hz => by
    by_cases h1 : ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4
    · exact Or.inl ⟨hKin_sub hz, h1⟩
    · push Not at h1
      have hzA : 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ :=
        ⟨by linarith, hKin_le1 z hz, hKin_v z hz⟩
      exact Or.inr ⟨⟨hA_Vb hzA, by change 1 - 2 * δ < _; linarith⟩, (hTb_maps z hzA).1.1.2⟩
  -- Step 7: Key global injectivity estimate `1 - δ < ‖(S (collarBlendMap Λ δ T z)).1‖` on `1 - 3δ/4 < ‖u‖ < 1`:
  have hS_blend_gt : ∀ z : Euc4, 1 - 3 * δ / 4 < ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ < 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ →
      1 - δ < ‖(euc4ToEuc2Prod (S (collarBlendMap Λ δ T z))).1‖ := by
    intro z hlo hlt hv
    let r : ℝ := ‖(euc4ToEuc2Prod z).1‖
    have hr_pos : 0 < r := by linarith
    let u₀ : Euc2 := r⁻¹ • (euc4ToEuc2Prod z).1
    have hu₀ : ‖u₀‖ = 1 := by
      dsimp only [u₀]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']
    let w : Euc4 := euc2ProdToEuc4 (u₀, (euc4ToEuc2Prod z).2)
    have hwK : w ∈ K_seam := ⟨by simp [w, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀],
      by simp [w, euc4ToEuc2Prod_euc2ProdToEuc4, hv]⟩
    let er : Euc4 := collarRadUnit w
    have her_eq : er = euc2ProdToEuc4 (u₀, 0) := by simp [er, collarRadUnit, w, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀]
    have her_norm : ‖er‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp (by simp [w, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀]))
    have hzw : z - w = (r - 1) • er := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, her_eq]
      change euc2ProdToEuc4CLM ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) -
        euc2ProdToEuc4CLM (u₀, (euc4ToEuc2Prod z).2) = (r - 1) • euc2ProdToEuc4CLM (u₀, 0)
      rw [← map_sub, ← map_smul]; congr 1; apply Prod.ext
      · simp only [Prod.fst_sub, Prod.smul_fst]; ext i; dsimp only [u₀]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hr_pos.ne']
      · simp
    have hzw_norm : ‖z - w‖ = 1 - r := by
      rw [hzw, norm_smul, Real.norm_eq_abs, her_norm, mul_one, abs_of_neg (by linarith)]; ring
    have hLw : collarLinMap Λ z - w = (Λ * (r - 1)) • er := by
      dsimp only [collarLinMap, w]; rw [her_eq]
      change euc2ProdToEuc4CLM (((1 - Λ * (1 - r)) * r⁻¹) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) -
        euc2ProdToEuc4CLM (u₀, (euc4ToEuc2Prod z).2) = (Λ * (r - 1)) • euc2ProdToEuc4CLM (u₀, 0)
      rw [← map_sub, ← map_smul]; congr 1; apply Prod.ext
      · simp only [Prod.fst_sub, Prod.smul_fst]; ext i; dsimp only [u₀]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · simp
    have h1mr_lt : 1 - r < δ := by linarith
    have hball_sub_Bη : Metric.closedBall w (C1 * (1 - r)) ⊆ B_η := fun x hx => by
      have hdx : dist x w ≤ η := by
        have h1 : dist x w ≤ C1 * (1 - r) := Metric.mem_closedBall.mp hx
        have h2 : δ_max ≤ η / (2 * C1) := (min_le_left _ _).trans (min_le_left _ _)
        have h3 : C1 * δ_max ≤ η / 2 := by
          have := mul_le_mul_of_nonneg_left h2 hC1_pos.le
          have hEq : C1 * (η / (2 * C1)) = η / 2 := by field_simp [hC1_pos.ne']
          linarith
        nlinarith [hδ_lt_max, h1mr_lt]
      exact (Metric.infDist_le_dist_of_mem hwK).trans hdx
    have hball_sub_UTS : Metric.closedBall w (C1 * (1 - r)) ⊆ U_TS := hball_sub_Bη.trans hη_sub
    have hz_ball : z ∈ Metric.closedBall w (C1 * (1 - r)) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hzw_norm]
      have hC1_ge1 : 1 ≤ C1 := by dsimp only [C1]; linarith
      nlinarith
    have hTz_norm : ‖T z - w‖ ≤ M1T * (1 - r) := by
      have hconv := convex_closedBall w (C1 * (1 - r))
      have hlip := hconv.norm_image_sub_le_of_norm_fderiv_le (f := T) (C := M1T)
        (fun x hx => ((hT_cd.contDiffAt (hUTS_open.mem_nhds (hball_sub_UTS hx))).differentiableAt (by simp)))
        (fun x hx => by have hm : ‖fderiv ℝ T x‖ ≤ ‖fderiv ℝ T x1T‖ := hM1T_max (hball_sub_Bη hx); dsimp only [M1T]; linarith)
        (Metric.mem_closedBall_self (by nlinarith)) hz_ball
      rw [hT_id w hwK.1 hwK.2, hzw_norm] at hlip; exact hlip
    let φ : ℝ := collarCut δ z
    have hφ0 : 0 ≤ φ := Real.smoothTransition.nonneg _
    have hφ1 : φ ≤ 1 := Real.smoothTransition.le_one _
    let y : Euc4 := collarBlendMap Λ δ T z
    have hyw : y - w = φ • (T z - w) + (1 - φ) • (collarLinMap Λ z - w) := by
      dsimp only [y, collarBlendMap, φ]; rw [smul_sub, smul_sub, sub_smul (1 : ℝ) φ w, one_smul]; abel
    have hyw_norm : ‖y - w‖ ≤ C1 * (1 - r) := by
      rw [hyw]
      have hL_norm : ‖collarLinMap Λ z - w‖ ≤ 1 - r := by
        rw [hLw, norm_smul, Real.norm_eq_abs, her_norm, mul_one, abs_mul, abs_of_pos hΛ_pos,
          abs_of_neg (by linarith)]; nlinarith
      calc ‖φ • (T z - w) + (1 - φ) • (collarLinMap Λ z - w)‖
          ≤ ‖φ • (T z - w)‖ + ‖(1 - φ) • (collarLinMap Λ z - w)‖ := norm_add_le _ _
        _ = φ * ‖T z - w‖ + (1 - φ) * ‖collarLinMap Λ z - w‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hφ0, abs_of_nonneg (by linarith)]
        _ ≤ 1 * (M1T * (1 - r)) + 1 * (1 - r) := add_le_add
            (mul_le_mul hφ1 hTz_norm (norm_nonneg _) zero_le_one)
            (mul_le_mul (by linarith) hL_norm (norm_nonneg _) zero_le_one)
        _ ≤ C1 * (1 - r) := by dsimp only [C1]; nlinarith
    have hy_ball : y ∈ Metric.closedBall w (C1 * (1 - r)) := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hyw_norm
    have hremT : ‖T z - w - fderiv ℝ T w (z - w)‖ ≤ M2T * (1 - r) ^ 2 := by
      have h := quadratic_taylor_rem_euc4 hUTS_open hT_cd hM2T_pos.le hball_sub_UTS hz_ball
        (fun x hx => by have hm : ‖fderiv ℝ (fderiv ℝ T) x‖ ≤ ‖fderiv ℝ (fderiv ℝ T) x2T‖ := hM2T_max (hball_sub_Bη hx); dsimp only [M2T]; linarith)
      rwa [hT_id w hwK.1 hwK.2, hzw_norm] at h
    have hremS : ‖S y - w - fderiv ℝ S w (y - w)‖ ≤ M2S * (C1 * (1 - r)) ^ 2 := by
      have h := quadratic_taylor_rem_euc4 hUTS_open hS_cd hM2S_pos.le hball_sub_UTS hy_ball
        (fun x hx => by have hm : ‖fderiv ℝ (fderiv ℝ S) x‖ ≤ ‖fderiv ℝ (fderiv ℝ S) x2S‖ := hM2S_max (hball_sub_Bη hx); dsimp only [M2S]; linarith)
      rw [hS_id w hwK.1 hwK.2] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by nlinarith)]; exact hyw_norm)) hM2S_pos.le)
    have hST_lin : fderiv ℝ S w (fderiv ℝ T w (z - w)) = z - w := by
      have hST_ev : (S ∘ T) =ᶠ[𝓝 w] id := by
        have hO : IsOpen (U_TS ∩ T ⁻¹' U_TS) := hT_cd.continuousOn.isOpen_inter_preimage hUTS_open hUTS_open
        filter_upwards [hO.mem_nhds ⟨hKseam_UTS hwK, by rw [mem_preimage, hT_id w hwK.1 hwK.2]; exact hKseam_UTS hwK⟩] with x hx
        change inv_in (F_out' (inv_out (F_in x))) = x
        rw [hinvOut_right _ (Set.image_mono inter_subset_left hx.1.2.2), hinvIn_left _ hx.1.1.1]
      have hcomp := fderiv_comp w
        ((hS_cd.contDiffAt (hUTS_open.mem_nhds (by rw [hT_id w hwK.1 hwK.2]; exact hKseam_UTS hwK))).differentiableAt (by simp))
        ((hT_cd.contDiffAt (hUTS_open.mem_nhds (hKseam_UTS hwK))).differentiableAt (by simp))
      rw [hT_id w hwK.1 hwK.2, hST_ev.fderiv_eq, fderiv_id] at hcomp
      simpa using (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L (z - w)) hcomp).symm
    have hM1S_w : ‖fderiv ℝ S w‖ ≤ M1S := by
      have hm : ‖fderiv ℝ S w‖ ≤ ‖fderiv ℝ S x1S‖ := hM1S_max (hKseam_sub_Bη hwK); dsimp only [M1S]; linarith
    let R_T : Euc4 := T z - w - fderiv ℝ T w (z - w)
    let R_S : Euc4 := S y - w - fderiv ℝ S w (y - w)
    have hSy_split : S y - w = φ • (r - 1) • er + (1 - φ) • (Λ * (r - 1)) • fderiv ℝ S w er +
        φ • fderiv ℝ S w R_T + R_S := by
      have h1 : fderiv ℝ S w (y - w) = φ • fderiv ℝ S w (T z - w) + (1 - φ) • fderiv ℝ S w (collarLinMap Λ z - w) := by
        rw [hyw, map_add, map_smul, map_smul]
      have h2 : fderiv ℝ S w (T z - w) = (r - 1) • er + fderiv ℝ S w R_T := by
        have hEq : T z - w = fderiv ℝ T w (z - w) + R_T := by dsimp only [R_T]; abel
        rw [hEq, map_add, hST_lin, hzw]
      have h3 : fderiv ℝ S w (collarLinMap Λ z - w) = (Λ * (r - 1)) • fderiv ℝ S w er := by rw [hLw, map_smul]
      have h4 : S y - w = fderiv ℝ S w (y - w) + R_S := by dsimp only [R_S]; abel
      rw [h4, h1, h2, h3, smul_add]; abel
    have hRT_in : |inner ℝ (φ • fderiv ℝ S w R_T) er| ≤ M1S * M2T * (1 - r) ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [her_norm, mul_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg hφ0]
      have h1 : ‖fderiv ℝ S w R_T‖ ≤ M1S * (M2T * (1 - r) ^ 2) :=
        ((fderiv ℝ S w).le_opNorm R_T).trans (mul_le_mul hM1S_w hremT (norm_nonneg _) hM1S_pos.le)
      have h2 := mul_le_mul hφ1 h1 (norm_nonneg _) zero_le_one
      linarith
    have hRS_in : |inner ℝ R_S er| ≤ M2S * C1 ^ 2 * (1 - r) ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [her_norm, mul_one]; change ‖S y - w - fderiv ℝ S w (y - w)‖ ≤ _
      simpa [mul_pow, mul_assoc] using hremS
    obtain ⟨hs_pos, hs_le⟩ := hS_rad_bounds w hwK
    have hcoef_le1 : φ + (1 - φ) * (Λ * inner ℝ (fderiv ℝ S w er) er) ≤ 1 := by
      have hΛs : Λ * inner ℝ (fderiv ℝ S w er) er ≤ 1 := by nlinarith
      nlinarith
    have hSy_inner : r - C_rem * (1 - r) ^ 2 ≤ inner ℝ (S y) er := by
      have hw_er : inner ℝ w er = 1 := by
        rw [her_eq]
        change inner ℝ (euc2ProdToEuc4 (u₀, (euc4ToEuc2Prod z).2)) (euc2ProdToEuc4 (u₀, 0)) = 1
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        have hu2 : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
          have h := congrArg (· ^ 2) hu₀
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
          simpa [Real.norm_eq_abs, sq_abs] using h
        simp [euc2ProdToEuc4, dotProduct, Fin.sum_univ_four]; linarith
      have hdiff : inner ℝ (S y - w) er =
          (φ + (1 - φ) * (Λ * inner ℝ (fderiv ℝ S w er) er)) * (r - 1) +
          inner ℝ (φ • fderiv ℝ S w R_T) er + inner ℝ R_S er := by
        rw [hSy_split, inner_add_left, inner_add_left, inner_add_left, inner_smul_left,
          inner_smul_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, her_norm]
        simp; ring
      have hmain : r - 1 ≤ (φ + (1 - φ) * (Λ * inner ℝ (fderiv ℝ S w er) er)) * (r - 1) := by nlinarith
      rw [inner_sub_left, hw_er] at hdiff
      dsimp only [C_rem]; linarith [(abs_le.mp hRT_in).1, (abs_le.mp hRS_in).1]
    have hnorm_ge : inner ℝ (S y) er ≤ ‖(euc4ToEuc2Prod (S y)).1‖ := by
      have h1 : inner ℝ (S y) er = inner ℝ (euc4ToEuc2Prod (S y)).1 u₀ := by
        have h := inner_collarRadUnit w (S y)
        rw [show ‖(euc4ToEuc2Prod w).1‖ = 1 by simp [w, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀],
          inv_one, one_smul, show (euc4ToEuc2Prod w).1 = u₀ by simp [w, euc4ToEuc2Prod_euc2ProdToEuc4]] at h
        exact h
      rw [h1]; refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_); rw [hu₀, mul_one]
    have hrem_small : C_rem * (1 - r) ^ 2 < δ / 4 := by
      have h1 : δ < 1 / (8 * C_rem) := lt_of_lt_of_le hδ_lt_max ((min_le_left _ _).trans (min_le_right _ _))
      have h2 : C_rem * δ < 1 / 8 := by
        have := mul_lt_mul_of_pos_left h1 hCrem_pos
        have hEq : C_rem * (1 / (8 * C_rem)) = 1 / 8 := by field_simp [hCrem_pos.ne']
        linarith
      nlinarith
    linarith
  -- Step 8: Assemble smoothness, bijectivity, exact values, exterior containment, and global `InjOn F_std K_in`:
  have hFstd_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_std W := by
    intro z hz
    rcases hz with hz1 | hz2
    · exact ((hFin_cd.contMDiffAt (hUin_open.mem_nhds hz1.1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWin'_open.mem_nhds hz1) hFstd_Win)).contMDiffWithinAt
    · have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_out' ∘ collarBlendMap Λ δ T) z :=
        (hFout'_cd.contMDiffAt (hUout'_open.mem_nhds (hWout_Uout' hz2.2.1))).comp z
          (hTb_cd.contMDiffOn.contMDiffAt (hVb_open.mem_nhds hz2.1.1))
      exact (hmd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWmid_open.mem_nhds hz2) hFstd_Wmid)).contMDiffWithinAt
  have hFstd_bij : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_std z) ∘ F_std) z) := by
    intro z hz
    rcases hz with hz1 | hz2
    · have hev : (chartAt Euc4 (F_std z) ∘ F_std) =ᶠ[𝓝 z] (chartAt Euc4 (F_in z) ∘ F_in) := by
        filter_upwards [hWin'_open.mem_nhds hz1] with w hw
        simp only [Function.comp_def, hFstd_Win w hw, hFstd_Win z hz1]
      rw [hev.fderiv_eq]; exact hFin_bij z hz1.1
    · have hev : (chartAt Euc4 (F_std z) ∘ F_std) =ᶠ[𝓝 z]
          ((chartAt Euc4 (F_out' (collarBlendMap Λ δ T z)) ∘ F_out') ∘ collarBlendMap Λ δ T) := by
        filter_upwards [hWmid_open.mem_nhds hz2] with w hw
        simp only [Function.comp_def, hFstd_Wmid w hw, hFstd_Wmid z hz2]
      have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (F_out' (collarBlendMap Λ δ T z)) ∘ F_out') (collarBlendMap Λ δ T z) :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hFout'_cd.contMDiffAt (hUout'_open.mem_nhds (hWout_Uout' hz2.2.1)))
      rw [hev.fderiv_eq, fderiv_comp z (hcd1.differentiableAt (by simp))
        ((hTb_cd.contDiffAt (hVb_open.mem_nhds hz2.1.1)).differentiableAt (by simp))]
      exact (hFout'_bij _ (hWout_Uout' hz2.2.1)).comp (hTb_bij z hz2.1.1)
  have hFstd_A_eq : ∀ z, 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ →
      collarBlendMap Λ δ T z ∈ W_seam ∧ F_std z = F_out' (collarBlendMap Λ δ T z) := fun z h1 h2 h3 => by
    have hzA : 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ :=
      ⟨h1, h2, h3⟩
    have hm : collarBlendMap Λ δ T z ∈ W_seam := (hTb_maps z hzA).1.1.2
    exact ⟨hm, hFstd_Wmid z ⟨⟨hA_Vb hzA, by change 1 - 2 * δ < _; linarith⟩, hm⟩⟩
  have hFstd_inj : Set.InjOn F_std K_in := by
    intro z₁ hz₁ z₂ hz₂ hEq
    by_cases h1 : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 1 - δ
    · by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - δ
      · have he1 : F_std z₁ = F_in z₁ := hFstd_Win z₁ ⟨hKin_sub hz₁, by change _ < 1 - 3 * δ / 4; linarith⟩
        have he2 : F_std z₂ = F_in z₂ := hFstd_Win z₂ ⟨hKin_sub hz₂, by change _ < 1 - 3 * δ / 4; linarith⟩
        rw [he1, he2] at hEq; exact hFin_inj hz₁ hz₂ hEq
      · push Not at h2
        have he1 : F_std z₁ = F_in z₁ := hFstd_Win z₁ ⟨hKin_sub hz₁, by change _ < 1 - 3 * δ / 4; linarith⟩
        by_cases h2b : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - 3 * δ / 4
        · have he2 : F_std z₂ = F_in z₂ := by
            have ⟨_, hE⟩ := hFstd_A_eq z₂ h2.le (hKin_le1 z₂ hz₂) (hKin_v z₂ hz₂)
            rw [hE, hTb_in z₂ (by linarith) h2b]
            have hz2U : z₂ ∈ U_TS := (hVb_Ublend (hA_Vb ⟨h2.le, hKin_le1 z₂ hz₂, hKin_v z₂ hz₂⟩)).1
            exact hinvOut_right (F_in z₂) (Set.image_mono inter_subset_left hz2U.2.2)
          rw [he1, he2] at hEq; exact hFin_inj hz₁ hz₂ hEq
        · push Not at h2b
          by_cases h2c : ‖(euc4ToEuc2Prod z₂).1‖ = 1
          · have he2 : F_std z₂ = F_in z₂ := by
              have ⟨_, hE⟩ := hFstd_A_eq z₂ h2.le (hKin_le1 z₂ hz₂) (hKin_v z₂ hz₂)
              rw [hE, hTb_out z₂ (by linarith) (by linarith),
                show collarLinMap Λ z₂ = z₂ by simp [collarLinMap, h2c, euc2ProdToEuc4_euc4ToEuc2Prod],
                ← hAgree' z₂ h2c (hKin_v z₂ hz₂)]
            rw [he1, he2] at hEq; exact hFin_inj hz₁ hz₂ hEq
          · have h2lt : ‖(euc4ToEuc2Prod z₂).1‖ < 1 := lt_of_le_of_ne (hKin_le1 z₂ hz₂) h2c
            have ⟨hm2, he2⟩ := hFstd_A_eq z₂ h2.le (hKin_le1 z₂ hz₂) (hKin_v z₂ hz₂)
            have hS_eq : S (collarBlendMap Λ δ T z₂) = z₁ := by
              change inv_in (F_out' (collarBlendMap Λ δ T z₂)) = z₁
              rw [← he2, ← hEq, he1, hinvIn_left z₁ (hKin_Win hz₁)]
            have hgt := hS_blend_gt z₂ h2b h2lt (hKin_v z₂ hz₂)
            rw [hS_eq] at hgt; linarith
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - δ
      · exfalso
        have he2 : F_std z₂ = F_in z₂ := hFstd_Win z₂ ⟨hKin_sub hz₂, by change _ < 1 - 3 * δ / 4; linarith⟩
        by_cases h1b : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 1 - 3 * δ / 4
        · have he1 : F_std z₁ = F_in z₁ := by
            have ⟨_, hE⟩ := hFstd_A_eq z₁ h1.le (hKin_le1 z₁ hz₁) (hKin_v z₁ hz₁)
            rw [hE, hTb_in z₁ (by linarith) h1b]
            have hz1U : z₁ ∈ U_TS := (hVb_Ublend (hA_Vb ⟨h1.le, hKin_le1 z₁ hz₁, hKin_v z₁ hz₁⟩)).1
            exact hinvOut_right (F_in z₁) (Set.image_mono inter_subset_left hz1U.2.2)
          rw [he1, he2] at hEq
          have := hFin_inj hz₁ hz₂ hEq; subst this; linarith
        · push Not at h1b
          by_cases h1c : ‖(euc4ToEuc2Prod z₁).1‖ = 1
          · have he1 : F_std z₁ = F_in z₁ := by
              have ⟨_, hE⟩ := hFstd_A_eq z₁ h1.le (hKin_le1 z₁ hz₁) (hKin_v z₁ hz₁)
              rw [hE, hTb_out z₁ (by linarith) (by linarith),
                show collarLinMap Λ z₁ = z₁ by simp [collarLinMap, h1c, euc2ProdToEuc4_euc4ToEuc2Prod],
                ← hAgree' z₁ h1c (hKin_v z₁ hz₁)]
            rw [he1, he2] at hEq
            have := hFin_inj hz₁ hz₂ hEq; subst this; linarith
          · have h1lt : ‖(euc4ToEuc2Prod z₁).1‖ < 1 := lt_of_le_of_ne (hKin_le1 z₁ hz₁) h1c
            have ⟨_, he1⟩ := hFstd_A_eq z₁ h1.le (hKin_le1 z₁ hz₁) (hKin_v z₁ hz₁)
            have hS_eq : S (collarBlendMap Λ δ T z₁) = z₂ := by
              change inv_in (F_out' (collarBlendMap Λ δ T z₁)) = z₂
              rw [← he1, hEq, he2, hinvIn_left z₂ (hKin_Win hz₂)]
            have hgt := hS_blend_gt z₁ h1b h1lt (hKin_v z₁ hz₁)
            rw [hS_eq] at hgt; linarith
      · push Not at h2
        have ⟨hm1, he1⟩ := hFstd_A_eq z₁ h1.le (hKin_le1 z₁ hz₁) (hKin_v z₁ hz₁)
        have ⟨hm2, he2⟩ := hFstd_A_eq z₂ h2.le (hKin_le1 z₂ hz₂) (hKin_v z₂ hz₂)
        rw [he1, he2] at hEq
        exact hTb_injA ⟨h1.le, hKin_le1 z₁ hz₁, hKin_v z₁ hz₁⟩
          ⟨h2.le, hKin_le1 z₂ hz₂, hKin_v z₂ hz₂⟩ (hFout'_inj_W hm1.1 hm2.1 hEq)
  refine ⟨δ, Λ₀ * Λ, W, F_std, hδ_pos, hδ_le8, hδ_le_rin, mul_pos hΛ₀_pos hΛ_pos, by nlinarith,
    hW_open, hUin_W, hKin_W, hFstd_cd, hFstd_bij,
    fun z _ hu => by dsimp only [F_std]; exact ite_eq_left (by linarith), ?_, ?_, ?_, hFstd_inj⟩
  · -- Goal: `1 - δ / 4 ≤ ‖u‖ ≤ 1, ‖w‖ ≤ ρ → F_std z = F_out (collarLinMap (Λ₀ * Λ) z)`:
    intro z hlo hhi hv
    have ⟨_, hE⟩ := hFstd_A_eq z (by linarith) hhi hv
    rw [hE, hTb_out z hlo (by linarith)]
    change F_out (collarLinMap Λ₀ (collarLinMap Λ z)) = F_out (collarLinMap (Λ₀ * Λ) z)
    rw [collarLinMap_comp Λ₀ Λ (by linarith) (by nlinarith)]
  · -- Goal: `1 - δ ≤ ‖u‖ ≤ 1, ‖w‖ ≤ ρ → F_std z ∈ Vseam`:
    intro z hlo hhi hv
    have ⟨hm, hE⟩ := hFstd_A_eq z hlo hhi hv
    rw [hE]; exact hm.2.1
  · -- Goal: `1 - δ ≤ ‖u‖ < 1, ‖w‖ ≤ ρ → ∃ q ∈ Uout, ...`:
    intro z hlo hlt hv
    have ⟨hm, hE⟩ := hFstd_A_eq z hlo hlt.le hv
    let y := collarBlendMap Λ δ T z
    have hy_lt : ‖(euc4ToEuc2Prod y).1‖ < 1 := hTb_lt1 z ⟨hlo, hlt.le, hv⟩ hlt
    have hy_Uout' : y ∈ Uout' := hWout_Uout' hm.1
    have hy_gt12 : (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod y).1‖ := hy_Uout'.1
    have hq_W0 : collarLinMap Λ₀ y ∈ W_out0 := hy_Uout'.2
    have hq_box := hWout0_UoutBox hq_W0
    refine ⟨collarLinMap Λ₀ y, hq_box.1, hq_box.2.1, ?_, hq_box.2.2, hE⟩
    rw [collarLinMap_norm_fst (by linarith) (hL0_pos_norm y hy_gt12)]
    nlinarith [hy_lt, hΛ₀_pos]

end ExtCollarBlend

/-! ## Part 3 — Smooth Cap Exterior Collar Standardization (`exists_cap_standardized_extCollar_ST`) -/

section CapExtCollarStd

private lemma torusBasis_disjoint_base_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool) :
    Disjoint
      (S.torusMap j '' (Set.range (fun p : attachingRegion =>
        if side then torusBasisBMap p else torusBasisAMap p)))
      (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
  rw [Set.disjoint_left]
  rintro y ⟨_, ⟨p, rfl⟩, rfl⟩ hyB
  have hp_tor : (if side then torusBasisBMap p else torusBasisAMap p) ∈ modelPuncturedTorus4D := by
    have h := extBasisModel4D_mem_torus side (z := handleToEuc4 p.1)
      (by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp p.2])
      (by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num)
      (by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2)
    rwa [extBasisModel4D_seam side p] at h
  have hmem_inter : S.torusMap j (if side then torusBasisBMap p else torusBasisAMap p) ∈
      (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
        (S.torusMap j '' modelPuncturedTorus4D) :=
    ⟨hyB, _, hp_tor, rfl⟩
  rw [S.base_inter_torus j] at hmem_inter
  rcases hmem_inter with ⟨_, ⟨q, hq, rfl⟩, hEq⟩
  -- Pull `q` on puncture seam back to `torusPuncturedBdry` where `‖θ - e₀‖² + ‖φ - e₀‖² = 1/16`:
  have hq_dist : ‖(q.1 : Euc2) - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus := hq
  have hr_pos : 0 < punctureRadius S.toThickened.genus := punctureRadius_pos S.genus_pos
  let u_s : Euc2 := (punctureRadius S.toThickened.genus)⁻¹ • ((q.1 : Euc2) - punctureCenter S.toThickened.genus j)
  have hu_s : ‖u_s‖ = 1 := by
    dsimp only [u_s]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, hq_dist, inv_mul_cancel₀ hr_pos.ne']
  let p_s : attachingRegion := ⟨(⟨u_s, mem_closedBall_zero_iff.mpr hu_s.le⟩, q.2), mem_sphere_zero_iff_norm.mpr hu_s⟩
  have hps_eq : punctureSeamMap S.toThickened.genus S.genus_pos j p_s = q := by
    apply Prod.ext
    · apply Subtype.ext; change punctureCenter _ j + punctureRadius _ • u_s = q.1.1
      dsimp only [u_s]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
    · rfl
  rw [← hps_eq, S.seam_glue j p_s] at hEq
  have hseam_mem : torusThickMap (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1
      (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 p_s.1.2.1 ∈ modelPuncturedTorus4D :=
    ⟨((S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1, p_s.1.2),
      ⟨le_of_eq (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).2.symm, trivial⟩, rfl⟩
  have heq_tor := S.injOn_torus j hseam_mem hp_tor hEq
  have hinv_s := torusThickInv_leftInverse
    (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.2)
    (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.2)
    (mem_closedBall_zero_iff.mp p_s.1.2.2)
  have hz_dom := extBasisDom_of_band (z := handleToEuc4 p.1)
    (by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num)
    (by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num)
    (by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2)
  have hinv_b := extBasisModel4D_torusInv side hz_dom
  rw [extBasisModel4D_seam side p] at hinv_b
  have hθ_eq : (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1 =
      (if side then rotAngle2D ((euc4ToEuc2Prod (handleToEuc4 p.1)).2 0 / 8) torusAntiE0
        else ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖⁻¹ • (euc4ToEuc2Prod (handleToEuc4 p.1)).1) := by
    rw [← hinv_s.1, heq_tor, hinv_b.2.1]
  have hφ_eq : (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 =
      (if side then ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖⁻¹ • (euc4ToEuc2Prod (handleToEuc4 p.1)).1
        else rotAngle2D ((euc4ToEuc2Prod (handleToEuc4 p.1)).2 0 / 8) torusAntiE0) := by
    rw [← hinv_s.2.1, heq_tor, hinv_b.2.2.1]
  have hbdry_eq : ‖(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.1.1 - torusBaseE0‖ ^ 2 +
      ‖(S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 :=
    (S.seamParam j ⟨p_s.1.1.1, p_s.2⟩).2
  have hcos : 0 < Real.cos ((euc4ToEuc2Prod (handleToEuc4 p.1)).2 0 / 8) :=
    basisNormalRect_cos_pos hz_dom.2.2.1
  have hcross_ge : 1 ≤ ‖rotAngle2D ((euc4ToEuc2Prod (handleToEuc4 p.1)).2 0 / 8) torusAntiE0 - torusBaseE0‖ := by
    have h0 := PiLp.norm_apply_le (rotAngle2D ((euc4ToEuc2Prod (handleToEuc4 p.1)).2 0 / 8) torusAntiE0 - torusBaseE0) 0
    rw [Real.norm_eq_abs] at h0
    have hc : (rotAngle2D ((euc4ToEuc2Prod (handleToEuc4 p.1)).2 0 / 8) torusAntiE0 - torusBaseE0) 0 < -1 := by
      rw [PiLp.sub_apply, rotAngle2D_torusAntiE0]
      change -Real.cos ((euc4ToEuc2Prod (handleToEuc4 p.1)).2 0 / 8) - 1 < -1; linarith
    exact (show 1 ≤ |(rotAngle2D ((euc4ToEuc2Prod (handleToEuc4 p.1)).2 0 / 8) torusAntiE0 - torusBaseE0) 0| by
      rw [abs_of_neg (by linarith)]; linarith).trans h0
  rw [hθ_eq, hφ_eq] at hbdry_eq
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbdry_eq <;>
    nlinarith [sq_nonneg ‖‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖⁻¹ • (euc4ToEuc2Prod (handleToEuc4 p.1)).1 - torusBaseE0‖]

set_option maxHeartbeats 2400000 in
/-- **Smooth Cap Exterior Collar Standardization (`exists_cap_standardized_extCollar_ST`)**:
Replaces any `D : SmoothCap4D b_cap` attached to `S.basis{A,B} j` (with open interior disjoint from
`S.toThickened.thickening`) on an arbitrarily tight clean outer collar `{1 - δ ≤ ‖u‖ ≤ 1}` so that
`D_std.disc.framing p = S.torusMap j (extBasisModel4D side (collarLinMap Λ (handleToEuc4 p)))` for
all `1 - δ / 4 ≤ ‖p.1‖ ≤ 1`, while keeping `D_std.disc.framing p = D.disc.framing p` on `‖p.1‖ ≤ 1 - δ`,
creating ZERO new self-intersections, ZERO new crossings with any closed `A_avoid` disjoint from
`range b_cap.map`, and preserving every double-point transverse sign and `discSelfInterSignSum` identically! -/
theorem exists_cap_standardized_extCollar_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {b_cap : FramedDiskBoundary M K} (D : SmoothCap4D b_cap)
    (hboundary : ∀ p : attachingRegion, b_cap.map p =
      S.torusMap j (if side then torusBasisBMap p else torusBasisAMap p))
    (hdisj : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (V_col : Set M) (hVcol_open : IsOpen V_col) (hVcol_bdy : Set.range b_cap.map ⊆ V_col)
    (hVcol_K : Disjoint V_col K)
    (A_avoid : Set M) (hA_closed : IsClosed A_avoid) (hA_disj : Disjoint A_avoid (Set.range b_cap.map)) :
    ∃ (D_std : SmoothCap4D b_cap) (δ Λ : ℝ),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 - δ →
        D_std.disc.framing p = D.disc.framing p) ∧
      (∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
        D_std.disc.framing p = S.torusMap j (extBasisModel4D side (collarLinMap Λ (handleToEuc4 p)))) ∧
      Set.range D_std.disc.framing ⊆ Set.range D.disc.framing ∪ V_col ∧
      D_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (V_col \ S.toThickened.thickening) ∧
      Disjoint (D_std.disc.framing '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖}) A_avoid ∧
      Disjoint (D_std.disc.framing '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖})
        (D.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < 1 - δ}) ∧
      Set.InjOn D_std.disc.framing {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖} ∧
      (∀ x y : ClosedD2, x ≠ y →
        (D_std.disc.core x = D_std.disc.core y ↔ D.disc.core x = D.disc.core y)) ∧
      (∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
        ‖(x : Euc2)‖ < 1 - δ ∧ ‖(y : Euc2)‖ < 1 - δ) ∧
      (∀ (orient : SmoothOrientation4D M) (x y : ClosedD2), x ≠ y →
        D_std.disc.core x = D_std.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D_std.disc) (discCoreMap4D D_std.disc) x.1 y.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1) ∧
      (∀ orient : SmoothOrientation4D M,
        discSelfInterSignSum orient D_std.disc = discSelfInterSignSum orient D.disc) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  -- Step 1: Open bijective domain `U_D ⊇ StandardHandle` and clean injective collar radius `r_in ∈ (1/2, 1)`:
  obtain ⟨U_D, hUD_open, hHandle_UD, hUD_bij⟩ := D.exists_open_bij_nhds
  let K₁ : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hK₁_cpt : IsCompact K₁ := by
    have he : K₁ = euc2ProdToEuc4 '' (sphere (0 : Euc2) 1 ×ˢ closedBall (0 : Euc2) 1) := by
      ext z; constructor
      · intro hz; exact ⟨euc4ToEuc2Prod z, ⟨mem_sphere_zero_iff_norm.mpr hz.1,
          mem_closedBall_zero_iff.mpr hz.2⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨p, ⟨hu, hv⟩, rfl⟩
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 p)).1‖ = 1 ∧ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 p)).2‖ ≤ 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨mem_sphere_zero_iff_norm.mp hu, mem_closedBall_zero_iff.mp hv⟩
    rw [he]; exact ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).image contDiff_euc2ProdToEuc4.continuous
  have hK₁_sub_UD : K₁ ⊆ U_D := fun z hz => by
    let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2⟩)
    exact hHandle_UD ⟨p, trivial, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  have hD_inj_K₁ : Set.InjOn D.disc.extMap K₁ := fun z₁ hz₁ z₂ hz₂ hEq => by
    let p₁ : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z₁).1, mem_closedBall_zero_iff.mpr hz₁.1.le⟩,
      ⟨(euc4ToEuc2Prod z₁).2, mem_closedBall_zero_iff.mpr hz₁.2⟩), mem_sphere_zero_iff_norm.mpr hz₁.1⟩
    let p₂ : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z₂).1, mem_closedBall_zero_iff.mpr hz₂.1.le⟩,
      ⟨(euc4ToEuc2Prod z₂).2, mem_closedBall_zero_iff.mpr hz₂.2⟩), mem_sphere_zero_iff_norm.mpr hz₂.1⟩
    have hp₁ : handleToEuc4 p₁.1 = z₁ := euc2ProdToEuc4_euc4ToEuc2Prod z₁
    have hp₂ : handleToEuc4 p₂.1 = z₂ := euc2ProdToEuc4_euc4ToEuc2Prod z₂
    rw [← hp₁, ← hp₂, D.disc.extMap_eq, D.disc.extMap_eq, D.disc.agrees_boundary, D.disc.agrees_boundary] at hEq
    have hpe := b_cap.isEmbedding.injective hEq
    rw [← hp₁, ← hp₂, congrArg (fun q : attachingRegion => handleToEuc4 q.1) hpe]
  obtain ⟨W_D, _, hWD_open, hK₁_WD, hWD_UD, hD_inj_WD, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUD_open hK₁_cpt hK₁_sub_UD
      D.disc.contMDiff_extMap.contMDiffOn hUD_bij hD_inj_K₁
  obtain ⟨η_WD, hηWD_pos, hηWD_sub⟩ := hK₁_cpt.exists_thickening_subset_open hWD_open hK₁_WD
  let r_wd : ℝ := 1 - min (η_WD / 4) (1 / 4)
  have hrwd_lt : r_wd < 1 := by
    dsimp only [r_wd]; linarith [lt_min (show 0 < η_WD / 4 by positivity) (by norm_num : (0 : ℝ) < 1 / 4)]
  have hrwd_gt : 1 / 2 < r_wd := by
    dsimp only [r_wd]; linarith [min_le_right (η_WD / 4) (1 / 4)]
  have hArwd_sub_WD : ∀ z : Euc4, r_wd ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → z ∈ W_D := fun z h1 h2 h3 => by
    apply hηWD_sub; rw [Metric.mem_thickening_iff]
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
    let u₀ : Euc2 := ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1
    have hu₀ : ‖u₀‖ = 1 := by
      dsimp only [u₀]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    refine ⟨euc2ProdToEuc4 (u₀, (euc4ToEuc2Prod z).2),
      ⟨by simp [euc4ToEuc2Prod_euc2ProdToEuc4, hu₀], by simp [euc4ToEuc2Prod_euc2ProdToEuc4, h3]⟩, ?_⟩
    rw [dist_eq_norm]
    have hle := norm_euc2ProdToEuc4_sub_le (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 u₀ (euc4ToEuc2Prod z).2
    rw [sub_self, norm_zero, add_zero, euc2ProdToEuc4_euc4ToEuc2Prod] at hle
    have hdu : ‖(euc4ToEuc2Prod z).1 - u₀‖ = 1 - ‖(euc4ToEuc2Prod z).1‖ := by
      have hsub : (euc4ToEuc2Prod z).1 - u₀ = (‖(euc4ToEuc2Prod z).1‖ - 1) • u₀ := by
        dsimp only [u₀]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, hu₀, mul_one, abs_of_nonpos (by linarith)]; ring
    have hmin_le : min (η_WD / 4) (1 / 4) ≤ η_WD / 4 := min_le_left _ _
    dsimp only [r_wd] at h1; linarith
  -- Choose `r_in ∈ (r_wd, 1)` so `D.disc.core '' {r_in ≤ ‖u‖}` avoids `D.disc.core '' {‖u‖ ≤ r_wd}`!
  let K_low : Set M := D.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ r_wd}
  have hKlow_closed : IsClosed K_low :=
    ((isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image
      D.disc.core.continuous).isClosed
  have hKlow_disj_S1 : ∀ u : ClosedD2, ‖(u : Euc2)‖ = 1 → D.disc.core u ∉ K_low := by
    rintro u hu ⟨v, hv, hEq⟩
    have h1 : D.disc.core v ∈ D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
      ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (lt_of_le_of_lt hv hrwd_lt), rfl⟩
    have h2 : D.disc.core u ∈ Set.range b_cap.map :=
      ⟨⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu⟩,
        (D.disc.agrees_boundary _).symm⟩
    exact Set.disjoint_left.mp D.open_disj_bdy h1 (hEq.symm ▸ h2)
  have hPre_open : IsOpen ((fun u : Euc2 => D.disc.extMap (euc2ProdToEuc4 (u, 0))) ⁻¹' K_lowᶜ) :=
    hKlow_closed.isOpen_compl.preimage (D.disc.contMDiff_extMap.continuous.comp
      (contDiff_euc2ProdToEuc4.continuous.comp (continuous_id.prodMk continuous_const)))
  have hS1_sub_pre : sphere (0 : Euc2) 1 ⊆ (fun u : Euc2 => D.disc.extMap (euc2ProdToEuc4 (u, 0))) ⁻¹' K_lowᶜ := by
    intro u hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    change D.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ K_low
    have heq : D.disc.extMap (euc2ProdToEuc4 (u, 0)) = D.disc.core ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩ :=
      D.disc.extMap_eq (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [heq]; exact hKlow_disj_S1 ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩ hu1
  obtain ⟨η_low, hηlow_pos, hηlow_sub⟩ := (isCompact_sphere (0 : Euc2) 1).exists_thickening_subset_open hPre_open hS1_sub_pre
  let r_in : ℝ := max r_wd (1 - min (η_low / 2) ((1 - r_wd) / 2))
  have hrin_lt : r_in < 1 := max_lt hrwd_lt
    (by linarith [lt_min (show 0 < η_low / 2 by positivity) (show 0 < (1 - r_wd) / 2 by linarith)])
  have hrin_ge_rwd : r_wd ≤ r_in := le_max_left _ _
  have hrin_gt : 1 / 2 < r_in := lt_of_lt_of_le hrwd_gt hrin_ge_rwd
  have hNoSelf_rin : ∀ x y : ClosedD2, r_in ≤ ‖(x : Euc2)‖ → D.disc.core x = D.disc.core y → x = y := by
    intro x y hx hEq
    have hx_not_low : D.disc.core x ∉ K_low := by
      have hx_th : (x : Euc2) ∈ Metric.thickening η_low (sphere (0 : Euc2) 1) := by
        rw [Metric.mem_thickening_iff]
        have hxpos : 0 < ‖(x : Euc2)‖ := by linarith
        let u₀ : Euc2 := ‖(x : Euc2)‖⁻¹ • (x : Euc2)
        have hu₀ : ‖u₀‖ = 1 := by
          dsimp only [u₀]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxpos, inv_mul_cancel₀ hxpos.ne']
        refine ⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀, ?_⟩
        rw [dist_eq_norm]
        have hsub : (x : Euc2) - u₀ = (‖(x : Euc2)‖ - 1) • u₀ := by
          dsimp only [u₀]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, hu₀, mul_one,
          abs_of_nonpos (by linarith [mem_closedBall_zero_iff.mp x.2])]
        have h1 : 1 - min (η_low / 2) ((1 - r_wd) / 2) ≤ r_in := le_max_right _ _
        have h2 : min (η_low / 2) ((1 - r_wd) / 2) ≤ η_low / 2 := min_le_left _ _
        linarith
      have hmem := hηlow_sub hx_th
      change D.disc.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ K_low at hmem
      rwa [D.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)] at hmem
    have hy_gt : r_wd < ‖(y : Euc2)‖ := by
      by_contra hle; exact hx_not_low ⟨y, not_lt.mp hle, hEq.symm⟩
    have hxW : handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ W_D :=
      hArwd_sub_WD _ (by rw [euc4ToEuc2Prod_handleToEuc4]; linarith)
        (by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp x.2)
        (by rw [euc4ToEuc2Prod_handleToEuc4]; simp)
    have hyW : handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ W_D :=
      hArwd_sub_WD _ (by rw [euc4ToEuc2Prod_handleToEuc4]; exact hy_gt.le)
        (by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp y.2)
        (by rw [euc4ToEuc2Prod_handleToEuc4]; simp)
    have hE' : D.disc.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        D.disc.extMap (handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩)) := by
      rw [D.disc.extMap_eq, D.disc.extMap_eq]; exact hEq
    exact congrArg Prod.fst (isEmbedding_handleToEuc4.injective (hD_inj_WD hxW hyW hE'))
  let K_in : Set Euc4 := {z : Euc4 | r_in ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKin_cpt : IsCompact K_in := by
    have hcl : IsClosed K_in :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    have hbd : Bornology.IsBounded K_in := (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4ToEuc2Prod]; ring
      nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hKin_sub_WD : K_in ⊆ W_D := fun z hz => hArwd_sub_WD z (hrin_ge_rwd.trans hz.1) hz.2.1 hz.2.2
  -- Step 2: Tailor `V_seam ⊆ V_col` avoiding `A_avoid`, `D(‖u‖ ≤ r_in)`, `S.baseMap`, and foreign tori:
  let K_inner : Set M := D.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_in}
  have hKinner_closed : IsClosed K_inner :=
    ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact.image
      D.disc.framing.continuous).isClosed
  have hKinner_disj_bdy : Disjoint K_inner (Set.range b_cap.map) := by
    refine D.open_disj_bdy.mono_left (image_mono fun p hp => ?_)
    exact mem_ball_zero_iff.mpr (lt_of_le_of_lt hp hrin_lt)
  have hBase_closed : IsClosed (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
    have hcl_pb : IsClosed (puncturedDiscBase S.toThickened.genus S.genus_pos) := by
      have hEq : puncturedDiscBase S.toThickened.genus S.genus_pos =
          ⋂ l : Fin S.toThickened.genus, {p : StandardHandle |
            punctureRadius S.toThickened.genus ≤ ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus l‖} := by
        ext p; simp [puncturedDiscBase]
      rw [hEq]
      exact isClosed_iInter fun l => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    exact ((hcl_pb.isCompact.image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      (S.contMDiffOn_baseMap.continuousOn.mono S.base_subset_dom)).isClosed
  have hTor_other_closed : IsClosed (⋃ l : {l : Fin S.toThickened.genus // l ≠ j},
      S.torusMap l.1 '' modelPuncturedTorus4D) := by
    have htor_cpt : IsCompact modelPuncturedTorus4D := by
      have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
      refine (hcl.isCompact.prod isCompact_univ).image ?_
      unfold torusThickMap
      exact contDiff_euc2ProdToEuc4.continuous.comp
        (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
         ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
    exact isClosed_iUnion_of_finite fun l =>
      (htor_cpt.image_of_continuousOn ((S.contMDiffOn_torusMap l.1).continuousOn.mono (S.torus_subset_dom l.1))).isClosed
  have hBdy_eq_img : Set.range b_cap.map =
      S.torusMap j '' (Set.range (fun p : attachingRegion =>
        if side then torusBasisBMap p else torusBasisAMap p)) := by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, (hboundary p).symm⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, hboundary p⟩
  let V_seam : Set M := V_col ∩ A_avoidᶜ ∩ K_innerᶜ ∩
    (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos))ᶜ ∩
    (⋃ l : {l : Fin S.toThickened.genus // l ≠ j}, S.torusMap l.1 '' modelPuncturedTorus4D)ᶜ
  have hVseam_open : IsOpen V_seam :=
    (((hVcol_open.inter hA_closed.isOpen_compl).inter hKinner_closed.isOpen_compl).inter
      hBase_closed.isOpen_compl).inter hTor_other_closed.isOpen_compl
  have hBdy_sub_Vseam : Set.range b_cap.map ⊆ V_seam := fun y hy => by
    refine ⟨⟨⟨⟨hVcol_bdy hy, fun hA => Set.disjoint_left.mp hA_disj hA hy⟩,
      fun hK => Set.disjoint_left.mp hKinner_disj_bdy hK hy⟩,
      fun hB => Set.disjoint_left.mp (torusBasis_disjoint_base_ST S j side) (hBdy_eq_img ▸ hy) hB⟩, ?_⟩
    intro hO; rcases mem_iUnion.mp hO with ⟨⟨l, hlj⟩, hl⟩
    rcases hy with ⟨p, rfl⟩
    have hp_tor : (if side then torusBasisBMap p else torusBasisAMap p) ∈ modelPuncturedTorus4D := by
      have h := extBasisModel4D_mem_torus side (z := handleToEuc4 p.1)
        (by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp p.2])
        (by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num)
        (by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2)
      rwa [extBasisModel4D_seam side p] at h
    exact Set.disjoint_left.mp (S.torus_pw_disjoint hlj) hl ⟨_, hp_tor, (hboundary p).symm⟩
  -- Step 3: Set up `F_out = S.torusMap j ∘ extBasisModel4D side` on `U_out` and call `exists_extCollar_blend_4d`:
  let F_out : Euc4 → M := S.torusMap j ∘ extBasisModel4D side
  -- Restrict `S.torusOpenDom j` to an open injective neighborhood `W_tor` of `modelPuncturedTorus4D`!
  have htor_cpt_j : IsCompact modelPuncturedTorus4D := by
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    refine (hcl.isCompact.prod isCompact_univ).image ?_
    unfold torusThickMap
    exact contDiff_euc2ProdToEuc4.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
       ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  obtain ⟨W_tor, inv_tor, hWtor_open, htor_Wtor, hWtor_dom, _, _, _, hinvTor_left, _⟩ :=
    exists_open_diffeo_of_compact_injOn (S.isOpen_torusOpenDom j) htor_cpt_j (S.torus_subset_dom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) (S.injOn_torus j)
  let U_out : Set Euc4 := extBasisDom ∩ extBasisModel4D side ⁻¹' W_tor
  have hUout_open : IsOpen U_out :=
    (contDiffOn_extBasisModel4D side).continuousOn.isOpen_inter_preimage isOpen_extBasisDom hWtor_open
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out :=
    ((S.contMDiffOn_torusMap j).mono hWtor_dom).comp
      ((contDiffOn_extBasisModel4D side).contMDiffOn.mono inter_subset_left) inter_subset_right
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    let c := chartAt Euc4 (S.torusMap j (extBasisModel4D side z))
    have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (S.torusMap j (extBasisModel4D side z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hTcd : ContDiffAt ℝ ∞ (c ∘ S.torusMap j) (extBasisModel4D side z) :=
      contMDiffAt_iff_contDiffAt.mp (hc.comp _ ((S.contMDiffOn_torusMap j).contMDiffAt
        ((S.isOpen_torusOpenDom j).mem_nhds (hWtor_dom hz.2))))
    have hMcd := (contDiffOn_extBasisModel4D side).contDiffAt (isOpen_extBasisDom.mem_nhds hz.1)
    change Function.Bijective (fderiv ℝ ((c ∘ S.torusMap j) ∘ extBasisModel4D side) z)
    rw [fderiv_comp z (hTcd.differentiableAt (by simp)) (hMcd.differentiableAt (by simp))]
    exact (S.bij_fderiv_torusMap j _ (hWtor_dom hz.2)).comp (extBasisModel4D_bijective_fderiv side hz.1)
  have hFout_inj_Uout : Set.InjOn F_out U_out := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 : extBasisModel4D side z₁ = extBasisModel4D side z₂ := by
      rw [← hinvTor_left _ hz₁.2, ← hinvTor_left _ hz₂.2]
      exact congrArg inv_tor hEq
    exact extBasisModel4D_injOn side hz₁.1 hz₂.1 h1
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 4 : ℝ) ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out := fun z hz =>
    ⟨extBasisDom_of_band (by linarith [hz.1]) (by linarith [hz.2.1]) hz.2.2,
      htor_Wtor (extBasisModel4D_mem_torus side hz.1 (by linarith [hz.2.1]) hz.2.2)⟩
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      D.disc.extMap z = F_out z := fun z h1 h2 => by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hp : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hp, D.disc.extMap_eq, D.disc.agrees_boundary, hboundary p]
    change S.torusMap j _ = S.torusMap j (extBasisModel4D side (handleToEuc4 p.1))
    rw [extBasisModel4D_seam side p]
  have hDisj_glue : Disjoint
      (D.disc.extMap '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 4 : ℝ) ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hzK, hzlt⟩, rfl⟩ ⟨w, hw, hEq⟩
    let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hzK.2.1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hzK.2.2⟩)
    have hp_open : D.disc.extMap z ∈ D.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} :=
      ⟨p, mem_ball_zero_iff.mpr hzlt, by rw [← D.disc.extMap_eq]; exact congrArg D.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod z)⟩
    have hw_th : F_out w ∈ S.toThickened.thickening := by
      rw [S.thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨j, extBasisModel4D side w,
        extBasisModel4D_mem_torus side hw.1 (by linarith [hw.2.1]) hw.2.2, rfl⟩)
    exact Set.disjoint_left.mp hdisj hp_open (hEq ▸ hw_th)
  have hSeam_V : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_seam := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hp : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have he : F_out z = b_cap.map p := by
      rw [← hAgree z h1 h2, ← hp, D.disc.extMap_eq, D.disc.agrees_boundary]
    rw [he]; exact hBdy_sub_Vseam ⟨p, rfl⟩
  obtain ⟨δ, Λ, W, F_std, hδ_pos, hδ_le8, hδ_rin, hΛ_pos, hΛ_le12, hW_open, hUin_W, hKin_W,
    hFstd_cd, hFstd_bij, hFstd_in, hFstd_out, hFstd_V, hFstd_ext, hFstd_inj⟩ :=
    exists_extCollar_blend_4d (r_in := r_in) (ε₀ := 1 / 4) (ρ := 1)
      (by linarith) hrin_lt (by norm_num) (by norm_num) zero_lt_one le_rfl
      hUout_open hUD_open hVseam_open hKin_cpt (hKin_sub_WD.trans hWD_UD)
      (fun _ hz => hz.2.1) (fun _ hz => hz.2.2) (fun _ hz => hz) hOut_sub
      hFout_cd hFout_bij (hFout_inj_Uout.mono hOut_sub)
      D.disc.contMDiff_extMap.contMDiffOn hUD_bij (hD_inj_WD.mono hKin_sub_WD)
      hAgree hDisj_glue hSeam_V
  -- Step 4: Extend `F_std` from `W ⊇ handleToEuc4 '' StandardHandle` to global `E_glob` and package `D_std : SmoothCap4D b_cap`!
  have hHandle_W : handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ W := by
    rintro _ ⟨p, -, rfl⟩
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ
    · exact hUin_W _ (hHandle_UD ⟨p, trivial, rfl⟩) (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle)
    · push Not at hle
      exact hKin_W ⟨by rw [euc4ToEuc2Prod_handleToEuc4]; linarith,
        by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2,
        by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2⟩
  obtain ⟨E_glob, hE_md, hE_ev, hE_eq⟩ := extend_contMDiffOn_standardHandle_to_euc4 hW_open hHandle_W hFstd_cd
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := fun p => by
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F_std (handleToEuc4 p)) ∘ F_std) := by
      filter_upwards [hE_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
      simp only [Function.comp_def, hw, hE_eq p]
    rw [hev.fderiv_eq]; exact hFstd_bij (handleToEuc4 p) (hHandle_W ⟨p, mem_univ _, rfl⟩)
  have hE_loc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => E_glob (handleToEuc4 q)) U := by
    intro p
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (E_glob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ E_glob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
          (mem_chart_source Euc4 _)).comp z₀ hE_md.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ E_glob) z₀).toLinearMap (hE_bij p)).toContinuousLinearEquiv
    have hstr : HasStrictFDerivAt (e ∘ E_glob) (L : Euc4 →L[ℝ] Euc4) z₀ :=
      hcd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hstr.toOpenPartialHomeomorph (e ∘ E_glob)
    have hz₀_src : z₀ ∈ ph.source := hstr.mem_toOpenPartialHomeomorph_source
    refine ⟨(fun q : StandardHandle => handleToEuc4 q) ⁻¹' ph.source,
      isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds (ph.open_source.mem_nhds hz₀_src), ?_⟩
    intro q₁ hq₁ q₂ hq₂ hEq
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  have hE_in : ∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 - δ → E_glob (handleToEuc4 p) = D.disc.framing p := fun p hp => by
    rw [hE_eq p, hFstd_in (handleToEuc4 p) (hHandle_W ⟨p, mem_univ _, rfl⟩)
      (by simpa [euc4ToEuc2Prod_handleToEuc4] using hp), D.disc.extMap_eq]
  have hE_out : ∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
      E_glob (handleToEuc4 p) = S.torusMap j (extBasisModel4D side (collarLinMap Λ (handleToEuc4 p))) := fun p hp => by
    rw [hE_eq p]
    exact hFstd_out (handleToEuc4 p) (by simpa [euc4ToEuc2Prod_handleToEuc4] using hp)
      (by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2)
      (by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
  have hE_V : ∀ p : StandardHandle, 1 - δ ≤ ‖(p.1 : Euc2)‖ → E_glob (handleToEuc4 p) ∈ V_seam := fun p hp => by
    rw [hE_eq p]
    exact hFstd_V (handleToEuc4 p) (by simpa [euc4ToEuc2Prod_handleToEuc4] using hp)
      (by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2)
      (by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
  have hE_not_S : ∀ p : StandardHandle, 1 - δ ≤ ‖(p.1 : Euc2)‖ → (p.1 : Euc2) ∈ OpenD2 →
      E_glob (handleToEuc4 p) ∉ S.toThickened.thickening := fun p hlo hlt hmem => by
    have hV := hE_V p hlo
    rw [hE_eq p] at hmem
    obtain ⟨q, hqU, _, hqlt, _, hEq⟩ := hFstd_ext (handleToEuc4 p)
      (by simpa [euc4ToEuc2Prod_handleToEuc4] using hlo)
      (by simpa [euc4ToEuc2Prod_handleToEuc4] using mem_ball_zero_iff.mp hlt)
      (by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
    rw [S.thickening_eq] at hmem
    rcases hmem with hB | hT
    · exact hV.1.2 (by rwa [hE_eq p])
    · rcases mem_iUnion.mp hT with ⟨l, w, hw, hwEq⟩
      by_cases hlj : l = j
      · subst hlj
        have hq_eq : extBasisModel4D side q = w := by
          rw [← hinvTor_left _ hqU.2, ← hinvTor_left _ (htor_Wtor hw)]
          exact congrArg _ (hEq.symm.trans hwEq.symm)
        exact extBasisModel4D_not_mem_torus side hqU.1 hqlt (hq_eq ▸ hw)
      · exact hV.2 (mem_iUnion.mpr ⟨⟨l, hlj⟩, w, hw, by rw [hE_eq p]; exact hwEq⟩)
  have hE_bdy : ∀ p : attachingRegion, E_glob (handleToEuc4 p.1) = b_cap.map p := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hcol : collarLinMap Λ (handleToEuc4 p.1) = handleToEuc4 p.1 := by
      unfold collarLinMap; dsimp only
      rw [euc4ToEuc2Prod_handleToEuc4, hp1]
      simp [handleToEuc4]
    rw [hE_out p.1 (by linarith), hcol, extBasisModel4D_seam side p, hboundary p]
  have hE_disj_K : Disjoint (Set.range (fun p : StandardHandle => E_glob (handleToEuc4 p))) K := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
    by_cases hp : ‖(p.1 : Euc2)‖ ≤ 1 - δ
    · exact Set.disjoint_left.mp D.disc.disjoint_K ⟨p, (hE_in p hp).symm⟩ hK
    · exact Set.disjoint_left.mp hVcol_K (hE_V p (le_of_not_ge hp)).1.1.1.1 hK
  have hE_open_disj_bdy : Disjoint ((fun p : StandardHandle => E_glob (handleToEuc4 p)) ''
      {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b_cap.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ
    · exact Set.disjoint_left.mp D.open_disj_bdy ⟨p, hp, rfl⟩ ⟨q, hq.trans (hE_in p hle)⟩
    · have hq_th : b_cap.map q ∈ S.toThickened.thickening := by
        rw [S.thickening_eq, hboundary q]
        have h := extBasisModel4D_mem_torus side (z := handleToEuc4 q.1)
          (by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp q.2])
          (by rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num)
          (by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2)
        rw [extBasisModel4D_seam side q] at h
        exact Or.inr (mem_iUnion.mpr ⟨j, _, h, rfl⟩)
      have hq' : b_cap.map q = E_glob (handleToEuc4 p) := hq
      exact hE_not_S p (le_of_not_ge hle) hp (by rw [← hq']; exact hq_th)
  have hE_inj_col : Set.InjOn (fun p : StandardHandle => E_glob (handleToEuc4 p))
      {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖} := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have hK (p : StandardHandle) (hp : 1 - δ ≤ ‖(p.1 : Euc2)‖) : handleToEuc4 p ∈ K_in :=
      ⟨by rw [euc4ToEuc2Prod_handleToEuc4]; linarith,
       by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2,
       by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2⟩
    have hE' : F_std (handleToEuc4 p₁) = F_std (handleToEuc4 p₂) := by
      rw [← hE_eq p₁, ← hE_eq p₂]; exact hEq
    exact isEmbedding_handleToEuc4.injective (hFstd_inj (hK p₁ hp₁) (hK p₂ hp₂) hE')
  have hE_disj_inner : Disjoint ((fun p : StandardHandle => E_glob (handleToEuc4 p)) ''
      {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖})
      (D.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < 1 - δ}) := by
    rw [Set.disjoint_left]; rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, hEq⟩
    have hp₁' : 1 - δ ≤ ‖(p₁.1 : Euc2)‖ := hp₁
    have hp₂' : ‖(p₂.1 : Euc2)‖ < 1 - δ := hp₂
    by_cases h2 : ‖(p₂.1 : Euc2)‖ ≤ r_in
    · exact (hE_V p₁ hp₁').1.1.2 ⟨p₂, h2, hEq⟩
    · push Not at h2
      have hK1 : handleToEuc4 p₁ ∈ K_in :=
        ⟨by rw [euc4ToEuc2Prod_handleToEuc4]; linarith,
         by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p₁.1.2,
         by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p₁.2.2⟩
      have hK2 : handleToEuc4 p₂ ∈ K_in :=
        ⟨by rw [euc4ToEuc2Prod_handleToEuc4]; exact h2.le,
         by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p₂.1.2,
         by rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp p₂.2.2⟩
      have hF : F_std (handleToEuc4 p₁) = F_std (handleToEuc4 p₂) := by
        rw [← hE_eq p₁, ← hE_eq p₂, hE_in p₂ hp₂'.le]; exact hEq.symm
      have hp_eq := isEmbedding_handleToEuc4.injective (hFstd_inj hK1 hK2 hF)
      subst hp_eq; linarith
  have hDP_lt : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      ‖(x : Euc2)‖ < 1 - δ ∧ ‖(y : Euc2)‖ < 1 - δ := fun x y hxy hEq => by
    constructor <;> by_contra hge
    · push Not at hge
      exact hxy (hNoSelf_rin x y (by linarith) hEq)
    · push Not at hge
      exact hxy (hNoSelf_rin y x (by linarith) hEq.symm).symm
  let p0 (x : ClosedD2) : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hDP_iff_E : ∀ x y : ClosedD2, x ≠ y →
      (E_glob (handleToEuc4 (p0 x)) = E_glob (handleToEuc4 (p0 y)) ↔ D.disc.core x = D.disc.core y) := by
    intro x y hxy; constructor
    · intro hEq
      by_cases hx : ‖(x : Euc2)‖ < 1 - δ
      · by_cases hy : ‖(y : Euc2)‖ < 1 - δ
        · rw [hE_in (p0 x) hx.le, hE_in (p0 y) hy.le] at hEq; exact hEq
        · exfalso
          exact Set.disjoint_left.mp hE_disj_inner ⟨p0 y, not_lt.mp hy, rfl⟩
            ⟨p0 x, hx, (hE_in (p0 x) hx.le).symm.trans hEq⟩
      · by_cases hy : ‖(y : Euc2)‖ < 1 - δ
        · exfalso
          exact Set.disjoint_left.mp hE_disj_inner ⟨p0 x, not_lt.mp hx, rfl⟩
            ⟨p0 y, hy, (hE_in (p0 y) hy.le).symm.trans hEq.symm⟩
        · exfalso
          have hpx := hE_inj_col (show (p0 x) ∈ {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖} from not_lt.mp hx)
            (show (p0 y) ∈ {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖} from not_lt.mp hy) hEq
          exact hxy (congrArg Prod.fst hpx)
    · intro hEq
      obtain ⟨hx, hy⟩ := hDP_lt x y hxy hEq
      rw [hE_in (p0 x) hx.le, hE_in (p0 y) hy.le]; exact hEq
  have hCore_ev : ∀ u : Euc2, ‖u‖ < 1 - δ →
      (fun v : Euc2 => E_glob (euc2ProdToEuc4 (v, 0))) =ᶠ[𝓝 u] discCoreMap4D D.disc := fun u hu => by
    have hO : IsOpen {v : Euc2 | ‖v‖ < 1 - δ} := isOpen_lt continuous_norm continuous_const
    filter_upwards [hO.mem_nhds hu] with v hv
    let pv : StandardHandle := (⟨v, mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    change E_glob (handleToEuc4 pv) = D.disc.extMap (handleToEuc4 pv)
    rw [hE_in pv hv.le, D.disc.extMap_eq]
  have hSign_eq_E : ∀ (orient : SmoothOrientation4D M) (x y : ClosedD2), x ≠ y →
      E_glob (handleToEuc4 (p0 x)) = E_glob (handleToEuc4 (p0 y)) →
      manifoldTransverseSign4D orient (fun v : Euc2 => E_glob (euc2ProdToEuc4 (v, 0)))
          (fun v : Euc2 => E_glob (euc2ProdToEuc4 (v, 0))) x.1 y.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 := by
    intro orient x y hxy hEq
    obtain ⟨hx, hy⟩ := hDP_lt x y hxy ((hDP_iff_E x y hxy).mp hEq)
    exact manifoldTransverseSign4D_congr_nhds orient (hCore_ev x.1 hx) (hCore_ev y.1 hy)
  let D_std : SmoothCap4D b_cap :=
    { disc :=
        { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := hE_bdy
          disjoint_K := hE_disj_K
          locally_injective := hE_loc_inj
          extMap := E_glob
          contMDiff_extMap := hE_md
          extMap_eq := fun _ => rfl }
      bij_fderiv := hE_bij
      open_disj_bdy := hE_open_disj_bdy }
  refine ⟨D_std, δ, Λ, hδ_pos, hδ_le8, hΛ_pos, hΛ_le12, hE_in, hE_out, ?_, ?_, ?_, hE_disj_inner,
    hE_inj_col, hDP_iff_E, hDP_lt, hSign_eq_E, ?_⟩
  · rintro _ ⟨p, rfl⟩
    by_cases hp : ‖(p.1 : Euc2)‖ ≤ 1 - δ
    · exact Or.inl ⟨p, (hE_in p hp).symm⟩
    · exact Or.inr (hE_V p (le_of_not_ge hp)).1.1.1.1
  · rintro _ ⟨p, hp, rfl⟩
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ
    · exact Or.inl ⟨p, hp, (hE_in p hle).symm⟩
    · exact Or.inr ⟨(hE_V p (le_of_not_ge hle)).1.1.1.1, hE_not_S p (le_of_not_ge hle) hp⟩
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hA
    exact (hE_V p hp).1.1.1.2 hA
  · intro orient
    unfold discSelfInterSignSum selfInterSignSum4D
    have hD_core_eq (u : ClosedD2) : discCoreMap4D D.disc u.1 = D.disc.core u :=
      D.disc.extMap_eq (p0 u)
    have hSet_eq : orderedDPSet4D (fun v : Euc2 => E_glob (euc2ProdToEuc4 (v, 0))) =
        orderedDPSet4D (discCoreMap4D D.disc) := by
      ext ⟨u, v⟩; constructor
      · rintro ⟨hu, hv, huv, hEq⟩
        refine ⟨hu, hv, huv, ?_⟩
        have h2 := (hDP_iff_E ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h))).mp hEq
        rw [hD_core_eq ⟨u, hu⟩, hD_core_eq ⟨v, hv⟩]; exact h2
      · rintro ⟨hu, hv, huv, hEq⟩
        refine ⟨hu, hv, huv, ?_⟩
        have h1 : D.disc.core ⟨u, hu⟩ = D.disc.core ⟨v, hv⟩ := by
          rw [← hD_core_eq ⟨u, hu⟩, ← hD_core_eq ⟨v, hv⟩]; exact hEq
        exact (hDP_iff_E ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h))).mpr h1
    change (if h : (orderedDPSet4D (fun v : Euc2 => E_glob (euc2ProdToEuc4 (v, 0)))).Finite then
        (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient
          (fun v : Euc2 => E_glob (euc2ProdToEuc4 (v, 0)))
          (fun v : Euc2 => E_glob (euc2ProdToEuc4 (v, 0))) p.1 p.2) / 2 else 0) =
      (if h : (orderedDPSet4D (discCoreMap4D D.disc)).Finite then
        (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient
          (discCoreMap4D D.disc) (discCoreMap4D D.disc) p.1 p.2) / 2 else 0)
    simp only [hSet_eq]
    split_ifs with hfin
    · congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have hmem := hfin.mem_toFinset.mp hp
      have hne : (⟨p.1, hmem.1⟩ : ClosedD2) ≠ ⟨p.2, hmem.2.1⟩ := fun h => hmem.2.2.1 (congrArg Subtype.val h)
      have hEq : D.disc.core ⟨p.1, hmem.1⟩ = D.disc.core ⟨p.2, hmem.2.1⟩ := by
        rw [← hD_core_eq ⟨p.1, hmem.1⟩, ← hD_core_eq ⟨p.2, hmem.2.1⟩]; exact hmem.2.2.2
      exact hSign_eq_E orient ⟨p.1, hmem.1⟩ ⟨p.2, hmem.2.1⟩ hne ((hDP_iff_E _ _ hne).mpr hEq)
    · rfl

end CapExtCollarStd

#print axioms extBasisModel4D_bijective_fderiv
#print axioms exists_extCollar_blend_4d
#print axioms exists_cap_standardized_extCollar_ST

end Poincare4DModern.Core
