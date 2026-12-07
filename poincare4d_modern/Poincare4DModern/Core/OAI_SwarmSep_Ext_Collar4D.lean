import Poincare4DModern.Core.BKKPR17_18SmoothSurgeryOps4D
import Poincare4DModern.Core.BKKPR17_18PushOff4D
import Poincare4DModern.Core.OAI_SwarmSep_AsymTools4D

/-!
# Exterior Collar Model & Cap Collar Standardization (`OAI_SwarmSep_Ext_Collar4D`)

Provides:
1. **`extBasisModel4D side z`**: exact polar exterior normal-collar chart around
   `torusBasisAMap` (`side = false`) / `torusBasisBMap` (`side = true`) on `extBasisDom`,
   sending `‖u‖ = 1` to `‖v‖ = 1`, `‖u‖ < 1` strictly outside `modelPuncturedTorus4D`
   (`‖v‖ = 2 - ‖u‖ > 1`), and `‖u‖ > 1` into `modelPuncturedTorus4DInt`.
2. **`exists_extCollar_blend_4d`**: globally injective collar blend for arbitrary `0 ≤ r_in < 1`
   agreeing with `F_in` on `{‖u‖ ≤ 1 - δ}` and with `F_out ∘ collarLinMap Λ_eff` on
   `{1 - δ/4 ≤ ‖u‖ ≤ 1, ‖w‖ ≤ ρ}`, sending `{1 - δ ≤ ‖u‖ < 1, ‖w‖ ≤ ρ}` strictly into
   `F_out '' (W_out0 ∩ {‖q.1‖ < 1}) ∩ Vseam`.
3. **`exists_capA_standardized_extCollar` / `exists_capB_standardized_extCollar`**:
   standardizes any `SmoothCap4D (S.toThickened.basis{A,B} j)` on an outer collar
   `{1 - δ/4 ≤ ‖u‖ ≤ 1}` to equal `S.torusMap j ∘ extBasisModel4D side ∘ collarLinMap Λ`,
   preserving the attaching map, all double points, exact transverse signs, and
   `discSelfInterSignSum`, while keeping open interiors disjoint from `S.toThickened.thickening`
   and any closed set avoiding `range b.map` and `C.openInt`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Part 1 — Polar Exterior Basis Model `extBasisModel4D` -/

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
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2, by
    change ‖torusThickInvV (torusThickMap _ _ _)‖ = _
    rw [hinv.2.2.2, hv_norm]⟩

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
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hz.2.2.1).1, Real.two_le_pi],
      by linarith [(abs_lt.mp hz.2.2.1).2, Real.two_le_pi]⟩
  have hcos1_pos : 0 < Real.cos ((euc4ToEuc2Prod z).2 1 / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hz.2.2.2).1, Real.two_le_pi],
      by linarith [(abs_lt.mp hz.2.2.2).2, Real.two_le_pi]⟩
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

/-- Exact agreement on `S¹ × D²` with `torusBasisAMap` / `torusBasisBMap`. -/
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
  have hcos : 0 < Real.cos ((euc4ToEuc2Prod z).2 0 / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hz.2.2.1).1, Real.two_le_pi],
      by linarith [(abs_lt.mp hz.2.2.1).2, Real.two_le_pi]⟩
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

/-- Strictly inside `‖u‖ < 1`, `extBasisModel4D side z` has `‖v‖ = 2 - ‖u‖ > 1`, so it lies
completely outside `modelPuncturedTorus4D`. -/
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

/-- Polar-angle coordinates of `extBasisModel4D side (collarLinMap Λ z)` for use in
`pushOff_CA_band_diffeo` (`side = false`, `s = 1`) and `pushOff_CB_band_diffeo` (`side = true`, `s = -1`). -/
lemma extBasisModel4D_collarLin_polar (side : Bool) {Λ : ℝ} (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1)
    {z : Euc4} (hlo : 3 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖) (hhi : ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
    (hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1)
    (hdir0 : (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) 0 < 1) :
    let y := extBasisModel4D side (collarLinMap Λ z)
    y ∈ torusPolarAngleImg (if side then -1 else 1) ∧
    ‖torusThickInvV y‖ = 1 + Λ * (1 - ‖(euc4ToEuc2Prod z).1‖) ∧
    (if side then torusUnitAngle (torusThickInvTheta y) else torusUnitAngle (torusThickInvPhi y)) =
      (euc4ToEuc2Prod z).2 0 / 8 ∧
    (if side then torusUnitAngle (torusThickInvPhi y) else torusUnitAngle (torusThickInvTheta y)) =
      torusUnitAngle (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) ∧
    Real.arctan ((torusThickInvV y) 1 / (torusThickInvV y) 0) = (euc4ToEuc2Prod z).2 1 / 8 := by
  intro y
  have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  have h1m : 0 ≤ 1 - ‖(euc4ToEuc2Prod z).1‖ := by linarith
  have hfac : 0 < 1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖) := by nlinarith
  have hnorm_lin : ‖(euc4ToEuc2Prod (collarLinMap Λ z)).1‖ = 1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖) := by
    unfold collarLinMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hfac,
      abs_inv, abs_of_pos hu_pos, mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
  have hsnd_lin : (euc4ToEuc2Prod (collarLinMap Λ z)).2 = (euc4ToEuc2Prod z).2 := by
    unfold collarLinMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hdir_lin : ‖(euc4ToEuc2Prod (collarLinMap Λ z)).1‖⁻¹ • (euc4ToEuc2Prod (collarLinMap Λ z)).1 =
      ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 := by
    rw [hnorm_lin]
    unfold collarLinMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    congr 1; field_simp [hfac.ne', hu_pos.ne']
  have hdom : collarLinMap Λ z ∈ extBasisDom :=
    extBasisDom_of_band (by rw [hnorm_lin]; nlinarith) (by rw [hnorm_lin]; nlinarith)
      (by rw [hsnd_lin]; exact hw)
  obtain ⟨htdom, hθ, hφ, hv, hvn⟩ := extBasisModel4D_torusInv side hdom
  rw [hdir_lin, hsnd_lin] at hθ hφ
  rw [hsnd_lin, hnorm_lin] at hv
  rw [hnorm_lin] at hvn
  have hr_eq : 2 - (1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖)) = 1 + Λ * (1 - ‖(euc4ToEuc2Prod z).1‖) := by ring
  rw [hr_eq] at hv hvn
  have hw0 : |(euc4ToEuc2Prod z).2 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 0).trans hw
  have hw1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1).trans hw
  have hcos0 : 0 < Real.cos ((euc4ToEuc2Prod z).2 0 / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hw0).1, Real.two_le_pi],
      by linarith [(abs_le.mp hw0).2, Real.two_le_pi]⟩
  have hcos1 : 0 < Real.cos ((euc4ToEuc2Prod z).2 1 / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hw1).1, Real.two_le_pi],
      by linarith [(abs_le.mp hw1).2, Real.two_le_pi]⟩
  have hr_pos : 0 < 1 + Λ * (1 - ‖(euc4ToEuc2Prod z).1‖) := by nlinarith
  have hr_lt2 : 1 + Λ * (1 - ‖(euc4ToEuc2Prod z).1‖) < 2 := by nlinarith
  have hcross0_lt : (rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0) 0 < 1 := by
    rw [rotAngle2D_torusAntiE0]; change -Real.cos ((euc4ToEuc2Prod z).2 0 / 8) < 1; linarith
  have hθ0_lt : (torusThickInvTheta y) 0 < 1 := by
    rw [hθ]; cases side <;> simpa using ‹_›
  have hφ0_lt : (torusThickInvPhi y) 0 < 1 := by
    rw [hφ]; cases side <;> simpa using ‹_›
  have hv0_sign : 0 < (if side then -1 else (1 : ℝ)) * (torusThickInvV y) 0 := by
    rw [hv]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, rotAngle2D_torusBaseE0,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      exact mul_pos hr_pos hcos1
    · simp only [↓reduceIte, rotAngle2D_torusAntiE0,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      nlinarith [mul_pos hr_pos hcos1]
  have hdiv_tan : (torusThickInvV y) 1 / (torusThickInvV y) 0 = Real.tan ((euc4ToEuc2Prod z).2 1 / 8) := by
    rw [hv, Real.tan_eq_sin_div_cos]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, rotAngle2D_torusBaseE0,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hr_pos.ne', hcos1.ne']
    · simp only [↓reduceIte, rotAngle2D_torusAntiE0,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hr_pos.ne', hcos1.ne']
  have hpol : y ∈ torusPolarAngleImg (if side then -1 else 1) :=
    ⟨htdom, hθ0_lt, hφ0_lt, by rw [hvn]; nlinarith, by rw [hvn]; exact hr_lt2, hv0_sign⟩
  have hcross_ang : torusUnitAngle (rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0) =
      (euc4ToEuc2Prod z).2 0 / 8 :=
    torusUnitAngle_rotAngle2D (by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [hw0, Real.two_le_pi])
  refine ⟨hpol, hvn, ?_, ?_, ?_⟩
  · cases side
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hφ]; simpa using hcross_ang
    · simp only [↓reduceIte]; rw [hθ]; simpa using hcross_ang
  · cases side
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hθ]; simp
    · simp only [↓reduceIte]; rw [hφ]; simp
  · rw [hdiv_tan]
    exact Real.arctan_tan (by linarith [(abs_le.mp hw1).1, Real.two_le_pi])
      (by linarith [(abs_le.mp hw1).2, Real.two_le_pi])

end ExtBasisModel

/-! ## Part 2 — Globally Injective Exterior Collar Blending (`exists_extCollar_blend_4d`) -/

section ExtCollarBlend

lemma collarLinMap_comp (Λ₀ Λ : ℝ) {z : Euc4}
    (hpos : 0 < ‖(euc4ToEuc2Prod z).1‖)
    (h1 : 0 < 1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖)) :
    collarLinMap Λ₀ (collarLinMap Λ z) = collarLinMap (Λ₀ * Λ) z := by
  unfold collarLinMap
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  dsimp only
  have hnorm : ‖((1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖)) * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1‖ =
      1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos h1, abs_inv, abs_of_pos hpos,
      mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  rw [hnorm, smul_smul]
  congr 1; apply Prod.ext
  · congr 1; field_simp [hpos.ne', h1.ne']; ring
  · rfl

set_option maxHeartbeats 1600000 in
/-- **Globally Injective Exterior Collar Blend (`exists_extCollar_blend_4d`)**:
Adapts `glueSmooth4DAlongSeamWithInner_injOn` to arbitrary `0 ≤ r_in < 1` and exports the exact
standardized collar formula `F_std z = F_out (collarLinMap Λ_eff z)` on `{1 - δ/4 ≤ ‖u‖ ≤ 1, ‖w‖ ≤ ρ}`
together with inward-collar containment in `F_out '' (Uout ∩ {‖q.1‖ < 1}) ∩ Vseam`. -/
theorem exists_extCollar_blend_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Uout Uin K_in : Set Euc4} {Vseam : Set M} {F_out F_in : Euc4 → M} {r_in ε₀ ρ : ℝ}
    (_hrin0 : 0 ≤ r_in) (hrin1 : r_in < 1)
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
        ∃ q ∈ Uout, ‖(euc4ToEuc2Prod q).1‖ < 1 ∧ F_std z = F_out q) ∧
      Set.InjOn F_std K_in := by
  classical
  let K_seam : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}
  let K_out : Set Euc4 := {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}
  have hKseam_sub_Kin : K_seam ⊆ K_in := fun z hz => hKin_collar ⟨by linarith [hz.1], hz.1.le, hz.2⟩
  have hKseam_sub_Kout : K_seam ⊆ K_out := fun z hz => ⟨hz.1.ge, by linarith [hz.1], hz.2⟩
  have hKseam_cpt : IsCompact K_seam := by
    have hcl : IsClosed K_seam :=
      (isClosed_eq (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
    have hbd : Bornology.IsBounded K_seam :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2 + ρ)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4ToEuc2Prod]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).2, hz.1, hz.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hKseam_ne : K_seam.Nonempty := ⟨euc2ProdToEuc4 (torusBaseE0, 0), by
    simp [K_seam, euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0, hρ0.le]⟩
  have hKout_cpt : IsCompact K_out := by
    have hcl : IsClosed K_out :=
      (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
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
  -- Step 1: Open diffeomorphism inverses for `F_out` on `K_out` and `F_in` on `K_in`:
  obtain ⟨W_out0, inv_out0, hWout0_open, hKout_Wout0, hWout0_Uout, _, hFWout0_open,
    hinv0_cd, hinv0_left, hinv0_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUout_open hKout_cpt hOut_sub hFout_cd hFout_bij hFout_inj
  obtain ⟨W_in, inv_in, hWin_open, hKin_Win, hWin_Uin, hFin_inj_W, hFWin_open,
    hinvIn_cd, hinvIn_left, hinvIn_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUin_open hKin_cpt hKin_sub hFin_cd hFin_bij hFin_inj
  -- Step 2: Positive outward radial derivative of `T₀ = inv_out0 ∘ F_in` on `K_seam`:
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
      (hinv0_cd.comp (hFin_cd.mono (Set.inter_subset_left.trans Set.inter_subset_left)) (fun _ hz => hz.2.2))
  have hT0_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → T₀ z = z :=
    fun z h1 h2 => by
      change inv_out0 (F_in z) = z
      rw [hAgree z h1 h2, hinv0_left z (hKout_Wout0 (hKseam_sub_Kout ⟨h1, h2⟩))]
  have hT0_rad_pos : ∀ z ∈ K_seam,
      0 < inner ℝ (fderiv ℝ T₀ z (collarRadUnit z)) (collarRadUnit z) := by
    intro z ⟨h1, h2⟩
    have hzUT0 : z ∈ U_T0 := hKseam_UT0 ⟨h1, h2⟩
    have hT0_bij : Function.Bijective (fderiv ℝ T₀ z) := by
      let e := chartAt Euc4 (F_in z)
      have hT_ev : T₀ =ᶠ[𝓝 z] (inv_out0 ∘ e.symm) ∘ (e ∘ F_in) := by
        have hopen1 : IsOpen (U_T0 ∩ F_in ⁻¹' e.source) :=
          (hFin_cd.continuousOn.mono (Set.inter_subset_left.trans Set.inter_subset_left)).isOpen_inter_preimage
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
          ⟨fderiv ℝ (e ∘ F_out) z y, by simpa using (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd).symm⟩
        exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
      rw [hT_ev.fderiv_eq, fderiv_comp z (hinv_e.differentiableAt (by simp)) (hFin_e.differentiableAt (by simp))]
      exact hinv_bij.comp (hFin_bij z hzUT0.1.1)
    have hr_ne : inner ℝ (fderiv ℝ T₀ z (collarRadUnit z)) (collarRadUnit z) ≠ 0 := by
      intro h0
      have hfix := fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2 hUT0_open hρ0 hKseam_UT0 hT0_cd hT0_id ⟨h1, h2⟩ h0
      have heq : fderiv ℝ T₀ z (collarRadUnit z) = collarRadUnit z := hT0_bij.1 hfix
      have h1norm : ‖collarRadUnit z‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp (by rw [h1]; norm_num))
      have hcontr : (1 : ℝ) = 0 := by
        calc (1 : ℝ) = ‖collarRadUnit z‖ ^ 2 := by rw [h1norm]; ring
          _ = inner ℝ (collarRadUnit z) (collarRadUnit z) := (real_inner_self_eq_norm_sq _).symm
          _ = inner ℝ (fderiv ℝ T₀ z (collarRadUnit z)) (collarRadUnit z) := by rw [heq]
          _ = 0 := h0
      exact one_ne_zero hcontr
    have hlt_rad : ∀ z' : Euc4, ‖(euc4ToEuc2Prod z').1‖ = 1 → ‖(euc4ToEuc2Prod z').2‖ < ρ →
        0 ≤ inner ℝ (fderiv ℝ T₀ z' (collarRadUnit z')) (collarRadUnit z') := by
      intro z' h1' h2'
      by_contra hneg; push Not at hneg
      have hz'UT0 : z' ∈ U_T0 := hKseam_UT0 ⟨h1', h2'.le⟩
      have hγ_d : HasDerivAt (fun t : ℝ => z' - t • collarRadUnit z') (-collarRadUnit z') 0 := by
        simpa [sub_eq_add_neg, smul_neg] using
          ((hasDerivAt_id (0 : ℝ)).smul_const (-collarRadUnit z')).const_add z'
      have hTγ_d : HasDerivAt (fun t : ℝ => T₀ (z' - t • collarRadUnit z'))
          (fderiv ℝ T₀ z' (-collarRadUnit z')) 0 := by
        have hfd : HasFDerivAt T₀ (fderiv ℝ T₀ z') (z' - (0 : ℝ) • collarRadUnit z') := by
          rw [zero_smul, sub_zero]
          exact ((hT0_cd.contDiffAt (hUT0_open.mem_nhds hz'UT0)).differentiableAt (by simp)).hasFDerivAt
        exact hfd.comp_hasDerivAt 0 hγ_d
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
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht0), one_mul] at this
        linarith
      have hcont_Tγ : ContinuousAt (fun t : ℝ => T₀ (z' - t • collarRadUnit z')) 0 := hTγ_d.continuousAt
      have hmem_UT_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), z' - t • collarRadUnit z' ∈ U_T0 :=
        nhdsWithin_le_nhds (hγ_d.continuousAt.preimage_mem_nhds (by simpa using hUT0_open.mem_nhds hz'UT0))
      have hmem_v_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).2‖ < ρ := by
        have hv_c : ContinuousAt (fun t : ℝ => ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).2‖) 0 :=
          (continuous_norm.comp euc4SndCLM.continuous).continuousAt.comp hcont_Tγ
        exact nhdsWithin_le_nhds (hv_c.preimage_mem_nhds (t := Iio ρ) (by
          rw [zero_smul, sub_zero, hT0_id z' h1' h2'.le]; exact Iio_mem_nhds h2'))
      have hmem_u_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).1‖ < 1 + ε₀ := by
        have hu_c : ContinuousAt (fun t : ℝ => ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).1‖) 0 :=
          (continuous_norm.comp euc4FstCLM.continuous).continuousAt.comp hcont_Tγ
        exact nhdsWithin_le_nhds (hu_c.preimage_mem_nhds (t := Iio (1 + ε₀)) (by
          rw [zero_smul, sub_zero, hT0_id z' h1' h2'.le, h1']; exact Iio_mem_nhds (by linarith)))
      have ht_small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < (1 - r_in) / 2 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
      have hall_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 1 < f_sq t ∧
          z' - t • collarRadUnit z' ∈ U_T0 ∧
          ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).2‖ < ρ ∧
          ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).1‖ < 1 + ε₀ ∧ t < (1 - r_in) / 2 := by
        filter_upwards [self_mem_nhdsWithin, hslope_ev, hmem_UT_ev, hmem_v_ev, hmem_u_ev, ht_small] with
          t ht0 hgt1 htUT htv htu ht1
        exact ⟨ht0, hgt1, htUT, htv, htu, ht1⟩
      obtain ⟨t, ht0, hgt1, htUT, htv, htu, ht1⟩ := hall_ev.exists
      have hzt_u_eq : ‖(euc4ToEuc2Prod (z' - t • collarRadUnit z')).1‖ = 1 - t := by
        have hEq : (euc4ToEuc2Prod (z' - t • collarRadUnit z')).1 = (1 - t) • (euc4ToEuc2Prod z').1 := by
          have her' : collarRadUnit z' = euc2ProdToEuc4 ((euc4ToEuc2Prod z').1, 0) := by simp [collarRadUnit, h1']
          rw [her']; ext i; fin_cases i <;> simp [euc4ToEuc2Prod, euc2ProdToEuc4, sub_mul]
        rw [hEq, norm_smul, Real.norm_eq_abs, h1', mul_one, abs_of_pos (by linarith [ht1, _hrin0])]
      have hzt_v_eq : (euc4ToEuc2Prod (z' - t • collarRadUnit z')).2 = (euc4ToEuc2Prod z').2 := by
        have her' : collarRadUnit z' = euc2ProdToEuc4 ((euc4ToEuc2Prod z').1, 0) := by simp [collarRadUnit, h1']
        rw [her']; ext i; fin_cases i <;> simp [euc4ToEuc2Prod, euc2ProdToEuc4]
      have hzt_in : z' - t • collarRadUnit z' ∈ K_in ∩ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1} :=
        ⟨hKin_collar ⟨by linarith [hzt_u_eq, ht1], by linarith [hzt_u_eq, ht0],
          by rw [hzt_v_eq]; exact h2'.le⟩, by rw [Set.mem_ofPred_eq, hzt_u_eq]; linarith [ht0]⟩
      have hTzt_out : T₀ (z' - t • collarRadUnit z') ∈ K_out :=
        ⟨by nlinarith [norm_nonneg (euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).1, hgt1],
          htu.le, htv.le⟩
      have hEq_im : F_in (z' - t • collarRadUnit z') = F_out (T₀ (z' - t • collarRadUnit z')) :=
        (hinv0_right (F_in (z' - t • collarRadUnit z')) htUT.2.2).symm
      exact Set.disjoint_left.mp hDisj ⟨_, hzt_in, rfl⟩ ⟨_, hTzt_out, hEq_im.symm⟩
    have hr_nonneg : 0 ≤ inner ℝ (fderiv ℝ T₀ z (collarRadUnit z)) (collarRadUnit z) := by
      let zn : ℕ → Euc4 := fun n =>
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (1 - 1 / ((n : ℝ) + 2)) • (euc4ToEuc2Prod z).2)
      have hzn_tend : Tendsto zn atTop (𝓝 z) := by
        have h10 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => by
            simp [Function.comp]; ring_nf
        have h2t : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • (euc4ToEuc2Prod z).2) atTop
            (𝓝 (euc4ToEuc2Prod z).2) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h10).smul (tendsto_const_nhds (x := (euc4ToEuc2Prod z).2))
        have h3t := (euc2ProdToEuc4CLM.continuous.tendsto _).comp
          ((tendsto_const_nhds (x := (euc4ToEuc2Prod z).1)).prodMk_nhds h2t)
        rwa [show euc2ProdToEuc4CLM ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) = z from euc2ProdToEuc4_euc4ToEuc2Prod z] at h3t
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
  -- Step 3: `Λ₀ := min (c_T / 4) 1` and rescaled `F_out' := F_out ∘ outerCollarMap4D Λ₀ ε₀`:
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
  let F_out' : Euc4 → M := F_out ∘ outerCollarMap4D Λ₀ ε₀
  let Uout' : Set Euc4 := {z : Euc4 | (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖} ∩ outerCollarMap4D Λ₀ ε₀ ⁻¹' Uout
  have hUout'_open : IsOpen Uout' :=
    (contDiffOn_outerCollarMap4D Λ₀ ε₀).continuousOn.isOpen_inter_preimage
      (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)) hUout_open
  have hKout_maps_Kout : ∀ z ∈ K_out, outerCollarMap4D Λ₀ ε₀ z ∈ K_out := fun z hz => by
    have hge12 : (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_fst_outerCollarMap4D hΛ₀_pos hΛ₀_le1 hε₀ hge12]
      exact (outerCollarProfile_bounds hΛ₀_pos hΛ₀_le1 hε₀ hz.1 hz.2.1).1
    · rw [norm_fst_outerCollarMap4D hΛ₀_pos hΛ₀_le1 hε₀ hge12]
      exact (outerCollarProfile_bounds hΛ₀_pos hΛ₀_le1 hε₀ hz.1 hz.2.1).2
    · rw [snd_outerCollarMap4D]; exact hz.2.2
  have hKout_Uout' : K_out ⊆ Uout' := fun z hz =>
    ⟨by change (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1], hOut_sub (hKout_maps_Kout z hz)⟩
  have hFout'_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out' Uout' :=
    hFout_cd.comp ((contDiffOn_outerCollarMap4D Λ₀ ε₀).contMDiffOn.mono Set.inter_subset_left) (fun _ hz => hz.2)
  have hFout'_bij : ∀ z ∈ Uout', Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out' z) ∘ F_out') z) := fun z hz => by
    have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (F_out (outerCollarMap4D Λ₀ ε₀ z)) ∘ F_out) (outerCollarMap4D Λ₀ ε₀ z) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hFout_cd.contMDiffAt (hUout_open.mem_nhds hz.2))
    have hcd2 : ContDiffAt ℝ ∞ (outerCollarMap4D Λ₀ ε₀) z :=
      (contDiffOn_outerCollarMap4D Λ₀ ε₀).contDiffAt
        ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds hz.1)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_out (outerCollarMap4D Λ₀ ε₀ z)) ∘ F_out) ∘
      outerCollarMap4D Λ₀ ε₀) z)
    rw [fderiv_comp z (hcd1.differentiableAt (by simp)) (hcd2.differentiableAt (by simp))]
    exact (hFout_bij _ hz.2).comp (outerCollarMap4D_bijective_fderiv hΛ₀_pos hΛ₀_le1 hε₀ hz.1)
  have hFout'_inj : Set.InjOn F_out' K_out := fun z₁ hz₁ z₂ hz₂ hEq =>
    outerCollarMap4D_injOn hΛ₀_pos hΛ₀_le1 hε₀
      (show (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z₁).1‖ by linarith [hz₁.1])
      (show (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z₂).1‖ by linarith [hz₂.1])
      (hFout_inj (hKout_maps_Kout z₁ hz₁) (hKout_maps_Kout z₂ hz₂) hEq)
  obtain ⟨W_out, inv_out, hWout_open, hKout_Wout, hWout_Uout', hFout'_inj_W, _,
    hinvOut_cd, hinvOut_left, hinvOut_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUout'_open hKout_cpt hKout_Uout' hFout'_cd hFout'_bij hFout'_inj
  have hAgree' : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ →
      F_in z = F_out' z := fun z h1 h2 => by
    change F_in z = F_out (outerCollarMap4D Λ₀ ε₀ z)
    rw [outerCollarMap4D_eq_collarLinMap hε₀ (by linarith),
      show collarLinMap Λ₀ z = z by simp [collarLinMap, h1, euc2ProdToEuc4_euc4ToEuc2Prod]]
    exact hAgree z h1 h2
  -- Step 4: `W_seam`, `U_TS`, `T`, `S`:
  let W_seam : Set Euc4 := W_out ∩ F_out' ⁻¹' (Vseam ∩ (F_in '' W_in))
  have hWseam_open : IsOpen W_seam :=
    (hFout'_cd.continuousOn.mono hWout_Uout').isOpen_inter_preimage hWout_open (hVseam_open.inter hFWin_open)
  have hKseam_Wseam : K_seam ⊆ W_seam := fun z hz =>
    ⟨hKout_Wout (hKseam_sub_Kout hz),
      ⟨hSeam_in_V ⟨z, hz, by rw [← hAgree z hz.1 hz.2, hAgree' z hz.1 hz.2]⟩,
        ⟨z, hKin_Win (hKseam_sub_Kin hz), hAgree' z hz.1 hz.2⟩⟩⟩
  have hFWseam_open : IsOpen (F_out' '' W_seam) :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hUout'_open hFout'_cd hFout'_bij
      hWseam_open (Set.inter_subset_left.trans hWout_Uout')
  let U_TS : Set Euc4 :=
    (W_in ∩ W_seam) ∩
    (W_in ∩ F_in ⁻¹' (F_out' '' W_seam)) ∩
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 + ε₀ / 4} ∩
    (W_out ∩ outerCollarMap4D Λ₀ ε₀ ⁻¹' W_out0)
  have hUTS_open : IsOpen U_TS :=
    (((hWin_open.inter hWseam_open).inter
      ((hFin_cd.continuousOn.mono hWin_Uin).isOpen_inter_preimage hWin_open hFWseam_open)).inter
      (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)).inter
      (((contDiffOn_outerCollarMap4D Λ₀ ε₀).continuousOn.mono
        (hWout_Uout'.trans Set.inter_subset_left)).isOpen_inter_preimage hWout_open hWout0_open)
  have hKseam_UTS : K_seam ⊆ U_TS := fun z hz =>
    ⟨⟨⟨⟨hKin_Win (hKseam_sub_Kin hz), hKseam_Wseam hz⟩,
      ⟨hKin_Win (hKseam_sub_Kin hz),
        ⟨z, hKseam_Wseam hz, (hAgree' z hz.1 hz.2).symm⟩⟩⟩,
      by change ‖(euc4ToEuc2Prod z).1‖ < 1 + ε₀ / 4; linarith [hz.1]⟩,
      ⟨hKout_Wout (hKseam_sub_Kout hz), by
        rw [mem_preimage, outerCollarMap4D_eq_collarLinMap hε₀ (by linarith [hz.1]),
          show collarLinMap Λ₀ z = z by simp [collarLinMap, hz.1, euc2ProdToEuc4_euc4ToEuc2Prod]]
        exact hKout_Wout0 (hKseam_sub_Kout hz)⟩⟩
  let T : Euc4 → Euc4 := inv_out ∘ F_in
  let S : Euc4 → Euc4 := inv_in ∘ F_out'
  have hT_cd : ContDiffOn ℝ ∞ T U_TS :=
    contMDiffOn_iff_contDiffOn.mp
      (hinvOut_cd.comp (hFin_cd.mono ((Set.inter_subset_left.trans (Set.inter_subset_left.trans
        (Set.inter_subset_left.trans Set.inter_subset_left))).trans hWin_Uin))
        (fun _ hz => Set.image_mono Set.inter_subset_left hz.1.1.2.2))
  have hS_cd : ContDiffOn ℝ ∞ S U_TS :=
    contMDiffOn_iff_contDiffOn.mp
      (hinvIn_cd.comp (hFout'_cd.mono (Set.inter_subset_right.trans (Set.inter_subset_left.trans hWout_Uout')))
        (fun _ hz => hz.1.1.1.2.2.2))
  have hT_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → T z = z :=
    fun z h1 h2 => by change inv_out (F_in z) = z; rw [hAgree' z h1 h2, hinvOut_left z (hKout_Wout (hKseam_sub_Kout ⟨h1, h2⟩))]
  have hS_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → S z = z :=
    fun z h1 h2 => by change inv_in (F_out' z) = z; rw [← hAgree' z h1 h2, hinvIn_left z (hKin_Win (hKseam_sub_Kin ⟨h1, h2⟩))]
  have hT_rad_ge4 : ∀ z ∈ K_seam,
      4 ≤ inner ℝ (fderiv ℝ T z (collarRadUnit z)) (collarRadUnit z) := by
    intro z hz
    have hzUTS : z ∈ U_TS := hKseam_UTS hz
    have hcomp_ev : (collarLinMap Λ₀ ∘ T) =ᶠ[𝓝 z] T₀ := by
      have hO : IsOpen (U_TS ∩ T ⁻¹' U_TS) := hT_cd.continuousOn.isOpen_inter_preimage hUTS_open hUTS_open
      filter_upwards [hO.mem_nhds ⟨hzUTS, by rw [mem_preimage, hT_id z hz.1 hz.2]; exact hzUTS⟩] with w hw
      have hTw_lt : ‖(euc4ToEuc2Prod (T w)).1‖ ≤ 1 + ε₀ / 4 := (show ‖(euc4ToEuc2Prod (T w)).1‖ < 1 + ε₀ / 4 from hw.2.1.2).le
      have hEq1 : outerCollarMap4D Λ₀ ε₀ (T w) = collarLinMap Λ₀ (T w) := outerCollarMap4D_eq_collarLinMap hε₀ hTw_lt
      have hFout_eq : F_out (outerCollarMap4D Λ₀ ε₀ (T w)) = F_in w :=
        hinvOut_right (F_in w) (Set.image_mono Set.inter_subset_left hw.1.1.1.2.2)
      have h1 : outerCollarMap4D Λ₀ ε₀ (T w) = inv_out0 (F_in w) := by
        rw [← hFout_eq, hinv0_left _ hw.2.2.2]
      change collarLinMap Λ₀ (T w) = inv_out0 (F_in w); rw [← hEq1]; exact h1
    have hL_cd : ContDiffOn ℝ ∞ (collarLinMap Λ₀) U_TS := by
      refine (contDiffOn_outerCollarMap4D Λ₀ ε₀).mono
        (Set.inter_subset_right.trans (Set.inter_subset_left.trans (hWout_Uout'.trans Set.inter_subset_left))) |>.congr ?_
      intro w hw
      exact (outerCollarMap4D_eq_collarLinMap hε₀ (show ‖(euc4ToEuc2Prod w).1‖ < 1 + ε₀ / 4 from hw.1.2).le).symm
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
    have h4 : 4 * Λ₀ ≤ c_T := by linarith [hΛ₀_le_c4]
    nlinarith [hΛ₀_pos]
  have hS_rad_bounds : ∀ z ∈ K_seam,
      0 < inner ℝ (fderiv ℝ S z (collarRadUnit z)) (collarRadUnit z) ∧
      inner ℝ (fderiv ℝ S z (collarRadUnit z)) (collarRadUnit z) ≤ 1 / 4 := by
    intro z hz
    have hzUTS : z ∈ U_TS := hKseam_UTS hz
    have hST_ev : (S ∘ T) =ᶠ[𝓝 z] id := by
      have hO : IsOpen (U_TS ∩ T ⁻¹' U_TS) := hT_cd.continuousOn.isOpen_inter_preimage hUTS_open hUTS_open
      filter_upwards [hO.mem_nhds ⟨hzUTS, by rw [mem_preimage, hT_id z hz.1 hz.2]; exact hzUTS⟩] with w hw
      change inv_in (F_out' (inv_out (F_in w))) = w
      rw [hinvOut_right _ (Set.image_mono Set.inter_subset_left hw.1.1.1.2.2), hinvIn_left _ hw.1.1.1.1.1]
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
  -- Step 5: Uniform derivative bounds on compact `B_η ⊆ U_TS`:
  obtain ⟨η, hη_pos, hη_sub⟩ : ∃ η > 0, {z : Euc4 | Metric.infDist z K_seam ≤ η} ⊆ U_TS := by
    by_cases hUc : U_TSᶜ.Nonempty
    · obtain ⟨x₀, hx₀K, hmin⟩ := hKseam_cpt.exists_isMinOn hKseam_ne (Metric.continuous_infDist_pt U_TSᶜ).continuousOn
      have hpos : 0 < Metric.infDist x₀ U_TSᶜ :=
        (hUTS_open.isClosed_compl.notMem_iff_infDist_pos hUc).mp (fun h => h (hKseam_UTS hx₀K))
      refine ⟨Metric.infDist x₀ U_TSᶜ / 2, half_pos hpos, fun z hz => ?_⟩
      by_contra hzU
      have hle : Metric.infDist z K_seam ≤ Metric.infDist x₀ U_TSᶜ / 2 := hz
      obtain ⟨w, hwK, hdw⟩ := hKseam_cpt.exists_isMinOn hKseam_ne
        (f := fun q : Euc4 => dist z q) (continuous_const.dist continuous_id).continuousOn
      have hzw : dist z w ≤ Metric.infDist x₀ U_TSᶜ / 2 := by
        have hEq : Metric.infDist z K_seam = dist z w :=
          le_antisymm (Metric.infDist_le_dist_of_mem hwK)
            ((Metric.le_infDist hKseam_ne).mpr fun q hq => hdw hq)
        linarith
      have hmin_w : Metric.infDist x₀ U_TSᶜ ≤ Metric.infDist w U_TSᶜ := hmin hwK
      have hw_le : Metric.infDist w U_TSᶜ ≤ dist w z := Metric.infDist_le_dist_of_mem (show z ∈ U_TSᶜ from hzU)
      rw [dist_comm] at hw_le; linarith
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
      exact ⟨1, zero_lt_one, by simp [hUc]⟩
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
            le_antisymm (Metric.infDist_le_dist_of_mem hwK)
              ((Metric.le_infDist hKseam_ne).mpr fun q hq => hdw hq)
          have hz' : Metric.infDist z K_seam ≤ η := hz; linarith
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
    (continuous_norm.comp_continuousOn ((hfdT_cd.continuousOn).mono hη_sub))
  obtain ⟨x2T, _, hM2T_max⟩ := hBη_cpt.exists_isMaxOn hBη_ne
    (continuous_norm.comp_continuousOn ((hfdT_cd.continuousOn_fderiv_of_isOpen hUTS_open (by simp)).mono hη_sub))
  obtain ⟨x1S, _, hM1S_max⟩ := hBη_cpt.exists_isMaxOn hBη_ne
    (continuous_norm.comp_continuousOn ((hfdS_cd.continuousOn).mono hη_sub))
  obtain ⟨x2S, _, hM2S_max⟩ := hBη_cpt.exists_isMaxOn hBη_ne
    (continuous_norm.comp_continuousOn ((hfdS_cd.continuousOn_fderiv_of_isOpen hUTS_open (by simp)).mono hη_sub))
  let M1T : ℝ := ‖fderiv ℝ T x1T‖ + 1
  let M2T : ℝ := ‖fderiv ℝ (fderiv ℝ T) x2T‖ + 1
  let M1S : ℝ := ‖fderiv ℝ S x1S‖ + 1
  let M2S : ℝ := ‖fderiv ℝ (fderiv ℝ S) x2S‖ + 1
  have hM1T_pos : 0 < M1T := by positivity
  have hM2T_pos : 0 < M2T := by positivity
  have hM1S_pos : 0 < M1S := by positivity
  have hM2S_pos : 0 < M2S := by positivity
  let C1 : ℝ := M1T + 2
  have hC1_pos : 0 < C1 := by positivity
  let C_rem : ℝ := M1S * M2T + M2S * C1 ^ 2 + 1
  have hCrem_pos : 0 < C_rem := by positivity
  let δ_max : ℝ := min (min (η / (2 * C1)) (1 / (8 * C_rem))) ((1 - r_in) / 4)
  have hδmax_pos : 0 < δ_max := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
  -- Step 6: Invoke `exists_smooth_collar_blend_4d` on `U_blend := U_TS ∩ {1 - δ_max < ‖u‖}`:
  let U_blend : Set Euc4 := U_TS ∩ {z : Euc4 | 1 - δ_max < ‖(euc4ToEuc2Prod z).1‖}
  have hUblend_open : IsOpen U_blend :=
    hUTS_open.inter (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous))
  have hKseam_Ublend : K_seam ⊆ U_blend := fun z hz =>
    ⟨hKseam_UTS hz, by change 1 - δ_max < ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1, hδmax_pos]⟩
  obtain ⟨δ, Λ, hδ_pos, hδ_le8, hΛ_pos, hΛ_le, hTb_in, hTb_out,
    ⟨V_b, hVb_open, hA_Vb, hVb_Ub, hTb_cd, hTb_bij⟩, hTb_inj, hTb_maps, hTb_lt1⟩ :=
    exists_smooth_collar_blend_4d hUblend_open hρ0 hρ1 hKseam_Ublend
      (hT_cd.mono Set.inter_subset_left) hT_id (fun z h1 h2 => by
        have hrad := hT_rad_ge4 z ⟨h1, h2⟩
        have her : collarRadUnit z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) := by simp [collarRadUnit, h1]
        rw [her] at hrad; linarith)
  have hδ_lt_max : δ < δ_max := by
    let z0 : Euc4 := euc2ProdToEuc4 ((1 - δ) • torusBaseE0, 0)
    have hz0A : z0 ∈ {z : Euc4 | 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} := by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [z0, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_torusBaseE0,
          abs_of_pos (by linarith : (0 : ℝ) < 1 - δ)]
      · linarith
      · exact hρ0.le
    have hz0_lt : 1 - δ_max < ‖(euc4ToEuc2Prod z0).1‖ := (hVb_Ub (hA_Vb hz0A)).2
    have hz0_norm : ‖(euc4ToEuc2Prod z0).1‖ = 1 - δ := by
      simp [z0, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_torusBaseE0,
        abs_of_pos (by linarith : (0 : ℝ) < 1 - δ)]
    linarith
  have hδ_le_rin : δ ≤ (1 - r_in) / 4 := (hδ_lt_max.le).trans (min_le_right _ _)
  have hΛ_le1 : Λ ≤ 1 := by linarith
  -- Step 7: Assemble `F_std` on `W = W_in' ∪ W_mid ∪ W_out'`:
  let W_in' : Set Euc4 := Uin ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4}
  let W_mid0 : Set Euc4 := V_b ∩ {z : Euc4 | 1 - δ < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1}
  let W_mid : Set Euc4 := W_mid0 ∩ collarBlendMap Λ δ T ⁻¹' W_seam
  let W_out' : Set Euc4 := {z : Euc4 | 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧ outerCollarMap4D Λ ε₀ z ∈ W_out}
  have hWin'_open : IsOpen W_in' :=
    hUin_open.inter (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)
  have hWmid0_open : IsOpen W_mid0 :=
    hVb_open.inter ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const))
  have hWmid_open : IsOpen W_mid :=
    (hTb_cd.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage hWmid0_open hWseam_open
  have hWout'_open : IsOpen W_out' := by
    have h1 : IsOpen {z : Euc4 | 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
    have hsub : {z : Euc4 | 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖} ⊆ {z : Euc4 | (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖} :=
      fun z hz => by change (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖; linarith [show 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖ from hz]
    exact ((contDiffOn_outerCollarMap4D Λ ε₀).continuousOn.mono hsub).isOpen_inter_preimage h1 hWout_open
  let W : Set Euc4 := W_in' ∪ W_mid ∪ W_out'
  have hW_open : IsOpen W := (hWin'_open.union hWmid_open).union hWout'_open
  let F_std : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 3 * δ / 4 then F_in z
    else if ‖(euc4ToEuc2Prod z).1‖ < 1 then F_out' (collarBlendMap Λ δ T z)
    else F_out' (outerCollarMap4D Λ ε₀ z)
  have hFstd_Win : ∀ z ∈ W_in', F_std z = F_in z := fun z hz => by
    dsimp only [F_std]; exact ite_eq_left (show ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4 from hz.2).le
  have hFstd_Wmid : ∀ z ∈ W_mid, F_std z = F_out' (collarBlendMap Λ δ T z) := fun z hz => by
    dsimp only [F_std]
    split_ifs with h1 h2
    · rw [hTb_in z (by linarith [show 1 - δ < ‖(euc4ToEuc2Prod z).1‖ from hz.1.2.1]) h1]
      exact (hinvOut_right (F_in z) (Set.image_mono Set.inter_subset_left (hVb_Ub hz.1.1).1.1.1.2.2)).symm
    · rfl
    · exact False.elim (h2 hz.1.2.2)
  have hFstd_Wout' : ∀ z ∈ W_out', F_std z = F_out' (outerCollarMap4D Λ ε₀ z) := fun z hz => by
    dsimp only [F_std]
    have hnot1 : ¬ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 3 * δ / 4 := by
      linarith [show 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖ from hz.1, hδ_pos]
    rw [ite_eq_right hnot1]
    split_ifs with hlt
    · rw [hTb_out z (by linarith [show 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖ from hz.1]) (by linarith [hlt, hδ_pos]),
        outerCollarMap4D_eq_collarLinMap hε₀ (by linarith [hlt, hε₀])]
    · rfl
  have hUin_W : ∀ z ∈ Uin, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ → z ∈ W := fun z hz hu =>
    Or.inl (Or.inl ⟨hz, show ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4 by linarith⟩)
  have hKin_W : K_in ⊆ W := fun z hz_in => by
    by_cases h1 : ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4
    · exact Or.inl (Or.inl ⟨hKin_sub hz_in, h1⟩)
    · push Not at h1
      have hv : ‖(euc4ToEuc2Prod z).2‖ ≤ ρ := hKin_v z hz_in
      by_cases h2 : ‖(euc4ToEuc2Prod z).1‖ < 1
      · have hzA : 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ :=
          ⟨by linarith, h2.le, hv⟩
        exact Or.inl (Or.inr ⟨⟨hA_Vb hzA, by linarith, h2⟩, (hTb_maps z hzA).1.1.1.1.2⟩)
      · push Not at h2
        have hu1 : ‖(euc4ToEuc2Prod z).1‖ = 1 := le_antisymm (hKin_le1 z hz_in) h2
        exact Or.inr ⟨by linarith, by
          rw [outerCollarMap4D_eq_collarLinMap hε₀ (by linarith),
            show collarLinMap Λ z = z by simp [collarLinMap, hu1, euc2ProdToEuc4_euc4ToEuc2Prod]]
          exact hKout_Wout (hKseam_sub_Kout ⟨hu1, hv⟩)⟩
  -- Step 8: Taylor bound `1 - δ < ‖(S (collarBlendMap Λ δ T z)).1‖` for global injectivity on `K_in`:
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
    have her_norm : ‖er‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp (by
      simp [w, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀]))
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
    have hδmax_η : δ_max ≤ η / (2 * C1) := (min_le_left _ _).trans (min_le_left _ _)
    have hδmax_rem : δ_max ≤ 1 / (8 * C_rem) := (min_le_left _ _).trans (min_le_right _ _)
    have hball_sub_Bη : Metric.closedBall w (C1 * (1 - r)) ⊆ B_η := fun x hx => by
      have hdx : dist x w ≤ η := by
        have h1 : dist x w ≤ C1 * (1 - r) := Metric.mem_closedBall.mp hx
        have h3 : C1 * δ_max ≤ η / 2 := by
          have := mul_le_mul_of_nonneg_left hδmax_η hC1_pos.le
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
        (fun x hx => by
          have hm : ‖fderiv ℝ T x‖ ≤ ‖fderiv ℝ T x1T‖ := hM1T_max (hball_sub_Bη hx)
          dsimp only [M1T]; linarith)
        (Metric.mem_closedBall_self (by nlinarith)) hz_ball
      rw [hT_id w hwK.1 hwK.2, hzw_norm] at hlip; exact hlip
    let φ : ℝ := collarCut δ z
    have hφ0 : 0 ≤ φ := Real.smoothTransition.nonneg _
    have hφ1 : φ ≤ 1 := Real.smoothTransition.le_one _
    let y : Euc4 := collarBlendMap Λ δ T z
    have hyw : y - w = φ • (T z - w) + (1 - φ) • (collarLinMap Λ z - w) := by
      dsimp only [y, collarBlendMap, φ]
      rw [smul_sub, smul_sub, sub_smul (1 : ℝ) φ w, one_smul]; abel
    have hyw_norm : ‖y - w‖ ≤ C1 * (1 - r) := by
      rw [hyw]
      have hL_norm : ‖collarLinMap Λ z - w‖ ≤ 1 - r := by
        rw [hLw, norm_smul, Real.norm_eq_abs, her_norm, mul_one, abs_mul, abs_of_pos hΛ_pos,
          abs_of_neg (by linarith)]
        nlinarith
      calc ‖φ • (T z - w) + (1 - φ) • (collarLinMap Λ z - w)‖
          ≤ ‖φ • (T z - w)‖ + ‖(1 - φ) • (collarLinMap Λ z - w)‖ := norm_add_le _ _
        _ = φ * ‖T z - w‖ + (1 - φ) * ‖collarLinMap Λ z - w‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hφ0,
              abs_of_nonneg (by linarith)]
        _ ≤ 1 * (M1T * (1 - r)) + 1 * (1 - r) := by
            have h1 := mul_le_mul hφ1 hTz_norm (norm_nonneg _) zero_le_one
            have h2 := mul_le_mul (show 1 - φ ≤ 1 by linarith) hL_norm (norm_nonneg _) zero_le_one
            linarith
        _ ≤ C1 * (1 - r) := by dsimp only [C1]; nlinarith
    have hy_ball : y ∈ Metric.closedBall w (C1 * (1 - r)) := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hyw_norm
    have hremT : ‖T z - w - fderiv ℝ T w (z - w)‖ ≤ M2T * (1 - r) ^ 2 := by
      have h := quadratic_taylor_rem_euc4 hUTS_open hT_cd hM2T_pos.le hball_sub_UTS hz_ball
        (fun x hx => by
          have hm : ‖fderiv ℝ (fderiv ℝ T) x‖ ≤ ‖fderiv ℝ (fderiv ℝ T) x2T‖ := hM2T_max (hball_sub_Bη hx)
          dsimp only [M2T]; linarith)
      rwa [hT_id w hwK.1 hwK.2, hzw_norm] at h
    have hremS : ‖S y - w - fderiv ℝ S w (y - w)‖ ≤ M2S * (C1 * (1 - r)) ^ 2 := by
      have h := quadratic_taylor_rem_euc4 hUTS_open hS_cd hM2S_pos.le hball_sub_UTS hy_ball
        (fun x hx => by
          have hm : ‖fderiv ℝ (fderiv ℝ S) x‖ ≤ ‖fderiv ℝ (fderiv ℝ S) x2S‖ := hM2S_max (hball_sub_Bη hx)
          dsimp only [M2S]; linarith)
      rw [hS_id w hwK.1 hwK.2] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by nlinarith)]; exact hyw_norm)) hM2S_pos.le)
    have hST_lin : fderiv ℝ S w (fderiv ℝ T w (z - w)) = z - w := by
      have hST_ev : (S ∘ T) =ᶠ[𝓝 w] id := by
        have hO : IsOpen (U_TS ∩ T ⁻¹' U_TS) := hT_cd.continuousOn.isOpen_inter_preimage hUTS_open hUTS_open
        filter_upwards [hO.mem_nhds ⟨hKseam_UTS hwK, by rw [mem_preimage, hT_id w hwK.1 hwK.2]; exact hKseam_UTS hwK⟩] with x hx
        change inv_in (F_out' (inv_out (F_in x))) = x
        rw [hinvOut_right _ (Set.image_mono Set.inter_subset_left hx.1.1.1.2.2), hinvIn_left _ hx.1.1.1.1.1]
      have hcomp := fderiv_comp w
        ((hS_cd.contDiffAt (hUTS_open.mem_nhds (by rw [hT_id w hwK.1 hwK.2]; exact hKseam_UTS hwK))).differentiableAt (by simp))
        ((hT_cd.contDiffAt (hUTS_open.mem_nhds (hKseam_UTS hwK))).differentiableAt (by simp))
      rw [hT_id w hwK.1 hwK.2, hST_ev.fderiv_eq, fderiv_id] at hcomp
      simpa using (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L (z - w)) hcomp).symm
    have hM1S_w : ‖fderiv ℝ S w‖ ≤ M1S := by
      have hm : ‖fderiv ℝ S w‖ ≤ ‖fderiv ℝ S x1S‖ := hM1S_max (hKseam_sub_Bη hwK)
      dsimp only [M1S]; linarith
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
    have hInner_ge : -(9 / 8 : ℝ) * (1 - r) ≤ inner ℝ (S y - w) er := by
      have hSw := hS_rad_bounds w hwK
      have hrem_norm : ‖φ • fderiv ℝ S w R_T + R_S‖ ≤ C_rem * (1 - r) ^ 2 := by
        calc ‖φ • fderiv ℝ S w R_T + R_S‖
            ≤ ‖φ • fderiv ℝ S w R_T‖ + ‖R_S‖ := norm_add_le _ _
          _ = φ * ‖fderiv ℝ S w R_T‖ + ‖R_S‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hφ0]
          _ ≤ 1 * (M1S * (M2T * (1 - r) ^ 2)) + M2S * (C1 * (1 - r)) ^ 2 := by
              have ha : ‖fderiv ℝ S w R_T‖ ≤ M1S * (M2T * (1 - r) ^ 2) :=
                ((fderiv ℝ S w).le_opNorm R_T).trans
                  (mul_le_mul hM1S_w hremT (norm_nonneg _) hM1S_pos.le)
              have hb : φ * ‖fderiv ℝ S w R_T‖ ≤ 1 * (M1S * (M2T * (1 - r) ^ 2)) :=
                mul_le_mul hφ1 ha (norm_nonneg _) zero_le_one
              linarith [hremS]
          _ ≤ C_rem * (1 - r) ^ 2 := by dsimp only [C_rem]; nlinarith [sq_nonneg (1 - r)]
      have hrem_in : -(C_rem * (1 - r) ^ 2) ≤ inner ℝ (φ • fderiv ℝ S w R_T + R_S) er := by
        have hcs := abs_real_inner_le_norm (φ • fderiv ℝ S w R_T + R_S) er
        rw [her_norm, mul_one] at hcs
        linarith [(abs_le.mp hcs).1, hrem_norm]
      have hCrem_sm : C_rem * (1 - r) ≤ 1 / 8 := by
        have h3 : C_rem * δ_max ≤ 1 / 8 := by
          have := mul_le_mul_of_nonneg_left hδmax_rem hCrem_pos.le
          have hEq : C_rem * (1 / (8 * C_rem)) = 1 / 8 := by field_simp [hCrem_pos.ne']
          linarith
        nlinarith [hδ_lt_max, h1mr_lt]
      have hSy_grp : S y - w = (φ • (r - 1) • er + (1 - φ) • (Λ * (r - 1)) • fderiv ℝ S w er) +
          (φ • fderiv ℝ S w R_T + R_S) := by rw [hSy_split]; abel
      rw [hSy_grp, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
        inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, her_norm]
      simp only [conj_trivial, one_pow, mul_one]
      have hSw' : 0 < inner ℝ (fderiv ℝ S w er) er ∧ inner ℝ (fderiv ℝ S w er) er ≤ 1 / 4 := hSw
      have hprod_le1 : Λ * inner ℝ (fderiv ℝ S w er) er ≤ 1 := by nlinarith [hΛ_pos, hΛ_le, hSw'.1, hSw'.2]
      have hlin : -(1 - r) ≤ φ * (r - 1) + (1 - φ) * (Λ * (r - 1) * inner ℝ (fderiv ℝ S w er) er) := by
        nlinarith [hφ0, hφ1, hprod_le1, hlt]
      have hrem2 : -(1 / 8 : ℝ) * (1 - r) ≤ inner ℝ (φ • fderiv ℝ S w R_T + R_S) er := by
        nlinarith [hrem_in, hCrem_sm, hlt]
      linarith
    have hnorm_ge : 1 + inner ℝ (S y - w) er ≤ ‖(euc4ToEuc2Prod (S y)).1‖ := by
      have h1 : inner ℝ (euc4ToEuc2Prod (S y)).1 u₀ ≤ ‖(euc4ToEuc2Prod (S y)).1‖ := by
        have := real_inner_le_norm (euc4ToEuc2Prod (S y)).1 u₀
        rwa [hu₀, mul_one] at this
      have h2 : inner ℝ (S y - w) er = inner ℝ (euc4ToEuc2Prod (S y)).1 u₀ - 1 := by
        have hEq := inner_collarRadUnit w (S y - w)
        simp only [w, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀, inv_one, one_smul] at hEq
        change inner ℝ (S y - w) (collarRadUnit w) = _
        rw [hEq]
        have hsub : (euc4ToEuc2Prod (S y - w)).1 = (euc4ToEuc2Prod (S y)).1 - u₀ := by
          ext i; fin_cases i <;> simp [euc4ToEuc2Prod, w, euc2ProdToEuc4]
        rw [hsub, inner_sub_left, real_inner_self_eq_norm_sq, hu₀, one_pow]
      linarith
    have h98 : 1 - δ < 1 - (9 / 8 : ℝ) * (1 - r) := by linarith [show (1 - r : ℝ) < 3 * δ / 4 by linarith]
    linarith
  -- Step 9: Smoothness, bijective fderiv, and global injectivity on `K_in`:
  have hFstd_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_std W := by
    intro z hz
    rcases hz with (hz1 | hz2) | hz3
    · exact ((hFin_cd.contMDiffAt (hUin_open.mem_nhds hz1.1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWin'_open.mem_nhds hz1) hFstd_Win)).contMDiffWithinAt
    · have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_out' ∘ collarBlendMap Λ δ T) z :=
        (hFout'_cd.contMDiffAt (hUout'_open.mem_nhds (hWout_Uout' hz2.2.1))).comp z
          (hTb_cd.contMDiffOn.contMDiffAt (hVb_open.mem_nhds hz2.1.1))
      exact (hmd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWmid_open.mem_nhds hz2) hFstd_Wmid)).contMDiffWithinAt
    · have hsub : {x : Euc4 | 1 - δ / 4 < ‖(euc4ToEuc2Prod x).1‖} ⊆ {x : Euc4 | (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod x).1‖} :=
        fun x hx => by change (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod x).1‖; linarith [show 1 - δ / 4 < ‖(euc4ToEuc2Prod x).1‖ from hx]
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_out' ∘ outerCollarMap4D Λ ε₀) z :=
        (hFout'_cd.contMDiffAt (hUout'_open.mem_nhds (hWout_Uout' hz3.2))).comp z
          ((contDiffOn_outerCollarMap4D Λ ε₀).contMDiffOn.contMDiffAt
            ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds (hsub hz3.1)))
      exact (hmd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWout'_open.mem_nhds hz3) hFstd_Wout')).contMDiffWithinAt
  have hFstd_bij : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_std z) ∘ F_std) z) := by
    intro z hz
    rcases hz with (hz1 | hz2) | hz3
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
    · have hev : (chartAt Euc4 (F_std z) ∘ F_std) =ᶠ[𝓝 z]
          ((chartAt Euc4 (F_out' (outerCollarMap4D Λ ε₀ z)) ∘ F_out') ∘ outerCollarMap4D Λ ε₀) := by
        filter_upwards [hWout'_open.mem_nhds hz3] with w hw
        simp only [Function.comp_def, hFstd_Wout' w hw, hFstd_Wout' z hz3]
      have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (F_out' (outerCollarMap4D Λ ε₀ z)) ∘ F_out') (outerCollarMap4D Λ ε₀ z) :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hFout'_cd.contMDiffAt (hUout'_open.mem_nhds (hWout_Uout' hz3.2)))
      have hgt12 : (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ := by linarith [show 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖ from hz3.1]
      rw [hev.fderiv_eq, fderiv_comp z (hcd1.differentiableAt (by simp))
        (((contDiffOn_outerCollarMap4D Λ ε₀).contDiffAt
          ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds hgt12)).differentiableAt (by simp))]
      exact (hFout'_bij _ (hWout_Uout' hz3.2)).comp (outerCollarMap4D_bijective_fderiv hΛ_pos hΛ_le1 hε₀ hgt12)
  let G : Euc4 → Euc4 := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ < 1 then collarBlendMap Λ δ T z else outerCollarMap4D Λ ε₀ z
  have hFG_eq : ∀ z, 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → G z ∈ W_out ∧ F_std z = F_out' (G z) := by
    intro z h1 h2 h3
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 1
    · have hzA : 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ :=
        ⟨h1, hlt.le, h3⟩
      dsimp only [G]; rw [ite_eq_left hlt]
      refine ⟨(hTb_maps z hzA).1.2.1, ?_⟩
      dsimp only [F_std]
      split_ifs with hle
      · rw [hTb_in z (by linarith) hle]
        exact (hinvOut_right (F_in z) (Set.image_mono Set.inter_subset_left (hVb_Ub (hA_Vb hzA)).1.1.1.2.2)).symm
      · rfl
    · have hu1 : ‖(euc4ToEuc2Prod z).1‖ = 1 := le_antisymm h2 (le_of_not_gt hlt)
      dsimp only [G]; rw [ite_eq_right hlt]
      refine ⟨by
        rw [outerCollarMap4D_eq_collarLinMap hε₀ (by linarith),
          show collarLinMap Λ z = z by simp [collarLinMap, hu1, euc2ProdToEuc4_euc4ToEuc2Prod]]
        exact hKout_Wout (hKseam_sub_Kout ⟨hu1, h3⟩), ?_⟩
      dsimp only [F_std]
      rw [ite_eq_right (show ¬ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 3 * δ / 4 by linarith), ite_eq_right hlt]
  have hFstd_inj_ann : Set.InjOn F_std {z : Euc4 | 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hG1 := hFG_eq z₁ hz₁.1 hz₁.2.1 hz₁.2.2
    have hG2 := hFG_eq z₂ hz₂.1 hz₂.2.1 hz₂.2.2
    have hGeq : G z₁ = G z₂ := hFout'_inj_W hG1.1 hG2.1 (by rw [← hG1.2, ← hG2.2, hEq])
    dsimp only [G] at hGeq
    by_cases h1 : ‖(euc4ToEuc2Prod z₁).1‖ < 1 <;> by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ < 1
    · rw [ite_eq_left h1, ite_eq_left h2] at hGeq
      exact hTb_inj ⟨hz₁.1, h1.le, hz₁.2.2⟩ ⟨hz₂.1, h2.le, hz₂.2.2⟩ hGeq
    · push Not at h2
      rw [ite_eq_left h1, ite_eq_right (not_lt.mpr h2)] at hGeq
      have hlt1 := hTb_lt1 z₁ ⟨hz₁.1, h1.le, hz₁.2.2⟩ h1
      have hge1 : 1 ≤ ‖(euc4ToEuc2Prod (outerCollarMap4D Λ ε₀ z₂)).1‖ := by
        rw [norm_fst_outerCollarMap4D hΛ_pos hΛ_le1 hε₀ (by linarith)]
        exact (outerCollarProfile_bounds hΛ_pos hΛ_le1 hε₀ h2 (by linarith [hz₂.2.1])).1
      linarith [congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hGeq]
    · push Not at h1
      rw [ite_eq_right (not_lt.mpr h1), ite_eq_left h2] at hGeq
      have hlt1 := hTb_lt1 z₂ ⟨hz₂.1, h2.le, hz₂.2.2⟩ h2
      have hge1 : 1 ≤ ‖(euc4ToEuc2Prod (outerCollarMap4D Λ ε₀ z₁)).1‖ := by
        rw [norm_fst_outerCollarMap4D hΛ_pos hΛ_le1 hε₀ (by linarith)]
        exact (outerCollarProfile_bounds hΛ_pos hΛ_le1 hε₀ h1 (by linarith [hz₁.2.1])).1
      linarith [congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hGeq]
    · push Not at h1 h2
      rw [ite_eq_right (not_lt.mpr h1), ite_eq_right (not_lt.mpr h2)] at hGeq
      exact outerCollarMap4D_injOn hΛ_pos hΛ_le1 hε₀
        (show (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z₁).1‖ by linarith)
        (show (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z₂).1‖ by linarith) hGeq
  have hFstd_inj_Kin : Set.InjOn F_std K_in := by
    have hcross : ∀ {z₁ z₂ : Euc4}, z₁ ∈ K_in → z₂ ∈ K_in →
        ‖(euc4ToEuc2Prod z₁).1‖ < 1 - δ → 1 - 3 * δ / 4 < ‖(euc4ToEuc2Prod z₂).1‖ →
        F_std z₁ = F_std z₂ → False := by
      intro z₁ z₂ hz₁ hz₂ h1 h2 hEq
      have hFg1 : F_std z₁ = F_in z₁ := by dsimp only [F_std]; exact ite_eq_left (by linarith)
      rw [hFg1] at hEq
      by_cases h2lt1 : ‖(euc4ToEuc2Prod z₂).1‖ < 1
      · have hz₂A : 1 - δ ≤ ‖(euc4ToEuc2Prod z₂).1‖ ∧ ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z₂).2‖ ≤ ρ :=
          ⟨by linarith, h2lt1.le, hKin_v z₂ hz₂⟩
        have hFg2 : F_std z₂ = F_out' (collarBlendMap Λ δ T z₂) := by
          dsimp only [F_std]
          rw [ite_eq_right (show ¬ ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - 3 * δ / 4 by linarith), ite_eq_left h2lt1]
        have hmem_FWin : F_out' (collarBlendMap Λ δ T z₂) ∈ F_in '' W_in :=
          (hTb_maps z₂ hz₂A).1.1.1.1.2.2.2
        have hS_in_Win : S (collarBlendMap Λ δ T z₂) ∈ W_in := by
          rcases hmem_FWin with ⟨x, hxWin, hxEq⟩
          have : S (collarBlendMap Λ δ T z₂) = x := by
            change inv_in (F_out' (collarBlendMap Λ δ T z₂)) = x
            rw [← hxEq, hinvIn_left x hxWin]
          rwa [this]
        have hFin_S : F_in (S (collarBlendMap Λ δ T z₂)) = F_in z₁ := by
          change F_in (inv_in (F_out' (collarBlendMap Λ δ T z₂))) = F_in z₁
          rw [hinvIn_right _ hmem_FWin, ← hFg2, hEq]
        have hzEq : S (collarBlendMap Λ δ T z₂) = z₁ := hFin_inj_W hS_in_Win (hKin_Win hz₁) hFin_S
        have hgt := hS_blend_gt z₂ h2 h2lt1 (hKin_v z₂ hz₂)
        rw [hzEq] at hgt; linarith
      · push Not at h2lt1
        have hu2 : ‖(euc4ToEuc2Prod z₂).1‖ = 1 := le_antisymm (hKin_le1 z₂ hz₂) h2lt1
        have hFg2 : F_std z₂ = F_out z₂ := by
          have hinner : outerCollarMap4D Λ ε₀ z₂ = z₂ := by
            rw [outerCollarMap4D_eq_collarLinMap hε₀ (by linarith)]
            simp [collarLinMap, hu2, euc2ProdToEuc4_euc4ToEuc2Prod]
          have houter : outerCollarMap4D Λ₀ ε₀ z₂ = z₂ := by
            rw [outerCollarMap4D_eq_collarLinMap hε₀ (by linarith)]
            simp [collarLinMap, hu2, euc2ProdToEuc4_euc4ToEuc2Prod]
          dsimp only [F_std, F_out']
          rw [ite_eq_right (show ¬ ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - 3 * δ / 4 by linarith),
            ite_eq_right (not_lt.mpr h2lt1)]
          change F_out (outerCollarMap4D Λ₀ ε₀ (outerCollarMap4D Λ ε₀ z₂)) = F_out z₂
          rw [hinner, houter]
        exact Set.disjoint_left.mp hDisj
          ⟨z₁, ⟨hz₁, by change ‖(euc4ToEuc2Prod z₁).1‖ < 1; linarith⟩, hEq.trans hFg2⟩
          ⟨z₂, hKseam_sub_Kout ⟨hu2, hKin_v z₂ hz₂⟩, rfl⟩
    intro z₁ hz₁ z₂ hz₂ hEq
    by_cases h1 : ‖(euc4ToEuc2Prod z₁).1‖ < 1 - δ
    · by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - 3 * δ / 4
      · have hFg1 : F_std z₁ = F_in z₁ := by dsimp only [F_std]; exact ite_eq_left (by linarith)
        have hFg2 : F_std z₂ = F_in z₂ := by dsimp only [F_std]; exact ite_eq_left h2
        exact hFin_inj hz₁ hz₂ (by rw [← hFg1, ← hFg2, hEq])
      · exact False.elim (hcross hz₁ hz₂ h1 (lt_of_not_ge h2) hEq)
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ < 1 - δ
      · by_cases h1le : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 1 - 3 * δ / 4
        · have hFg1 : F_std z₁ = F_in z₁ := by dsimp only [F_std]; exact ite_eq_left h1le
          have hFg2 : F_std z₂ = F_in z₂ := by dsimp only [F_std]; exact ite_eq_left (by linarith)
          exact hFin_inj hz₁ hz₂ (by rw [← hFg1, ← hFg2, hEq])
        · exact False.elim (hcross hz₂ hz₁ h2 (lt_of_not_ge h1le) hEq.symm)
      · push Not at h2
        exact hFstd_inj_ann ⟨h1, hKin_le1 z₁ hz₁, hKin_v z₁ hz₁⟩ ⟨h2, hKin_le1 z₂ hz₂, hKin_v z₂ hz₂⟩ hEq
  -- Step 10: Export exact properties with `Λ_eff := Λ₀ * Λ`!
  refine ⟨δ, Λ₀ * Λ, W, F_std, hδ_pos, hδ_le8, hδ_le_rin,
    mul_pos hΛ₀_pos hΛ_pos, by nlinarith [hΛ₀_pos, hΛ₀_le1, hΛ_pos, hΛ_le],
    hW_open, hUin_W, hKin_W, hFstd_cd, hFstd_bij,
    fun z _ hle => by dsimp only [F_std]; exact ite_eq_left (by linarith), ?_, ?_, ?_, hFstd_inj_Kin⟩
  · -- Exact standardized collar `F_std z = F_out (collarLinMap (Λ₀ * Λ) z)` on `1 - δ/4 ≤ ‖u‖ ≤ 1`!
    intro z hlo hle hv
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
    have h1 : 0 < 1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖) := by nlinarith
    have hnorm_lin : ‖(euc4ToEuc2Prod (collarLinMap Λ z)).1‖ = 1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖) := by
      unfold collarLinMap
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos h1,
        abs_inv, abs_of_pos hu_pos, mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
    have hlin_le : ‖(euc4ToEuc2Prod (collarLinMap Λ z)).1‖ ≤ 1 + ε₀ / 4 := by
      rw [hnorm_lin]; nlinarith
    have hstep : F_std z = F_out' (collarLinMap Λ z) := by
      dsimp only [F_std]
      rw [ite_eq_right (show ¬ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 3 * δ / 4 by linarith)]
      split_ifs with hlt
      · rw [hTb_out z hlo (by linarith)]
      · rw [outerCollarMap4D_eq_collarLinMap hε₀ (by linarith)]
    rw [hstep]
    change F_out (outerCollarMap4D Λ₀ ε₀ (collarLinMap Λ z)) = F_out (collarLinMap (Λ₀ * Λ) z)
    rw [outerCollarMap4D_eq_collarLinMap hε₀ hlin_le, collarLinMap_comp Λ₀ Λ hu_pos h1]
  · -- `1 - δ ≤ ‖u‖ ≤ 1, ‖w‖ ≤ ρ → F_std z ∈ Vseam`
    intro z h1 h2 h3
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 1
    · have hzA : 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ :=
        ⟨h1, hlt.le, h3⟩
      have hEq := (hFG_eq z h1 h2 h3).2
      rw [hEq]; dsimp only [G]; rw [ite_eq_left hlt]
      exact (hTb_maps z hzA).1.1.1.1.2.2.1
    · have hu1 : ‖(euc4ToEuc2Prod z).1‖ = 1 := le_antisymm h2 (le_of_not_gt hlt)
      have hEq := (hFG_eq z h1 h2 h3).2
      rw [hEq]; dsimp only [G]; rw [ite_eq_right hlt]
      have hinner : outerCollarMap4D Λ ε₀ z = z := by
        rw [outerCollarMap4D_eq_collarLinMap hε₀ (by linarith)]
        simp [collarLinMap, hu1, euc2ProdToEuc4_euc4ToEuc2Prod]
      have houter : outerCollarMap4D Λ₀ ε₀ z = z := by
        rw [outerCollarMap4D_eq_collarLinMap hε₀ (by linarith)]
        simp [collarLinMap, hu1, euc2ProdToEuc4_euc4ToEuc2Prod]
      change F_out (outerCollarMap4D Λ₀ ε₀ (outerCollarMap4D Λ ε₀ z)) ∈ Vseam
      rw [hinner, houter]
      exact hSeam_in_V ⟨z, ⟨hu1, h3⟩, rfl⟩
  · -- `1 - δ ≤ ‖u‖ < 1, ‖w‖ ≤ ρ → ∃ q ∈ Uout, ‖q.1‖ < 1 ∧ F_std z = F_out q`
    intro z h1 hlt h3
    have hzA : 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ :=
      ⟨h1, hlt.le, h3⟩
    have hEq := (hFG_eq z h1 hlt.le h3).2
    dsimp only [G] at hEq; rw [ite_eq_left hlt] at hEq
    let y : Euc4 := collarBlendMap Λ δ T z
    have hyW : y ∈ W_out := (hTb_maps z hzA).1.2.1
    have hyU : y ∈ Uout' := hWout_Uout' hyW
    have hy_lt1 : ‖(euc4ToEuc2Prod y).1‖ < 1 := hTb_lt1 z hzA hlt
    have hy_gt12 : (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod y).1‖ := hyU.1
    refine ⟨outerCollarMap4D Λ₀ ε₀ y, hyU.2, ?_, hEq⟩
    rw [outerCollarMap4D_eq_collarLinMap hε₀ (by linarith)]
    have hy_pos : 0 < ‖(euc4ToEuc2Prod y).1‖ := by linarith
    have hf : 0 < 1 - Λ₀ * (1 - ‖(euc4ToEuc2Prod y).1‖) := by nlinarith
    unfold collarLinMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hf,
      abs_inv, abs_of_pos hy_pos, mul_assoc, inv_mul_cancel₀ hy_pos.ne', mul_one]
    nlinarith

end ExtCollarBlend

/-! ## Part 3 — Cap Exterior-Collar Standardization (`exists_cap_standardized_extCollar`) -/

section CapStandardization

set_option maxHeartbeats 1600000 in
/-- **Universal Cap Exterior-Collar Standardization (`exists_cap_standardized_extCollar`)**:
Given a `SmoothModelSurfaceStage4D b_S`, handle `j`, `side : Bool` (`false` = `basisA`, `true` = `basisB`),
any `SmoothCap4D` attached to that basis curve whose open interior avoids `S.toThickened.thickening`,
and any open neighborhood `V_seam` of its attaching boundary `range b_cap.map`, constructs
`C_std : SmoothCap4D b_cap`, `δ ∈ (0, 1/8]`, `Λ ∈ (0, 1/2]` such that:
- `C_std.disc.framing p = C.disc.framing p` for `‖p.1‖ ≤ 1 - δ` (and `extMap` agrees on an open
  neighborhood of `{‖u‖ ≤ 1 - δ, ‖w‖ ≤ 1}`!),
- `C_std.disc.framing p = S.torusMap j (extBasisModel4D side (collarLinMap Λ (handleToEuc4 p)))`
  for `1 - δ / 4 ≤ ‖p.1‖ ≤ 1`,
- `C_std.openInt` stays inside `C.openInt ∪ (V_seam \ S.toThickened.thickening)`,
- **Exact double-point preservation**: every double point of `C_std` lies strictly inside `‖u‖ < 1 - δ`,
  so `C_std` has the **exact same double-point pairs, signs, finiteness, triple-freeness, and
  `discSelfInterSignSum`** as `C`! -/
theorem exists_cap_standardized_extCollar
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_S : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus) (side : Bool)
    (C : SmoothCap4D (if side then S.toThickened.basisB j else S.toThickened.basisA j))
    (hC_disj : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (V_seam : Set M) (hVseam_open : IsOpen V_seam) (hVseam_K : Disjoint V_seam K)
    (hVseam_bdy : Set.range (if side then S.toThickened.basisB j else S.toThickened.basisA j).map ⊆ V_seam) :
    ∃ (C_std : SmoothCap4D (if side then S.toThickened.basisB j else S.toThickened.basisA j))
      (δ Λ : ℝ),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 - δ → C_std.disc.framing p = C.disc.framing p) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 - δ → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        C_std.disc.extMap =ᶠ[𝓝 z] C.disc.extMap) ∧
      (∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
        C_std.disc.framing p = S.torusMap j (extBasisModel4D side (collarLinMap Λ (handleToEuc4 p)))) ∧
      C_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (V_seam \ S.toThickened.thickening) ∧
      Set.range C_std.disc.framing ⊆ Set.range C.disc.framing ∪ V_seam ∧
      (∀ x y : ClosedD2, x ≠ y → (C_std.disc.core x = C_std.disc.core y ↔ C.disc.core x = C.disc.core y)) ∧
      (∀ x y : ClosedD2, x ≠ y → C_std.disc.core x = C_std.disc.core y →
        ‖(x : Euc2)‖ < 1 - δ ∧ ‖(y : Euc2)‖ < 1 - δ) := by
  classical
  let b_cap := if side then S.toThickened.basisB j else S.toThickened.basisA j
  -- Step 1: Open injective neighborhood `W_tor` of `modelPuncturedTorus4D` for `S.torusMap j`:
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    refine (hcl.isCompact.prod isCompact_univ).image ?_
    unfold torusThickMap
    have h1 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.1.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have h2 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have h3 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc2)) :=
      continuous_subtype_val.comp continuous_snd
    exact euc2ProdToEuc4CLM.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h3))).smul h1).prodMk
        ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp h3))).smul h2))
  obtain ⟨W_tor, _, hWtor_open, htor_Wtor, hWtor_dom, htor_injW, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn (S.isOpen_torusOpenDom j) htor_cpt (S.torus_subset_dom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) (S.injOn_torus j)
  -- Step 2: Exclude other pieces of `S.toThickened.thickening` from `V_seam'` near `range b_cap.map`:
  let S_other : Set M :=
    (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∪
    ⋃ l : {l : Fin S.toThickened.genus // l ≠ j}, S.torusMap l.1 '' modelPuncturedTorus4D
  have hSother_closed : IsClosed S_other := by
    have hbase_cpt : IsCompact (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) :=
      ((isCompact_puncturedDiscBase S.toThickened.genus S.genus_pos).image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        ((S.contMDiffOn_baseMap).continuousOn.mono S.base_subset_dom)
    have htorl_cpt : ∀ l : {l : Fin S.toThickened.genus // l ≠ j}, IsCompact (S.torusMap l.1 '' modelPuncturedTorus4D) := fun l =>
      htor_cpt.image_of_continuousOn ((S.contMDiffOn_torusMap l.1).continuousOn.mono (S.torus_subset_dom l.1))
    exact hbase_cpt.isClosed.union (isClosed_iUnion_of_finite fun l => (htorl_cpt l).isClosed)
  have hbcap_eq : ∀ p : attachingRegion,
      b_cap.map p = S.torusMap j (if side then torusBasisBMap p else torusBasisAMap p) := fun p => by
    dsimp only [b_cap]; cases side
    · exact S.basisA_eq j p
    · exact S.basisB_eq j p
  have hbcap_disj_Sother : Disjoint (Set.range b_cap.map) S_other := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hmem
    have hb_eq := hbcap_eq p
    have htor_p : (if side then torusBasisBMap p else torusBasisAMap p) ∈ modelPuncturedTorus4D := by
      rw [← extBasisModel4D_seam side p]
      exact extBasisModel4D_mem_torus side (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp p.2])
        (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num)
        (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_closedBall_zero_iff.mp p.1.2.2])
    rcases hmem with hbase | hother
    · have hinter : b_cap.map p ∈ (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
          (S.torusMap j '' modelPuncturedTorus4D) := ⟨hbase, _, htor_p, hb_eq.symm⟩
      rw [S.base_inter_torus j] at hinter
      rcases hinter with ⟨_, ⟨q, hq, rfl⟩, hqEq⟩
      have hq' : ‖(q.1 : Euc2) - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus := hq
      let q_att : attachingRegion := ⟨(⟨(punctureRadius S.toThickened.genus)⁻¹ • ((q.1 : Euc2) - punctureCenter S.toThickened.genus j),
        by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (punctureRadius_pos S.genus_pos), hq', inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne']⟩, q.2),
        by
          change (punctureRadius S.toThickened.genus)⁻¹ • ((q.1 : Euc2) - punctureCenter S.toThickened.genus j) ∈ Metric.sphere (0 : Euc2) 1
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (punctureRadius_pos S.genus_pos), hq', inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne']⟩
      have hseam := S.seam_glue j q_att
      have hpq : punctureSeamMap S.toThickened.genus S.genus_pos j q_att = q := by
        apply Prod.ext
        · apply Subtype.ext
          change punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus •
            ((punctureRadius S.toThickened.genus)⁻¹ • ((q.1 : Euc2) - punctureCenter S.toThickened.genus j)) = (q.1 : Euc2)
          rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne', one_smul, add_sub_cancel]
        · rfl
      rw [hpq, hqEq, hb_eq] at hseam
      let sp := S.seamParam j ⟨q_att.1.1.1, q_att.2⟩
      have htor_q : torusThickMap sp.1.1.1 sp.1.2.1 (q_att.1.2 : Euc2) ∈ modelPuncturedTorus4D :=
        ⟨(sp.1, q_att.1.2), ⟨le_of_eq sp.2.symm, trivial⟩, rfl⟩
      have heq_tor := S.injOn_torus j htor_p htor_q hseam.symm
      have hsp_eq := sp.2
      change ‖(sp.1.1 : Euc2) - torusBaseE0‖ ^ 2 + ‖(sp.1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 at hsp_eq
      have hinv_q := torusThickInv_leftInverse
        (mem_sphere_zero_iff_norm.mp sp.1.1.2)
        (mem_sphere_zero_iff_norm.mp sp.1.2.2)
        (mem_closedBall_zero_iff.mp q_att.1.2.2)
      have hdist_gt : (1 / 16 : ℝ) < ‖torusThickInvTheta (if side then torusBasisBMap p else torusBasisAMap p) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (if side then torusBasisBMap p else torusBasisAMap p) - torusBaseE0‖ ^ 2 := by
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hp_dom : handleToEuc4 p.1 ∈ extBasisDom :=
            extBasisDom_of_band (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num)
              (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num)
              (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_closedBall_zero_iff.mp p.1.2.2])
          rw [← extBasisModel4D_seam false p]
          obtain ⟨_, _, hφ, _, _⟩ := extBasisModel4D_torusInv false hp_dom
          rw [hφ, euc4ToEuc2Prod_handleToEuc4]
          have hcos : 0 < Real.cos ((p.1.2 : Euc2) 0 / 8) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2))).1, Real.two_le_pi],
              by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2))).2, Real.two_le_pi]⟩
          have h1 : 1 ≤ ‖rotAngle2D ((p.1.2 : Euc2) 0 / 8) torusAntiE0 - torusBaseE0‖ := by
            have h0 := PiLp.norm_apply_le (rotAngle2D ((p.1.2 : Euc2) 0 / 8) torusAntiE0 - torusBaseE0) 0
            rw [Real.norm_eq_abs] at h0
            have hc : (rotAngle2D ((p.1.2 : Euc2) 0 / 8) torusAntiE0 - torusBaseE0) 0 < -1 := by
              rw [PiLp.sub_apply, rotAngle2D_torusAntiE0]; change -Real.cos _ - 1 < -1; linarith
            exact (show 1 ≤ |(rotAngle2D ((p.1.2 : Euc2) 0 / 8) torusAntiE0 - torusBaseE0) 0| by
              rw [abs_of_neg (by linarith)]; linarith).trans h0
          nlinarith [sq_nonneg ‖torusThickInvTheta (extBasisModel4D false (handleToEuc4 p.1)) - torusBaseE0‖]
        · exact (torusBasisBMap_props p).2.2.2
      rw [heq_tor, hinv_q.1, hinv_q.2.1] at hdist_gt
      linarith
    · rcases mem_iUnion.mp hother with ⟨⟨l, hne⟩, hl⟩
      exact Set.disjoint_left.mp (S.torus_pw_disjoint hne) hl ⟨_, htor_p, hb_eq.symm⟩
  -- Step 3: Injectivity of `C.disc.extMap` on `W_C ⊇ K_seam`, plus compactness bound `r_dp < 1` on ALL double points of `C`:
  obtain ⟨Uin, hUin_open, hHandle_Uin, hCin_bij⟩ := C.exists_open_bij_nhds
  let K_seam : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKseam_cpt : IsCompact K_seam := by
    have hcl : IsClosed K_seam :=
      (isClosed_eq (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
    have hbd : Bornology.IsBounded K_seam :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4ToEuc2Prod]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).2, hz.1, hz.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hKseam_Uin : K_seam ⊆ Uin := fun z hz =>
    hHandle_Uin ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2⟩), mem_univ _, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  have hC_inj_seam : Set.InjOn C.disc.extMap K_seam := by
    intro z₁ hz₁ z₂ hz₂ hEq
    let p₁ : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z₁).1, mem_closedBall_zero_iff.mpr hz₁.1.le⟩,
      ⟨(euc4ToEuc2Prod z₁).2, mem_closedBall_zero_iff.mpr hz₁.2⟩), mem_sphere_zero_iff_norm.mpr hz₁.1⟩
    let p₂ : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z₂).1, mem_closedBall_zero_iff.mpr hz₂.1.le⟩,
      ⟨(euc4ToEuc2Prod z₂).2, mem_closedBall_zero_iff.mpr hz₂.2⟩), mem_sphere_zero_iff_norm.mpr hz₂.1⟩
    have hbEq : b_cap.map p₁ = b_cap.map p₂ := by
      rw [← C.disc.agrees_boundary p₁, ← C.disc.agrees_boundary p₂, ← C.disc.extMap_eq, ← C.disc.extMap_eq]
      simpa only [p₁, p₂, handleToEuc4, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod] using hEq
    have hpEq := b_cap.isEmbedding.injective hbEq
    have h1 := congrArg (fun p : attachingRegion => handleToEuc4 p.1) hpEq
    simpa only [p₁, p₂, handleToEuc4, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod] using h1
  obtain ⟨W_C, _, hWC_open, hKseam_WC, -, hC_inj_WC, -, -, -, -⟩ :=
    exists_open_diffeo_of_compact_injOn hUin_open hKseam_cpt hKseam_Uin
      C.disc.contMDiff_extMap.contMDiffOn hCin_bij hC_inj_seam
  obtain ⟨η_C, hηC_pos, hηC_sub⟩ := hKseam_cpt.exists_thickening_subset_open hWC_open hKseam_WC
  -- Compactness bound: ALL double points of `C.disc.core` lie strictly inside `{‖u‖ < r_dp}` for some `r_dp < 1`:
  obtain ⟨r_dp, hrdp_lt1, hrdp_bound⟩ : ∃ r_dp : ℝ, r_dp < 1 ∧
      ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
        ‖(x : Euc2)‖ < r_dp ∧ ‖(y : Euc2)‖ < r_dp := by
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ p : ClosedD2 × ClosedD2,
        p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2 ∧ 1 - 1 / ((n : ℝ) + 2) ≤ ‖(p.2 : Euc2)‖ := fun n => by
      have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      obtain ⟨x, y, hne, hEq, hge⟩ := hno (1 - 1 / ((n : ℝ) + 2)) hlt1
      by_cases hx : 1 - 1 / ((n : ℝ) + 2) ≤ ‖(x : Euc2)‖
      · exact ⟨(y, x), hne.symm, hEq.symm, hx⟩
      · exact ⟨(x, y), hne, hEq, hge (lt_of_not_ge hx)⟩
    choose seq hseq_ne hseq_eq hseq_norm using hex
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    obtain ⟨⟨x, y⟩, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (seq n))
    have hx_lim : Tendsto (fun k => (seq (φ k)).1) atTop (𝓝 x) :=
      (continuous_fst.tendsto _).comp hφ_lim
    have hy_lim : Tendsto (fun k => (seq (φ k)).2) atTop (𝓝 y) :=
      (continuous_snd.tendsto _).comp hφ_lim
    have hy_norm1 : ‖(y : Euc2)‖ = 1 := by
      apply le_antisymm (mem_closedBall_zero_iff.mp y.2)
      have hlim_lb : Tendsto (fun k : ℕ => 1 - 1 / ((φ k : ℝ) + 2)) atTop (𝓝 1) := by
        have h10 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => by
            simp [Function.comp]; ring_nf
        simpa using tendsto_const_nhds.sub (h10.comp hφ_mono.tendsto_atTop)
      exact le_of_tendsto_of_tendsto hlim_lb
        ((continuous_norm.comp continuous_subtype_val).continuousAt.tendsto.comp hy_lim)
        (Filter.Eventually.of_forall fun k => hseq_norm (φ k))
    have hcore_cont : Continuous C.disc.core :=
      C.disc.framing.continuous.comp (continuous_id.prodMk continuous_const)
    have hxy_core : C.disc.core x = C.disc.core y :=
      tendsto_nhds_unique (hcore_cont.continuousAt.tendsto.comp hx_lim)
        ((hcore_cont.continuousAt.tendsto.comp hy_lim).congr fun k => (hseq_eq (φ k)).symm)
    have hy_bdy : C.disc.core y ∈ Set.range b_cap.map := by
      let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy_norm1⟩
      exact ⟨py, (C.disc.agrees_boundary py).symm⟩
    have hx_norm1 : ‖(x : Euc2)‖ = 1 := by
      apply le_antisymm (mem_closedBall_zero_iff.mp x.2)
      by_contra hlt; push Not at hlt
      have hx_open : C.disc.core x ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hlt, rfl⟩
      rw [hxy_core] at hx_open
      exact Set.disjoint_left.mp C.open_disj_bdy hx_open hy_bdy
    have hxy_eq : x = y := by
      let px : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx_norm1⟩
      let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy_norm1⟩
      have hbEq : b_cap.map px = b_cap.map py := by
        rw [← C.disc.agrees_boundary px, ← C.disc.agrees_boundary py]; exact hxy_core
      have hpEq := b_cap.isEmbedding.injective hbEq
      exact congrArg (fun p : attachingRegion => p.1.1) hpEq
    let zy : Euc4 := handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hzy_WC : zy ∈ W_C := hKseam_WC ⟨by simp [zy, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hy_norm1],
      by simp [zy, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
    have hlift_cont : Continuous (fun u : ClosedD2 => handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
      isEmbedding_handleToEuc4.continuous.comp (continuous_id.prodMk continuous_const)
    have hx_ev : ∀ᶠ k in atTop, handleToEuc4 ((seq (φ k)).1, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ W_C :=
      (hlift_cont.continuousAt.tendsto.comp (hxy_eq ▸ hx_lim)).eventually (hWC_open.mem_nhds hzy_WC)
    have hy_ev : ∀ᶠ k in atTop, handleToEuc4 ((seq (φ k)).2, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ W_C :=
      (hlift_cont.continuousAt.tendsto.comp hy_lim).eventually (hWC_open.mem_nhds hzy_WC)
    obtain ⟨k, hxk, hyk⟩ := (hx_ev.and hy_ev).exists
    have hExt_eq : C.disc.extMap (handleToEuc4 ((seq (φ k)).1, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        C.disc.extMap (handleToEuc4 ((seq (φ k)).2, ⟨0, mem_closedBall_self zero_le_one⟩)) := by
      rw [C.disc.extMap_eq, C.disc.extMap_eq]; exact hseq_eq (φ k)
    have hHand_eq := hC_inj_WC hxk hyk hExt_eq
    have hPair_eq := isEmbedding_handleToEuc4.injective hHand_eq
    exact hseq_ne (φ k) (congrArg Prod.fst hPair_eq)
  -- Choose `r_in ∈ [max (3/4) r_dp, 1)` so `{r_in ≤ ‖u‖ ≤ 1, ‖w‖ ≤ 1} ⊆ W_C` and ALL double points of `C` have `‖u‖ < r_in`:
  let r_in : ℝ := max (max (3 / 4) (1 - η_C / 2)) r_dp
  have hrin_ge : 3 / 4 ≤ r_in := (le_max_left _ _).trans (le_max_left _ _)
  have hrin_ge_η : 1 - η_C / 2 ≤ r_in := (le_max_right _ _).trans (le_max_left _ _)
  have hrin_ge_dp : r_dp ≤ r_in := le_max_right _ _
  have hrin_lt : r_in < 1 := max_lt (max_lt (by norm_num) (by linarith)) hrdp_lt1
  let K_in : Set Euc4 := {z : Euc4 | r_in ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKin_WC : K_in ⊆ W_C := fun z hz => by
    apply hηC_sub
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    let w : Euc4 := euc2ProdToEuc4 (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    refine Metric.mem_thickening_iff.mpr ⟨w, ⟨?_, ?_⟩, ?_⟩
    · simp [w, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, inv_mul_cancel₀ hu_pos.ne']
    · simp [w, euc4ToEuc2Prod_euc2ProdToEuc4, hz.2.2]
    · rw [dist_eq_norm]
      have hdiff : z - w = euc2ProdToEuc4 ((‖(euc4ToEuc2Prod z).1‖ - 1) • (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1), 0) := by
        conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
        change euc2ProdToEuc4CLM _ - euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _
        rw [← map_sub]; congr 1; apply Prod.ext
        · ext i; simp only [Prod.fst_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hu_pos.ne']
        · simp
      rw [hdiff]
      have hsq : ‖euc2ProdToEuc4 ((‖(euc4ToEuc2Prod z).1‖ - 1) • (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1), 0)‖ ^ 2 =
          (1 - ‖(euc4ToEuc2Prod z).1‖) ^ 2 := by
        let dx : Euc2 := (‖(euc4ToEuc2Prod z).1‖ - 1) • (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
        have h1 : ‖dx‖ = 1 - ‖(euc4ToEuc2Prod z).1‖ := by
          dsimp only [dx]
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos,
            inv_mul_cancel₀ hu_pos.ne', mul_one, abs_of_nonpos (by linarith [hz.2.1])]; ring
        have h2 : ‖euc2ProdToEuc4 (dx, 0)‖ ^ 2 = ‖dx‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc2ProdToEuc4]
        rw [h2, h1]
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((‖(euc4ToEuc2Prod z).1‖ - 1) • (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1), 0)),
        hz.1, hz.2.1]
  have hKin_cpt : IsCompact K_in := by
    have hcl : IsClosed K_in :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    have hbd : Bornology.IsBounded K_in :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4ToEuc2Prod]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  -- Step 4: Shrunk open seam room `V_seam' := (V_seam ∩ S_otherᶜ) ∩ C_coreᶜ`:
  let r_core : ℝ := (1 + r_in) / 2
  have hrcore_lt : r_core < 1 := by dsimp [r_core]; linarith
  have hrcore_gt : r_in < r_core := by dsimp [r_core]; linarith
  let C_core : Set M := C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_core}
  have hCcore_closed : IsClosed C_core := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
      continuous_const).isCompact.image C.disc.framing.continuous).isClosed
  have hbcap_disj_Ccore : Disjoint (Set.range b_cap.map) C_core := by
    rw [Set.disjoint_left]
    rintro y hyb ⟨p, hp, rfl⟩
    exact Set.disjoint_left.mp C.open_disj_bdy ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_lt hp hrcore_lt), rfl⟩ hyb
  let V_seam' : Set M := (V_seam ∩ S_otherᶜ) ∩ C_coreᶜ
  have hVseam'_open : IsOpen V_seam' :=
    (hVseam_open.inter hSother_closed.isOpen_compl).inter hCcore_closed.isOpen_compl
  have hbcap_sub_Vseam' : Set.range b_cap.map ⊆ V_seam' := fun y hy =>
    ⟨⟨hVseam_bdy hy, Set.disjoint_left.mp hbcap_disj_Sother hy⟩, Set.disjoint_left.mp hbcap_disj_Ccore hy⟩
  -- Step 5: Invoke `exists_extCollar_blend_4d` with `F_out = S.torusMap j ∘ extBasisModel4D side`:
  let Uout : Set Euc4 := extBasisDom ∩ extBasisModel4D side ⁻¹' W_tor
  have hUout_open : IsOpen Uout :=
    (contDiffOn_extBasisModel4D side).continuousOn.isOpen_inter_preimage isOpen_extBasisDom hWtor_open
  let F_out : Euc4 → M := S.torusMap j ∘ extBasisModel4D side
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 4 : ℝ) ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ Uout := fun z ⟨h1, h2, h3⟩ =>
    ⟨extBasisDom_of_band (by linarith) (by linarith) h3,
      htor_Wtor (extBasisModel4D_mem_torus side h1 (by linarith) h3)⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out Uout :=
    ((S.contMDiffOn_torusMap j).mono hWtor_dom).comp
      ((contDiffOn_extBasisModel4D side).contMDiffOn.mono Set.inter_subset_left) (fun _ hz => hz.2)
  have hFout_bij : ∀ z ∈ Uout, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (S.torusMap j (extBasisModel4D side z)) ∘ S.torusMap j)
        (extBasisModel4D side z) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds (hWtor_dom hz.2)))
    have hcd2 : ContDiffAt ℝ ∞ (extBasisModel4D side) z :=
      (contDiffOn_extBasisModel4D side).contDiffAt (isOpen_extBasisDom.mem_nhds hz.1)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.torusMap j (extBasisModel4D side z)) ∘ S.torusMap j) ∘
      extBasisModel4D side) z)
    rw [fderiv_comp z (hcd1.differentiableAt (by simp)) (hcd2.differentiableAt (by simp))]
    exact (S.bij_fderiv_torusMap j _ (hWtor_dom hz.2)).comp (extBasisModel4D_bijective_fderiv side hz.1)
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 4 : ℝ) ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq =>
    extBasisModel4D_injOn side (hOut_sub hz₁).1 (hOut_sub hz₂).1
      (htor_injW (hOut_sub hz₁).2 (hOut_sub hz₂).2 hEq)
  have hKin_sub_Uin : K_in ⊆ Uin := fun z hz =>
    hHandle_Uin ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.2.1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩), mem_univ _, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      C.disc.extMap z = F_out z := fun z h1 h2 => by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hz_eq : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hz_eq, C.disc.extMap_eq, C.disc.agrees_boundary p, hbcap_eq p]
    change S.torusMap j (if side then torusBasisBMap p else torusBasisAMap p) =
      S.torusMap j (extBasisModel4D side (handleToEuc4 p.1))
    rw [extBasisModel4D_seam side p]
  have hDisj : Disjoint
      (C.disc.extMap '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 4 : ℝ) ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, ⟨hz₁K, hz₁lt⟩, rfl⟩ ⟨z₂, hz₂, hEq⟩
    let p₁ : StandardHandle :=
      (⟨(euc4ToEuc2Prod z₁).1, mem_closedBall_zero_iff.mpr hz₁K.2.1⟩,
        ⟨(euc4ToEuc2Prod z₁).2, mem_closedBall_zero_iff.mpr hz₁K.2.2⟩)
    have hmem_open : C.disc.extMap z₁ ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
      refine ⟨p₁, mem_ball_zero_iff.mpr hz₁lt, ?_⟩
      rw [← C.disc.extMap_eq p₁]; exact congrArg C.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod z₁)
    have hmem_thick : F_out z₂ ∈ S.toThickened.thickening := by
      rw [S.thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨j, extBasisModel4D side z₂,
        extBasisModel4D_mem_torus side hz₂.1 (by linarith [hz₂.2.1]) hz₂.2.2, rfl⟩)
    rw [hEq] at hmem_thick
    exact Set.disjoint_left.mp hC_disj hmem_open hmem_thick
  have hSeam_in_V : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_seam' := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hz_eq : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have hEq : F_out z = b_cap.map p := by
      rw [← hAgree z h1 h2, ← hz_eq, C.disc.extMap_eq, C.disc.agrees_boundary p]
    rw [hEq]; exact hbcap_sub_Vseam' ⟨p, rfl⟩
  obtain ⟨δ, Λ, W, F_std, hδ_pos, hδ_le8, hδ_le_rin, hΛ_pos, hΛ_le2,
    hW_open, hUin_W, hKin_W, hFstd_cd, hFstd_bij, hFstd_in, hFstd_out, hFstd_V, hFstd_lt1, hFstd_inj⟩ :=
    exists_extCollar_blend_4d (by linarith) hrin_lt (by norm_num) (by norm_num) zero_lt_one le_rfl
      hUout_open hUin_open hVseam'_open hKin_cpt hKin_sub_Uin (fun _ hz => hz.2.1) (fun _ hz => hz.2.2)
      Subset.rfl hOut_sub hFout_cd hFout_bij hFout_inj
      C.disc.contMDiff_extMap.contMDiffOn hCin_bij (hC_inj_WC.mono hKin_WC) hAgree hDisj hSeam_in_V
  -- Step 6: `W` covers `handleToEuc4 '' StandardHandle`, so extend globally via `extend_contMDiffOn_standardHandle_to_euc4`!
  have hrcore_lt_δ : r_core < 1 - δ := by dsimp [r_core]; linarith
  have hHandle_W : handleToEuc4 '' Set.univ ⊆ W := by
    rintro _ ⟨p, -, rfl⟩
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ
    · exact hUin_W (handleToEuc4 p) (hHandle_Uin ⟨p, mem_univ _, rfl⟩)
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle)
    · push Not at hle
      exact hKin_W ⟨by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith,
        by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2,
        by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
  obtain ⟨E_glob, hE_md, hE_ev, hE_eq_handle⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hW_open hHandle_W hFstd_cd
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := fun p => by
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F_std (handleToEuc4 p)) ∘ F_std) := by
      filter_upwards [hE_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
      simp only [Function.comp_def, hw, hE_eq_handle p]
    rw [hev.fderiv_eq]
    exact hFstd_bij (handleToEuc4 p) (hHandle_W ⟨p, mem_univ _, rfl⟩)
  have hE_loc_inj : ∀ p : StandardHandle,
      ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => E_glob (handleToEuc4 q)) U := fun p => by
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (E_glob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ E_glob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hE_md.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ E_glob) z₀)
      (LinearMap.ker_eq_bot.mpr (hE_bij p).1) (LinearMap.range_eq_top.mpr (hE_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ E_glob) (L : Euc4 →L[ℝ] Euc4) z₀ :=
      hcd.hasStrictFDerivAt (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ E_glob)
    refine ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  have hOpen_sub : (fun p : StandardHandle => E_glob (handleToEuc4 p)) '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
        (V_seam \ S.toThickened.thickening) := by
    rintro _ ⟨p, hp_open, rfl⟩
    dsimp only
    rw [hE_eq_handle p]
    have hp_lt1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp_open
    have hp_v : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ
    · left
      refine ⟨p, hp_open, ?_⟩
      rw [hFstd_in (handleToEuc4 p) (hHandle_W ⟨p, mem_univ _, rfl⟩)
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle), C.disc.extMap_eq]
    · push Not at hle
      right
      have hV' : F_std (handleToEuc4 p) ∈ V_seam' :=
        hFstd_V (handleToEuc4 p)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle.le)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp_lt1.le)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp_v)
      obtain ⟨q, hqU, hq_lt1, hqEq⟩ :=
        hFstd_lt1 (handleToEuc4 p)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle.le)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp_lt1)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp_v)
      refine ⟨hV'.1.1, fun hthick => ?_⟩
      rw [S.thickening_eq] at hthick
      rcases hthick with hbase | htorU
      · exact hV'.1.2 (Or.inl hbase)
      · rcases mem_iUnion.mp htorU with ⟨l, hl⟩
        by_cases hlj : l = j
        · subst hlj
          rcases hl with ⟨y, hy_tor, hyEq⟩
          rw [hqEq] at hyEq
          have heq_y : y = extBasisModel4D side q := htor_injW (htor_Wtor hy_tor) hqU.2 hyEq
          exact extBasisModel4D_not_mem_torus side hqU.1 hq_lt1 (heq_y ▸ hy_tor)
        · exact hV'.1.2 (Or.inr (mem_iUnion.mpr ⟨⟨l, hlj⟩, hl⟩))
  have hbcap_sub_thick : Set.range b_cap.map ⊆ S.toThickened.thickening := by
    rintro _ ⟨p, rfl⟩
    rw [S.thickening_eq]
    refine Or.inr (mem_iUnion.mpr ⟨j, ?_⟩)
    have hmem : b_cap.map p ∈ S.torusMap j '' modelPuncturedTorus4D \ S.toThickened.intSet := by
      dsimp only [b_cap] at *; cases side
      · exact S.basisA_subset_bdry j ⟨p, rfl⟩
      · exact S.basisB_subset_bdry j ⟨p, rfl⟩
    exact hmem.1
  let disc_std : CInfFramedDisc b_cap :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p),
        hE_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change E_glob (handleToEuc4 p.1) = b_cap.map p
        have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        have h2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
        rw [hE_eq_handle p.1, hFstd_out (handleToEuc4 p.1)
          (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h1]; linarith)
          (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h1])
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h2),
          show collarLinMap Λ (handleToEuc4 p.1) = handleToEuc4 p.1 by
            simp [collarLinMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h1]]
        change S.torusMap j (extBasisModel4D side (handleToEuc4 p.1)) = b_cap.map p
        rw [extBasisModel4D_seam side p, hbcap_eq p]
      disjoint_K := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, rfl⟩ hyK
        change E_glob (handleToEuc4 p) ∈ K at hyK
        rw [hE_eq_handle p] at hyK
        by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ
        · rw [hFstd_in (handleToEuc4 p) (hHandle_W ⟨p, mem_univ _, rfl⟩)
            (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle), C.disc.extMap_eq] at hyK
          exact Set.disjoint_left.mp C.disc.disjoint_K ⟨p, rfl⟩ hyK
        · push Not at hle
          have hV' := hFstd_V (handleToEuc4 p)
            (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle.le)
            (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
            (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
          exact Set.disjoint_left.mp hVseam_K hV'.1.1 hyK
      locally_injective := hE_loc_inj
      extMap := E_glob
      contMDiff_extMap := hE_md
      extMap_eq := fun _ => rfl }
  let C_std : SmoothCap4D b_cap :=
    { disc := disc_std
      bij_fderiv := hE_bij
      open_disj_bdy := by
        rw [Set.disjoint_left]
        intro y hy_open hy_bdy
        rcases hOpen_sub hy_open with hC_open | ⟨_, hnot_thick⟩
        · exact Set.disjoint_left.mp C.open_disj_bdy hC_open hy_bdy
        · exact hnot_thick (hbcap_sub_thick hy_bdy) }
  have hDP_lt : ∀ x y : ClosedD2, x ≠ y → C_std.disc.core x = C_std.disc.core y →
      ‖(x : Euc2)‖ < 1 - δ ∧ ‖(y : Euc2)‖ < 1 - δ := by
    have haux : ∀ x y : ClosedD2, x ≠ y → C_std.disc.core x = C_std.disc.core y →
        ‖(x : Euc2)‖ < 1 - δ := by
      intro x y hne hEq
      by_contra hge; push Not at hge
      let px : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      let py : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hEq' : F_std (handleToEuc4 px) = F_std (handleToEuc4 py) := by
        simpa [C_std, disc_std, FramedImmersedDisc.core, hE_eq_handle] using hEq
      have hpx_Kin : handleToEuc4 px ∈ K_in :=
        ⟨by simp [px, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith,
          by simpa [px, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp x.2,
          by simp [px, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
      by_cases hy_core : ‖(y : Euc2)‖ ≤ r_core
      · have hmem_core : F_std (handleToEuc4 py) ∈ C_core := by
          rw [hFstd_in (handleToEuc4 py) (hHandle_W ⟨py, mem_univ _, rfl⟩)
            (by simp [py, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith), C.disc.extMap_eq]
          exact ⟨py, hy_core, rfl⟩
        have hmem_V' : F_std (handleToEuc4 px) ∈ V_seam' :=
          hFstd_V (handleToEuc4 px)
            (by simpa [px, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hge)
            (by simpa [px, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp x.2)
            (by simp [px, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4])
        exact hmem_V'.2 (hEq' ▸ hmem_core)
      · push Not at hy_core
        have hpy_Kin : handleToEuc4 py ∈ K_in :=
          ⟨by simp [py, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith,
            by simpa [py, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp y.2,
            by simp [py, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
        have hHand_eq := hFstd_inj hpx_Kin hpy_Kin hEq'
        exact hne (congrArg Prod.fst (isEmbedding_handleToEuc4.injective hHand_eq))
    exact fun x y hne hEq => ⟨haux x y hne hEq, haux y x hne.symm hEq.symm⟩
  refine ⟨C_std, δ, Λ, hδ_pos, hδ_le8, hΛ_pos, hΛ_le2, ?_, ?_, ?_, hOpen_sub, ?_, ?_, hDP_lt⟩
  · intro p hp
    change E_glob (handleToEuc4 p) = C.disc.framing p
    rw [hE_eq_handle p, hFstd_in (handleToEuc4 p) (hHandle_W ⟨p, mem_univ _, rfl⟩)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp), C.disc.extMap_eq]
  · intro z hz1 hz2
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩)
    have hpz : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have hO : IsOpen (W ∩ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 - δ}) :=
      hW_open.inter (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)
    have hzO : z ∈ W ∩ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 - δ} :=
      ⟨hHandle_W ⟨p, mem_univ _, hpz⟩, hz1⟩
    filter_upwards [hE_ev z ⟨p, mem_univ _, hpz⟩, hO.mem_nhds hzO] with w hwE hwO
    change E_glob w = C.disc.extMap w
    rw [hwE, hFstd_in w hwO.1 hwO.2.le]
  · intro p hp
    change E_glob (handleToEuc4 p) = S.torusMap j (extBasisModel4D side (collarLinMap Λ (handleToEuc4 p)))
    rw [hE_eq_handle p, hFstd_out (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)]
    rfl
  · rintro _ ⟨p, rfl⟩
    change E_glob (handleToEuc4 p) ∈ Set.range C.disc.framing ∪ V_seam
    rw [hE_eq_handle p]
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ
    · left
      refine ⟨p, ?_⟩
      rw [hFstd_in (handleToEuc4 p) (hHandle_W ⟨p, mem_univ _, rfl⟩)
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle), C.disc.extMap_eq]
    · push Not at hle
      right
      exact (hFstd_V (handleToEuc4 p)
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle.le)
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)).1.1
  · intro x y hne
    constructor
    · intro hEq
      obtain ⟨hx, hy⟩ := hDP_lt x y hne hEq
      have hcx : C_std.disc.core x = C.disc.core x := by
        change E_glob (handleToEuc4 (x, _)) = C.disc.framing (x, _)
        rw [hE_eq_handle, hFstd_in _ (hHandle_W ⟨_, mem_univ _, rfl⟩)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hx.le), C.disc.extMap_eq]
      have hcy : C_std.disc.core y = C.disc.core y := by
        change E_glob (handleToEuc4 (y, _)) = C.disc.framing (y, _)
        rw [hE_eq_handle, hFstd_in _ (hHandle_W ⟨_, mem_univ _, rfl⟩)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hy.le), C.disc.extMap_eq]
      rw [← hcx, ← hcy]; exact hEq
    · intro hEq
      obtain ⟨hx, hy⟩ := hrdp_bound x y hne hEq
      have hx' : ‖(x : Euc2)‖ ≤ 1 - δ := by linarith
      have hy' : ‖(y : Euc2)‖ ≤ 1 - δ := by linarith
      have hcx : C_std.disc.core x = C.disc.core x := by
        change E_glob (handleToEuc4 (x, _)) = C.disc.framing (x, _)
        rw [hE_eq_handle, hFstd_in _ (hHandle_W ⟨_, mem_univ _, rfl⟩)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hx'), C.disc.extMap_eq]
      have hcy : C_std.disc.core y = C.disc.core y := by
        change E_glob (handleToEuc4 (y, _)) = C.disc.framing (y, _)
        rw [hE_eq_handle, hFstd_in _ (hHandle_W ⟨_, mem_univ _, rfl⟩)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hy'), C.disc.extMap_eq]
      rw [hcx, hcy]; exact hEq

/-- Preservation of `discSelfInterSignSum`, double-point transversality, and local transverse signs
under any collar modification agreeing on `{‖u‖ < 1 - δ, ‖w‖ ≤ 1}` that preserves all double points
strictly inside `{‖u‖ < 1 - δ}`. -/
theorem discSelfInterSignSum_eq_of_collarAgree
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (C C_std : SmoothCap4D b) {δ : ℝ}
    (hev : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 - δ → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      C_std.disc.extMap =ᶠ[𝓝 z] C.disc.extMap)
    (hdp_iff : ∀ x y : ClosedD2, x ≠ y → (C_std.disc.core x = C_std.disc.core y ↔ C.disc.core x = C.disc.core y))
    (hdp_lt : ∀ x y : ClosedD2, x ≠ y → C_std.disc.core x = C_std.disc.core y →
      ‖(x : Euc2)‖ < 1 - δ ∧ ‖(y : Euc2)‖ < 1 - δ) :
    discSelfInterSignSum orient C_std.disc = discSelfInterSignSum orient C.disc := by
  classical
  let core₁ : Euc2 → M := fun x => C_std.disc.extMap (euc2ProdToEuc4 (x, 0))
  let core₂ : Euc2 → M := fun x => C.disc.extMap (euc2ProdToEuc4 (x, 0))
  have hDP_eq : orderedDPSet4D core₁ = orderedDPSet4D core₂ := by
    ext ⟨u, v⟩
    simp only [orderedDPSet4D, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hu, hv, huv, hEq⟩
    · refine ⟨hu, hv, huv, ?_⟩
      have h1 : C_std.disc.core ⟨u, hu⟩ = C_std.disc.core ⟨v, hv⟩ := by
        simpa [FramedImmersedDisc.core, ← C_std.disc.extMap_eq, handleToEuc4] using hEq
      have h2 := (hdp_iff ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h))).mp h1
      simpa [FramedImmersedDisc.core, ← C.disc.extMap_eq, handleToEuc4] using h2
    · refine ⟨hu, hv, huv, ?_⟩
      have h1 : C.disc.core ⟨u, hu⟩ = C.disc.core ⟨v, hv⟩ := by
        simpa [FramedImmersedDisc.core, ← C.disc.extMap_eq, handleToEuc4] using hEq
      have h2 := (hdp_iff ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h))).mpr h1
      simpa [FramedImmersedDisc.core, ← C_std.disc.extMap_eq, handleToEuc4] using h2
  have hcore_ev : ∀ u : Euc2, ‖u‖ < 1 - δ → core₁ =ᶠ[𝓝 u] core₂ := fun u hu => by
    have hcont : Continuous (fun x : Euc2 => euc2ProdToEuc4 (x, (0 : Euc2))) :=
      euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)
    have hmem : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (u, (0 : Euc2))), C_std.disc.extMap z = C.disc.extMap z :=
      hev (euc2ProdToEuc4 (u, 0)) (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu)
        (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])
    exact (hcont.continuousAt.tendsto.eventually hmem)
  dsimp only [discSelfInterSignSum, selfInterSignSum4D]
  change (if h : (orderedDPSet4D core₁).Finite then
      (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient core₁ core₁ p.1 p.2) / 2 else 0) =
    (if h : (orderedDPSet4D core₂).Finite then
      (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient core₂ core₂ p.1 p.2) / 2 else 0)
  by_cases hfin : (orderedDPSet4D core₁).Finite
  · have hfin₂ : (orderedDPSet4D core₂).Finite := hDP_eq ▸ hfin
    simp only [hfin, hfin₂, ↓reduceDIte]
    congr 1
    have hset : hfin.toFinset = hfin₂.toFinset := by
      ext p; simp [hDP_eq]
    rw [hset]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp₁ : p ∈ orderedDPSet4D core₁ := hDP_eq.symm ▸ (hfin₂.mem_toFinset.mp hp)
    have hcore_eq : C_std.disc.core ⟨p.1, hp₁.1⟩ = C_std.disc.core ⟨p.2, hp₁.2.1⟩ := by
      simpa [FramedImmersedDisc.core, ← C_std.disc.extMap_eq, handleToEuc4] using hp₁.2.2.2
    obtain ⟨h1, h2⟩ := hdp_lt ⟨p.1, hp₁.1⟩ ⟨p.2, hp₁.2.1⟩ (fun h => hp₁.2.2.1 (congrArg Subtype.val h)) hcore_eq
    exact manifoldTransverseSign4D_congr_nhds orient (hcore_ev p.1 h1) (hcore_ev p.2 h2)
  · have hfin₂ : ¬ (orderedDPSet4D core₂).Finite := fun h => hfin (hDP_eq.symm ▸ h)
    simp only [hfin, hfin₂, ↓reduceDIte]

/-- Specialized `basisA` exterior-collar standardization wrapper (`side = false`). -/
theorem exists_capA_standardized_extCollar
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_S : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    (C : SmoothCap4D (S.toThickened.basisA j))
    (hC_disj : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (V_seam : Set M) (hVseam_open : IsOpen V_seam) (hVseam_K : Disjoint V_seam K)
    (hVseam_bdy : Set.range (S.toThickened.basisA j).map ⊆ V_seam) :
    ∃ (C_std : SmoothCap4D (S.toThickened.basisA j)) (δ Λ : ℝ),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 - δ → C_std.disc.framing p = C.disc.framing p) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 - δ → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        C_std.disc.extMap =ᶠ[𝓝 z] C.disc.extMap) ∧
      (∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
        C_std.disc.framing p = S.torusMap j (extBasisModel4D false (collarLinMap Λ (handleToEuc4 p)))) ∧
      C_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (V_seam \ S.toThickened.thickening) ∧
      Set.range C_std.disc.framing ⊆ Set.range C.disc.framing ∪ V_seam ∧
      (∀ x y : ClosedD2, x ≠ y → (C_std.disc.core x = C_std.disc.core y ↔ C.disc.core x = C.disc.core y)) ∧
      (∀ x y : ClosedD2, x ≠ y → C_std.disc.core x = C_std.disc.core y →
        ‖(x : Euc2)‖ < 1 - δ ∧ ‖(y : Euc2)‖ < 1 - δ) :=
  exists_cap_standardized_extCollar S j false C hC_disj V_seam hVseam_open hVseam_K hVseam_bdy

/-- Specialized `basisB` exterior-collar standardization wrapper (`side = true`). -/
theorem exists_capB_standardized_extCollar
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_S : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    (C : SmoothCap4D (S.toThickened.basisB j))
    (hC_disj : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (V_seam : Set M) (hVseam_open : IsOpen V_seam) (hVseam_K : Disjoint V_seam K)
    (hVseam_bdy : Set.range (S.toThickened.basisB j).map ⊆ V_seam) :
    ∃ (C_std : SmoothCap4D (S.toThickened.basisB j)) (δ Λ : ℝ),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 - δ → C_std.disc.framing p = C.disc.framing p) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 - δ → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        C_std.disc.extMap =ᶠ[𝓝 z] C.disc.extMap) ∧
      (∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
        C_std.disc.framing p = S.torusMap j (extBasisModel4D true (collarLinMap Λ (handleToEuc4 p)))) ∧
      C_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (V_seam \ S.toThickened.thickening) ∧
      Set.range C_std.disc.framing ⊆ Set.range C.disc.framing ∪ V_seam ∧
      (∀ x y : ClosedD2, x ≠ y → (C_std.disc.core x = C_std.disc.core y ↔ C.disc.core x = C.disc.core y)) ∧
      (∀ x y : ClosedD2, x ≠ y → C_std.disc.core x = C_std.disc.core y →
        ‖(x : Euc2)‖ < 1 - δ ∧ ‖(y : Euc2)‖ < 1 - δ) :=
  exists_cap_standardized_extCollar S j true C hC_disj V_seam hVseam_open hVseam_K hVseam_bdy

end CapStandardization

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.extBasisModel4D_collarLin_polar
#print axioms Poincare4DModern.Core.exists_extCollar_blend_4d
#print axioms Poincare4DModern.Core.exists_cap_standardized_extCollar
#print axioms Poincare4DModern.Core.discSelfInterSignSum_eq_of_collarAgree
#print axioms Poincare4DModern.Core.exists_capA_standardized_extCollar
#print axioms Poincare4DModern.Core.exists_capB_standardized_extCollar
