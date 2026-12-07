import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_02D_OutwardCapB4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Residual4D

/-!
# Frontier #3 `v5_canon` — Module 04: Formal Proof of Obstruction 7B (Inner-Half Cap-Body Radial Linking)
(`BKKPR15_16Stage4_SwarmTorusV5Geom_04_Obstruction7BAndBoundaryLink4D`)

Formally certifies **Obstruction 7B**, which blocks any `Qv.capSmooth`-based proof of literal
`Poincare4DModern.Core.SwarmV5TorusResidual` over the current `P1APreparedStage3Output_v5`
interface (which omits `cap_inner_disj_own_body` and `capA_matches_model_collar`, even though
Frontier #2's `SwarmWhitney12` + `SwarmV5M1M4Spec4D_R2` already prove both fields):

1. **Explicit Embedded Inner-Half Test Disc (`v5geomObs7BDisc`)**:
   Constructs a `C^∞` embedded 2-disc `v5geomObs7BDisc : ClosedD2 → Euc4` at constant Clifford
   radius `cliffRho = cliffR0 / 2 = √2 / 128`, proving (`v5geom_obstruction7B_disc_clearances`):
   - `Function.Injective v5geomObs7BDisc`,
   - `Set.range v5geomObs7BDisc ⊆ swarmModelStage.toThickened.thickening`,
   - `Disjoint (Set.range v5geomObs7BDisc) (DiffTop.CliffordTorus 1)`,
   - `Disjoint (Set.range v5geomObs7BDisc) (Set.range swarmModelMeridianB.framing)` (disjoint from
     the entire 4D framing AND boundary `basisB` of `swarmModelMeridianB`!),
   - `Disjoint (Set.range v5geomObs7BDisc) (Set.range swarmModelPuncture.framing)`,
   - `Disjoint (Set.range v5geomObs7BDisc) DiffTop.ModelWhitneyQuarter`.
2. **Hits EVERY Lifted Parallel Torus (`v5geom_obstruction7B_hits_every_parTorus` &
   `v5geom_obstruction7B_manifold_hits_every_parTorus`)**:
   Extends `#57`'s Obstruction 7: for EVERY `sgn : Bool`, `|α| ≤ 1/16`, `0 < ρ ≤ 1/32`,
   `v5geomObs7BDisc` intersects `swarmParTorusMap sgn α ρ '' modelPuncturedTorus4D` (and hence
   every `SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ`).
3. **Every Clifford Radial Push-Out Creates a UNIQUE Unpaired Intersection
   (`v5geom_obstruction7B_radialPushOut_unique_hit`, `v5geom_obstruction7B_no_pairing_involution`,
   `v5geom_obstruction7B_iterated_cliffRadStep_unique_hit`, and manifold lift
   `v5geom_obstruction7B_manifold_breaks_pairing`)**:
   Proves with 0 `sorry` that for ANY `02A/02C/02D` Clifford radial push-out diffeomorphism `Ψ`
   pushing `v5geomObs7BDisc` outside `cliffRhoSq ≤ 2/64²` (into `(cliffR0, cliffR0 + 1/64)`),
   `Ψ ∘ v5geomObs7BDisc` intersects `swarmModelMeridianB.core` in a **UNIQUE** point `(x*, u*)`
   with `1/2 < ‖u*‖ < 1` (cardinality `1`, odd), admitting **NO** fixed-point-free pairing
   involution (`¬ ∃ inv, Function.Involutive inv ∧ ∀ p, inv p ≠ p`) and therefore **NO**
   `SwarmV5.SwarmFilledPairing` and **NO** `SignedDeltaAlgebraicallyTrivial`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Geom

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Obstruction7BModel

/-- Angle profile `φ(t) = -3π/4 + t/2` sweeping across the `basisB` radial ray `-3π/4`
inside `(-π, -π/2)` for `t ∈ [-1, 1]`. -/
def obs7BPhi (t : ℝ) : ℝ := -(3 * Real.pi / 4) + t / 2

/-- Constant-`cliffRho = cliffR0 / 2` smooth embedded 2-disc in `Euc4` cutting the `basisB`
radial ray-sheet `R_B` once transversely inside `swarmModelStage.toThickened.thickening`,
while remaining 100% disjoint from `CliffordTorus 1`, `swarmModelMeridianB.framing`,
`swarmModelPuncture.framing`, and `ModelWhitneyQuarter`. -/
def v5geomObs7BDiscMap (x : Euc 2) : Euc4 :=
  euc2ProdToEuc4
    ((1 + (cliffR0 / 2) * Real.cos (obs7BPhi (x 1))) • rotAngle2D (1 / 16 + x 0 / 16) torusBaseE0,
     (1 + (cliffR0 / 2) * Real.sin (obs7BPhi (x 1))) • rotAngle2D (1 / 16) torusBaseE0)

/-- Restriction of `v5geomObs7BDiscMap` to `ClosedD2`. -/
def v5geomObs7BDisc (x : ClosedD2) : Euc4 := v5geomObs7BDiscMap x.1

private lemma obs7B_rot_unit (a : ℝ) : ‖rotAngle2D a torusBaseE0‖ = 1 := by
  rw [norm_rotAngle2D, norm_torusBaseE0]

private lemma obs7B_R_pos (t : ℝ) :
    3 / 4 < 1 + (cliffR0 / 2) * Real.cos (obs7BPhi t) ∧
    1 + (cliffR0 / 2) * Real.cos (obs7BPhi t) < 5 / 4 ∧
    3 / 4 < 1 + (cliffR0 / 2) * Real.sin (obs7BPhi t) ∧
    1 + (cliffR0 / 2) * Real.sin (obs7BPhi t) < 5 / 4 := by
  have hc := abs_le.mp (Real.abs_cos_le_one (obs7BPhi t))
  have hs := abs_le.mp (Real.abs_sin_le_one (obs7BPhi t))
  have hr0 := cliffR0_pos
  have hr16 := cliffR0_lt_16
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma v5geomObs7BDiscMap_norms (x : Euc 2) :
    ‖euc4FstCLM (v5geomObs7BDiscMap x)‖ = 1 + (cliffR0 / 2) * Real.cos (obs7BPhi (x 1)) ∧
    ‖euc4SndCLM (v5geomObs7BDiscMap x)‖ = 1 + (cliffR0 / 2) * Real.sin (obs7BPhi (x 1)) := by
  have hp := obs7B_R_pos (x 1)
  constructor
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith [hp.1]),
      obs7B_rot_unit, mul_one]
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith [hp.2.2.1]),
      obs7B_rot_unit, mul_one]

lemma v5geomObs7BDiscMap_dirPair (x : Euc 2) :
    cliffDirPair (v5geomObs7BDiscMap x) =
      euc2ProdToEuc4 (rotAngle2D (1 / 16 + x 0 / 16) torusBaseE0, rotAngle2D (1 / 16) torusBaseE0) := by
  have hp := obs7B_R_pos (x 1)
  have h1 : 0 < 1 + (cliffR0 / 2) * Real.cos (obs7BPhi (x 1)) := by linarith [hp.1]
  have h2 : 0 < 1 + (cliffR0 / 2) * Real.sin (obs7BPhi (x 1)) := by linarith [hp.2.2.1]
  exact cliffDirPair_smul_unit (obs7B_rot_unit _) (obs7B_rot_unit _) h1 h2

lemma v5geomObs7BDiscMap_cliffRhoSq (x : Euc 2) :
    cliffRhoSq (v5geomObs7BDiscMap x) = (cliffR0 / 2) ^ 2 := by
  unfold cliffRhoSq
  rw [(v5geomObs7BDiscMap_norms x).1, (v5geomObs7BDiscMap_norms x).2]
  have hcs := Real.cos_sq_add_sin_sq (obs7BPhi (x 1))
  linear_combination (cliffR0 / 2) ^ 2 * hcs

lemma v5geomObs7BDiscMap_mem_ball2 (x : Euc 2) :
    v5geomObs7BDiscMap x ∈ Metric.ball (0 : Euc4) 2 := by
  have hrho : cliffRhoSq (v5geomObs7BDiscMap x) ≤ cliffR0 ^ 2 := by
    rw [v5geomObs7BDiscMap_cliffRhoSq]; nlinarith [cliffR0_pos]
  exact (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hrho).2.2.2.2

lemma contDiff_v5geomObs7BDiscMap : ContDiff ℝ ∞ v5geomObs7BDiscMap := by
  have hx0 : ContDiff ℝ ∞ (fun x : Euc 2 => 1 / 16 + x 0 / 16) :=
    contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const 16)
  have hphi : ContDiff ℝ ∞ (fun x : Euc 2 => obs7BPhi (x 1)) :=
    contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const 2)
  have hrot : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) =
        fun t => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t, Real.sin t] := by
      funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i; exact Real.contDiff_cos; exact Real.contDiff_sin
  exact euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp hphi))).smul (hrot.comp hx0)).prodMk
     ((contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp hphi))).smul contDiff_const))

private lemma obs7B_phi_mem_Ioo {t : ℝ} (ht : |t| ≤ 1) :
    obs7BPhi t ∈ Set.Ioo (-Real.pi) (-(Real.pi / 2)) := by
  have hpi := Real.pi_gt_three
  have ht' := abs_le.mp ht
  unfold obs7BPhi
  constructor <;> linarith

private lemma obs7B_cos_strictMonoOn :
    StrictMonoOn Real.cos (Set.Icc (-Real.pi) (-(Real.pi / 2))) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) Real.continuous_cos.continuousOn fun θ hθ => ?_
  rw [interior_Icc] at hθ
  rw [Real.deriv_cos]
  have hsin_pos : 0 < Real.sin (-θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2, Real.pi_pos]) (by linarith [hθ.1])
  rw [Real.sin_neg] at hsin_pos
  linarith

private lemma obs7B_rot_inj {a b : ℝ} (ha : |a| ≤ 1 / 4) (hb : |b| ≤ 1 / 4)
    (h : rotAngle2D a torusBaseE0 = rotAngle2D b torusBaseE0) : a = b := by
  have hsin : Real.sin a = Real.sin b := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun u : Euc 2 => u 1) h
  have hpi := Real.pi_gt_three
  have hmem : ∀ u : ℝ, |u| ≤ 1 / 4 → u ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun u hu => by
    have := abs_le.mp hu; exact ⟨by linarith, by linarith⟩
  exact Real.strictMonoOn_sin.injOn (hmem a ha) (hmem b hb) hsin

/-- **Obstruction 7B Clearances (`v5geom_obstruction7B_disc_clearances`)**:
`v5geomObs7BDisc` is a smooth embedded 2-disc inside `swarmModelStage.toThickened.thickening`
that is 100% disjoint from `CliffordTorus 1`, `swarmModelMeridianB.framing` (core, framing, AND
boundary `basisB`), `swarmModelPuncture.framing`, and `ModelWhitneyQuarter`. -/
theorem v5geom_obstruction7B_disc_clearances :
    Function.Injective v5geomObs7BDisc ∧
    Set.range v5geomObs7BDisc ⊆ swarmModelStage.toThickened.thickening ∧
    Disjoint (Set.range v5geomObs7BDisc) (DiffTop.CliffordTorus 1) ∧
    Disjoint (Set.range v5geomObs7BDisc) (Set.range swarmModelMeridianB.framing) ∧
    Disjoint (Set.range v5geomObs7BDisc) (Set.range swarmModelPuncture.framing) ∧
    Disjoint (Set.range v5geomObs7BDisc) DiffTop.ModelWhitneyQuarter := by
  have hcos16 : 0 < Real.cos (1 / 16) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsin16 : 0 < Real.sin (1 / 16) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hDisj_punc : Disjoint (Set.range v5geomObs7BDisc) (Set.range swarmModelPuncture.framing) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨q, hq⟩
    have h2 : (v5geomObs7BDisc x) 2 =
        (1 + (cliffR0 / 2) * Real.sin (obs7BPhi (x.1 1))) * Real.cos (1 / 16) := by
      simp [v5geomObs7BDisc, v5geomObs7BDiscMap, euc2ProdToEuc4, mkEuc4, rotAngle2D, torusBaseE0]
    have hpos : 0 < (v5geomObs7BDisc x) 2 := by
      rw [h2]; exact mul_pos (by linarith [(obs7B_R_pos (x.1 1)).2.2.1]) hcos16
    have hneg := (swarmModelPuncture_framing_neg q).2
    rw [hq] at hneg; linarith
  have hSub_thick : Set.range v5geomObs7BDisc ⊆ swarmModelStage.toThickened.thickening := by
    rintro _ ⟨x, rfl⟩
    have hle : cliffRhoSq (v5geomObs7BDisc x) ≤ cliffR0 ^ 2 := by
      rw [v5geomObs7BDisc, v5geomObs7BDiscMap_cliffRhoSq]; nlinarith [cliffR0_pos]
    rcases cliffRhoSq_le_mem_stage_union_puncture hle with hT | hP
    · exact hT
    · exact False.elim (Set.disjoint_left.mp hDisj_punc ⟨x, rfl⟩ hP)
  have hDisj_tor : Disjoint (Set.range v5geomObs7BDisc) (DiffTop.CliffordTorus 1) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hCT
    have h0 := v5geom_cliffordTorus_rho0 hCT
    rw [v5geomObs7BDisc, v5geomObs7BDiscMap_cliffRhoSq] at h0
    nlinarith [cliffR0_pos]
  have hDisj_merB : Disjoint (Set.range v5geomObs7BDisc) (Set.range swarmModelMeridianB.framing) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
    have hge := swarmModelMeridianB_cliffRhoSq_ge p
    rw [hp, v5geomObs7BDisc, v5geomObs7BDiscMap_cliffRhoSq, ← cliffR0_sq] at hge
    nlinarith [cliffR0_pos]
  have hDisj_whit : Disjoint (Set.range v5geomObs7BDisc) DiffTop.ModelWhitneyQuarter := by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hW
    have h3 : (v5geomObs7BDisc x) 3 =
        (1 + (cliffR0 / 2) * Real.sin (obs7BPhi (x.1 1))) * Real.sin (1 / 16) := by
      simp [v5geomObs7BDisc, v5geomObs7BDiscMap, euc2ProdToEuc4, mkEuc4, rotAngle2D, torusBaseE0]
    have hpos : 0 < (v5geomObs7BDisc x) 3 := by
      rw [h3]; exact mul_pos (by linarith [(obs7B_R_pos (x.1 1)).2.2.1]) hsin16
    have h0 : (v5geomObs7BDisc x) 3 = 0 := hW.2.2.2
    linarith
  have hInj : Function.Injective v5geomObs7BDisc := by
    intro x y hEq
    have hx := mem_closedBall_zero_iff.mp x.2
    have hy := mem_closedBall_zero_iff.mp y.2
    have hx0 : |x.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x.1 0).trans hx
    have hy0 : |y.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y.1 0).trans hy
    have hx1 : |x.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x.1 1).trans hx
    have hy1 : |y.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y.1 1).trans hy
    have hdir := congrArg cliffDirPair hEq
    change cliffDirPair (v5geomObs7BDiscMap x.1) = cliffDirPair (v5geomObs7BDiscMap y.1) at hdir
    rw [v5geomObs7BDiscMap_dirPair, v5geomObs7BDiscMap_dirPair] at hdir
    have hrot_eq : rotAngle2D (1 / 16 + x.1 0 / 16) torusBaseE0 =
        rotAngle2D (1 / 16 + y.1 0 / 16) torusBaseE0 := by
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hdir
    have ha : |1 / 16 + x.1 0 / 16| ≤ 1 / 4 := by
      rw [abs_le]; have := abs_le.mp hx0; constructor <;> linarith
    have hb : |1 / 16 + y.1 0 / 16| ≤ 1 / 4 := by
      rw [abs_le]; have := abs_le.mp hy0; constructor <;> linarith
    have h0_eq : x.1 0 = y.1 0 := by linarith [obs7B_rot_inj ha hb hrot_eq]
    have hnorm := congrArg (fun w => ‖euc4FstCLM w‖) hEq
    change ‖euc4FstCLM (v5geomObs7BDiscMap x.1)‖ = ‖euc4FstCLM (v5geomObs7BDiscMap y.1)‖ at hnorm
    rw [(v5geomObs7BDiscMap_norms x.1).1, (v5geomObs7BDiscMap_norms y.1).1] at hnorm
    have hcos_eq : Real.cos (obs7BPhi (x.1 1)) = Real.cos (obs7BPhi (y.1 1)) := by
      have hpos : cliffR0 / 2 ≠ 0 := (half_pos cliffR0_pos).ne'
      exact mul_left_cancel₀ hpos (by linarith)
    have hmx := obs7B_phi_mem_Ioo hx1
    have hmy := obs7B_phi_mem_Ioo hy1
    have hphi_eq : obs7BPhi (x.1 1) = obs7BPhi (y.1 1) :=
      obs7B_cos_strictMonoOn.injOn ⟨hmx.1.le, hmx.2.le⟩ ⟨hmy.1.le, hmy.2.le⟩ hcos_eq
    have h1_eq : x.1 1 = y.1 1 := by unfold obs7BPhi at hphi_eq; linarith
    exact Subtype.ext (by ext i; fin_cases i; exact h0_eq; exact h1_eq)
  exact ⟨hInj, hSub_thick, hDisj_tor, hDisj_merB, hDisj_punc, hDisj_whit⟩

/-- **Obstruction 7B × Obstruction 7 Coupling (`v5geom_obstruction7B_hits_every_parTorus`)**:
For EVERY `sgn : Bool`, `|α| ≤ 1/16`, `0 < ρ ≤ 1/32`, the embedded inner-half test disc
`v5geomObs7BDisc` intersects `swarmParTorusMap sgn α ρ '' modelPuncturedTorus4D` (and hence
`swarmFullThickTorus4D`), proving that shrinking `α, ρ → 0` NEVER separates `v5geomObs7BDisc`
from any lifted parallel torus! -/
theorem v5geom_obstruction7B_hits_every_parTorus
    (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    (Set.range v5geomObs7BDisc ∩ (swarmParTorusMap sgn α ρ '' modelPuncturedTorus4D)).Nonempty := by
  have hsin_le : |Real.sin α| ≤ 1 / 16 := Real.abs_sin_le_abs.trans hα
  have h2sin_le : |2 * Real.sin α| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have h4sq : 4 * Real.sin α ^ 2 ≤ 1 / 64 := by
    have h : (2 * Real.sin α) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (2 * Real.sin α)]
    linarith
  have h1m_pos : 0 < 1 - 4 * Real.sin α ^ 2 := by linarith
  have hsqrt_le : Real.sqrt (1 - 4 * Real.sin α ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith [sq_nonneg (Real.sin α)]
  have hcos_ge : 7 / 8 < Real.cos α := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := α)
    have hsq : α ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg α]
    linarith
  let tα : ℝ := 2 * Real.arcsin (2 * Real.sin α)
  have htα_abs : |tα| ≤ 1 := by
    have ha1 : |Real.arcsin (2 * Real.sin α)| ≤ 1 / 4 := by
      have h14 : (1 / 8 : ℝ) ≤ Real.sin (1 / 4) := by
        have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 4); linarith
      rw [abs_le]
      have hbd := abs_le.mp h2sin_le
      constructor
      · have hle : Real.sin (-(1 / 4)) ≤ 2 * Real.sin α := by rw [Real.sin_neg]; linarith
        have := Real.arcsin_le_arcsin hle
        rwa [Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at this
      · have hle : 2 * Real.sin α ≤ Real.sin (1 / 4) := by linarith
        have := Real.arcsin_le_arcsin hle
        rwa [Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at this
    dsimp only [tα]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  let xα : ClosedD2 := ⟨WithLp.toLp 2 ![(0 : ℝ), tα], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), tα] : Euc 2)‖ ^ 2 = tα ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hle : tα ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg tα]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), tα] : Euc 2)]⟩
  let v0' : ℝ := -(1 / 2) * Real.sqrt (1 - 4 * Real.sin α ^ 2) / Real.cos α
  have hv0'_abs : |v0'| ≤ 1 := by
    dsimp only [v0']
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by linarith), div_le_one (by linarith)]
    linarith
  let vα : ClosedD2 := ⟨WithLp.toLp 2 ![v0', (0 : ℝ)], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![v0', (0 : ℝ)] : Euc 2)‖ ^ 2 = v0' ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hle : v0' ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg v0']
    nlinarith [norm_nonneg (WithLp.toLp 2 ![v0', (0 : ℝ)] : Euc 2)]⟩
  let antiS1 : BoundaryS1 := ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
  have hz_mem : torusThickMap torusAntiE0 torusAntiE0 vα.1 ∈ modelPuncturedTorus4D := by
    refine ⟨((antiS1, antiS1), vα), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2
    have hd : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [torusAntiE0, torusBaseE0, Real.norm_eq_abs]; norm_num
    linarith
  have hflip : swarmParFlipV1 sgn vα.1 = vα.1 := by
    cases sgn
    · rfl
    · unfold swarmParFlipV1; simp only [↓reduceIte]
      ext i; fin_cases i
      · simp [vα]
      · simp [vα]
  have hsd0 : stripDeriv 0 = 1 := by
    unfold stripDeriv; rw [zero_pow two_ne_zero, zero_mul, sub_zero, Real.sqrt_one, div_one]
  have hvn : normalStripMap α ρ vα.1 =
      WithLp.toLp 2 ![-(1 / 2) * Real.sqrt (1 - 4 * Real.sin α ^ 2), Real.sin α] := by
    unfold normalStripMap
    ext i; fin_cases i
    · simp only [vα, Matrix.cons_val_zero, Matrix.cons_val_one, stripAngle_zero, mul_zero,
        add_zero, hsd0, mul_one]
      dsimp only [v0']; field_simp [show Real.cos α ≠ 0 by linarith]
    · simp only [vα, Matrix.cons_val_zero, Matrix.cons_val_one, stripAngle_zero, mul_zero, add_zero]; rfl
  have hvn_norm : ‖normalStripMap α ρ vα.1‖ ≤ 1 :=
    normalStripMap_maps_closedD2 hα hρ0 hρ (mem_closedBall_zero_iff.mp vα.2)
  have hanti_id : ∀ lam : ℝ, swarmNarrowPinchMap lam (swarmPuncDiskDiffeo2D.toEquiv torusAntiE0) = torusAntiE0 := by
    intro lam
    have h0 : rotAngle2D 0 torusAntiE0 = torusAntiE0 := rotAngle2D_zero torusAntiE0
    have h1 := swarmPuncDiskDiffeo2D_eq_id_near_anti (t := 0) (by norm_num)
    rw [h0] at h1
    have h2 := swarmNarrowPinchMap_rotAntiE0 lam (show |(0 : ℝ)| ≤ 1 / 8 by norm_num)
    rw [h0, mul_zero, h0] at h2
    rw [h1, h2]
  have hpar_eq : swarmParTorusMap sgn α ρ (torusThickMap torusAntiE0 torusAntiE0 vα.1) = v5geomObs7BDisc xα := by
    unfold swarmParTorusMap
    rw [swarmParStrip4D_on_thick sgn α ρ norm_torusAntiE0 norm_torusAntiE0 (mem_closedBall_zero_iff.mp vα.2),
      hflip, hanti_id, hanti_id]
    have hvn0 : |(normalStripMap α ρ vα.1) 0| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (normalStripMap α ρ vα.1) (0 : Fin 2)).trans hvn_norm).trans_lt (by norm_num)
    have hvn1 : |(normalStripMap α ρ vα.1) 1| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (normalStripMap α ρ vα.1) (1 : Fin 2)).trans hvn_norm).trans_lt (by norm_num)
    rw [a4CliffordTwist_torusThickMap norm_torusAntiE0 norm_torusAntiE0 hvn0 hvn1, hvn]
    have hneg_anti : -torusAntiE0 = torusBaseE0 := by
      ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
    have hr1p : 0 < 1 + (-(1 / 2) * Real.sqrt (1 - 4 * Real.sin α ^ 2) + Real.sin α) / 64 := by
      have := abs_le.mp hsin_le; linarith [Real.sqrt_nonneg (1 - 4 * Real.sin α ^ 2)]
    have hr2p : 0 < 1 + (-(1 / 2) * Real.sqrt (1 - 4 * Real.sin α ^ 2) - Real.sin α) / 64 := by
      have := abs_le.mp hsin_le; linarith [Real.sqrt_nonneg (1 - 4 * Real.sin α ^ 2)]
    unfold swarmPsiShift
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, hneg_anti]
    rw [swarmAngleShift2D_smul_pos hr1p, swarmAngleShift2D_smul_pos hr2p]
    have hsh0 : swarmAngleShift2D torusBaseE0 = rotAngle2D (1 / 16) torusBaseE0 := by
      have h := swarmAngleShift2D_rotBase (0 : ℝ)
      rw [rotAngle2D_zero, swarmShiftAngle_zero] at h; exact h
    rw [hsh0]
    have hhalf : obs7BPhi tα = -(3 * Real.pi / 4) + Real.arcsin (2 * Real.sin α) := by
      unfold obs7BPhi; dsimp only [tα]; ring
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsin_arc : Real.sin (Real.arcsin (2 * Real.sin α)) = 2 * Real.sin α :=
      Real.sin_arcsin (by linarith [(abs_le.mp h2sin_le).1]) (by linarith [(abs_le.mp h2sin_le).2])
    have hcos_arc : Real.cos (Real.arcsin (2 * Real.sin α)) = Real.sqrt (1 - 4 * Real.sin α ^ 2) := by
      rw [Real.cos_arcsin]; congr 1; ring
    have hcos_phi : (cliffR0 / 2) * Real.cos (obs7BPhi tα) =
        (-(1 / 2) * Real.sqrt (1 - 4 * Real.sin α ^ 2) + Real.sin α) / 64 := by
      rw [hhalf, Real.cos_add, Real.cos_neg, Real.sin_neg,
        show (3 * Real.pi / 4 : ℝ) = Real.pi / 2 + Real.pi / 4 by ring,
        Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Real.cos_pi_div_four, Real.sin_pi_div_four, hcos_arc, hsin_arc]
      unfold cliffR0; field_simp [hsq2]; rw [h2]; ring
    have hsin_phi : (cliffR0 / 2) * Real.sin (obs7BPhi tα) =
        (-(1 / 2) * Real.sqrt (1 - 4 * Real.sin α ^ 2) - Real.sin α) / 64 := by
      rw [hhalf, Real.sin_add, Real.cos_neg, Real.sin_neg,
        show (3 * Real.pi / 4 : ℝ) = Real.pi / 2 + Real.pi / 4 by ring,
        Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Real.cos_pi_div_four, Real.sin_pi_div_four, hcos_arc, hsin_arc]
      unfold cliffR0; field_simp [hsq2]; rw [h2]; ring
    change euc2ProdToEuc4 _ = v5geomObs7BDiscMap xα.1
    unfold v5geomObs7BDiscMap
    have hx0 : xα.1 0 = 0 := by simp [xα]
    have hx1 : xα.1 1 = tα := by simp [xα]
    rw [hx0, hx1, zero_div, add_zero, hcos_phi, hsin_phi]
  exact ⟨v5geomObs7BDisc xα, ⟨xα, rfl⟩, ⟨_, hz_mem, hpar_eq⟩⟩

end Obstruction7BModel

section Obstruction7BRadialPushOut

/-- **Abstract Clifford Radial Push-Out Signature on a Constant-`cliffRho` Set**:
Captures the exact algebraic invariants shared by EVERY `02A_PolarPushOut4D` / `02C_CapBPushOut4D` /
`02D_OutwardCapB4D` iterated radial Euler push-out `Ψ = step^[N]` whose directional cutoff equals
`1` on `S`: `cliffDirPair` is invariant, and `(‖fst z‖ - 1, ‖snd z‖ - 1)` scales by a single
positive factor `λ` pushing `cliffRho` strictly into `(cliffR0, cliffR0 + 1 / 64)`. -/
structure IsCliffordRadialPushOutOn (g : Euc4 → Euc4) (S : Set Euc4) : Prop where
  exists_scale : ∃ lam : ℝ, 0 < lam ∧
    ∀ z ∈ S,
      cliffDirPair (g z) = cliffDirPair z ∧
      ‖euc4FstCLM (g z)‖ - 1 = lam * (‖euc4FstCLM z‖ - 1) ∧
      ‖euc4SndCLM (g z)‖ - 1 = lam * (‖euc4SndCLM z‖ - 1) ∧
      cliffR0 ^ 2 < cliffRhoSq (g z) ∧
      cliffRhoSq (g z) < (cliffR0 + 1 / 64) ^ 2

/-- **General Fixed-Point-Free Involution Impossibility on Any Unique/Singleton Set**:
No singleton (or `∃!`) coincidence set can admit a fixed-point-free involution `inv`, hence no
`SwarmV5.SwarmFilledPairing` and no `SignedDeltaAlgebraicallyTrivial` can exist on it! -/
theorem v5geom_obstruction7B_no_fixedPointFree_involution_of_existsUnique
    {α : Type*} {P : α → Prop} (hU : ∃! a : α, P a) :
    ¬ ∃ inv : {a : α // P a} → {a : α // P a},
        Function.Involutive inv ∧ ∀ p, inv p ≠ p := by
  rintro ⟨inv, _, hnofix⟩
  rcases hU with ⟨a₀, ha₀, huniq⟩
  let p₀ : {a : α // P a} := ⟨a₀, ha₀⟩
  exact hnofix p₀ (Subtype.ext (huniq (inv p₀).1 (inv p₀).2))

/-- **Core Obstruction 7B Theorem (`v5geom_obstruction7B_radialPushOut_unique_hit`)**:
For EVERY radial push-out `g : Euc4 → Euc4` satisfying `IsCliffordRadialPushOutOn g (Set.range v5geomObs7BDisc)`:
1. `g ∘ v5geomObs7BDisc` intersects `swarmModelMeridianB.core` in a **UNIQUE** point `(x*, u*)`,
2. that unique point lies strictly in the interior `x* ∈ OpenD2` and in the fixed outer collar
   `1/2 < ‖u*‖ < 1`, and
3. the coincidence set `{p : ClosedD2 × ClosedD2 | g (v5geomObs7BDisc p.1) = swarmModelMeridianB.core p.2}`
   admits **NO** fixed-point-free pairing involution (`¬ ∃ inv, Function.Involutive inv ∧ ∀ p, inv p ≠ p`)! -/
theorem v5geom_obstruction7B_radialPushOut_unique_hit
    {g : Euc4 → Euc4} (hg : IsCliffordRadialPushOutOn g (Set.range v5geomObs7BDisc)) :
    (∃! p : ClosedD2 × ClosedD2,
      g (v5geomObs7BDisc p.1) = swarmModelMeridianB.core p.2) ∧
    (∀ p : ClosedD2 × ClosedD2,
      g (v5geomObs7BDisc p.1) = swarmModelMeridianB.core p.2 →
      ‖(p.1 : Euc 2)‖ < 1 ∧ 1 / 2 < ‖(p.2 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ < 1) ∧
    (¬ ∃ inv : {p : ClosedD2 × ClosedD2 // g (v5geomObs7BDisc p.1) = swarmModelMeridianB.core p.2} →
        {p : ClosedD2 × ClosedD2 // g (v5geomObs7BDisc p.1) = swarmModelMeridianB.core p.2},
      Function.Involutive inv ∧ ∀ p, inv p ≠ p) := by
  obtain ⟨lam, hlam0, hlam⟩ := hg.exists_scale
  let ρout : ℝ := lam * (cliffR0 / 2)
  have h0_mem : v5geomObs7BDisc ⟨0, mem_closedBall_self zero_le_one⟩ ∈ Set.range v5geomObs7BDisc :=
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩
  have hρout_sq : ρout ^ 2 = cliffRhoSq (g (v5geomObs7BDisc ⟨0, mem_closedBall_self zero_le_one⟩)) := by
    obtain ⟨_, hf, hs, _, _⟩ := hlam _ h0_mem
    unfold cliffRhoSq; rw [hf, hs]
    have h0 := v5geomObs7BDiscMap_cliffRhoSq 0
    unfold cliffRhoSq at h0
    dsimp only [ρout, v5geomObs7BDisc] at *
    linear_combination lam ^ 2 * h0.symm
  have hρout_gt : cliffR0 < ρout := by
    have hgt := (hlam _ h0_mem).2.2.2.1
    rw [← hρout_sq] at hgt
    have hpos : 0 < ρout := mul_pos hlam0 (half_pos cliffR0_pos)
    nlinarith [cliffR0_pos]
  have hρout_lt : ρout < cliffR0 + 1 / 64 := by
    have hlt := (hlam _ h0_mem).2.2.2.2
    rw [← hρout_sq] at hlt
    have hpos : 0 < ρout := mul_pos hlam0 (half_pos cliffR0_pos)
    nlinarith [cliffR0_pos]
  have hρout_pos : 0 < ρout := lt_trans cliffR0_pos hρout_gt
  have hρout_lt_3_64 : ρout < 3 / 64 := by
    have hsq2 : Real.sqrt 2 < 2 := by
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
    have : cliffR0 < 2 / 64 := by unfold cliffR0; linarith
    linarith
  have hcos16 : 0 < Real.cos (1 / 16) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hgx_formula : ∀ x : ClosedD2,
      g (v5geomObs7BDisc x) = euc2ProdToEuc4
        ((1 + ρout * Real.cos (obs7BPhi (x.1 1))) • rotAngle2D (1 / 16 + x.1 0 / 16) torusBaseE0,
         (1 + ρout * Real.sin (obs7BPhi (x.1 1))) • rotAngle2D (1 / 16) torusBaseE0) := by
    intro x
    obtain ⟨hdir, hf, hs, _, _⟩ := hlam _ ⟨x, rfl⟩
    change cliffDirPair (g (v5geomObs7BDisc x)) = cliffDirPair (v5geomObs7BDiscMap x.1) at hdir
    rw [v5geomObs7BDiscMap_dirPair] at hdir
    have hR1 : ‖euc4FstCLM (g (v5geomObs7BDisc x))‖ = 1 + ρout * Real.cos (obs7BPhi (x.1 1)) := by
      have h1 := (v5geomObs7BDiscMap_norms x.1).1
      change ‖euc4FstCLM (g (v5geomObs7BDisc x))‖ - 1 = lam * (‖euc4FstCLM (v5geomObs7BDiscMap x.1)‖ - 1) at hf
      rw [h1] at hf; dsimp only [ρout]; linarith
    have hR2 : ‖euc4SndCLM (g (v5geomObs7BDisc x))‖ = 1 + ρout * Real.sin (obs7BPhi (x.1 1)) := by
      have h2 := (v5geomObs7BDiscMap_norms x.1).2
      change ‖euc4SndCLM (g (v5geomObs7BDisc x))‖ - 1 = lam * (‖euc4SndCLM (v5geomObs7BDiscMap x.1)‖ - 1) at hs
      rw [h2] at hs; dsimp only [ρout]; linarith
    have hR1_pos : 0 < ‖euc4FstCLM (g (v5geomObs7BDisc x))‖ := by
      rw [hR1]; nlinarith [(abs_le.mp (Real.abs_cos_le_one (obs7BPhi (x.1 1)))).1]
    have hR2_pos : 0 < ‖euc4SndCLM (g (v5geomObs7BDisc x))‖ := by
      rw [hR2]; nlinarith [(abs_le.mp (Real.abs_sin_le_one (obs7BPhi (x.1 1)))).1]
    have hf_dir : ‖euc4FstCLM (g (v5geomObs7BDisc x))‖⁻¹ • euc4FstCLM (g (v5geomObs7BDisc x)) =
        rotAngle2D (1 / 16 + x.1 0 / 16) torusBaseE0 := by
      simpa [cliffDirPair, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hdir
    have hs_dir : ‖euc4SndCLM (g (v5geomObs7BDisc x))‖⁻¹ • euc4SndCLM (g (v5geomObs7BDisc x)) =
        rotAngle2D (1 / 16) torusBaseE0 := by
      simpa [cliffDirPair, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).2) hdir
    have hf_eq : euc4FstCLM (g (v5geomObs7BDisc x)) =
        (1 + ρout * Real.cos (obs7BPhi (x.1 1))) • rotAngle2D (1 / 16 + x.1 0 / 16) torusBaseE0 := by
      rw [← hR1, ← hf_dir, smul_smul, mul_inv_cancel₀ hR1_pos.ne', one_smul]
    have hs_eq : euc4SndCLM (g (v5geomObs7BDisc x)) =
        (1 + ρout * Real.sin (obs7BPhi (x.1 1))) • rotAngle2D (1 / 16) torusBaseE0 := by
      rw [← hR2, ← hs_dir, smul_smul, mul_inv_cancel₀ hR2_pos.ne', one_smul]
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (g (v5geomObs7BDisc x))]
    change euc2ProdToEuc4 (euc4FstCLM (g (v5geomObs7BDisc x)), euc4SndCLM (g (v5geomObs7BDisc x))) = _
    rw [hf_eq, hs_eq]
  -- Existence of `t* ∈ (0, 1)` where `cos (obs7BPhi t*) = -(1/64) / ρout`:
  let target : ℝ := -(1 / 64) / ρout
  have hcos_zero : Real.cos (obs7BPhi 0) < target := by
    have h0 : Real.cos (obs7BPhi 0) = -(Real.sqrt 2 / 2) := by
      unfold obs7BPhi
      rw [zero_div, add_zero, Real.cos_neg,
        show (3 * Real.pi / 4 : ℝ) = Real.pi / 2 + Real.pi / 4 by ring,
        Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_pi_div_four]
      ring
    rw [h0]; dsimp only [target]
    rw [lt_div_iff₀ hρout_pos]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcr : cliffR0 * Real.sqrt 2 = 2 / 64 := by unfold cliffR0; nlinarith
    nlinarith [Real.sqrt_nonneg 2]
  have hcos_one : target < Real.cos (obs7BPhi 1) := by
    have h1 : -(1 / 3 : ℝ) < Real.cos (obs7BPhi 1) := by
      unfold obs7BPhi
      have hsub : -(3 * Real.pi / 4) + 1 / 2 = -(Real.pi / 2 + (Real.pi / 4 - 1 / 2)) := by ring
      rw [hsub, Real.cos_neg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_sub, one_mul]
      have harg_pos : 0 < Real.pi / 4 - 1 / 2 := by linarith [Real.pi_gt_three]
      have harg_lt : Real.pi / 4 - 1 / 2 < 1 / 3 := by linarith [Real.pi_lt_d2]
      have hsin_lt : Real.sin (Real.pi / 4 - 1 / 2) < 1 / 3 :=
        (Real.sin_lt harg_pos).trans harg_lt
      linarith
    have ht_lt : target < -(1 / 3 : ℝ) := by
      dsimp only [target]; rw [div_lt_iff₀ hρout_pos]; linarith
    linarith
  have hphi_cont : Continuous (fun t : ℝ => Real.cos (obs7BPhi t)) :=
    Real.continuous_cos.comp (continuous_const.add (continuous_id.div_const 2))
  obtain ⟨tStar, htStar_icc, htStar_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hphi_cont.continuousOn ⟨hcos_zero.le, hcos_one.le⟩
  dsimp only at htStar_eq
  have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_icc.1 (fun h => by rw [← h] at htStar_eq; linarith)
  have htStar_lt1 : tStar < 1 := lt_of_le_of_ne htStar_icc.2 (fun h => by rw [h] at htStar_eq; linarith)
  have htStar_abs : |tStar| ≤ 1 := abs_le.mpr ⟨by linarith, htStar_lt1.le⟩
  -- Compute `sin (obs7BPhi t*)` and unique `u* : ClosedD2` with `1/2 < ‖u*‖ < 1`:
  have hsin_neg : Real.sin (obs7BPhi tStar) < 0 := by
    have hm := obs7B_phi_mem_Ioo htStar_abs
    have hpos : 0 < Real.sin (-(obs7BPhi tStar)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hm.2, Real.pi_pos]) (by linarith [hm.1])
    rw [Real.sin_neg] at hpos; linarith
  have hsin_sq : (ρout * Real.sin (obs7BPhi tStar)) ^ 2 = ρout ^ 2 - (1 / 64 : ℝ) ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq (obs7BPhi tStar)
    have hrc : ρout * Real.cos (obs7BPhi tStar) = -(1 / 64 : ℝ) := by
      rw [htStar_eq]; dsimp only [target]; exact mul_div_cancel₀ _ hρout_pos.ne'
    nlinarith [sq_nonneg (ρout * Real.cos (obs7BPhi tStar))]
  have hR2_lt : 1 + ρout * Real.sin (obs7BPhi tStar) < swarmMeridianRadiusB := by
    have h1 : (1 / 64 : ℝ) ^ 2 < (ρout * Real.sin (obs7BPhi tStar)) ^ 2 := by
      rw [hsin_sq]; have hsq := cliffR0_sq; nlinarith [cliffR0_pos]
    have hneg : ρout * Real.sin (obs7BPhi tStar) < 0 := mul_neg_of_pos_of_neg hρout_pos hsin_neg
    unfold swarmMeridianRadiusB; nlinarith
  have hR2_gt : swarmMeridianRadiusB / 2 < 1 + ρout * Real.sin (obs7BPhi tStar) := by
    have hle : -(3 / 64 : ℝ) < ρout * Real.sin (obs7BPhi tStar) := by
      have hs := (abs_le.mp (Real.abs_sin_le_one (obs7BPhi tStar))).1
      nlinarith
    unfold swarmMeridianRadiusB; linarith
  let xStar : ClosedD2 := ⟨WithLp.toLp 2 ![(0 : ℝ), tStar], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), tStar] : Euc 2)‖ ^ 2 = tStar ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), tStar] : Euc 2)]⟩
  have hradB_pos : 0 < swarmMeridianRadiusB := by unfold swarmMeridianRadiusB; norm_num
  obtain ⟨wStar, hwStar⟩ := swarmDiskShift2D_bijective.2
    (((1 + ρout * Real.sin (obs7BPhi tStar)) / swarmMeridianRadiusB) • rotAngle2D (1 / 16) torusBaseE0)
  have hwStar_norm : ‖wStar‖ = (1 + ρout * Real.sin (obs7BPhi tStar)) / swarmMeridianRadiusB := by
    rw [← norm_swarmDiskShift2D wStar, hwStar, norm_smul, obs7B_rot_unit, mul_one,
      Real.norm_of_nonneg (div_nonneg (by linarith) hradB_pos.le)]
  let uStar : ClosedD2 := ⟨-wStar, by
    rw [mem_closedBall_zero_iff, norm_neg, hwStar_norm, div_le_one hradB_pos]; exact hR2_lt.le⟩
  have hHit : g (v5geomObs7BDisc xStar) = swarmModelMeridianB.core uStar := by
    rw [hgx_formula xStar, swarmModelMeridianB_core_apply]
    have hx0 : xStar.1 0 = 0 := by simp [xStar]
    have hx1 : xStar.1 1 = tStar := by simp [xStar]
    rw [hx0, hx1, zero_div, add_zero]
    have hrc : ρout * Real.cos (obs7BPhi tStar) = -(1 / 64 : ℝ) := by
      rw [htStar_eq]; dsimp only [target]; exact mul_div_cancel₀ _ hρout_pos.ne'
    have hfst : (1 + ρout * Real.cos (obs7BPhi tStar)) • rotAngle2D (1 / 16) torusBaseE0 =
        swarmMeridianNormalB := by
      rw [hrc]; unfold swarmMeridianNormalB; norm_num
    have hsnd : swarmMeridianRadiusB • swarmDiskShift2D (-(uStar : Euc 2)) =
        (1 + ρout * Real.sin (obs7BPhi tStar)) • rotAngle2D (1 / 16) torusBaseE0 := by
      have hneg : -(uStar : Euc 2) = wStar := neg_neg wStar
      rw [hneg, hwStar, smul_smul, mul_div_cancel₀ _ hradB_pos.ne']
    rw [hfst, hsnd]
  have hUnique : ∀ p : ClosedD2 × ClosedD2,
      g (v5geomObs7BDisc p.1) = swarmModelMeridianB.core p.2 → p = (xStar, uStar) := by
    rintro ⟨x, u⟩ hp
    rw [hgx_formula x, swarmModelMeridianB_core_apply] at hp
    have hfst := congrArg (fun w => (euc4ToEuc2Prod w).1) hp
    have hsnd := congrArg (fun w => (euc4ToEuc2Prod w).2) hp
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hfst hsnd
    have hR1x_pos : 0 < 1 + ρout * Real.cos (obs7BPhi (x.1 1)) := by
      nlinarith [(abs_le.mp (Real.abs_cos_le_one (obs7BPhi (x.1 1)))).1]
    have hnorm1 := congrArg norm hfst
    rw [norm_smul, Real.norm_of_nonneg hR1x_pos.le, obs7B_rot_unit, mul_one] at hnorm1
    have hnormB : ‖swarmMeridianNormalB‖ = 1 - 1 / 64 := by
      unfold swarmMeridianNormalB
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), obs7B_rot_unit, mul_one]
    rw [hnormB] at hnorm1
    have hcos_x : Real.cos (obs7BPhi (x.1 1)) = target := by
      dsimp only [target]; rw [eq_div_iff hρout_pos.ne']; linarith
    have hx1_abs : |x.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x.1 1).trans (mem_closedBall_zero_iff.mp x.2)
    have hmx := obs7B_phi_mem_Ioo hx1_abs
    have hms := obs7B_phi_mem_Ioo htStar_abs
    have hphi_eq : obs7BPhi (x.1 1) = obs7BPhi tStar :=
      obs7B_cos_strictMonoOn.injOn ⟨hmx.1.le, hmx.2.le⟩ ⟨hms.1.le, hms.2.le⟩ (hcos_x.trans htStar_eq.symm)
    have hx1_eq : x.1 1 = tStar := by unfold obs7BPhi at hphi_eq; linarith
    have hrot_eq : rotAngle2D (1 / 16 + x.1 0 / 16) torusBaseE0 = rotAngle2D (1 / 16) torusBaseE0 := by
      rw [hnorm1] at hfst
      exact smul_right_injective Euc2 (by norm_num : (1 - 1 / 64 : ℝ) ≠ 0) hfst
    have hx0_abs : |x.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x.1 0).trans (mem_closedBall_zero_iff.mp x.2)
    have hx0_eq : x.1 0 = 0 := by
      have ha : |1 / 16 + x.1 0 / 16| ≤ 1 / 4 := by
        rw [abs_le]; have := abs_le.mp hx0_abs; constructor <;> linarith
      linarith [obs7B_rot_inj ha (by norm_num) hrot_eq]
    have hx_eq : x = xStar := Subtype.ext (by ext i; fin_cases i; exact hx0_eq; exact hx1_eq)
    have hu_eq : u = uStar := by
      rw [hx1_eq] at hsnd
      have hsh : swarmDiskShift2D (-(u : Euc 2)) = swarmDiskShift2D wStar := by
        rw [hwStar]
        have := congrArg (fun v : Euc 2 => swarmMeridianRadiusB⁻¹ • v) hsnd.symm
        simpa only [smul_smul, inv_mul_cancel₀ hradB_pos.ne', one_smul, inv_mul_eq_div] using this
      have hneg := swarmDiskShift2D_bijective.1 hsh
      exact Subtype.ext (neg_inj.mp (hneg.trans (neg_neg wStar).symm))
    exact Prod.ext hx_eq hu_eq
  have hExU : ∃! p : ClosedD2 × ClosedD2, g (v5geomObs7BDisc p.1) = swarmModelMeridianB.core p.2 :=
    ⟨(xStar, uStar), hHit, hUnique⟩
  refine ⟨hExU, fun p hp => ?_, v5geom_obstruction7B_no_fixedPointFree_involution_of_existsUnique hExU⟩
  rw [hUnique p hp]
  refine ⟨?_, ?_, ?_⟩
  · have hsq : ‖(xStar : Euc 2)‖ ^ 2 = tStar ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [xStar, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (xStar : Euc 2)]
  · change 1 / 2 < ‖-wStar‖
    rw [norm_neg, hwStar_norm, lt_div_iff₀ hradB_pos]; linarith
  · change ‖-wStar‖ < 1
    rw [norm_neg, hwStar_norm, div_lt_one hradB_pos]; exact hR2_lt

/-- **Concrete `02A_PolarPushOut4D` Verification (`v5geom_obstruction7B_iterated_cliffRadStep_isPushOut`)**:
Every iterated radial Euler push-out `Ψ = (fun z => z + c • cliffRadField χ_rad χ_dir z)^[N]`
from `02A_PolarPushOut4D` / `02C_CapBPushOut4D` / `02D_OutwardCapB4D` (with `χ_dir = 1` on
`cliffDirPair '' Set.range v5geomObs7BDisc` and `0 < δ ≤ 1/64`) satisfies
`IsCliffordRadialPushOutOn Ψ (Set.range v5geomObs7BDisc)` and therefore triggers Obstruction 7B! -/
theorem v5geom_obstruction7B_iterated_cliffRadStep_isPushOut
    {χ_rad : ℝ → ℝ} {χ_dir : Euc4 → ℝ}
    {r_lo r_hi c : ℝ} (hlo0 : 0 < r_lo) (hhi0 : 0 < r_hi) (hhi : r_hi ≤ 1 / 4)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4)
    (hχr_bd : ∀ t, 0 ≤ χ_rad t ∧ χ_rad t ≤ 1)
    (hχd_bd : ∀ w, 0 ≤ χ_dir w ∧ χ_dir w ≤ 1)
    (hsupp_lo : ∀ t : ℝ, t ≤ r_lo ^ 2 → χ_rad t = 0)
    (hsupp_hi : ∀ t : ℝ, r_hi ^ 2 ≤ t → χ_rad t = 0)
    (hχd_one : ∀ z ∈ Set.range v5geomObs7BDisc, χ_dir (cliffDirPair z) = 1)
    (N : ℕ)
    (hPush : ∀ z ∈ Set.range v5geomObs7BDisc,
      let Ψ := (fun w => w + c • cliffRadField χ_rad χ_dir w)^[N]
      cliffR0 ^ 2 < cliffRhoSq (Ψ z) ∧ cliffRhoSq (Ψ z) < (cliffR0 + 1 / 64) ^ 2) :
    IsCliffordRadialPushOutOn ((fun w => w + c • cliffRadField χ_rad χ_dir w)^[N])
      (Set.range v5geomObs7BDisc) := by
  let step : Euc4 → Euc4 := fun w => w + c • cliffRadField χ_rad χ_dir w
  have hStepOne : ∀ z : Euc4,
      let s := χ_rad (cliffRhoSq z) * χ_dir (cliffDirPair z)
      cliffDirPair (step z) = cliffDirPair z ∧
      ‖euc4FstCLM (step z)‖ - 1 = (1 + c * s) * (‖euc4FstCLM z‖ - 1) ∧
      ‖euc4SndCLM (step z)‖ - 1 = (1 + c * s) * (‖euc4SndCLM z‖ - 1) ∧
      cliffRhoSq (step z) = (1 + c * s) ^ 2 * cliffRhoSq z := by
    intro z s
    have hs0 : 0 ≤ s := mul_nonneg (hχr_bd (cliffRhoSq z)).1 (hχd_bd (cliffDirPair z)).1
    have hs1 : s ≤ 1 := by
      nlinarith [(hχr_bd (cliffRhoSq z)).1, (hχr_bd (cliffRhoSq z)).2,
        (hχd_bd (cliffDirPair z)).1, (hχd_bd (cliffDirPair z)).2]
    rcases eq_or_lt_of_le hs0 with h0 | hsp
    · have hz0 : step z = z := (cliffRadStep_invariants hlo0 hhi0 hhi hc0 hc1 hχr_bd hχd_bd hsupp_lo hsupp_hi z).1 h0.symm
      rw [hz0, ← h0, mul_zero, add_zero, one_mul, one_mul, one_pow, one_mul]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · have hr_hi : cliffRhoSq z < r_hi ^ 2 := by
        by_contra h; push Not at h
        have : s = 0 := by dsimp only [s]; rw [hsupp_hi _ h, zero_mul]
        linarith
      have hbd := cliffRhoSq_lt_bounds hhi0.le hhi hr_hi.le
      have hR1 : 0 < ‖euc4FstCLM z‖ := by linarith [hbd.1]
      have hR2 : 0 < ‖euc4SndCLM z‖ := by linarith [hbd.2.2.1]
      have hcs_le : c * s ≤ 1 / 4 := by nlinarith
      have hcs_nn : 0 ≤ c * s := mul_nonneg hc0 hs0
      have hfac1 : 0 < 1 + c * s * ((‖euc4FstCLM z‖ - 1) * ‖euc4FstCLM z‖⁻¹) := by
        have hdiv : -1 / 3 ≤ (‖euc4FstCLM z‖ - 1) * ‖euc4FstCLM z‖⁻¹ := by
          rw [le_mul_inv_iff₀ hR1]; linarith [hbd.1]
        nlinarith
      have hfac2 : 0 < 1 + c * s * ((‖euc4SndCLM z‖ - 1) * ‖euc4SndCLM z‖⁻¹) := by
        have hdiv : -1 / 3 ≤ (‖euc4SndCLM z‖ - 1) * ‖euc4SndCLM z‖⁻¹ := by
          rw [le_mul_inv_iff₀ hR2]; linarith [hbd.2.2.1]
        nlinarith
      have hz1 : euc4FstCLM (step z) =
          (1 + c * s * ((‖euc4FstCLM z‖ - 1) * ‖euc4FstCLM z‖⁻¹)) • euc4FstCLM z := by
        dsimp only [step, cliffRadField]
        rw [map_add, map_smul, map_smul]
        change euc4FstCLM z + c • (s • ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1)) = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, smul_smul, add_smul, one_smul]
      have hz2 : euc4SndCLM (step z) =
          (1 + c * s * ((‖euc4SndCLM z‖ - 1) * ‖euc4SndCLM z‖⁻¹)) • euc4SndCLM z := by
        dsimp only [step, cliffRadField]
        rw [map_add, map_smul, map_smul]
        change euc4SndCLM z + c • (s • ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2)) = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, smul_smul, add_smul, one_smul]
      have hR1' : ‖euc4FstCLM (step z)‖ = 1 + (1 + c * s) * (‖euc4FstCLM z‖ - 1) := by
        rw [hz1, norm_smul, Real.norm_of_nonneg hfac1.le]; field_simp [hR1.ne']; ring
      have hR2' : ‖euc4SndCLM (step z)‖ = 1 + (1 + c * s) * (‖euc4SndCLM z‖ - 1) := by
        rw [hz2, norm_smul, Real.norm_of_nonneg hfac2.le]; field_simp [hR2.ne']; ring
      have hinv := (cliffRadStep_invariants hlo0 hhi0 hhi hc0 hc1 hχr_bd hχd_bd hsupp_lo hsupp_hi z).2.1 hsp
      exact ⟨hinv.2, by linarith, by linarith, hinv.1⟩
  have hInd : ∀ n : ℕ, ∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ Set.range v5geomObs7BDisc,
      cliffDirPair (step^[n] z) = cliffDirPair z ∧
      ‖euc4FstCLM (step^[n] z)‖ - 1 = lam * (‖euc4FstCLM z‖ - 1) ∧
      ‖euc4SndCLM (step^[n] z)‖ - 1 = lam * (‖euc4SndCLM z‖ - 1) ∧
      cliffRhoSq (step^[n] z) = lam ^ 2 * (cliffR0 / 2) ^ 2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, zero_lt_one, fun z hz => ?_⟩
      rcases hz with ⟨x, rfl⟩
      simp [v5geomObs7BDisc, v5geomObs7BDiscMap_cliffRhoSq]
    | succ k ih =>
      obtain ⟨lam, hlam0, hlam⟩ := ih
      let sk : ℝ := χ_rad (lam ^ 2 * (cliffR0 / 2) ^ 2)
      have hsk0 : 0 ≤ sk := (hχr_bd _).1
      refine ⟨(1 + c * sk) * lam, mul_pos (by nlinarith) hlam0, fun z hz => ?_⟩
      rw [Function.iterate_succ_apply']
      obtain ⟨hdir, hf, hs, hrho⟩ := hlam z hz
      have hstep := hStepOne (step^[k] z)
      have hseq : χ_rad (cliffRhoSq (step^[k] z)) * χ_dir (cliffDirPair (step^[k] z)) = sk := by
        rw [hrho, hdir, hχd_one z hz, mul_one]
      rw [hseq] at hstep
      refine ⟨hstep.1.trans hdir, ?_, ?_, ?_⟩
      · rw [hstep.2.1, hf]; ring
      · rw [hstep.2.2.1, hs]; ring
      · rw [hstep.2.2.2, hrho]; ring
  obtain ⟨lam, hlam0, hlam⟩ := hInd N
  exact ⟨⟨lam, hlam0, fun z hz =>
    ⟨(hlam z hz).1, (hlam z hz).2.1, (hlam z hz).2.2.1, (hPush z hz).1, (hPush z hz).2⟩⟩⟩

end Obstruction7BRadialPushOut

section Obstruction7BManifold

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Manifold-Level Obstruction 7B (`v5geom_obstruction7B_manifold_breaks_pairing`)**:
On ANY `(Qv : P1APreparedStage3Output_v5 η P, hLift : SwarmCliffordModelLiftEq_v5 Qv, k : Qv.Q.S.κ)`,
the lifted smooth embedded inner-half disc `D_M := (Qv.Q.cornerChart k).chart.scaledEmbed ∘ v5geomObs7BDisc`:
1. lies inside `(Qv.Q.transverseSurface k).body.thickening` and is 100% disjoint from
   `(Qv.Q.clifford k).torus`, `(Qv.Q.torusPuncture k).framing`, `(Qv.Q.S.whitney k).core`,
   and the outer half `(Qv.capSmooth k (v5geomCapBIdx Qv k)).disc.framing '' {1/2 ≤ ‖p.1‖}`;
2. non-emptily intersects EVERY lifted Stage-1 parallel torus
   `(SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).torusMap '' modelPuncturedTorus4D`;
3. under ANY manifold lift `Φ : M → M` of a Clifford radial push-out `g` on `Set.range v5geomObs7BDisc`
   (such as `02C/02D`'s `Φ_k`), intersects `(Qv.capSmooth k (v5geomCapBIdx Qv k)).disc.core '' {1/2 ≤ ‖u‖}`
   in a **UNIQUE** point (`∃!`), admitting **NO** fixed-point-free pairing involution (`¬ ∃ inv, ...`)! -/
theorem v5geom_obstruction7B_manifold_breaks_pairing
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ)
    {g : Euc4 → Euc4} (hg : IsCliffordRadialPushOutOn g (Set.range v5geomObs7BDisc))
    {Φ : M → M}
    (hΦ_lift : ∀ z ∈ Set.range v5geomObs7BDisc,
      Φ ((Qv.Q.cornerChart k).chart.scaledEmbed z) = (Qv.Q.cornerChart k).chart.scaledEmbed (g z)) :
    let D_M : ClosedD2 → M := fun x => (Qv.Q.cornerChart k).chart.scaledEmbed (v5geomObs7BDisc x)
    let jB := v5geomCapBIdx Qv k
    Set.range D_M ⊆ (Qv.Q.transverseSurface k).body.thickening ∧
    Disjoint (Set.range D_M) (Qv.Q.clifford k).torus ∧
    Disjoint (Set.range D_M) (Set.range (Qv.Q.torusPuncture k).framing) ∧
    Disjoint (Set.range D_M) (Set.range (Qv.Q.S.whitney k).core) ∧
    Disjoint (Set.range D_M)
      ((Qv.capSmooth k jB).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∧
    (∀ (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      (Set.range D_M ∩
        ((SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).torusMap '' modelPuncturedTorus4D)).Nonempty) ∧
    (∃! p : ClosedD2 × {u : ClosedD2 // (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖},
      Φ (D_M p.1) = (Qv.capSmooth k jB).disc.core p.2.1) ∧
    (¬ ∃ inv : {p : ClosedD2 × {u : ClosedD2 // (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖} //
          Φ (D_M p.1) = (Qv.capSmooth k jB).disc.core p.2.1} →
        {p : ClosedD2 × {u : ClosedD2 // (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖} //
          Φ (D_M p.1) = (Qv.capSmooth k jB).disc.core p.2.1},
      Function.Involutive inv ∧ ∀ p, inv p ≠ p) := by
  intro D_M jB
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have hInj4 := C.scaledEmbed_injOn hR4.le
  obtain ⟨_, hSub_thick, hDisj_tor, hDisj_merB, hDisj_punc, hDisj_whit⟩ :=
    v5geom_obstruction7B_disc_clearances
  have hD_sub4 : ∀ x : ClosedD2, v5geomObs7BDisc x ∈ Metric.closedBall (0 : Euc4) 4 := fun x =>
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (v5geomObs7BDiscMap_mem_ball2 x.1))
  have hM_sub_thick : Set.range D_M ⊆ (Qv.Q.transverseSurface k).body.thickening := by
    rw [hLift.body_thickening_eq k]
    rintro _ ⟨x, rfl⟩; exact ⟨v5geomObs7BDisc x, hSub_thick ⟨x, rfl⟩, rfl⟩
  have hM_disj_tor : Disjoint (Set.range D_M) (Qv.Q.clifford k).torus := by
    rw [Set.disjoint_left, Qv.Q.clifford_torus k]
    rintro _ ⟨x, rfl⟩ ⟨w, hw, hwEq⟩
    have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v5geom_cliffordTorus_subset_ball2 hw))
    exact Set.disjoint_left.mp hDisj_tor ⟨x, rfl⟩ (hInj4 hw4 (hD_sub4 x) hwEq ▸ hw)
  have hM_disj_punc : Disjoint (Set.range D_M) (Set.range (Qv.Q.torusPuncture k).framing) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
    rw [hLift.puncture_framing_eq k p] at hp
    have hp4 : swarmModelPuncture.framing p ∈ Metric.closedBall (0 : Euc4) 4 := by
      have hrho : cliffRhoSq (swarmModelPuncture.framing p) ≤ cliffR0 ^ 2 := by
        obtain ⟨h1, h2, _⟩ := swarmModelPuncture_norms_and_dir p
        unfold cliffRhoSq; rw [h1, h2, cliffR0_sq]
        have hv := mem_closedBall_zero_iff.mp p.2.2
        have hsq : (p.2 : Euc 2) 0 ^ 2 + (p.2 : Euc 2) 1 ^ 2 ≤ 1 := by
          have h := EuclideanSpace.norm_sq_eq (p.2 : Euc 2); rw [Fin.sum_univ_two] at h
          simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith [norm_nonneg (p.2 : Euc 2)]
        nlinarith
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hrho).2.2.2.2)
    exact Set.disjoint_left.mp hDisj_punc ⟨x, rfl⟩ (hInj4 hp4 (hD_sub4 x) hp ▸ ⟨p, rfl⟩)
  have hM_disj_whit : Disjoint (Set.range D_M) (Set.range (Qv.Q.S.whitney k).core) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hW
    have hmem : D_M x ∈ Set.range (Qv.Q.S.whitney k).core ∩
        ((Qv.Q.transverseSurface k).body.thickening ∪ Set.range (Qv.Q.torusPuncture k).framing) :=
      ⟨hW, Or.inl (hM_sub_thick ⟨x, rfl⟩)⟩
    rcases Qv.body_own_whitney_model k hmem with ⟨w, ⟨hwQ, hw4⟩, hwEq⟩
    exact Set.disjoint_left.mp hDisj_whit ⟨x, rfl⟩ (hInj4 hw4 (hD_sub4 x) hwEq ▸ hwQ)
  have hM_disj_outerB : Disjoint (Set.range D_M)
      ((Qv.capSmooth k jB).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨p, hp, hpEq⟩
    have hfr : (Qv.capSmooth k jB).disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p) :=
      (congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k jB)) p).trans (Qv.capB_matches_model_collar k p hp)
    rw [hfr] at hpEq
    exact Set.disjoint_left.mp hDisj_merB ⟨x, rfl⟩
      (hInj4 (Metric.ball_subset_closedBall (swarmModelMeridianB_subset_ball4 p)) (hD_sub4 x) hpEq ▸ ⟨p, rfl⟩)
  have hM_hits_par : ∀ (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      (Set.range D_M ∩
        ((SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).torusMap '' modelPuncturedTorus4D)).Nonempty := by
    intro sgn α ρ hα hρ0 hρ
    obtain ⟨w, ⟨x, rfl⟩, ⟨z, hz, hzEq⟩⟩ := v5geom_obstruction7B_hits_every_parTorus sgn hα hρ0 hρ
    refine ⟨D_M x, ⟨x, rfl⟩, ⟨z, hz, ?_⟩⟩
    change C.scaledEmbed (swarmParTorusMap sgn α ρ z) = C.scaledEmbed (v5geomObs7BDisc x)
    rw [hzEq]
  -- Unique hit of `Φ ∘ D_M` with `(Qv.capSmooth k jB).disc.core '' {1/2 ≤ ‖u‖}`:
  obtain ⟨⟨⟨x0, u0⟩, hHit0, hUniq0⟩, hBds0, _⟩ := v5geom_obstruction7B_radialPushOut_unique_hit hg
  have hcore_eq : ∀ u : ClosedD2, (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ →
      (Qv.capSmooth k jB).disc.core u = C.scaledEmbed (swarmModelMeridianB.core u) := fun u hu => by
    have h1 := congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k jB)) (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact h1.trans (Qv.capB_matches_model_collar k (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu)
  have hg_sub4 : ∀ x : ClosedD2, g (v5geomObs7BDisc x) ∈ Metric.closedBall (0 : Euc4) 4 := by
    intro x
    obtain ⟨_, _, _, _, hlt⟩ := hg.exists_scale.choose_spec.2 _ ⟨x, rfl⟩
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (cliffRhoSq_lt_bounds (by linarith [cliffR0_pos]) (by linarith [cliffR0_lt_16]) hlt.le).2.2.2.2)
  have hEq_iff : ∀ (x : ClosedD2) (u : {u : ClosedD2 // (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖}),
      Φ (D_M x) = (Qv.capSmooth k jB).disc.core u.1 ↔
        g (v5geomObs7BDisc x) = swarmModelMeridianB.core u.1 := by
    intro x u
    rw [hΦ_lift _ ⟨x, rfl⟩, hcore_eq u.1 u.2]
    constructor
    · intro hEq
      exact hInj4 (hg_sub4 x)
        (Metric.ball_subset_closedBall (swarmModelMeridianB_subset_ball4 (u.1, ⟨0, mem_closedBall_self zero_le_one⟩)))
        hEq
    · intro hEq; rw [hEq]
  have hu0_ge : (1 / 2 : ℝ) ≤ ‖(u0 : Euc 2)‖ := (hBds0 (x0, u0) hHit0).2.1.le
  have hExU_M : ∃! p : ClosedD2 × {u : ClosedD2 // (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖},
      Φ (D_M p.1) = (Qv.capSmooth k jB).disc.core p.2.1 := by
    refine ⟨(x0, ⟨u0, hu0_ge⟩), (hEq_iff x0 ⟨u0, hu0_ge⟩).mpr hHit0, fun p hp => ?_⟩
    have h := hUniq0 (p.1, p.2.1) ((hEq_iff p.1 p.2).mp hp)
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext h1 (Subtype.ext h2)
  exact ⟨hM_sub_thick, hM_disj_tor, hM_disj_punc, hM_disj_whit, hM_disj_outerB, hM_hits_par, hExU_M,
    v5geom_obstruction7B_no_fixedPointFree_involution_of_existsUnique hExU_M⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **Literal `SwarmV5.SwarmFilledPairing` Impossibility Corollary (`v5geom_obstruction7B_no_swarmFilledPairing`)**:
Any pushed disc/cap pair whose coincidence set has `∃!` can NEVER inhabit `SwarmV5.SwarmFilledPairing`! -/
theorem v5geom_obstruction7B_no_swarmFilledPairing
    (η : ControlRadius) (Z : Set M) (f g : C(ClosedD2, M))
    (S : Set (ClosedD2 × ClosedD2)) (sgn : ClosedD2 × ClosedD2 → ℤ)
    (hU : ∃! p : ClosedD2 × ClosedD2, p ∈ S) :
    ¬ Nonempty (SwarmV5.SwarmFilledPairing r η Z f g S sgn) := by
  rintro ⟨P⟩
  exact v5geom_obstruction7B_no_fixedPointFree_involution_of_existsUnique hU ⟨P.inv, P.involutive, P.no_fixed⟩

end Obstruction7BManifold

end SwarmV5Geom

end Poincare4DModern.Core
