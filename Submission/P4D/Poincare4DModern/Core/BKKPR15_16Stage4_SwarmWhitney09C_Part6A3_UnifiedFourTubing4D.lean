import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6A2_Sym35AndRawMeridians4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_CapsAndClause64D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 09C (Part 6A3) — Unified `S.κ × Fin 4` Confined Meridian Tubing & Symmetric Spheres

Runs ONE unified `ℕ`-induction over `S.κ × Fin 4` (`0 = rawMerA`, `1 = rawMerB`,
`2 = symRawMerA`, `3 = symRawMerB`) via `swarmW12_tube_single_meridian_confined`, placing ALL
`Whitney` framings, ALL `swarmW09CSymCoreUnivBox` cores, and ALL `swarmW09CSymRibUnivBox` ribbon
boxes into `E_base`, and ALL `Whitney` outer bands (`7/16 ≤ ‖p.1‖`) into `Z_av`.

Exports:
1. `SwarmW09CUnifiedFourTubing QNF` + `swarmW09C_exists_unifiedFourTubing QNF` — globally
   mutually transverse 4-family confined tubing with `p1aFineStage3Radius` envelopes, full Clause 6
   pairing + `bodyObstacle_v4`-avoiding filling discs, and complete clearance from all collars,
   Whitney bands, `symCoreUnivBox`, and `symRibUnivBox`.
2. `SwarmW09CAuxSymSphereFamily QNF T ε` + `swarmW09C_build_auxSymSpheres` — for ANY choice of
   `0 < ε k ≤ 1 / 64`, produces everywhere-regular `SwarmW13SymContractionSphere`s whose model
   zones are 100% disjoint from all canonical meridians, all foreign spheres, their own caps,
   all `bodyObstacle_v4`, all collars, all Whitney bands, and all Whitney cores EXCEPT the single
   unique transverse hit `(x_sym k, symHitPole)` on `W_k`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section SymUniversalBoxes

/-- Universal compact ribbon box in `Euc4` containing BOTH `K_rib` pushoff supports (Part 1C) AND
BOTH ribbon filling homotopy boxes (Part 1D) for Cap A and Cap B, 100% disjoint from
`PlaneA ∪ PlaneB`, `ModelWhitneyQuarter`, `outerCollar`, `rawMeridianA/B`, and `body ∪ puncture`! -/
def swarmW09CSymRibUnivBox : Set Euc4 :=
  Metric.closedBall (0 : Euc4) 2 ∩
    ({z : Euc4 | z 0 ≤ -1 / 4 ∧ z 2 ≤ -5 / 64} ∪ {z : Euc4 | z 2 ≤ -1 / 4 ∧ z 0 ≤ -5 / 64})

lemma swarmW09C_isCompact_symRibUnivBox : IsCompact swarmW09CSymRibUnivBox := by
  refine (isCompact_closedBall (0 : Euc4) 2).inter_right ?_
  have hc : ∀ i : Fin 4, Continuous (fun z : Euc4 => z i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact ((isClosed_le (hc 0) continuous_const).inter (isClosed_le (hc 2) continuous_const)).union
    ((isClosed_le (hc 2) continuous_const).inter (isClosed_le (hc 0) continuous_const))

lemma swarmW09C_symRibUnivBox_subset_closedBall2 :
    swarmW09CSymRibUnivBox ⊆ Metric.closedBall (0 : Euc4) 2 := Set.inter_subset_left

lemma swarmW09C_symRibUnivBox_disj_planes :
    Disjoint swarmW09CSymRibUnivBox (DiffTop.PlaneA ∪ DiffTop.PlaneB) := by
  rw [Set.disjoint_left]
  rintro z ⟨_, ⟨h0, h2⟩ | ⟨h2, h0⟩⟩ (⟨hz2, _⟩ | ⟨hz0, _⟩) <;> linarith

lemma swarmW09C_rawMerA_coord2_pos (p : StandardHandle) :
    (0 : ℝ) < (swarmModelMeridianA.framing p) 2 := by
  have hw0 : |(p.2 : Euc 2) 0 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hsh : |swarmShiftAngle ((p.2 : Euc 2) 0 / 8)| ≤ 1 / 3 := by
    unfold swarmShiftAngle
    have hs := Real.abs_sin_le_abs.trans hw0
    have h1 := abs_le.mp hw0; have h2 := abs_le.mp hs
    rw [abs_le]; constructor <;> linarith
  have hcos_sh : (1 / 2 : ℝ) < Real.cos (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := swarmShiftAngle ((p.2 : Euc 2) 0 / 8))
    have hsq : swarmShiftAngle ((p.2 : Euc 2) 0 / 8) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (swarmShiftAngle ((p.2 : Euc 2) 0 / 8))]
    linarith
  have hrad : (0 : ℝ) < 1 + (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by
    have hc := (abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))).1
    have hs := (abs_le.mp (Real.abs_sin_le_abs.trans hw1)).2
    linarith
  change (0 : ℝ) < (swarmMeridianAExt (handleToEuc4 p)) 2
  unfold swarmMeridianAExt
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
  change (0 : ℝ) < ((1 + (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) •
    rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0) 0
  simp only [PiLp.smul_apply, smul_eq_mul, rotAngle2D, torusBaseE0, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
  positivity

lemma swarmW09C_rawMerB_coord0_pos (p : StandardHandle) :
    (0 : ℝ) < (swarmModelMeridianB.framing p) 0 := by
  have hw0 : |(p.2 : Euc 2) 0 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hsh : |swarmShiftAngle ((p.2 : Euc 2) 0 / 8)| ≤ 1 / 3 := by
    unfold swarmShiftAngle
    have hs := Real.abs_sin_le_abs.trans hw0
    have h1 := abs_le.mp hw0; have h2 := abs_le.mp hs
    rw [abs_le]; constructor <;> linarith
  have hcos_sh : (1 / 2 : ℝ) < Real.cos (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := swarmShiftAngle ((p.2 : Euc 2) 0 / 8))
    have hsq : swarmShiftAngle ((p.2 : Euc 2) 0 / 8) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (swarmShiftAngle ((p.2 : Euc 2) 0 / 8))]
    linarith
  have hrad : (0 : ℝ) < 1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by
    have hc := (abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))).2
    have hs := (abs_le.mp (Real.abs_sin_le_abs.trans hw1)).2
    linarith
  change (0 : ℝ) < (swarmMeridianBExt (handleToEuc4 p)) 0
  unfold swarmMeridianBExt
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
  change (0 : ℝ) < ((1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) •
    rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0) 0
  simp only [PiLp.smul_apply, smul_eq_mul, rotAngle2D, torusBaseE0, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
  positivity

lemma swarmW09C_sym35_symRibUnivBox_disj_rawMeridians {z : Euc4}
    (hz : z ∈ swarmW09CSymRibUnivBox) :
    swarmW09CSymScale35 • z ∉ Set.range swarmModelMeridianA.framing ∧
    swarmW09CSymScale35 • z ∉ Set.range swarmModelMeridianB.framing := by
  have hz0 : z 0 ≤ -5 / 64 := by rcases hz.2 with ⟨h0, _⟩ | ⟨_, h0⟩ <;> linarith
  have hz2 : z 2 ≤ -5 / 64 := by rcases hz.2 with ⟨_, h2⟩ | ⟨h2, _⟩ <;> linarith
  constructor
  · rintro ⟨p, hp⟩
    have hpos := swarmW09C_rawMerA_coord2_pos p
    have heq := congrArg (fun v : Euc4 => v 2) hp
    simp only [PiLp.smul_apply, smul_eq_mul, swarmW09CSymScale35] at heq
    linarith
  · rintro ⟨p, hp⟩
    have hpos := swarmW09C_rawMerB_coord0_pos p
    have heq := congrArg (fun v : Euc4 => v 0) hp
    simp only [PiLp.smul_apply, smul_eq_mul, swarmW09CSymScale35] at heq
    linarith

lemma swarmW09C_sym35_symRibUnivBox_not_mem_thickening {ε_c r_e : ℝ}
    (hε_c0 : 0 < ε_c) (hε_c1 : ε_c ≤ 1 / 64) (hr : r_e < ε_c / 30)
    {z : Euc4} (hz2 : z ∈ Metric.ball (0 : Euc4) 2) (hz : z ∈ swarmW09CSymRibUnivBox) :
    close2CornerEmbedUnit true (ε_c • (swarmW09CSymScale35 • z)) ∉
      Metric.thickening r_e parabLensBdry4D := by
  intro hth
  have hbox := swarmW09C_sym35_thickening_box hε_c0 hε_c1 hr hz2 hth
  rcases hz.2 with ⟨h0, h2⟩ | ⟨h2, h0⟩
  · rcases hbox.2.2 with ⟨h0', _⟩ | ⟨_, h0'⟩
    · have := abs_lt.mp h0'; linarith
    · linarith
  · rcases hbox.2.2 with ⟨_, h2'⟩ | ⟨h2', _⟩
    · linarith
    · have := abs_lt.mp h2'; linarith

/-- **Model-vs-Own-Caps Disjointness (Cap A)**: for `0 < ε ≤ 1/64`, `0 ≤ η ≤ 1/128`, `‖w‖ ≤ 1`,
and `1/128 < symRadSqA q.1`, `symModel ε η (q.1, w)` NEVER equals `symFlatMeridianA (1/16) p`
for any `p : StandardHandle` with `‖(p.1 : Euc 2)‖ ^ 2 ≤ 1 / 2`! -/
lemma swarmW09C_symModel_disj_symFlatMerA_half {ε η : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 128)
    (q : SphereS2) {w : Euc 2} (hw : ‖w‖ ≤ 1)
    (hA : 1 / 128 < symRadSqA q.1) (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ ^ 2 ≤ 1 / 2) :
    symModel ε η (q.1, w) ≠ symFlatMeridianA swarmW09CSymEtaM p := by
  intro hEq
  have hsqS := sphereS2_coord_sq_sum q
  have hdiff := swarmW09C_symModel_coord_diff (ε := ε) hη0 q hw
  have hpu : (p.1 : Euc 2) 0 ^ 2 + (p.1 : Euc 2) 1 ^ 2 ≤ 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hp
    simpa only [Real.norm_eq_abs, sq_abs] using hp
  have hz0_eq : symModel ε η (q.1, w) 0 = (1 / 8 : ℝ) * (p.1 : Euc 2) 0 := by
    rw [hEq]; rfl
  have hz1_eq : symModel ε η (q.1, w) 1 = (1 / 8 : ℝ) * (p.1 : Euc 2) 1 := by
    rw [hEq]; rfl
  have hz01_sq : symModel ε η (q.1, w) 0 ^ 2 + symModel ε η (q.1, w) 1 ^ 2 ≤ 1 / 128 := by
    rw [hz0_eq, hz1_eq]; nlinarith
  have hz0_abs : |symModel ε η (q.1, w) 0| ≤ 1 / 8 := by
    have : symModel ε η (q.1, w) 0 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (symModel ε η (q.1, w) 1)]
    rw [← sq_abs (symModel ε η (q.1, w) 0)] at this
    nlinarith only [this, abs_nonneg (symModel ε η (q.1, w) 0)]
  have hz1_abs : |symModel ε η (q.1, w) 1| ≤ 1 / 8 := by
    have : symModel ε η (q.1, w) 1 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (symModel ε η (q.1, w) 0)]
    rw [← sq_abs (symModel ε η (q.1, w) 1)] at this
    nlinarith only [this, abs_nonneg (symModel ε η (q.1, w) 1)]
  by_cases hq1_ge : 7 / 8 ≤ |q.1 1|
  · have hcap := symModel_eq_capA (ε := ε) (η := η) q w hq1_ge
    have hc0 : symModel ε η (q.1, w) 0 = q.1 0 := by rw [hcap]; rfl
    have hc1 : symModel ε η (q.1, w) 1 = q.1 2 := by rw [hcap]; rfl
    have haxA : symAxisA (q.1 1) = 0 := by simp [symAxisA, symB2_eq_one hq1_ge]
    have hrad : symRadSqA q.1 = q.1 0 ^ 2 + q.1 2 ^ 2 := by simp [symRadSqA, haxA]
    rw [hc0, hc1] at hz01_sq; linarith
  · push Not at hq1_ge
    have hc0 : |symCore ε q.1 0| ≤ 19 / 128 := by
      have d0 := abs_le.mp ((hdiff 0).1.trans (by linarith : 3 * η ≤ 3 / 128))
      have a0 := abs_le.mp hz0_abs; rw [abs_le]; constructor <;> linarith
    have hc1 : |symCore ε q.1 1| ≤ 9 / 64 := by
      have d1 := abs_le.mp (((hdiff 1).2 (Or.inl rfl)).trans (by linarith : 2 * η ≤ 1 / 64))
      have a1 := abs_le.mp hz1_abs; rw [abs_le]; constructor <;> linarith
    have hq2_le : |q.1 2| ≤ 13 / 16 := by
      by_contra hgt; push Not at hgt
      have h0eq : symCore ε q.1 0 = -1 := by simp [symCore, symB1_eq_one hgt.le]
      rw [h0eq] at hc0; norm_num at hc0
    have hq2_abs : |q.1 2| ≤ 9 / 64 := by
      have : symCore ε q.1 1 = q.1 2 := by simp [symCore, symB2_eq_zero hq2_le]
      rwa [this] at hc1
    have hq0_abs : |q.1 0| ≤ 19 / 128 := by
      have : symCore ε q.1 0 = q.1 0 := by simp [symCore, symB1_eq_zero (by linarith : |q.1 2| ≤ 3 / 4)]
      rwa [this] at hc0
    have s0 : q.1 0 ^ 2 ≤ (19 / 128 : ℝ) ^ 2 := by
      rw [← sq_abs (q.1 0)]; nlinarith only [hq0_abs, abs_nonneg (q.1 0)]
    have s2 : q.1 2 ^ 2 ≤ (9 / 64 : ℝ) ^ 2 := by
      rw [← sq_abs (q.1 2)]; nlinarith only [hq2_abs, abs_nonneg (q.1 2)]
    have s1 : (7 / 8 : ℝ) ^ 2 < q.1 1 ^ 2 := by linarith
    rw [← sq_abs (q.1 1)] at s1
    nlinarith only [s1, hq1_ge, abs_nonneg (q.1 1)]

/-- **Model-vs-Own-Caps Disjointness (Cap B)**: symmetric twin for `symFlatMeridianB (1/16)`. -/
lemma swarmW09C_symModel_disj_symFlatMerB_half {ε η : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 128)
    (q : SphereS2) {w : Euc 2} (hw : ‖w‖ ≤ 1)
    (hB : 1 / 128 < symRadSqB q.1) (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ ^ 2 ≤ 1 / 2) :
    symModel ε η (q.1, w) ≠ symFlatMeridianB swarmW09CSymEtaM p := by
  intro hEq
  have hsqS := sphereS2_coord_sq_sum q
  have hdiff := swarmW09C_symModel_coord_diff (ε := ε) hη0 q hw
  have hpu : (p.1 : Euc 2) 0 ^ 2 + (p.1 : Euc 2) 1 ^ 2 ≤ 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hp
    simpa only [Real.norm_eq_abs, sq_abs] using hp
  have hz2_eq : symModel ε η (q.1, w) 2 = (1 / 8 : ℝ) * (p.1 : Euc 2) 0 := by
    rw [hEq]; rfl
  have hz3_eq : symModel ε η (q.1, w) 3 = (1 / 8 : ℝ) * (p.1 : Euc 2) 1 := by
    rw [hEq]; rfl
  have hz23_sq : symModel ε η (q.1, w) 2 ^ 2 + symModel ε η (q.1, w) 3 ^ 2 ≤ 1 / 128 := by
    rw [hz2_eq, hz3_eq]; nlinarith
  have hz2_abs : |symModel ε η (q.1, w) 2| ≤ 1 / 8 := by
    have : symModel ε η (q.1, w) 2 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (symModel ε η (q.1, w) 3)]
    rw [← sq_abs (symModel ε η (q.1, w) 2)] at this
    nlinarith only [this, abs_nonneg (symModel ε η (q.1, w) 2)]
  have hz3_abs : |symModel ε η (q.1, w) 3| ≤ 1 / 8 := by
    have : symModel ε η (q.1, w) 3 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (symModel ε η (q.1, w) 2)]
    rw [← sq_abs (symModel ε η (q.1, w) 3)] at this
    nlinarith only [this, abs_nonneg (symModel ε η (q.1, w) 3)]
  by_cases hq2_ge : 7 / 8 ≤ |q.1 2|
  · have hcap := symModel_eq_capB (ε := ε) (η := η) q w hq2_ge
    have hc2 : symModel ε η (q.1, w) 2 = q.1 0 := by rw [hcap]; rfl
    have hc3 : symModel ε η (q.1, w) 3 = q.1 1 := by rw [hcap]; rfl
    have haxB : symAxisB (q.1 2) = 0 := by simp [symAxisB, symB2_eq_one hq2_ge]
    have hrad : symRadSqB q.1 = q.1 0 ^ 2 + q.1 1 ^ 2 := by simp [symRadSqB, haxB]
    rw [hc2, hc3] at hz23_sq; linarith
  · push Not at hq2_ge
    have hc2 : |symCore ε q.1 2| ≤ 19 / 128 := by
      have d2 := abs_le.mp ((hdiff 2).1.trans (by linarith : 3 * η ≤ 3 / 128))
      have a2 := abs_le.mp hz2_abs; rw [abs_le]; constructor <;> linarith
    have hc3 : |symCore ε q.1 3| ≤ 9 / 64 := by
      have d3 := abs_le.mp (((hdiff 3).2 (Or.inr rfl)).trans (by linarith : 2 * η ≤ 1 / 64))
      have a3 := abs_le.mp hz3_abs; rw [abs_le]; constructor <;> linarith
    have hq1_le : |q.1 1| ≤ 13 / 16 := by
      by_contra hgt; push Not at hgt
      have h2eq : symCore ε q.1 2 = -1 := by simp [symCore, symB1_eq_one hgt.le]
      rw [h2eq] at hc2; norm_num at hc2
    have hq1_abs : |q.1 1| ≤ 9 / 64 := by
      have : symCore ε q.1 3 = q.1 1 := by simp [symCore, symB2_eq_zero hq1_le]
      rwa [this] at hc3
    have hq0_abs : |q.1 0| ≤ 19 / 128 := by
      have : symCore ε q.1 2 = q.1 0 := by simp [symCore, symB1_eq_zero (by linarith : |q.1 1| ≤ 3 / 4)]
      rwa [this] at hc2
    have s0 : q.1 0 ^ 2 ≤ (19 / 128 : ℝ) ^ 2 := by
      rw [← sq_abs (q.1 0)]; nlinarith only [hq0_abs, abs_nonneg (q.1 0)]
    have s1 : q.1 1 ^ 2 ≤ (9 / 64 : ℝ) ^ 2 := by
      rw [← sq_abs (q.1 1)]; nlinarith only [hq1_abs, abs_nonneg (q.1 1)]
    have s2 : (7 / 8 : ℝ) ^ 2 < q.1 2 ^ 2 := by linarith
    rw [← sq_abs (q.1 2)] at s2
    nlinarith only [s2, hq2_ge, abs_nonneg (q.1 2)]

end SymUniversalBoxes

section PrivateHelpers

private lemma p6a3_finset_fold_min_pos {α : Type*} [Fintype α] (ε₀ : ℝ) (f : α → ℝ)
    (hε₀ : 0 < ε₀) (hf : ∀ i, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ∀ i, ε ≤ f i := by
  classical
  have hgen : ∀ s : Finset α,
      0 < s.fold min ε₀ f ∧ s.fold min ε₀ f ≤ ε₀ ∧ ∀ i ∈ s, s.fold min ε₀ f ≤ f i := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp [hε₀]
    · intro a s ha ⟨hpos, hle0, hles⟩
      rw [Finset.fold_insert ha]
      refine ⟨lt_min (hf a) hpos, (min_le_right _ _).trans hle0, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hles i his)
  obtain ⟨h1, h2, h3⟩ := hgen Finset.univ
  exact ⟨Finset.univ.fold min ε₀ f, h1, h2, fun i => h3 i (Finset.mem_univ i)⟩

private lemma p6a3_locallyFinite_reindex {X α β : Type*} [TopologicalSpace X]
    {U : β → Set X} (hU : LocallyFinite U) {f : α → β} (hfib : ∀ b, {a : α | f a = b}.Finite) :
    LocallyFinite (fun a : α => U (f a)) := fun x => by
  obtain ⟨V, hV, hfin⟩ := hU x
  refine ⟨V, hV, (hfin.biUnion fun b _ => hfib b).subset ?_⟩
  intro a ha
  exact Set.mem_iUnion₂.mpr ⟨f a, ha, rfl⟩

private lemma p6a3_append_point_discs {N : ℕ} (E : Fin N → EmbeddedDisc2D)
    (hE_sub : ∀ r, (E r).disc ⊆ OpenD2)
    (hE_pw : Pairwise fun r₁ r₂ => Disjoint (E r₁).disc (E r₂).disc)
    {p₁ p₂ : Euc 2} (hp₁_E : ∀ r, p₁ ∉ (E r).disc) (hp₂_E : ∀ r, p₂ ∉ (E r).disc)
    {Q : Set (Euc 2)} (hQ_fin : Q.Finite) (hQ_open : Q ⊆ OpenD2)
    (hQ_E : ∀ q ∈ Q, ∀ r, q ∉ (E r).disc) (hp₁_Q : p₁ ∉ Q) (hp₂_Q : p₂ ∉ Q) :
    ∃ (M_q : ℕ) (D_obs : Fin (N + M_q) → EmbeddedDisc2D),
      (∀ r, (D_obs r).disc ⊆ OpenD2) ∧
      (Pairwise fun r₁ r₂ => Disjoint (D_obs r₁).disc (D_obs r₂).disc) ∧
      (∀ r, p₁ ∉ (D_obs r).disc ∧ p₂ ∉ (D_obs r).disc) ∧
      (∀ r : Fin N, (E r).disc ⊆ (D_obs (Fin.castAdd M_q r)).disc) ∧
      (∀ q ∈ Q, ∃ r : Fin (N + M_q), q ∈ (D_obs r).disc) := by
  classical
  let _ : Fintype Q := hQ_fin.fintype
  let M_q := Fintype.card Q
  let eqQ : Fin M_q ≃ Q := (Fintype.equivFin Q).symm
  have hE_cl : IsClosed (⋃ r : Fin N, (E r).disc) :=
    isClosed_iUnion_of_finite fun r =>
      ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
        ((E r).cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))).isClosed
  let U_safe : Set (Euc 2) := OpenD2 ∩ (⋃ r : Fin N, (E r).disc)ᶜ ∩ ({p₁, p₂} : Set (Euc 2))ᶜ
  have hUs_open : IsOpen U_safe :=
    (Metric.isOpen_ball.inter hE_cl.isOpen_compl).inter
      ((isClosed_singleton.union isClosed_singleton).isOpen_compl)
  have hrad_each : ∀ j : Fin M_q, ∃ r > 0, Metric.closedBall (eqQ j).1 r ⊆ U_safe := fun j => by
    have hj_mem : (eqQ j).1 ∈ U_safe := ⟨⟨hQ_open (eqQ j).2, fun h => by
      obtain ⟨r, hr⟩ := mem_iUnion.mp h; exact hQ_E _ (eqQ j).2 r hr⟩,
      fun h => by rcases h with h | h <;> [exact hp₁_Q (h ▸ (eqQ j).2); exact hp₂_Q (h ▸ (eqQ j).2)]⟩
    obtain ⟨r0, hr0, hr0_sub⟩ := Metric.isOpen_iff.mp hUs_open (eqQ j).1 hj_mem
    exact ⟨r0 / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hr0_sub⟩
  choose rad hrad_pos hrad_sub using hrad_each
  let sepFn : Fin M_q × Fin M_q → ℝ := fun p =>
    if p.1 = p.2 then 1 else dist (eqQ p.1).1 (eqQ p.2).1 / 3
  have hsep_pos : ∀ p, 0 < sepFn p := fun p => by
    dsimp only [sepFn]; split_ifs with h
    · exact zero_lt_one
    · exact div_pos (dist_pos.mpr fun heq => h (eqQ.injective (Subtype.ext heq))) (by norm_num)
  obtain ⟨r_sep, hr_sep_pos, _, hr_sep_le⟩ := p6a3_finset_fold_min_pos 1 sepFn zero_lt_one hsep_pos
  obtain ⟨r_u, hr_u_pos, hr_u_le_sep, hr_u_le_rad⟩ :=
    p6a3_finset_fold_min_pos r_sep rad hr_sep_pos hrad_pos
  let ballDisc : Fin M_q → EmbeddedDisc2D := fun j =>
    EmbeddedDisc2D.ofGlobalDiffeoEllipse (Homeomorph.refl (Euc 2)) contDiff_id contDiff_id
      (eqQ j).1 hr_u_pos hr_u_pos
  have hball_eq : ∀ j : Fin M_q, (ballDisc j).disc = Metric.closedBall (eqQ j).1 r_u := fun j => by
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      change ‖(eqQ j).1 + WithLp.toLp 2 ![r_u * u 0, r_u * u 1] - (eqQ j).1‖ ≤ r_u
      rw [add_sub_cancel_left]
      have hvec : (WithLp.toLp 2 ![r_u * u 0, r_u * u 1] : Euc 2) = r_u • u := by
        ext i; fin_cases i <;> simp
      rw [hvec, norm_smul, Real.norm_of_nonneg hr_u_pos.le]
      nlinarith [mem_closedBall_zero_iff.mp hu]
    · intro hx
      refine ⟨r_u⁻¹ • (x - (eqQ j).1), mem_closedBall_zero_iff.mpr ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_u_pos.le), inv_mul_eq_div,
          div_le_one hr_u_pos]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      · change (eqQ j).1 + WithLp.toLp 2 ![r_u * (r_u⁻¹ * (x - (eqQ j).1) 0),
          r_u * (r_u⁻¹ * (x - (eqQ j).1) 1)] = x
        ext i; fin_cases i <;> simp [← mul_assoc, mul_inv_cancel₀ hr_u_pos.ne']
  let D_obs : Fin (N + M_q) → EmbeddedDisc2D := Fin.addCases E ballDisc
  have hball_safe : ∀ j : Fin M_q, (ballDisc j).disc ⊆ U_safe := fun j => by
    rw [hball_eq j]; exact (Metric.closedBall_subset_closedBall (hr_u_le_rad j)).trans (hrad_sub j)
  refine ⟨M_q, D_obs, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · simp only [D_obs, Fin.addCases_left]; exact hE_sub i
    · simp only [D_obs, Fin.addCases_right]; exact fun x hx => (hball_safe j hx).1.1
  · intro r₁ r₂ hne
    refine Fin.addCases (fun i₁ => Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) r₂)
      (fun j₁ => Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) r₂) r₁ hne
    · intro h; simp only [D_obs, Fin.addCases_left]
      exact hE_pw (fun he => h (by subst he; rfl))
    · intro _; simp only [D_obs, Fin.addCases_left, Fin.addCases_right]
      exact Set.disjoint_left.mpr fun x h1 h2 => (hball_safe j₂ h2).1.2 (mem_iUnion.mpr ⟨i₁, h1⟩)
    · intro _; simp only [D_obs, Fin.addCases_left, Fin.addCases_right]
      exact Set.disjoint_left.mpr fun x h1 h2 => (hball_safe j₁ h1).1.2 (mem_iUnion.mpr ⟨i₂, h2⟩)
    · intro h; simp only [D_obs, Fin.addCases_right]; rw [hball_eq j₁, hball_eq j₂]
      have hne' : j₁ ≠ j₂ := fun he => h (by subst he; rfl)
      rw [Set.disjoint_left]; intro x hx1 hx2
      have hd := dist_triangle (eqQ j₁).1 x (eqQ j₂).1
      rw [dist_comm (eqQ j₁).1 x] at hd
      have h1 : dist x (eqQ j₁).1 ≤ r_u := Metric.mem_closedBall.mp hx1
      have h2 : dist x (eqQ j₂).1 ≤ r_u := Metric.mem_closedBall.mp hx2
      have h3 : r_u ≤ dist (eqQ j₁).1 (eqQ j₂).1 / 3 := by
        have := hr_u_le_sep.trans (hr_sep_le (j₁, j₂))
        simpa [sepFn, hne'] using this
      have hpos : 0 < dist (eqQ j₁).1 (eqQ j₂).1 :=
        dist_pos.mpr fun heq => hne' (eqQ.injective (Subtype.ext heq))
      linarith
  · intro r; refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · simp only [D_obs, Fin.addCases_left]; exact ⟨hp₁_E i, hp₂_E i⟩
    · simp only [D_obs, Fin.addCases_right]
      exact ⟨fun h => (hball_safe j h).2 (Or.inl rfl), fun h => (hball_safe j h).2 (Or.inr rfl)⟩
  · intro r; simp only [D_obs, Fin.addCases_left]; exact subset_rfl
  · intro q hq; refine ⟨Fin.natAdd N (eqQ.symm ⟨q, hq⟩), ?_⟩
    simp only [D_obs, Fin.addCases_right, hball_eq, Equiv.apply_symm_apply]
    exact Metric.mem_closedBall_self hr_u_pos.le

private lemma p6a3_countable_of_pairwise_disjoint_charts
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} (C : κ → SmoothChart4D M K)
    (hpw : Pairwise fun k l => Disjoint (C k).imgBall (C l).imgBall) :
    Countable κ := by
  have hne : ∀ k, ((C k).imgOpenBall).Nonempty := fun k =>
    ⟨(C k).e.symm (C k).center, (C k).center, Metric.mem_ball_self (C k).radius_pos, rfl⟩
  have hsub : ∀ k, (C k).imgOpenBall ⊆ (C k).imgBall := fun k =>
    Set.image_mono Metric.ball_subset_closedBall
  have hopen : ∀ k, IsOpen ((C k).imgOpenBall) := fun k => by
    have heq : (C k).imgOpenBall = (C k).e.source ∩ (C k).e ⁻¹' Metric.ball (C k).center (C k).radius := by
      ext m; constructor
      · rintro ⟨z, hz, rfl⟩
        have hzt : z ∈ (C k).e.target := (C k).closedBall_subset_target (Metric.ball_subset_closedBall hz)
        exact ⟨(C k).e.map_target hzt, by
          change (C k).e ((C k).e.symm z) ∈ Metric.ball (C k).center (C k).radius
          rwa [(C k).e.right_inv hzt]⟩
      · rintro ⟨hms, hmb⟩; exact ⟨(C k).e m, hmb, (C k).e.left_inv hms⟩
    rw [heq]
    exact (C k).e.continuousOn.isOpen_inter_preimage (C k).e.open_source Metric.isOpen_ball
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense M
  have hpick : ∀ k : κ, ∃ d : D, d.1 ∈ (C k).imgOpenBall := fun k => by
    obtain ⟨d, hdB, hdD⟩ := hD_dense.inter_open_nonempty _ (hopen k) (hne k)
    exact ⟨⟨d, hdD⟩, hdB⟩
  choose f hf using hpick
  have hfinj : Function.Injective f := fun k l h => by
    by_contra hkl
    exact Set.disjoint_left.mp (hpw hkl) (hsub k (hf k)) (hsub l (h ▸ hf l))
  have : Countable D := hD_cnt.to_subtype
  exact hfinj.countable

private theorem p6a3_clause6_distinct
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M}
    (orient : SmoothOrientation4D M) (η_fill : ControlRadius) (Obs : Set M)
    (G₁ G₂ : CInfFramedSphere M K) (v₁ v₂ : ClosedD2)
    (u₀₁ u₀₂ u_g1 u_g2 : SphereS2) (flip₁ flip₂ : Bool)
    {ρ₁ ρ₂ δ_pole₁ δ_pole₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₁_half : ρ₁ < 1 / 2)
    (hρ₂ : 0 < ρ₂) (hρ₂_half : ρ₂ < 1 / 2)
    (hδ₁ : 0 < δ_pole₁) (hδ₂ : 0 < δ_pole₂)
    (hρ₁_sm : ρ₁ < δ_pole₁ / 2) (hρ₂_sm : ρ₂ < δ_pole₂ / 2)
    (f g : C(ClosedD2, M)) (fMap gMap : Euc 2 → M)
    (hf_in : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ₁) →
      f x = G₁.parallelPushoff v₁ (swarmW12SphereFlipHomeo u_g1 flip₁
        (swarmW10StereoAtInv u_g1 ((16 / (3 * ρ₁ ^ 2)) • (x : Euc 2)))))
    (hg_in : ∀ y : ClosedD2, ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ₂) →
      g y = G₂.parallelPushoff v₂ (swarmW12SphereFlipHomeo u_g2 flip₂
        (swarmW10StereoAtInv u_g2 ((16 / (3 * ρ₂ ^ 2)) • (y : Euc 2)))))
    (hfMap_eq : ∀ x : ClosedD2, fMap x.1 = f x)
    (hgMap_eq : ∀ y : ClosedD2, gMap y.1 = g y)
    (honly_in : ∀ x y : ClosedD2, f x = g y →
      ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ₁) ∧ ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ₂))
    (S_core : Set (SphereS2 × SphereS2))
    (inv_core : S_core → S_core)
    (hinv_invol : Function.Involutive inv_core)
    (hinv_nofix : ∀ p, inv_core p ≠ p)
    (hinv_opp : ∀ p,
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ (inv_core p).1.1)
        (sphereLocalCoreMap4D G₂ (inv_core p).1.2)
        (sphereLocalCoord4D (inv_core p).1.1) (sphereLocalCoord4D (inv_core p).1.2) =
      -manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ p.1.1)
        (sphereLocalCoreMap4D G₂ p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
    (hsgn_ne : ∀ p : S_core,
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ p.1.1)
        (sphereLocalCoreMap4D G₂ p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) ≠ 0)
    (e_stab : S_core ≃ {q : SphereS2 × SphereS2 | G₁.parallelPushoff v₁ q.1 = G₂.parallelPushoff v₂ q.2})
    (he_far : ∀ p : S_core, δ_pole₁ ≤ dist (e_stab p).1.1 u_g1 ∧ δ_pole₂ ≤ dist (e_stab p).1.2 u_g2)
    (he_sgn : ∀ p : S_core,
      manifoldTransverseSign4D orient
        (fun u => G₁.extMap (sphereLocalParam4D (e_stab p).1.1 u, v₁.1))
        (fun u => G₂.extMap (sphereLocalParam4D (e_stab p).1.2 u, v₂.1))
        (sphereLocalCoord4D (e_stab p).1.1) (sphereLocalCoord4D (e_stab p).1.2) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ p.1.1)
        (sphereLocalCoreMap4D G₂ p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
    (hfill : ∀ (p : S_core) (x₁ x₂ y₁ y₂ : ClosedD2) (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
      ‖(x₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ₁) →
      ‖(x₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ₁) →
      ‖(y₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ₂) →
      ‖(y₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ₂) →
      swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 ((16 / (3 * ρ₁ ^ 2)) • (x₁ : Euc 2))) =
        (e_stab p).1.1 →
      swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 ((16 / (3 * ρ₁ ^ 2)) • (x₂ : Euc 2))) =
        (e_stab (inv_core p)).1.1 →
      swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 ((16 / (3 * ρ₂ ^ 2)) • (y₁ : Euc 2))) =
        (e_stab p).1.2 →
      swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 ((16 / (3 * ρ₂ ^ 2)) • (y₂ : Euc 2))) =
        (e_stab (inv_core p)).1.2 →
      ∃ D₁ : C(ClosedD2, M),
        (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
        Disjoint (Set.range D₁) Obs ∧
        HasControlDiameter r η_fill (Set.range D₁)) :
    (∀ x y : ClosedD2, IsManifoldTransverseAt 4 fMap gMap x.1 y.1) ∧
    ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} →
        {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) Obs ∧
        HasControlDiameter r η_fill (Set.range D)) := by
  let _ := (u₀₁, u₀₂)
  let c₁ : ℝ := 16 / (3 * ρ₁ ^ 2)
  let c₂ : ℝ := 16 / (3 * ρ₂ ^ 2)
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  let r₁ : ℝ := 1 / 2 * ((3 / 8 : ℝ) * ρ₁)
  let r₂ : ℝ := 1 / 2 * ((3 / 8 : ℝ) * ρ₂)
  have hr₁_lt1 : r₁ < 1 := by dsimp only [r₁]; linarith
  have hr₂_lt1 : r₂ < 1 := by dsimp only [r₂]; linarith
  let φ₁ : Euc 2 → SphereS2 := fun x =>
    swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 (c₁ • x))
  let φ₂ : Euc 2 → SphereS2 := fun y =>
    swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 (c₂ • y))
  have hφ₁_inv : ∀ y : SphereS2, y ≠ u_g1 → φ₁ ((3 / 8 : ℝ) • swarmW12InnerCapInv u_g1 flip₁ ρ₁ y) = y := by
    intro y hy; dsimp only [φ₁, c₁]
    rw [smul_smul, show (16 / (3 * ρ₁ ^ 2)) * (3 / 8 : ℝ) = 2 / ρ₁ ^ 2 by field_simp [hρ₁.ne']; ring]
    exact swarmW12_innerCap_right_inv u_g1 flip₁ hρ₁ hy
  have hφ₂_inv : ∀ y : SphereS2, y ≠ u_g2 → φ₂ ((3 / 8 : ℝ) • swarmW12InnerCapInv u_g2 flip₂ ρ₂ y) = y := by
    intro y hy; dsimp only [φ₂, c₂]
    rw [smul_smul, show (16 / (3 * ρ₂ ^ 2)) * (3 / 8 : ℝ) = 2 / ρ₂ ^ 2 by field_simp [hρ₂.ne']; ring]
    exact swarmW12_innerCap_right_inv u_g2 flip₂ hρ₂ hy
  have hφ₁_linv : ∀ x : Euc 2, (3 / 8 : ℝ) • swarmW12InnerCapInv u_g1 flip₁ ρ₁ (φ₁ x) = x := by
    intro x; dsimp only [φ₁, c₁]
    rw [show (16 / (3 * ρ₁ ^ 2)) • x = (2 / ρ₁ ^ 2) • ((8 / 3 : ℝ) • x) by
          rw [smul_smul]; congr 1; field_simp [hρ₁.ne']; ring,
      swarmW12_innerCap_left_inv u_g1 flip₁ hρ₁, smul_smul]; norm_num
  have hφ₂_linv : ∀ y : Euc 2, (3 / 8 : ℝ) • swarmW12InnerCapInv u_g2 flip₂ ρ₂ (φ₂ y) = y := by
    intro y; dsimp only [φ₂, c₂]
    rw [show (16 / (3 * ρ₂ ^ 2)) • y = (2 / ρ₂ ^ 2) • ((8 / 3 : ℝ) • y) by
          rw [smul_smul]; congr 1; field_simp [hρ₂.ne']; ring,
      swarmW12_innerCap_left_inv u_g2 flip₂ hρ₂, smul_smul]; norm_num
  have hback_norm : ∀ p : S_core,
      ‖(3 / 8 : ℝ) • swarmW12InnerCapInv u_g1 flip₁ ρ₁ (e_stab p).1.1‖ < r₁ ∧
      ‖(3 / 8 : ℝ) • swarmW12InnerCapInv u_g2 flip₂ ρ₂ (e_stab p).1.2‖ < r₂ := fun p => by
    constructor
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
      have h := swarmW12_innerCapInv_norm_lt (flip_b := flip₁) hρ₁ hδ₁ hρ₁_sm (he_far p).1
      dsimp only [r₁]; linarith
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
      have h := swarmW12_innerCapInv_norm_lt (flip_b := flip₂) hρ₂ hδ₂ hρ₂_sm (he_far p).2
      dsimp only [r₂]; linarith
  let toCap : S_core → {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} := fun p =>
    let x : ClosedD2 := ⟨(3 / 8 : ℝ) • swarmW12InnerCapInv u_g1 flip₁ ρ₁ (e_stab p).1.1,
      mem_closedBall_zero_iff.mpr ((hback_norm p).1.trans hr₁_lt1).le⟩
    let y : ClosedD2 := ⟨(3 / 8 : ℝ) • swarmW12InnerCapInv u_g2 flip₂ ρ₂ (e_stab p).1.2,
      mem_closedBall_zero_iff.mpr ((hback_norm p).2.trans hr₂_lt1).le⟩
    ⟨(x, y), by
      have hx_ne : (e_stab p).1.1 ≠ u_g1 := fun h => by
        have := (he_far p).1; rw [h, dist_self] at this; linarith
      have hy_ne : (e_stab p).1.2 ≠ u_g2 := fun h => by
        have := (he_far p).2; rw [h, dist_self] at this; linarith
      change f x = g y
      rw [hf_in x (hback_norm p).1.le, hg_in y (hback_norm p).2.le]
      change G₁.parallelPushoff v₁ (φ₁ x.1) = G₂.parallelPushoff v₂ (φ₂ y.1)
      rw [hφ₁_inv _ hx_ne, hφ₂_inv _ hy_ne]; exact (e_stab p).2⟩
  let ofCap : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} → S_core := fun q =>
    e_stab.symm ⟨(φ₁ q.1.1.1, φ₂ q.1.2.1), by
      have hin := honly_in q.1.1 q.1.2 q.2
      change G₁.parallelPushoff v₁ (φ₁ q.1.1.1) = G₂.parallelPushoff v₂ (φ₂ q.1.2.1)
      dsimp only [φ₁, φ₂, c₁, c₂]
      rw [← hf_in q.1.1 hin.1, ← hg_in q.1.2 hin.2]; exact q.2⟩
  let e_cap : S_core ≃ {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} := {
    toFun := toCap
    invFun := ofCap
    left_inv := fun p => by
      have hx_ne : (e_stab p).1.1 ≠ u_g1 := fun h => by
        have := (he_far p).1; rw [h, dist_self] at this; linarith
      have hy_ne : (e_stab p).1.2 ≠ u_g2 := fun h => by
        have := (he_far p).2; rw [h, dist_self] at this; linarith
      dsimp only [ofCap, toCap]
      exact (congrArg e_stab.symm (Subtype.ext (Prod.ext (hφ₁_inv _ hx_ne) (hφ₂_inv _ hy_ne)))).trans
        (Equiv.symm_apply_apply e_stab p)
    right_inv := fun q => by
      apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
      · change (3 / 8 : ℝ) • swarmW12InnerCapInv u_g1 flip₁ ρ₁ (e_stab (e_stab.symm _)).1.1 = q.1.1.1
        rw [Equiv.apply_symm_apply]; exact hφ₁_linv q.1.1.1
      · change (3 / 8 : ℝ) • swarmW12InnerCapInv u_g2 flip₂ ρ₂ (e_stab (e_stab.symm _)).1.2 = q.1.2.1
        rw [Equiv.apply_symm_apply]; exact hφ₂_linv q.1.2.1 }
  obtain ⟨σ₁, hσ₁pm, hσ₁⟩ := swarmW12_inner_cap_transverseSign_factor (K := K) orient u_g1 flip₁
  obtain ⟨σ₂, hσ₂pm, hσ₂⟩ := swarmW12_inner_cap_transverseSign_factor (K := K) orient u_g2 flip₂
  have hσ_ne : σ₁ * σ₂ ≠ 0 := by rcases hσ₁pm with rfl | rfl <;> rcases hσ₂pm with rfl | rfl <;> decide
  have hsgn_cap : ∀ p : S_core,
      manifoldTransverseSign4D orient fMap gMap (e_cap p).1.1.1 (e_cap p).1.2.1 =
        (σ₁ * σ₂) * manifoldTransverseSign4D orient
          (sphereLocalCoreMap4D G₁ p.1.1) (sphereLocalCoreMap4D G₂ p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) := fun p => by
    have hfx_ev : ∀ᶠ z in 𝓝 (e_cap p).1.1.1, fMap z = G₁.extMap ((φ₁ z).1, v₁.1) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hback_norm p).1)] with z hz
      have hzn : ‖z‖ < r₁ := mem_ball_zero_iff.mp hz
      let zc : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr (hzn.trans hr₁_lt1).le⟩
      rw [hfMap_eq zc, hf_in zc hzn.le, G₁.extMap_eq _ v₁]; rfl
    have hgy_ev : ∀ᶠ z in 𝓝 (e_cap p).1.2.1, gMap z = G₂.extMap ((φ₂ z).1, v₂.1) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hback_norm p).2)] with z hz
      have hzn : ‖z‖ < r₂ := mem_ball_zero_iff.mp hz
      let zc : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr (hzn.trans hr₂_lt1).le⟩
      rw [hgMap_eq zc, hg_in zc hzn.le, G₂.extMap_eq _ v₂]; rfl
    have hEq_pt : fMap (e_cap p).1.1.1 = gMap (e_cap p).1.2.1 := by
      rw [hfMap_eq, hgMap_eq]; exact (e_cap p).2
    have htr := swarmW12_inner_cap_transverseSign_eq orient hσ₁ hσ₂ G₁ G₂ v₁.1 v₂.1
      hc₁ hc₂ fMap gMap (e_cap p).1.1.1 (e_cap p).1.2.1 hEq_pt hfx_ev hgy_ev
    have hp1 : swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 (c₁ • (e_cap p).1.1.1)) =
        (e_stab p).1.1 :=
      hφ₁_inv _ fun h => by have := (he_far p).1; rw [h, dist_self] at this; linarith
    have hp2 : swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 (c₂ • (e_cap p).1.2.1)) =
        (e_stab p).1.2 :=
      hφ₂_inv _ fun h => by have := (he_far p).2; rw [h, dist_self] at this; linarith
    rw [htr, hp1, hp2, he_sgn p]
  refine ⟨?_, e_cap ∘ inv_core ∘ e_cap.symm, ?_, ?_, ?_, ?_⟩
  · intro x y hEq
    have hfg : f x = g y := by rwa [hfMap_eq x, hgMap_eq y] at hEq
    refine ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp ?_) hEq
    set q : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} := ⟨(x, y), hfg⟩
    have hq_eq : e_cap (e_cap.symm q) = q := e_cap.apply_symm_apply q
    rw [← congrArg (fun t => t.1.1.1) hq_eq, ← congrArg (fun t => t.1.2.1) hq_eq,
      hsgn_cap (e_cap.symm q)]
    exact mul_ne_zero hσ_ne (hsgn_ne _)
  · intro q; simp [Function.comp_apply, hinv_invol _]
  · intro q h; apply hinv_nofix (e_cap.symm q)
    exact e_cap.injective (by simpa [Function.comp_apply] using h.trans (e_cap.apply_symm_apply q).symm)
  · intro q
    set p := e_cap.symm q
    have hq : q = e_cap p := (e_cap.apply_symm_apply q).symm
    change decide (0 < manifoldTransverseSign4D orient fMap gMap
        (e_cap (inv_core p)).1.1.1 (e_cap (inv_core p)).1.2.1) = _
    rw [hsgn_cap (inv_core p), hinv_opp p, mul_neg]
    conv_rhs => rw [hq, hsgn_cap p]
    have hnz : (σ₁ * σ₂) * manifoldTransverseSign4D orient
        (sphereLocalCoreMap4D G₁ p.1.1) (sphereLocalCoreMap4D G₂ p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) ≠ 0 :=
      mul_ne_zero hσ_ne (hsgn_ne p)
    by_cases hpos : 0 < (σ₁ * σ₂) * manifoldTransverseSign4D orient
        (sphereLocalCoreMap4D G₁ p.1.1) (sphereLocalCoreMap4D G₂ p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)
    · simp only [hpos, decide_true, Bool.not_true, decide_eq_false_iff_not]; omega
    · simp only [hpos, decide_false, Bool.not_false, decide_eq_true_eq]; omega
  · intro q
    set p := e_cap.symm q
    have hq_eq : e_cap p = q := e_cap.apply_symm_apply q
    have hx₁ : q.1.1 = (e_cap p).1.1 := congrArg (fun t => t.1.1) hq_eq.symm
    have hy₁ : q.1.2 = (e_cap p).1.2 := congrArg (fun t => t.1.2) hq_eq.symm
    refine hfill p q.1.1 (e_cap (inv_core p)).1.1 q.1.2 (e_cap (inv_core p)).1.2 q.2 (e_cap (inv_core p)).2
      (hx₁ ▸ (hback_norm p).1) (hback_norm (inv_core p)).1
      (hy₁ ▸ (hback_norm p).2) (hback_norm (inv_core p)).2 ?_ ?_ ?_ ?_
    · rw [hx₁]; exact hφ₁_inv _ fun h => by have := (he_far p).1; rw [h, dist_self] at this; linarith
    · exact hφ₁_inv _ fun h => by have := (he_far (inv_core p)).1; rw [h, dist_self] at this; linarith
    · rw [hy₁]; exact hφ₂_inv _ fun h => by have := (he_far p).2; rw [h, dist_self] at this; linarith
    · exact hφ₂_inv _ fun h => by have := (he_far (inv_core p)).2; rw [h, dist_self] at this; linarith

private theorem p6a3_clause6_self
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M}
    (orient : SmoothOrientation4D M) (η_fill : ControlRadius) (Obs : Set M)
    (G : CInfFramedSphere M K) (v : ClosedD2)
    (u_g : SphereS2) (flip_b : Bool)
    {ρ δ_pole : ℝ} (hρ : 0 < ρ) (hρ_half : ρ < 1 / 2)
    (hδ : 0 < δ_pole) (hρ_sm : ρ < δ_pole / 2)
    (f : C(ClosedD2, M)) (fMap : Euc 2 → M)
    (hf_in : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ) →
      f x = G.parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b
        (swarmW10StereoAtInv u_g ((16 / (3 * ρ ^ 2)) • (x : Euc 2)))))
    (hfMap_eq : ∀ x : ClosedD2, fMap x.1 = f x)
    (honly_in : ∀ x y : ClosedD2, x ≠ y → f x = f y →
      ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ) ∧ ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ))
    (S_core : Set (SphereS2 × SphereS2))
    (inv_core : S_core → S_core)
    (hinv_invol : Function.Involutive inv_core)
    (hinv_nofix : ∀ p, inv_core p ≠ p)
    (hinv_opp : ∀ p,
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G (inv_core p).1.1)
        (sphereLocalCoreMap4D G (inv_core p).1.2)
        (sphereLocalCoord4D (inv_core p).1.1) (sphereLocalCoord4D (inv_core p).1.2) =
      -manifoldTransverseSign4D orient (sphereLocalCoreMap4D G p.1.1)
        (sphereLocalCoreMap4D G p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
    (hsgn_ne : ∀ p : S_core,
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G p.1.1)
        (sphereLocalCoreMap4D G p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) ≠ 0)
    (e_stab : S_core ≃ {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.parallelPushoff v q.1 = G.parallelPushoff v q.2})
    (he_far : ∀ p : S_core, δ_pole ≤ dist (e_stab p).1.1 u_g ∧ δ_pole ≤ dist (e_stab p).1.2 u_g)
    (he_sgn : ∀ p : S_core,
      manifoldTransverseSign4D orient
        (fun u => G.extMap (sphereLocalParam4D (e_stab p).1.1 u, v.1))
        (fun u => G.extMap (sphereLocalParam4D (e_stab p).1.2 u, v.1))
        (sphereLocalCoord4D (e_stab p).1.1) (sphereLocalCoord4D (e_stab p).1.2) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G p.1.1)
        (sphereLocalCoreMap4D G p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
    (hfill : ∀ (p : S_core) (x₁ x₂ y₁ y₂ : ClosedD2) (hf₁ : f x₁ = f y₁) (hf₂ : f x₂ = f y₂),
      ‖(x₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ) →
      ‖(x₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ) →
      ‖(y₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ) →
      ‖(y₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ) →
      swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g ((16 / (3 * ρ ^ 2)) • (x₁ : Euc 2))) =
        (e_stab p).1.1 →
      swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g ((16 / (3 * ρ ^ 2)) • (x₂ : Euc 2))) =
        (e_stab (inv_core p)).1.1 →
      swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g ((16 / (3 * ρ ^ 2)) • (y₁ : Euc 2))) =
        (e_stab p).1.2 →
      swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g ((16 / (3 * ρ ^ 2)) • (y₂ : Euc 2))) =
        (e_stab (inv_core p)).1.2 →
      ∃ D₁ : C(ClosedD2, M),
        (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f f x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
        Disjoint (Set.range D₁) Obs ∧
        HasControlDiameter r η_fill (Set.range D₁)) :
    (∀ x y : ClosedD2, x ≠ y → IsManifoldTransverseAt 4 fMap fMap x.1 y.1) ∧
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D orient fMap fMap p.1.1.1 p.1.2.1))) ∧
      (∀ p, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
        Disjoint (Set.range D) Obs ∧
        HasControlDiameter r η_fill (Set.range D)) := by
  let c : ℝ := 16 / (3 * ρ ^ 2)
  have hc : 0 < c := by positivity
  let r₀ : ℝ := 1 / 2 * ((3 / 8 : ℝ) * ρ)
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith
  let φ : Euc 2 → SphereS2 := fun x =>
    swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g (c • x))
  have hφ_inv : ∀ y : SphereS2, y ≠ u_g → φ ((3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ y) = y := by
    intro y hy; dsimp only [φ, c]
    rw [smul_smul, show (16 / (3 * ρ ^ 2)) * (3 / 8 : ℝ) = 2 / ρ ^ 2 by field_simp [hρ.ne']; ring]
    exact swarmW12_innerCap_right_inv u_g flip_b hρ hy
  have hφ_linv : ∀ x : Euc 2, (3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (φ x) = x := by
    intro x; dsimp only [φ, c]
    rw [show (16 / (3 * ρ ^ 2)) • x = (2 / ρ ^ 2) • ((8 / 3 : ℝ) • x) by
          rw [smul_smul]; congr 1; field_simp [hρ.ne']; ring,
      swarmW12_innerCap_left_inv u_g flip_b hρ, smul_smul]; norm_num
  have hφ_inj : Function.Injective φ := fun x₁ x₂ h => by
    have := congrArg (fun y => (3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ y) h
    rwa [hφ_linv, hφ_linv] at this
  have hback_norm : ∀ p : S_core,
      ‖(3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab p).1.1‖ < r₀ ∧
      ‖(3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab p).1.2‖ < r₀ := fun p =>
    ⟨by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
        have := swarmW12_innerCapInv_norm_lt (flip_b := flip_b) hρ hδ hρ_sm (he_far p).1
        dsimp only [r₀]; linarith,
     by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
        have := swarmW12_innerCapInv_norm_lt (flip_b := flip_b) hρ hδ hρ_sm (he_far p).2
        dsimp only [r₀]; linarith⟩
  let toCap : S_core → {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} := fun p =>
    let x : ClosedD2 := ⟨(3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab p).1.1,
      mem_closedBall_zero_iff.mpr ((hback_norm p).1.trans hr₀_lt1).le⟩
    let y : ClosedD2 := ⟨(3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab p).1.2,
      mem_closedBall_zero_iff.mpr ((hback_norm p).2.trans hr₀_lt1).le⟩
    have hx_ne : (e_stab p).1.1 ≠ u_g := fun h => by
      have := (he_far p).1; rw [h, dist_self] at this; linarith
    have hy_ne : (e_stab p).1.2 ≠ u_g := fun h => by
      have := (he_far p).2; rw [h, dist_self] at this; linarith
    ⟨(x, y), ⟨fun hxy => (e_stab p).2.1 (by
        have h := congrArg (fun t : ClosedD2 => φ t.1) hxy
        rwa [hφ_inv _ hx_ne, hφ_inv _ hy_ne] at h),
      by rw [hf_in x (hback_norm p).1.le, hf_in y (hback_norm p).2.le]
         change G.parallelPushoff v (φ x.1) = G.parallelPushoff v (φ y.1)
         rw [hφ_inv _ hx_ne, hφ_inv _ hy_ne]; exact (e_stab p).2.2⟩⟩
  let ofCap : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} → S_core := fun q =>
    e_stab.symm ⟨(φ q.1.1.1, φ q.1.2.1),
      ⟨fun h => q.2.1 (Subtype.ext (hφ_inj h)), by
        have hin := honly_in q.1.1 q.1.2 q.2.1 q.2.2
        change G.parallelPushoff v (φ q.1.1.1) = G.parallelPushoff v (φ q.1.2.1)
        dsimp only [φ, c]
        rw [← hf_in q.1.1 hin.1, ← hf_in q.1.2 hin.2]; exact q.2.2⟩⟩
  let e_cap : S_core ≃ {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} := {
    toFun := toCap
    invFun := ofCap
    left_inv := fun p => by
      have hx_ne : (e_stab p).1.1 ≠ u_g := fun h => by
        have := (he_far p).1; rw [h, dist_self] at this; linarith
      have hy_ne : (e_stab p).1.2 ≠ u_g := fun h => by
        have := (he_far p).2; rw [h, dist_self] at this; linarith
      dsimp only [ofCap, toCap]
      exact (congrArg e_stab.symm (Subtype.ext (Prod.ext (hφ_inv _ hx_ne) (hφ_inv _ hy_ne)))).trans
        (Equiv.symm_apply_apply e_stab p)
    right_inv := fun q => by
      apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
      · change (3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab (e_stab.symm _)).1.1 = q.1.1.1
        rw [Equiv.apply_symm_apply]; exact hφ_linv q.1.1.1
      · change (3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab (e_stab.symm _)).1.2 = q.1.2.1
        rw [Equiv.apply_symm_apply]; exact hφ_linv q.1.2.1 }
  obtain ⟨σ, hσpm, hσ⟩ := swarmW12_inner_cap_transverseSign_factor (K := K) orient u_g flip_b
  have hσσ : σ * σ = 1 := by rcases hσpm with rfl | rfl <;> decide
  have hsgn_cap : ∀ p : S_core,
      manifoldTransverseSign4D orient fMap fMap (e_cap p).1.1.1 (e_cap p).1.2.1 =
        manifoldTransverseSign4D orient
          (sphereLocalCoreMap4D G p.1.1) (sphereLocalCoreMap4D G p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) := fun p => by
    have hfx_ev : ∀ᶠ z in 𝓝 (e_cap p).1.1.1, fMap z = G.extMap ((φ z).1, v.1) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hback_norm p).1)] with z hz
      have hzn : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
      let zc : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr (hzn.trans hr₀_lt1).le⟩
      rw [hfMap_eq zc, hf_in zc hzn.le, G.extMap_eq _ v]; rfl
    have hfy_ev : ∀ᶠ z in 𝓝 (e_cap p).1.2.1, fMap z = G.extMap ((φ z).1, v.1) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hback_norm p).2)] with z hz
      have hzn : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
      let zc : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr (hzn.trans hr₀_lt1).le⟩
      rw [hfMap_eq zc, hf_in zc hzn.le, G.extMap_eq _ v]; rfl
    have hEq_pt : fMap (e_cap p).1.1.1 = fMap (e_cap p).1.2.1 := by
      rw [hfMap_eq, hfMap_eq]; exact (e_cap p).2.2
    have htr := swarmW12_inner_cap_transverseSign_eq orient hσ hσ G G v.1 v.1
      hc hc fMap fMap (e_cap p).1.1.1 (e_cap p).1.2.1 hEq_pt hfx_ev hfy_ev
    have hp1 : swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g (c • (e_cap p).1.1.1)) =
        (e_stab p).1.1 :=
      hφ_inv _ fun h => by have := (he_far p).1; rw [h, dist_self] at this; linarith
    have hp2 : swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g (c • (e_cap p).1.2.1)) =
        (e_stab p).1.2 :=
      hφ_inv _ fun h => by have := (he_far p).2; rw [h, dist_self] at this; linarith
    rw [htr, hσσ, one_mul, hp1, hp2, he_sgn p]
  refine ⟨?_, e_cap ∘ inv_core ∘ e_cap.symm, ?_, ?_, ?_, ?_⟩
  · intro x y hne hEq
    have hff : f x = f y := by rwa [hfMap_eq x, hfMap_eq y] at hEq
    refine ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp ?_) hEq
    set q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} := ⟨(x, y), ⟨hne, hff⟩⟩
    have hq_eq : e_cap (e_cap.symm q) = q := e_cap.apply_symm_apply q
    rw [← congrArg (fun t => t.1.1.1) hq_eq, ← congrArg (fun t => t.1.2.1) hq_eq,
      hsgn_cap (e_cap.symm q)]
    exact hsgn_ne _
  · intro q; simp [Function.comp_apply, hinv_invol _]
  · intro q h; apply hinv_nofix (e_cap.symm q)
    exact e_cap.injective (by simpa [Function.comp_apply] using h.trans (e_cap.apply_symm_apply q).symm)
  · intro q
    set p := e_cap.symm q
    have hq : q = e_cap p := (e_cap.apply_symm_apply q).symm
    change decide (0 < manifoldTransverseSign4D orient fMap fMap
        (e_cap (inv_core p)).1.1.1 (e_cap (inv_core p)).1.2.1) = _
    rw [hsgn_cap (inv_core p), hinv_opp p]
    conv_rhs => rw [hq, hsgn_cap p]
    by_cases hpos : 0 < manifoldTransverseSign4D orient (sphereLocalCoreMap4D G p.1.1)
        (sphereLocalCoreMap4D G p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)
    · simp only [hpos, decide_true, Bool.not_true, decide_eq_false_iff_not]; omega
    · have := hsgn_ne p; simp only [hpos, decide_false, Bool.not_false, decide_eq_true_eq]; omega
  · intro q
    set p := e_cap.symm q
    have hq_eq : e_cap p = q := e_cap.apply_symm_apply q
    have hx₁ : q.1.1 = (e_cap p).1.1 := congrArg (fun t => t.1.1) hq_eq.symm
    have hy₁ : q.1.2 = (e_cap p).1.2 := congrArg (fun t => t.1.2) hq_eq.symm
    refine hfill p q.1.1 (e_cap (inv_core p)).1.1 q.1.2 (e_cap (inv_core p)).1.2
      q.2.2 (e_cap (inv_core p)).2.2
      (hx₁ ▸ (hback_norm p).1) (hback_norm (inv_core p)).1
      (hy₁ ▸ (hback_norm p).2) (hback_norm (inv_core p)).2 ?_ ?_ ?_ ?_
    · rw [hx₁]; exact hφ_inv _ fun h => by have := (he_far p).1; rw [h, dist_self] at this; linarith
    · exact hφ_inv _ fun h => by have := (he_far (inv_core p)).1; rw [h, dist_self] at this; linarith
    · rw [hy₁]; exact hφ_inv _ fun h => by have := (he_far p).2; rw [h, dist_self] at this; linarith
    · exact hφ_inv _ fun h => by have := (he_far (inv_core p)).2; rw [h, dist_self] at this; linarith

end PrivateHelpers

section UnifiedFourTubing

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Boundary of the 4 raw meridian families (`0 = rawMerA`, `1 = rawMerB`, `2 = symRawMerA`,
`3 = symRawMerB`). -/
def swarmW09CFourBdy
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A) (kt : QNF.B.S3.S.κ × Fin 4) :
    FramedDiskBoundary M K :=
  match kt.2 with
  | ⟨0, _⟩ => preparedWeakenBoundary
      ((QNF.B.S3.pkg.lift kt.1).model.toThickened.basisA
        ((0 : Fin 1).cast (QNF.B.S3.pkg.lift kt.1).genus_one.symm))
      (swarmW05_K_subset_obstacle QNF.B.S3.S)
  | ⟨1, _⟩ => preparedWeakenBoundary
      ((QNF.B.S3.pkg.lift kt.1).model.toThickened.basisB
        ((0 : Fin 1).cast (QNF.B.S3.pkg.lift kt.1).genus_one.symm))
      (swarmW05_K_subset_obstacle QNF.B.S3.S)
  | ⟨2, _⟩ => swarmW09CSymRawBdyA (QNF.B.S3.pkg.CC.chart kt.1).scale_four
  | ⟨3, _⟩ => swarmW09CSymRawBdyB (QNF.B.S3.pkg.CC.chart kt.1).scale_four

/-- Raw `CInfFramedDisc` for each of the 4 meridian families. -/
def swarmW09CFourRawDisc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A) (kt : QNF.B.S3.S.κ × Fin 4) :
    CInfFramedDisc (swarmW09CFourBdy QNF kt) :=
  match kt with
  | (k, ⟨0, _⟩) => (QNF.B.S3.pkg.lift k).meridianA
  | (k, ⟨1, _⟩) => (QNF.B.S3.pkg.lift k).meridianB
  | (k, ⟨2, _⟩) => swarmW09CSymRawMerA (QNF.B.S3.pkg.CC.chart k).scale_four
  | (k, ⟨3, _⟩) => swarmW09CSymRawMerB (QNF.B.S3.pkg.CC.chart k).scale_four

/-- Target sheet index (`secondDisc` for A-meridians `0, 2`; `firstDisc` for B-meridians `1, 3`). -/
def swarmW09CFourTarget
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A) (kt : QNF.B.S3.S.κ × Fin 4) : ι :=
  match kt.2 with
  | ⟨0, _⟩ | ⟨2, _⟩ => (QNF.B.S3.S.whitneyPair kt.1).secondDisc
  | ⟨1, _⟩ | ⟨3, _⟩ => (QNF.B.S3.S.whitneyPair kt.1).firstDisc

/-- Complete unified 4-family confined meridian-tubing package (`merA, merB, MA_sym, MB_sym`)
with `p1aFineStage3Radius` envelopes, mutual transversality, Clause 6 pairing/filling, and
universal clearance from collars, Whitney bands, `symCoreUnivBox`, and `symRibUnivBox`. -/
structure SwarmW09CUnifiedFourTubing
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A) where
  M_raw : ∀ kt : QNF.B.S3.S.κ × Fin 4, CInfFramedDisc (swarmW09CFourBdy QNF kt)
  M_tubed : ∀ kt : QNF.B.S3.S.κ × Fin 4, CInfFramedDisc (swarmW09CFourBdy QNF kt)
  g_clear : QNF.B.S3.S.κ × Fin 4 → CInfFramedSphere M K
  off : QNF.B.S3.S.κ × Fin 4 → ClosedD2
  u_g : QNF.B.S3.S.κ × Fin 4 → SphereS2
  ρ_s : QNF.B.S3.S.κ × Fin 4 → ℝ
  imgBall : QNF.B.S3.S.κ × Fin 4 → Set M
  flip_b : QNF.B.S3.S.κ × Fin 4 → Bool
  env : QNF.B.S3.S.κ → Set M
  off_ne : ∀ kt, (off kt).1 ≠ 0
  ρ_pos : ∀ kt, 0 < ρ_s kt
  ρ_lt_half : ∀ kt, ρ_s kt < 1 / 2
  raw_core_eq : ∀ kt, (M_raw kt).core = (swarmW09CFourRawDisc QNF kt).core
  g_core_rng : ∀ kt, Set.range (g_clear kt).core =
    Set.range ((QNF.B.S3.S.G' (swarmW09CFourTarget QNF kt)).parallelPushoff (off kt))
  prep : ∀ kt, PreparedFramedPipeReplacement (M_raw kt) (M_tubed kt) (g_clear kt)
  bij : ∀ kt (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((M_tubed kt).extMap (handleToEuc4 p)) ∘ (M_tubed kt).extMap)
      (handleToEuc4 p))
  outer_eq_316 : ∀ kt (p : StandardHandle), (3 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (M_tubed kt).framing p = (swarmW09CFourRawDisc QNF kt).framing p
  in_added : ∀ kt (p : StandardHandle), ‖(p.1 : Euc 2)‖ < 3 / 16 →
    (M_tubed kt).framing p ∈
      (swarmW09CFourRawDisc QNF kt).framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 3 / 8} ∪
        imgBall kt ∪ Set.range (g_clear kt).framing
  clear_obs : ∀ kt,
    Disjoint (Set.range (M_tubed kt).framing) (stage3WhitneyObstacle P QNF.B.S3.S.F')
  rng_sub : ∀ kt, Set.range (M_tubed kt).framing ⊆
    Set.range (swarmW09CFourRawDisc QNF kt).framing ∪ imgBall kt ∪ Set.range (g_clear kt).framing
  imgBall_sub_F : ∀ kt, imgBall kt ⊆ Set.range (QNF.B.S3.S.F' (swarmW09CFourTarget QNF kt)).framing
  core_out : ∀ kt (x : ClosedD2), (3 / 8 : ℝ) * ρ_s kt ≤ ‖(x : Euc 2)‖ →
    (M_tubed kt).core x = (swarmW09CFourRawDisc QNF kt).core x
  core_tube_mem : ∀ kt (x : ClosedD2),
    1 / 2 * ((3 / 8 : ℝ) * ρ_s kt) ≤ ‖(x : Euc 2)‖ → ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s kt →
    (M_tubed kt).core x ∈ imgBall kt
  core_in : ∀ kt (x : ClosedD2), ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ_s kt) →
    (M_tubed kt).core x = (QNF.B.S3.S.G' (swarmW09CFourTarget QNF kt)).parallelPushoff (off kt)
      (swarmW12SphereFlipHomeo (u_g kt) (flip_b kt)
        (swarmW10StereoAtInv (u_g kt) ((16 / (3 * ρ_s kt ^ 2)) • (x : Euc 2))))
  only_in_ne : ∀ kt₁ kt₂, kt₁ ≠ kt₂ → ∀ x y : ClosedD2,
    (M_tubed kt₁).core x = (M_tubed kt₂).core y →
    ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ_s kt₁) ∧
    ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ_s kt₂)
  only_in_self : ∀ kt (x y : ClosedD2), x ≠ y →
    (M_tubed kt).core x = (M_tubed kt).core y →
    ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ_s kt) ∧
    ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ_s kt)
  collar_clear : ∀ kt l,
    Disjoint (Set.range (M_tubed kt).framing) (Set.range (QNF.B.S3.S.outerCollar l).collarMap)
  imgBall_whitney_clear : ∀ kt,
    Disjoint (imgBall kt) (⋃ l : QNF.B.S3.S.κ, Set.range (QNF.B.S3.S.whitney l).framing)
  imgBall_symCore_clear : ∀ kt l,
    Disjoint (imgBall kt)
      ((swarmW09CSymChart35 (QNF.B.S3.pkg.CC.chart l).chart).scaledEmbed '' swarmW09CSymCoreUnivBox)
  imgBall_symRib_clear : ∀ kt l,
    Disjoint (imgBall kt)
      ((swarmW09CSymChart35 (QNF.B.S3.pkg.CC.chart l).chart).scaledEmbed '' swarmW09CSymRibUnivBox)
  g_clear_disj_charts : ∀ kt l,
    Disjoint (Set.range (g_clear kt).framing)
      ((QNF.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)
  g_clear_disj_whitney_band : ∀ kt l,
    Disjoint (Set.range (g_clear kt).framing)
      ((QNF.B.S3.S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  mer_int_disj_core : ∀ k (b : Bool),
    Disjoint ((M_tubed (k, if b then 1 else 0)).core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      (QNF.B.S3.pkg.lift k).model.toThickened.coreSurface
  mer_disj_symRib : ∀ k l (b : Bool),
    Disjoint (Set.range (M_tubed (k, if b then 1 else 0)).framing)
      ((swarmW09CSymChart35 (QNF.B.S3.pkg.CC.chart l).chart).scaledEmbed '' swarmW09CSymRibUnivBox)
  mer_raw_pipe_disj_whitney : ∀ k l (b : Bool),
    Disjoint (Set.range (M_tubed (k, if b then 1 else 0)).framing \
        Set.range (g_clear (k, if b then 1 else 0)).framing)
      (Set.range (QNF.B.S3.S.whitney l).core)
  symMer_raw_pipe_disj_whitney : ∀ k l (b : Bool),
    Disjoint (Set.range (M_tubed (k, if b then 3 else 2)).framing \
        Set.range (g_clear (k, if b then 3 else 2)).framing)
      (Set.range (QNF.B.S3.S.whitney l).core)
  symMer_disj_body_puncture : ∀ k l (b : Bool),
    Disjoint (Set.range (M_tubed (k, if b then 3 else 2)).framing)
      ((QNF.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (QNF.B.S3.pkg.lift l).punctureCap.disc.framing)
  symMer_disj_outer_rawMer : ∀ k l (b b' : Bool),
    Disjoint (Set.range (M_tubed (k, if b then 3 else 2)).framing)
      (QNF.B.S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  symMer_disj_whitney_band : ∀ k l (b : Bool),
    Disjoint (Set.range (M_tubed (k, if b then 3 else 2)).framing)
      ((QNF.B.S3.S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  mer_added : QNF.B.S3.S.κ → Bool → Set M
  mer_cap_cases : ∀ k (b : Bool) (p : StandardHandle),
    (M_tubed (k, if b then 1 else 0)).framing p = QNF.B.S3.pkg.rawMeridianFraming k b p ∨
    (M_tubed (k, if b then 1 else 0)).framing p ∈ mer_added k b
  mer_added_foreign_body : ∀ k l, k ≠ l → ∀ b,
    Disjoint (mer_added k b) (QNF.B.S3.pkg.lift l).model.toThickened.thickening
  mer_added_puncture : ∀ k l b,
    Disjoint (mer_added k b) (Set.range (QNF.B.S3.pkg.lift l).punctureCap.disc.framing)
  mer_added_outer_meridian : ∀ k l b b',
    Disjoint (mer_added k b)
      (QNF.B.S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  env_small : ∀ k, HasControlDiameter r (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill)) (env k)
  env_lf : LocallyFinite env
  chart_sub_env : ∀ k, (QNF.B.S3.pkg.CC.chart k).chart.imgBall ⊆ env k
  N_sub_env : ∀ k, QNF.B.setup.C.F.N (QNF.B.eκ k) ⊆ env k
  tubed_sub_env : ∀ kt, Set.range (M_tubed kt).framing ⊆ env kt.1
  four_transverse : ∀ kt₁ kt₂ (x y : ClosedD2), (kt₁, x) ≠ (kt₂, y) →
    IsManifoldTransverseAt 4 (discCoreMap4D (M_tubed kt₁)) (discCoreMap4D (M_tubed kt₂)) x.1 y.1
  distinct_pair_fill : ∀ kt₁ kt₂, kt₁ ≠ kt₂ →
    let f : C(ClosedD2, M) := (M_tubed kt₁).core
    let g : C(ClosedD2, M) := (M_tubed kt₂).core
    let fMap : Euc 2 → M := discCoreMap4D (M_tubed kt₁)
    let gMap : Euc 2 → M := discCoreMap4D (M_tubed kt₂)
    ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} →
        {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) QNF.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))
  self_pair_fill : ∀ kt,
    let f : C(ClosedD2, M) := (M_tubed kt).core
    let fMap : Euc 2 → M := discCoreMap4D (M_tubed kt)
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1))) ∧
      (∀ p, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
        Disjoint (Set.range D) QNF.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))

private lemma p6a3_fourRaw_subset_imgBall
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A) (kt : QNF.B.S3.S.κ × Fin 4) :
    Set.range (swarmW09CFourRawDisc QNF kt).framing ⊆ (QNF.B.S3.pkg.CC.chart kt.1).chart.imgBall := by
  rcases kt with ⟨k, ⟨t, ht⟩⟩
  have hsub4 : ∀ z ∈ Metric.ball (0 : Euc4) 2, swarmW09CSymScale35 • z ∈ Metric.closedBall (0 : Euc4) 4 :=
    fun z hz => swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall hz)
  match t, ht with
  | 0, _ => exact QNF.B.S3.pkg.rawMeridianFraming_subset_imgBall k false
  | 1, _ => exact QNF.B.S3.pkg.rawMeridianFraming_subset_imgBall k true
  | 2, _ =>
    rintro _ ⟨p, rfl⟩
    change (swarmW09CSymChart35 (QNF.B.S3.pkg.CC.chart k).chart).scaledEmbed
        (symFlatMeridianA swarmW09CSymEtaM p) ∈ _
    rw [swarmW09CSymChart35_scaledEmbed_eq]
    exact (QNF.B.S3.pkg.CC.chart k).chart.scaledEmbed_subset_imgBall
      (QNF.B.S3.pkg.CC.chart k).scale_four.le ⟨_, hsub4 _ (swarmW09C_symFlatMerA_mem_ball2 p), rfl⟩
  | 3, _ =>
    rintro _ ⟨p, rfl⟩
    change (swarmW09CSymChart35 (QNF.B.S3.pkg.CC.chart k).chart).scaledEmbed
        (symFlatMeridianB swarmW09CSymEtaM p) ∈ _
    rw [swarmW09CSymChart35_scaledEmbed_eq]
    exact (QNF.B.S3.pkg.CC.chart k).chart.scaledEmbed_subset_imgBall
      (QNF.B.S3.pkg.CC.chart k).scale_four.le ⟨_, hsub4 _ (swarmW09C_symFlatMerB_mem_ball2 p), rfl⟩

private lemma p6a3_fourRaw_subset_closedBall4
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A) (kt : QNF.B.S3.S.κ × Fin 4) :
    Set.range (swarmW09CFourRawDisc QNF kt).framing ⊆
      (QNF.B.S3.pkg.CC.chart kt.1).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  rcases kt with ⟨k, ⟨t, ht⟩⟩
  match t, ht with
  | 0, _ => exact (QNF.B.S3.pkg.lift k).meridianA_in_ball2.trans (Set.image_mono h24)
  | 1, _ => exact (QNF.B.S3.pkg.lift k).meridianB_in_ball2.trans (Set.image_mono h24)
  | 2, _ =>
    rintro _ ⟨p, rfl⟩
    change (swarmW09CSymChart35 (QNF.B.S3.pkg.CC.chart k).chart).scaledEmbed
        (symFlatMeridianA swarmW09CSymEtaM p) ∈ _
    rw [swarmW09CSymChart35_scaledEmbed_eq]
    exact ⟨_, swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (swarmW09C_symFlatMerA_mem_ball2 p)), rfl⟩
  | 3, _ =>
    rintro _ ⟨p, rfl⟩
    change (swarmW09CSymChart35 (QNF.B.S3.pkg.CC.chart k).chart).scaledEmbed
        (symFlatMeridianB swarmW09CSymEtaM p) ∈ _
    rw [swarmW09CSymChart35_scaledEmbed_eq]
    exact ⟨_, swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (swarmW09C_symFlatMerB_mem_ball2 p)), rfl⟩

private lemma p6a3_fourRaw_disj_all
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A)
    (kt₁ kt₂ : QNF.B.S3.S.κ × Fin 4) (p q : StandardHandle)
    (hne : (kt₁, p) ≠ (kt₂, q)) :
    (swarmW09CFourRawDisc QNF kt₁).framing p ≠ (swarmW09CFourRawDisc QNF kt₂).framing q := by
  intro hEq
  let pkg := QNF.B.S3.pkg
  by_cases hk : kt₁.1 = kt₂.1
  · rcases kt₁ with ⟨k, t₁⟩; rcases kt₂ with ⟨k₂, t₂⟩; dsimp only at hk; subst hk
    let C := (pkg.CC.chart k).chart
    have hInj := C.scaledEmbed_injOn (pkg.CC.chart k).scale_four.le
    have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
      (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
    have h78_4 : Metric.ball (0 : Euc4) (7 / 8) ⊆ Metric.closedBall (0 : Euc4) 4 :=
      (Metric.ball_subset_ball (by norm_num : (7 / 8 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
    have hA_eq : ∀ u : StandardHandle, (pkg.lift k).meridianA.framing u =
        C.scaledEmbed (swarmModelMeridianA.framing u) := fun u => by
      have hL := pkg.lift_eq_canonical k
      have : ∀ (L : SwarmLiftedCliffordModel C (swarmW05_K_subset_obstacle QNF.B.S3.S)),
          L = pkg.CC.cliffordModel k → L.meridianA.framing u = C.scaledEmbed (swarmModelMeridianA.framing u) := by
        rintro L rfl; rfl
      exact this (pkg.lift k) hL
    have hB_eq : ∀ u : StandardHandle, (pkg.lift k).meridianB.framing u =
        C.scaledEmbed (swarmModelMeridianB.framing u) := fun u => by
      have hL := pkg.lift_eq_canonical k
      have : ∀ (L : SwarmLiftedCliffordModel C (swarmW05_K_subset_obstacle QNF.B.S3.S)),
          L = pkg.CC.cliffordModel k → L.meridianB.framing u = C.scaledEmbed (swarmModelMeridianB.framing u) := by
        rintro L rfl; rfl
      exact this (pkg.lift k) hL
    have hsymAB : ∀ u v : StandardHandle,
        (swarmW09CSymRawMerA (pkg.CC.chart k).scale_four).framing u ≠
          (swarmW09CSymRawMerB (pkg.CC.chart k).scale_four).framing v := fun u v h => by
      change (swarmW09CSymChart35 C).scaledEmbed (symFlatMeridianA swarmW09CSymEtaM u) =
        (swarmW09CSymChart35 C).scaledEmbed (symFlatMeridianB swarmW09CSymEtaM v) at h
      have h1 := (swarmW09CSymChart35 C).scaledEmbed_injOn
        (swarmW09CSymChart35_scale_four (pkg.CC.chart k).scale_four).le
        (h24 (swarmW09C_symFlatMerA_mem_ball2 u)) (h24 (swarmW09C_symFlatMerB_mem_ball2 v)) h
      have h0 := congrArg (fun z : Euc4 => z 0) h1
      change (1 / 8 : ℝ) * (u.1 : Euc 2) 0 = -1 + swarmW09CSymEtaM * (v.2 : Euc 2) 0 at h0
      have hu0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u.1 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp u.1.2))
      have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp v.2.2))
      unfold swarmW09CSymEtaM at h0; linarith
    have hA_symA : ∀ u v : StandardHandle,
        (pkg.lift k).meridianA.framing u ≠ (swarmW09CSymRawMerA (pkg.CC.chart k).scale_four).framing v := fun u v h => by
      rw [hA_eq u] at h
      change C.scaledEmbed _ = (swarmW09CSymChart35 C).scaledEmbed (symFlatMeridianA swarmW09CSymEtaM v) at h
      rw [swarmW09CSymChart35_scaledEmbed_eq] at h
      have h1 := hInj (h24 (swarmModelMeridianA_framing_subset_ball2 ⟨u, rfl⟩))
        (h78_4 (swarmW09C_sym35_symFlatMerA_mem_ball_7_8 v)) h
      exact Set.disjoint_left.mp swarmW09C_ball_7_8_disj_meridianA
        (swarmW09C_sym35_symFlatMerA_mem_ball_7_8 v) (h1 ▸ ⟨u, rfl⟩)
    have hA_symB : ∀ u v : StandardHandle,
        (pkg.lift k).meridianA.framing u ≠ (swarmW09CSymRawMerB (pkg.CC.chart k).scale_four).framing v := fun u v h => by
      rw [hA_eq u] at h
      change C.scaledEmbed _ = (swarmW09CSymChart35 C).scaledEmbed (symFlatMeridianB swarmW09CSymEtaM v) at h
      rw [swarmW09CSymChart35_scaledEmbed_eq] at h
      have h1 := hInj (h24 (swarmModelMeridianA_framing_subset_ball2 ⟨u, rfl⟩))
        (h78_4 (swarmW09C_sym35_symFlatMerB_mem_ball_7_8 v)) h
      exact Set.disjoint_left.mp swarmW09C_ball_7_8_disj_meridianA
        (swarmW09C_sym35_symFlatMerB_mem_ball_7_8 v) (h1 ▸ ⟨u, rfl⟩)
    have hB_symA : ∀ u v : StandardHandle,
        (pkg.lift k).meridianB.framing u ≠ (swarmW09CSymRawMerA (pkg.CC.chart k).scale_four).framing v := fun u v h => by
      rw [hB_eq u] at h
      change C.scaledEmbed _ = (swarmW09CSymChart35 C).scaledEmbed (symFlatMeridianA swarmW09CSymEtaM v) at h
      rw [swarmW09CSymChart35_scaledEmbed_eq] at h
      have h1 := hInj (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨u, rfl⟩))
        (h78_4 (swarmW09C_sym35_symFlatMerA_mem_ball_7_8 v)) h
      exact Set.disjoint_left.mp swarmW09C_ball_7_8_disj_meridianB
        (swarmW09C_sym35_symFlatMerA_mem_ball_7_8 v) (h1 ▸ ⟨u, rfl⟩)
    have hB_symB : ∀ u v : StandardHandle,
        (pkg.lift k).meridianB.framing u ≠ (swarmW09CSymRawMerB (pkg.CC.chart k).scale_four).framing v := fun u v h => by
      rw [hB_eq u] at h
      change C.scaledEmbed _ = (swarmW09CSymChart35 C).scaledEmbed (symFlatMeridianB swarmW09CSymEtaM v) at h
      rw [swarmW09CSymChart35_scaledEmbed_eq] at h
      have h1 := hInj (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨u, rfl⟩))
        (h78_4 (swarmW09C_sym35_symFlatMerB_mem_ball_7_8 v)) h
      exact Set.disjoint_left.mp swarmW09C_ball_7_8_disj_meridianB
        (swarmW09C_sym35_symFlatMerB_mem_ball_7_8 v) (h1 ▸ ⟨u, rfl⟩)
    fin_cases t₁ <;> fin_cases t₂
    · exact hne (congrArg (Prod.mk (k, 0)) (pkg.meridianA_framing_injective k hEq))
    · exact Set.disjoint_left.mp (pkg.lift k).meridians_disjoint ⟨p, rfl⟩ ⟨q, hEq.symm⟩
    · exact hA_symA p q hEq
    · exact hA_symB p q hEq
    · exact Set.disjoint_left.mp (pkg.lift k).meridians_disjoint.symm ⟨p, rfl⟩ ⟨q, hEq.symm⟩
    · exact hne (congrArg (Prod.mk (k, 1)) (pkg.meridianB_framing_injective k hEq))
    · exact hB_symA p q hEq
    · exact hB_symB p q hEq
    · exact hA_symA q p hEq.symm
    · exact hB_symA q p hEq.symm
    · exact hne (congrArg (Prod.mk (k, 2)) (swarmW09C_symRawMerA_inj (pkg.CC.chart k).scale_four hEq))
    · exact hsymAB p q hEq
    · exact hA_symB q p hEq.symm
    · exact hB_symB q p hEq.symm
    · exact hsymAB q p hEq.symm
    · exact hne (congrArg (Prod.mk (k, 3)) (swarmW09C_symRawMerB_inj (pkg.CC.chart k).scale_four hEq))
  · exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hk)
      (p6a3_fourRaw_subset_imgBall QNF kt₁ ⟨p, rfl⟩)
      (hEq ▸ p6a3_fourRaw_subset_imgBall QNF kt₂ ⟨q, rfl⟩)

private lemma p6a3_symRaw_disj_whitney
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A) (k l : QNF.B.S3.S.κ) :
    Disjoint (Set.range (swarmW09CSymRawMerA (QNF.B.S3.pkg.CC.chart k).scale_four).framing)
      (Set.range (QNF.B.S3.S.whitney l).core) ∧
    Disjoint (Set.range (swarmW09CSymRawMerB (QNF.B.S3.pkg.CC.chart k).scale_four).framing)
      (Set.range (QNF.B.S3.S.whitney l).core) := by
  constructor
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨x, hx⟩
    by_cases hkl : k = l
    · subst hkl
      have hQ := QNF.hQNF_own_sub k x (swarmW09CSymScale35 • symFlatMeridianA swarmW09CSymEtaM p)
        (swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (swarmW09C_symFlatMerA_mem_ball2 p)))
        (hx.trans (swarmW09CSymChart35_scaledEmbed_eq _ _))
      have h2 := hQ.2.2.1
      change 0 ≤ (3 / 5 : ℝ) * (-1 + swarmW09CSymEtaM * (p.2 : Euc 2) 0) at h2
      have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.2.2))
      unfold swarmW09CSymEtaM at h2; linarith
    · exact Set.disjoint_left.mp (QNF.hQNF_foreign k l hkl)
        (p6a3_fourRaw_subset_closedBall4 QNF (k, 2) ⟨p, rfl⟩) ⟨x, hx⟩
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨x, hx⟩
    by_cases hkl : k = l
    · subst hkl
      have hQ := QNF.hQNF_own_sub k x (swarmW09CSymScale35 • symFlatMeridianB swarmW09CSymEtaM p)
        (swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (swarmW09C_symFlatMerB_mem_ball2 p)))
        (hx.trans (swarmW09CSymChart35_scaledEmbed_eq _ _))
      have h0 := hQ.1
      change 0 ≤ (3 / 5 : ℝ) * (-1 + swarmW09CSymEtaM * (p.2 : Euc 2) 0) at h0
      have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.2.2))
      unfold swarmW09CSymEtaM at h0; linarith
    · exact Set.disjoint_left.mp (QNF.hQNF_foreign k l hkl)
        (p6a3_fourRaw_subset_closedBall4 QNF (k, 3) ⟨p, rfl⟩) ⟨x, hx⟩

private lemma p6a3_symRaw_disj_collar_and_band
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A) (k l : QNF.B.S3.S.κ) :
    (Disjoint (Set.range (swarmW09CSymRawMerA (QNF.B.S3.pkg.CC.chart k).scale_four).framing)
        (Set.range (QNF.B.S3.S.outerCollar l).collarMap) ∧
     Disjoint (Set.range (swarmW09CSymRawMerA (QNF.B.S3.pkg.CC.chart k).scale_four).framing)
        ((QNF.B.S3.S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖})) ∧
    (Disjoint (Set.range (swarmW09CSymRawMerB (QNF.B.S3.pkg.CC.chart k).scale_four).framing)
        (Set.range (QNF.B.S3.S.outerCollar l).collarMap) ∧
     Disjoint (Set.range (swarmW09CSymRawMerB (QNF.B.S3.pkg.CC.chart k).scale_four).framing)
        ((QNF.B.S3.S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖})) := by
  let S_A : Set Euc4 := (fun p : StandardHandle => swarmW09CSymScale35 • symFlatMeridianA swarmW09CSymEtaM p) '' Set.univ
  let S_B : Set Euc4 := (fun p : StandardHandle => swarmW09CSymScale35 • symFlatMeridianB swarmW09CSymEtaM p) '' Set.univ
  have hA_rng : Set.range (swarmW09CSymRawMerA (QNF.B.S3.pkg.CC.chart k).scale_four).framing =
      (QNF.B.S3.pkg.CC.chart k).chart.scaledEmbed '' S_A := by
    ext m; constructor
    · rintro ⟨p, rfl⟩
      refine ⟨swarmW09CSymScale35 • symFlatMeridianA swarmW09CSymEtaM p, ⟨p, trivial, rfl⟩, ?_⟩
      exact (swarmW09CSymChart35_scaledEmbed_eq _ _).symm
    · rintro ⟨_, ⟨p, _, rfl⟩, rfl⟩
      exact ⟨p, swarmW09CSymChart35_scaledEmbed_eq _ _⟩
  have hB_rng : Set.range (swarmW09CSymRawMerB (QNF.B.S3.pkg.CC.chart k).scale_four).framing =
      (QNF.B.S3.pkg.CC.chart k).chart.scaledEmbed '' S_B := by
    ext m; constructor
    · rintro ⟨p, rfl⟩
      refine ⟨swarmW09CSymScale35 • symFlatMeridianB swarmW09CSymEtaM p, ⟨p, trivial, rfl⟩, ?_⟩
      exact (swarmW09CSymChart35_scaledEmbed_eq _ _).symm
    · rintro ⟨_, ⟨p, _, rfl⟩, rfl⟩
      exact ⟨p, swarmW09CSymChart35_scaledEmbed_eq _ _⟩
  have hSA4 : S_A ⊆ Metric.closedBall (0 : Euc4) 4 := by
    rintro _ ⟨p, _, rfl⟩
    exact swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (swarmW09C_symFlatMerA_mem_ball2 p))
  have hSB4 : S_B ⊆ Metric.closedBall (0 : Euc4) 4 := by
    rintro _ ⟨p, _, rfl⟩
    exact swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (swarmW09C_symFlatMerB_mem_ball2 p))
  have hSA_not : ∀ z ∈ S_A, close2CornerEmbedUnit true ((QNF.B.setup.itemC (QNF.B.eκ k)).ε_c • z) ∉
      Metric.thickening ((QNF.B.setup.itemR (QNF.B.eκ k)).r_e) parabLensBdry4D := by
    rintro _ ⟨p, _, rfl⟩ hth
    have hbox := swarmW09C_sym35_thickening_box (QNF.B.setup.itemC (QNF.B.eκ k)).hε_c_pos
      (QNF.B.setup.itemC (QNF.B.eκ k)).hε_c_le (swarmW09C_itemR_re_lt_div30 QNF.B.setup (QNF.B.eκ k))
      (swarmW09C_symFlatMerA_mem_ball2 p) hth
    have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.2.2))
    have hz2 : (symFlatMeridianA swarmW09CSymEtaM p) 2 ≤ -15 / 16 := by
      change -1 + swarmW09CSymEtaM * (p.2 : Euc 2) 0 ≤ -15 / 16; unfold swarmW09CSymEtaM; linarith
    rcases hbox.2.2 with ⟨_, h2⟩ | ⟨h2, _⟩
    · linarith
    · have := abs_lt.mp h2; linarith
  have hSB_not : ∀ z ∈ S_B, close2CornerEmbedUnit true ((QNF.B.setup.itemC (QNF.B.eκ k)).ε_c • z) ∉
      Metric.thickening ((QNF.B.setup.itemR (QNF.B.eκ k)).r_e) parabLensBdry4D := by
    rintro _ ⟨p, _, rfl⟩ hth
    have hbox := swarmW09C_sym35_thickening_box (QNF.B.setup.itemC (QNF.B.eκ k)).hε_c_pos
      (QNF.B.setup.itemC (QNF.B.eκ k)).hε_c_le (swarmW09C_itemR_re_lt_div30 QNF.B.setup (QNF.B.eκ k))
      (swarmW09C_symFlatMerB_mem_ball2 p) hth
    have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.2.2))
    have hz0 : (symFlatMeridianB swarmW09CSymEtaM p) 0 ≤ -15 / 16 := by
      change -1 + swarmW09CSymEtaM * (p.2 : Euc 2) 0 ≤ -15 / 16; unfold swarmW09CSymEtaM; linarith
    rcases hbox.2.2 with ⟨h0, _⟩ | ⟨_, h0⟩
    · have := abs_lt.mp h0; linarith
    · linarith
  rw [hA_rng, hB_rng]
  exact ⟨⟨QNF.hCol_all_disj_of_not_thick k l S_A hSA4 hSA_not,
      QNF.hBand_all_disj_of_not_thick k l S_A hSA4 hSA_not⟩,
    ⟨QNF.hCol_all_disj_of_not_thick k l S_B hSB4 hSB_not,
      QNF.hBand_all_disj_of_not_thick k l S_B hSB4 hSB_not⟩⟩

private structure P6A3SingleTubeOut
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A)
    (kt : QNF.B.S3.S.κ × Fin 4) (v : ClosedD2) (g_push : CInfFramedSphere M K)
    (u_g : SphereS2) (ρ_cap' : ℝ) (E_base : Set M) where
  M_raw : CInfFramedDisc (swarmW09CFourBdy QNF kt)
  M_tubed : CInfFramedDisc (swarmW09CFourBdy QNF kt)
  g_clear : CInfFramedSphere M K
  ρ_s : ℝ
  imgBall : Set M
  flip_b : Bool
  hρ_pos : 0 < ρ_s
  hρ_lt : ρ_s < ρ_cap'
  hraw_core : M_raw.core = (swarmW09CFourRawDisc QNF kt).core
  hgc_flip : ∀ y : SphereS2, g_clear.core y =
    (QNF.B.S3.S.G' (swarmW09CFourTarget QNF kt)).parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b y)
  hgc_rng_core : Set.range g_clear.core =
    Set.range ((QNF.B.S3.S.G' (swarmW09CFourTarget QNF kt)).parallelPushoff v)
  hgc_rng : Set.range g_clear.framing ⊆ Set.range g_push.framing
  hprep : PreparedFramedPipeReplacement M_raw M_tubed g_clear
  hbij : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (M_tubed.extMap (handleToEuc4 p)) ∘ M_tubed.extMap) (handleToEuc4 p))
  hout_316 : ∀ p : StandardHandle, (3 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    M_tubed.framing p = (swarmW09CFourRawDisc QNF kt).framing p
  hin_added : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ < 3 / 16 →
    M_tubed.framing p ∈
      (swarmW09CFourRawDisc QNF kt).framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 3 / 8} ∪
        imgBall ∪ Set.range g_clear.framing
  hclear : Disjoint (Set.range M_tubed.framing) (stage3WhitneyObstacle P QNF.B.S3.S.F')
  hrng_sub : Set.range M_tubed.framing ⊆
    Set.range (swarmW09CFourRawDisc QNF kt).framing ∪ imgBall ∪ Set.range g_clear.framing
  himg_sub_F : imgBall ⊆ Set.range (QNF.B.S3.S.F' (swarmW09CFourTarget QNF kt)).framing
  himg_disj_base : Disjoint imgBall E_base
  hcore_out : ∀ x : ClosedD2, (3 / 8 : ℝ) * ρ_s ≤ ‖(x : Euc 2)‖ →
    M_tubed.core x = (swarmW09CFourRawDisc QNF kt).core x
  hcore_tube_mem : ∀ x : ClosedD2, 1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x : Euc 2)‖ →
    ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s → M_tubed.core x ∈ imgBall
  hcore_in : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ_s) →
    M_tubed.core x = (QNF.B.S3.S.G' (swarmW09CFourTarget QNF kt)).parallelPushoff v
      (swarmW12SphereFlipHomeo u_g flip_b
        (swarmW10StereoAtInv u_g ((16 / (3 * ρ_s ^ 2)) • (x : Euc 2))))
  htube_inj : Set.InjOn M_tubed.core
    {x : ClosedD2 | 1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x : Euc 2)‖ ∧
      ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s}
  hD_tube_disj : ∀ x₁ x₂ : ClosedD2,
    1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x₁ : Euc 2)‖ → ‖(x₁ : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s →
    (3 / 8 : ℝ) * ρ_s ≤ ‖(x₂ : Euc 2)‖ → M_tubed.core x₁ ≠ M_tubed.core x₂
  hg_tube_disj : ∀ x₁ x₂ : ClosedD2,
    1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x₁ : Euc 2)‖ → ‖(x₁ : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s →
    ‖(x₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ_s) → M_tubed.core x₁ ≠ M_tubed.core x₂

private lemma p6a3_rawMer_disj_coreSurface
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A) (k : B.S3.S.κ) :
    Disjoint (Set.range (B.S3.pkg.lift k).meridianA.core)
      (B.S3.pkg.lift k).model.toThickened.coreSurface ∧
    Disjoint (Set.range (B.S3.pkg.lift k).meridianB.core)
      (B.S3.pkg.lift k).model.toThickened.coreSurface := by
  let L := B.S3.pkg.lift k
  let C := (B.S3.pkg.CC.chart k).chart
  have hInj : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) :=
    C.scaledEmbed_injOn (B.S3.pkg.CC.chart k).scale_four.le
  have hT_sub4 : DiffTop.CliffordTorus 1 ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]; linarith [hz.1, hz.2]
    nlinarith [norm_nonneg z]
  have hrot_norm : ∀ θ : ℝ, ‖rotAngle2D θ torusBaseE0‖ = 1 := fun θ => by
    have hsq : ‖rotAngle2D θ torusBaseE0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [rotAngle2D, torusBaseE0, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (rotAngle2D θ torusBaseE0)]
  constructor
  · rw [Set.disjoint_left]; rintro m ⟨x, rfl⟩ hcore
    rw [L.body_eq] at hcore
    obtain ⟨w, hwT, hwm⟩ := hcore.1
    have hx_eq : L.meridianA.core x ∈ C.scaledEmbed ''
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ swarmMeridianRadiusA ∧
          (euc4ToEuc2Prod z).2 = swarmMeridianNormalA} :=
      L.meridianA_core_eq ▸ ⟨x, rfl⟩
    obtain ⟨z, ⟨hz1, hz2⟩, hzm⟩ := hx_eq
    have hnA : ‖swarmMeridianNormalA‖ = 1 + 1 / 64 := by
      unfold swarmMeridianNormalA; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hrot_norm, mul_one]
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      unfold swarmMeridianRadiusA at hz1; rw [hz2, hnA] at hsq
      nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1]
    have hzw : z = w := hInj hz4 (hT_sub4 hwT) (hzm.trans hwm.symm)
    subst hzw
    have hnorm2 : ‖(euc4ToEuc2Prod z).2‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [hwT.2]
    rw [hz2, hnA] at hnorm2; norm_num at hnorm2
  · rw [Set.disjoint_left]; rintro m ⟨x, rfl⟩ hcore
    rw [L.body_eq] at hcore
    obtain ⟨w, hwT, hwm⟩ := hcore.1
    have hx_eq : L.meridianB.core x ∈ C.scaledEmbed ''
        {z : Euc4 | (euc4ToEuc2Prod z).1 = swarmMeridianNormalB ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ swarmMeridianRadiusB} :=
      L.meridianB_core_eq ▸ ⟨x, rfl⟩
    obtain ⟨z, ⟨hz1, hz2⟩, hzm⟩ := hx_eq
    have hnB : ‖swarmMeridianNormalB‖ = 1 - 1 / 64 := by
      unfold swarmMeridianNormalB; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hrot_norm, mul_one]
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      unfold swarmMeridianRadiusB at hz2; rw [hz1, hnB] at hsq
      nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).2]
    have hzw : z = w := hInj hz4 (hT_sub4 hwT) (hzm.trans hwm.symm)
    subst hzw
    have hnorm1 : ‖(euc4ToEuc2Prod z).1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [hwT.1]
    rw [hz1, hnB] at hnorm1; norm_num at hnorm1

set_option maxHeartbeats 3200000 in
/-- **Main Unified 4-Family Tubing Theorem (`swarmW09C_exists_unifiedFourTubing`)**:
Unconditionally builds `SwarmW09CUnifiedFourTubing QNF` for any `QNF : SwarmW09CStage3BundleWithQNF`. -/
theorem swarmW09C_exists_unifiedFourTubing
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A) :
    Nonempty (SwarmW09CUnifiedFourTubing QNF) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  let B := QNF.B
  let S := B.S3.S
  let pkg := B.S3.pkg
  let setup := B.setup
  let Gfill := setup.Gfill
  let Obs := pkg.bodyObstacle_v4
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  -- Step 1: Closed global obstacle sets
  have hCol_cl : IsClosed (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) :=
    S.outerCollar_lf.isClosed_iUnion fun l => (isCompact_range (S.outerCollar l).isEmbedding.continuous).isClosed
  have hCh_lf : LocallyFinite (fun l : S.κ => (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) :=
    pkg.CC.locally_finite.subset fun l =>
      (pkg.CC.chart l).chart.scaledEmbed_subset_imgBall (pkg.CC.chart l).scale_four.le
  have hCh_cl : IsClosed (⋃ l : S.κ, (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) :=
    hCh_lf.isClosed_iUnion fun l =>
      ((isCompact_closedBall (0 : Euc4) 4).image_of_continuousOn
        ((pkg.CC.chart l).chart.scaledEmbed_continuousOn (pkg.CC.chart l).scale_four.le)).isClosed
  have hObs_cl : IsClosed Obs := by
    unfold Obs SwarmW07CliffordPackage.bodyObstacle_v4
    refine (P.isClosed_K_union_bdy.union
      ((S.FG'_lf.subset fun i => (S.F' i).range_core_subset.trans Set.subset_union_left).isClosed_iUnion
        fun i => (isCompact_range (S.F' i).core.continuous).isClosed)).union ?_ |>.union ?_
    · refine (S.outerCollar_lf.subset fun l => Set.image_subset_range _ _).isClosed_iUnion fun l => ?_
      have hhc : IsCompact outerCollarClosedHalf :=
        (isClosed_le continuous_const (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm).isCompact
      exact (hhc.image (S.outerCollar l).isEmbedding.continuous).isClosed
    · refine (pkg.CC.locally_finite.subset fun l => pkg.body_and_puncture_subset_imgBall l).isClosed_iUnion fun l => ?_
      exact ((pkg.lift l).model.toThickened.isCompact_thickening.union
        (isCompact_range (pkg.lift l).punctureCap.disc.framing.continuous)).isClosed
  have hWfr_cl : IsClosed (⋃ l : S.κ, Set.range (S.whitney l).framing) :=
    S.whitney_lf.isClosed_iUnion fun l => (isCompact_range (S.whitney l).framing.continuous).isClosed
  have hWband_cl : IsClosed (⋃ l : S.κ, (S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
    (S.whitney_lf.subset fun l => Set.image_subset_range _ _).isClosed_iUnion fun l =>
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (S.whitney l).framing.continuous).isClosed
  have hBP_cl : IsClosed (⋃ l : S.κ,
      (pkg.lift l).model.toThickened.thickening ∪ Set.range (pkg.lift l).punctureCap.disc.framing) :=
    (pkg.CC.locally_finite.subset fun l => pkg.body_and_puncture_subset_imgBall l).isClosed_iUnion fun l =>
      ((pkg.lift l).model.toThickened.isCompact_thickening.union
        (isCompact_range (pkg.lift l).punctureCap.disc.framing.continuous)).isClosed
  have hOutMer_cl : IsClosed (⋃ lb : S.κ × Bool,
      pkg.rawMeridianFraming lb.1 lb.2 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    have hlf : LocallyFinite (fun lb : S.κ × Bool =>
        pkg.rawMeridianFraming lb.1 lb.2 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
      (p6a3_locallyFinite_reindex pkg.CC.locally_finite (f := Prod.fst) fun k =>
        ((Set.finite_singleton (k, false)).union (Set.finite_singleton (k, true))).subset
          fun ⟨l, b⟩ hl => by subst hl; cases b <;> simp).subset fun lb =>
        (Set.image_subset_range _ _).trans (pkg.rawMeridianFraming_subset_imgBall lb.1 lb.2)
    exact hlf.isClosed_iUnion fun lb =>
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (by cases lb.2 <;> [exact (pkg.lift lb.1).meridianA.framing.continuous;
          exact (pkg.lift lb.1).meridianB.framing.continuous])).isClosed
  have hCoreU_sub : ∀ l : S.κ,
      (swarmW09CSymChart35 (pkg.CC.chart l).chart).scaledEmbed '' swarmW09CSymCoreUnivBox ⊆
        (pkg.CC.chart l).chart.imgBall := fun l => by
    rintro _ ⟨z, hz, rfl⟩
    rw [swarmW09CSymChart35_scaledEmbed_eq]
    exact (pkg.CC.chart l).chart.scaledEmbed_subset_imgBall (pkg.CC.chart l).scale_four.le
      ⟨_, swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (swarmW09C_symCoreUnivBox_subset_ball2 hz)), rfl⟩
  have hRibU_sub : ∀ l : S.κ,
      (swarmW09CSymChart35 (pkg.CC.chart l).chart).scaledEmbed '' swarmW09CSymRibUnivBox ⊆
        (pkg.CC.chart l).chart.imgBall := fun l => by
    rintro _ ⟨z, hz, rfl⟩
    rw [swarmW09CSymChart35_scaledEmbed_eq]
    exact (pkg.CC.chart l).chart.scaledEmbed_subset_imgBall (pkg.CC.chart l).scale_four.le
      ⟨_, swarmW09C_sym35_mem_closedBall4 (swarmW09C_symRibUnivBox_subset_closedBall2 hz), rfl⟩
  have hCoreU_cl : IsClosed (⋃ l : S.κ,
      (swarmW09CSymChart35 (pkg.CC.chart l).chart).scaledEmbed '' swarmW09CSymCoreUnivBox) :=
    (pkg.CC.locally_finite.subset hCoreU_sub).isClosed_iUnion fun l =>
      (swarmW09C_isCompact_symCoreUnivBox.image_of_continuousOn
        ((swarmW09CSymChart35 (pkg.CC.chart l).chart).scaledEmbed_continuousOn
          (swarmW09CSymChart35_scale_four (pkg.CC.chart l).scale_four).le |>.mono
          (swarmW09C_symCoreUnivBox_subset_ball2.trans h24))).isClosed
  have hRibU_cl : IsClosed (⋃ l : S.κ,
      (swarmW09CSymChart35 (pkg.CC.chart l).chart).scaledEmbed '' swarmW09CSymRibUnivBox) :=
    (pkg.CC.locally_finite.subset hRibU_sub).isClosed_iUnion fun l =>
      (swarmW09C_isCompact_symRibUnivBox.image_of_continuousOn
        ((swarmW09CSymChart35 (pkg.CC.chart l).chart).scaledEmbed_continuousOn
          (swarmW09CSymChart35_scale_four (pkg.CC.chart l).scale_four).le |>.mono
          (swarmW09C_symRibUnivBox_subset_closedBall2.trans
            (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4))))).isClosed
  -- Step 2: Fiber finiteness for `swarmW09CFourTarget QNF` and strip-ellipse covers `E_disc i`
  have hTarg_eq : ∀ kt : S.κ × Fin 4,
      swarmW09CFourTarget QNF kt =
        pairArcIndex A setup.col.D.pair (B.eκ kt.1, decide (kt.2 = 1 ∨ kt.2 = 3)) := by
    rintro ⟨k, t⟩; fin_cases t
    · simpa [swarmW09CFourTarget, pairArcIndex, Stage3WhitneyDoublePointPair.endpoint] using B.hpair_snd k
    · simpa [swarmW09CFourTarget, pairArcIndex, Stage3WhitneyDoublePointPair.endpoint] using B.hpair_fst k
    · simpa [swarmW09CFourTarget, pairArcIndex, Stage3WhitneyDoublePointPair.endpoint] using B.hpair_snd k
    · simpa [swarmW09CFourTarget, pairArcIndex, Stage3WhitneyDoublePointPair.endpoint] using B.hpair_fst k
  have hFib_fin : ∀ i : ι, {kt : S.κ × Fin 4 | swarmW09CFourTarget QNF kt = i}.Finite := fun i => by
    have h1 := swarmW04H_finite_arcs_on_disc setup.col i
    have hsub : {kt : S.κ × Fin 4 | swarmW09CFourTarget QNF kt = i} ⊆
        (⋃ a ∈ {a | pairArcIndex A setup.col.D.pair a = i},
          ({(B.eκ.symm a.1, (0 : Fin 4)), (B.eκ.symm a.1, (1 : Fin 4)),
            (B.eκ.symm a.1, (2 : Fin 4)), (B.eκ.symm a.1, (3 : Fin 4))} : Set (S.κ × Fin 4))) := by
      rintro ⟨k, t⟩ hk
      refine Set.mem_iUnion₂.mpr ⟨(B.eκ k, decide (t = 1 ∨ t = 3)), (hTarg_eq (k, t)).symm.trans hk, ?_⟩
      fin_cases t <;> simp
    exact (h1.biUnion fun _ _ => by simp).subset hsub
  have hE_ex : ∀ i : ι, ∃ (N : ℕ) (E : Fin N → EmbeddedDisc2D),
      (∀ r_idx, (E r_idx).disc ⊆ OpenD2) ∧
      (Pairwise fun r₁ r₂ => Disjoint (E r₁).disc (E r₂).disc) ∧
      (∀ r_idx, ∃ k' side, pairArcIndex A setup.col.D.pair (k', side) = i ∧
        (E r_idx).disc ⊆ swarmW04HStripDiffeo setup.col k' side ''
          {w : Euc 2 | |w 0| ≤ 1 / 4 + setup.δ_s k' side ∧ |w 1| ≤ setup.δ_s k' side}) ∧
      (∀ u : ClosedD2, (S.F' i).core u ∈ (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) →
        ∃ r_idx, u.1 ∈ (E r_idx).disc) := fun i => by
    obtain ⟨N, E, hsub, hpw, hrect, hcov⟩ :=
      swarmW10_stripEllipses_of_collarData setup.col setup.δ_s
        setup.hδ_s_pos setup.hδ_s_lt setup.hr_1 setup.hr_2 i
    refine ⟨N, E, hsub, hpw, hrect, fun u hu => hcov u ?_⟩
    rw [← B.hcoreF i]
    obtain ⟨l, hl⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨B.eκ l, by rwa [← B.houterCollar_eq l]⟩
  choose N_disc E_disc hE_sub hE_pw hE_rect hE_cov using hE_ex
  -- Step 3: Canonical unique sheet hit `y_hit kt` for ALL 4 raw meridian families
  have hHit_ex : ∀ kt : S.κ × Fin 4, ∃ y_hit : ClosedD2,
      (swarmW09CFourRawDisc QNF kt).core ⟨0, mem_closedBall_self zero_le_one⟩ =
        (S.F' (swarmW09CFourTarget QNF kt)).core y_hit ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (swarmW09CFourRawDisc QNF kt))
        (discCoreMap4D (S.F' (swarmW09CFourTarget QNF kt))) 0 y_hit.1 ∧
      y_hit.1 ∈ OpenD2 ∧
      y_hit.1 ∉ swarmW07SheetDP S (swarmW09CFourTarget QNF kt) ∧
      (∀ r_idx : Fin (N_disc (swarmW09CFourTarget QNF kt)), y_hit.1 ∉ (E_disc _ r_idx).disc) ∧
      (∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
        (swarmW09CFourRawDisc QNF kt).framing p ∉ stage3WhitneyObstacle P S.F') ∧
      (∀ (j : ι) (x y : ClosedD2), (swarmW09CFourRawDisc QNF kt).core x = (S.F' j).core y →
        j = swarmW09CFourTarget QNF kt ∧ x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = y_hit) ∧
      Function.Injective (swarmW09CFourRawDisc QNF kt).framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((swarmW09CFourRawDisc QNF kt).extMap (handleToEuc4 p)) ∘
          (swarmW09CFourRawDisc QNF kt).extMap) (handleToEuc4 p))) := by
    rintro ⟨k, t⟩
    have hL_eq : pkg.lift k = pkg.CC.cliffordModel k := pkg.lift_eq_canonical k
    fin_cases t
    · -- t = 0: canonical meridianA
      obtain ⟨x_hit, y_hit, hhit, htr, huniq⟩ := swarmW07_meridianA_unique_sheet_hit pkg.CC k
      have hoff : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
          (pkg.CC.cliffordModel k).meridianA.framing p ∉ stage3WhitneyObstacle P S.F' := fun p hp hobs =>
        hp ((swarmModelMeridianA_framing_mem_planes_iff p).mp
          (pkg.CC.clean k _ (h24 (swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩)) hobs))
      have hx0 : x_hit = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (by
        by_contra hne
        exact hoff (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩) hne (hhit ▸ Or.inr (mem_iUnion.mpr ⟨_, y_hit, rfl⟩)))
      subst hx0
      have hmem_img : (pkg.CC.cliffordModel k).meridianA.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈
          (pkg.CC.chart k).chart.imgBall :=
        (pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (pkg.CC.chart k).scale_four.le
          (Set.image_mono h24 ((pkg.CC.cliffordModel k).meridianA_in_ball2 ⟨_, rfl⟩))
      have hy_open : y_hit.1 ∈ OpenD2 := by
        by_contra hnot
        exact Set.disjoint_left.mp (pkg.CC.avoids_K_bdy k) (hhit ▸ hmem_img)
          (Or.inr (mem_iUnion.mpr ⟨_, swarmW03_core_mem_boundary_of_not_open (S.F' _) y_hit hnot⟩))
      have hy_notDP : y_hit.1 ∉ swarmW07SheetDP S (S.whitneyPair k).secondDisc := by
        rintro ⟨hy_cl, l, v, hne, hEq⟩
        obtain ⟨hl, _, hv⟩ := huniq l ⟨0, mem_closedBall_self zero_le_one⟩ v (hhit.trans (by convert hEq))
        exact hne (Prod.ext hl (hv.trans (Subtype.ext rfl)))
      have hy_notE : ∀ r_idx, y_hit.1 ∉ (E_disc (S.whitneyPair k).secondDisc r_idx).disc := fun r_idx hmem => by
        obtain ⟨k', side, hidx, hrect⟩ := hE_rect (S.whitneyPair k).secondDisc r_idx
        have hyA_eq : (A.F (setup.col.D.pair (B.eκ k)).secondDisc).core y_hit =
            (setup.itemC (B.eκ k)).cornerChart.chart.scaledEmbed (euc2ProdToEuc4 (0, swarmMeridianNormalA)) := by
          rw [← B.hpair_snd k, ← B.hcoreF, ← hhit, ← B.hchart_eq k]
          change (pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianA.core ⟨0, mem_closedBall_self zero_le_one⟩) = _
          congr 1; rw [swarmModelMeridianA_core_apply]; simp [swarmDiskShift2D]
        exact setup.meridianA_hit_not_mem_stripBox (B.eκ k) hyA_eq k' side (hidx.trans (B.hpair_snd k)) (hrect hmem)
      have hbij_A := swarmLift_meridianA_bij_fderiv (pkg.CC.chart k).chart (pkg.CC.chart k).scale_four
        (swarmW05_K_subset_obstacle S) (pkg.CC.body_clear k) (pkg.CC.puncture_clear k)
      have htrL : ∀ (L : SwarmLiftedCliffordModel (pkg.CC.chart k).chart (swarmW05_K_subset_obstacle S)),
          L = pkg.CC.cliffordModel k →
          L.meridianA.core ⟨0, mem_closedBall_self zero_le_one⟩ = (S.F' (S.whitneyPair k).secondDisc).core y_hit ∧
          IsManifoldTransverseAt 4 (discCoreMap4D L.meridianA) (discCoreMap4D (S.F' (S.whitneyPair k).secondDisc)) 0 y_hit.1 ∧
          (∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 → L.meridianA.framing p ∉ stage3WhitneyObstacle P S.F') ∧
          (∀ l u v, L.meridianA.core u = (S.F' l).core v →
            l = (S.whitneyPair k).secondDisc ∧ u = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ v = y_hit) ∧
          (∀ p : StandardHandle, Function.Bijective
            (fderiv ℝ (chartAt Euc4 (L.meridianA.extMap (handleToEuc4 p)) ∘ L.meridianA.extMap) (handleToEuc4 p))) := by
        rintro L rfl; exact ⟨hhit, htr, hoff, huniq, hbij_A⟩
      obtain ⟨h1, h2, h6, h7, h9⟩ := htrL (pkg.lift k) hL_eq
      exact ⟨y_hit, h1, h2, hy_open, hy_notDP, hy_notE, h6, h7, pkg.meridianA_framing_injective k, h9⟩
    · -- t = 1: canonical meridianB
      obtain ⟨x_hit, y_hit, hhit, htr, huniq⟩ := swarmW07_meridianB_unique_sheet_hit pkg.CC k
      have hoff : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
          (pkg.CC.cliffordModel k).meridianB.framing p ∉ stage3WhitneyObstacle P S.F' := fun p hp hobs =>
        hp ((swarmModelMeridianB_framing_mem_planes_iff p).mp
          (pkg.CC.clean k _ (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)) hobs))
      have hx0 : x_hit = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (by
        by_contra hne
        exact hoff (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩) hne (hhit ▸ Or.inr (mem_iUnion.mpr ⟨_, y_hit, rfl⟩)))
      subst hx0
      have hmem_img : (pkg.CC.cliffordModel k).meridianB.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈
          (pkg.CC.chart k).chart.imgBall :=
        (pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (pkg.CC.chart k).scale_four.le
          (Set.image_mono h24 ((pkg.CC.cliffordModel k).meridianB_in_ball2 ⟨_, rfl⟩))
      have hy_open : y_hit.1 ∈ OpenD2 := by
        by_contra hnot
        exact Set.disjoint_left.mp (pkg.CC.avoids_K_bdy k) (hhit ▸ hmem_img)
          (Or.inr (mem_iUnion.mpr ⟨_, swarmW03_core_mem_boundary_of_not_open (S.F' _) y_hit hnot⟩))
      have hy_notDP : y_hit.1 ∉ swarmW07SheetDP S (S.whitneyPair k).firstDisc := by
        rintro ⟨hy_cl, l, v, hne, hEq⟩
        obtain ⟨hl, _, hv⟩ := huniq l ⟨0, mem_closedBall_self zero_le_one⟩ v (hhit.trans (by convert hEq))
        exact hne (Prod.ext hl (hv.trans (Subtype.ext rfl)))
      have hy_notE : ∀ r_idx, y_hit.1 ∉ (E_disc (S.whitneyPair k).firstDisc r_idx).disc := fun r_idx hmem => by
        obtain ⟨k', side, hidx, hrect⟩ := hE_rect (S.whitneyPair k).firstDisc r_idx
        have hyB_eq : (A.F (setup.col.D.pair (B.eκ k)).firstDisc).core y_hit =
            (setup.itemC (B.eκ k)).cornerChart.chart.scaledEmbed (euc2ProdToEuc4 (swarmMeridianNormalB, 0)) := by
          rw [← B.hpair_fst k, ← B.hcoreF, ← hhit, ← B.hchart_eq k]
          change (pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianB.core ⟨0, mem_closedBall_self zero_le_one⟩) = _
          congr 1; rw [swarmModelMeridianB_core_apply]; simp [swarmDiskShift2D]
        exact setup.meridianB_hit_not_mem_stripBox (B.eκ k) hyB_eq k' side (hidx.trans (B.hpair_fst k)) (hrect hmem)
      have hbij_B := swarmLift_meridianB_bij_fderiv (pkg.CC.chart k).chart (pkg.CC.chart k).scale_four
        (swarmW05_K_subset_obstacle S) (pkg.CC.body_clear k) (pkg.CC.puncture_clear k)
      have htrL : ∀ (L : SwarmLiftedCliffordModel (pkg.CC.chart k).chart (swarmW05_K_subset_obstacle S)),
          L = pkg.CC.cliffordModel k →
          L.meridianB.core ⟨0, mem_closedBall_self zero_le_one⟩ = (S.F' (S.whitneyPair k).firstDisc).core y_hit ∧
          IsManifoldTransverseAt 4 (discCoreMap4D L.meridianB) (discCoreMap4D (S.F' (S.whitneyPair k).firstDisc)) 0 y_hit.1 ∧
          (∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 → L.meridianB.framing p ∉ stage3WhitneyObstacle P S.F') ∧
          (∀ l u v, L.meridianB.core u = (S.F' l).core v →
            l = (S.whitneyPair k).firstDisc ∧ u = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ v = y_hit) ∧
          (∀ p : StandardHandle, Function.Bijective
            (fderiv ℝ (chartAt Euc4 (L.meridianB.extMap (handleToEuc4 p)) ∘ L.meridianB.extMap) (handleToEuc4 p))) := by
        rintro L rfl; exact ⟨hhit, htr, hoff, huniq, hbij_B⟩
      obtain ⟨h1, h2, h6, h7, h9⟩ := htrL (pkg.lift k) hL_eq
      exact ⟨y_hit, h1, h2, hy_open, hy_notDP, hy_notE, h6, h7, pkg.meridianB_framing_injective k, h9⟩
    · -- t = 2: symRawMerA
      obtain ⟨y_hit, h1, h2, h3, h4, h5_box, h6, h7⟩ := swarmW09C_symRawMerA_unique_hit QNF k
      refine ⟨y_hit, h1, h2, h3, h4, fun r_idx hmem => ?_, h6, h7,
        swarmW09C_symRawMerA_inj (pkg.CC.chart k).scale_four,
        swarmW09C_symRawMerA_bij (pkg.CC.chart k).scale_four⟩
      obtain ⟨k', side, hidx, hrect⟩ := hE_rect (S.whitneyPair k).secondDisc r_idx
      exact h5_box k' side hidx (hrect hmem)
    · -- t = 3: symRawMerB
      obtain ⟨y_hit, h1, h2, h3, h4, h5_box, h6, h7⟩ := swarmW09C_symRawMerB_unique_hit QNF k
      refine ⟨y_hit, h1, h2, h3, h4, fun r_idx hmem => ?_, h6, h7,
        swarmW09C_symRawMerB_inj (pkg.CC.chart k).scale_four,
        swarmW09C_symRawMerB_bij (pkg.CC.chart k).scale_four⟩
      obtain ⟨k', side, hidx, hrect⟩ := hE_rect (S.whitneyPair k).firstDisc r_idx
      exact h5_box k' side hidx (hrect hmem)
  choose y_hit hy_eq hy_tr hy_open hy_notDP hy_notE hy_off0 hy_uniq hy_inj hy_bij using hHit_ex
  -- Step 4: Dual-sphere `A.G i` clearances (INCLUDING Whitney bands `7/16 ≤ ‖p.1‖`!), `G–G` transversality & stability
  have hG_disj_col : ∀ i : ι, Disjoint (Set.range (A.G i).core)
      (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) := fun i => by
    rw [Set.disjoint_iUnion_right]; intro l
    rw [B.houterCollar_eq l, Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨p, hp⟩
    have hN : (A.G i).core u ∈ setup.C.F.N (B.eκ l) := by
      have hc : (setup.col.outerCollar (B.eκ l)).collarMap p = (setup.itemR (B.eκ l)).collarExt (handleToEuc4 p.1) :=
        ((setup.itemR (B.eκ l)).collarExt_eq p).symm
      rw [← hp, hc]
      exact interior_subset ((setup.itemR (B.eκ l)).collarExt_sub_N
        ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
    exact Set.disjoint_left.mp (setup.C.F.N_avoid (B.eκ l)) hN (Or.inr (mem_iUnion.mpr ⟨i, u, rfl⟩))
  have hG_disj_wband : ∀ i : ι, Disjoint (Set.range (A.G i).core)
      (⋃ l : S.κ, (S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := fun i => by
    rw [Set.disjoint_iUnion_right]; intro l
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨p, hp, hpeq⟩
    have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1) ∈ close2CollarDomain := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hp' : (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := hp; linarith
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [norm_le_one_of_closedD2 p.1]
      · linarith [norm_le_one_of_closedD2 p.2]
    have hN : (A.G i).core u ∈ setup.C.F.N (B.eκ l) := by
      rw [← hpeq, QNF.hWd_band l p hp]
      exact interior_subset ((setup.itemR (B.eκ l)).collarExt_sub_N ⟨_, hdom, rfl⟩)
    exact Set.disjoint_left.mp (setup.C.F.N_avoid (B.eκ l)) hN (Or.inr (mem_iUnion.mpr ⟨i, u, rfl⟩))
  have hG_disj_ch : ∀ i : ι, Disjoint (Set.range (A.G i).core)
      (⋃ l : S.κ, (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) := fun i => by
    rw [Set.disjoint_iUnion_right]; intro l
    exact ((pkg.CC.avoids_G l i).mono_left
      ((pkg.CC.chart l).chart.scaledEmbed_subset_imgBall (pkg.CC.chart l).scale_four.le)).symm.mono_left
      (by rw [B.hG_eq])
  have hG_av_Obs : ∀ (i : ι) (y : SphereS2), y ≠ Gfill.u₀ i → (A.G i).core y ∉ Obs := fun i y hy hobs => by
    rcases hobs with (hSt | hCol) | hBP
    · rcases hSt with (hK | hbdy) | hFs
      · exact Set.disjoint_left.mp (A.G i).disjoint_K ((A.G i).range_core_subset ⟨y, rfl⟩) hK
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hbdy
        exact Set.disjoint_left.mp (A.G_disj_bdy i j) ((A.G i).range_core_subset ⟨y, rfl⟩) hj
      · obtain ⟨j, x, hx⟩ := mem_iUnion.mp hFs
        rw [B.hcoreF j] at hx
        by_cases hji : j = i
        · subst hji; exact hy (A.diag_unique j x (Gfill.x₀ j) y (Gfill.u₀ j) hx (Gfill.hit₀ j)).2
        · exact Set.disjoint_left.mp (A.off_diag j i hji) ⟨x, hx⟩ ⟨y, rfl⟩
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hCol
      exact Set.disjoint_left.mp (hG_disj_col i) ⟨y, rfl⟩ (mem_iUnion.mpr ⟨l, Set.image_subset_range _ _ hl⟩)
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hBP
      have h4 : (A.G i).core y ∈ (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
        Set.image_mono h24 (hl.elim (fun h => (pkg.lift l).body_in_ball2 h) (fun h => (pkg.lift l).puncture_in_ball2 h))
      exact Set.disjoint_left.mp (hG_disj_ch i) ⟨y, rfl⟩ (mem_iUnion.mpr ⟨l, h4⟩)
  have hG_ne_tr : ∀ (i j : ι), i ≠ j → ∀ (y₁ y₂ : SphereS2), (A.G i).core y₁ = (A.G j).core y₂ →
      manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) y₁)
        (sphereLocalCoreMap4D (A.G j) y₂) (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0 :=
    fun i j hij y₁ y₂ hEq => by rcases (A.GG_ne_balanced i j hij).2.1 (y₁, y₂) hEq with h | h <;> simp [h]
  have hG_self_tr : ∀ (i : ι) (y₁ y₂ : SphereS2), y₁ ≠ y₂ → (A.G i).core y₁ = (A.G i).core y₂ →
      manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) y₁)
        (sphereLocalCoreMap4D (A.G i) y₂) (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0 :=
    fun i y₁ y₂ hne hEq => by rcases (A.GG_self_balanced i).2.1 (y₁, y₂) ⟨hne, hEq⟩ with h | h <;> simp [h]
  have hG_sm_fine : ∀ i : ι, HasControlDiameter r (swarmW12FineFillRadius η_fill)
      (Set.range (A.G i).framing) := fun i =>
    hasControlDiameter_mono_radius (swarmW12_casson_le_fine η_fill) (A.G_small i)
  have hUp_ne := fun (i j : ι) (hij : i ≠ j)
      (p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}) =>
    swarmW12_upgrade_core_filling_via_reparam η_fill P.continuous_r hObs_cl (A.G i) (A.G j)
      (hG_sm_fine i) (hG_sm_fine j) (Gfill.u₀ i) (Gfill.u₀ j)
      p.1.1 (Gfill.inv_ne i j hij p).1.1 p.1.2 (Gfill.inv_ne i j hij p).1.2
      p.2 (Gfill.inv_ne i j hij p).2
      (Gfill.ne_avoid_pole i j hij p).1 (Gfill.ne_avoid_pole i j hij (Gfill.inv_ne i j hij p)).1
      (Gfill.ne_avoid_pole i j hij p).2 (Gfill.ne_avoid_pole i j hij (Gfill.inv_ne i j hij p)).2
      (hG_av_Obs i) (hG_av_Obs j)
      (setup.D_ne_fine i j hij p) (setup.D_ne_fine_bdy i j hij p)
      (B.hZfine_disj_bodyObs.mono_left (setup.D_ne_fine_sub i j hij p))
      (setup.D_ne_fine_sm i j hij p)
  choose δpt_ne δv_ne hδpt_ne_pos hδv_ne_pos hUp_ne_spec using hUp_ne
  have hUp_self := fun (i : ι)
      (p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}) =>
    swarmW12_upgrade_core_filling_via_reparam η_fill P.continuous_r hObs_cl (A.G i) (A.G i)
      (hG_sm_fine i) (hG_sm_fine i) (Gfill.u₀ i) (Gfill.u₀ i)
      p.1.1 (Gfill.inv_self i p).1.1 p.1.2 (Gfill.inv_self i p).1.2
      p.2.2 (Gfill.inv_self i p).2.2
      (Gfill.self_avoid_pole i p).1 (Gfill.self_avoid_pole i (Gfill.inv_self i p)).1
      (Gfill.self_avoid_pole i p).2 (Gfill.self_avoid_pole i (Gfill.inv_self i p)).2
      (hG_av_Obs i) (hG_av_Obs i)
      (setup.D_self_fine i p) (setup.D_self_fine_bdy i p)
      (B.hZfine_disj_bodyObs.mono_left (setup.D_self_fine_sub i p))
      (setup.D_self_fine_sm i p)
  choose δpt_self δv_self hδpt_self_pos hδv_self_pos hUp_self_spec using hUp_self
  have hSne_fin : ∀ (i j : ι), i ≠ j →
      {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}.Finite := fun i j hij =>
    (swarmW10_twoSphere_constPushoff_stability_ne P.orient (A.G i) (A.G j) (hG_ne_tr i j hij) zero_lt_one).1
  have hSself_fin : ∀ i : ι,
      {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}.Finite := fun i =>
    (swarmW10_twoSphere_constPushoff_stability_same P.orient (A.G i) (hG_self_tr i) zero_lt_one).1
  have hPair_ne_ex : ∀ (i j : ι) (hij : i ≠ j),
      ∃ (δ_pt ε_s δ_v δ_p : ℝ), 0 < δ_pt ∧ 0 < ε_s ∧ 0 < δ_v ∧ 0 < δ_p ∧
        (∀ p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2},
          δ_pt ≤ δpt_ne i j hij p ∧ δ_v ≤ δv_ne i j hij p ∧
          δ_p ≤ dist p.1.1 (Gfill.u₀ i) / 2 ∧ δ_p ≤ dist p.1.2 (Gfill.u₀ j) / 2) ∧
        δ_pt ≤ δ_p / 2 ∧
        ∀ v₁ v₂ : ClosedD2, ‖v₁.1‖ < ε_s → ‖v₂.1‖ < ε_s →
          ∃ e : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} ≃
              {q : SphereS2 × SphereS2 | (A.G i).parallelPushoff v₁ q.1 = (A.G j).parallelPushoff v₂ q.2},
            (∀ p, dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt) ∧
            (∀ p,
              manifoldTransverseSign4D P.orient
                (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
                (fun u => (A.G j).extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
                (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
              manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
                (sphereLocalCoreMap4D (A.G j) p.1.2)
                (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := by
    intro i j hij
    let _ : Fintype {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} := (hSne_fin i j hij).fintype
    obtain ⟨δ_p, hδp_pos, _, hδp_le⟩ := p6a3_finset_fold_min_pos 1
      (fun p => min (dist p.1.1 (Gfill.u₀ i) / 2) (dist p.1.2 (Gfill.u₀ j) / 2)) zero_lt_one
      (fun p => lt_min (half_pos (dist_pos.mpr (Gfill.ne_avoid_pole i j hij p).1))
        (half_pos (dist_pos.mpr (Gfill.ne_avoid_pole i j hij p).2)))
    obtain ⟨δ_pt, hδpt_pos, hδpt_p, hδpt_le⟩ := p6a3_finset_fold_min_pos (δ_p / 2)
      (δpt_ne i j hij) (half_pos hδp_pos) (hδpt_ne_pos i j hij)
    obtain ⟨δ_v, hδv_pos, _, hδv_le⟩ := p6a3_finset_fold_min_pos 1
      (δv_ne i j hij) zero_lt_one (hδv_ne_pos i j hij)
    obtain ⟨_, ε_s, hεs_pos, _, hstab⟩ :=
      swarmW10_twoSphere_constPushoff_stability_ne P.orient (A.G i) (A.G j) (hG_ne_tr i j hij) hδpt_pos
    exact ⟨δ_pt, ε_s, δ_v, δ_p, hδpt_pos, hεs_pos, hδv_pos, hδp_pos,
      fun p => ⟨hδpt_le p, hδv_le p, (hδp_le p).trans (min_le_left _ _), (hδp_le p).trans (min_le_right _ _)⟩,
      hδpt_p, hstab⟩
  choose δpt_ij εs_ij δv_ij δp_ij hδpt_ij hεs_ij hδv_ij hδp_ij hbd_ij hpt_p_ij hstab_ij using hPair_ne_ex
  have hPair_self_ex : ∀ i : ι,
      ∃ (δ_pt ε_s δ_v δ_p : ℝ), 0 < δ_pt ∧ 0 < ε_s ∧ 0 < δ_v ∧ 0 < δ_p ∧
        (∀ p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2},
          δ_pt ≤ δpt_self i p ∧ δ_v ≤ δv_self i p ∧
          δ_p ≤ dist p.1.1 (Gfill.u₀ i) / 2 ∧ δ_p ≤ dist p.1.2 (Gfill.u₀ i) / 2) ∧
        δ_pt ≤ δ_p / 2 ∧
        (∀ v₁ v₂ : ClosedD2, ‖v₁.1‖ < ε_s → ‖v₂.1‖ < ε_s → v₁ ≠ v₂ →
          ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} ≃
              {q : SphereS2 × SphereS2 | (A.G i).parallelPushoff v₁ q.1 = (A.G i).parallelPushoff v₂ q.2},
            (∀ p, dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt) ∧
            (∀ p,
              manifoldTransverseSign4D P.orient
                (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
                (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
                (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
              manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
                (sphereLocalCoreMap4D (A.G i) p.1.2)
                (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) ∧
        (∀ v : ClosedD2, ‖v.1‖ < ε_s →
          ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} ≃
              {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (A.G i).parallelPushoff v q.1 = (A.G i).parallelPushoff v q.2},
            (∀ p, dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt) ∧
            (∀ p,
              manifoldTransverseSign4D P.orient
                (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.1 u, v.1))
                (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.2 u, v.1))
                (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
              manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
                (sphereLocalCoreMap4D (A.G i) p.1.2)
                (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) := by
    intro i
    let _ : Fintype {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} := (hSself_fin i).fintype
    obtain ⟨δ_p, hδp_pos, _, hδp_le⟩ := p6a3_finset_fold_min_pos 1
      (fun p => min (dist p.1.1 (Gfill.u₀ i) / 2) (dist p.1.2 (Gfill.u₀ i) / 2)) zero_lt_one
      (fun p => lt_min (half_pos (dist_pos.mpr (Gfill.self_avoid_pole i p).1))
        (half_pos (dist_pos.mpr (Gfill.self_avoid_pole i p).2)))
    obtain ⟨δ_pt, hδpt_pos, hδpt_p, hδpt_le⟩ := p6a3_finset_fold_min_pos (δ_p / 2)
      (δpt_self i) (half_pos hδp_pos) (hδpt_self_pos i)
    obtain ⟨δ_v, hδv_pos, _, hδv_le⟩ := p6a3_finset_fold_min_pos 1
      (δv_self i) zero_lt_one (hδv_self_pos i)
    obtain ⟨_, ε_s, hεs_pos, _, hstab_diff, hstab_same⟩ :=
      swarmW10_twoSphere_constPushoff_stability_same P.orient (A.G i) (hG_self_tr i) hδpt_pos
    exact ⟨δ_pt, ε_s, δ_v, δ_p, hδpt_pos, hεs_pos, hδv_pos, hδp_pos,
      fun p => ⟨hδpt_le p, hδv_le p, (hδp_le p).trans (min_le_left _ _), (hδp_le p).trans (min_le_right _ _)⟩,
      hδpt_p, hstab_diff, hstab_same⟩
  choose δpt_ii εs_ii δv_ii δp_ii hδpt_ii hεs_ii hδv_ii hδp_ii hbd_ii hpt_p_ii
    hstab_ii_diff hstab_ii_same using hPair_self_ex
  -- Step 5: Per-disc uniform tolerance `(δ_pole i, δ_pt i, ε_d i)` and pairwise-distinct pushoffs
  let J_G : ι → Set ι := fun i =>
    {j : ι | j ≠ i ∧ (Set.range (A.G i).framing ∩ Set.range (A.G j).framing).Nonempty}
  have hJG_fin : ∀ i, (J_G i).Finite := fun i =>
    ((A.FG_lf.subset fun j => Set.subset_union_right).finite_nonempty_inter_compact
      (isCompact_range (A.G i).framing.continuous)).subset fun j hj => by
        change (Set.range (A.G j).framing ∩ Set.range (A.G i).framing).Nonempty
        rw [Set.inter_comm]; exact hj.2
  have hDisc_tol : ∀ i : ι, ∃ (δ_pole δ_pt ε_d : ℝ),
      0 < δ_pole ∧ 0 < δ_pt ∧ 0 < ε_d ∧ ε_d ≤ 1 / 4 ∧
      δ_pole ≤ δp_ii i ∧ δ_pt ≤ δpt_ii i ∧ δ_pt ≤ δ_pole / 2 ∧
      ε_d ≤ εs_ii i ∧ ε_d ≤ δv_ii i ∧
      (∀ (j : ι) (hj : j ∈ J_G i),
        δ_pole ≤ min (δp_ij i j hj.1.symm) (δp_ij j i hj.1) ∧
        δ_pt ≤ min (δpt_ij i j hj.1.symm) (δpt_ij j i hj.1) ∧
        ε_d ≤ min (min (εs_ij i j hj.1.symm) (εs_ij j i hj.1))
          (min (δv_ij i j hj.1.symm) (δv_ij j i hj.1))) ∧
      (∀ (y : SphereS2) (w : ClosedD2), ‖w.1‖ ≤ ε_d →
        (A.G i).framing (y, w) ∉
          (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) ∪
          (⋃ l : S.κ, (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) ∪
          (⋃ l : S.κ, (S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
          (⋃ l : {l : ι // l ≠ i}, Set.range (S.F' l.1).core)) ∧
      (∀ v : ClosedD2, ‖v.1‖ < ε_d →
        ∃ (x_v : ClosedD2) (u_v : SphereS2),
          (S.F' i).core x_v = (A.G i).parallelPushoff v u_v ∧
          dist x_v (Gfill.x₀ i) < δ_pt ∧ dist u_v (Gfill.u₀ i) < δ_pt ∧
          x_v.1 ∈ OpenD2 ∧ x_v.1 ∉ swarmW07SheetDP S i ∧
          (∀ r_idx : Fin (N_disc i), x_v.1 ∉ (E_disc i r_idx).disc) ∧
          (∀ kt : S.κ × Fin 4, swarmW09CFourTarget QNF kt = i → x_v.1 ≠ (y_hit kt).1) ∧
          manifoldTransverseSign4D P.orient (discCoreMap4D (S.F' i))
            (fun u => (A.G i).extMap (sphereLocalParam4D u_v u, v.1))
            x_v.1 (sphereLocalCoord4D u_v) ≠ 0 ∧
          (∀ x u, (S.F' i).core x = (A.G i).parallelPushoff v u → x = x_v ∧ u = u_v)) ∧
      (∀ v₁ v₂ : ClosedD2, ∀ u₁ u₂ : SphereS2, ‖v₁.1‖ < ε_d → ‖v₂.1‖ < ε_d →
        dist u₁ (Gfill.u₀ i) < δ_pt → dist u₂ (Gfill.u₀ i) < δ_pt → v₁ ≠ v₂ →
        (A.G i).parallelPushoff v₁ u₁ ≠ (A.G i).parallelPushoff v₂ u₂) := by
    intro i
    let _ : Fintype (J_G i) := (hJG_fin i).fintype
    obtain ⟨δ_inj, ε_inj, hδinj_pos, hεinj_pos, _, hinj_G⟩ := sphere_framing_uniform_local_inj (A.G i)
    obtain ⟨δ_pole, hδp_pos, hδp_ii, hδp_J⟩ := p6a3_finset_fold_min_pos (δp_ii i)
      (fun j : J_G i => min (δp_ij i j.1 j.2.1.symm) (δp_ij j.1 i j.2.1))
      (hδp_ii i) (fun j => lt_min (hδp_ij i j.1 j.2.1.symm) (hδp_ij j.1 i j.2.1))
    have hx0_open : (Gfill.x₀ i).1 ∈ OpenD2 := by
      by_contra hnot
      exact Set.disjoint_left.mp (A.G_disj_bdy i i)
        ((A.G i).range_core_subset ⟨Gfill.u₀ i, (Gfill.hit₀ i).symm⟩)
        (swarmW03_core_mem_boundary_of_not_open (A.F i) (Gfill.x₀ i) hnot)
    have hx0_notDP : (Gfill.x₀ i).1 ∉ swarmW07SheetDP S i := by
      rintro ⟨hx_cl, l, y, hne, hEq⟩
      rw [B.hcoreF i, B.hcoreF l] at hEq
      have hsub : (⟨(Gfill.x₀ i).1, hx_cl⟩ : ClosedD2) = Gfill.x₀ i := rfl
      rw [hsub] at hEq
      exact A.no_triple (Sum.inl (i, Gfill.x₀ i)) (Sum.inl (l, y)) (Sum.inr (i, Gfill.u₀ i))
        (fun h => hne (Sum.inl_injective h).symm) (by intro h; cases h) (by intro h; cases h) hEq (Gfill.hit₀ i)
    have hx0_notE : ∀ r_idx : Fin (N_disc i), (Gfill.x₀ i).1 ∉ (E_disc i r_idx).disc := fun r_idx hmem => by
      obtain ⟨k', side, hidx, hrect⟩ := hE_rect i r_idx
      have hraw : (Gfill.x₀ (pairArcIndex A setup.col.D.pair (k', side))).1 ∉
          swarmW04HStripDiffeo setup.col k' side ''
            {w : Euc 2 | |w 0| ≤ 1 / 4 + setup.δ_s k' side ∧ |w 1| ≤ setup.δ_s k' side} :=
        setup.hδ_s_avoid_dual_raw k' side
      rw [hidx] at hraw; exact hraw (hrect hmem)
    have hx0_notY : ∀ kt : S.κ × Fin 4, swarmW09CFourTarget QNF kt = i →
        (Gfill.x₀ i).1 ≠ (y_hit kt).1 := fun kt hkt hEq => by
      have hm : (A.G i).core (Gfill.u₀ i) ∈ (pkg.CC.chart kt.1).chart.imgBall := by
        rw [← Gfill.hit₀ i, ← B.hcoreF i, show Gfill.x₀ i = y_hit kt from Subtype.ext hEq,
          ← hkt, ← hy_eq kt]
        exact p6a3_fourRaw_subset_imgBall QNF kt
          ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      exact Set.disjoint_left.mp (pkg.CC.avoids_G kt.1 i) hm (by rw [B.hG_eq]; exact ⟨Gfill.u₀ i, rfl⟩)
    let badX : Set (Euc 2) :=
      swarmW07SheetDP S i ∪ (⋃ r_idx : Fin (N_disc i), (E_disc i r_idx).disc) ∪
        ((fun kt => (y_hit kt).1) '' {kt : S.κ × Fin 4 | swarmW09CFourTarget QNF kt = i})
    have hbadX_cl : IsClosed badX :=
      ((swarmW07_F'_doublePoints_finite S i).isClosed.union
        (isClosed_iUnion_of_finite fun r_idx =>
          ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
            ((E_disc i r_idx).cd_φ.continuousOn.mono
              (Metric.closedBall_subset_ball (by norm_num)))).isClosed)).union
        ((hFib_fin i).image _).isClosed
    have hx0_safe : (Gfill.x₀ i).1 ∈ OpenD2 ∩ badXᶜ :=
      ⟨hx0_open, fun h => by
        rcases h with (h | h) | ⟨kt, hkt, hEq⟩
        · exact hx0_notDP h
        · obtain ⟨r_idx, hr⟩ := mem_iUnion.mp h; exact hx0_notE r_idx hr
        · exact hx0_notY kt hkt hEq.symm⟩
    obtain ⟨δ_x, hδx_pos, hδx_sub⟩ :=
      Metric.isOpen_iff.mp (Metric.isOpen_ball.inter hbadX_cl.isOpen_compl) _ hx0_safe
    let δpt_base : ℝ := min (min (δpt_ii i) (δ_pole / 2)) (min (δ_inj / 2) δ_x)
    have hδpt_b : 0 < δpt_base :=
      lt_min (lt_min (hδpt_ii i) (half_pos hδp_pos)) (lt_min (half_pos hδinj_pos) hδx_pos)
    obtain ⟨δ_pt, hδpt_pos, hδpt_base, hδpt_J⟩ := p6a3_finset_fold_min_pos δpt_base
      (fun j : J_G i => min (δpt_ij i j.1 j.2.1.symm) (δpt_ij j.1 i j.2.1))
      hδpt_b (fun j => lt_min (hδpt_ij i j.1 j.2.1.symm) (hδpt_ij j.1 i j.2.1))
    have hhit_Fi : (S.F' i).core (Gfill.x₀ i) = (A.G i).core (Gfill.u₀ i) := by rw [B.hcoreF i]; exact Gfill.hit₀ i
    have huniq_Fi : ∀ x u, (S.F' i).core x = (A.G i).core u → x = Gfill.x₀ i ∧ u = Gfill.u₀ i :=
      fun x u h => A.diag_unique i x (Gfill.x₀ i) u (Gfill.u₀ i) (B.hcoreF i ▸ h) (Gfill.hit₀ i)
    have htr_Fi : manifoldTransverseSign4D P.orient (discCoreMap4D (S.F' i))
        (sphereLocalCoreMap4D (A.G i) (Gfill.u₀ i)) (Gfill.x₀ i).1 (sphereLocalCoord4D (Gfill.u₀ i)) ≠ 0 := by
      rw [B.hcoreMapF i]; exact A.FG_transv i i (Gfill.x₀ i) (Gfill.u₀ i) (Gfill.hit₀ i)
    obtain ⟨ε_u, hεu_pos, _, hεu_spec⟩ :=
      swarmW12_disc_sphere_constPushoff_unique_near P.orient (S.F' i) (A.G i) (A.G_bij i)
        (A.G_disj_bdy i i) hhit_Fi huniq_Fi htr_Fi hδpt_pos
    let Z_av : Set M :=
      (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) ∪
      (⋃ l : S.κ, (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) ∪
      (⋃ l : S.κ, (S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
      (⋃ l : {l : ι // l ≠ i}, Set.range (S.F' l.1).core)
    have hZav_cl : IsClosed Z_av :=
      ((hCol_cl.union hCh_cl).union hWband_cl).union
        (((S.FG'_lf.subset fun l => (S.F' l).range_core_subset.trans Set.subset_union_left).comp_injective
          Subtype.val_injective).isClosed_iUnion fun l => (isCompact_range (S.F' l.1).core.continuous).isClosed)
    have hZav_disj : ∀ y : SphereS2, y ∈ (Set.univ : Set SphereS2) → (A.G i).core y ∉ Z_av := fun y _ h => by
      rcases h with ((h | h) | h) | h
      · exact Set.disjoint_left.mp (hG_disj_col i) ⟨y, rfl⟩ h
      · exact Set.disjoint_left.mp (hG_disj_ch i) ⟨y, rfl⟩ h
      · exact Set.disjoint_left.mp (hG_disj_wband i) ⟨y, rfl⟩ h
      · obtain ⟨⟨l, hli⟩, x, hx⟩ := mem_iUnion.mp h
        exact Set.disjoint_left.mp (A.off_diag l i hli) ⟨x, B.hcoreF l ▸ hx⟩ ⟨y, rfl⟩
    obtain ⟨ε_cl, hεcl_pos, _, hεcl_spec⟩ :=
      swarmW10_sphere_exists_thin_avoid (A.G i) isCompact_univ hZav_cl hZav_disj
    let ε_base : ℝ := min (min (1 / 4) (min ε_u ε_inj)) (min ε_cl (min (εs_ii i) (δv_ii i)))
    have hεb_pos : 0 < ε_base :=
      lt_min (lt_min (by norm_num) (lt_min hεu_pos hεinj_pos)) (lt_min hεcl_pos (lt_min (hεs_ii i) (hδv_ii i)))
    obtain ⟨ε_d, hεd_pos, hεd_b, hεd_J⟩ := p6a3_finset_fold_min_pos ε_base
      (fun j : J_G i => min (min (εs_ij i j.1 j.2.1.symm) (εs_ij j.1 i j.2.1))
        (min (δv_ij i j.1 j.2.1.symm) (δv_ij j.1 i j.2.1)))
      hεb_pos (fun j => lt_min (lt_min (hεs_ij i j.1 j.2.1.symm) (hεs_ij j.1 i j.2.1))
        (lt_min (hδv_ij i j.1 j.2.1.symm) (hδv_ij j.1 i j.2.1)))
    refine ⟨δ_pole, δ_pt, ε_d, hδp_pos, hδpt_pos, hεd_pos,
      hεd_b.trans ((min_le_left _ _).trans (min_le_left _ _)),
      hδp_ii,
      hδpt_base.trans ((min_le_left _ _).trans (min_le_left _ _)),
      hδpt_base.trans ((min_le_left _ _).trans (min_le_right _ _)),
      hεd_b.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      hεd_b.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
      fun j hj => ⟨hδp_J ⟨j, hj⟩, hδpt_J ⟨j, hj⟩, hεd_J ⟨j, hj⟩⟩,
      fun y w hw => hεcl_spec y trivial w (hw.trans (hεd_b.trans ((min_le_right _ _).trans (min_le_left _ _)))),
      fun v hv => ?_, fun v₁ v₂ u₁ u₂ hv₁ hv₂ hu₁ hu₂ hne hEq => ?_⟩
    · obtain ⟨x_v, u_v, hhit, hdx, hdu, htr, huniq⟩ :=
        hεu_spec v (lt_of_lt_of_le hv (hεd_b.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      have hxs : x_v.1 ∈ OpenD2 ∩ badXᶜ := hδx_sub (Metric.mem_ball.mpr <|
        lt_of_lt_of_le (show dist x_v.1 (Gfill.x₀ i).1 < δ_pt from hdx)
          (hδpt_base.trans ((min_le_right _ _).trans (min_le_right _ _))))
      exact ⟨x_v, u_v, hhit, hdx, hdu, hxs.1, fun h => hxs.2 (Or.inl (Or.inl h)),
        fun r_idx h => hxs.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨r_idx, h⟩))),
        fun kt hkt h => hxs.2 (Or.inr ⟨kt, hkt, h.symm⟩), htr, huniq⟩
    · have hu_lt : ‖u₁.1 - u₂.1‖ < δ_inj := by
        rw [← dist_eq_norm]; change dist u₁ u₂ < δ_inj
        have ht := dist_triangle u₁ (Gfill.u₀ i) u₂; rw [dist_comm (Gfill.u₀ i) u₂] at ht
        have hle : δ_pt ≤ δ_inj / 2 := hδpt_base.trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      exact hinj_G u₁ u₂ v₁.1 v₂.1 hu_lt
        (lt_of_lt_of_le hv₁ (hεd_b.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
        (lt_of_lt_of_le hv₂ (hεd_b.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
        (Or.inr (fun h => hne (Subtype.ext h)))
        (by rw [(A.G i).extMap_eq u₁ v₁, (A.G i).extMap_eq u₂ v₂]; exact hEq)
  choose δ_pole δ_pt ε_d hδpole_pos hδpt_pos hεd_pos hεd_14
    hδp_le_ii hδpt_le_ii hδpt_le_p2 hεd_le_εii hεd_le_vii
    hJ_bounds hεd_avoid hεd_uniq hεd_loc_inj using hDisc_tol
  let idxInFib : ∀ kt : S.κ × Fin 4, ℕ := fun kt =>
    let i := swarmW09CFourTarget QNF kt
    let _ : Fintype {x : S.κ × Fin 4 | swarmW09CFourTarget QNF x = i} := (hFib_fin i).fintype
    (Fintype.equivFin {x : S.κ × Fin 4 | swarmW09CFourTarget QNF x = i} ⟨kt, rfl⟩).1
  let cardFib : ι → ℕ := fun i =>
    let _ : Fintype {x : S.κ × Fin 4 | swarmW09CFourTarget QNF x = i} := (hFib_fin i).fintype
    Fintype.card {x : S.κ × Fin 4 | swarmW09CFourTarget QNF x = i}
  let r_off : S.κ × Fin 4 → ℝ := fun kt =>
    let i := swarmW09CFourTarget QNF kt
    ((idxInFib kt + 1 : ℕ) : ℝ) / (2 * ((cardFib i + 1 : ℕ) : ℝ)) * ε_d i
  have hr_off_pos : ∀ kt, 0 < r_off kt := fun kt => by
    dsimp only [r_off]; positivity [hεd_pos (swarmW09CFourTarget QNF kt)]
  have hr_off_lt : ∀ kt, r_off kt < ε_d (swarmW09CFourTarget QNF kt) / 2 := fun kt => by
    let i := swarmW09CFourTarget QNF kt
    let _ : Fintype {x : S.κ × Fin 4 | swarmW09CFourTarget QNF x = i} := (hFib_fin i).fintype
    have hlt_n : idxInFib kt < cardFib i :=
      (Fintype.equivFin {x : S.κ × Fin 4 | swarmW09CFourTarget QNF x = i} ⟨kt, rfl⟩).2
    have hlt_r : ((idxInFib kt + 1 : ℕ) : ℝ) < ((cardFib i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hlt_n
    have hden_pos : (0 : ℝ) < 2 * ((cardFib i + 1 : ℕ) : ℝ) := by positivity
    have hfrac : ((idxInFib kt + 1 : ℕ) : ℝ) / (2 * ((cardFib i + 1 : ℕ) : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num)]; linarith
    dsimp only [r_off]; have := mul_lt_mul_of_pos_right hfrac (hεd_pos i); linarith
  have hr_off_inj : ∀ kt₁ kt₂, swarmW09CFourTarget QNF kt₁ = swarmW09CFourTarget QNF kt₂ →
      r_off kt₁ = r_off kt₂ → kt₁ = kt₂ := by
    intro kt₁ kt₂ hi heq
    set i := swarmW09CFourTarget QNF kt₁
    have hεne : ε_d i ≠ 0 := (hεd_pos i).ne'
    have hden : (2 * ((cardFib i + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    dsimp only [r_off] at heq; rw [← hi] at heq
    have h1 := mul_right_cancel₀ hεne heq
    have h2 : ((idxInFib kt₁ + 1 : ℕ) : ℝ) = ((idxInFib kt₂ + 1 : ℕ) : ℝ) := (div_left_inj' hden).mp h1
    have h3 : idxInFib kt₁ = idxInFib kt₂ := Nat.succ.inj (by exact_mod_cast h2)
    let _ : Fintype {x : S.κ × Fin 4 | swarmW09CFourTarget QNF x = i} := (hFib_fin i).fintype
    have hidx_eq : ∀ (a b : ι) (hab : a = b) (kt : S.κ × Fin 4) (h : swarmW09CFourTarget QNF kt = a),
        let _ : Fintype {x : S.κ × Fin 4 | swarmW09CFourTarget QNF x = a} := (hFib_fin a).fintype
        let _ : Fintype {x : S.κ × Fin 4 | swarmW09CFourTarget QNF x = b} := (hFib_fin b).fintype
        ((Fintype.equivFin {x : S.κ × Fin 4 | swarmW09CFourTarget QNF x = a}) ⟨kt, h⟩).1 =
        ((Fintype.equivFin {x : S.κ × Fin 4 | swarmW09CFourTarget QNF x = b}) ⟨kt, h.trans hab⟩).1 :=
      fun a b hab kt h => by subst hab; rfl
    have hev : (Fintype.equivFin {x : S.κ × Fin 4 | swarmW09CFourTarget QNF x = i}) ⟨kt₁, rfl⟩ =
        (Fintype.equivFin {x : S.κ × Fin 4 | swarmW09CFourTarget QNF x = i}) ⟨kt₂, hi.symm⟩ :=
      Fin.ext (h3.trans (hidx_eq _ _ hi.symm kt₂ rfl))
    exact congrArg Subtype.val ((Fintype.equivFin _).injective hev)
  let off_kt : S.κ × Fin 4 → ClosedD2 := fun kt =>
    ⟨WithLp.toLp 2 ![r_off kt, 0], mem_closedBall_zero_iff.mpr <| by
      have hn : ‖(WithLp.toLp 2 ![r_off kt, 0] : Euc 2)‖ = r_off kt := by
        have hsq : ‖(WithLp.toLp 2 ![r_off kt, 0] : Euc 2)‖ ^ 2 = r_off kt ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [hr_off_pos kt, norm_nonneg (WithLp.toLp 2 ![r_off kt, 0] : Euc 2)]
      rw [hn]; linarith [hr_off_lt kt, hεd_14 (swarmW09CFourTarget QNF kt)]⟩
  have hoff_norm : ∀ kt, ‖(off_kt kt).1‖ = r_off kt := fun kt => by
    have hsq : ‖(off_kt kt).1‖ ^ 2 = r_off kt ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [off_kt, Real.norm_eq_abs, sq_abs]
    nlinarith [hr_off_pos kt, norm_nonneg (off_kt kt).1]
  have hoff_ne0 : ∀ kt, (off_kt kt).1 ≠ 0 := fun kt h => by
    have := congrArg norm h; rw [hoff_norm, norm_zero] at this; linarith [hr_off_pos kt]
  have hoff_lt_ε : ∀ kt, ‖(off_kt kt).1‖ < ε_d (swarmW09CFourTarget QNF kt) := fun kt => by
    rw [hoff_norm]; linarith [hr_off_lt kt, hεd_pos (swarmW09CFourTarget QNF kt)]
  have hoff_inj : ∀ kt₁ kt₂, swarmW09CFourTarget QNF kt₁ = swarmW09CFourTarget QNF kt₂ →
      kt₁ ≠ kt₂ → off_kt kt₁ ≠ off_kt kt₂ := fun kt₁ kt₂ hi hne h =>
    hne (hr_off_inj kt₁ kt₂ hi (by have := congrArg (fun q : ClosedD2 => ‖q.1‖) h; rwa [hoff_norm, hoff_norm] at this))
  have hρ_sum : ∀ kt, ‖(off_kt kt).1‖ + ε_d (swarmW09CFourTarget QNF kt) / 4 ≤ 1 := fun kt => by
    rw [hoff_norm]; linarith [hr_off_lt kt, hεd_14 (swarmW09CFourTarget QNF kt)]
  have hρ_sum_lt : ∀ kt, ‖(off_kt kt).1‖ + ε_d (swarmW09CFourTarget QNF kt) / 4 <
      ε_d (swarmW09CFourTarget QNF kt) := fun kt => by
    rw [hoff_norm]; linarith [hr_off_lt kt, hεd_pos (swarmW09CFourTarget QNF kt)]
  let g_push : S.κ × Fin 4 → CInfFramedSphere M K := fun kt =>
    swarmW12ConstPushoffSphere (A.G (swarmW09CFourTarget QNF kt)) (off_kt kt)
      (by linarith [hεd_pos (swarmW09CFourTarget QNF kt)]) (hρ_sum kt)
  have hgp_sub_ε : ∀ kt (y : SphereS2) (w : ClosedD2),
      ∃ w' : ClosedD2, ‖w'.1‖ < ε_d (swarmW09CFourTarget QNF kt) ∧
        (g_push kt).framing (y, w) = (A.G (swarmW09CFourTarget QNF kt)).framing (y, w') := fun kt y w => by
    obtain ⟨w', hle, heq⟩ := swarmW12ConstPushoffSphere_framing_mem
      (A.G (swarmW09CFourTarget QNF kt)) (off_kt kt)
      (by linarith [hεd_pos (swarmW09CFourTarget QNF kt)]) (hρ_sum kt) y w
    exact ⟨w', lt_of_le_of_lt hle (hρ_sum_lt kt), heq⟩
  choose x_end u_g hxend_hit hxend_dx hxend_du hxend_open hxend_notDP hxend_notE hxend_notY
    hxend_tr hxend_uniq using fun kt => hεd_uniq (swarmW09CFourTarget QNF kt) (off_kt kt) (hoff_lt_ε kt)
  have hxend_pw : ∀ kt₁ kt₂, swarmW09CFourTarget QNF kt₁ = swarmW09CFourTarget QNF kt₂ →
      kt₁ ≠ kt₂ → (x_end kt₁).1 ≠ (x_end kt₂).1 := fun kt₁ kt₂ hi hne hEq => by
    have hsub : x_end kt₁ = x_end kt₂ := Subtype.ext hEq
    have h1 := hxend_hit kt₁; have h2 := hxend_hit kt₂
    rw [← hi] at h2; rw [hsub] at h1
    exact hεd_loc_inj (swarmW09CFourTarget QNF kt₁) (off_kt kt₁) (off_kt kt₂) (u_g kt₁) (u_g kt₂)
      (hoff_lt_ε kt₁) (hi ▸ hoff_lt_ε kt₂) (hxend_du kt₁) (hi ▸ hxend_du kt₂)
      (hoff_inj kt₁ kt₂ hi hne) (h1.symm.trans h2)
  have hy_pw : ∀ kt₁ kt₂, swarmW09CFourTarget QNF kt₁ = swarmW09CFourTarget QNF kt₂ →
      kt₁ ≠ kt₂ → (y_hit kt₁).1 ≠ (y_hit kt₂).1 := fun kt₁ kt₂ hi hne hEq => by
    have h1 : (swarmW09CFourRawDisc QNF kt₁).core ⟨0, mem_closedBall_self zero_le_one⟩ =
        (swarmW09CFourRawDisc QNF kt₂).core ⟨0, mem_closedBall_self zero_le_one⟩ := by
      rw [hy_eq kt₁, hy_eq kt₂, ← hi, Subtype.ext hEq]
    exact p6a3_fourRaw_disj_all QNF kt₁ kt₂ _ _ (fun h => hne (Prod.mk.inj h).1) h1
  have hRaw_lf : LocallyFinite (fun lt : S.κ × Fin 4 => Set.range (swarmW09CFourRawDisc QNF lt).core) :=
    (p6a3_locallyFinite_reindex pkg.CC.locally_finite (f := Prod.fst) fun k =>
      (Set.finite_univ.image fun t : Fin 4 => (k, t)).subset fun ⟨l, t⟩ hl => by
        subst hl; exact ⟨t, Set.mem_univ _, rfl⟩).subset fun lt =>
      (swarmW09CFourRawDisc QNF lt).range_core_subset.trans (p6a3_fourRaw_subset_imgBall QNF lt)
  have hGP_lf : LocallyFinite (fun lt : S.κ × Fin 4 => Set.range (g_push lt).core) :=
    (p6a3_locallyFinite_reindex (A.FG_lf.subset fun _ => Set.subset_union_right) hFib_fin).subset
      fun lt => (g_push lt).range_core_subset.trans (swarmW12ConstPushoffSphere_range_subset _ _ _ _)
  -- Step 6: Base static obstacle `E_base kt` (including Whitney framings, `symCoreUnivBox`, `symRibUnivBox`!)
  let E_base : S.κ × Fin 4 → Set M := fun kt =>
    (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) ∪
    (⋃ l : S.κ, Set.range (S.whitney l).framing) ∪
    (⋃ l : S.κ, (pkg.lift l).model.toThickened.thickening ∪ Set.range (pkg.lift l).punctureCap.disc.framing) ∪
    (⋃ lb : S.κ × Bool, pkg.rawMeridianFraming lb.1 lb.2 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
    (⋃ l : S.κ, (swarmW09CSymChart35 (pkg.CC.chart l).chart).scaledEmbed '' swarmW09CSymCoreUnivBox) ∪
    (⋃ l : S.κ, (swarmW09CSymChart35 (pkg.CC.chart l).chart).scaledEmbed '' swarmW09CSymRibUnivBox) ∪
    (⋃ lt : {lt : S.κ × Fin 4 // lt ≠ kt}, Set.range (swarmW09CFourRawDisc QNF lt.1).core) ∪
    (⋃ lt : {lt : S.κ × Fin 4 // lt ≠ kt}, Set.range (g_push lt.1).core)
  let ρ_cap' : S.κ × Fin 4 → ℝ := fun kt => min (1 / 2) (δ_pole (swarmW09CFourTarget QNF kt) / 4)
  have hρcap_pos : ∀ kt, 0 < ρ_cap' kt := fun kt =>
    lt_min (by norm_num) (by linarith [hδpole_pos (swarmW09CFourTarget QNF kt)])
  have hρcap_half : ∀ kt, ρ_cap' kt ≤ 1 / 2 := fun kt => min_le_left _ _
  have hStep : ∀ (kt : S.κ × Fin 4) (K_prev : Set M),
      IsCompact K_prev → Disjoint K_prev (stage3WhitneyObstacle P S.F') →
      ∃ o : P6A3SingleTubeOut QNF kt (off_kt kt) (g_push kt) (u_g kt) (ρ_cap' kt) (E_base kt),
        Disjoint o.imgBall K_prev := by
    intro kt K_prev hKp_cpt hKp_disj
    set i := swarmW09CFourTarget QNF kt
    have hEb_cl : IsClosed (E_base kt) :=
      ((((((hCol_cl.union hWfr_cl).union hBP_cl).union hOutMer_cl).union hCoreU_cl).union hRibU_cl).union
        ((hRaw_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun lt =>
          (isCompact_range (swarmW09CFourRawDisc QNF lt.1).core.continuous).isClosed)).union
        ((hGP_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun lt =>
          (isCompact_range (g_push lt.1).core.continuous).isClosed)
    let Q_other : Set (Euc 2) :=
      ((fun lt => (y_hit lt).1) '' {lt : S.κ × Fin 4 | swarmW09CFourTarget QNF lt = i ∧ lt ≠ kt}) ∪
      ((fun lt => (x_end lt).1) '' {lt : S.κ × Fin 4 | swarmW09CFourTarget QNF lt = i ∧ lt ≠ kt})
    have hQ_fin : Q_other.Finite :=
      (((hFib_fin i).subset fun _ h => (by exact h.1)).image _).union
        (((hFib_fin i).subset fun _ h => (by exact h.1)).image _)
    obtain ⟨M_q, D_obs, hDo_sub, hDo_pw, hDo_ends, hDo_ext, hDo_cov⟩ :=
      p6a3_append_point_discs (E_disc i) (hE_sub i) (hE_pw i)
        (hy_notE kt) (hxend_notE kt) hQ_fin
        (by rintro _ (⟨lt, ⟨_, _⟩, rfl⟩ | ⟨lt, ⟨_, _⟩, rfl⟩) <;> [exact hy_open lt; exact hxend_open lt])
        (by rintro _ (⟨lt, ⟨hlt, _⟩, rfl⟩ | ⟨lt, ⟨hlt, _⟩, rfl⟩) r_idx
            · revert r_idx; rw [← hlt]; exact hy_notE lt
            · revert r_idx; rw [← hlt]; exact hxend_notE lt)
        (by rintro (⟨lt, ⟨hlt, hne⟩, heq⟩ | ⟨lt, ⟨hlt, _⟩, heq⟩)
            · exact hy_pw lt kt hlt hne heq
            · exact hxend_notY lt kt hlt.symm heq)
        (by rintro (⟨lt, ⟨hlt, _⟩, heq⟩ | ⟨lt, ⟨hlt, hne⟩, heq⟩)
            · exact hxend_notY kt lt hlt heq.symm
            · exact hxend_pw lt kt hlt hne heq)
    have hE_disj_F : Disjoint
        (discCoreMap4D (S.F' i) '' (OpenD2 \ (swarmW07SheetDP S i ∪ ⋃ r_idx, (D_obs r_idx).disc)))
        (E_base kt ∪ K_prev) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, ⟨hx_open, hx_notU⟩, rfl⟩ hmem
      have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall hx_open
      have hxc : discCoreMap4D (S.F' i) x = (S.F' i).core ⟨x, hx_cl⟩ := discCoreMap4D_eq_core (S.F' i) ⟨x, hx_cl⟩
      rw [hxc] at hmem
      have hnotD : ∀ r_idx, x ∉ (D_obs r_idx).disc := fun r_idx h => hx_notU (Or.inr (mem_iUnion.mpr ⟨r_idx, h⟩))
      have hobs_x : (S.F' i).core ⟨x, hx_cl⟩ ∈ stage3WhitneyObstacle P S.F' :=
        Or.inr (mem_iUnion.mpr ⟨i, ⟨x, hx_cl⟩, rfl⟩)
      rcases hmem with (((((((hcol | hw) | hbp) | hom) | hcu) | hru) | hrm) | hgp) | hkp
      · obtain ⟨r0, hr0⟩ := hE_cov i ⟨x, hx_cl⟩ hcol
        exact hnotD (Fin.castAdd M_q r0) (hDo_ext r0 hr0)
      · obtain ⟨l, p, hp⟩ := mem_iUnion.mp hw
        exact Set.disjoint_left.mp (S.whitney l).disjoint_K ⟨p, hp⟩ hobs_x
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hbp
        rcases hl with hb | hp
        · rw [pkg.lift_eq_canonical l] at hb
          exact Set.disjoint_left.mp (pkg.CC.body_clear l) hb hobs_x
        · exact Set.disjoint_left.mp (pkg.lift l).punctureCap.disc.disjoint_K hp hobs_x
      · obtain ⟨lb, p, hp, hpeq⟩ := mem_iUnion.mp hom
        have hp' : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := hp
        have hp_ne : (p.1 : Euc 2) ≠ 0 := norm_pos_iff.mp (by linarith)
        rcases lb with ⟨l, _ | _⟩
        · exact hy_off0 (l, 0) p hp_ne (hpeq ▸ hobs_x)
        · exact hy_off0 (l, 1) p hp_ne (hpeq ▸ hobs_x)
      · obtain ⟨l, z, hz, hz_eq⟩ := mem_iUnion.mp hcu
        rw [swarmW09CSymChart35_scaledEmbed_eq] at hz_eq
        have hpl := pkg.CC.clean l _
          (swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (swarmW09C_symCoreUnivBox_subset_ball2 hz)))
          (hz_eq.symm ▸ hobs_x)
        have hpl0 : z ∈ DiffTop.PlaneA ∪ DiffTop.PlaneB := by
          rcases hpl with ⟨h2, h3⟩ | ⟨h0, h1⟩
          · left; exact ⟨by change (3 / 5 : ℝ) * z 2 = 0 at h2; linarith,
              by change (3 / 5 : ℝ) * z 3 = 0 at h3; linarith⟩
          · right; exact ⟨by change (3 / 5 : ℝ) * z 0 = 0 at h0; linarith,
              by change (3 / 5 : ℝ) * z 1 = 0 at h1; linarith⟩
        exact Set.disjoint_left.mp swarmW09C_symCoreUnivBox_disj_planes hz hpl0
      · obtain ⟨l, z, hz, hz_eq⟩ := mem_iUnion.mp hru
        rw [swarmW09CSymChart35_scaledEmbed_eq] at hz_eq
        have hpl := pkg.CC.clean l _
          (swarmW09C_sym35_mem_closedBall4 (swarmW09C_symRibUnivBox_subset_closedBall2 hz))
          (hz_eq.symm ▸ hobs_x)
        have hpl0 : z ∈ DiffTop.PlaneA ∪ DiffTop.PlaneB := by
          rcases hpl with ⟨h2, h3⟩ | ⟨h0, h1⟩
          · left; exact ⟨by change (3 / 5 : ℝ) * z 2 = 0 at h2; linarith,
              by change (3 / 5 : ℝ) * z 3 = 0 at h3; linarith⟩
          · right; exact ⟨by change (3 / 5 : ℝ) * z 0 = 0 at h0; linarith,
              by change (3 / 5 : ℝ) * z 1 = 0 at h1; linarith⟩
        exact Set.disjoint_left.mp swarmW09C_symRibUnivBox_disj_planes hz hpl0
      · obtain ⟨⟨lt, hne⟩, y, hy⟩ := mem_iUnion.mp hrm
        obtain ⟨hi_eq, _, hy_eq'⟩ := hy_uniq lt i y ⟨x, hx_cl⟩ hy
        obtain ⟨r_idx, hr_idx⟩ := hDo_cov x (Or.inl ⟨lt, ⟨hi_eq.symm, hne⟩, congrArg Subtype.val hy_eq'.symm⟩)
        exact hnotD r_idx hr_idx
      · obtain ⟨⟨lt, hne⟩, u, hu⟩ := mem_iUnion.mp hgp
        rw [swarmW12ConstPushoffSphere_core] at hu
        by_cases hli : swarmW09CFourTarget QNF lt = i
        · have hF_eq : ∀ (a b : ι), a = b → (S.F' a).core ⟨x, hx_cl⟩ = (S.F' b).core ⟨x, hx_cl⟩ :=
            fun a b h => by subst h; rfl
          obtain ⟨hxe, _⟩ := hxend_uniq lt ⟨x, hx_cl⟩ u ((hF_eq _ _ hli).trans hu.symm)
          obtain ⟨r_idx, hr_idx⟩ := hDo_cov x (Or.inr ⟨lt, ⟨hli, hne⟩, congrArg Subtype.val hxe.symm⟩)
          exact hnotD r_idx hr_idx
        · obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε lt u ⟨0, mem_closedBall_self zero_le_one⟩
          exact hεd_avoid (swarmW09CFourTarget QNF lt) u w' hw'.le
            (Or.inr (mem_iUnion.mpr ⟨⟨i, Ne.symm hli⟩, ⟨x, hx_cl⟩, by
              rw [← hw_eq]; change _ = (g_push lt).core u
              rw [swarmW12ConstPushoffSphere_core]; exact hu.symm⟩))
      · exact Set.disjoint_left.mp hKp_disj hkp hobs_x
    obtain ⟨M_raw, M_tubed, g_clear, ρ_s, imgBall, flip_b,
        hρ0, hρlt, hraw_c, hgc_fl, hgc_rc, hgc_rng, hprep, hbij, hout, hin, hclear, hrng,
        himgF, himgD, hco, hct, hci, ht_inj, hDt, hgt⟩ :=
      swarmW12_tube_single_meridian_confined S i (swarmW09CFourRawDisc QNF kt) (hy_inj kt) (hy_bij kt)
        (hy_eq kt) (hy_tr kt) (hy_open kt) (hy_notDP kt) (hy_off0 kt)
        Set.finite_empty (notMem_empty _) D_obs hDo_sub hDo_pw (fun r_idx => (hDo_ends r_idx).1)
        (off_kt kt) (g_push kt)
        (fun y => by rw [B.hG_eq]; exact swarmW12ConstPushoffSphere_core _ _ _ _ y)
        (by rw [B.hG_eq]; exact swarmW12ConstPushoffSphere_range_subset _ _ _ _)
        (swarmW12ConstPushoffSphere_bij (A.G i) (A.G_bij i) _ _ _)
        (hxend_open kt) (fun h => hxend_notY kt kt rfl h.symm) (hxend_notDP kt) (notMem_empty _)
        (fun r_idx => (hDo_ends r_idx).2)
        ((hxend_hit kt).trans (swarmW12ConstPushoffSphere_core _ _ _ _ _).symm)
        (by rw [swarmW12ConstPushoffSphere_localCoreMap]; exact hxend_tr kt)
        (fun x u h => hxend_uniq kt x u (h.trans (swarmW12ConstPushoffSphere_core _ _ _ _ u)))
        (fun l hli => Set.disjoint_left.mpr <| by
          rintro _ ⟨u, rfl⟩ ⟨x, hx⟩
          obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε kt u ⟨0, mem_closedBall_self zero_le_one⟩
          exact hεd_avoid i u w' hw'.le (Or.inr (mem_iUnion.mpr ⟨⟨l, hli⟩, x, by rw [← hw_eq]; exact hx⟩)))
        (hρcap_pos kt) (hρcap_half kt) (hEb_cl.union hKp_cpt.isClosed) hE_disj_F
    exact ⟨⟨M_raw, M_tubed, g_clear, ρ_s, imgBall, flip_b, hρ0, hρlt, hraw_c, hgc_fl, hgc_rc,
      hgc_rng, hprep, hbij, hout, hin, hclear, hrng, himgF, himgD.mono_right Set.subset_union_left,
      hco, hct, hci, ht_inj, hDt, hgt⟩, himgD.mono_right Set.subset_union_right⟩
  -- Step 7: Global `ℕ`-induction over countable `S.κ × Fin 4`
  have : Countable S.κ := p6a3_countable_of_pairwise_disjoint_charts
    (fun k => (pkg.CC.chart k).chart) pkg.CC.pairwise_disjoint
  obtain ⟨enum, henum_inj⟩ := Countable.exists_injective_nat (S.κ × Fin 4)
  let OptOut (n : ℕ) : Type :=
    ∀ kt : S.κ × Fin 4, enum kt = n →
      P6A3SingleTubeOut QNF kt (off_kt kt) (g_push kt) (u_g kt) (ρ_cap' kt) (E_base kt)
  let optRange (n : ℕ) (f : OptOut n) : Set M :=
    ⋃ (kt : S.κ × Fin 4) (h : enum kt = n), Set.range (f kt h).M_tubed.framing
  have hopt_cpt : ∀ n f, IsCompact (optRange n f) := fun n f => by
    by_cases h : ∃ kt, enum kt = n
    · obtain ⟨kt, hkt⟩ := h
      have heq : optRange n f = Set.range (f kt hkt).M_tubed.framing := by
        ext m; constructor
        · intro hm; simp only [optRange, mem_iUnion] at hm
          obtain ⟨kt', h', hm'⟩ := hm
          have : kt' = kt := henum_inj (h'.trans hkt.symm); subst this; exact hm'
        · intro hm; exact Set.mem_iUnion.mpr ⟨kt, Set.mem_iUnion.mpr ⟨hkt, hm⟩⟩
      rw [heq]; exact isCompact_range (f kt hkt).M_tubed.framing.continuous
    · have heq : optRange n f = ∅ := by
        ext m; simp only [optRange, mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
        exact fun kt hkt _ => h ⟨kt, hkt⟩
      rw [heq]; exact isCompact_empty
  have hopt_disj : ∀ n f, Disjoint (optRange n f) (stage3WhitneyObstacle P S.F') := fun n f => by
    rw [Set.disjoint_left]; intro m hm; simp only [optRange, mem_iUnion] at hm
    obtain ⟨kt, hkt, hm'⟩ := hm; exact Set.disjoint_left.mp (f kt hkt).hclear hm'
  let pref : ∀ n : ℕ, {seq : ∀ m < n, OptOut m //
      ∀ m₁ m₂ (h₁ : m₁ < n) (h₂ : m₂ < n), m₁ < m₂ →
        ∀ (kt₂ : S.κ × Fin 4) (hk₂ : enum kt₂ = m₂),
          Disjoint (seq m₂ h₂ kt₂ hk₂).imgBall (optRange m₁ (seq m₁ h₁))} :=
    Nat.rec ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
      fun n ih =>
        let K_prev : Set M := ⋃ m : Fin n, optRange m.1 (ih.1 m.1 m.2)
        have hKp_cpt : IsCompact K_prev := isCompact_iUnion fun m => hopt_cpt m.1 _
        have hKp_disj : Disjoint K_prev (stage3WhitneyObstacle P S.F') :=
          Set.disjoint_iUnion_left.mpr fun m => hopt_disj m.1 _
        let fn : OptOut n := fun kt _ => Classical.choose (hStep kt K_prev hKp_cpt hKp_disj)
        have hfn_disj : ∀ kt hkt, Disjoint (fn kt hkt).imgBall K_prev :=
          fun kt _ => Classical.choose_spec (hStep kt K_prev hKp_cpt hKp_disj)
        ⟨fun m hm => if hmn : m < n then ih.1 m hmn else (show m = n by omega) ▸ fn,
         fun m₁ m₂ h₁ h₂ h12 kt₂ hk₂ => by
           have hm1 : m₁ < n := by omega
           by_cases hm2 : m₂ < n
           · simp only [hm1, hm2, ↓reduceDIte]; exact ih.2 m₁ m₂ hm1 hm2 h12 kt₂ hk₂
           · obtain rfl : m₂ = n := by omega
             simp only [hm1, hm2, ↓reduceDIte]
             exact (hfn_disj kt₂ hk₂).mono_right (Set.subset_iUnion (fun m : Fin m₂ => optRange m.1 (ih.1 m.1 m.2)) ⟨m₁, hm1⟩)⟩
  let out : ∀ kt : S.κ × Fin 4,
      P6A3SingleTubeOut QNF kt (off_kt kt) (g_push kt) (u_g kt) (ρ_cap' kt) (E_base kt) :=
    fun kt => (pref (enum kt + 1)).1 (enum kt) (Nat.lt_succ_self _) kt rfl
  have hpref_agree : ∀ n₁ n₂ (h : n₁ ≤ n₂) m (hm₁ : m < n₁),
      (pref n₂).1 m (lt_of_lt_of_le hm₁ h) = (pref n₁).1 m hm₁ := by
    intro n₁ n₂ h; induction h with
    | refl => intro _ _; rfl
    | @step k hk ih =>
      intro m hm₁; have hmk : m < k := lt_of_lt_of_le hm₁ hk
      change (if h : m < k then (pref k).1 m h else _) = _
      simp only [hmk, ↓reduceDIte]; exact ih m hm₁
  have hTube_disj_prev : ∀ kt₁ kt₂, enum kt₁ < enum kt₂ →
      Disjoint (out kt₂).imgBall (Set.range (out kt₁).M_tubed.framing) := by
    intro kt₁ kt₂ hlt
    have h1 := (pref (enum kt₂ + 1)).2 (enum kt₁) (enum kt₂) (by omega) (Nat.lt_succ_self _) hlt kt₂ rfl
    have hag := hpref_agree (enum kt₁ + 1) (enum kt₂ + 1) (by omega) (enum kt₁) (Nat.lt_succ_self _)
    refine h1.mono_right ?_
    rintro m hm; refine Set.mem_iUnion.mpr ⟨kt₁, Set.mem_iUnion.mpr ⟨rfl, ?_⟩⟩
    rw [hag]; exact hm
  -- Step 8: Inner-disc isolation (`hOnly_in_ne`, `hOnly_in_self`) + `g_clear` clearances
  have hgClear_disj_ch : ∀ kt l, Disjoint (Set.range (out kt).g_clear.framing)
      ((pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) := fun kt l => by
    rw [Set.disjoint_left]; intro m hm1 hm2
    obtain ⟨⟨y, w⟩, hyw⟩ := (out kt).hgc_rng hm1
    obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε kt y w
    exact hεd_avoid _ y w' hw'.le (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hw_eq ▸ hyw.symm ▸ hm2⟩))))
  have hgClear_disj_wband : ∀ kt l, Disjoint (Set.range (out kt).g_clear.framing)
      ((S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := fun kt l => by
    rw [Set.disjoint_left]; intro m hm1 hm2
    obtain ⟨⟨y, w⟩, hyw⟩ := (out kt).hgc_rng hm1
    obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε kt y w
    exact hεd_avoid _ y w' hw'.le (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hw_eq ▸ hyw.symm ▸ hm2⟩)))
  have hGP_disj_raw : ∀ kt₁ kt₂,
      Disjoint (Set.range (out kt₁).g_clear.framing) (Set.range (swarmW09CFourRawDisc QNF kt₂).framing) :=
    fun kt₁ kt₂ => (hgClear_disj_ch kt₁ kt₂.1).mono_right (p6a3_fourRaw_subset_closedBall4 QNF kt₂)
  have hOnly_in_ne : ∀ kt₁ kt₂, kt₁ ≠ kt₂ → ∀ x y : ClosedD2,
      (out kt₁).M_tubed.core x = (out kt₂).M_tubed.core y →
      ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kt₁).ρ_s) ∧
      ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kt₂).ρ_s) := by
    have haux : ∀ kt₁ kt₂, enum kt₁ < enum kt₂ → ∀ x y : ClosedD2,
        (out kt₁).M_tubed.core x = (out kt₂).M_tubed.core y →
        ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kt₁).ρ_s) ∧
        ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kt₂).ρ_s) := by
      intro kt₁ kt₂ hlt x y hEq
      have hne : kt₁ ≠ kt₂ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      by_cases hy_t : 1 / 2 * ((3 / 8 : ℝ) * (out kt₂).ρ_s) ≤ ‖(y : Euc 2)‖ ∧
          ‖(y : Euc 2)‖ < (3 / 8 : ℝ) * (out kt₂).ρ_s
      · exact False.elim (Set.disjoint_left.mp (hTube_disj_prev kt₁ kt₂ hlt)
          ((out kt₂).hcore_tube_mem y hy_t.1 hy_t.2) ((out kt₁).M_tubed.range_core_subset ⟨x, hEq⟩))
      · by_cases hx_t : 1 / 2 * ((3 / 8 : ℝ) * (out kt₁).ρ_s) ≤ ‖(x : Euc 2)‖ ∧
            ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * (out kt₁).ρ_s
        · have hx_img := (out kt₁).hcore_tube_mem x hx_t.1 hx_t.2
          by_cases hy_o : (3 / 8 : ℝ) * (out kt₂).ρ_s ≤ ‖(y : Euc 2)‖
          · exact False.elim (Set.disjoint_left.mp (out kt₁).himg_disj_base hx_img
              (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨kt₂, hne.symm⟩, y, ((out kt₂).hcore_out y hy_o).symm.trans hEq.symm⟩))))
          · have hy_i : ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kt₂).ρ_s) := by
              by_contra h; exact hy_t ⟨le_of_not_ge h, lt_of_not_ge hy_o⟩
            have hy_gp : (out kt₂).M_tubed.core y ∈ Set.range (g_push kt₂).core := by
              rw [(out kt₂).hcore_in y hy_i]
              exact ⟨_, by rw [swarmW12ConstPushoffSphere_core, B.hG_eq]⟩
            exact False.elim (Set.disjoint_left.mp (out kt₁).himg_disj_base hx_img
              (Or.inr (mem_iUnion.mpr ⟨⟨kt₂, hne.symm⟩, hEq ▸ hy_gp⟩)))
        · by_cases hx_o : (3 / 8 : ℝ) * (out kt₁).ρ_s ≤ ‖(x : Euc 2)‖
          · by_cases hy_o : (3 / 8 : ℝ) * (out kt₂).ρ_s ≤ ‖(y : Euc 2)‖
            · rw [(out kt₁).hcore_out x hx_o, (out kt₂).hcore_out y hy_o] at hEq
              exact False.elim (p6a3_fourRaw_disj_all QNF kt₁ kt₂ _ _ (fun h => hne (Prod.mk.inj h).1) hEq)
            · have hy_i : ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kt₂).ρ_s) := by
                by_contra h; exact hy_t ⟨le_of_not_ge h, lt_of_not_ge hy_o⟩
              have hy_gc : (out kt₂).M_tubed.core y ∈ Set.range (out kt₂).g_clear.framing := by
                rw [(out kt₂).hcore_in y hy_i]; exact (out kt₂).g_clear.range_core_subset ⟨_, (out kt₂).hgc_flip _⟩
              exact False.elim (Set.disjoint_left.mp (hGP_disj_raw kt₂ kt₁) hy_gc
                ((swarmW09CFourRawDisc QNF kt₁).range_core_subset ⟨x, ((out kt₁).hcore_out x hx_o).symm.trans hEq⟩))
          · have hx_i : ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kt₁).ρ_s) := by
              by_contra h; exact hx_t ⟨le_of_not_ge h, lt_of_not_ge hx_o⟩
            by_cases hy_o : (3 / 8 : ℝ) * (out kt₂).ρ_s ≤ ‖(y : Euc 2)‖
            · have hx_gc : (out kt₁).M_tubed.core x ∈ Set.range (out kt₁).g_clear.framing := by
                rw [(out kt₁).hcore_in x hx_i]; exact (out kt₁).g_clear.range_core_subset ⟨_, (out kt₁).hgc_flip _⟩
              exact False.elim (Set.disjoint_left.mp (hGP_disj_raw kt₁ kt₂) hx_gc
                ((swarmW09CFourRawDisc QNF kt₂).range_core_subset ⟨y, ((out kt₂).hcore_out y hy_o).symm.trans hEq.symm⟩))
            · exact ⟨hx_i, by by_contra h; exact hy_t ⟨le_of_not_ge h, lt_of_not_ge hy_o⟩⟩
    intro kt₁ kt₂ hne x y hEq
    rcases lt_or_gt_of_ne (fun h => hne (henum_inj h)) with hlt | hgt
    · exact haux kt₁ kt₂ hlt x y hEq
    · exact (haux kt₂ kt₁ hgt y x hEq.symm).symm
  have hOnly_in_self : ∀ kt (x y : ClosedD2), x ≠ y →
      (out kt).M_tubed.core x = (out kt).M_tubed.core y →
      ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kt).ρ_s) ∧
      ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kt).ρ_s) := by
    intro kt x y hne hEq
    by_cases hx_t : 1 / 2 * ((3 / 8 : ℝ) * (out kt).ρ_s) ≤ ‖(x : Euc 2)‖ ∧
        ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * (out kt).ρ_s
    · by_cases hy_o : (3 / 8 : ℝ) * (out kt).ρ_s ≤ ‖(y : Euc 2)‖
      · exact False.elim ((out kt).hD_tube_disj x y hx_t.1 hx_t.2 hy_o hEq)
      · by_cases hy_i : ‖(y : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * (out kt).ρ_s)
        · exact False.elim ((out kt).hg_tube_disj x y hx_t.1 hx_t.2 hy_i hEq)
        · exact False.elim (hne ((out kt).htube_inj hx_t ⟨le_of_not_gt hy_i, lt_of_not_ge hy_o⟩ hEq))
    · by_cases hy_t : 1 / 2 * ((3 / 8 : ℝ) * (out kt).ρ_s) ≤ ‖(y : Euc 2)‖ ∧
          ‖(y : Euc 2)‖ < (3 / 8 : ℝ) * (out kt).ρ_s
      · by_cases hx_o : (3 / 8 : ℝ) * (out kt).ρ_s ≤ ‖(x : Euc 2)‖
        · exact False.elim ((out kt).hD_tube_disj y x hy_t.1 hy_t.2 hx_o hEq.symm)
        · have hx_i : ‖(x : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * (out kt).ρ_s) := by
            by_contra h; exact hx_t ⟨le_of_not_gt h, lt_of_not_ge hx_o⟩
          exact False.elim ((out kt).hg_tube_disj y x hy_t.1 hy_t.2 hx_i hEq.symm)
      · by_cases hx_o : (3 / 8 : ℝ) * (out kt).ρ_s ≤ ‖(x : Euc 2)‖
        · by_cases hy_o : (3 / 8 : ℝ) * (out kt).ρ_s ≤ ‖(y : Euc 2)‖
          · rw [(out kt).hcore_out x hx_o, (out kt).hcore_out y hy_o] at hEq
            exact False.elim (hne (congrArg Prod.fst (hy_inj kt hEq)))
          · have hy_i : ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kt).ρ_s) := by
              by_contra h; exact hy_t ⟨le_of_not_ge h, lt_of_not_ge hy_o⟩
            have hy_gc : (out kt).M_tubed.core y ∈ Set.range (out kt).g_clear.framing := by
              rw [(out kt).hcore_in y hy_i]; exact (out kt).g_clear.range_core_subset ⟨_, (out kt).hgc_flip _⟩
            exact False.elim (Set.disjoint_left.mp (hGP_disj_raw kt kt) hy_gc
              ((swarmW09CFourRawDisc QNF kt).range_core_subset ⟨x, ((out kt).hcore_out x hx_o).symm.trans hEq⟩))
        · have hx_i : ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kt).ρ_s) := by
            by_contra h; exact hx_t ⟨le_of_not_ge h, lt_of_not_ge hx_o⟩
          by_cases hy_o : (3 / 8 : ℝ) * (out kt).ρ_s ≤ ‖(y : Euc 2)‖
          · have hx_gc : (out kt).M_tubed.core x ∈ Set.range (out kt).g_clear.framing := by
              rw [(out kt).hcore_in x hx_i]; exact (out kt).g_clear.range_core_subset ⟨_, (out kt).hgc_flip _⟩
            exact False.elim (Set.disjoint_left.mp (hGP_disj_raw kt kt) hx_gc
              ((swarmW09CFourRawDisc QNF kt).range_core_subset ⟨y, ((out kt).hcore_out y hy_o).symm.trans hEq.symm⟩))
          · exact ⟨hx_i, by by_contra h; exact hy_t ⟨le_of_not_ge h, lt_of_not_ge hy_o⟩⟩
  -- Step 9: Transversality & full Clause-6 pairing for ALL `(kt₁, kt₂) ∈ (S.κ × Fin 4)²`
  have hPush_av_Obs : ∀ kt (y : SphereS2), y ≠ u_g kt →
      (A.G (swarmW09CFourTarget QNF kt)).parallelPushoff (off_kt kt) y ∉ Obs := fun kt y hy hobs => by
    set i := swarmW09CFourTarget QNF kt
    rcases hobs with (hSt | hCol) | hBP
    · rcases hSt with (hK | hbdy) | hFs
      · exact Set.disjoint_left.mp (A.G i).disjoint_K ⟨(y, off_kt kt), rfl⟩ hK
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hbdy
        exact Set.disjoint_left.mp (A.G_disj_bdy i j) ⟨(y, off_kt kt), rfl⟩ hj
      · obtain ⟨j, x, hx⟩ := mem_iUnion.mp hFs
        by_cases hji : j = i
        · subst hji; exact hy (hxend_uniq kt x y hx).2
        · exact hεd_avoid i y (off_kt kt) (hoff_lt_ε kt).le (Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, x, hx⟩))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hCol
      exact hεd_avoid i y (off_kt kt) (hoff_lt_ε kt).le
        (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, Set.image_subset_range _ _ hl⟩))))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hBP
      have h4 : (A.G i).framing (y, off_kt kt) ∈ (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
        Set.image_mono h24 (hl.elim (fun h => (pkg.lift l).body_in_ball2 h) (fun h => (pkg.lift l).puncture_in_ball2 h))
      exact hεd_avoid i y (off_kt kt) (hoff_lt_ε kt).le (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h4⟩))))
  have hseg_eval : ∀ kt (x₁ x₂ : ClosedD2),
      ‖(x₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * (out kt).ρ_s) →
      ‖(x₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * (out kt).ρ_s) →
      ∀ t : Set.Icc (0 : ℝ) 1,
        (out kt).M_tubed.core (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
          (A.G (swarmW09CFourTarget QNF kt)).parallelPushoff (off_kt kt)
            (swarmW12SphereFlipHomeo (u_g kt) (out kt).flip_b
              (swarmW10StereoAtInv (u_g kt)
                ((1 - t.1) • ((16 / (3 * (out kt).ρ_s ^ 2)) • (x₁ : Euc 2)) +
                  t.1 • ((16 / (3 * (out kt).ρ_s ^ 2)) • (x₂ : Euc 2))))) := by
    intro kt x₁ x₂ hx₁ hx₂ t
    have hnorm : ‖(closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2 : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kt).ρ_s) := by
      change ‖(1 - t.1) • (x₁ : Euc 2) + t.1 • (x₂ : Euc 2)‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [t.2.2]), Real.norm_of_nonneg t.2.1]
      nlinarith [t.2.1, t.2.2]
    rw [(out kt).hcore_in _ hnorm, B.hG_eq]
    congr 3; change (16 / (3 * (out kt).ρ_s ^ 2)) • ((1 - t.1) • (x₁ : Euc 2) + t.1 • (x₂ : Euc 2)) = _; module
  have hPair_all : ∀ kt₁ kt₂, kt₁ ≠ kt₂ →
      (∀ x y : ClosedD2, IsManifoldTransverseAt 4
        (discCoreMap4D (out kt₁).M_tubed) (discCoreMap4D (out kt₂).M_tubed) x.1 y.1) ∧
      ∃ inv : {p : ClosedD2 × ClosedD2 | (out kt₁).M_tubed.core p.1 = (out kt₂).M_tubed.core p.2} →
          {p : ClosedD2 × ClosedD2 | (out kt₁).M_tubed.core p.1 = (out kt₂).M_tubed.core p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (out kt₁).M_tubed) (discCoreMap4D (out kt₂).M_tubed)
            (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (out kt₁).M_tubed) (discCoreMap4D (out kt₂).M_tubed)
            p.1.1.1 p.1.2.1))) ∧
        (∀ p : {p : ClosedD2 × ClosedD2 | (out kt₁).M_tubed.core p.1 = (out kt₂).M_tubed.core p.2},
          ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (out kt₁).M_tubed.core (out kt₂).M_tubed.core
              p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
          Disjoint (Set.range D) Obs ∧ HasControlDiameter r η_fill (Set.range D)) := by
    intro kt₁ kt₂ hne
    set i := swarmW09CFourTarget QNF kt₁; set j := swarmW09CFourTarget QNF kt₂
    have hρ₁_half : (out kt₁).ρ_s < 1 / 2 := (out kt₁).hρ_lt.trans_le (hρcap_half kt₁)
    have hρ₂_half : (out kt₂).ρ_s < 1 / 2 := (out kt₂).hρ_lt.trans_le (hρcap_half kt₂)
    have hρ₁_sm : (out kt₁).ρ_s < δ_pole i / 2 :=
      lt_of_lt_of_le (out kt₁).hρ_lt ((min_le_right _ _).trans (by linarith [hδpole_pos i]))
    have hρ₂_sm : (out kt₂).ρ_s < δ_pole j / 2 :=
      lt_of_lt_of_le (out kt₂).hρ_lt ((min_le_right _ _).trans (by linarith [hδpole_pos j]))
    by_cases hij : i = j
    · have hkt2_eq : swarmW09CFourTarget QNF kt₂ = i := hij.symm
      have hoff2 : ‖(off_kt kt₂).1‖ < ε_d i := by rw [← hkt2_eq]; exact hoff_lt_ε kt₂
      have hdu2 : dist (u_g kt₂) (Gfill.u₀ i) < δ_pt i := by rw [← hkt2_eq]; exact hxend_du kt₂
      obtain ⟨e_st, he_dist, he_sgn⟩ :=
        hstab_ii_diff i (off_kt kt₁) (off_kt kt₂) ((hoff_lt_ε kt₁).trans_le (hεd_le_εii i))
          (hoff2.trans_le (hεd_le_εii i)) (hoff_inj kt₁ kt₂ hij hne)
      refine p6a3_clause6_distinct P.orient η_fill Obs (A.G i) (A.G i)
        (off_kt kt₁) (off_kt kt₂) (Gfill.u₀ i) (Gfill.u₀ i) (u_g kt₁) (u_g kt₂)
        (out kt₁).flip_b (out kt₂).flip_b (out kt₁).hρ_pos hρ₁_half (out kt₂).hρ_pos hρ₂_half
        (hδpole_pos i) (hδpole_pos i) hρ₁_sm (hij ▸ hρ₂_sm)
        (out kt₁).M_tubed.core (out kt₂).M_tubed.core
        (discCoreMap4D (out kt₁).M_tubed) (discCoreMap4D (out kt₂).M_tubed)
        (fun x hx => by rw [(out kt₁).hcore_in x hx, B.hG_eq])
        (fun y hy => by rw [(out kt₂).hcore_in y hy, B.hG_eq, hkt2_eq])
        (discCoreMap4D_eq_core _) (discCoreMap4D_eq_core _) (hOnly_in_ne kt₁ kt₂ hne)
        _ (Gfill.inv_self i) (Gfill.inv_self_invol i) (Gfill.inv_self_nofix i)
        (Gfill.inv_self_opp i) (fun p => hG_self_tr i p.1.1 p.1.2 p.2.1 p.2.2) e_st ?_ he_sgn ?_
      · intro p
        have h1 := dist_triangle p.1.1 (e_st p).1.1 (u_g kt₁); rw [dist_comm p.1.1 (e_st p).1.1] at h1
        have h2 := dist_triangle p.1.1 (u_g kt₁) (Gfill.u₀ i)
        have h3 := dist_triangle p.1.2 (e_st p).1.2 (u_g kt₂); rw [dist_comm p.1.2 (e_st p).1.2] at h3
        have h4 := dist_triangle p.1.2 (u_g kt₂) (Gfill.u₀ i)
        have hd1 : dist (e_st p).1.1 p.1.1 < δp_ii i / 2 := (he_dist p).1.trans_le (hpt_p_ii i)
        have hd2 : dist (e_st p).1.2 p.1.2 < δp_ii i / 2 := (he_dist p).2.trans_le (hpt_p_ii i)
        have hu1 : dist (u_g kt₁) (Gfill.u₀ i) < δp_ii i / 2 := (hxend_du kt₁).trans_le ((hδpt_le_ii i).trans (hpt_p_ii i))
        have hu2 : dist (u_g kt₂) (Gfill.u₀ i) < δp_ii i / 2 := hdu2.trans_le ((hδpt_le_ii i).trans (hpt_p_ii i))
        exact ⟨by linarith [(hbd_ii i p).2.2.1, hδp_le_ii i], by linarith [(hbd_ii i p).2.2.2, hδp_le_ii i]⟩
      · intro p x₁ x₂ y₁ y₂ hf₁ hf₂ hx₁ hx₂ hy₁ hy₂ hpx₁ hpx₂ hpy₁ hpy₂
        exact hUp_self_spec i p (off_kt kt₁) (off_kt kt₂) (u_g kt₁) (u_g kt₂)
          (swarmW12SphereFlipHomeo (u_g kt₁) (out kt₁).flip_b) (swarmW12SphereFlipHomeo (u_g kt₂) (out kt₂).flip_b)
          (out kt₁).M_tubed.core (out kt₂).M_tubed.core x₁ x₂ y₁ y₂
          ((16 / (3 * (out kt₁).ρ_s ^ 2)) • x₁.1) ((16 / (3 * (out kt₁).ρ_s ^ 2)) • x₂.1)
          ((16 / (3 * (out kt₂).ρ_s ^ 2)) • y₁.1) ((16 / (3 * (out kt₂).ρ_s ^ 2)) • y₂.1)
          hf₁ hf₂ ((hoff_lt_ε kt₁).trans_le ((hεd_le_vii i).trans (hbd_ii i p).2.1))
          (hoff2.trans_le ((hεd_le_vii i).trans (hbd_ii i p).2.1))
          ((hxend_du kt₁).trans_le ((hδpt_le_ii i).trans (hbd_ii i p).1))
          (hdu2.trans_le ((hδpt_le_ii i).trans (hbd_ii i p).1))
          (swarmW12SphereFlipHomeo_fix_pole _ _) (swarmW12SphereFlipHomeo_fix_pole _ _)
          (hpx₁.symm ▸ (he_dist p).1.trans_le (hbd_ii i p).1)
          (hpx₂.symm ▸ (he_dist (Gfill.inv_self i p)).1.trans_le (hbd_ii i p).1)
          (hpy₁.symm ▸ (he_dist p).2.trans_le (hbd_ii i p).1)
          (hpy₂.symm ▸ (he_dist (Gfill.inv_self i p)).2.trans_le (hbd_ii i p).1)
          (hPush_av_Obs kt₁) (by rw [← hkt2_eq]; exact hPush_av_Obs kt₂)
          (hseg_eval kt₁ x₁ x₂ hx₁ hx₂) (by rw [← hkt2_eq]; exact hseg_eval kt₂ y₁ y₂ hy₁ hy₂)
    · by_cases hJ : j ∈ J_G i
      · have hJi : i ∈ J_G j := ⟨hij, Set.inter_comm _ _ ▸ hJ.2⟩
        obtain ⟨e_st, he_dist, he_sgn⟩ := hstab_ij i j hij (off_kt kt₁) (off_kt kt₂)
          ((hoff_lt_ε kt₁).trans_le (((hJ_bounds i j hJ).2.2).trans ((min_le_left _ _).trans (min_le_left _ _))))
          ((hoff_lt_ε kt₂).trans_le (((hJ_bounds j i hJi).2.2).trans ((min_le_left _ _).trans (min_le_right _ _))))
        refine p6a3_clause6_distinct P.orient η_fill Obs (A.G i) (A.G j)
          (off_kt kt₁) (off_kt kt₂) (Gfill.u₀ i) (Gfill.u₀ j) (u_g kt₁) (u_g kt₂)
          (out kt₁).flip_b (out kt₂).flip_b (out kt₁).hρ_pos hρ₁_half (out kt₂).hρ_pos hρ₂_half
          (hδpole_pos i) (hδpole_pos j) hρ₁_sm hρ₂_sm
          (out kt₁).M_tubed.core (out kt₂).M_tubed.core
          (discCoreMap4D (out kt₁).M_tubed) (discCoreMap4D (out kt₂).M_tubed)
          (fun x hx => by rw [(out kt₁).hcore_in x hx, B.hG_eq])
          (fun y hy => by rw [(out kt₂).hcore_in y hy, B.hG_eq])
          (discCoreMap4D_eq_core _) (discCoreMap4D_eq_core _) (hOnly_in_ne kt₁ kt₂ hne)
          _ (Gfill.inv_ne i j hij) (Gfill.inv_ne_invol i j hij) (Gfill.inv_ne_nofix i j hij)
          (Gfill.inv_ne_opp i j hij) (fun p => hG_ne_tr i j hij p.1.1 p.1.2 p.2) e_st ?_ he_sgn ?_
        · intro p
          have h1 := dist_triangle p.1.1 (e_st p).1.1 (u_g kt₁); rw [dist_comm p.1.1 (e_st p).1.1] at h1
          have h2 := dist_triangle p.1.1 (u_g kt₁) (Gfill.u₀ i)
          have h3 := dist_triangle p.1.2 (e_st p).1.2 (u_g kt₂); rw [dist_comm p.1.2 (e_st p).1.2] at h3
          have h4 := dist_triangle p.1.2 (u_g kt₂) (Gfill.u₀ j)
          have hd1 : dist (e_st p).1.1 p.1.1 < δp_ij i j hij / 2 := (he_dist p).1.trans_le (hpt_p_ij i j hij)
          have hd2 : dist (e_st p).1.2 p.1.2 < δp_ij i j hij / 2 := (he_dist p).2.trans_le (hpt_p_ij i j hij)
          have hu1 : dist (u_g kt₁) (Gfill.u₀ i) < δp_ij i j hij / 2 :=
            (hxend_du kt₁).trans_le (((hJ_bounds i j hJ).2.1.trans (min_le_left _ _)).trans (hpt_p_ij i j hij))
          have hu2 : dist (u_g kt₂) (Gfill.u₀ j) < δp_ij i j hij / 2 :=
            (hxend_du kt₂).trans_le (((hJ_bounds j i hJi).2.1.trans (min_le_right _ _)).trans (hpt_p_ij i j hij))
          exact ⟨by linarith [(hbd_ij i j hij p).2.2.1, (hJ_bounds i j hJ).1.trans (min_le_left _ _)],
                 by linarith [(hbd_ij i j hij p).2.2.2, (hJ_bounds j i hJi).1.trans (min_le_right _ _)]⟩
        · intro p x₁ x₂ y₁ y₂ hf₁ hf₂ hx₁ hx₂ hy₁ hy₂ hpx₁ hpx₂ hpy₁ hpy₂
          exact hUp_ne_spec i j hij p (off_kt kt₁) (off_kt kt₂) (u_g kt₁) (u_g kt₂)
            (swarmW12SphereFlipHomeo (u_g kt₁) (out kt₁).flip_b) (swarmW12SphereFlipHomeo (u_g kt₂) (out kt₂).flip_b)
            (out kt₁).M_tubed.core (out kt₂).M_tubed.core x₁ x₂ y₁ y₂
            ((16 / (3 * (out kt₁).ρ_s ^ 2)) • x₁.1) ((16 / (3 * (out kt₁).ρ_s ^ 2)) • x₂.1)
            ((16 / (3 * (out kt₂).ρ_s ^ 2)) • y₁.1) ((16 / (3 * (out kt₂).ρ_s ^ 2)) • y₂.1)
            hf₁ hf₂
            ((hoff_lt_ε kt₁).trans_le (((hJ_bounds i j hJ).2.2.trans ((min_le_right _ _).trans (min_le_left _ _))).trans (hbd_ij i j hij p).2.1))
            ((hoff_lt_ε kt₂).trans_le (((hJ_bounds j i hJi).2.2.trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hbd_ij i j hij p).2.1))
            ((hxend_du kt₁).trans_le (((hJ_bounds i j hJ).2.1.trans (min_le_left _ _)).trans (hbd_ij i j hij p).1))
            ((hxend_du kt₂).trans_le (((hJ_bounds j i hJi).2.1.trans (min_le_right _ _)).trans (hbd_ij i j hij p).1))
            (swarmW12SphereFlipHomeo_fix_pole _ _) (swarmW12SphereFlipHomeo_fix_pole _ _)
            (hpx₁.symm ▸ (he_dist p).1.trans_le (hbd_ij i j hij p).1)
            (hpx₂.symm ▸ (he_dist (Gfill.inv_ne i j hij p)).1.trans_le (hbd_ij i j hij p).1)
            (hpy₁.symm ▸ (he_dist p).2.trans_le (hbd_ij i j hij p).1)
            (hpy₂.symm ▸ (he_dist (Gfill.inv_ne i j hij p)).2.trans_le (hbd_ij i j hij p).1)
            (hPush_av_Obs kt₁) (hPush_av_Obs kt₂)
            (hseg_eval kt₁ x₁ x₂ hx₁ hx₂) (hseg_eval kt₂ y₁ y₂ hy₁ hy₂)
      · have hdisj_c : ∀ x y : ClosedD2, (out kt₁).M_tubed.core x ≠ (out kt₂).M_tubed.core y := fun x y hEq => by
          have hin := hOnly_in_ne kt₁ kt₂ hne x y hEq
          rw [(out kt₁).hcore_in x hin.1, (out kt₂).hcore_in y hin.2, B.hG_eq] at hEq
          exact hJ ⟨Ne.symm hij, ⟨_, ⟨(_, off_kt kt₁), rfl⟩, ⟨(_, off_kt kt₂), hEq.symm⟩⟩⟩
        exact ⟨fun x y h => False.elim (hdisj_c x y (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at h)),
          id, fun p => False.elim (hdisj_c p.1.1 p.1.2 p.2),
          fun p => False.elim (hdisj_c p.1.1 p.1.2 p.2),
          fun p => False.elim (hdisj_c p.1.1 p.1.2 p.2),
          fun p => False.elim (hdisj_c p.1.1 p.1.2 p.2)⟩
  have hSelf_all : ∀ kt,
      (∀ x y : ClosedD2, x ≠ y → IsManifoldTransverseAt 4
        (discCoreMap4D (out kt).M_tubed) (discCoreMap4D (out kt).M_tubed) x.1 y.1) ∧
      ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (out kt).M_tubed.core p.1 = (out kt).M_tubed.core p.2} →
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (out kt).M_tubed.core p.1 = (out kt).M_tubed.core p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (out kt).M_tubed) (discCoreMap4D (out kt).M_tubed)
            (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (out kt).M_tubed) (discCoreMap4D (out kt).M_tubed)
            p.1.1.1 p.1.2.1))) ∧
        (∀ p, ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (out kt).M_tubed.core (out kt).M_tubed.core
              p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
          Disjoint (Set.range D) Obs ∧ HasControlDiameter r η_fill (Set.range D)) := by
    intro kt
    set i := swarmW09CFourTarget QNF kt
    obtain ⟨e_st, he_dist, he_sgn⟩ := hstab_ii_same i (off_kt kt) ((hoff_lt_ε kt).trans_le (hεd_le_εii i))
    refine p6a3_clause6_self P.orient η_fill Obs (A.G i) (off_kt kt) (u_g kt) (out kt).flip_b
      (out kt).hρ_pos ((out kt).hρ_lt.trans_le (hρcap_half kt))
      (hδpole_pos i) (lt_of_lt_of_le (out kt).hρ_lt ((min_le_right _ _).trans (by linarith [hδpole_pos i])))
      (out kt).M_tubed.core (discCoreMap4D (out kt).M_tubed)
      (fun x hx => by rw [(out kt).hcore_in x hx, B.hG_eq]) (discCoreMap4D_eq_core _) (hOnly_in_self kt)
      _ (Gfill.inv_self i) (Gfill.inv_self_invol i) (Gfill.inv_self_nofix i)
      (Gfill.inv_self_opp i) (fun p => hG_self_tr i p.1.1 p.1.2 p.2.1 p.2.2) e_st ?_ he_sgn ?_
    · intro p
      have h1 := dist_triangle p.1.1 (e_st p).1.1 (u_g kt); rw [dist_comm p.1.1 (e_st p).1.1] at h1
      have h2 := dist_triangle p.1.1 (u_g kt) (Gfill.u₀ i)
      have h3 := dist_triangle p.1.2 (e_st p).1.2 (u_g kt); rw [dist_comm p.1.2 (e_st p).1.2] at h3
      have h4 := dist_triangle p.1.2 (u_g kt) (Gfill.u₀ i)
      have hu : dist (u_g kt) (Gfill.u₀ i) < δp_ii i / 2 := (hxend_du kt).trans_le ((hδpt_le_ii i).trans (hpt_p_ii i))
      exact ⟨by linarith [(hbd_ii i p).2.2.1, (he_dist p).1.trans_le (hpt_p_ii i), hδp_le_ii i],
             by linarith [(hbd_ii i p).2.2.2, (he_dist p).2.trans_le (hpt_p_ii i), hδp_le_ii i]⟩
    · intro p x₁ x₂ y₁ y₂ hf₁ hf₂ hx₁ hx₂ hy₁ hy₂ hpx₁ hpx₂ hpy₁ hpy₂
      exact hUp_self_spec i p (off_kt kt) (off_kt kt) (u_g kt) (u_g kt)
        (swarmW12SphereFlipHomeo (u_g kt) (out kt).flip_b) (swarmW12SphereFlipHomeo (u_g kt) (out kt).flip_b)
        (out kt).M_tubed.core (out kt).M_tubed.core x₁ x₂ y₁ y₂
        ((16 / (3 * (out kt).ρ_s ^ 2)) • x₁.1) ((16 / (3 * (out kt).ρ_s ^ 2)) • x₂.1)
        ((16 / (3 * (out kt).ρ_s ^ 2)) • y₁.1) ((16 / (3 * (out kt).ρ_s ^ 2)) • y₂.1)
        hf₁ hf₂ ((hoff_lt_ε kt).trans_le ((hεd_le_vii i).trans (hbd_ii i p).2.1))
        ((hoff_lt_ε kt).trans_le ((hεd_le_vii i).trans (hbd_ii i p).2.1))
        ((hxend_du kt).trans_le ((hδpt_le_ii i).trans (hbd_ii i p).1))
        ((hxend_du kt).trans_le ((hδpt_le_ii i).trans (hbd_ii i p).1))
        (swarmW12SphereFlipHomeo_fix_pole _ _) (swarmW12SphereFlipHomeo_fix_pole _ _)
        (hpx₁.symm ▸ (he_dist p).1.trans_le (hbd_ii i p).1)
        (hpx₂.symm ▸ (he_dist (Gfill.inv_self i p)).1.trans_le (hbd_ii i p).1)
        (hpy₁.symm ▸ (he_dist p).2.trans_le (hbd_ii i p).1)
        (hpy₂.symm ▸ (he_dist (Gfill.inv_self i p)).2.trans_le (hbd_ii i p).1)
        (hPush_av_Obs kt) (hPush_av_Obs kt)
        (hseg_eval kt x₁ x₂ hx₁ hx₂) (hseg_eval kt y₁ y₂ hy₁ hy₂)
  -- Step 10: `p1aFineStage3Radius` envelope `env k` & `LocallyFinite env`
  let env (k : S.κ) : Set M :=
    setup.C.F.N (B.eκ k) ∪
      (Set.range (S.F' (S.whitneyPair k).firstDisc).framing ∪ Set.range (A.G (S.whitneyPair k).firstDisc).framing) ∪
      (Set.range (S.F' (S.whitneyPair k).secondDisc).framing ∪ Set.range (A.G (S.whitneyPair k).secondDisc).framing)
  have henv_small : ∀ k : S.κ, HasControlDiameter r (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill)) (env k) := by
    intro k
    let δ := stage4PieceRadius_A3 η_fill
    have hFG_sm : ∀ i : ι, HasControlDiameter r (p1aPreparedDiscWhitneyRadius δ)
        (Set.range (S.F' i).framing ∪ Set.range (A.G i).framing) := fun i => by
      have hle_c : ∀ t, p1aPreparedCassonRadius δ t ≤
          chainControlRadius (stage3WhitneyLoopRadius (p1aPreparedDiscWhitneyRadius δ)) 3 (by omega) t :=
        fun t => chainControlRadius_le_self _ (by omega) t
      have hst := hasControlDiameter_star_union (ι := Unit)
        (hasControlDiameter_mono_radius hle_c (B.hF_small i))
        (fun _ => hasControlDiameter_mono_radius hle_c (A.G_small i))
        (fun _ => ⟨(A.G i).core (Gfill.u₀ i),
          (S.F' i).range_core_subset ⟨Gfill.x₀ i, (B.hcoreF i).symm ▸ Gfill.hit₀ i⟩,
          (A.G i).range_core_subset ⟨Gfill.u₀ i, rfl⟩⟩)
      exact hasControlDiameter_mono_radius (stage3WhitneyLoopRadius_le_self _)
        (hst.mono (by rintro m (h | h); exact Or.inl h; exact Or.inr (mem_iUnion.mpr ⟨(), h⟩)))
    have hN_sm : HasControlDiameter r (p1aPreparedDiscWhitneyRadius δ) (setup.C.F.N (B.eκ k)) :=
      hasControlDiameter_mono_radius (stage3WhitneyLoopRadius_le_self _) (setup.C.F.N_small (B.eκ k))
    let pet : Bool → Set M := fun b =>
      if b then Set.range (S.F' (S.whitneyPair k).firstDisc).framing ∪ Set.range (A.G (S.whitneyPair k).firstDisc).framing
      else Set.range (S.F' (S.whitneyPair k).secondDisc).framing ∪ Set.range (A.G (S.whitneyPair k).secondDisc).framing
    have hmeet : ∀ b : Bool, (setup.C.F.N (B.eκ k) ∩ pet b).Nonempty := by
      intro b
      have hpt : (A.F (setup.col.D.pair (B.eκ k)).firstDisc).core ((setup.col.D.pair (B.eκ k)).firstPoint true) ∈
          setup.C.F.N (B.eκ k) := by
        change (A.F (setup.C.F.D.pair (B.eκ k)).firstDisc).core ((setup.C.F.D.pair (B.eκ k)).firstPoint true) ∈
          setup.C.F.N (B.eκ k)
        obtain ⟨p, _, hp⟩ := (setup.itemR (B.eκ k)).pair_in_collar true
        rw [← hp, ← (setup.itemR (B.eκ k)).collarExt_eq p]
        exact interior_subset ((setup.itemR (B.eκ k)).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
      cases b
      · refine ⟨_, hpt, Or.inl ((S.F' _).range_core_subset ⟨(setup.col.D.pair (B.eκ k)).secondPoint true, ?_⟩)⟩
        rw [B.hcoreF, B.hpair_snd]; exact ((setup.col.D.pair (B.eκ k)).same_image true).symm
      · refine ⟨_, hpt, Or.inl ((S.F' _).range_core_subset ⟨(setup.col.D.pair (B.eκ k)).firstPoint true, ?_⟩)⟩
        rw [B.hcoreF, B.hpair_fst]
    refine (hasControlDiameter_star_union hN_sm (fun b => by cases b <;> exact hFG_sm _) hmeet).mono ?_
    rintro m ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.mpr ⟨true, h⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨false, h⟩)
  have himg_sub_N : ∀ k : S.κ, (pkg.CC.chart k).chart.imgBall ⊆ setup.C.F.N (B.eκ k) := fun k => by
    rw [B.hchart_eq k]; exact (setup.itemC (B.eκ k)).corner_imgBall_sub_N.trans interior_subset
  have henv_lf : LocallyFinite env := by
    have hLF_u : ∀ {α : Type} {U V : α → Set M}, LocallyFinite U → LocallyFinite V → LocallyFinite (fun a => U a ∪ V a) :=
      fun hU hV x => by
        obtain ⟨t₁, ht₁, hf₁⟩ := hU x; obtain ⟨t₂, ht₂, hf₂⟩ := hV x
        refine ⟨t₁ ∩ t₂, Filter.inter_mem ht₁ ht₂, (hf₁.union hf₂).subset ?_⟩
        rintro a ⟨y, hyU | hyV, hy1, hy2⟩
        · exact Or.inl ⟨y, hyU, hy1⟩
        · exact Or.inr ⟨y, hyV, hy2⟩
    have hFG_lf : LocallyFinite (fun i : ι => Set.range (S.F' i).framing ∪ Set.range (A.G i).framing) :=
      hLF_u B.hF_lf (A.FG_lf.subset fun _ => Set.subset_union_right)
    have hfib_fst : ∀ i, {k : S.κ | (S.whitneyPair k).firstDisc = i}.Finite := fun i =>
      ((hFib_fin i).image Prod.fst).subset fun k hk => ⟨(k, 1), hk, rfl⟩
    have hfib_snd : ∀ i, {k : S.κ | (S.whitneyPair k).secondDisc = i}.Finite := fun i =>
      ((hFib_fin i).image Prod.fst).subset fun k hk => ⟨(k, 0), hk, rfl⟩
    exact hLF_u (hLF_u (setup.C.F.N_lf.comp_injective B.eκ.injective) (p6a3_locallyFinite_reindex hFG_lf hfib_fst))
      (p6a3_locallyFinite_reindex hFG_lf hfib_snd)
  -- Step 11: Clearance helpers and final assembly of `SwarmW09CUnifiedFourTubing QNF`
  have hcol_clear : ∀ kt l, Disjoint (Set.range (out kt).M_tubed.framing) (Set.range (S.outerCollar l).collarMap) := by
    intro kt l; rw [Set.disjoint_left]; intro m hm hcol
    rcases (out kt).hrng_sub hm with (h | h) | h
    · rcases kt with ⟨k, t⟩; fin_cases t
      · exact Set.disjoint_left.mp (B.hmerA_raw_disj_collar k l) h hcol
      · exact Set.disjoint_left.mp (B.hmerB_raw_disj_collar k l) h hcol
      · exact Set.disjoint_left.mp (p6a3_symRaw_disj_collar_and_band QNF k l).1.1 h hcol
      · exact Set.disjoint_left.mp (p6a3_symRaw_disj_collar_and_band QNF k l).2.1 h hcol
    · exact Set.disjoint_left.mp (out kt).himg_disj_base h
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hcol⟩))))))))
    · obtain ⟨⟨y, w⟩, rfl⟩ := (out kt).hgc_rng h
      obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε kt y w
      exact hεd_avoid _ y w' hw'.le (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hw_eq ▸ hcol⟩))))
  have hint_core : ∀ k (b : Bool),
      Disjoint ((out (k, if b then 1 else 0)).M_tubed.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
        (pkg.lift k).model.toThickened.coreSurface := by
    intro k b; set kt : S.κ × Fin 4 := (k, if b then 1 else 0)
    rw [Set.disjoint_left]; rintro _ ⟨x, _, rfl⟩ hcore
    have hthick : (out kt).M_tubed.core x ∈ (pkg.lift k).model.toThickened.thickening :=
      (pkg.lift k).model.toThickened.coreSurface_subset hcore
    by_cases ho : (3 / 8 : ℝ) * (out kt).ρ_s ≤ ‖(x : Euc 2)‖
    · rw [(out kt).hcore_out x ho] at hcore
      cases b
      · exact Set.disjoint_left.mp (p6a3_rawMer_disj_coreSurface B k).1 ⟨x, rfl⟩ hcore
      · exact Set.disjoint_left.mp (p6a3_rawMer_disj_coreSurface B k).2 ⟨x, rfl⟩ hcore
    · by_cases ht : 1 / 2 * ((3 / 8 : ℝ) * (out kt).ρ_s) ≤ ‖(x : Euc 2)‖
      · exact Set.disjoint_left.mp (out kt).himg_disj_base
          ((out kt).hcore_tube_mem x ht (lt_of_not_ge ho))
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, Or.inl hthick⟩)))))))
      · have hgc : (out kt).M_tubed.core x ∈ Set.range (out kt).g_clear.framing := by
          rw [(out kt).hcore_in x (le_of_not_ge ht)]; exact (out kt).g_clear.range_core_subset ⟨_, (out kt).hgc_flip _⟩
        exact Set.disjoint_left.mp (hgClear_disj_ch kt k) hgc (Set.image_mono h24 ((pkg.lift k).body_in_ball2 hthick))
  let addedSet : S.κ → Bool → Set M := fun k b =>
    (swarmW09CFourRawDisc QNF (k, if b then 1 else 0)).framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 3 / 8} ∪
      (out (k, if b then 1 else 0)).imgBall ∪ Set.range (out (k, if b then 1 else 0)).g_clear.framing
  exact ⟨{
    M_raw := fun kt => (out kt).M_raw
    M_tubed := fun kt => (out kt).M_tubed
    g_clear := fun kt => (out kt).g_clear
    off := off_kt
    u_g := u_g
    ρ_s := fun kt => (out kt).ρ_s
    imgBall := fun kt => (out kt).imgBall
    flip_b := fun kt => (out kt).flip_b
    env := env
    off_ne := hoff_ne0
    ρ_pos := fun kt => (out kt).hρ_pos
    ρ_lt_half := fun kt => (out kt).hρ_lt.trans_le (hρcap_half kt)
    raw_core_eq := fun kt => (out kt).hraw_core
    g_core_rng := fun kt => (out kt).hgc_rng_core
    prep := fun kt => (out kt).hprep
    bij := fun kt => (out kt).hbij
    outer_eq_316 := fun kt => (out kt).hout_316
    in_added := fun kt => (out kt).hin_added
    clear_obs := fun kt => (out kt).hclear
    rng_sub := fun kt => (out kt).hrng_sub
    imgBall_sub_F := fun kt => (out kt).himg_sub_F
    core_out := fun kt => (out kt).hcore_out
    core_tube_mem := fun kt => (out kt).hcore_tube_mem
    core_in := fun kt => (out kt).hcore_in
    only_in_ne := hOnly_in_ne
    only_in_self := hOnly_in_self
    collar_clear := hcol_clear
    imgBall_whitney_clear := fun kt =>
      (out kt).himg_disj_base.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
    imgBall_symCore_clear := fun kt l =>
      (out kt).himg_disj_base.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h⟩)))))
    imgBall_symRib_clear := fun kt l =>
      (out kt).himg_disj_base.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h⟩))))
    g_clear_disj_charts := hgClear_disj_ch
    g_clear_disj_whitney_band := hgClear_disj_wband
    mer_int_disj_core := hint_core
    mer_disj_symRib := fun k l b => by
      set kt : S.κ × Fin 4 := (k, if b then 1 else 0)
      rw [Set.disjoint_left]; intro m hm hru
      rcases (out kt).hrng_sub hm with (h | h) | h
      · by_cases hkl : k = l
        · subst hkl
          obtain ⟨z, hz, rfl⟩ := hru
          rw [swarmW09CSymChart35_scaledEmbed_eq] at h
          have hL : ∀ (L : SwarmLiftedCliffordModel (pkg.CC.chart k).chart (swarmW05_K_subset_obstacle S)),
              L = pkg.CC.cliffordModel k →
              ∀ p : StandardHandle,
                (if b then L.meridianB.framing p else L.meridianA.framing p) =
                  (pkg.CC.chart k).chart.scaledEmbed
                    (if b then swarmModelMeridianB.framing p else swarmModelMeridianA.framing p) := by
            rintro L rfl p; cases b <;> rfl
          obtain ⟨p, hp⟩ := h
          have hEq_m : (pkg.CC.chart k).chart.scaledEmbed
              (if b then swarmModelMeridianB.framing p else swarmModelMeridianA.framing p) =
              (pkg.CC.chart k).chart.scaledEmbed (swarmW09CSymScale35 • z) := by
            rw [← hL (pkg.lift k) (pkg.lift_eq_canonical k) p]; cases b <;> exact hp
          have hp4 : (if b then swarmModelMeridianB.framing p else swarmModelMeridianA.framing p) ∈
              Metric.closedBall (0 : Euc4) 4 := by
            cases b
            · exact h24 (swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩)
            · exact h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)
          have hz4 := swarmW09C_sym35_mem_closedBall4 (swarmW09C_symRibUnivBox_subset_closedBall2 hz)
          have hz_eq := (pkg.CC.chart k).chart.scaledEmbed_injOn (pkg.CC.chart k).scale_four.le hp4 hz4 hEq_m
          cases b
          · exact (swarmW09C_sym35_symRibUnivBox_disj_rawMeridians hz).1 ⟨p, hz_eq⟩
          · exact (swarmW09C_sym35_symRibUnivBox_disj_rawMeridians hz).2 ⟨p, hz_eq⟩
        · exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hkl)
            (p6a3_fourRaw_subset_imgBall QNF kt h) (hRibU_sub l hru)
      · exact Set.disjoint_left.mp (out kt).himg_disj_base h
          (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hru⟩))))
      · obtain ⟨z, hz, rfl⟩ := hru
        rw [swarmW09CSymChart35_scaledEmbed_eq] at h
        exact Set.disjoint_left.mp (hgClear_disj_ch kt l) h
          ⟨_, swarmW09C_sym35_mem_closedBall4 (swarmW09C_symRibUnivBox_subset_closedBall2 hz), rfl⟩
    mer_raw_pipe_disj_whitney := fun k l b => by
      set kt : S.κ × Fin 4 := (k, if b then 1 else 0)
      rw [Set.disjoint_left]; rintro m ⟨hm, hng⟩ hW
      rcases (out kt).hrng_sub hm with (h | h) | h
      · cases b
        · exact Set.disjoint_left.mp (B.hmerA_raw_disj_whitney k l) h hW
        · exact Set.disjoint_left.mp (B.hmerB_raw_disj_whitney k l) h hW
      · exact Set.disjoint_left.mp (out kt).himg_disj_base h
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, (S.whitney l).range_core_subset hW⟩))))))))
      · exact hng h
    symMer_raw_pipe_disj_whitney := fun k l b => by
      set kt : S.κ × Fin 4 := (k, if b then 3 else 2)
      rw [Set.disjoint_left]; rintro m ⟨hm, hng⟩ hW
      rcases (out kt).hrng_sub hm with (h | h) | h
      · cases b
        · exact Set.disjoint_left.mp (p6a3_symRaw_disj_whitney QNF k l).1 h hW
        · exact Set.disjoint_left.mp (p6a3_symRaw_disj_whitney QNF k l).2 h hW
      · exact Set.disjoint_left.mp (out kt).himg_disj_base h
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, (S.whitney l).range_core_subset hW⟩))))))))
      · exact hng h
    symMer_disj_body_puncture := fun k l b => by
      set kt : S.κ × Fin 4 := (k, if b then 3 else 2)
      rw [Set.disjoint_left]; intro m hm hbp
      rcases (out kt).hrng_sub hm with (h | h) | h
      · refine Set.disjoint_left.mp (swarmW09C_sym35_ball2_disj_body_puncture B k l) ?_ hbp
        obtain ⟨p, rfl⟩ := h; cases b
        · exact ⟨_, swarmW09C_symFlatMerA_mem_ball2 p, rfl⟩
        · exact ⟨_, swarmW09C_symFlatMerB_mem_ball2 p, rfl⟩
      · exact Set.disjoint_left.mp (out kt).himg_disj_base h
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hbp⟩)))))))
      · exact Set.disjoint_left.mp (hgClear_disj_ch kt l) h
          (Set.image_mono h24 (hbp.elim (fun h' => (pkg.lift l).body_in_ball2 h') (fun h' => (pkg.lift l).puncture_in_ball2 h')))
    symMer_disj_outer_rawMer := fun k l b b' => by
      set kt : S.κ × Fin 4 := (k, if b then 3 else 2)
      rw [Set.disjoint_left]; intro m hm hrm
      rcases (out kt).hrng_sub hm with (h | h) | h
      · obtain ⟨p, rfl⟩ := h; obtain ⟨q, _, hq⟩ := hrm
        have hfr : (swarmW09CFourRawDisc QNF (l, if b' then 1 else 0)).framing q =
            (swarmW09CFourRawDisc QNF kt).framing p := by cases b' <;> exact hq
        exact p6a3_fourRaw_disj_all QNF (l, if b' then 1 else 0) kt q p
          (fun he => by
            have := congrArg (fun x : S.κ × Fin 4 => x.2) (Prod.mk.inj he).1
            cases b <;> cases b' <;> simp [kt] at this) hfr
      · exact Set.disjoint_left.mp (out kt).himg_disj_base h
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨(l, b'), hrm⟩))))))
      · obtain ⟨q, _, rfl⟩ := hrm
        exact Set.disjoint_left.mp (hgClear_disj_ch kt l) h
          (p6a3_fourRaw_subset_closedBall4 QNF (l, if b' then 1 else 0) ⟨q, by cases b' <;> rfl⟩)
    symMer_disj_whitney_band := fun k l b => by
      set kt : S.κ × Fin 4 := (k, if b then 3 else 2)
      rw [Set.disjoint_left]; intro m hm hwb
      rcases (out kt).hrng_sub hm with (h | h) | h
      · cases b
        · exact Set.disjoint_left.mp (p6a3_symRaw_disj_collar_and_band QNF k l).1.2 h hwb
        · exact Set.disjoint_left.mp (p6a3_symRaw_disj_collar_and_band QNF k l).2.2 h hwb
      · obtain ⟨p, _, hp⟩ := hwb
        exact Set.disjoint_left.mp (out kt).himg_disj_base h
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, p, hp⟩))))))))
      · exact Set.disjoint_left.mp (hgClear_disj_wband kt l) h hwb
    mer_added := addedSet
    mer_cap_cases := fun k b p => by
      by_cases h : (3 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖
      · left; cases b
        · exact (out (k, 0)).hout_316 p h
        · exact (out (k, 1)).hout_316 p h
      · right; cases b
        · exact (out (k, 0)).hin_added p (lt_of_not_ge h)
        · exact (out (k, 1)).hin_added p (lt_of_not_ge h)
    mer_added_foreign_body := fun k l hkl b => by
      rw [Set.disjoint_left]; rintro m ((h | h) | h) hbody
      · exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hkl)
          (p6a3_fourRaw_subset_imgBall QNF (k, if b then 1 else 0) (Set.image_subset_range _ _ h))
          (pkg.body_and_puncture_subset_imgBall l (Or.inl hbody))
      · exact Set.disjoint_left.mp (out (k, if b then 1 else 0)).himg_disj_base h
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl hbody⟩)))))))
      · exact Set.disjoint_left.mp (hgClear_disj_ch (k, if b then 1 else 0) l) h
          (Set.image_mono h24 ((pkg.lift l).body_in_ball2 hbody))
    mer_added_puncture := fun k l b => by
      rw [Set.disjoint_left]; rintro m ((h | h) | h) hpunc
      · by_cases hkl : k = l
        · subst hkl; cases b
          · exact Set.disjoint_left.mp (pkg.lift k).meridianA_disjoint_puncture (Set.image_subset_range _ _ h) hpunc
          · exact Set.disjoint_left.mp (pkg.lift k).meridianB_disjoint_puncture (Set.image_subset_range _ _ h) hpunc
        · exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hkl)
            (p6a3_fourRaw_subset_imgBall QNF (k, if b then 1 else 0) (Set.image_subset_range _ _ h))
            (pkg.body_and_puncture_subset_imgBall l (Or.inr hpunc))
      · exact Set.disjoint_left.mp (out (k, if b then 1 else 0)).himg_disj_base h
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inr hpunc⟩)))))))
      · exact Set.disjoint_left.mp (hgClear_disj_ch (k, if b then 1 else 0) l) h
          (Set.image_mono h24 ((pkg.lift l).puncture_in_ball2 hpunc))
    mer_added_outer_meridian := fun k l b b' => by
      rw [Set.disjoint_left]; rintro m ((⟨q, hq, rfl⟩ | h) | h) ⟨p, hp, hpeq⟩
      · have hfr : (swarmW09CFourRawDisc QNF (l, if b' then 1 else 0)).framing p =
            (swarmW09CFourRawDisc QNF (k, if b then 1 else 0)).framing q := by cases b' <;> exact hpeq
        have hne : ((l, if b' then (1 : Fin 4) else 0), p) ≠ ((k, if b then (1 : Fin 4) else 0), q) := fun he => by
          have hpq : p = q := (Prod.mk.inj he).2
          subst hpq; linarith [show ‖(p.1 : Euc 2)‖ ≤ 3 / 8 from hq, show (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ from hp]
        exact p6a3_fourRaw_disj_all QNF (l, if b' then 1 else 0) (k, if b then 1 else 0) p q hne hfr
      · exact Set.disjoint_left.mp (out (k, if b then 1 else 0)).himg_disj_base h
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨(l, b'), p, hp, hpeq⟩))))))
      · exact Set.disjoint_left.mp (hgClear_disj_ch (k, if b then 1 else 0) l) h
          (hpeq ▸ p6a3_fourRaw_subset_closedBall4 QNF (l, if b' then 1 else 0) ⟨p, by cases b' <;> rfl⟩)
    env_small := henv_small
    env_lf := henv_lf
    chart_sub_env := fun k => (himg_sub_N k).trans (Set.subset_union_left.trans Set.subset_union_left)
    N_sub_env := fun k => Set.subset_union_left.trans Set.subset_union_left
    tubed_sub_env := fun kt => by
      intro m hm
      rcases (out kt).hrng_sub hm with (h | h) | h
      · exact Or.inl (Or.inl (himg_sub_N kt.1 (p6a3_fourRaw_subset_imgBall QNF kt h)))
      · rcases kt with ⟨k, t⟩; fin_cases t
        · exact Or.inr (Or.inl ((out (k, 0)).himg_sub_F h))
        · exact Or.inl (Or.inr (Or.inl ((out (k, 1)).himg_sub_F h)))
        · exact Or.inr (Or.inl ((out (k, 2)).himg_sub_F h))
        · exact Or.inl (Or.inr (Or.inl ((out (k, 3)).himg_sub_F h)))
      · have hg := swarmW12ConstPushoffSphere_range_subset _ _ _ _ ((out kt).hgc_rng h)
        rcases kt with ⟨k, t⟩; fin_cases t
        · exact Or.inr (Or.inr hg)
        · exact Or.inl (Or.inr (Or.inr hg))
        · exact Or.inr (Or.inr hg)
        · exact Or.inl (Or.inr (Or.inr hg))
    four_transverse := fun kt₁ kt₂ x y hne => by
      by_cases hkt : kt₁ = kt₂
      · subst hkt; exact (hSelf_all kt₁).1 x y (fun h => hne (by subst h; rfl))
      · exact (hPair_all kt₁ kt₂ hkt).1 x y
    distinct_pair_fill := fun kt₁ kt₂ hne => (hPair_all kt₁ kt₂ hne).2
    self_pair_fill := fun kt => (hSelf_all kt).2
  }⟩

/-- Packaged family of auxiliary symmetric contraction spheres `S_sym k` built atop
`T : SwarmW09CUnifiedFourTubing QNF` for arbitrary small `0 < ε k ≤ 1 / 64`, with ALL global
clearances (`bodyObstacle_v4`, `outerCollar`, `Whitney` bands, outer raw meridians, model-zone
disjointness from all canonical meridians / foreign spheres / own caps / Whitney cores except the
single unique transverse hit `(x_sym k, symHitPole)`!). -/
structure SwarmW09CAuxSymSphereFamily
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A)
    (T : SwarmW09CUnifiedFourTubing QNF)
    (ε : QNF.B.S3.S.κ → ℝ) where
  sph : ∀ k : QNF.B.S3.S.κ,
    SwarmW13SymContractionSphere (swarmW09CSymChart35 (QNF.B.S3.pkg.CC.chart k).chart)
      (T.M_tubed (k, 2)) (T.M_tubed (k, 3)) (ε k) swarmW09CSymEtaM
  x_sym : QNF.B.S3.S.κ → ClosedD2
  x_sym_pos : ∀ k, 0 < ‖(x_sym k : Euc 2)‖
  x_sym_lt : ∀ k, ‖(x_sym k : Euc 2)‖ < 7 / 16
  x_sym_hit : ∀ k, (QNF.B.S3.S.whitney k).core (x_sym k) = (sph k).sphere.core symHitPole
  x_sym_uniq_pt : ∀ k (y : ClosedD2),
    (QNF.B.S3.S.whitney k).core y = (sph k).sphere.core symHitPole → y = x_sym k
  x_sym_ne_q : ∀ k l, (sph k).sphere.core symHitPole ≠ QNF.B.S3.pkg.q l
  x_sym_transverse : ∀ k,
    IsManifoldTransverseAt 4 (discCoreMap4D (QNF.B.S3.S.whitney k))
      (sphereLocalCoreMap4D (sph k).sphere symHitPole) (x_sym k).1 (sphereLocalCoord4D symHitPole)
  framing_sub_env : ∀ k, Set.range (sph k).sphere.framing ⊆ T.env k
  framing_disj_bodyObs : ∀ k, Disjoint (Set.range (sph k).sphere.framing) QNF.B.S3.pkg.bodyObstacle_v4
  framing_disj_outerCollar : ∀ k l,
    Disjoint (Set.range (sph k).sphere.framing) (Set.range (QNF.B.S3.S.outerCollar l).collarMap)
  framing_disj_whitney_band : ∀ k l,
    Disjoint (Set.range (sph k).sphere.framing)
      ((QNF.B.S3.S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  framing_disj_outer_rawMer : ∀ k l (b : Bool),
    Disjoint (Set.range (sph k).sphere.framing)
      (QNF.B.S3.pkg.rawMeridianFraming l b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  model_disj_mer : ∀ k l (b : Bool) (q : SphereS2) (w : ClosedD2),
    1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
    (sph k).sphere.framing (q, w) ∉ Set.range (T.M_tubed (l, if b then 1 else 0)).framing
  model_disj_other_sym : ∀ k l, k ≠ l → ∀ (q : SphereS2) (w : ClosedD2),
    1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
    (sph k).sphere.framing (q, w) ∉ Set.range (sph l).sphere.framing
  model_disj_own_caps : ∀ k (q q' : SphereS2) (w w' : ClosedD2),
    1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
    (symRadSqB q'.1 ≤ 1 / 128 ∨ symRadSqA q'.1 ≤ 1 / 128) →
    (sph k).sphere.framing (q, w) ≠ (sph k).sphere.framing (q', w')
  model_whitney_hits : ∀ k l (q : SphereS2) (x : ClosedD2),
    1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
    (sph k).sphere.core q = (QNF.B.S3.S.whitney l).core x →
    k = l ∧ q = symHitPole ∧ x = x_sym k
  ribBox_sub_env : ∀ k,
    (swarmW09CSymChart35 (QNF.B.S3.pkg.CC.chart k).chart).scaledEmbed '' swarmW09CSymRibUnivBox ⊆ T.env k
  ribBox_disj_bodyObs : ∀ k,
    Disjoint ((swarmW09CSymChart35 (QNF.B.S3.pkg.CC.chart k).chart).scaledEmbed ''
        (Metric.ball (0 : Euc4) 2 ∩ swarmW09CSymRibUnivBox))
      QNF.B.S3.pkg.bodyObstacle_v4
  ribBox_disj_whitney_band : ∀ k l,
    Disjoint ((swarmW09CSymChart35 (QNF.B.S3.pkg.CC.chart k).chart).scaledEmbed ''
        (Metric.ball (0 : Euc4) 2 ∩ swarmW09CSymRibUnivBox))
      ((QNF.B.S3.S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖})

private lemma p6a3_symCapArgA_handle_half {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η)
    (hη_leM : 2 * η ≤ 1 / 4 * swarmW09CSymEtaM) (hε_le : ε + 2 * η ≤ 3 / 4 * swarmW09CSymEtaM)
    (q : SphereS2) (w : ClosedD2) (hA : symRadSqA q.1 ≤ 1 / 128) :
    ∃ h : StandardHandle,
      symCapArgA ε η swarmW09CSymEtaM (q.1, w.1) = handleToEuc4 h ∧
      ‖(h.1 : Euc 2)‖ ^ 2 ≤ 1 / 2 := by
  let u : Euc 2 := WithLp.toLp 2 ![8 * (q.1 0 - symAxisA (q.1 1)), 8 * q.1 2]
  let v : Euc 2 := WithLp.toLp 2 ![-(η / swarmW09CSymEtaM) * (swarmClamp2D w.1) 0,
    symSignSmooth (q.1 1) * ((ε + η * (swarmClamp2D w.1) 1) / swarmW09CSymEtaM)]
  have hu_sq : ‖u‖ ^ 2 = 64 * symRadSqA q.1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [u, symRadSqA, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hu_half : ‖u‖ ^ 2 ≤ 1 / 2 := by linarith
  have hu_le : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
  have hw_le2 : ‖swarmClamp2D w.1‖ ≤ 2 := (swarmClamp2D_norm_lt_two w.1).le
  have hw0 : |(swarmClamp2D w.1) 0| ≤ 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmClamp2D w.1) (0 : Fin 2)).trans hw_le2
  have hw1 : |(swarmClamp2D w.1) 1| ≤ 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmClamp2D w.1) (1 : Fin 2)).trans hw_le2
  have hηM : (0 : ℝ) < swarmW09CSymEtaM := by unfold swarmW09CSymEtaM; norm_num
  have ha0 : |-(η / swarmW09CSymEtaM) * (swarmClamp2D w.1) 0| ≤ 1 / 4 := by
    rw [abs_mul, abs_neg, abs_of_pos (div_pos hη0 hηM)]
    have hdiv : η / swarmW09CSymEtaM * 2 ≤ 1 / 4 := by rw [div_mul_eq_mul_div, div_le_iff₀ hηM]; linarith
    nlinarith [div_nonneg hη0.le hηM.le]
  have ha1 : |symSignSmooth (q.1 1) * ((ε + η * (swarmClamp2D w.1) 1) / swarmW09CSymEtaM)| ≤ 3 / 4 := by
    rw [abs_mul, abs_div, abs_of_pos hηM]
    have hnum : |ε + η * (swarmClamp2D w.1) 1| ≤ 3 / 4 * swarmW09CSymEtaM :=
      (abs_add_le _ _).trans (by
        rw [abs_of_pos hε0, abs_mul, abs_of_pos hη0]; nlinarith)
    have hdiv : |ε + η * (swarmClamp2D w.1) 1| / swarmW09CSymEtaM ≤ 3 / 4 := (div_le_iff₀ hηM).mpr hnum
    have hs := symSignSmooth_abs_le_one (q.1 1)
    nlinarith [abs_nonneg (symSignSmooth (q.1 1)), div_nonneg (abs_nonneg (ε + η * (swarmClamp2D w.1) 1)) hηM.le]
  have hv_le : ‖v‖ ≤ 1 := by
    have hsq : ‖v‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [v, Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [abs_nonneg (-(η / swarmW09CSymEtaM) * (swarmClamp2D w.1) 0),
        abs_nonneg (symSignSmooth (q.1 1) * ((ε + η * (swarmClamp2D w.1) 1) / swarmW09CSymEtaM))]
    nlinarith [norm_nonneg v]
  exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩), rfl, hu_half⟩

private lemma p6a3_symCapArgB_handle_half {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η)
    (hη_leM : 2 * η ≤ 1 / 4 * swarmW09CSymEtaM) (hε_le : ε + 2 * η ≤ 3 / 4 * swarmW09CSymEtaM)
    (q : SphereS2) (w : ClosedD2) (hB : symRadSqB q.1 ≤ 1 / 128) :
    ∃ h : StandardHandle,
      symCapArgB ε η swarmW09CSymEtaM (q.1, w.1) = handleToEuc4 h ∧
      ‖(h.1 : Euc 2)‖ ^ 2 ≤ 1 / 2 := by
  let u : Euc 2 := WithLp.toLp 2 ![8 * (q.1 0 - symAxisB (q.1 2)), 8 * q.1 1]
  let v : Euc 2 := WithLp.toLp 2 ![(η / swarmW09CSymEtaM) * (swarmClamp2D w.1) 0,
    symSignSmooth (q.1 2) * ((ε + η * (swarmClamp2D w.1) 1) / swarmW09CSymEtaM)]
  have hu_sq : ‖u‖ ^ 2 = 64 * symRadSqB q.1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [u, symRadSqB, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hu_half : ‖u‖ ^ 2 ≤ 1 / 2 := by linarith
  have hu_le : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
  have hw_le2 : ‖swarmClamp2D w.1‖ ≤ 2 := (swarmClamp2D_norm_lt_two w.1).le
  have hw0 : |(swarmClamp2D w.1) 0| ≤ 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmClamp2D w.1) (0 : Fin 2)).trans hw_le2
  have hw1 : |(swarmClamp2D w.1) 1| ≤ 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmClamp2D w.1) (1 : Fin 2)).trans hw_le2
  have hηM : (0 : ℝ) < swarmW09CSymEtaM := by unfold swarmW09CSymEtaM; norm_num
  have ha0 : |(η / swarmW09CSymEtaM) * (swarmClamp2D w.1) 0| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (div_pos hη0 hηM)]
    have hdiv : η / swarmW09CSymEtaM * 2 ≤ 1 / 4 := by rw [div_mul_eq_mul_div, div_le_iff₀ hηM]; linarith
    nlinarith [div_nonneg hη0.le hηM.le]
  have ha1 : |symSignSmooth (q.1 2) * ((ε + η * (swarmClamp2D w.1) 1) / swarmW09CSymEtaM)| ≤ 3 / 4 := by
    rw [abs_mul, abs_div, abs_of_pos hηM]
    have hnum : |ε + η * (swarmClamp2D w.1) 1| ≤ 3 / 4 * swarmW09CSymEtaM :=
      (abs_add_le _ _).trans (by
        rw [abs_of_pos hε0, abs_mul, abs_of_pos hη0]; nlinarith)
    have hdiv : |ε + η * (swarmClamp2D w.1) 1| / swarmW09CSymEtaM ≤ 3 / 4 := (div_le_iff₀ hηM).mpr hnum
    have hs := symSignSmooth_abs_le_one (q.1 2)
    nlinarith [abs_nonneg (symSignSmooth (q.1 2)), div_nonneg (abs_nonneg (ε + η * (swarmClamp2D w.1) 1)) hηM.le]
  have hv_le : ‖v‖ ≤ 1 := by
    have hsq : ‖v‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [v, Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [abs_nonneg ((η / swarmW09CSymEtaM) * (swarmClamp2D w.1) 0),
        abs_nonneg (symSignSmooth (q.1 2) * ((ε + η * (swarmClamp2D w.1) 1) / swarmW09CSymEtaM))]
    nlinarith [norm_nonneg v]
  exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩), rfl, hu_half⟩

set_option maxHeartbeats 1600000 in
/-- **Auxiliary Symmetric Contraction Sphere Family Builder (`swarmW09C_build_auxSymSpheres`)**:
Given ANY `T : SwarmW09CUnifiedFourTubing QNF` and ANY `ε : S.κ → ℝ` with `∀ k, 0 < ε k ∧ ε k ≤ 1 / 64`,
unconditionally produces `SwarmW09CAuxSymSphereFamily QNF T ε` with all clearances and unique
transverse Whitney hits `(x_sym k, symHitPole)`! -/
theorem swarmW09C_build_auxSymSpheres
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A)
    (T : SwarmW09CUnifiedFourTubing QNF)
    (ε : QNF.B.S3.S.κ → ℝ) (hε0 : ∀ k, 0 < ε k) (hε1 : ∀ k, ε k ≤ 1 / 64) :
    Nonempty (SwarmW09CAuxSymSphereFamily QNF T ε) := by
  classical
  let B := QNF.B
  let S := B.S3.S
  let pkg := B.S3.pkg
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  have hηM_pos : (0 : ℝ) < swarmW09CSymEtaM := by unfold swarmW09CSymEtaM; norm_num
  have hSph_ex : ∀ k : S.κ, Nonempty
      (SwarmW13SymContractionSphere (swarmW09CSymChart35 (pkg.CC.chart k).chart)
        (T.M_tubed (k, 2)) (T.M_tubed (k, 3)) (ε k) swarmW09CSymEtaM) := fun k =>
    swarmW13_build_symContractionSphere (swarmW09CSymChart35 (pkg.CC.chart k).chart)
      (swarmW09CSymChart35_scale_four (pkg.CC.chart k).scale_four)
      (T.M_tubed (k, 2)) (T.M_tubed (k, 3)) (T.bij (k, 2)) (T.bij (k, 3))
      (hε0 k) ((hε1 k).trans (by norm_num)) hηM_pos (by unfold swarmW09CSymEtaM; linarith [hε1 k])
      (fun p hp => T.outer_eq_316 (k, 2) p (by linarith))
      (fun p hp => T.outer_eq_316 (k, 3) p (by linarith))
  let sph := fun k => Classical.choice (hSph_ex k)
  have hη_le128 : ∀ k, (sph k).η ≤ 1 / 128 := fun k =>
    (sph k).η_le.trans ((min_le_left _ _).trans (by linarith [hε1 k]))
  have hHit_ex := fun k => swarmW09C_sym35_hitPole_unique_whitney QNF k
  choose x_sym hx_pos hx_lt hx_hit hx_uniq hx_neq hx_tr_refl using hHit_ex
  have hHit_eq : ∀ k, (S.whitney k).core (x_sym k) = (sph k).sphere.core symHitPole := fun k =>
    (hx_hit k).trans (sph k).hit_eq.symm
  -- Helper: reparametrize `hx_tr_refl k` to `sphereLocalCoreMap4D (sph k).sphere symHitPole` via chain rule!
  have hTr_loc : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k))
      (sphereLocalCoreMap4D (sph k).sphere symHitPole) (x_sym k).1 (sphereLocalCoord4D symHitPole) := by
    intro k hEq_tr
    let C_sym := swarmW09CSymChart35 (pkg.CC.chart k).chart
    let γ_refl : Euc 2 → M := fun v =>
      C_sym.scaledEmbed (symCore (ε k) (sphereReflectTo symHitPole (sphereS2HemispherePlus v)))
    let g_loc : Euc 2 → M := sphereLocalCoreMap4D (sph k).sphere symHitPole
    let ψ : Euc 2 → Euc 2 := fun v =>
      let q := sphereReflectTo symHitPole (sphereS2HemispherePlus v)
      WithLp.toLp 2 ![q 0 / (1 + q 2), q 1 / (1 + q 2)]
    have hq_val : ∀ v : Euc 2, sphereReflectTo symHitPole (sphereS2HemispherePlus v) =
        WithLp.toLp 2 ![(1 - v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2),
          2 * v 1 / (1 + v 0 ^ 2 + v 1 ^ 2),
          2 * v 0 / (1 + v 0 ^ 2 + v 1 ^ 2)] := fun v => by
      have hne : symHitPole.1 ≠ northPoleS2.1 := fun he => by
        have := congrArg (fun u : Euc 3 => u 0) he; simp [symHitPole, northPoleS2] at this
      have hinner : ∀ a b : Euc 3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp; ring
      have hw_sq : ‖symHitPole.1 - northPoleS2.1‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [PiLp.sub_apply, symHitPole, northPoleS2]; norm_num
      unfold sphereReflectTo; simp only [hne, ↓reduceIte, hw_sq]
      ext i; fin_cases i <;> simp [hinner, symHitPole, northPoleS2, sphereS2HemispherePlus, stereoDenom]
    have hψ0 : ψ 0 = sphereLocalCoord4D symHitPole := by
      dsimp only [ψ]; rw [hq_val]; ext i; fin_cases i <;> simp [sphereLocalCoord4D, symHitPole]
    have hψ_cd : ContDiffAt ℝ ∞ ψ 0 := by
      have hden_ne : (1 : ℝ) + (sphereReflectTo symHitPole (sphereS2HemispherePlus 0)) 2 ≠ 0 := by
        rw [hq_val]; norm_num
      have hq_cd : ContDiffAt ℝ ∞ (fun v : Euc 2 => sphereReflectTo symHitPole (sphereS2HemispherePlus v)) 0 := by
        have : (fun v : Euc 2 => sphereReflectTo symHitPole (sphereS2HemispherePlus v)) =
            fun v => WithLp.toLp 2 (fun i : Fin 3 =>
              ![fun v : Euc 2 => (1 - v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2),
                fun v : Euc 2 => 2 * v 1 / (1 + v 0 ^ 2 + v 1 ^ 2),
                fun v : Euc 2 => 2 * v 0 / (1 + v 0 ^ 2 + v 1 ^ 2)] i v) := by
          funext v; rw [hq_val]; ext i; fin_cases i <;> rfl
        rw [this]
        have hc0 : ContDiff ℝ ∞ (fun v : Euc 2 => v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        have hc1 : ContDiff ℝ ∞ (fun v : Euc 2 => v 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        have hsd : ContDiff ℝ ∞ (fun v : Euc 2 => 1 + v 0 ^ 2 + v 1 ^ 2) :=
          (contDiff_const.add (hc0.pow 2)).add (hc1.pow 2)
        have hsd_ne : ∀ v : Euc 2, 1 + v 0 ^ 2 + v 1 ^ 2 ≠ 0 := fun v => by
          nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
          fin_cases i
          · exact ((contDiff_const.sub (hc0.pow 2)).sub (hc1.pow 2)).div hsd hsd_ne
          · exact (contDiff_const.mul hc1).div hsd hsd_ne
          · exact (contDiff_const.mul hc0).div hsd hsd_ne)).contDiffAt
      have heq : ψ = fun v => WithLp.toLp 2 (fun i : Fin 2 =>
          ![fun v : Euc 2 => (sphereReflectTo symHitPole (sphereS2HemispherePlus v)) 0 /
              (1 + (sphereReflectTo symHitPole (sphereS2HemispherePlus v)) 2),
            fun v : Euc 2 => (sphereReflectTo symHitPole (sphereS2HemispherePlus v)) 1 /
              (1 + (sphereReflectTo symHitPole (sphereS2HemispherePlus v)) 2)] i v) := by
        funext v; ext i; fin_cases i <;> rfl
      rw [heq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp 0 (contDiffAt_pi.mpr fun i => ?_)
      have hq2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp 0 hq_cd
      fin_cases i
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp 0 hq_cd).div
          (contDiffAt_const.add hq2) hden_ne
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp 0 hq_cd).div
          (contDiffAt_const.add hq2) hden_ne
    have hcomp_ev : γ_refl =ᶠ[𝓝 (0 : Euc 2)] g_loc ∘ ψ := by
      have hq_cont : ContinuousAt (fun v : Euc 2 => sphereReflectTo symHitPole (sphereS2HemispherePlus v)) 0 := by
        have : (fun v : Euc 2 => sphereReflectTo symHitPole (sphereS2HemispherePlus v)) =
            fun v => WithLp.toLp 2 (fun i : Fin 3 =>
              ![fun v : Euc 2 => (1 - v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2),
                fun v : Euc 2 => 2 * v 1 / (1 + v 0 ^ 2 + v 1 ^ 2),
                fun v : Euc 2 => 2 * v 0 / (1 + v 0 ^ 2 + v 1 ^ 2)] i v) := by
          funext v; rw [hq_val]; ext i; fin_cases i <;> rfl
        rw [this]; refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.continuousAt.comp (continuousAt_pi.mpr fun i => ?_)
        have hc0 : Continuous (fun v : Euc 2 => v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        have hc1 : Continuous (fun v : Euc 2 => v 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
        have hsd : Continuous (fun v : Euc 2 => 1 + v 0 ^ 2 + v 1 ^ 2) := (continuous_const.add (hc0.pow 2)).add (hc1.pow 2)
        have hsd0 : (1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2 ≠ 0 := by norm_num
        fin_cases i
        · exact ((continuous_const.sub (hc0.pow 2)).sub (hc1.pow 2)).continuousAt.div hsd.continuousAt hsd0
        · exact (continuous_const.mul hc1).continuousAt.div hsd.continuousAt hsd0
        · exact (continuous_const.mul hc0).continuousAt.div hsd.continuousAt hsd0
      have hopen : IsOpen {q : Euc 3 | 0 < 1 + q 2 ∧ 1 / 128 < symRadSqB q ∧ 1 / 128 < symRadSqA q} :=
        (isOpen_lt continuous_const (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).inter
          ((isOpen_lt continuous_const contDiff_symRadSqB.continuous).inter
            (isOpen_lt continuous_const contDiff_symRadSqA.continuous))
      have h0_mem : sphereReflectTo symHitPole (sphereS2HemispherePlus 0) ∈
          {q : Euc 3 | 0 < 1 + q 2 ∧ 1 / 128 < symRadSqB q ∧ 1 / 128 < symRadSqA q} := by
        have h0eq : sphereReflectTo symHitPole (sphereS2HemispherePlus 0) = symHitPole.1 := by
          rw [hq_val]; ext i; fin_cases i <;> simp [symHitPole]
        rw [h0eq]
        refine ⟨by simp [symHitPole], ?_, ?_⟩
        · simp [symRadSqB, symHitPole, symAxisB, symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)]; norm_num
        · simp [symRadSqA, symHitPole, symAxisA, symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)]; norm_num
      filter_upwards [hq_cont.preimage_mem_nhds (hopen.mem_nhds h0_mem)] with v ⟨hpos, hB_gt, hA_gt⟩
      set qv : SphereS2 := ⟨sphereReflectTo symHitPole (sphereS2HemispherePlus v),
        sphereReflectTo_mem_sphere symHitPole (sphereS2HemispherePlus_mem_sphere v)⟩
      have hrec_gen : ∀ (q : SphereS2), 0 < 1 + q.1 2 →
          sphereLocalParam4D symHitPole (WithLp.toLp 2 ![q.1 0 / (1 + q.1 2), q.1 1 / (1 + q.1 2)]) = q.1 := by
        intro q hqp
        have hsq := sphereS2_coord_sq_sum q
        have h0le : (0 : ℝ) ≤ symHitPole.1 2 := by simp [symHitPole]
        unfold sphereLocalParam4D; simp only [h0le, ↓reduceIte]
        have hsd : stereoDenom (WithLp.toLp 2 ![q.1 0 / (1 + q.1 2), q.1 1 / (1 + q.1 2)]) = 2 / (1 + q.1 2) := by
          unfold stereoDenom; simp; field_simp [hqp.ne']; nlinarith
        ext i; fin_cases i
        · simp [sphereS2HemispherePlus, hsd]; field_simp [hqp.ne']
        · simp [sphereS2HemispherePlus, hsd]; field_simp [hqp.ne']
        · simp [sphereS2HemispherePlus, hsd]; field_simp [hqp.ne']; nlinarith
      have hrec : sphereLocalParam4D symHitPole (ψ v) = qv.1 := hrec_gen qv hpos
      change C_sym.scaledEmbed (symCore (ε k) qv.1) = (sph k).sphere.extMap (sphereLocalParam4D symHitPole (ψ v), 0)
      rw [hrec, (sph k).sphere.extMap_eq qv ⟨0, mem_closedBall_self zero_le_one⟩,
        (sph k).model_agree qv ⟨0, mem_closedBall_self zero_le_one⟩ hB_gt hA_gt, symModel_zero]
    have hEq_refl : discCoreMap4D (S.whitney k) (x_sym k).1 = γ_refl 0 := by
      rw [hcomp_ev.self_of_nhds, Function.comp_apply, hψ0]; exact hEq_tr
    have htr0 := hx_tr_refl k (ε k) hEq_refl
    have hg_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D (S.whitney k) (x_sym k).1) ∘ g_loc)
        (sphereLocalCoord4D symHitPole) := by
      have hsm_g : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g_loc (sphereLocalCoord4D symHitPole) :=
        (sph k).sphere.contMDiff_extMap.contMDiffAt.comp _
          ((contDiff_sphereLocalParam4D_local symHitPole).prodMk contDiff_const).contMDiff.contMDiffAt
      have hsrc : g_loc (sphereLocalCoord4D symHitPole) ∈ (chartAt Euc4 (discCoreMap4D (S.whitney k) (x_sym k).1)).source := by
        dsimp only [g_loc]; rw [← hEq_tr]; exact mem_chart_source Euc4 _
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := discCoreMap4D (S.whitney k) (x_sym k).1)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds hsrc)).comp _ hsm_g)).differentiableAt (by simp)
    have hle : LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D (S.whitney k) (x_sym k).1) ∘ γ_refl) 0).toLinearMap ≤
        LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D (S.whitney k) (x_sym k).1) ∘ g_loc)
          (sphereLocalCoord4D symHitPole)).toLinearMap := by
      rw [(hcomp_ev.fun_comp (chartAt Euc4 (discCoreMap4D (S.whitney k) (x_sym k).1))).fderiv_eq]
      change LinearMap.range (fderiv ℝ ((chartAt Euc4 _ ∘ g_loc) ∘ ψ) 0).toLinearMap ≤ _
      rw [fderiv_comp 0 (hψ0.symm ▸ hg_diff) (hψ_cd.differentiableAt (by simp)), hψ0]
      rintro _ ⟨v, rfl⟩; exact ⟨fderiv ℝ ψ 0 v, rfl⟩
    exact eq_top_iff.mpr (htr0.symm.le.trans (sup_le_sup_left hle _))
  -- Helper: universal `symModel` clearances
  have hMod_in_box : ∀ k (q : SphereS2) (w : ClosedD2),
      1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
      symModel (ε k) (sph k).η (q.1, w.1) ∈ swarmW09CSymCoreUnivBox := fun k q w hB hA =>
    swarmW09C_symModel_mem_symCoreUnivBox (hε0 k) (hε1 k) (sph k).η_pos.le (hη_le128 k) q
      hB.le hA.le (mem_closedBall_zero_iff.mp w.2)
  have hMod_not_th : ∀ k (q : SphereS2) (w : ClosedD2),
      close2CornerEmbedUnit true ((B.setup.itemC (B.eκ k)).ε_c • (swarmW09CSymScale35 • symModel (ε k) (sph k).η (q.1, w.1))) ∉
        Metric.thickening ((B.setup.itemR (B.eκ k)).r_e) parabLensBdry4D := fun k q w =>
    swarmW09C_sym35_symModel_not_mem_thickening (hε0 k) ((hε1 k).trans (by norm_num))
      (sph k).η_pos.le ((hη_le128 k).trans (by norm_num))
      (B.setup.itemC (B.eκ k)).hε_c_pos (B.setup.itemC (B.eκ k)).hε_c_le
      (swarmW09C_itemR_re_lt_div30 B.setup (B.eκ k)) q (mem_closedBall_zero_iff.mp w.2)
  have hMod_ball2 : ∀ k (q : SphereS2) (w : ClosedD2),
      1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
      symModel (ε k) (sph k).η (q.1, w.1) ∈ Metric.ball (0 : Euc4) 2 := fun k q w hB hA =>
    swarmW09C_symCoreUnivBox_subset_ball2 (hMod_in_box k q w hB hA)
  have hSph_col_clear : ∀ k l, Disjoint (Set.range (sph k).sphere.framing) (Set.range (S.outerCollar l).collarMap) := by
    intro k l; rw [Set.disjoint_left]; rintro m ⟨⟨q, w⟩, rfl⟩ hcol
    by_cases hB : symRadSqB q.1 ≤ 1 / 128
    · obtain ⟨h, hEq, _⟩ := p6a3_symCapArgB_handle_half (hε0 k) (sph k).η_pos (sph k).η_leM (sph k).ε_bound q w hB
      have hm : (sph k).sphere.framing (q, w) ∈ Set.range (T.M_tubed (k, 3)).framing := by
        rw [(sph k).capB_agree q w (hB.trans (by norm_num)), hEq, (T.M_tubed (k, 3)).extMap_eq h]; exact ⟨h, rfl⟩
      exact Set.disjoint_left.mp (T.collar_clear (k, 3) l) hm hcol
    · push Not at hB
      by_cases hA : symRadSqA q.1 ≤ 1 / 128
      · obtain ⟨h, hEq, _⟩ := p6a3_symCapArgA_handle_half (hε0 k) (sph k).η_pos (sph k).η_leM (sph k).ε_bound q w hA
        have hm : (sph k).sphere.framing (q, w) ∈ Set.range (T.M_tubed (k, 2)).framing := by
          rw [(sph k).capA_agree q w (hA.trans (by norm_num)), hEq, (T.M_tubed (k, 2)).extMap_eq h]; exact ⟨h, rfl⟩
        exact Set.disjoint_left.mp (T.collar_clear (k, 2) l) hm hcol
      · push Not at hA
        rw [(sph k).model_agree q w hB hA, swarmW09CSymChart35_scaledEmbed_eq] at hcol
        exact Set.disjoint_left.mp (QNF.hCol_all_disj_of_not_thick k l
            {swarmW09CSymScale35 • symModel (ε k) (sph k).η (q.1, w.1)}
            (Set.singleton_subset_iff.mpr (swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (hMod_ball2 k q w hB hA))))
            (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact hMod_not_th k q w))
          ⟨_, Set.mem_singleton _, rfl⟩ hcol
  have hSph_wband_clear : ∀ k l, Disjoint (Set.range (sph k).sphere.framing)
      ((S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    intro k l; rw [Set.disjoint_left]; rintro m ⟨⟨q, w⟩, rfl⟩ hwb
    by_cases hB : symRadSqB q.1 ≤ 1 / 128
    · obtain ⟨h, hEq, _⟩ := p6a3_symCapArgB_handle_half (hε0 k) (sph k).η_pos (sph k).η_leM (sph k).ε_bound q w hB
      have hm : (sph k).sphere.framing (q, w) ∈ Set.range (T.M_tubed (k, 3)).framing := by
        rw [(sph k).capB_agree q w (hB.trans (by norm_num)), hEq, (T.M_tubed (k, 3)).extMap_eq h]; exact ⟨h, rfl⟩
      exact Set.disjoint_left.mp (T.symMer_disj_whitney_band k l true) hm hwb
    · push Not at hB
      by_cases hA : symRadSqA q.1 ≤ 1 / 128
      · obtain ⟨h, hEq, _⟩ := p6a3_symCapArgA_handle_half (hε0 k) (sph k).η_pos (sph k).η_leM (sph k).ε_bound q w hA
        have hm : (sph k).sphere.framing (q, w) ∈ Set.range (T.M_tubed (k, 2)).framing := by
          rw [(sph k).capA_agree q w (hA.trans (by norm_num)), hEq, (T.M_tubed (k, 2)).extMap_eq h]; exact ⟨h, rfl⟩
        exact Set.disjoint_left.mp (T.symMer_disj_whitney_band k l false) hm hwb
      · push Not at hA
        rw [(sph k).model_agree q w hB hA, swarmW09CSymChart35_scaledEmbed_eq] at hwb
        exact Set.disjoint_left.mp (QNF.hBand_all_disj_of_not_thick k l
            {swarmW09CSymScale35 • symModel (ε k) (sph k).η (q.1, w.1)}
            (Set.singleton_subset_iff.mpr (swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (hMod_ball2 k q w hB hA))))
            (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact hMod_not_th k q w))
          ⟨_, Set.mem_singleton _, rfl⟩ hwb
  have hSph_bodyObs : ∀ k, Disjoint (Set.range (sph k).sphere.framing) pkg.bodyObstacle_v4 := by
    intro k; rw [Set.disjoint_left]; rintro m ⟨⟨q, w⟩, rfl⟩ hobs
    rcases hobs with (hSt | hCol) | hBP
    · by_cases hB : symRadSqB q.1 ≤ 1 / 128
      · obtain ⟨h, hEq, _⟩ := p6a3_symCapArgB_handle_half (hε0 k) (sph k).η_pos (sph k).η_leM (sph k).ε_bound q w hB
        exact Set.disjoint_left.mp (T.clear_obs (k, 3))
          (by rw [(sph k).capB_agree q w (hB.trans (by norm_num)), hEq, (T.M_tubed (k, 3)).extMap_eq h]; exact ⟨h, rfl⟩) hSt
      · push Not at hB
        by_cases hA : symRadSqA q.1 ≤ 1 / 128
        · obtain ⟨h, hEq, _⟩ := p6a3_symCapArgA_handle_half (hε0 k) (sph k).η_pos (sph k).η_leM (sph k).ε_bound q w hA
          exact Set.disjoint_left.mp (T.clear_obs (k, 2))
            (by rw [(sph k).capA_agree q w (hA.trans (by norm_num)), hEq, (T.M_tubed (k, 2)).extMap_eq h]; exact ⟨h, rfl⟩) hSt
        · push Not at hA
          rw [(sph k).model_agree q w hB hA, swarmW09CSymChart35_scaledEmbed_eq] at hSt
          have hpl := pkg.CC.clean k _
            (swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (hMod_ball2 k q w hB hA))) hSt
          have hpl0 : symModel (ε k) (sph k).η (q.1, w.1) ∈ DiffTop.PlaneA ∪ DiffTop.PlaneB := by
            rcases hpl with ⟨h2, h3⟩ | ⟨h0, h1⟩
            · simp only [PiLp.smul_apply, smul_eq_mul, swarmW09CSymScale35] at h2 h3
              exact Or.inl ⟨by linarith, by linarith⟩
            · simp only [PiLp.smul_apply, smul_eq_mul, swarmW09CSymScale35] at h0 h1
              exact Or.inr ⟨by linarith, by linarith⟩
          exact Set.disjoint_left.mp swarmW09C_symCoreUnivBox_disj_planes (hMod_in_box k q w hB hA) hpl0
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hCol
      exact Set.disjoint_left.mp (hSph_col_clear k l) ⟨(q, w), rfl⟩ (Set.image_subset_range _ _ hl)
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hBP
      rcases (sph k).framing_subset ⟨(q, w), rfl⟩ with (hA | hB) | hBall
      · exact Set.disjoint_left.mp (T.symMer_disj_body_puncture k l false) hA hl
      · exact Set.disjoint_left.mp (T.symMer_disj_body_puncture k l true) hB hl
      · exact Set.disjoint_left.mp (swarmW09C_sym35_ball2_disj_body_puncture B k l) hBall hl
  have hMod_disj_rawMer : ∀ k l (b : Bool) (q : SphereS2) (w : ClosedD2),
      1 / 128 < symRadSqB q.1 → 1 / 128 < symRadSqA q.1 →
      (sph k).sphere.framing (q, w) ∉ Set.range (pkg.rawMeridianFraming l b) := by
    intro k l b q w hB hA hrm
    rw [(sph k).model_agree q w hB hA, swarmW09CSymChart35_scaledEmbed_eq] at hrm
    by_cases hkl : k = l
    · subst hkl
      obtain ⟨p, hp⟩ := hrm
      have hL : ∀ (L : SwarmLiftedCliffordModel (pkg.CC.chart k).chart (swarmW05_K_subset_obstacle S)),
          L = pkg.CC.cliffordModel k →
          (if b then L.meridianB.framing p else L.meridianA.framing p) =
            (pkg.CC.chart k).chart.scaledEmbed
              (if b then swarmModelMeridianB.framing p else swarmModelMeridianA.framing p) := by
        rintro L rfl; cases b <;> rfl
      have hEq_m : (pkg.CC.chart k).chart.scaledEmbed
          (if b then swarmModelMeridianB.framing p else swarmModelMeridianA.framing p) =
          (pkg.CC.chart k).chart.scaledEmbed (swarmW09CSymScale35 • symModel (ε k) (sph k).η (q.1, w.1)) := by
        rw [← hL (pkg.lift k) (pkg.lift_eq_canonical k)]; cases b <;> exact hp
      have hp4 : (if b then swarmModelMeridianB.framing p else swarmModelMeridianA.framing p) ∈ Metric.closedBall (0 : Euc4) 4 := by
        cases b
        · exact h24 (swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩)
        · exact h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)
      have hz4 := swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (hMod_ball2 k q w hB hA))
      have hz_eq := (pkg.CC.chart k).chart.scaledEmbed_injOn (pkg.CC.chart k).scale_four.le hp4 hz4 hEq_m
      have hd := swarmW09C_sym35_symModel_disj_rawMeridians (hε0 k) ((hε1 k).trans (by norm_num))
        (sph k).η_pos.le ((hη_le128 k).trans (by norm_num)) q (mem_closedBall_zero_iff.mp w.2)
      cases b
      · exact hd.1 ⟨p, hz_eq⟩
      · exact hd.2 ⟨p, hz_eq⟩
    · exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hkl)
        ((pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (pkg.CC.chart k).scale_four.le
          ⟨_, swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (hMod_ball2 k q w hB hA)), rfl⟩)
        (pkg.rawMeridianFraming_subset_imgBall l b hrm)
  exact ⟨{
    sph := sph
    x_sym := x_sym
    x_sym_pos := hx_pos
    x_sym_lt := hx_lt
    x_sym_hit := hHit_eq
    x_sym_uniq_pt := fun k y hy => hx_uniq k y (hy.trans (sph k).hit_eq)
    x_sym_ne_q := fun k l => by rw [(sph k).hit_eq]; exact hx_neq k l
    x_sym_transverse := hTr_loc
    framing_sub_env := fun k => by
      refine (sph k).framing_subset.trans ?_
      rintro m ((hA | hB) | ⟨z, hz, rfl⟩)
      · exact T.tubed_sub_env (k, 2) hA
      · exact T.tubed_sub_env (k, 3) hB
      · rw [swarmW09CSymChart35_scaledEmbed_eq]
        exact T.chart_sub_env k ((pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (pkg.CC.chart k).scale_four.le
          ⟨_, swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall hz), rfl⟩)
    framing_disj_bodyObs := hSph_bodyObs
    framing_disj_outerCollar := hSph_col_clear
    framing_disj_whitney_band := hSph_wband_clear
    framing_disj_outer_rawMer := fun k l b => by
      rw [Set.disjoint_left]; rintro m ⟨⟨q, w⟩, rfl⟩ hrm
      by_cases hB : symRadSqB q.1 ≤ 1 / 128
      · obtain ⟨h, hEq, _⟩ := p6a3_symCapArgB_handle_half (hε0 k) (sph k).η_pos (sph k).η_leM (sph k).ε_bound q w hB
        exact Set.disjoint_left.mp (T.symMer_disj_outer_rawMer k l true b)
          (by rw [(sph k).capB_agree q w (hB.trans (by norm_num)), hEq, (T.M_tubed (k, 3)).extMap_eq h]; exact ⟨h, rfl⟩) hrm
      · push Not at hB
        by_cases hA : symRadSqA q.1 ≤ 1 / 128
        · obtain ⟨h, hEq, _⟩ := p6a3_symCapArgA_handle_half (hε0 k) (sph k).η_pos (sph k).η_leM (sph k).ε_bound q w hA
          exact Set.disjoint_left.mp (T.symMer_disj_outer_rawMer k l false b)
            (by rw [(sph k).capA_agree q w (hA.trans (by norm_num)), hEq, (T.M_tubed (k, 2)).extMap_eq h]; exact ⟨h, rfl⟩) hrm
        · push Not at hA
          exact hMod_disj_rawMer k l b q w hB hA (Set.image_subset_range _ _ hrm)
    model_disj_mer := fun k l b q w hB hA hm => by
      rcases T.rng_sub (l, if b then 1 else 0) hm with (h | h) | h
      · exact hMod_disj_rawMer k l b q w hB hA (by cases b <;> exact h)
      · exact Set.disjoint_left.mp (T.imgBall_symCore_clear (l, if b then 1 else 0) k) h
          ⟨_, hMod_in_box k q w hB hA, ((sph k).model_agree q w hB hA).symm⟩
      · rw [(sph k).model_agree q w hB hA, swarmW09CSymChart35_scaledEmbed_eq] at h
        exact Set.disjoint_left.mp (T.g_clear_disj_charts (l, if b then 1 else 0) k) h
          ⟨_, swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (hMod_ball2 k q w hB hA)), rfl⟩
    model_disj_other_sym := fun k l hne q w hB hA hm => by
      have hbox_m : (sph k).sphere.framing (q, w) ∈
          (swarmW09CSymChart35 (pkg.CC.chart k).chart).scaledEmbed '' swarmW09CSymCoreUnivBox :=
        ⟨_, hMod_in_box k q w hB hA, ((sph k).model_agree q w hB hA).symm⟩
      have h4_m : (sph k).sphere.framing (q, w) ∈
          (pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
        rw [(sph k).model_agree q w hB hA, swarmW09CSymChart35_scaledEmbed_eq]
        exact ⟨_, swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (hMod_ball2 k q w hB hA)), rfl⟩
      have himg_k : (sph k).sphere.framing (q, w) ∈ (pkg.CC.chart k).chart.imgBall :=
        (pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (pkg.CC.chart k).scale_four.le h4_m
      rcases (sph l).framing_subset hm with (hA' | hB') | hBall'
      · rcases T.rng_sub (l, 2) hA' with (h | h) | h
        · exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hne) himg_k (p6a3_fourRaw_subset_imgBall QNF (l, 2) h)
        · exact Set.disjoint_left.mp (T.imgBall_symCore_clear (l, 2) k) h hbox_m
        · exact Set.disjoint_left.mp (T.g_clear_disj_charts (l, 2) k) h h4_m
      · rcases T.rng_sub (l, 3) hB' with (h | h) | h
        · exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hne) himg_k (p6a3_fourRaw_subset_imgBall QNF (l, 3) h)
        · exact Set.disjoint_left.mp (T.imgBall_symCore_clear (l, 3) k) h hbox_m
        · exact Set.disjoint_left.mp (T.g_clear_disj_charts (l, 3) k) h h4_m
      · obtain ⟨z', hz', hz'eq⟩ := hBall'
        rw [swarmW09CSymChart35_scaledEmbed_eq] at hz'eq
        exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hne) himg_k
          ((pkg.CC.chart l).chart.scaledEmbed_subset_imgBall (pkg.CC.chart l).scale_four.le
            ⟨_, swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall hz'), hz'eq⟩)
    model_disj_own_caps := fun k q q' w w' hB hA hcap hEq => by
      let C_sym := swarmW09CSymChart35 (pkg.CC.chart k).chart
      have hR' := swarmW09CSymChart35_scale_four (pkg.CC.chart k).scale_four
      have hbox_m : (sph k).sphere.framing (q, w) ∈ C_sym.scaledEmbed '' swarmW09CSymCoreUnivBox :=
        ⟨_, hMod_in_box k q w hB hA, ((sph k).model_agree q w hB hA).symm⟩
      have h4_m : (sph k).sphere.framing (q, w) ∈
          (pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
        rw [(sph k).model_agree q w hB hA, swarmW09CSymChart35_scaledEmbed_eq]
        exact ⟨_, swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (hMod_ball2 k q w hB hA)), rfl⟩
      rcases hcap with hB' | hA'
      · obtain ⟨h, hEqH, hnorm_sq⟩ := p6a3_symCapArgB_handle_half (hε0 k) (sph k).η_pos (sph k).η_leM (sph k).ε_bound q' w' hB'
        rw [(sph k).capB_agree q' w' (hB'.trans (by norm_num)), hEqH, (T.M_tubed (k, 3)).extMap_eq h] at hEq
        by_cases h316 : (3 / 16 : ℝ) ≤ ‖(h.1 : Euc 2)‖
        · rw [T.outer_eq_316 (k, 3) h h316, (sph k).model_agree q w hB hA] at hEq
          have hz_eq := C_sym.scaledEmbed_injOn hR'.le (h24 (hMod_ball2 k q w hB hA))
            (h24 (swarmW09C_symFlatMerB_mem_ball2 h)) hEq
          exact swarmW09C_symModel_disj_symFlatMerB_half (hε0 k) (hε1 k) (sph k).η_pos.le (hη_le128 k)
            q (mem_closedBall_zero_iff.mp w.2) hB h hnorm_sq hz_eq
        · rcases T.in_added (k, 3) h (lt_of_not_ge h316) with (⟨p, hp, hpeq⟩ | himg) | hgc
          · rw [← hpeq, (sph k).model_agree q w hB hA] at hEq
            have hz_eq := C_sym.scaledEmbed_injOn hR'.le (h24 (hMod_ball2 k q w hB hA))
              (h24 (swarmW09C_symFlatMerB_mem_ball2 p)) hEq
            have hp_sq : ‖(p.1 : Euc 2)‖ ^ 2 ≤ 1 / 2 := by
              have hp' : ‖(p.1 : Euc 2)‖ ≤ 3 / 8 := hp; nlinarith [norm_nonneg (p.1 : Euc 2)]
            exact swarmW09C_symModel_disj_symFlatMerB_half (hε0 k) (hε1 k) (sph k).η_pos.le (hη_le128 k)
              q (mem_closedBall_zero_iff.mp w.2) hB p hp_sq hz_eq
          · exact Set.disjoint_left.mp (T.imgBall_symCore_clear (k, 3) k) (hEq ▸ himg) hbox_m
          · exact Set.disjoint_left.mp (T.g_clear_disj_charts (k, 3) k) (hEq ▸ hgc) h4_m
      · obtain ⟨h, hEqH, hnorm_sq⟩ := p6a3_symCapArgA_handle_half (hε0 k) (sph k).η_pos (sph k).η_leM (sph k).ε_bound q' w' hA'
        rw [(sph k).capA_agree q' w' (hA'.trans (by norm_num)), hEqH, (T.M_tubed (k, 2)).extMap_eq h] at hEq
        by_cases h316 : (3 / 16 : ℝ) ≤ ‖(h.1 : Euc 2)‖
        · rw [T.outer_eq_316 (k, 2) h h316, (sph k).model_agree q w hB hA] at hEq
          have hz_eq := C_sym.scaledEmbed_injOn hR'.le (h24 (hMod_ball2 k q w hB hA))
            (h24 (swarmW09C_symFlatMerA_mem_ball2 h)) hEq
          exact swarmW09C_symModel_disj_symFlatMerA_half (hε0 k) (hε1 k) (sph k).η_pos.le (hη_le128 k)
            q (mem_closedBall_zero_iff.mp w.2) hA h hnorm_sq hz_eq
        · rcases T.in_added (k, 2) h (lt_of_not_ge h316) with (⟨p, hp, hpeq⟩ | himg) | hgc
          · rw [← hpeq, (sph k).model_agree q w hB hA] at hEq
            have hz_eq := C_sym.scaledEmbed_injOn hR'.le (h24 (hMod_ball2 k q w hB hA))
              (h24 (swarmW09C_symFlatMerA_mem_ball2 p)) hEq
            have hp_sq : ‖(p.1 : Euc 2)‖ ^ 2 ≤ 1 / 2 := by
              have hp' : ‖(p.1 : Euc 2)‖ ≤ 3 / 8 := hp; nlinarith [norm_nonneg (p.1 : Euc 2)]
            exact swarmW09C_symModel_disj_symFlatMerA_half (hε0 k) (hε1 k) (sph k).η_pos.le (hη_le128 k)
              q (mem_closedBall_zero_iff.mp w.2) hA p hp_sq hz_eq
          · exact Set.disjoint_left.mp (T.imgBall_symCore_clear (k, 2) k) (hEq ▸ himg) hbox_m
          · exact Set.disjoint_left.mp (T.g_clear_disj_charts (k, 2) k) (hEq ▸ hgc) h4_m
    model_whitney_hits := fun k l q x hB hA hEq => by
      change (sph k).sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _ at hEq
      rw [(sph k).model_agree q ⟨0, mem_closedBall_self zero_le_one⟩ hB hA, symModel_zero,
        swarmW09CSymChart35_scaledEmbed_eq] at hEq
      have hz4 : swarmW09CSymScale35 • symCore (ε k) q.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
        swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall
          (symCore_mem_ball2 (hε0 k) ((hε1 k).trans (by norm_num)) q))
      by_cases hkl : k = l
      · subst hkl
        have hQ := QNF.hQNF_own_sub k x _ hz4 hEq.symm
        have hQ0 : symCore (ε k) q.1 ∈ DiffTop.ModelWhitneyQuarter := by
          rcases hQ with ⟨h0, h1, h2, h3⟩
          simp only [PiLp.smul_apply, smul_eq_mul, swarmW09CSymScale35] at h0 h1 h2 h3
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        have hqp : q = symHitPole := (symCore_mem_whitneyQuarter_iff (hε0 k) q).mp hQ0
        subst hqp
        rw [symCore_at_hitPole, ← swarmW09CSymChart35_scaledEmbed_eq] at hEq
        exact ⟨rfl, rfl, hx_uniq k x hEq.symm⟩
      · exact False.elim (Set.disjoint_left.mp (QNF.hQNF_foreign k l hkl) ⟨_, hz4, rfl⟩ ⟨x, hEq.symm⟩)
    ribBox_sub_env := fun k => by
      rintro _ ⟨z, hz, rfl⟩
      rw [swarmW09CSymChart35_scaledEmbed_eq]
      exact T.chart_sub_env k ((pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (pkg.CC.chart k).scale_four.le
        ⟨_, swarmW09C_sym35_mem_closedBall4 (swarmW09C_symRibUnivBox_subset_closedBall2 hz), rfl⟩)
    ribBox_disj_bodyObs := fun k => by
      rw [Set.disjoint_left]; rintro _ ⟨z, ⟨hz2, hz⟩, rfl⟩ hobs
      have hz4 := swarmW09C_sym35_mem_closedBall4 (swarmW09C_symRibUnivBox_subset_closedBall2 hz)
      rcases hobs with (hSt | hCol) | hBP
      · rw [swarmW09CSymChart35_scaledEmbed_eq] at hSt
        have hpl := pkg.CC.clean k _ hz4 hSt
        have hpl0 : z ∈ DiffTop.PlaneA ∪ DiffTop.PlaneB := by
          rcases hpl with ⟨h2, h3⟩ | ⟨h0, h1⟩
          · simp only [PiLp.smul_apply, smul_eq_mul, swarmW09CSymScale35] at h2 h3
            exact Or.inl ⟨by linarith, by linarith⟩
          · simp only [PiLp.smul_apply, smul_eq_mul, swarmW09CSymScale35] at h0 h1
            exact Or.inr ⟨by linarith, by linarith⟩
        exact Set.disjoint_left.mp swarmW09C_symRibUnivBox_disj_planes hz hpl0
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hCol
        rw [swarmW09CSymChart35_scaledEmbed_eq] at hl
        exact Set.disjoint_left.mp (QNF.hCol_all_disj_of_not_thick k l {swarmW09CSymScale35 • z}
            (Set.singleton_subset_iff.mpr hz4)
            (fun z' hz' => by
              rw [Set.mem_singleton_iff.mp hz']
              exact swarmW09C_sym35_symRibUnivBox_not_mem_thickening
                (B.setup.itemC (B.eκ k)).hε_c_pos (B.setup.itemC (B.eκ k)).hε_c_le
                (swarmW09C_itemR_re_lt_div30 B.setup (B.eκ k)) hz2 hz))
          ⟨_, Set.mem_singleton _, rfl⟩ (Set.image_subset_range _ _ hl)
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hBP
        exact Set.disjoint_left.mp (swarmW09C_sym35_ball2_disj_body_puncture B k l) ⟨z, hz2, rfl⟩ hl
    ribBox_disj_whitney_band := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨z, ⟨hz2, hz⟩, rfl⟩ hwb
      rw [swarmW09CSymChart35_scaledEmbed_eq] at hwb
      exact Set.disjoint_left.mp (QNF.hBand_all_disj_of_not_thick k l {swarmW09CSymScale35 • z}
          (Set.singleton_subset_iff.mpr (swarmW09C_sym35_mem_closedBall4 (swarmW09C_symRibUnivBox_subset_closedBall2 hz)))
          (fun z' hz' => by
            rw [Set.mem_singleton_iff.mp hz']
            exact swarmW09C_sym35_symRibUnivBox_not_mem_thickening
              (B.setup.itemC (B.eκ k)).hε_c_pos (B.setup.itemC (B.eκ k)).hε_c_le
              (swarmW09C_itemR_re_lt_div30 B.setup (B.eκ k)) hz2 hz))
        ⟨_, Set.mem_singleton _, rfl⟩ hwb
  }⟩

end UnifiedFourTubing

#print axioms swarmW09C_symModel_disj_symFlatMerA_half
#print axioms swarmW09C_symModel_disj_symFlatMerB_half
#print axioms swarmW09C_exists_unifiedFourTubing
#print axioms swarmW09C_build_auxSymSpheres

end Poincare4DModern.Core
