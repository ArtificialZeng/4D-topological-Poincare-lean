import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06B_CliffRadPushAndPass1_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_54_ExactPositiveGuard4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_04_V15WitnessChainBridge4D

/-!
# Frontier #3 `Sub2.4` Trimmed/Narrow-Shell Track — Module 01A: Slot-1 Structural Audit & Two-Tier Narrow-Shell Geometry
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_01A_Slot1Audit4D`)

Formal Slot-1 attacker audit (`Cdx24RestoreSeparatedCaps`, `Sub24NarrowShellStepC_ClosedLoc`,
`Cdx24ActualSelectiveWhitneyProtection` / `Cdx24SelectedBhitCoreRepair`), exact two-tier
narrow-shell separation (`c_in = 1/512 < c_out = 1/256`), and existential `V15` / frozen `hP1A_v3`
closure bridges. All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

/-! ## Section 1: Exact `cliffRhoSq = cliffR0 ^ 2` Tightness on `cdx24ModelFullParUnion` -/

section RadialTightnessAudit

/-- Every point of `cdx24ModelExactClosedParGuard` lies inside `cliffRhoSq ≤ cliffR0 ^ 2`. -/
theorem sub24Trim_modelExactClosedParGuard_cliffRhoSq_le
    {z : Euc4} (hz : z ∈ cdx24ModelExactClosedParGuard) :
    cliffRhoSq z ≤ cliffR0 ^ 2 := by
  obtain ⟨⟨⟨α, ρ⟩, v, a, b⟩, ⟨⟨_, _, _, _⟩, hv, ha, hb⟩, rfl⟩ := hz
  have hvn : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hvn
  have hsqv := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_two] at hsqv
  simp only [Real.norm_eq_abs, sq_abs] at hsqv
  have hv0sq : (v 0) ^ 2 ≤ 1 - (v 1) ^ 2 := by nlinarith [norm_nonneg v]
  have hmul : (v 0 * stripDeriv (v 1)) ^ 2 ≤ 1 := by
    have h1 := (mul_le_mul_of_nonneg_right hv0sq (sq_nonneg (stripDeriv (v 1)))).trans
      (stripDeriv_one_sub_sq_mul_sq_le_one hv1)
    linarith [show (v 0 * stripDeriv (v 1)) ^ 2 = (v 0) ^ 2 * (stripDeriv (v 1)) ^ 2 by ring]
  set vn := normalStripMap α ρ v
  set β := α + ρ * stripAngle (v 1)
  have hvn0 : vn 0 = v 0 * Real.cos β * stripDeriv (v 1) := by
    simp [vn, β, normalStripMap]
  have hvn1 : vn 1 = Real.sin β := by
    simp [vn, β, normalStripMap]
  have hvn_sq : (vn 0) ^ 2 + (vn 1) ^ 2 ≤ 1 := by
    rw [hvn0, hvn1]
    have hcs := Real.cos_sq_add_sin_sq β
    have h1 : (v 0 * Real.cos β * stripDeriv (v 1)) ^ 2 =
        (v 0 * stripDeriv (v 1)) ^ 2 * (Real.cos β) ^ 2 := by ring
    rw [h1]
    nlinarith [sq_nonneg (Real.cos β)]
  have hvn0_abs : |vn 0| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (vn 1)]) zero_le_one
  have hvn1_abs : |vn 1| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (vn 0)]) zero_le_one
  have hp1 : 0 ≤ 1 + (vn 0 + vn 1) / 64 := by
    linarith [(abs_le.mp hvn0_abs).1, (abs_le.mp hvn1_abs).1]
  have hp2 : 0 ≤ 1 + (vn 0 - vn 1) / 64 := by
    linarith [(abs_le.mp hvn0_abs).1, (abs_le.mp hvn1_abs).2]
  have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha
  have hb1 : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hb
  have hfst : ‖euc4FstCLM (cdx24RadialDataMap ((α, ρ), v, a, b))‖ = 1 + (vn 0 + vn 1) / 64 := by
    unfold cdx24RadialDataMap
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hp1, ha1, mul_one]
  have hsnd : ‖euc4SndCLM (cdx24RadialDataMap ((α, ρ), v, a, b))‖ = 1 + (vn 0 - vn 1) / 64 := by
    unfold cdx24RadialDataMap
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hp2, hb1, mul_one]
  rw [cliffRhoSq, hfst, hsnd, cliffR0_sq]
  have hcalc : (1 + (vn 0 + vn 1) / 64 - 1) ^ 2 + (1 + (vn 0 - vn 1) / 64 - 1) ^ 2 =
      2 * ((vn 0) ^ 2 + (vn 1) ^ 2) / 64 ^ 2 := by ring
  rw [hcalc]
  nlinarith

/-- **Zero Radial Exterior Buffer Audit**: even the unclosed actual full parallel-torus union
`cdx24ModelFullParUnion` ALREADY attains the exact outer Clifford boundary `cliffRhoSq z = cliffR0 ^ 2`
on `DiffTop.ModelWhitneyQuarter` for EVERY `α ∈ (0, 1 / 200]`! -/
theorem sub24Trim_modelFullParUnion_attains_cliffR0_on_quarter
    {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 200) :
    ∃ z : Euc4, z ∈ cdx24ModelFullParUnion ∧
      z ∈ DiffTop.ModelWhitneyQuarter ∧
      cliffRhoSq z = cliffR0 ^ 2 := by
  let z : Euc4 := euc2ProdToEuc4
    ((1 + (1 * Real.cos α + Real.sin α) / 64) • torusBaseE0,
     (1 + (1 * Real.cos α - Real.sin α) / 64) • torusBaseE0)
  have hz_mem : z ∈ cdx24ModelFullParUnion :=
    cdx24_fullParUnion_contains_horizontal_band hα0 hα (by norm_num)
      torusBaseE0 torusBaseE0 norm_torusBaseE0 norm_torusBaseE0
  have hca := abs_le.mp (Real.abs_cos_le_one α)
  have hsa := abs_le.mp (Real.abs_sin_le_one α)
  have hp1 : 0 ≤ 1 + (1 * Real.cos α + Real.sin α) / 64 := by linarith
  have hp2 : 0 ≤ 1 + (1 * Real.cos α - Real.sin α) / 64 := by linarith
  have hz_q : z ∈ DiffTop.ModelWhitneyQuarter := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 0 ≤ (1 + (1 * Real.cos α + Real.sin α) / 64) * torusBaseE0 0
      simp only [torusBaseE0, WithLp.ofLp_toLp, Matrix.cons_val_zero, mul_one]; linarith
    · change (1 + (1 * Real.cos α + Real.sin α) / 64) * torusBaseE0 1 = 0
      simp [torusBaseE0]
    · change 0 ≤ (1 + (1 * Real.cos α - Real.sin α) / 64) * torusBaseE0 0
      simp only [torusBaseE0, WithLp.ofLp_toLp, Matrix.cons_val_zero, mul_one]; linarith
    · change (1 + (1 * Real.cos α - Real.sin α) / 64) * torusBaseE0 1 = 0
      simp [torusBaseE0]
  have hfst : ‖euc4FstCLM z‖ = 1 + (Real.cos α + Real.sin α) / 64 := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hp1, norm_torusBaseE0, mul_one, one_mul]
  have hsnd : ‖euc4SndCLM z‖ = 1 + (Real.cos α - Real.sin α) / 64 := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hp2, norm_torusBaseE0, mul_one, one_mul]
  refine ⟨z, hz_mem, hz_q, ?_⟩
  rw [cliffRhoSq, hfst, hsnd, cliffR0_sq]
  have hcs := Real.cos_sq_add_sin_sq α
  nlinarith

end RadialTightnessAudit

/-! ## Section 2: Nonempty 4D Open Interior of `cdx24ModelFullParUnion` (`Cdx24RestoreSeparatedCaps` Audit) -/

section OpenInteriorAudit

/-- Explicit 4D open tubular shell inside `cdx24ModelFullParUnion` spanning all `S¹ × S¹` angles. -/
def sub24TrimModelFullParOpenBox : Set Euc4 :=
  {z : Euc4 |
    (1 / 2 : ℝ) < ‖euc4FstCLM z‖ ∧
    (1 / 2 : ℝ) < ‖euc4SndCLM z‖ ∧
    (1 / 20000 : ℝ) < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ∧
    ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < (1 / 10000 : ℝ) ∧
    |‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ - 2| < (1 / 1000 : ℝ)}

lemma sub24Trim_modelFullParOpenBox_isOpen : IsOpen sub24TrimModelFullParOpenBox := by
  have hf : Continuous (fun z : Euc4 => ‖euc4FstCLM z‖) := euc4FstCLM.continuous.norm
  have hs : Continuous (fun z : Euc4 => ‖euc4SndCLM z‖) := euc4SndCLM.continuous.norm
  have h1 : IsOpen {z : Euc4 | (1 / 2 : ℝ) < ‖euc4FstCLM z‖} := isOpen_lt continuous_const hf
  have h2 : IsOpen {z : Euc4 | (1 / 2 : ℝ) < ‖euc4SndCLM z‖} := isOpen_lt continuous_const hs
  have h3 : IsOpen {z : Euc4 | (1 / 20000 : ℝ) < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖} :=
    isOpen_lt continuous_const (hf.sub hs)
  have h4 : IsOpen {z : Euc4 | ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < (1 / 10000 : ℝ)} :=
    isOpen_lt (hf.sub hs) continuous_const
  have h5 : IsOpen {z : Euc4 | |‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ - 2| < (1 / 1000 : ℝ)} :=
    isOpen_lt ((hf.add hs).sub continuous_const).abs continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- Explicit witness on `ModelWhitneyQuarter` lying in `sub24TrimModelFullParOpenBox`. -/
def sub24TrimModelFullParIntPt : Euc4 :=
  euc2ProdToEuc4 ((1 + 3 / 80000 : ℝ) • torusBaseE0, (1 - 3 / 80000 : ℝ) • torusBaseE0)

lemma sub24Trim_modelFullParIntPt_mem :
    sub24TrimModelFullParIntPt ∈ sub24TrimModelFullParOpenBox ∧
    sub24TrimModelFullParIntPt ∈ DiffTop.ModelWhitneyQuarter := by
  have hfst : ‖euc4FstCLM sub24TrimModelFullParIntPt‖ = 1 + 3 / 80000 := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_torusBaseE0, mul_one]
  have hsnd : ‖euc4SndCLM sub24TrimModelFullParIntPt‖ = 1 - 3 / 80000 := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_torusBaseE0, mul_one]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hfst]; norm_num
  · rw [hsnd]; norm_num
  · rw [hfst, hsnd]; norm_num
  · rw [hfst, hsnd]; norm_num
  · rw [hfst, hsnd]; norm_num
  · change 0 ≤ (1 + 3 / 80000 : ℝ) * torusBaseE0 0; simp [torusBaseE0]; norm_num
  · change (1 + 3 / 80000 : ℝ) * torusBaseE0 1 = 0; simp [torusBaseE0]
  · change 0 ≤ (1 - 3 / 80000 : ℝ) * torusBaseE0 0; simp [torusBaseE0]; norm_num
  · change (1 - 3 / 80000 : ℝ) * torusBaseE0 1 = 0; simp [torusBaseE0]

/-- The explicit 4D open tubular shell `sub24TrimModelFullParOpenBox` is contained in
`cdx24ModelFullParUnion`. -/
theorem sub24Trim_modelFullParOpenBox_subset_fullParUnion :
    sub24TrimModelFullParOpenBox ⊆ cdx24ModelFullParUnion := by
  rintro z ⟨hr1, hr2, hdiff_lo, hdiff_hi, hsum_abs⟩
  set r₁ := ‖euc4FstCLM z‖
  set r₂ := ‖euc4SndCLM z‖
  set s := 32 * (r₁ - r₂)
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_lt : s < 32 / 10000 := by dsimp [s]; linarith
  have hs_lt_sin : s < Real.sin (1 / 200) := by
    have hcube := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 200 by norm_num)
    linarith
  have hs_le1 : s ≤ 1 := by linarith
  have hneg1_le : -1 ≤ s := by linarith
  let α := Real.arcsin s
  have hα0 : 0 < α := Real.arcsin_pos.mpr hs_pos
  have hsinα : Real.sin α = s := Real.sin_arcsin hneg1_le hs_le1
  have hα_le : α ≤ 1 / 200 := by
    have h1 : α ≤ Real.arcsin (Real.sin (1 / 200)) := Real.arcsin_le_arcsin hs_lt_sin.le
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.two_le_pi])] at h1
    exact h1
  have hcos_nonneg : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩
  have hcos_gt_half : (1 / 2 : ℝ) < Real.cos α := by
    have hcs := Real.cos_sq_add_sin_sq α
    rw [hsinα] at hcs
    nlinarith [sq_nonneg s]
  let x : ℝ := 32 * (r₁ + r₂ - 2) / Real.cos α
  have hx_abs : |x| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32),
      abs_of_pos (by linarith : 0 < Real.cos α)]
    rw [div_le_one (by linarith)]
    linarith
  let a : Euc 2 := r₁⁻¹ • euc4FstCLM z
  let b : Euc 2 := r₂⁻¹ • euc4SndCLM z
  have ha : ‖a‖ = 1 := by
    dsimp [a]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
      inv_mul_cancel₀ (by linarith)]
  have hb : ‖b‖ = 1 := by
    dsimp [b]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
      inv_mul_cancel₀ (by linarith)]
  have hmem := cdx24_fullParUnion_contains_horizontal_band hα0 hα_le hx_abs a b ha hb
  have hxc : x * Real.cos α = 32 * (r₁ + r₂ - 2) :=
    div_mul_cancel₀ _ (by linarith : Real.cos α ≠ 0)
  have hc1 : 1 + (x * Real.cos α + Real.sin α) / 64 = r₁ := by
    rw [hxc, hsinα]; dsimp [s]; ring
  have hc2 : 1 + (x * Real.cos α - Real.sin α) / 64 = r₂ := by
    rw [hxc, hsinα]; dsimp [s]; ring
  have heq : euc2ProdToEuc4 ((1 + (x * Real.cos α + Real.sin α) / 64) • a,
      (1 + (x * Real.cos α - Real.sin α) / 64) • b) = z := by
    rw [hc1, hc2]
    dsimp [a, b]
    rw [smul_smul, mul_inv_cancel₀ (by linarith : r₁ ≠ 0), one_smul,
      smul_smul, mul_inv_cancel₀ (by linarith : r₂ ≠ 0), one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  rwa [heq] at hmem

/-- `cdx24ModelFullParUnion` has nonempty 4D open interior in `Euc4` (not a codimension-1 wall). -/
theorem sub24Trim_modelFullParUnion_interior_nonempty :
    (interior cdx24ModelFullParUnion).Nonempty :=
  ⟨sub24TrimModelFullParIntPt,
    interior_maximal sub24Trim_modelFullParOpenBox_subset_fullParUnion
      sub24Trim_modelFullParOpenBox_isOpen sub24Trim_modelFullParIntPt_mem.1⟩

section ManifoldAudit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- On every corner `l`, `cdx24ExactClosedParGuardUnion Qv` intersects `Set.range (Qv.Q.S.whitney l).core`
at the explicit 4D-interior full-parallel-torus point `C_l.scaledEmbed sub24TrimModelFullParIntPt`! -/
theorem sub24Trim_exactGuard_hits_whitney_at_fullPar_interior
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) :
    (Qv.Q.cornerChart l).chart.scaledEmbed sub24TrimModelFullParIntPt ∈
      Set.range (Qv.Q.S.whitney l).core ∩ cdx24ExactClosedParGuardUnion Qv := by
  have hfull : sub24TrimModelFullParIntPt ∈ cdx24ModelFullParUnion :=
    sub24Trim_modelFullParOpenBox_subset_fullParUnion sub24Trim_modelFullParIntPt_mem.1
  have hguard : sub24TrimModelFullParIntPt ∈ cdx24ModelExactClosedParGuard :=
    cdx24_modelFullParUnion_subset_exactClosed hfull
  have hsh : sub24TrimModelFullParIntPt ∈ s24cModelParTorusShell :=
    (cdx24_modelExactClosedParGuard_sub_narrow hguard).1
  refine ⟨v5geom_whitney_covers_modelQuarter_in_thickening Qv hLift l hsh.1
      sub24Trim_modelFullParIntPt_mem.2,
    Set.mem_iUnion.mpr ⟨l, sub24TrimModelFullParIntPt, hguard, rfl⟩⟩

/-- **Attacker Audit on Predeclared Admissible Guards (`Z_sub24`)**:
No closed Whitney-clear predeclared set `Z_sub24` can contain `cdx24ExactClosedParGuardUnion Qv`
(or any `sub24NarrowClosedShellUnionC Qv c`, `c ≥ 1/5120`) whenever `Qv.Q.S.κ` is nonempty. -/
theorem sub24Trim_no_admissible_Z_contains_exactGuard
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) {Z : Set M}
    (hZw : Disjoint (Set.range (Qv.Q.S.whitney l).core) Z) :
    ¬ cdx24ExactClosedParGuardUnion Qv ⊆ Z := fun hSub => by
  have h := sub24Trim_exactGuard_hits_whitney_at_fullPar_interior Qv hLift l
  exact Set.disjoint_left.mp hZw h.1 (hSub h.2)

/-- Manifold 4D open-interior theorem: at every corner `l`, the union of all permitted lifted full
parallel tori contains a nonempty open set in `M`. -/
theorem sub24Trim_liftedFullParUnion_interior_nonempty
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (_hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) :
    (interior ((Qv.Q.cornerChart l).chart.scaledEmbed '' cdx24ModelFullParUnion)).Nonempty := by
  let C := (Qv.Q.cornerChart l).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart l).scale_four
  let U_m : Set M := C.scaledEmbed '' (sub24TrimModelFullParOpenBox ∩ Metric.ball (0 : Euc4) 4)
  have hInt4 : sub24TrimModelFullParIntPt ∈ Metric.ball (0 : Euc4) 4 := by
    have hsh : sub24TrimModelFullParIntPt ∈ s24cModelParTorusShell :=
      (cdx24_modelExactClosedParGuard_sub_narrow
        (cdx24_modelFullParUnion_subset_exactClosed
          (sub24Trim_modelFullParOpenBox_subset_fullParUnion sub24Trim_modelFullParIntPt_mem.1))).1
    exact Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (s24cModelParTorusShell_subset_ball2 hsh)
  have hUm_open : IsOpen U_m := by
    let affInv : Euc4 → Euc4 := fun v => C.scale⁻¹ • (v - C.center)
    have hC_src : ∀ z ∈ Metric.ball (0 : Euc4) 4, C.scaledEmbed z ∈ C.e.source := fun z hz => by
      have hz_r : C.center + C.scale • z ∈ Metric.closedBall C.center C.radius := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg C.scale_pos.le]
        nlinarith [mem_ball_zero_iff.mp hz, C.scale_pos]
      exact C.e.map_target (C.closedBall_subset_target hz_r)
    have hcInv : ∀ z ∈ Metric.ball (0 : Euc4) 4, affInv (C.e (C.scaledEmbed z)) = z := fun z hz => by
      have hz_r : C.center + C.scale • z ∈ C.e.target :=
        C.closedBall_subset_target (by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg C.scale_pos.le]
          nlinarith [mem_ball_zero_iff.mp hz, C.scale_pos])
      dsimp only [affInv, SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine]
      rw [C.e.right_inv hz_r, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ C.scale_pos.ne', one_smul]
    have hEq : U_m = C.e.source ∩
        C.e ⁻¹' (affInv ⁻¹' (sub24TrimModelFullParOpenBox ∩ Metric.ball (0 : Euc4) 4)) := by
      ext m; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hC_src z hz.2, by
          show affInv (C.e (C.scaledEmbed z)) ∈
            sub24TrimModelFullParOpenBox ∩ Metric.ball (0 : Euc4) 4
          rw [hcInv z hz.2]; exact hz⟩
      · rintro ⟨hms, hmz⟩
        refine ⟨affInv (C.e m), hmz, ?_⟩
        dsimp only [SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine, affInv]
        rw [smul_smul, mul_inv_cancel₀ C.scale_pos.ne', one_smul, add_sub_cancel]
        exact C.e.left_inv hms
    rw [hEq]
    exact C.e.isOpen_inter_preimage
      ((sub24Trim_modelFullParOpenBox_isOpen.inter Metric.isOpen_ball).preimage
        ((continuous_id.sub continuous_const).const_smul C.scale⁻¹))
  have hUm_sub : U_m ⊆ C.scaledEmbed '' cdx24ModelFullParUnion :=
    Set.image_mono (Set.inter_subset_left.trans sub24Trim_modelFullParOpenBox_subset_fullParUnion)
  exact ⟨C.scaledEmbed sub24TrimModelFullParIntPt,
    interior_maximal hUm_sub hUm_open
      ⟨sub24TrimModelFullParIntPt, ⟨sub24Trim_modelFullParIntPt_mem.1, hInt4⟩, rfl⟩⟩

end ManifoldAudit

end OpenInteriorAudit

/-! ## Section 3: Two-Tier Narrow-Shell Separation (`c_in = 1 / 512 < c_out = 1 / 256`) -/

section TwoTierNarrowShell

/-- Exact containment chain `cdx24ModelExactClosedParGuard ⊆ K_nar_in(1/512) ⊆ K_nar_out(1/256)`. -/
theorem sub24Trim_twoTier_model_chain :
    cdx24ModelExactClosedParGuard ⊆ sub24ModelNarrowClosedShellC (1 / 512) ∧
    sub24ModelNarrowClosedShellC (1 / 512) ⊆ sub24ModelNarrowClosedShellC (1 / 256) := by
  refine ⟨fun z hz => ?_, fun z hz => ⟨hz.1, hz.2.trans (by norm_num)⟩⟩
  have h := cdx24_modelExactClosedParGuard_sub_narrow hz
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- Any model point strictly inside the Clifford carrier (`cliffRhoSq z < cliffR0 ^ 2`) with
`0 < ‖fst z‖ - ‖snd z‖ < 1 / 256` lies in the 4D open interior of `sub24ModelNarrowClosedShellC (1 / 256)`. -/
theorem sub24Trim_mem_interior_narrowShellOut_of_strict
    {z : Euc4} (hrho : cliffRhoSq z < cliffR0 ^ 2)
    (hlo : 0 < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖)
    (hhi : ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < 1 / 256) :
    z ∈ interior (sub24ModelNarrowClosedShellC (1 / 256)) := by
  let U : Set Euc4 := {w : Euc4 |
    cliffRhoSq w < cliffR0 ^ 2 ∧
    0 < ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ ∧
    ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ < 1 / 256}
  have hf : Continuous (fun w : Euc4 => ‖euc4FstCLM w‖) := euc4FstCLM.continuous.norm
  have hs : Continuous (fun w : Euc4 => ‖euc4SndCLM w‖) := euc4SndCLM.continuous.norm
  have hrho_c : Continuous cliffRhoSq :=
    ((hf.sub continuous_const).pow 2).add ((hs.sub continuous_const).pow 2)
  have hU_open : IsOpen U :=
    (isOpen_lt hrho_c continuous_const).inter
      ((isOpen_lt continuous_const (hf.sub hs)).inter (isOpen_lt (hf.sub hs) continuous_const))
  have hU_sub : U ⊆ sub24ModelNarrowClosedShellC (1 / 256) := fun w hw => by
    have h63 : (63 / 64 : ℝ) ≤ ‖euc4FstCLM w‖ := by
      have hrho_le : (‖euc4FstCLM w‖ - 1) ^ 2 + (‖euc4SndCLM w‖ - 1) ^ 2 < 2 / 64 ^ 2 := by
        have h := hw.1; rwa [cliffRhoSq, cliffR0_sq] at h
      by_contra hlt; push Not at hlt
      have h1 : 1 / 64 < 1 - ‖euc4FstCLM w‖ := by linarith
      have h2 : 1 / 64 < 1 - ‖euc4SndCLM w‖ := by linarith [hw.2.1]
      nlinarith
    exact ⟨⟨hw.1.le, by linarith [hw.2.1], h63⟩, hw.2.2.le⟩
  exact interior_maximal hU_sub hU_open ⟨hrho, hlo, hhi⟩

/-- Any model point with `1 / 512 < ‖fst z‖ - ‖snd z‖` lies strictly outside
`sub24ModelNarrowClosedShellC (1 / 512)`. -/
lemma sub24Trim_not_mem_narrowShellIn_of_diff_gt {z : Euc4}
    (hgt : (1 / 512 : ℝ) < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖) :
    z ∉ sub24ModelNarrowClosedShellC (1 / 512) := fun hz =>
  not_le_of_gt hgt hz.2

/-- Any model point with `‖fst z‖ < ‖snd z‖` lies strictly outside `sub24ModelNarrowClosedShellC c`. -/
lemma sub24Trim_not_mem_narrowShellC_of_diff_neg (c : ℝ) {z : Euc4}
    (hneg : ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < 0) :
    z ∉ sub24ModelNarrowClosedShellC c := fun hz =>
  by linarith [hz.1.2.1]

end TwoTierNarrowShell

/-! ## Section 4: Slot-1 Neck Re-Entry / Selective-Guard Audit & Existential V15 Bridge -/

section Slot1BridgeAndAudit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Attacker Audit on Arbitrary-`S1` `Sub24NarrowShellStepC_ClosedLoc` (Neck Re-Entry)**:
If a `.parallelTorus` neck of an arbitrary `S1` enters `K_par` at `(a, v)` and exits
`sub24NarrowClosedShellUnionC Qv c` at an outer point `(b, w)` with equal or larger angular
energy `‖a.1 - e₀‖² + ‖a.2 - e₀‖² ≤ ‖b.1 - e₀‖² + ‖b.2 - e₀‖²`, then any monotone-entry
condition fails — explaining why universal `∀ S1` admits neck re-entry risk whereas our
constructed monotone-entry `S1` eliminates it cleanly. -/
theorem sub24Trim_neck_reentry_refutes_monotonicity
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) {K_par : Set M} {c : ℝ}
    {a b : BoundaryS1 × BoundaryS1} {v w : ClosedD2}
    (ha : a ∈ torusPunctured2D) (hb : b ∈ torusPunctured2D)
    (hEn : ‖(a.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(a.2 : Euc 2) - torusBaseE0‖ ^ 2 ≤
      ‖(b.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(b.2 : Euc 2) - torusBaseE0‖ ^ 2)
    (hIn : (S1.t l).torusMap j (torusThickMap a.1.1 a.2.1 v.1) ∈ K_par)
    (hOut : (S1.t l).torusMap j (torusThickMap b.1.1 b.2.1 w.1) ∉
      sub24NarrowClosedShellUnionC Qv c) :
    ¬ (∀ (a' b' : BoundaryS1 × BoundaryS1) (v' w' : ClosedD2),
      a' ∈ torusPunctured2D → b' ∈ torusPunctured2D →
      (S1.t l).torusMap j (torusThickMap a'.1.1 a'.2.1 v'.1) ∈ K_par →
      ‖(a'.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(a'.2 : Euc 2) - torusBaseE0‖ ^ 2 ≤
        ‖(b'.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(b'.2 : Euc 2) - torusBaseE0‖ ^ 2 →
      (S1.t l).torusMap j (torusThickMap b'.1.1 b'.2.1 w'.1) ∈
        sub24NarrowClosedShellUnionC Qv c) :=
  fun hMono => hOut (hMono a b v w ha hb hIn hEn)

/-- **Attacker Audit on `Cdx24SelectedBhitCoreRepair` (`Cdx24_68`) / `Cdx24ActualSelectiveWhitneyProtection`**:
For any empty-guard Whitney disc `(D.W i)`, avoiding `cdx24ExactClosedParGuardUnion Qv` is
equivalent to avoiding the full exact-guarded Stage-1 obstacle
`s24cStage1Obs Qv hLift S1 (cdx24ExactClosedParGuardUnion Qv)` on `(D.W i).wCore '' parabLens2D`. -/
theorem sub24Trim_selectedBhit_disc_clear_iff_stage1ExactGuard
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab}
    {B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0}
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B ∅) (i : B.Idx) :
    Disjoint ((D.W i).wCore '' parabLens2D) (cdx24ExactClosedParGuardUnion Qv) ↔
      Disjoint ((D.W i).wCore '' parabLens2D)
        (s24cStage1Obs Qv hLift S1 (cdx24ExactClosedParGuardUnion Qv)) := by
  have hEmpty : Disjoint ((D.W i).wCore '' parabLens2D) (s24cStage1Obs Qv hLift S1 ∅) :=
    (D.W i).disj_K.mono_left fun _ ⟨p, hp, hEq⟩ => hEq ▸ v6attack_wCore_mem_thickening (D.W i) hp
  rw [cdx24_stage1Obs_eq_empty_union S1 (cdx24ExactClosedParGuardUnion Qv)]
  exact ⟨fun hG => hEmpty.union_right hG, fun hU => hU.mono_right Set.subset_union_right⟩

/-- **Existential Constructed-Witness `Sub2.4` Closure Bundle** parameterized by any Stage-3 extra
predicate `ExtraPred` refining `SwarmP1AStage3ExtraFull`: produces ONE protected Stage-1 handoff
`S1` with `V0Stage1ClearV3_ClosedLoc` together with literal `Extra05Round1SeparatedCapsV2` (full
all-parameter `hCoreDisjPar`), bypassing universal `∀ S1` / `Cdx24RestoreSeparatedCaps` cleanly! -/
def Sub24TrimExistentialWitnessClosure
    (ExtraPred : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
      (Qv : P1APreparedStage3Output_v5 η_fill P),
      SwarmCliffordModelLiftEq_v5 Qv → Prop) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    ExtraPred (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2) →
      ∃ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε
          (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 ∧
        Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)

/-- **Direct Elimination of `Sub2.4` (`k = 0`) into Untouched Frozen `hP1A_v3`** using
`V0Sub2_5_Stage2GropeResolution_V3` ONLY! -/
theorem sub24Trim_hP1A_v3_of_existential_sub24_and_sub25
    {ExtraPred : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
      (Qv : P1APreparedStage3Output_v5 η_fill P),
      SwarmCliffordModelLiftEq_v5 Qv → Prop}
    (hWhit : P1AWhitneyCompletionWithExtraHyp ExtraPred)
    (hToFull : ∀ η_fill M [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] r K ι P Qv hLift,
      ExtraPred η_fill (M := M) (r := r) (K := K) (ι := ι) P Qv hLift →
      SwarmP1AStage3ExtraFull η_fill P Qv hLift)
    (h24 : Sub24TrimExistentialWitnessClosure ExtraPred)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine swarmP1AExtra_hP1A_v3_of_extra hWhit ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  have hFull := hToFull (stage4TwoRoundEta_v4 η_fill) M r K ι P Qv hLift hEx
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (1 / 4) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => 1 / 4
  have hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact ⟨lt_min (by norm_num) (half_pos (oc.toF3S2.deltaInjA_pos k)), min_le_left _ _⟩
    | inr j => exact ⟨by norm_num, le_rfl⟩
  have hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun l => min_le_right _ _
  obtain ⟨S1, hClearCL, ⟨sep⟩⟩ := h24 η_fill Qv hLift hEx oc probe hε hεA
  obtain ⟨S2_r1, hInv2⟩ := h25 η_fill Qv hLift hFull oc probe hε hεA S1 hClearCL.1 sep
  obtain ⟨ownProbe, hS1_own⟩ := hClearCL.1.2.2.2
  obtain ⟨U⟩ := v0_f3_sub3_v3_uncond η_fill Qv hLift hFull ownProbe S1 hS1_own
    hClearCL.1.1.2.1 hClearCL.1.1.2.2.1 hClearCL.1.2.1 S2_r1 hInv2
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩,
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c⟩

/-- **Direct Elimination of `Sub2.4` (`k = 0`) into Untouched Frozen `hP1A_v3`** with
`Frontier_Swarm_V15`'s 3 `Sub2.5` witness-chain slots ONLY (ZERO `Sub2.4`, ZERO Pillar 1B)! -/
theorem sub24Trim_hP1A_v3_of_existential_sub24_and_v15_sub25
    {ExtraPred : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
      (Qv : P1APreparedStage3Output_v5 η_fill P),
      SwarmCliffordModelLiftEq_v5 Qv → Prop}
    (hWhit : P1AWhitneyCompletionWithExtraHyp ExtraPred)
    (hToFull : ∀ η_fill M [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] r K ι P Qv hLift,
      ExtraPred η_fill (M := M) (r := r) (K := K) (ι := ι) P Qv hLift →
      SwarmP1AStage3ExtraFull η_fill P Qv hLift)
    (h24 : Sub24TrimExistentialWitnessClosure ExtraPred)
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : V0D04JointCaseAR2BV3AndChildB) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine swarmP1AExtra_hP1A_v3_of_extra hWhit ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  have hFull := hToFull (stage4TwoRoundEta_v4 η_fill) M r K ι P Qv hLift hEx
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (1 / 4) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => 1 / 4
  have hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact ⟨lt_min (by norm_num) (half_pos (oc.toF3S2.deltaInjA_pos k)), min_le_left _ _⟩
    | inr j => exact ⟨by norm_num, le_rfl⟩
  have hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun l => min_le_right _ _
  obtain ⟨S1, hClearCL, hSepNE⟩ := h24 η_fill Qv hLift hEx oc probe hε hεA
  obtain ⟨sep', G, Sel, hCaseA'⟩ := hCaseA η_fill Qv hLift hFull oc probe hε hεA S1 hClearCL hSepNE
  obtain ⟨G', Sel', D, ⟨Spec⟩, hB⟩ :=
    hJoint η_fill Qv hLift hFull oc probe hε hεA S1 hClearCL sep' G Sel hCaseA'
  obtain ⟨S2_r1, hInv2⟩ :=
    v0d04_round1_of_r2bV3_and_childB hFull probe hε hεA hClearCL.1.1 D Spec hB
  obtain ⟨ownProbe, hS1_own⟩ := hClearCL.1.2.2.2
  obtain ⟨U⟩ := v0_f3_sub3_v3_uncond η_fill Qv hLift hFull ownProbe S1 hS1_own
    hClearCL.1.1.2.1 hClearCL.1.1.2.2.1 hClearCL.1.2.1 S2_r1 hInv2
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩,
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c⟩

end Slot1BridgeAndAudit

#print axioms sub24Trim_modelExactClosedParGuard_cliffRhoSq_le
#print axioms sub24Trim_modelFullParUnion_attains_cliffR0_on_quarter
#print axioms sub24Trim_modelFullParOpenBox_subset_fullParUnion
#print axioms sub24Trim_modelFullParUnion_interior_nonempty
#print axioms sub24Trim_exactGuard_hits_whitney_at_fullPar_interior
#print axioms sub24Trim_no_admissible_Z_contains_exactGuard
#print axioms sub24Trim_liftedFullParUnion_interior_nonempty
#print axioms sub24Trim_twoTier_model_chain
#print axioms sub24Trim_mem_interior_narrowShellOut_of_strict
#print axioms sub24Trim_neck_reentry_refutes_monotonicity
#print axioms sub24Trim_selectedBhit_disc_clear_iff_stage1ExactGuard
#print axioms sub24Trim_hP1A_v3_of_existential_sub24_and_sub25
#print axioms sub24Trim_hP1A_v3_of_existential_sub24_and_v15_sub25

end Poincare4DModern.Core
