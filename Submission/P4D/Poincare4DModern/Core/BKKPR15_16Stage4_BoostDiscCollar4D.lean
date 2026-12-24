import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_BoostRelativeExcision4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_A4_DiscWhitneyFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanRebase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PipingAndGluedMatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled Relative Collar Excision on Piece-Scale Disc–Disc Whitney Collars

For any piece-scale Stage 3 Casson output
`A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))`
(the exact input of Frontier #2 `P1AWhitneyCompletionHyp_piece`), we prove unconditionally:

1. `exists_clean_parabBox_radius_on_disc_collar_Boost`: for every smooth embedded disc–disc
   parabolic collar chart `Φ_col k` from `Stage3DiscWhitneyArcs_A4`, there is a positive radius
   `0 < r₀ k ≤ 1 / 4` such that `Φ_col k` restricts to an open embedding on
   `boostParabOpen (r₀ k) (1 / 4)`, its closed collar box `Φ_col k '' boostParabBox (r₀ k)`
   contains the entire Whitney circle `D.image k` (including both paired double points), and
   `Φ_col k x ∈ stage3WhitneyObstacle P A.F ↔ x ∈ Set.range parabSheetF ∪ Set.range parabSheetG`
   exactly on `boostParabOpen (r₀ k) (1 / 4)`.
2. `exists_stage3_disc_whitney_family_with_excision_Boost`: constructs the complete disc–disc
   oriented collar family, controlled framed Whitney discs `W k`, and an unconditional
   `P1ARelativeCollarExcision (fun k => Φ_col k '' boostParabBox (r₀ k)) r η_fill (stage3WhitneyObstacle P A.F)`
   at the exact piece-scale radii of `P1AWhitneyCompletionHyp_piece`.
3. `one_connected_compl_of_cleanDual_parabExcision_Boost`: composes `P1ARelativeCollarExcision.one_connected`
   with `Stage3CleanDualOutput.one_connected_compl_cores_of_P` to discharge controlled
   `(p1aRebasedOuterRadius η_fill, η_fill)`-1-connectedness on the excised complement.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Stage3MixedWhitneyArcs (stripLine endParam stripClock)
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section CassonOneConnected

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_3 δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Every disc in a `Stage3CassonGeometricData` has only finitely many double-point preimages
with itself or other discs in the family. -/
theorem stage3Casson_finite_double_preimages_Boost
    (A : Stage3CassonGeometricData P δ_3) (i : ι) :
    {x : ClosedD2 | ∃ (j : ι) (y : ClosedD2), (j ≠ i ∨ x ≠ y) ∧
      (A.F i).core x = (A.F j).core y}.Finite := by
  let C := Set.range (A.F i).core
  let Fc (j : ι) := Set.range (A.F j).core
  have hC : IsCompact C := isCompact_range (A.F i).core.continuous
  have hFc : LocallyFinite Fc := A.FG_lf.subset fun j =>
    (A.F j).range_core_subset.trans Set.subset_union_left
  choose V hV hVfin using hFc
  obtain ⟨s, _, hcover⟩ := hC.elim_nhds_subcover V fun x _ => hV x
  let J := {j : ι | (Fc j ∩ C).Nonempty}
  have hJ : J.Finite := by
    refine (s.finite_toSet.biUnion fun x _ => hVfin x).subset ?_
    rintro j ⟨z, hzF, hzC⟩
    obtain ⟨x, hxs, hzV⟩ := Set.mem_iUnion₂.mp (hcover hzC)
    exact Set.mem_iUnion₂.mpr ⟨x, hxs, z, hzF, hzV⟩
  let D (j : ι) : Set (ClosedD2 × ClosedD2) :=
    {p | (j ≠ i ∨ p.1 ≠ p.2) ∧ (A.F i).core p.1 = (A.F j).core p.2}
  have hD (j : ι) : (D j).Finite := by
    by_cases h : j = i
    · subst j
      simpa [D] using (A.FF_self_balanced i).1
    · exact (A.FF_ne_balanced i j (Ne.symm h)).1.subset fun _ hp => hp.2
  refine (hJ.biUnion fun j _ => (hD j).image Prod.fst).subset ?_
  rintro x ⟨j, y, hne, heq⟩
  exact Set.mem_iUnion₂.mpr ⟨j, ⟨(A.F i).core x, ⟨y, heq.symm⟩, ⟨x, rfl⟩⟩,
    (x, y), ⟨hne, heq⟩, rfl⟩

lemma p1aPreparedDiscWhitneyLoopRadius_le_piece (η : ControlRadius) (t : HalfLine) :
    stage3WhitneyLoopRadius (p1aPreparedDiscWhitneyRadius η) t ≤ η t := by
  refine (stage3WhitneyLoopRadius_le_self _ t).trans ?_
  unfold p1aPreparedDiscWhitneyRadius
  refine (chainControlRadius_le_self _ (by omega) t).trans ?_
  refine (p1aFineStage3Radius_le_outer η t).trans ?_
  exact (chainControlRadius_le_self _ (by omega) t).trans
    ((chainControlRadius_le_self _ (by omega) t).trans
      (chainControlRadius_le_self _ (by omega) t))

lemma p1aPreparedDiscWhitneyLoopRadius_le_excision (η_fill : ControlRadius) (t : HalfLine) :
    stage3WhitneyLoopRadius (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill)) t ≤
      chainControlRadius η_fill 3 (by omega) t := by
  refine (p1aPreparedDiscWhitneyLoopRadius_le_piece (stage4PieceRadius_A3 η_fill) t).trans ?_
  refine (stage4PieceRadius_le_outer η_fill t).trans ?_
  exact (chainControlRadius_le_self _ (by omega) t).trans
    (chainControlRadius_le_self _ (by omega) t)

lemma p1aPreparedCassonPieceRadius_le_pipe (η_fill : ControlRadius) (t : HalfLine) :
    p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill) t ≤
      chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega) t := by
  unfold p1aPreparedCassonRadius
  refine (stage3WhitneySourceRadius_le_loop _ t).trans ?_
  refine (p1aPreparedDiscWhitneyLoopRadius_le_piece (stage4PieceRadius_A3 η_fill) t).trans ?_
  exact (stage4PieceRadius_le_fineStage3_A3 η_fill t).trans (p1aFineStage3Radius_le_pipe η_fill t)

lemma p1aPieceInputRadius_le_rebasedOuter (η_fill : ControlRadius) (t : HalfLine) :
    p1aPieceInputRadius η_fill t ≤ p1aRebasedOuterRadius η_fill t :=
  (p1aPieceInputRadius_le_piece η_fill t).trans (stage4PieceRadius_le_outer η_fill t)

end CassonOneConnected

section ParabolaCollarIsolation

private lemma parabLensBdry4D_subset_boostParabBox {r₀ : ℝ} (hr₀ : 0 < r₀) :
    parabLensBdry4D ⊆ boostParabBox r₀ := by
  intro x ⟨hx0, hx3, hx1, hpar⟩
  have hR : boostParabRadius x = 1 := by
    unfold boostParabRadius
    have hsq_le : x 1 ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
    rcases hpar with hF | hG
    · rw [hF, abs_of_nonpos (by linarith)]; ring
    · rw [hG, abs_of_nonneg (by linarith)]; ring
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rw [hx0, abs_zero]; exact hr₀.le
  · rw [hR, inv_one, sub_self, abs_zero]; linarith
  · rw [hx3, abs_zero]; exact hr₀.le

private lemma boostParabOpen_sheetF_bounds {r₀ δ s t : ℝ}
    (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4) (hδ' : δ ≤ 1 / 4)
    (hmem : parabSheetF (WithLp.toLp 2 ![s, t]) ∈ boostParabOpen r₀ δ) :
    |s| ≤ 1 + (5 / 8) * r₀ ∧ |t| < (5 / 4) * r₀ := by
  rcases hmem with ⟨hR, _, h1, h3⟩
  have ht : |t| < (5 / 4) * r₀ := by
    have h3' : |t| < (1 + δ) * r₀ := h3
    nlinarith
  refine ⟨?_, ht⟩
  by_cases hs1 : |s| ≤ 1
  · linarith
  · push Not at hs1
    have hs_sq : 1 < s ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg s]
    set R := boostParabRadius (parabSheetF (WithLp.toLp 2 ![s, t]))
    have hR_eq : R = 2 * s ^ 2 - 1 := by
      change s ^ 2 + |s ^ 2 - 1| = 2 * s ^ 2 - 1
      rw [abs_of_pos (by linarith)]; ring
    have hinv_lt : |1 - R⁻¹| < (5 / 8) * r₀ := lt_of_lt_of_le h1 (by nlinarith)
    have hR_gt1 : 1 < R := by linarith
    have hinv_gt_half : (1 / 2 : ℝ) < R⁻¹ := by
      have := (abs_lt.mp hinv_lt).2
      linarith
    have hR_lt2 : R < 2 := by
      have hmul := mul_lt_mul_of_pos_right hinv_gt_half hR
      rw [inv_mul_cancel₀ hR.ne'] at hmul
      linarith
    have h1sub : 1 - R⁻¹ < (5 / 8) * r₀ := (abs_lt.mp hinv_lt).2
    have hR_sub : R - 1 < (5 / 4) * r₀ := by
      have hmul := mul_lt_mul_of_pos_left h1sub hR
      rw [mul_sub, mul_one, mul_inv_cancel₀ hR.ne'] at hmul
      nlinarith
    have hssq_lt : s ^ 2 < 1 + (5 / 8) * r₀ := by linarith
    have habs_sq : |s| ^ 2 < (1 + (5 / 8) * r₀) ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg r₀]
    nlinarith [abs_nonneg s]

private lemma boostParabOpen_sheetG_bounds {r₀ δ t s : ℝ}
    (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4) (hδ' : δ ≤ 1 / 4)
    (hmem : parabSheetG (WithLp.toLp 2 ![t, s]) ∈ boostParabOpen r₀ δ) :
    |s| ≤ 1 + (5 / 8) * r₀ ∧ |t| < (5 / 4) * r₀ := by
  rcases hmem with ⟨hR, h0, h1, _⟩
  have ht : |t| < (5 / 4) * r₀ := by
    have h0' : |t| < (1 + δ) * r₀ := h0
    nlinarith
  refine ⟨?_, ht⟩
  by_cases hs1 : |s| ≤ 1
  · linarith
  · push Not at hs1
    have hs_sq : 1 < s ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg s]
    set R := boostParabRadius (parabSheetG (WithLp.toLp 2 ![t, s]))
    have hR_eq : R = 2 * s ^ 2 - 1 := by
      change s ^ 2 + |1 - s ^ 2| = 2 * s ^ 2 - 1
      rw [abs_of_neg (by linarith)]; ring
    have hinv_lt : |1 - R⁻¹| < (5 / 8) * r₀ := lt_of_lt_of_le h1 (by nlinarith)
    have hinv_gt_half : (1 / 2 : ℝ) < R⁻¹ := by
      have := (abs_lt.mp hinv_lt).2
      linarith
    have hR_lt2 : R < 2 := by
      have hmul := mul_lt_mul_of_pos_right hinv_gt_half hR
      rw [inv_mul_cancel₀ hR.ne'] at hmul
      linarith
    have h1sub : 1 - R⁻¹ < (5 / 8) * r₀ := (abs_lt.mp hinv_lt).2
    have hR_sub : R - 1 < (5 / 4) * r₀ := by
      have hmul := mul_lt_mul_of_pos_left h1sub hR
      rw [mul_sub, mul_one, mul_inv_cancel₀ hR.ne'] at hmul
      nlinarith
    have hssq_lt : s ^ 2 < 1 + (5 / 8) * r₀ := by linarith
    have habs_sq : |s| ^ 2 < (1 + (5 / 8) * r₀) ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg r₀]
    nlinarith [abs_nonneg s]

private def boostArcAffineHomeo (y : ℝ) (swap : Bool) : Euc 2 ≃ₜ Euc 2 where
  toFun := stage3ArcAffine y swap
  invFun q := if swap then WithLp.toLp 2 ![q 1 - y, 4 * q 0] else WithLp.toLp 2 ![4 * q 0, q 1 - y]
  left_inv q := by
    cases swap <;> ext i <;> fin_cases i <;> simp [stage3ArcAffine] <;> ring
  right_inv q := by
    cases swap <;> ext i <;> fin_cases i <;> simp [stage3ArcAffine]
  continuous_toFun := by
    cases swap
    · change Continuous (fun q : Euc 2 => (WithLp.toLp 2 ![q 0 / 4, y + q 1] : Euc 2))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.div_const 4
      · exact continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    · change Continuous (fun q : Euc 2 => (WithLp.toLp 2 ![q 1 / 4, y + q 0] : Euc 2))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.div_const 4
      · exact continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  continuous_invFun := by
    cases swap
    · change Continuous (fun q : Euc 2 => (WithLp.toLp 2 ![4 * q 0, q 1 - y] : Euc 2))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const
    · change Continuous (fun q : Euc 2 => (WithLp.toLp 2 ![q 1 - y, 4 * q 0] : Euc 2))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const
      · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

private def boostFlipEuc2Homeo (b : Bool) : Euc 2 ≃ₜ Euc 2 :=
  (flipEuc2CLE b).toHomeomorph

private lemma boostFlipEuc2Homeo_apply (b : Bool) (q : Euc 2) :
    boostFlipEuc2Homeo b q = flipEuc2 b q := by
  cases b <;> ext i <;> fin_cases i <;> rfl

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

private lemma boost_firstStripBase_mem_openD2 {A : Stage3CassonGeometricData P δ}
    (D : Stage3DiscWhitneyArcs_A4 A) (k : D.κ) (b : Bool) (s t : ℝ)
    (hs : |s| ≤ 1 + 4 * D.stripMargin k true) (ht : |t| ≤ D.stripMargin k true) :
    D.firstStripBase k (flipEuc2 b (WithLp.toLp 2 ![s, t])) ∈ OpenD2 := by
  refine (D.stripRect k true _ ?_ ?_).1
  · have h0 : (stage3ArcAffine (D.stripY k true) false (flipEuc2 b (WithLp.toLp 2 ![s, t]))) 0 =
        s / 4 := by
      cases b <;> simp [stage3ArcAffine, flipEuc2]
    rw [h0, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  · have h1 : (stage3ArcAffine (D.stripY k true) false (flipEuc2 b (WithLp.toLp 2 ![s, t]))) 1 -
        D.stripY k true = if b then -t else t := by
      cases b <;> simp [stage3ArcAffine, flipEuc2]
    rw [h1]
    cases b <;> simpa using ht

private lemma boost_secondStripBase_mem_openD2 {A : Stage3CassonGeometricData P δ}
    (D : Stage3DiscWhitneyArcs_A4 A) (k : D.κ) (t s : ℝ)
    (hs : |s| ≤ 1 + 4 * D.stripMargin k false) (ht : |t| ≤ D.stripMargin k false) :
    D.secondStripBase k (WithLp.toLp 2 ![t, s]) ∈ OpenD2 := by
  refine (D.stripRect k false _ ?_ ?_).1
  · change |s / 4| ≤ 1 / 4 + D.stripMargin k false
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  · change |D.stripY k false + t - D.stripY k false| ≤ D.stripMargin k false
    rw [add_sub_cancel_left]; exact ht

private lemma boost_orientedFirstStripMap_eq_core {A : Stage3CassonGeometricData P δ}
    (D : Stage3DiscWhitneyArcs_A4 A) (k : D.κ) (b : Bool) (s t : ℝ)
    (hq : D.firstStripBase k (flipEuc2 b (WithLp.toLp 2 ![s, t])) ∈ Metric.closedBall (0 : Euc 2) 1) :
    D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) =
      (A.F (D.pair k).firstDisc).core ⟨D.firstStripBase k (flipEuc2 b (WithLp.toLp 2 ![s, t])), hq⟩ := by
  have hz : (WithLp.toLp 2 ![s, t, (0 : ℝ), 0] : Euc4) =
      euc2ProdToEuc4 (WithLp.toLp 2 ![s, t], 0) := by
    ext j; fin_cases j <;> rfl
  unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap
    stage3StripBaseLift
  rw [hz]
  simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
  exact (A.F (D.pair k).firstDisc).extMap_eq
    (⟨D.firstStripBase k (flipEuc2 b (WithLp.toLp 2 ![s, t])), hq⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)

private lemma boost_secondStripMap_eq_core {A : Stage3CassonGeometricData P δ}
    (D : Stage3DiscWhitneyArcs_A4 A) (k : D.κ) (t s : ℝ)
    (hq : D.secondStripBase k (WithLp.toLp 2 ![t, s]) ∈ Metric.closedBall (0 : Euc 2) 1) :
    D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) =
      (A.F (D.pair k).secondDisc).core ⟨D.secondStripBase k (WithLp.toLp 2 ![t, s]), hq⟩ := by
  have hz : (WithLp.toLp 2 ![t, s, (0 : ℝ), 0] : Euc4) =
      euc2ProdToEuc4 (WithLp.toLp 2 ![t, s], 0) := by
    ext j; fin_cases j <;> rfl
  unfold Stage3DiscWhitneyArcs_A4.secondStripMap stage3StripBaseLift
  rw [hz]
  simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
  exact (A.F (D.pair k).secondDisc).extMap_eq
    (⟨D.secondStripBase k (WithLp.toLp 2 ![t, s]), hq⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)

private lemma boost_sideParam_eq_firstStripBase {A : Stage3CassonGeometricData P δ}
    (D : Stage3DiscWhitneyArcs_A4 A) (k : D.κ) (b : Bool) (u : unitInterval) :
    (D.sideParam k true u : Euc 2) =
      D.firstStripBase k (flipEuc2 b (WithLp.toLp 2 ![2 * (u : ℝ) - 1, (0 : ℝ)])) := by
  change D.stripMap k true (stripLine (D.stripY k true) u) =
    D.stripMap k true (stage3ArcAffine (D.stripY k true) false
      (flipEuc2 b (WithLp.toLp 2 ![2 * (u : ℝ) - 1, (0 : ℝ)])))
  congr 1
  cases b <;> ext j <;> fin_cases j <;>
    simp [stripLine, stage3ArcAffine, flipEuc2] <;> ring

private lemma boost_sideParam_eq_secondStripBase {A : Stage3CassonGeometricData P δ}
    (D : Stage3DiscWhitneyArcs_A4 A) (k : D.κ) (u : unitInterval) :
    (D.sideParam k false u : Euc 2) =
      D.secondStripBase k (WithLp.toLp 2 ![(0 : ℝ), 2 * (u : ℝ) - 1]) := by
  change D.stripMap k false (stripLine (D.stripY k false) u) =
    D.stripMap k false (stage3ArcAffine (D.stripY k false) true
      (WithLp.toLp 2 ![(0 : ℝ), 2 * (u : ℝ) - 1]))
  congr 1
  ext j; fin_cases j
  · simp [stripLine, stage3ArcAffine]; ring
  · simp [stripLine, stage3ArcAffine]

private lemma boost_parabLensBdry4D_image_eq {A : Stage3CassonGeometricData P δ}
    (D : Stage3DiscWhitneyArcs_A4 A) (k : D.κ) (b : Bool) {ρ_c : ℝ} (hρ : 0 < ρ_c)
    {Φ_col : Euc4 → M}
    (hF : ∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
        D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]))
    (hG : ∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
      Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) =
        D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])) :
    Φ_col '' parabLensBdry4D = D.image k := by
  ext y
  constructor
  · rintro ⟨z, ⟨hz0, hz3, hz1, hzpar⟩, rfl⟩
    have hs_mem : z 1 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hz1
    let u : unitInterval := stripClock (z 1) hs_mem
    have h2u : 2 * (u : ℝ) - 1 = z 1 := by
      change 2 * ((z 1 + 1) / 2) - 1 = z 1; ring
    rcases hzpar with hFp | hGp
    · have hz_eq : z = parabSheetF (WithLp.toLp 2 ![z 1, (0 : ℝ)]) := by
        ext j; fin_cases j
        · exact hz0
        · rfl
        · exact hFp
        · exact hz3
      rw [hz_eq, hF (z 1) 0 (by linarith) (by rw [abs_zero]; linarith)]
      have hcore := boost_orientedFirstStripMap_eq_core D k b (z 1) 0
        (by
          rw [← h2u, ← boost_sideParam_eq_firstStripBase D k b u]
          exact (D.sideParam k true u).2)
      rw [hcore]
      left
      refine ⟨u, ?_⟩
      change (A.F (D.pair k).firstDisc).core (D.sideParam k true u) = _
      congr 1; apply Subtype.ext
      change (D.sideParam k true u : Euc 2) = D.firstStripBase k (flipEuc2 b (WithLp.toLp 2 ![z 1, (0 : ℝ)]))
      rw [← h2u]; exact boost_sideParam_eq_firstStripBase D k b u
    · have hz_eq : z = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), z 1]) := by
        ext j; fin_cases j
        · exact hz0
        · rfl
        · exact hGp
        · exact hz3
      rw [hz_eq, hG 0 (z 1) (by linarith) (by rw [abs_zero]; linarith)]
      have hcore := boost_secondStripMap_eq_core D k 0 (z 1)
        (by
          rw [← h2u, ← boost_sideParam_eq_secondStripBase D k u]
          exact (D.sideParam k false u).2)
      rw [hcore]
      right
      refine ⟨u, ?_⟩
      change (A.F (D.pair k).secondDisc).core (D.sideParam k false u) = _
      congr 1; apply Subtype.ext
      change (D.sideParam k false u : Euc 2) = D.secondStripBase k (WithLp.toLp 2 ![(0 : ℝ), z 1])
      rw [← h2u]; exact boost_sideParam_eq_secondStripBase D k u
  · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · let s : ℝ := 2 * (u : ℝ) - 1
      have hs : |s| ≤ 1 := by
        have h0 : (0 : ℝ) ≤ u := u.2.1
        have h1 : (u : ℝ) ≤ 1 := u.2.2
        rw [abs_le]; constructor <;> linarith
      refine ⟨parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)]), ⟨rfl, rfl, hs, Or.inl rfl⟩, ?_⟩
      rw [hF s 0 (by linarith) (by rw [abs_zero]; linarith)]
      have hcore := boost_orientedFirstStripMap_eq_core D k b s 0
        (by
          rw [← boost_sideParam_eq_firstStripBase D k b u]
          exact (D.sideParam k true u).2)
      rw [hcore]
      change (A.F (D.pair k).firstDisc).core _ = (A.F (D.pair k).firstDisc).core (D.sideParam k true u)
      congr 1; apply Subtype.ext
      exact (boost_sideParam_eq_firstStripBase D k b u).symm
    · let s : ℝ := 2 * (u : ℝ) - 1
      have hs : |s| ≤ 1 := by
        have h0 : (0 : ℝ) ≤ u := u.2.1
        have h1 : (u : ℝ) ≤ 1 := u.2.2
        rw [abs_le]; constructor <;> linarith
      refine ⟨parabSheetG (WithLp.toLp 2 ![(0 : ℝ), s]), ⟨rfl, rfl, hs, Or.inr rfl⟩, ?_⟩
      rw [hG 0 s (by linarith) (by rw [abs_zero]; linarith)]
      have hcore := boost_secondStripMap_eq_core D k 0 s
        (by
          rw [← boost_sideParam_eq_secondStripBase D k u]
          exact (D.sideParam k false u).2)
      rw [hcore]
      change (A.F (D.pair k).secondDisc).core _ = (A.F (D.pair k).secondDisc).core (D.sideParam k false u)
      congr 1; apply Subtype.ext
      exact (boost_sideParam_eq_secondStripBase D k u).symm

/-- **Exact Parabolic Collar Isolation & Obstacle Matching on Disc–Disc Strips**:
For any smooth embedded collar chart `Φ_col` around the `k`-th disc–disc Whitney circle
matching the two disc strips, there exists `0 < r₀ ≤ 1 / 4` such that:
- `boostParabOpen r₀ (1 / 4) ⊆ Metric.thickening ρ_c parabLensBdry4D`,
- `Φ_col` restricts to an open embedding on `boostParabOpen r₀ (1 / 4)`,
- `D.image k ⊆ Φ_col '' boostParabBox r₀`, and
- `Φ_col x ∈ stage3WhitneyObstacle P A.F ↔ x ∈ Set.range parabSheetF ∪ Set.range parabSheetG`
  for every `x ∈ boostParabOpen r₀ (1 / 4)`. -/
theorem exists_clean_parabBox_radius_on_disc_collar_Boost
    {A : Stage3CassonGeometricData P δ}
    (D : Stage3DiscWhitneyArcs_A4 A) (k : D.κ) (b : Bool) {ρ_c : ℝ}
    (hρ0 : 0 < ρ_c) (hρ1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hsm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col
      (Metric.thickening ρ_c parabLensBdry4D))
    (hinj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hbij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hAvoidKB : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (K ∪ ⋃ i, Set.range (P.boundary i).map))
    (hF : ∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
        D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]))
    (hG : ∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
      Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) =
        D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])) :
    ∃ r₀ : ℝ,
      0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      boostParabOpen r₀ (1 / 4) ⊆ Metric.thickening ρ_c parabLensBdry4D ∧
      Topology.IsOpenEmbedding (fun x : boostParabOpen r₀ (1 / 4) => Φ_col x.1) ∧
      D.image k ⊆ Φ_col '' boostParabBox r₀ ∧
      ∀ x ∈ boostParabOpen r₀ (1 / 4),
        (Φ_col x ∈ stage3WhitneyObstacle P A.F ↔
          x ∈ Set.range parabSheetF ∪ Set.range parabSheetG) := by
  classical
  let w : ℝ := min (ρ_c / 8) (D.stripRadius k / 2)
  have hw_pos : 0 < w := lt_min (by linarith) (half_pos (D.stripRadius_pos k))
  have hw_ρ : w ≤ ρ_c / 8 := min_le_left _ _
  have hw_strip : w ≤ D.stripRadius k / 2 := min_le_right _ _
  have hsr_m1 : D.stripRadius k ≤ D.stripMargin k true :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hsr_m2 : D.stripRadius k ≤ D.stripMargin k false :=
    (min_le_right _ _).trans (min_le_right _ _)
  let h1 : Euc 2 ≃ₜ Euc 2 :=
    (boostFlipEuc2Homeo b).trans ((boostArcAffineHomeo (D.stripY k true) false).trans (D.stripMap k true))
  let h2 : Euc 2 ≃ₜ Euc 2 :=
    (boostArcAffineHomeo (D.stripY k false) true).trans (D.stripMap k false)
  have hh1_apply : ∀ q : Euc 2, h1 q = D.firstStripBase k (flipEuc2 b q) := fun q => by
    change D.stripMap k true (stage3ArcAffine (D.stripY k true) false (boostFlipEuc2Homeo b q)) = _
    rw [boostFlipEuc2Homeo_apply]; rfl
  have hh2_apply : ∀ q : Euc 2, h2 q = D.secondStripBase k q := fun _ => rfl
  let rect1 : Set (Euc 2) := {q | |q 0| < 1 + w ∧ |q 1| < w}
  let rect2 : Set (Euc 2) := {q | |q 0| < w ∧ |q 1| < 1 + w}
  have hrect1_open : IsOpen rect1 :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs) continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const)
  have hrect2_open : IsOpen rect2 :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs) continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const)
  let S1 : Set ClosedD2 := Subtype.val ⁻¹' (h1 '' rect1)
  let S2 : Set ClosedD2 := Subtype.val ⁻¹' (h2 '' rect2)
  have hS1_open : IsOpen S1 :=
    (h1.isOpenMap _ hrect1_open).preimage continuous_subtype_val
  have hS2_open : IsOpen S2 :=
    (h2.isOpenMap _ hrect2_open).preimage continuous_subtype_val
  let Skeep (i : ι) : Set ClosedD2 :=
    (if i = (D.pair k).firstDisc then S1 else ∅) ∪
    (if i = (D.pair k).secondDisc then S2 else ∅)
  have hSkeep_open (i : ι) : IsOpen (Skeep i) := by
    refine IsOpen.union ?_ ?_
    · split_ifs
      · exact hS1_open
      · exact isOpen_empty
    · split_ifs
      · exact hS2_open
      · exact isOpen_empty
  have hside1_mem (u : unitInterval) : D.sideParam k true u ∈ S1 := by
    change (D.sideParam k true u : Euc 2) ∈ h1 '' rect1
    refine ⟨WithLp.toLp 2 ![2 * (u : ℝ) - 1, (0 : ℝ)], ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · change |2 * (u : ℝ) - 1| < 1 + w
        have h0 : (0 : ℝ) ≤ u := u.2.1; have h1u : (u : ℝ) ≤ 1 := u.2.2
        rw [abs_lt]; constructor <;> linarith
      · change |(0 : ℝ)| < w; rw [abs_zero]; exact hw_pos
    · rw [hh1_apply, boost_sideParam_eq_firstStripBase D k b u]
  have hside2_mem (u : unitInterval) : D.sideParam k false u ∈ S2 := by
    change (D.sideParam k false u : Euc 2) ∈ h2 '' rect2
    refine ⟨WithLp.toLp 2 ![(0 : ℝ), 2 * (u : ℝ) - 1], ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · change |(0 : ℝ)| < w; rw [abs_zero]; exact hw_pos
      · change |2 * (u : ℝ) - 1| < 1 + w
        have h0 : (0 : ℝ) ≤ u := u.2.1; have h1u : (u : ℝ) ≤ 1 := u.2.2
        rw [abs_lt]; constructor <;> linarith
    · rw [hh2_apply, boost_sideParam_eq_secondStripBase D k u]
  let Cout (i : ι) : Set M := (A.F i).core '' (Skeep i)ᶜ
  have hCout_closed (i : ι) : IsClosed (Cout i) :=
    ((isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
      (hSkeep_open i).isClosed_compl (Set.subset_univ _)).image (A.F i).core.continuous |>.isClosed
  have hCout_lf : LocallyFinite Cout :=
    A.FG_lf.subset fun i => (Set.image_subset_range _ _).trans
      ((A.F i).range_core_subset.trans Set.subset_union_left)
  let Eout : Set M := ⋃ i, Cout i
  have hEout_closed : IsClosed Eout := hCout_lf.isClosed_iUnion hCout_closed
  have hDisj_image_Eout : Disjoint (D.image k) Eout := by
    rw [Set.disjoint_left]
    intro y hyIm hyE
    obtain ⟨j, p, hpNot, hpEq⟩ := Set.mem_iUnion.mp hyE
    have hside_absurd : ∀ (side₀ : Bool) (u₀ : unitInterval),
        D.sideArc k side₀ u₀ = y → False := by
      intro side₀ u₀ hu₀
      let i₀ := pairArcIndex A D.pair (k, side₀)
      let x₀ := D.sideParam k side₀ u₀
      have hcoreEq : (A.F i₀).core x₀ = (A.F j).core p := hu₀.trans hpEq.symm
      by_cases hsame : (i₀, x₀) = (j, p)
      · have hij : i₀ = j := (Prod.mk.inj hsame).1
        have hxp : x₀ = p := (Prod.mk.inj hsame).2
        subst hij; subst hxp
        apply hpNot
        cases side₀
        · right
          change x₀ ∈ if (D.pair k).secondDisc = (D.pair k).secondDisc then S2 else ∅
          rw [ite_eq_left rfl]; exact hside2_mem u₀
        · left
          change x₀ ∈ if (D.pair k).firstDisc = (D.pair k).firstDisc then S1 else ∅
          rw [ite_eq_left rfl]; exact hside1_mem u₀
      · obtain ⟨m, e, hm | hm⟩ := D.covers i₀ j x₀ p hsame hcoreEq
        · have hi1 : i₀ = pairArcIndex A D.pair (m, true) := by
            simpa [pairArcIndex, Stage3WhitneyDoublePointPair.endpoint] using (congrArg Prod.fst hm.1).symm
          have hx1 : x₀ = D.sideParam m true (endParam e) := by
            rw [D.sideParam_end m true e]
            simpa [Stage3WhitneyDoublePointPair.endpoint] using (congrArg Prod.snd hm.1).symm
          obtain ⟨hkm, _⟩ := D.sideParam_tagged_inj hi1 hx1
          have hkm' : k = m := congrArg Prod.fst hkm
          subst hkm'
          have hj_eq : j = (D.pair k).secondDisc := (congrArg Prod.fst hm.2).symm
          have hp_eq : p = D.sideParam k false (endParam e) := by
            rw [D.sideParam_end k false e]
            exact (congrArg Prod.snd hm.2).symm
          apply hpNot
          right; rw [ite_eq_left hj_eq, hp_eq]; exact hside2_mem (endParam e)
        · have hi1 : i₀ = pairArcIndex A D.pair (m, false) := by
            simpa [pairArcIndex, Stage3WhitneyDoublePointPair.endpoint] using (congrArg Prod.fst hm.2).symm
          have hx1 : x₀ = D.sideParam m false (endParam e) := by
            rw [D.sideParam_end m false e]
            simpa [Stage3WhitneyDoublePointPair.endpoint] using (congrArg Prod.snd hm.2).symm
          obtain ⟨hkm, _⟩ := D.sideParam_tagged_inj hi1 hx1
          have hkm' : k = m := congrArg Prod.fst hkm
          subst hkm'
          have hj_eq : j = (D.pair k).firstDisc := (congrArg Prod.fst hm.1).symm
          have hp_eq : p = D.sideParam k true (endParam e) := by
            rw [D.sideParam_end k true e]
            exact (congrArg Prod.snd hm.1).symm
          apply hpNot
          left; rw [ite_eq_left hj_eq, hp_eq]; exact hside1_mem (endParam e)
    rcases hyIm with ⟨u₀, hu₀⟩ | ⟨u₀, hu₀⟩
    · exact hside_absurd true u₀ hu₀
    · exact hside_absurd false u₀ hu₀
  have hBdryEq : Φ_col '' parabLensBdry4D = D.image k :=
    boost_parabLensBdry4D_image_eq D k b hρ0 hF hG
  let Uclean : Set Euc4 := Metric.thickening ρ_c parabLensBdry4D ∩ Φ_col ⁻¹' Eoutᶜ
  have hUclean_open : IsOpen Uclean :=
    hsm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hEout_closed.isOpen_compl
  have hBdry_sub : parabLensBdry4D ⊆ Uclean := by
    intro z hz
    refine ⟨Metric.self_subset_thickening hρ0 _ hz, ?_⟩
    exact Set.disjoint_left.mp hDisj_image_Eout (hBdryEq ▸ ⟨z, hz, rfl⟩)
  obtain ⟨ρ_clean, hρcl_pos, hρcl_sub⟩ :=
    isCompact_parabLensBdry4D.exists_thickening_subset_open hUclean_open hBdry_sub
  let r₀ : ℝ := min (1 / 4) (min (ρ_clean / 4) (min (ρ_c / 5) (w / 2)))
  have hr₀_pos : 0 < r₀ :=
    lt_min (by norm_num) (lt_min (by linarith) (lt_min (by linarith) (half_pos hw_pos)))
  have hr₀_le : r₀ ≤ 1 / 4 := min_le_left _ _
  have hr₀_cl : 4 * r₀ ≤ ρ_clean := by
    have : r₀ ≤ ρ_clean / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hr₀_ρ : r₀ ≤ ρ_c / 5 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀_w : r₀ ≤ w / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hOpen_sub_cl : boostParabOpen r₀ (1 / 4) ⊆ Metric.thickening ρ_clean parabLensBdry4D :=
    (boostParabOpen_subset_thickening hr₀_pos hr₀_le (by norm_num) le_rfl).trans
      (Metric.thickening_mono hr₀_cl _)
  have hOpen_sub_ρ : boostParabOpen r₀ (1 / 4) ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    hOpen_sub_cl.trans (hρcl_sub.trans Set.inter_subset_left)
  have hOpenEmb : Topology.IsOpenEmbedding (fun x : boostParabOpen r₀ (1 / 4) => Φ_col x.1) := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((hsm.continuousOn.mono hOpen_sub_ρ).comp_continuous continuous_subtype_val fun x => x.2)
      (fun x y h => Subtype.ext (hinj (hOpen_sub_ρ x.2) (hOpen_sub_ρ y.2) h)) ?_
    intro V hV
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
    rw [show (fun x : boostParabOpen r₀ (1 / 4) => Φ_col x.1) '' (Subtype.val ⁻¹' W) =
        Φ_col '' (W ∩ boostParabOpen r₀ (1 / 4)) by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, ⟨hx, x.2⟩, rfl⟩
      · rintro ⟨x, ⟨hxW, hxO⟩, rfl⟩; exact ⟨⟨x, hxO⟩, hxW, rfl⟩]
    exact isOpen_image_of_contMDiffOn_bijective_fderiv Metric.isOpen_thickening hsm hbij
      (hW.inter (isOpen_boostParabOpen r₀ (1 / 4)))
      (Set.inter_subset_right.trans hOpen_sub_ρ)
  refine ⟨r₀, hr₀_pos, hr₀_le, hOpen_sub_ρ, hOpenEmb, ?_, ?_⟩
  · rw [← hBdryEq]
    exact Set.image_mono (parabLensBdry4D_subset_boostParabBox hr₀_pos)
  · intro x hx
    constructor
    · intro hObs
      have hxρ : x ∈ Metric.thickening ρ_c parabLensBdry4D := hOpen_sub_ρ hx
      have hCore : Φ_col x ∈ ⋃ i, Set.range (A.F i).core := by
        rcases hObs with hKB | hFcore
        · exact (Set.disjoint_left.mp hAvoidKB ⟨x, hxρ, rfl⟩ hKB).elim
        · exact hFcore
      obtain ⟨i, p, hpEq⟩ := Set.mem_iUnion.mp hCore
      have hNotEout : Φ_col x ∉ Eout := (hρcl_sub (hOpen_sub_cl hx)).2
      have hpKeep : p ∈ Skeep i := by
        by_contra hnot
        exact hNotEout (Set.mem_iUnion.mpr ⟨i, p, hnot, hpEq⟩)
      rcases hpKeep with hp1 | hp2
      · by_cases hi : i = (D.pair k).firstDisc
        · subst hi
          rw [ite_eq_left rfl] at hp1
          obtain ⟨q, hqrect, hqeq⟩ := hp1
          have hs_lt : |q 0| < 1 + w := hqrect.1
          have ht_lt : |q 1| < w := hqrect.2
          have hq_vec : q = WithLp.toLp 2 ![q 0, q 1] := by ext j; fin_cases j <;> rfl
          let z' : Euc4 := parabSheetF (WithLp.toLp 2 ![q 0, q 1])
          have hz'_mem : z' ∈ Metric.thickening ρ_c parabLensBdry4D :=
            stage3_parabSheetF_mem_bdryThickening hρ0 (by linarith) (q 0) (q 1)
              (by linarith) (by linarith)
          have hΦz' : Φ_col z' = Φ_col x := by
            rw [hF (q 0) (q 1) (by linarith) (by linarith)]
            have hp_val : p.1 = D.firstStripBase k (flipEuc2 b (WithLp.toLp 2 ![q 0, q 1])) := by
              rw [← hq_vec, ← hh1_apply, hqeq]
            have hcore := boost_orientedFirstStripMap_eq_core D k b (q 0) (q 1)
              (by rw [← hp_val]; exact p.2)
            rw [hcore, ← hpEq]
            congr 1; exact Subtype.ext hp_val.symm
          have hxz' : x = z' := hinj hxρ hz'_mem hΦz'.symm
          exact Or.inl ⟨WithLp.toLp 2 ![q 0, q 1], hxz'.symm⟩
        · rw [ite_eq_right hi] at hp1; exact hp1.elim
      · by_cases hi : i = (D.pair k).secondDisc
        · subst hi
          rw [ite_eq_left rfl] at hp2
          obtain ⟨q, hqrect, hqeq⟩ := hp2
          have ht_lt : |q 0| < w := hqrect.1
          have hs_lt : |q 1| < 1 + w := hqrect.2
          have hq_vec : q = WithLp.toLp 2 ![q 0, q 1] := by ext j; fin_cases j <;> rfl
          let z' : Euc4 := parabSheetG (WithLp.toLp 2 ![q 0, q 1])
          have hz'_mem : z' ∈ Metric.thickening ρ_c parabLensBdry4D :=
            stage3_parabSheetG_mem_bdryThickening hρ0 (by linarith) (q 0) (q 1)
              (by linarith) (by linarith)
          have hΦz' : Φ_col z' = Φ_col x := by
            rw [hG (q 0) (q 1) (by linarith) (by linarith)]
            have hp_val : p.1 = D.secondStripBase k (WithLp.toLp 2 ![q 0, q 1]) := by
              rw [← hq_vec, ← hh2_apply, hqeq]
            have hcore := boost_secondStripMap_eq_core D k (q 0) (q 1)
              (by rw [← hp_val]; exact p.2)
            rw [hcore, ← hpEq]
            congr 1; exact Subtype.ext hp_val.symm
          have hxz' : x = z' := hinj hxρ hz'_mem hΦz'.symm
          exact Or.inr ⟨WithLp.toLp 2 ![q 0, q 1], hxz'.symm⟩
        · rw [ite_eq_right hi] at hp2; exact hp2.elim
    · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
      · have hp_vec : p = WithLp.toLp 2 ![p 0, p 1] := by ext j; fin_cases j <;> rfl
        rw [hp_vec] at hx ⊢
        obtain ⟨hs, ht⟩ := boostParabOpen_sheetF_bounds hr₀_pos hr₀_le le_rfl hx
        rw [hF (p 0) (p 1) (by linarith) (by linarith)]
        have hopen : D.firstStripBase k (flipEuc2 b (WithLp.toLp 2 ![p 0, p 1])) ∈ OpenD2 :=
          boost_firstStripBase_mem_openD2 D k b (p 0) (p 1) (by linarith) (by linarith)
        rw [boost_orientedFirstStripMap_eq_core D k b (p 0) (p 1) (ball_subset_closedBall hopen)]
        exact Or.inr (Set.mem_iUnion.mpr ⟨(D.pair k).firstDisc, _, rfl⟩)
      · have hp_vec : p = WithLp.toLp 2 ![p 0, p 1] := by ext j; fin_cases j <;> rfl
        rw [hp_vec] at hx ⊢
        obtain ⟨hs, ht⟩ := boostParabOpen_sheetG_bounds hr₀_pos hr₀_le le_rfl hx
        rw [hG (p 0) (p 1) (by linarith) (by linarith)]
        have hopen : D.secondStripBase k (WithLp.toLp 2 ![p 0, p 1]) ∈ OpenD2 :=
          boost_secondStripBase_mem_openD2 D k (p 0) (p 1) (by linarith) (by linarith)
        rw [boost_secondStripMap_eq_core D k (p 0) (p 1) (ball_subset_closedBall hopen)]
        exact Or.inr (Set.mem_iUnion.mpr ⟨(D.pair k).secondDisc, _, rfl⟩)

end ParabolaCollarIsolation

section PieceScaleDiscExcision

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Unconditional Piece-Scale Disc–Disc Whitney Family with Relative Collar Excision and
Controlled 1-Connected Complement**:
At the exact adopted input/Casson scales of Frontier #2 (`P1AWhitneyCompletionHyp_piece`),
constructs for every disc–disc and self double-point pair `k : D.κ`:
- pairwise-disjoint locally finite controlled compact neighborhoods `N k`,
- smooth embedded oriented collar charts `Φ_col k` matching both disc strips,
- controlled framed Whitney discs `W k` at `p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill)`,
- clean parabolic box radii `0 < r₀ k ≤ 1 / 4` isolating `stage3WhitneyObstacle P A.F` to
  `parabSheetF ∪ parabSheetG`,
- an unconditional `P1ARelativeCollarExcision (fun k => Φ_col k '' boostParabBox (r₀ k)) r η_fill (stage3WhitneyObstacle P A.F)`,
- and controlled `(p1aRebasedOuterRadius η_fill, η_fill)`-1-connectedness of
  `M \ (stage3WhitneyObstacle P A.F ∪ ⋃ k, Φ_col k '' boostParabBox (r₀ k))`. -/
theorem exists_stage3_disc_whitney_family_with_excision_Boost
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ (D : Stage3DiscWhitneyArcs_A4 A) (N : D.κ → Set M)
      (b : D.κ → Bool) (ρ_c : D.κ → ℝ) (Φ_col : D.κ → Euc4 → M)
      (W : ∀ k : D.κ, FramedWhitneyDiscOnCollar4D r
        (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
        (K ∪ ⋃ i, Set.range (P.boundary i).map) (ρ_c k) (Φ_col k))
      (r₀ : D.κ → ℝ),
      (∀ k, IsCompact (N k)) ∧
      (∀ k, D.image k ⊆ interior (N k)) ∧
      (∀ k, Disjoint (N k) ((K ∪ ⋃ i, Set.range (P.boundary i).map) ∪ ⋃ i, Set.range (A.G i).core)) ∧
      Pairwise (Disjoint on N) ∧ LocallyFinite N ∧
      (∀ k, HasControlDiameter r
        (stage3WhitneyLoopRadius (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))) (N k)) ∧
      (∀ k, 0 < ρ_c k ∧ ρ_c k < 1 / 4) ∧
      (∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col k)
        (Metric.thickening (ρ_c k) parabLensBdry4D)) ∧
      (∀ k, Set.InjOn (Φ_col k) (Metric.thickening (ρ_c k) parabLensBdry4D)) ∧
      (∀ k, ∀ z ∈ Metric.thickening (ρ_c k) parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col k z) ∘ Φ_col k) z)) ∧
      (∀ k, Φ_col k '' Metric.thickening (ρ_c k) parabLensBdry4D ⊆ interior (N k)) ∧
      (∀ (k : D.κ) (s t : ℝ), |s| ≤ 1 + ρ_c k / 4 → |t| < ρ_c k / 4 →
        Φ_col k (parabSheetF (WithLp.toLp 2 ![s, t])) =
          D.orientedFirstStripMap k (b k) (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) ∧
      (∀ (k : D.κ) (t s : ℝ), |s| ≤ 1 + ρ_c k / 4 → |t| < ρ_c k / 4 →
        Φ_col k (parabSheetG (WithLp.toLp 2 ![t, s])) =
          D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])) ∧
      LocallyFinite (fun k => (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D) ∧
      (∀ k, 0 < r₀ k ∧ r₀ k ≤ 1 / 4) ∧
      (∀ k, boostParabOpen (r₀ k) (1 / 4) ⊆ Metric.thickening (ρ_c k) parabLensBdry4D) ∧
      (∀ k, D.image k ⊆ Φ_col k '' boostParabBox (r₀ k)) ∧
      (∀ k, ∀ x ∈ boostParabOpen (r₀ k) (1 / 4),
        (Φ_col k x ∈ stage3WhitneyObstacle P A.F ↔
          x ∈ Set.range parabSheetF ∪ Set.range parabSheetG)) ∧
      Nonempty (P1ARelativeCollarExcision (fun k => Φ_col k '' boostParabBox (r₀ k)) r η_fill
        (stage3WhitneyObstacle P A.F)) := by
  classical
  let δW := p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill)
  obtain ⟨D⟩ := exists_stage3_disc_whitney_arcs_A4 A
  obtain ⟨N, hNcpt, hIN, hNavoid, hNpw, hNlf, hNsmall⟩ :=
    D.exists_control_neighborhoods_A4 δW (fun _ => le_rfl)
  have hgeom : ∀ t, p1aPieceInputRadius η_fill t ≤ stage3WhitneyLoopRadius δW t :=
    fun t => p1aPreparedGeometricRadius_le_discLoop (stage4PieceRadius_A3 η_fill) t
  have hW_ex : ∀ k : D.κ, ∃ (b : Bool) (ρ : ℝ) (Φ : Euc4 → M)
      (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ),
      0 < ρ ∧ ρ < 1 / 4 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (Metric.thickening ρ parabLensBdry4D) ∧
      Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      Φ '' Metric.thickening ρ parabLensBdry4D ⊆ interior (N k) ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetF (WithLp.toLp 2 ![s, t])) =
          D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetG (WithLp.toLp 2 ![t, s])) =
          D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])) := fun k => by
    obtain ⟨b, ρ, Φ, W, hρ0, hρ1, hsm, hinj, hbij, hsub, hF, hG, _, _, _⟩ :=
      D.exists_oriented_framedWhitneyDisc_on_disc_strips_A4 k δW hgeom (hIN k) (hNsmall k)
        ((hNavoid k).mono_right Set.subset_union_left)
        (B := 0) (surf := Fin.elim0) (fun j => j.elim0)
        (P_pts := ∅) Set.finite_empty
        (C := 0) (K_c := Fin.elim0) (curve := Fin.elim0) (fun c => c.elim0) (fun c => c.elim0)
    exact ⟨b, ρ, Φ, W, hρ0, hρ1, hsm, hinj, hbij, hsub, hF, hG⟩
  choose b ρ Φ W hρ0 hρ1 hsm hinj hbij hsub hF hG using hW_ex
  have hW_lf : LocallyFinite (fun k => (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D) := by
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine stage3_locallyFinite_anchored_carriers P.continuous_r P.proper_r
      (B := N) (W := fun k => (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D)
      hNlf (fun k => ?_) δW (fun k => (W k).small)
    have hz0 : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ parabLensBdry4D := by
      refine ⟨by simp [parabSheetF], by simp [parabSheetF], by simp [parabSheetF], Or.inl ?_⟩
      simp [parabSheetF]
    have hz1 : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ parabLens4D := by
      refine ⟨by simp [parabSheetF], by simp [parabSheetF], by simp [parabSheetF],
        by simp [parabSheetF], by simp [parabSheetF]⟩
    have hz_col : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈
        Metric.thickening (ρ k) parabLensBdry4D :=
      Metric.self_subset_thickening (hρ0 k) _ hz0
    have hz_W : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈
        Metric.thickening (W k).r_W parabLens4D :=
      Metric.self_subset_thickening (W k).hrW_pos _ hz1
    have hEq : (W k).Ψ_W (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) =
        Φ k (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) :=
      (W k).eq_parabSheetF 0 0 (by norm_num; linarith [(W k).hrtop_pos])
        (by norm_num; linarith [(W k).hrtop_pos])
    refine ⟨Φ k (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])),
      interior_subset (hsub k ⟨_, hz_col, rfl⟩), ⟨_, hz_W, hEq⟩⟩
  have hClean : ∀ k : D.κ, ∃ r₀ : ℝ,
      0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      boostParabOpen r₀ (1 / 4) ⊆ Metric.thickening (ρ k) parabLensBdry4D ∧
      Topology.IsOpenEmbedding (fun x : boostParabOpen r₀ (1 / 4) => Φ k x.1) ∧
      D.image k ⊆ Φ k '' boostParabBox r₀ ∧
      ∀ x ∈ boostParabOpen r₀ (1 / 4),
        (Φ k x ∈ stage3WhitneyObstacle P A.F ↔
          x ∈ Set.range parabSheetF ∪ Set.range parabSheetG) := fun k =>
    exists_clean_parabBox_radius_on_disc_collar_Boost D k (b k) (hρ0 k) (hρ1 k)
      (hsm k) (hinj k) (hbij k)
      (((hNavoid k).mono_right Set.subset_union_left).mono_left ((hsub k).trans interior_subset))
      (hF k) (hG k)
  choose r₀ hr₀_pos hr₀_le hOpen_sub hOpenEmb hImSub hMatch using hClean
  have hU_sub_N (k : D.κ) : Φ k '' boostParabOpen (r₀ k) (1 / 4) ⊆ N k :=
    (Set.image_mono (hOpen_sub k)).trans ((hsub k).trans interior_subset)
  let exc : P1ARelativeCollarExcision (fun k => Φ k '' boostParabBox (r₀ k)) r η_fill
      (stage3WhitneyObstacle P A.F) :=
    p1aRelativeCollarExcision_of_parabCollarCharts_Boost Φ r₀ (fun _ => 1 / 4)
      hr₀_pos hr₀_le (fun _ => by norm_num) (fun _ => le_rfl)
      hOpenEmb
      (hNlf.subset hU_sub_N)
      (fun k l hkl => (hNpw hkl).mono (hU_sub_N k) (hU_sub_N l))
      (fun k => (hasControlDiameter_mono_radius
        (p1aPreparedDiscWhitneyLoopRadius_le_excision η_fill) (hNsmall k)).mono (hU_sub_N k))
      hMatch
  exact ⟨D, N, b, ρ, Φ, W, r₀, hNcpt, hIN, hNavoid, hNpw, hNlf, hNsmall,
    fun k => ⟨hρ0 k, hρ1 k⟩, hsm, hinj, hbij, hsub, hF, hG, hW_lf,
    fun k => ⟨hr₀_pos k, hr₀_le k⟩, hOpen_sub, hImSub, hMatch, ⟨exc⟩⟩

/-- Composing a `P1ARelativeCollarExcision` against `stage3WhitneyObstacle P S.F'` with
`Stage3CleanDualOutput.one_connected_compl_cores_of_P` yields controlled
`(p1aRebasedOuterRadius η_fill, η_fill)`-1-connectedness on the excised complement. -/
theorem one_connected_compl_of_cleanDual_excision_Boost
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
    {κ : Type} {B : κ → Set M}
    (exc : P1ARelativeCollarExcision B r η_fill (stage3WhitneyObstacle P S.F')) :
    IsDeltaEtaOneConnected
      (fun x : {y : M // y ∉ stage3WhitneyObstacle P S.F' ∪ ⋃ k, B k} => r x.1)
      (p1aRebasedOuterRadius η_fill) η_fill :=
  exc.one_connected
    (S.one_connected_compl_cores_of_P
      (fun t => (stage4PieceRadius_le_fineStage3_A3 η_fill t).trans (p1aFineStage3Radius_le_pipe η_fill t))
      (p1aPieceInputRadius_le_rebasedOuter η_fill)
      (fun _ => le_rfl))

end PieceScaleDiscExcision

#print axioms stage3Casson_finite_double_preimages_Boost
#print axioms exists_clean_parabBox_radius_on_disc_collar_Boost
#print axioms exists_stage3_disc_whitney_family_with_excision_Boost
#print axioms one_connected_compl_of_cleanDual_excision_Boost

end Poincare4DModern.Core
