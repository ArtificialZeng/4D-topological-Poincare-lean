import SingleCrossingTraceTarget

/-!
# CL-ACTUAL-SINGLE-CROSSING-THICK-OVERLAP: CP3 (first-handle trace gap and domed leaf)

Proves `beltGapTarget` and `domeLeafTarget` of `SingleCrossingTraceTarget` (frozen at `c8b2af910`), for every
original Morse chart, generic in `n` and `k`.

* **Gap** (`beltGapTarget_holds`).
  - The two model points are both in `χ.source`; the closed-handle bound `√(2h + 2r²) = 2r ≤ R` is reproved here.
    Chart injectivity on the source then equates them.
  - Positive parts give `r ‖y‖ = √(r² + ‖n‖²)`, impossible when `n ≠ 0`.
  - The upper-level iff is the sum of two nonnegative terms in `closedHandle_value`.
* **Dome leaf** (`domeLeafTarget_holds`).
  - Norm: `morseNorm² = s²‖x‖² + (r² + s²‖x‖²)‖y‖² ≤ 9r²`, with `s = 2r` and `3r = 3m/4 < m`.
  - Injectivity and the explicit inverse `(neg/s, pos/√(r² + ‖neg‖²))` use `recombine_decompose` against the
    independent `domeSet`.
  - Old-handle containment holds because `modelHandleMap p ∈ domeSet`: `√(2h + r²‖y‖²) ≤ √3 r ≤ 2r`.
  - The value formula is `morseNormalForm_split`. The positive face is at `c + r²/2`, and the belt tube face is
    literal both ways.
  - The curved cap: at `‖x‖ = ‖y‖ = 1` the value is `c + r²/2 > c − h`.

The hard leaf remains OPEN: the SAME-W relative comparison of the old union with the domed trace plus its regular
collar.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.SingleCrossingThickOverlap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment DifferentialGeometry.Topology.Morse.CellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres

variable {n k : ℕ} {hk : k ≤ n} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
variable {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}

section Radii
variable (D : MorseChart n k hk c I f)

theorem chart_min_pos : 0 < min D.R D.smoothRadius := lt_min D.radius_pos D.smoothRadius_pos

theorem handleHeight_eq_sq : handleHeight D = handleRadius D ^ 2 := by
  unfold handleHeight handleRadius; ring

theorem domeWidth_pos : 0 < domeWidth D := by
  have := beltNormalRadius_pos D; unfold domeWidth; positivity

theorem three_radius_le_R : 3 * handleRadius D ≤ D.R := by
  have hm := chart_min_pos D
  have : 3 * handleRadius D ≤ min D.R D.smoothRadius := by unfold handleRadius; linarith
  exact this.trans (min_le_left _ _)

theorem three_radius_lt_smooth : 3 * handleRadius D < D.smoothRadius := by
  have hm := chart_min_pos D
  have : 3 * handleRadius D < min D.R D.smoothRadius := by unfold handleRadius; linarith
  exact this.trans_le (min_le_right _ _)
end Radii

theorem domeModel_neg (D : MorseChart n k hk c I f) (p : StandardHandle k (n-k)) :
    negPart hk (domeModel D p) = domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k)) :=
  negPart_recombine hk _ _

theorem domeModel_pos (D : MorseChart n k hk c I f) (p : StandardHandle k (n-k)) :
    posPart hk (domeModel D p) =
      Real.sqrt (handleRadius D ^ 2 + ‖domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) •
        (p.2 : EuclideanSpace ℝ (Fin (n-k))) :=
  posPart_recombine hk _ _

theorem norm_domeWidth_smul (D : MorseChart n k hk c I f) (x : EuclideanSpace ℝ (Fin k)) :
    ‖domeWidth D • x‖ = domeWidth D * ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (domeWidth_pos D)]

theorem domeModel_pos_norm_sq (D : MorseChart n k hk c I f) (p : StandardHandle k (n-k)) :
    ‖posPart hk (domeModel D p)‖ ^ 2 =
      (handleRadius D ^ 2 + ‖domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) *
        ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2 := by
  rw [domeModel_pos, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]

theorem domeModel_norm_sq (D : MorseChart n k hk c I f) (p : StandardHandle k (n-k)) :
    morseNorm n (domeModel D p) ^ 2 = ‖domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 +
      (handleRadius D ^ 2 + ‖domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) *
        ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2 := by
  rw [morseNorm_sq_eq_negPart_add_posPart hk, domeModel_neg, domeModel_pos_norm_sq]

theorem domeModel_norm_le (D : MorseChart n k hk c I f) (p : StandardHandle k (n-k)) :
    morseNorm n (domeModel D p) ≤ 3 * handleRadius D := by
  have hr := beltNormalRadius_pos D
  have hx : ‖domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k))‖ ≤ 2 * handleRadius D := by
    rw [norm_domeWidth_smul]; unfold domeWidth
    exact mul_le_of_le_one_right (by positivity) p.1.2
  have hy : ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2 ≤ 1 := by
    have := p.2.2; nlinarith [norm_nonneg (p.2 : EuclideanSpace ℝ (Fin (n-k)))]
  have hsq : morseNorm n (domeModel D p) ^ 2 ≤ (3 * handleRadius D) ^ 2 := by
    rw [domeModel_norm_sq]
    have h0 := norm_nonneg (domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k)))
    have h2 : ‖domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ (2 * handleRadius D) ^ 2 :=
      pow_le_pow_left₀ h0 hx 2
    nlinarith [sq_nonneg (handleRadius D)]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (by positivity))

theorem domeModel_mem_source (D : MorseChart n k hk c I f) (p : StandardHandle k (n-k)) :
    domeModel D p ∈ D.χ.source :=
  D.closedBall_subset_source _ ((domeModel_norm_le D p).trans (three_radius_le_R D))

theorem domeModel_mem_ball (D : MorseChart n k hk c I f) (p : StandardHandle k (n-k)) :
    domeModel D p ∈ ball (0 : MorseModel n) D.smoothRadius := by
  rw [mem_ball, dist_zero_right]
  exact ((supNorm_le_morseNorm _).trans (domeModel_norm_le D p)).trans_lt (three_radius_lt_smooth D)

theorem domeHandle_value (D : MorseChart n k hk c I f) (p : StandardHandle k (n-k)) :
    f (domeHandle D p) = c + 1/2 *
      ((handleRadius D ^ 2 + domeWidth D ^ 2 * ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) *
          ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2 -
        domeWidth D ^ 2 * ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) := by
  change f (D.χ _) = _
  rw [D.normalForm_on _ ((domeModel_norm_le D p).trans (three_radius_le_R D)), morseNormalForm_split,
    domeModel_pos_norm_sq, domeModel_neg, norm_domeWidth_smul, mul_pow]

theorem continuous_domeModel (D : MorseChart n k hk c I f) : Continuous (domeModel D) := by
  have h1 : Continuous fun p : StandardHandle k (n-k) => (p.1 : EuclideanSpace ℝ (Fin k)) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : StandardHandle k (n-k) => (p.2 : EuclideanSpace ℝ (Fin (n-k))) :=
    continuous_subtype_val.comp continuous_snd
  have h3 : Continuous fun p : StandardHandle k (n-k) =>
      (domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k)),
        Real.sqrt (handleRadius D ^ 2 + ‖domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) •
          (p.2 : EuclideanSpace ℝ (Fin (n-k)))) :=
    by
      have h4 : Continuous fun p : StandardHandle k (n-k) => domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k)) :=
        h1.const_smul (domeWidth D)
      have h5 : Continuous fun p : StandardHandle k (n-k) =>
          ‖domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 := h4.norm.pow 2
      have h6 : Continuous fun p : StandardHandle k (n-k) =>
          Real.sqrt (handleRadius D ^ 2 + ‖domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) :=
        (continuous_const.add h5).sqrt
      have h7 : Continuous fun p : StandardHandle k (n-k) =>
          Real.sqrt (handleRadius D ^ 2 + ‖domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) •
            (p.2 : EuclideanSpace ℝ (Fin (n-k))) := h6.smul h2
      exact h4.prodMk h7
  unfold domeModel
  exact (continuous_recombine hk).comp h3

theorem continuous_domeHandle (D : MorseChart n k hk c I f) : Continuous (domeHandle D) :=
  D.χ.continuousOn.comp_continuous (continuous_domeModel D) (domeModel_mem_source D)

theorem domeModel_injective (D : MorseChart n k hk c I f) : Injective (domeModel D) := by
  intro p q h
  have hn := congrArg (negPart hk) h
  rw [domeModel_neg, domeModel_neg] at hn
  have hx : (p.1 : EuclideanSpace ℝ (Fin k)) = q.1 := smul_right_injective _ (domeWidth_pos D).ne' hn
  have hp := congrArg (posPart hk) h
  rw [domeModel_pos, domeModel_pos, hx] at hp
  have hpos : 0 < Real.sqrt (handleRadius D ^ 2 + ‖domeWidth D • (q.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) :=
    Real.sqrt_pos.2 (by have := beltNormalRadius_pos D; positivity)
  have hy : (p.2 : EuclideanSpace ℝ (Fin (n-k))) = q.2 := smul_right_injective _ hpos.ne' hp
  exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)

theorem domeHandle_injective (D : MorseChart n k hk c I f) : Injective (domeHandle D) := fun p q h =>
  domeModel_injective D (D.χ.injOn (domeModel_mem_source D p) (domeModel_mem_source D q) h)

theorem range_domeHandle (D : MorseChart n k hk c I f) : range (domeHandle D) = D.χ '' domeSet D := by
  have hr := beltNormalRadius_pos D
  have hs := domeWidth_pos D
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨domeModel D p, ⟨?_, ?_⟩, rfl⟩
    · rw [domeModel_neg, norm_domeWidth_smul]
      exact mul_le_of_le_one_right hs.le p.1.2
    · rw [domeModel_pos_norm_sq, domeModel_neg]
      have hy : ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2 ≤ 1 := by
        have := p.2.2; nlinarith [norm_nonneg (p.2 : EuclideanSpace ℝ (Fin (n-k)))]
      have : 0 ≤ handleRadius D ^ 2 + ‖domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by positivity
      nlinarith
  · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have hS : 0 < Real.sqrt (handleRadius D ^ 2 + ‖negPart hk q‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hx : ‖(domeWidth D)⁻¹ • negPart hk q‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
      calc (domeWidth D)⁻¹ * ‖negPart hk q‖ ≤ (domeWidth D)⁻¹ * domeWidth D :=
            mul_le_mul_of_nonneg_left hq1 (inv_pos.2 hs).le
        _ = 1 := inv_mul_cancel₀ hs.ne'
    have hy : ‖(Real.sqrt (handleRadius D ^ 2 + ‖negPart hk q‖ ^ 2))⁻¹ • posPart hk q‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hS)]
      have hle : ‖posPart hk q‖ ≤ Real.sqrt (handleRadius D ^ 2 + ‖negPart hk q‖ ^ 2) :=
        Real.le_sqrt_of_sq_le hq2
      calc (Real.sqrt (handleRadius D ^ 2 + ‖negPart hk q‖ ^ 2))⁻¹ * ‖posPart hk q‖ ≤
            (Real.sqrt (handleRadius D ^ 2 + ‖negPart hk q‖ ^ 2))⁻¹ *
              Real.sqrt (handleRadius D ^ 2 + ‖negPart hk q‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hle (inv_pos.2 hS).le
        _ = 1 := inv_mul_cancel₀ hS.ne'
    refine ⟨(⟨_, hx⟩, ⟨_, hy⟩), ?_⟩
    change D.χ (domeModel D _) = D.χ q
    congr 1
    have hn : domeWidth D • (domeWidth D)⁻¹ • negPart hk q = negPart hk q := by
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    unfold domeModel
    simp only
    rw [hn, smul_smul, mul_inv_cancel₀ hS.ne', one_smul, recombine_decompose]

theorem closedHandle_subset_dome (D : MorseChart n k hk c I f) :
    range (closedHandle D) ⊆ range (domeHandle D) := by
  have hr := beltNormalRadius_pos D
  rw [range_domeHandle]
  rintro _ ⟨p, rfl⟩
  refine ⟨modelHandleMap hk (handleHeight D) (handleRadius D) p, ⟨?_, ?_⟩, rfl⟩
  · unfold modelHandleMap
    rw [negPart_recombine, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hy : ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2 ≤ 1 := by
      have := p.2.2; nlinarith [norm_nonneg (p.2 : EuclideanSpace ℝ (Fin (n-k)))]
    have hS : Real.sqrt (2 * handleHeight D + handleRadius D ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2) ≤
        domeWidth D := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨(domeWidth_pos D).le, ?_⟩
      rw [handleHeight_eq_sq]; unfold domeWidth
      nlinarith [sq_nonneg (handleRadius D)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) p.1.2).trans hS
  · unfold modelHandleMap
    rw [posPart_recombine, negPart_recombine, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
    have hy : ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2 ≤ 1 := by
      have := p.2.2; nlinarith [norm_nonneg (p.2 : EuclideanSpace ℝ (Fin (n-k)))]
    nlinarith [sq_nonneg (handleRadius D), sq_nonneg ‖Real.sqrt (2 * handleHeight D + handleRadius D ^ 2 *
      ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2) • (p.1 : EuclideanSpace ℝ (Fin k))‖]

/-- **CP3 (dome leaf).** -/
theorem domeLeafTarget_holds :
    domeLeafTarget (n := n) (k := k) (hk := hk) (c := c) (H := H) (X := X) (I := I) (f := f) := by
  intro D
  have hr := beltNormalRadius_pos D
  have hh := handleHeight_eq_sq D
  refine ⟨domeModel_norm_le D, fun p => ⟨domeModel_mem_source D p, domeModel_mem_ball D p⟩, ?_,
    range_domeHandle D, closedHandle_subset_dome D, domeHandle_value D, ?_, ?_, ?_, ?_, ?_⟩
  · intro hT
    exact (continuous_domeHandle D).isClosedEmbedding (domeHandle_injective D)
  · intro p
    rw [domeHandle_value D]
    constructor <;> intro h <;> linarith
  · intro p hy
    rw [domeHandle_value D, hy]
    ring
  · intro w
    change D.χ (domeModel D _) = D.χ (beltModelPoint hk (handleRadius D) w.1.val w.2)
    congr 1
    unfold domeModel domeBeltSource beltModelPoint
    simp only [cellBoundaryInclusion]
    rw [smul_smul, mul_inv_cancel₀ (domeWidth_pos D).ne', one_smul]
  · intro p hy hx
    have hw : ‖domeWidth D • (p.1 : EuclideanSpace ℝ (Fin k))‖ < handleRadius D := by
      rw [norm_domeWidth_smul]; unfold domeWidth; nlinarith
    exact ⟨(⟨_, hw⟩, ⟨_, hy⟩), rfl⟩
  · intro p hx hy h
    rw [domeHandle_value D, hx, hy] at h
    have : 0 < handleHeight D := by rw [hh]; positivity
    nlinarith [sq_nonneg (handleRadius D)]

/-- **CP3 (gap).** -/
theorem beltGapTarget_holds :
    beltGapTarget (n := n) (k := k) (hk := hk) (c := c) (H := H) (X := X) (I := I) (f := f) := by
  intro D
  have hr := beltNormalRadius_pos D
  have hh := handleHeight_eq_sq D
  have hbound : Real.sqrt (2 * handleHeight D + 2 * handleRadius D ^ 2) ≤ D.R := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨D.radius_pos.le, ?_⟩
    have hm := chart_min_pos D
    have hmR : min D.R D.smoothRadius ≤ D.R := min_le_left _ _
    rw [hh]; unfold handleRadius
    nlinarith
  refine ⟨?_, ?_⟩
  · rintro w hw ⟨p, hp⟩
    have hs1 : modelHandleMap hk (handleHeight D) (handleRadius D) p ∈ D.χ.source :=
      D.closedBall_subset_source _ ((modelHandleMap_norm_le hk _ _ (by rw [hh]; positivity) p).trans hbound)
    have heq := D.χ.injOn hs1 (beltModelPoint_mem_source D w) hp
    have hpos := congrArg (fun q => ‖posPart hk q‖) heq
    simp only [modelHandleMap, beltModelPoint, posPart_recombine] at hpos
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr,
      abs_of_nonneg (Real.sqrt_nonneg _), w.2.2, mul_one] at hpos
    have hn : 0 < ‖w.1.val‖ := norm_pos_iff.2 hw
    have hlt : handleRadius D < Real.sqrt (handleRadius D ^ 2 + ‖w.1.val‖ ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith)
    have hle : handleRadius D * ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ≤ handleRadius D :=
      mul_le_of_le_one_right hr.le p.2.2
    linarith
  · intro p
    rw [closedHandle_value D p]
    have hy1 : ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2 ≤ 1 := by
      have := p.2.2; nlinarith [norm_nonneg (p.2 : EuclideanSpace ℝ (Fin (n-k)))]
    have hhpos : 0 < handleHeight D := by rw [hh]; positivity
    constructor
    · intro h
      have hX := sq_nonneg ‖(p.1 : EuclideanSpace ℝ (Fin k))‖
      have hY := sq_nonneg ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖
      have key : (2 * handleHeight D + handleRadius D ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2) *
          ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 +
          handleRadius D ^ 2 * (1 - ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2) = 0 := by linarith
      have t1 : 0 ≤ (2 * handleHeight D + handleRadius D ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2) *
          ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 := mul_nonneg (by positivity) hX
      have t2 : 0 ≤ handleRadius D ^ 2 * (1 - ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2) :=
        mul_nonneg (by positivity) (by linarith)
      have e1 : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 0 := by
        have h0 : (2 * handleHeight D + handleRadius D ^ 2 * ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2) *
            ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 0 := by linarith
        rcases mul_eq_zero.1 h0 with h0 | h0
        · exfalso; nlinarith
        · exact h0
      have e2 : ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2 = 1 := by
        have h0 : handleRadius D ^ 2 * (1 - ‖(p.2 : EuclideanSpace ℝ (Fin (n-k)))‖ ^ 2) = 0 := by linarith
        rcases mul_eq_zero.1 h0 with h0 | h0
        · exfalso; nlinarith
        · linarith
      refine ⟨norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e1), ?_⟩
      have hn := norm_nonneg (p.2 : EuclideanSpace ℝ (Fin (n-k)))
      nlinarith
    · rintro ⟨hx, hy⟩
      rw [hx, hy, norm_zero]
      ring

end Poincare4D.SingleCrossingThickOverlap

#print axioms Poincare4D.SingleCrossingThickOverlap.domeLeafTarget_holds
#print axioms Poincare4D.SingleCrossingThickOverlap.beltGapTarget_holds
