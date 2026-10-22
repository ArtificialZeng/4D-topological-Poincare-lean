import IncomingQuotient

/-!
# CL-ACTUAL-EXPLICIT-INCOMING-SEAM-ATLAS: the depth-0↔1 outside-arc seam chart

This is the ORIGINAL outside-arc seam chart of `SeamChart.lean`, with every depth index lowered by one. For a depth-one
vertex `w`, the parent is the root `(T.children 0 w).1`, the generator is `(T.children 0 w).2`, and the attaching
radius is `seamDelta T w = radius (T.sign 0 _) (T.children 0 w).2`. On `seamSrc δ (1/16)`:
- **Child half** (`Im x ≥ 0`): the ORIGINAL outside point of block `w` at
  `childCoord = ((R − Im x)·e(Re x), e(Re x)^m (normalRadius/δ) ζ)`, with `m = correction (T.sign 1 w)`.
- **Parent half** (`Im x ≤ 0`): the ORIGINAL outside point of the root at `parentCoord`.
- **Seam** (`Im x = 0`): the halves agree by the ORIGINAL `Edge.seam 0 w`, through `cm_seamPoint` and
  `eam_seamPoint` (which consume `outsideArcFormula_holds`).

The open embedding, values, transitions and coverage are proved exactly as at depth 1↔2, using the depth-0↔1
`isOpen_seam_blockUnion` of `IncomingQuotient`. Unlike depth 1↔2, the range is NOT claimed off the low spine. The
normal-zero circle is the ORIGINAL attaching core: the spine meets the chart there, and the atlas restricts sources
to the complement of the closed spine.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas.Incoming

open Set Metric Function Topology
open scoped ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree (nodeBlock region)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)
open BoundaryPeriodicOutside (gamma)

section chart

variable (T : LevelTree) (w : Vertex T 1)

/-- The ORIGINAL attaching radius of the depth-one vertex `w` in the root. -/
def seamDelta : ℝ :=
  ExplicitFiniteGeneratorTubes.radius (T.sign 0 (T.children 0 w).1) (T.children 0 w).2

theorem seamDelta_pos : 0 < seamDelta T w := ExplicitFiniteGeneratorTubes.radius_pos _ _

theorem seamDelta_lt : seamDelta T w < 1 / 16 := seamRadius_lt _ _ _

theorem seamDelta_lt_outsideWidth : seamDelta T w < BoundaryPeriodicFamily.outsideWidth :=
  seamRadius_lt_outsideWidth _ _

/-- The parent half as an ORIGINAL outside point of block `v`. -/
def parentOut (q : ℂ × ℂ) (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : q.1.im ≤ 0) :
    FiniteKinkPorts.Outside (T.kinkCount 0 (T.children 0 w).1) :=
  (⟨(parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2 q).1,
      (parent_base_free (T.children 0 w).2 (seamSrc_facts (seamDelta_lt T w) hq).1
        (((seamSrc_facts (seamDelta_lt T w) hq).2.2.2.1).trans (seamDelta_lt_outsideWidth T w))
        (seamSrc_facts (seamDelta_lt T w) hq).2.2.2.2.1).1⟩,
    ⟨(parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2 q).2, by
      rw [mem_closedBall_zero_iff]
      change ‖(normalRadius + q.1.im) • expI _‖ ≤ normalRadius
      rw [norm_smul, norm_expI, mul_one, Real.norm_of_nonneg (seamSrc_facts (seamDelta_lt T w) hq).2.2.2.2.2.le]
      linarith⟩)

/-- The child half as an ORIGINAL outside point of block `w`. -/
def childOut (q : ℂ × ℂ) (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : 0 ≤ q.1.im) :
    FiniteKinkPorts.Outside (T.kinkCount 1 w) :=
  (⟨(childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) q).1,
      (child_base_mem (T.kinkCount 1 w) him (abs_lt.mp (seamSrc_facts (seamDelta_lt T w) hq).2.2.1).2).1⟩,
    ⟨(childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) q).2, by
      rw [mem_closedBall_zero_iff]
      change ‖eArg q.1.re ^ _ * ((normalRadius / seamDelta T w) • q.2)‖ ≤ normalRadius
      rw [norm_mul, norm_zpow, norm_eArg, one_zpow, one_mul, norm_smul,
        Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le]
      have := hq.2.2.2
      calc normalRadius / seamDelta T w * ‖q.2‖ ≤ normalRadius / seamDelta T w * seamDelta T w :=
            mul_le_mul_of_nonneg_left this.le (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le
        _ = normalRadius := div_mul_cancel₀ _ (seamDelta_pos T w).ne'⟩)

/-- **The crossing seam chart over the outside arc.** -/
def seamChart (q : seamSrc (seamDelta T w) seamEps) : BlockUnion T :=
  if h : 0 ≤ (q : ℂ × ℂ).1.im then
    blockIn T 1 w (FiniteKinkPlumbing.outsideInclusion (T.sign 1 w) (childOut T w q q.2 h))
  else
    blockIn T 0 (T.children 0 w).1
      (FiniteKinkPlumbing.outsideInclusion (T.sign 0 (T.children 0 w).1) (parentOut T w q q.2 (not_le.mp h).le))

end chart

section seam

variable (T : LevelTree) (w : Vertex T 1)

/-- The corrected-mark parameter of a seam-chart point. -/
def seamPoint (q : ℂ × ℂ) (hq : q ∈ seamSrc (seamDelta T w) seamEps) : FiniteKinkPorts.OuterTorus (T.kinkCount 1 w) :=
  ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 1 w)).symm ((q.1.re : ℝ) : loopCircle),
    ⟨(normalRadius / seamDelta T w) • q.2, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le]
      calc normalRadius / seamDelta T w * ‖q.2‖ ≤ normalRadius / seamDelta T w * seamDelta T w :=
            mul_le_mul_of_nonneg_left hq.2.2.2.le (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le
        _ = normalRadius := div_mul_cancel₀ _ (seamDelta_pos T w).ne'⟩)

theorem cm_seamPoint {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : q.1.im = 0) :
    cmW T w (seamPoint T w q hq) =
      FiniteKinkPlumbing.outsideInclusion (T.sign 1 w) (childOut T w q hq him.ge) := by
  change FiniteKinkPlumbing.outsideInclusion (T.sign 1 w)
    (FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist (T.sign 1 w) (seamPoint T w q hq))) = _
  congr 1
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change ((FiniteCorrectedOuterMark.markingTwist (T.sign 1 w) (seamPoint T w q hq)).1 : Plane) =
      (outerRadius (T.kinkCount 1 w) - q.1.im) • eArg q.1.re
    rw [FiniteCorrectedOuterMark.markingTwist_base, him, sub_zero]
    change ((FiniteOuterCoordinates.circleCoordinate _).symm ((q.1.re : ℝ) : loopCircle) : Plane) = _
    rw [FiniteOuterCoordinates.circleCoordinate_symm_coe, phase_eq_eArg]
  · change ((FiniteCorrectedOuterMark.markingTwist (T.sign 1 w) (seamPoint T w q hq)).2 : Plane) =
      eArg q.1.re ^ FiniteCorrectedOuterMark.correction (T.sign 1 w) * ((normalRadius / seamDelta T w) • q.2)
    rw [FiniteCorrectedOuterMark.markingTwist_normal]
    change ((FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate _
      ((FiniteOuterCoordinates.circleCoordinate _).symm ((q.1.re : ℝ) : loopCircle))) ^ _ : Circle) : ℂ) * _ = _
    rw [Homeomorph.apply_symm_apply, Circle.coe_zpow]
    congr 2
    exact phase_eq_eArg q.1.re

theorem eam_seamPoint {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : q.1.im = 0) :
    eamW T w (seamPoint T w q hq) =
      FiniteKinkPlumbing.outsideInclusion (T.sign 0 (T.children 0 w).1) (parentOut T w q hq him.le) := by
  have hδ := seamDelta_pos T w
  have hnR : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  obtain ⟨o, ho, hco⟩ := outsideArcFormula_holds _ (T.sign 0 (T.children 0 w).1) (fun _ => T.kinkCount 1 w)
    (T.children 0 w).2 q.1.re ⟨hq.1.le, hq.2.1.le⟩ (seamPoint T w q hq).2
  change eamW T w (seamPoint T w q hq) = _ at ho
  rw [ho]
  congr 1
  have hq1 : q.1 = ((q.1.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
  have hback : (ExplicitFiniteGeneratorTubes.radius (T.sign 0 (T.children 0 w).1) (T.children 0 w).2 / normalRadius) •
      (((seamPoint T w q hq).2 : closedBall (0 : ℂ) normalRadius) : ℂ) = q.2 := by
    change (seamDelta T w / normalRadius) • ((normalRadius / seamDelta T w) • q.2) = q.2
    rw [smul_smul, div_mul_div_cancel₀ hnR.ne', div_self hδ.ne', one_smul]
  rw [hback] at hco
  have hp : parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2 q =
      parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2 (((q.1.re : ℝ) : ℂ), q.2) := by
    conv_lhs => rw [show q = (q.1, q.2) from rfl, hq1]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact (congrArg Prod.fst hco).trans (congrArg Prod.fst hp).symm
  · exact (congrArg Prod.snd hco).trans (congrArg Prod.snd hp).symm

theorem seam_agree {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : q.1.im = 0) :
    blockIn T 1 w (FiniteKinkPlumbing.outsideInclusion (T.sign 1 w) (childOut T w q hq him.ge)) =
      blockIn T 0 (T.children 0 w).1
        (FiniteKinkPlumbing.outsideInclusion (T.sign 0 (T.children 0 w).1) (parentOut T w q hq him.le)) := by
  rw [← cm_seamPoint T w hq him, ← eam_seamPoint T w hq him]
  exact (Quotient.sound (Relation.EqvGen.rel _ _
    (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam 0 w (seamPoint T w q hq)))).symm

end seam

section props

variable (T : LevelTree) (w : Vertex T 1)

theorem seamChart_child (q : seamSrc (seamDelta T w) seamEps) (h : 0 ≤ (q : ℂ × ℂ).1.im) :
    seamChart T w q = blockIn T 1 w (FiniteKinkPlumbing.outsideInclusion (T.sign 1 w) (childOut T w q q.2 h)) :=
  dite_eq_left h

theorem seamChart_parent (q : seamSrc (seamDelta T w) seamEps) (h : (q : ℂ × ℂ).1.im ≤ 0) :
    seamChart T w q = blockIn T 0 (T.children 0 w).1
      (FiniteKinkPlumbing.outsideInclusion (T.sign 0 (T.children 0 w).1) (parentOut T w q q.2 h)) := by
  by_cases h0 : 0 ≤ (q : ℂ × ℂ).1.im
  · rw [seamChart_child T w q h0]
    exact seam_agree T w q.2 (le_antisymm h h0)
  · exact dite_eq_right h0

theorem continuous_parentOut_coords : Continuous (parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2) :=
  (contDiff_parentCoord _ _).continuous

theorem continuous_seamChart : Continuous (seamChart T w) := by
  let s₁ : Set (seamSrc (seamDelta T w) seamEps) := {q | 0 ≤ (q : ℂ × ℂ).1.im}
  let s₂ : Set (seamSrc (seamDelta T w) seamEps) := {q | (q : ℂ × ℂ).1.im ≤ 0}
  have him : Continuous fun q : seamSrc (seamDelta T w) seamEps => (q : ℂ × ℂ).1.im :=
    contDiff_im_fst.continuous.comp continuous_subtype_val
  have hs₁ : IsClosed s₁ := isClosed_le continuous_const him
  have hs₂ : IsClosed s₂ := isClosed_le him continuous_const
  have hc := (contDiff_childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w))
    (seamDelta T w)).continuous
  have hp := continuous_parentOut_coords T w
  have h₁ : ContinuousOn (seamChart T w) s₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : s₁.domRestrict (seamChart T w) = fun q : s₁ => blockIn T 1 w (FiniteKinkPlumbing.outsideInclusion (T.sign 1 w)
        (childOut T w q.1 q.1.2 q.2)) := by
      funext q; exact seamChart_child T w q.1 q.2
    rw [this]
    refine (blockIn T 1 w).continuous.comp ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).continuous.comp ?_)
    exact (((continuous_fst.comp hc).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
      (((continuous_snd.comp hc).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
  have h₂ : ContinuousOn (seamChart T w) s₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : s₂.domRestrict (seamChart T w) = fun q : s₂ => blockIn T 0 (T.children 0 w).1
        (FiniteKinkPlumbing.outsideInclusion (T.sign 0 (T.children 0 w).1) (parentOut T w q.1 q.1.2 q.2)) := by
      funext q; exact seamChart_parent T w q.1 q.2
    rw [this]
    refine (blockIn T 0 _).continuous.comp ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).continuous.comp ?_)
    exact (((continuous_fst.comp hp).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
      (((continuous_snd.comp hp).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
  have hu : s₁ ∪ s₂ = univ := eq_univ_of_forall fun q => (le_total 0 ((q : ℂ × ℂ).1.im) : _)
  rw [← continuousOn_univ, ← hu]
  exact h₁.union_of_isClosed h₂ hs₁ hs₂

/-- A parent point with negative normal depth is off the physical boundary. -/
theorem parentOut_not_boundary {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : q.1.im < 0) :
    FiniteKinkPlumbing.outsideInclusion (T.sign 0 (T.children 0 w).1) (parentOut T w q hq him.le) ∉
      FiniteKinkBoundary.boundarySet _ := by
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff]
  have hf := seamSrc_facts (seamDelta_lt T w) hq
  have hfree := (parent_base_free (T.children 0 w).2 hf.1 (hf.2.2.2.1.trans (seamDelta_lt_outsideWidth T w))
    hf.2.2.2.2.1).2
  rintro (h | h)
  · exact absurd h (ne_of_lt hfree.1)
  · change ‖(normalRadius + q.1.im) • expI _‖ = normalRadius at h
    rw [norm_smul, norm_expI, mul_one, Real.norm_of_nonneg hf.2.2.2.2.2.le] at h
    linarith

/-- A child point with positive depth is off the physical boundary. -/
theorem childOut_not_boundary {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : 0 < q.1.im) :
    FiniteKinkPlumbing.outsideInclusion (T.sign 1 w) (childOut T w q hq him.le) ∉ FiniteKinkBoundary.boundarySet _ := by
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff]
  have hf := seamSrc_facts (seamDelta_lt T w) hq
  have hfree := (child_base_mem (T.kinkCount 1 w) him.le (abs_lt.mp hf.2.2.1).2 (re := q.1.re)).2 him
  rintro (h | h)
  · exact absurd h (ne_of_lt hfree.1)
  · change ‖eArg q.1.re ^ _ * ((normalRadius / seamDelta T w) • q.2)‖ = normalRadius at h
    rw [norm_mul, norm_zpow, norm_eArg, one_zpow, one_mul, norm_smul,
      Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le] at h
    have h4 := hq.2.2.2
    have : normalRadius / seamDelta T w * ‖q.2‖ < normalRadius / seamDelta T w * seamDelta T w :=
      mul_lt_mul_of_pos_left h4 (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w))
    rw [div_mul_cancel₀ _ (seamDelta_pos T w).ne'] at this
    linarith

theorem injective_seamChart : Injective (seamChart T w) := by
  have hδ := seamDelta_pos T w
  intro q q' hqq
  -- the three cases
  have key : ∀ (q : seamSrc (seamDelta T w) seamEps) (q' : seamSrc (seamDelta T w) seamEps), 0 ≤ (q : ℂ × ℂ).1.im →
      (q' : ℂ × ℂ).1.im < 0 → seamChart T w q ≠ seamChart T w q' := by
    intro q q' hq hq' he
    rw [seamChart_child T w q hq, seamChart_parent T w q' hq'.le] at he
    rw [blockIn_eq_iff] at he
    obtain ⟨a, ha, -⟩ := (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 0 w _ _).mp he.symm
    apply parentOut_not_boundary T w q'.2 hq'
    rw [ha]
    exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary (T.sign 0 (T.children 0 w).1)
      (fun _ => T.kinkCount 1 w) (T.children 0 w).2 a
  by_cases hq : 0 ≤ (q : ℂ × ℂ).1.im <;> by_cases hq' : 0 ≤ (q' : ℂ × ℂ).1.im
  · rw [seamChart_child T w q hq, seamChart_child T w q' hq'] at hqq
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 1 w).injective hqq
    have h2 := outsideCoords_eq ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).injective h1)
    have h3 : childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) q =
        childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) q' := h2
    have hf := seamSrc_facts (seamDelta_lt T w) q.2
    have hf' := seamSrc_facts (seamDelta_lt T w) q'.2
    have hR : ∀ x : ℝ, |x| < 1 / 16 → x < outerRadius (T.kinkCount 1 w) := by
      intro x hx
      have : (4 : ℝ) ≤ outerRadius (T.kinkCount 1 w) := by
        unfold outerRadius; have : (0 : ℝ) ≤ (T.kinkCount 1 w : ℝ) := Nat.cast_nonneg _; linarith
      linarith [(abs_lt.mp hx).2]
    apply Subtype.ext
    rw [← childInv_childCoord _ _ hδ hf.2.1 (hR _ hf.2.2.1), h3, childInv_childCoord _ _ hδ hf'.2.1 (hR _ hf'.2.2.1)]
  · exact absurd hqq (key q q' hq (not_le.mp hq'))
  · exact absurd hqq.symm (key q' q hq' (not_le.mp hq))
  · rw [seamChart_parent T w q (not_le.mp hq).le, seamChart_parent T w q' (not_le.mp hq').le] at hqq
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 0 _).injective hqq
    have h2 := outsideCoords_eq ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).injective h1)
    exact Subtype.ext (parentCoord_injOn (T.sign 0 (T.children 0 w).1) (T.children 0 w).2
      (by norm_num [seamEps, normalRadius]) ⟨q.2, (not_le.mp hq).le⟩ ⟨q'.2, (not_le.mp hq').le⟩ h2)

end props

section openness

variable (T : LevelTree) (w : Vertex T 1)

theorem parentCoord_invertible_on {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) :
    (fderiv ℝ (parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2) q).IsInvertible := by
  have hf := seamSrc_facts (seamDelta_lt T w) hq
  exact fderiv_parentCoord_isInvertible _ _ ⟨hf.2.1.1.le, hf.2.1.2.le⟩ (hf.2.2.2.1.trans (seamDelta_lt T w)) hf.2.2.2.2.2

theorem childCoord_image_eq {W' : Set (ℂ × ℂ)} (hW : W' ⊆ seamSrc (seamDelta T w) seamEps) :
    childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) '' W' =
      childDom ∩ childInv (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) ⁻¹' W' := by
  have hδ := seamDelta_pos T w
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hf := seamSrc_facts (seamDelta_lt T w) (hW hq)
    have hR : q.1.im < outerRadius (T.kinkCount 1 w) := by
      have : (4 : ℝ) ≤ outerRadius (T.kinkCount 1 w) := by
        unfold outerRadius; have : (0 : ℝ) ≤ (T.kinkCount 1 w : ℝ) := Nat.cast_nonneg _; linarith
      linarith [(abs_lt.mp hf.2.2.1).2]
    refine ⟨?_, by rw [mem_preimage, childInv_childCoord _ _ hδ hf.2.1 hR]; exact hq⟩
    -- the base lies in the slit plane: its imaginary part is negative
    change (childCoord _ _ _ q).1 ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff]
    right
    have hpos : 0 < outerRadius (T.kinkCount 1 w) - q.1.im := by linarith
    have hb : (childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) q).1.im =
        (outerRadius (T.kinkCount 1 w) - q.1.im) * Real.sin (2 * Real.pi * q.1.re) := by
      change ((outerRadius (T.kinkCount 1 w) - q.1.im) • eArg q.1.re).im = _
      rw [Complex.smul_im, eArg_eq, Complex.exp_ofReal_mul_I_im, smul_eq_mul]
    rw [hb]
    have hs : Real.sin (2 * Real.pi * q.1.re) < 0 := by
      have hπ := Real.pi_pos
      have h1 : Real.sin (2 * Real.pi * q.1.re) = -Real.sin (2 * Real.pi - 2 * Real.pi * q.1.re) := by
        rw [Real.sin_two_pi_sub]; ring
      rw [h1, neg_lt_zero]
      apply Real.sin_pos_of_pos_of_lt_pi
      · nlinarith [hf.2.1.2]
      · nlinarith [hf.2.1.1]
    exact (mul_neg_of_pos_of_neg hpos hs).ne
  · rintro ⟨hy, hyW⟩
    exact ⟨_, hyW, childCoord_childInv _ _ hδ hy⟩

theorem isOpen_childCoord_image {W' : Set (ℂ × ℂ)} (hW : W' ⊆ seamSrc (seamDelta T w) seamEps) (hWo : IsOpen W') :
    IsOpen (childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) '' W') := by
  rw [childCoord_image_eq T w hW]
  exact (contDiffOn_childInv _ _ _).continuousOn.isOpen_inter_preimage isOpen_childDom hWo

/-- Points of the two halves avoid every port: no patch point equals them. -/
theorem parentOut_ne_cell {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : q.1.im ≤ 0)
    (j : Fin (T.kinkCount 0 (T.children 0 w).1)) (p : GlobalSelfPlumbing.LocalPatch (T.sign 0 (T.children 0 w).1 j)) :
    FiniteKinkPlumbing.outsideInclusion (T.sign 0 (T.children 0 w).1) (parentOut T w q hq him) ≠
      FiniteKinkPlumbing.localInclusion (T.sign 0 (T.children 0 w).1) j p := by
  intro h
  obtain ⟨b, hb⟩ := lower_eq_cell _ j p _ h
  have hf := seamSrc_facts (seamDelta_lt T w) hq
  have hfree := (parent_base_free (T.children 0 w).2 hf.1 (hf.2.2.2.1.trans (seamDelta_lt_outsideWidth T w))
    hf.2.2.2.2.1).2
  exact absurd hb (ne_of_gt (hfree.2 (j, b)))

theorem childOut_ne_cell {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : 0 ≤ q.1.im)
    (j : Fin (T.kinkCount 1 w)) (p : GlobalSelfPlumbing.LocalPatch (T.sign 1 w j)) :
    FiniteKinkPlumbing.outsideInclusion (T.sign 1 w) (childOut T w q hq him) ≠
      FiniteKinkPlumbing.localInclusion (T.sign 1 w) j p := by
  intro h
  obtain ⟨b, hb⟩ := lower_eq_cell _ j p _ h
  have hf := seamSrc_facts (seamDelta_lt T w) hq
  have hR : (4 : ℝ) ≤ outerRadius (T.kinkCount 1 w) := by
    unfold outerRadius; have : (0 : ℝ) ≤ (T.kinkCount 1 w : ℝ) := Nat.cast_nonneg _; linarith
  have hn : ‖(outerRadius (T.kinkCount 1 w) - q.1.im) • eArg q.1.re‖ = outerRadius (T.kinkCount 1 w) - q.1.im := by
    rw [norm_smul, norm_eArg, mul_one, Real.norm_of_nonneg (by linarith [(abs_lt.mp hf.2.2.1).2])]
  have hc := FiniteKinkPorts.norm_center_le (j, b)
  have := norm_sub_norm_le ((outerRadius (T.kinkCount 1 w) - q.1.im) • eArg q.1.re) (center (j, b))
  rw [hn, ← dist_eq_norm] at this
  change dist ((outerRadius (T.kinkCount 1 w) - q.1.im) • eArg q.1.re) (center (j, b)) = portRadius at hb
  rw [hb] at this
  have hRv : outerRadius (T.kinkCount 1 w) = 4 * ((T.kinkCount 1 w : ℝ) + 1) := rfl
  have hpr : portRadius = 1 / 4 := rfl
  rw [hpr] at this
  linarith [(abs_lt.mp hf.2.2.1).2]

end openness

section openMap

open DifferentialGeometry.Topology (adjunctionMk isQuotientMap_adjunctionMk)

variable (T : LevelTree) (w : Vertex T 1)

theorem isOpenMap_seamChart : IsOpenMap (seamChart T w) := by
  intro V hV
  obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.mp hV
  set W' := V' ∩ seamSrc (seamDelta T w) seamEps with hW'
  have hWo : IsOpen W' := hV'.inter (isOpen_seamSrc _ _)
  have hWS : W' ⊆ seamSrc (seamDelta T w) seamEps := inter_subset_right
  have hδ := seamDelta_pos T w
  -- the outside-point sets of the two halves
  let XA : Set (FiniteKinkPorts.Outside (T.kinkCount 0 (T.children 0 w).1)) :=
    {o | ((o.1 : ℂ), (o.2 : ℂ)) ∈ parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2 '' W'}
  let XB : Set (FiniteKinkPorts.Outside (T.kinkCount 1 w)) :=
    {o | ((o.1 : ℂ), (o.2 : ℂ)) ∈ childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w))
      (seamDelta T w) '' W'}
  have hcoords : ∀ {n : ℕ}, Continuous fun o : FiniteKinkPorts.Outside n => ((o.1 : ℂ), (o.2 : ℂ)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hXA : IsOpen XA := hcoords.isOpen_preimage _
    ((ift_package (contDiff_parentCoord _ _) (fun a ha => parentCoord_invertible_on T w ha)).1 W' hWS hWo)
  have hXB : IsOpen XB := hcoords.isOpen_preimage _ (isOpen_childCoord_image T w hWS hWo)
  -- every point of XA is a parentOut point, of XB a childOut point
  have hXA_char : ∀ o ∈ XA, ∃ q, ∃ hq : q ∈ W', ∃ him : q.1.im ≤ 0, o = parentOut T w q (hWS hq) him := by
    rintro o ⟨q, hq, hc⟩
    have hf := seamSrc_facts (seamDelta_lt T w) (hWS hq)
    have hnorm : ‖(o.2 : ℂ)‖ = normalRadius + q.1.im := by
      have h2 : (o.2 : ℂ) = (parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2 q).2 :=
        (congrArg Prod.snd hc).symm
      rw [h2]
      change ‖(normalRadius + q.1.im) • expI _‖ = _
      rw [norm_smul, norm_expI, mul_one, Real.norm_of_nonneg hf.2.2.2.2.2.le]
    have him : q.1.im ≤ 0 := by have := mem_closedBall_zero_iff.mp o.2.2; linarith
    exact ⟨q, hq, him, Prod.ext (Subtype.ext (congrArg Prod.fst hc).symm) (Subtype.ext (congrArg Prod.snd hc).symm)⟩
  have hXB_char : ∀ o ∈ XB, ∃ q, ∃ hq : q ∈ W', ∃ him : 0 ≤ q.1.im, o = childOut T w q (hWS hq) him := by
    rintro o ⟨q, hq, hc⟩
    have hf := seamSrc_facts (seamDelta_lt T w) (hWS hq)
    have hR : (4 : ℝ) ≤ outerRadius (T.kinkCount 1 w) := by
      unfold outerRadius; have : (0 : ℝ) ≤ (T.kinkCount 1 w : ℝ) := Nat.cast_nonneg _; linarith
    have hnorm : ‖(o.1 : ℂ)‖ = outerRadius (T.kinkCount 1 w) - q.1.im := by
      have h1 : (o.1 : ℂ) = (childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w))
          (seamDelta T w) q).1 := (congrArg Prod.fst hc).symm
      rw [h1]
      change ‖(outerRadius (T.kinkCount 1 w) - q.1.im) • eArg q.1.re‖ = _
      rw [norm_smul, norm_eArg, mul_one, Real.norm_of_nonneg (by linarith [(abs_lt.mp hf.2.2.1).2])]
    have him : 0 ≤ q.1.im := by have := mem_closedBall_zero_iff.mp o.1.2.1; linarith
    exact ⟨q, hq, him, Prod.ext (Subtype.ext (congrArg Prod.fst hc).symm) (Subtype.ext (congrArg Prod.snd hc).symm)⟩
  set A := FiniteKinkPlumbing.outsideInclusion (T.sign 0 (T.children 0 w).1) '' XA with hAdef
  set B := FiniteKinkPlumbing.outsideInclusion (T.sign 1 w) '' XB with hBdef
  have hA : IsOpen A := isOpen_outside_set _ XA hXA fun j p o ho => by
    obtain ⟨q, hq, him, rfl⟩ := hXA_char o ho
    exact parentOut_ne_cell T w (hWS hq) him j p
  have hB : IsOpen B := isOpen_outside_set _ XB hXB fun j p o ho => by
    obtain ⟨q, hq, him, rfl⟩ := hXB_char o ho
    exact childOut_ne_cell T w (hWS hq) him j p
  have hmemA : ∀ q (hq : q ∈ W') (him : q.1.im ≤ 0),
      FiniteKinkPlumbing.outsideInclusion _ (parentOut T w q (hWS hq) him) ∈ A :=
    fun q hq him => ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  have hmemB : ∀ q (hq : q ∈ W') (him : 0 ≤ q.1.im),
      FiniteKinkPlumbing.outsideInclusion _ (childOut T w q (hWS hq) him) ∈ B :=
    fun q hq him => ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  have hAb : ∀ x ∈ A, x ∉ FiniteKinkBoundary.boundarySet _ ∨ ∃ a, x = eamW T w a ∧ cmW T w a ∈ B := by
    rintro x ⟨o, ho, rfl⟩
    obtain ⟨q, hq, him, rfl⟩ := hXA_char o ho
    rcases him.lt_or_eq with hlt | heq
    · exact Or.inl (parentOut_not_boundary T w (hWS hq) hlt)
    · refine Or.inr ⟨seamPoint T w q (hWS hq), (eam_seamPoint T w (hWS hq) heq).symm, ?_⟩
      rw [cm_seamPoint T w (hWS hq) heq]
      exact hmemB q hq heq.ge
  have hBb : ∀ y ∈ B, y ∉ FiniteKinkBoundary.boundarySet _ ∨ ∃ a, y = cmW T w a ∧ eamW T w a ∈ A := by
    rintro y ⟨o, ho, rfl⟩
    obtain ⟨q, hq, him, rfl⟩ := hXB_char o ho
    rcases him.lt_or_eq with hlt | heq
    · exact Or.inl (childOut_not_boundary T w (hWS hq) hlt)
    · refine Or.inr ⟨seamPoint T w q (hWS hq), (cm_seamPoint T w (hWS hq) heq.symm).symm, ?_⟩
      rw [eam_seamPoint T w (hWS hq) heq.symm]
      exact hmemA q hq heq.symm.le
  have himage : seamChart T w '' (Subtype.val ⁻¹' V') =
      blockIn T 0 (T.children 0 w).1 '' A ∪ blockIn T 1 w '' B := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqW : (q : ℂ × ℂ) ∈ W' := ⟨hq, q.2⟩
      by_cases h0 : 0 ≤ (q : ℂ × ℂ).1.im
      · rw [seamChart_child T w q h0]
        exact Or.inr ⟨_, hmemB _ hqW h0, rfl⟩
      · rw [seamChart_parent T w q (not_le.mp h0).le]
        exact Or.inl ⟨_, hmemA _ hqW (not_le.mp h0).le, rfl⟩
    · rintro (⟨x, ⟨o, ho, rfl⟩, rfl⟩ | ⟨y, ⟨o, ho, rfl⟩, rfl⟩)
      · obtain ⟨q, hq, him, rfl⟩ := hXA_char o ho
        exact ⟨⟨q, hWS hq⟩, hq.1, seamChart_parent T w ⟨q, hWS hq⟩ him⟩
      · obtain ⟨q, hq, him, rfl⟩ := hXB_char o ho
        exact ⟨⟨q, hWS hq⟩, hq.1, seamChart_child T w ⟨q, hWS hq⟩ him⟩
  rw [himage]
  exact isOpen_seam_blockUnion T w A B hA hB hAb hBb

theorem isOpenEmbedding_seamChart : IsOpenEmbedding (seamChart T w) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_seamChart T w) (injective_seamChart T w)
    (isOpenMap_seamChart T w)

end openMap

section final

variable (T : LevelTree) (w : Vertex T 1)

theorem parentOut_normal_norm {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : q.1.im ≤ 0) :
    ‖((parentOut T w q hq him).2 : Plane)‖ = normalRadius + q.1.im := by
  change ‖(normalRadius + q.1.im) • expI _‖ = _
  rw [norm_smul, norm_expI, mul_one, Real.norm_of_nonneg (seamSrc_facts (seamDelta_lt T w) hq).2.2.2.2.2.le]

/-- Parent half value: the ORIGINAL outside chart of block `v` at `parentCoord`. -/
theorem seamChart_parent_value (q : seamSrc (seamDelta T w) seamEps) (him : (q : ℂ × ℂ).1.im < 0) :
    ∃ h : parentCoord (T.sign 0 (T.children 0 w).1) (T.children 0 w).2 q ∈
        FiniteNormalGerms.outsideSource (T.kinkCount 0 (T.children 0 w).1),
      seamChart T w q = blockIn T 0 (T.children 0 w).1
        (FiniteNormalGerms.outsideChart (T.sign 0 (T.children 0 w).1) ⟨_, h⟩) := by
  have hf := seamSrc_facts (seamDelta_lt T w) q.2
  refine ⟨⟨(parent_base_free (T.children 0 w).2 hf.1 (hf.2.2.2.1.trans (seamDelta_lt_outsideWidth T w))
      hf.2.2.2.2.1).2, ?_⟩, ?_⟩
  · have hn := parentOut_normal_norm T w q.2 him.le
    change ‖((parentOut T w q q.2 him.le).2 : Plane)‖ < normalRadius
    rw [hn]
    linarith
  · rw [seamChart_parent T w q him.le]
    rfl

/-- Child half value: the ORIGINAL outside chart of block `w` at `childCoord`. -/
theorem seamChart_child_value (q : seamSrc (seamDelta T w) seamEps) (him : 0 < (q : ℂ × ℂ).1.im) :
    ∃ h : childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (seamDelta T w) q ∈
        FiniteNormalGerms.outsideSource (T.kinkCount 1 w),
      seamChart T w q = blockIn T 1 w (FiniteNormalGerms.outsideChart (T.sign 1 w) ⟨_, h⟩) := by
  have hf := seamSrc_facts (seamDelta_lt T w) q.2
  have hδ := seamDelta_pos T w
  refine ⟨⟨(child_base_mem (T.kinkCount 1 w) him.le (abs_lt.mp hf.2.2.1).2 (re := (q : ℂ × ℂ).1.re)).2 him, ?_⟩, ?_⟩
  · change ‖eArg (q : ℂ × ℂ).1.re ^ _ * ((normalRadius / seamDelta T w) • (q : ℂ × ℂ).2)‖ < normalRadius
    rw [norm_mul, norm_zpow, norm_eArg, one_zpow, one_mul, norm_smul,
      Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) hδ).le]
    have h4 := q.2.2.2.2
    have : normalRadius / seamDelta T w * ‖(q : ℂ × ℂ).2‖ < normalRadius / seamDelta T w * seamDelta T w :=
      mul_lt_mul_of_pos_left h4 (div_pos (by norm_num [normalRadius]) hδ)
    rwa [div_mul_cancel₀ _ hδ.ne'] at this
  · rw [seamChart_child T w q him.le]
    rfl

/-- Seam value: the ORIGINAL corrected mark of `w`. -/
theorem seamChart_seam_value (q : seamSrc (seamDelta T w) seamEps) (him : (q : ℂ × ℂ).1.im = 0) :
    ∃ a : FiniteKinkPorts.OuterTorus (T.kinkCount 1 w),
      a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 1 w)).symm (((q : ℂ × ℂ).1.re : ℝ) : loopCircle) ∧
      (a.2 : ℂ) = (normalRadius / seamDelta T w) • (q : ℂ × ℂ).2 ∧
      seamChart T w q = blockIn T 1 w (FiniteCorrectedOuterMark.correctedMark (T.sign 1 w) a) :=
  ⟨seamPoint T w q q.2, rfl, rfl,
    (seamChart_child T w q him.ge).trans (congrArg (blockIn T 1 w) (cm_seamPoint T w q.2 him).symm)⟩

/-- Coverage of every interior seam point over the open outside arc. -/
theorem seamChart_cover (a : FiniteKinkPorts.OuterTorus (T.kinkCount 1 w)) (ha : ‖(a.2 : ℂ)‖ < normalRadius)
    (hτ : ∃ τ ∈ Ioo (1 / 2 : ℝ) 1,
      a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 1 w)).symm (τ : loopCircle)) :
    blockIn T 1 w (FiniteCorrectedOuterMark.correctedMark (T.sign 1 w) a) ∈ range (seamChart T w) := by
  obtain ⟨τ, hτ, hae⟩ := hτ
  have hδ := seamDelta_pos T w
  have hnR : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  have hq : ((τ : ℂ), (seamDelta T w / normalRadius) • (a.2 : ℂ)) ∈ seamSrc (seamDelta T w) seamEps := by
    refine ⟨by simpa using hτ.1, by simpa using hτ.2, by simp [seamEps], ?_⟩
    change ‖(seamDelta T w / normalRadius) • (a.2 : ℂ)‖ < seamDelta T w
    rw [norm_smul, Real.norm_of_nonneg (div_pos hδ hnR).le]
    calc seamDelta T w / normalRadius * ‖(a.2 : ℂ)‖ < seamDelta T w / normalRadius * normalRadius :=
          mul_lt_mul_of_pos_left ha (div_pos hδ hnR)
      _ = seamDelta T w := div_mul_cancel₀ _ hnR.ne'
  have him : ((τ : ℂ), (seamDelta T w / normalRadius) • (a.2 : ℂ)).1.im = 0 := Complex.ofReal_im τ
  have hpt : seamPoint T w _ hq = a := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change (FiniteOuterCoordinates.circleCoordinate _).symm ((((τ : ℂ)).re : ℝ) : loopCircle) = a.1
      rw [Complex.ofReal_re, hae]
    · change (normalRadius / seamDelta T w) • ((seamDelta T w / normalRadius) • (a.2 : ℂ)) = a.2
      rw [smul_smul, div_mul_div_cancel₀ hδ.ne', div_self hnR.ne', one_smul]
  exact ⟨⟨_, hq⟩, ((seamChart_child T w ⟨_, hq⟩ him.ge).trans
    (congrArg (blockIn T 1 w) (cm_seamPoint T w hq him).symm)).trans
      (congrArg (fun b => blockIn T 1 w (cmW T w b)) hpt)⟩

end final

end Poincare4D.ThreeStageSmoothAtlas.Incoming
