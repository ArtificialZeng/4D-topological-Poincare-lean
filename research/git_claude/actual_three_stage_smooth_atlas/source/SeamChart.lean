import SeamQuotient

/-!
# Corrected seam: the outside-arc crossing chart (`outsideArcSeamChartTarget`)

For a depth-2 vertex `w` with parent `v = (T.children 1 w).1`, take the chart domain
`seamSrc δ (1/16)` with `δ = seamDelta T w`, the ORIGINAL attaching radius. The chart `Ψ = seamChart` is:
- **Child half** (`Im x ≥ 0`): the ORIGINAL outside point of block `w` at
  `childCoord = ((R − Im x)·e(Re x), e(Re x)^m (normalRadius/δ) ζ)`.
- **Parent half** (`Im x ≤ 0`): the ORIGINAL outside point of block `v` at `parentCoord`, which is the
  explicit outside formula of the original tube, with normal radius `normalRadius + Im x`.
- **Seam** (`Im x = 0`): both halves agree, by the original `Edge.seam` (`Quotient.sound`), through
  `cm_seamPoint` and `eam_seamPoint` (the latter consumes the proved `outsideArcFormula_holds`).

Properties:
- **Open embedding.**
  - Continuity: `continuous_if_le` over two closed halves.
  - Injectivity: block-wise, from the injectivity of the original maps, and across blocks by
    `blockIn_eq_iff` plus the seam separation.
  - Openness: through the adjunction quotient criterion. Port cells are empty; lowers are coordinate
    preimages of `parentCoord '' W` (open by the inverse function theorem, `ift_package` with the proved
    Jacobian invertibility) and of `childCoord '' W` (open, via the explicit `childInv`). The proved
    `isOpen_seam_blockUnion` then glues the two halves.
- **Off the spine.**
  - Child half: `depth2_mem`.
  - Parent half: nonzero normal and off every port circle give `outside_not_core`, then `child_mem`.
- **Coverage.** Every corrected-mark point with `‖n‖ < normalRadius` over the open arc `τ ∈ (1/2, 1)`.
- **Transitions.**
  - `parentCoord` is `C^∞`. It has a `C^∞` inverse on its open image, from the IFT and the proved
    injectivity `parentCoord_injOn`.
  - `childCoord` is `C^∞`. Its `C^∞` inverse is `childInv` on the slit plane.

The PL local arc `τ ∈ [0, 1/2]` (clamp weight, concave corner, port junctions) is NOT covered and is NOT
claimed smooth.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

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

/-- The seam-chart width. -/
def seamEps : ℝ := 1 / 16

theorem seamEps_pos : 0 < seamEps := by norm_num [seamEps]

/-- Transverse bound: the attaching radius is below the outside strip width. -/
theorem seamRadius_lt_outsideWidth {n : ℕ} (sign : Fin n → Bool) (k : Fin n) :
    ExplicitFiniteGeneratorTubes.radius sign k < BoundaryPeriodicFamily.outsideWidth :=
  ((ExplicitFiniteGeneratorTubes.radius_lt sign k).trans (ExplicitProtectedTube.radius_lt_width (sign k))).trans
    BoundaryPeriodicFamily.width_lt_outside

/-- The parent base point is a free outside-base point of the actual parent block. -/
theorem parent_base_free {n : ℕ} (k : Fin n) {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : |u| < BoundaryPeriodicFamily.outsideWidth) (hu16 : |u| ≤ 1 / 16) :
    FiniteKinkGeneratorTubes.blockCenter k + gamma t u ∈ FiniteKinkPorts.outsideBase n ∧
    FiniteKinkGeneratorTubes.blockCenter k + gamma t u ∈ FiniteKinkAtlas.freeBase n := by
  have hspec := BoundaryPeriodicOutside.exists_uniform_strip_strict.choose_spec
  have hob : gamma t u ∈ GlobalSelfPlumbing.outsideBase := (hspec.2.1 t ⟨ht.1.le, ht.2.le⟩ u hu).1
  have hbs : gamma t u ∈ BoundaryOutsideFlowbox.baseSet := hspec.2.2 t ht u hu
  have hc : gamma t u ∈ TwoKinkGeneratorTubes.corridor := gamma_mem_corridor ⟨ht.1.le, ht.2.le⟩ hu16
  have htr : FiniteKinkGeneratorTubes.translation k (gamma t u) = FiniteKinkGeneratorTubes.blockCenter k + gamma t u := by
    rw [FiniteKinkGeneratorTubes.translation, Homeomorph.coe_addLeft]
  refine ⟨htr ▸ FiniteKinkGeneratorTubes.translation_mem_base k hob hc,
    htr ▸ FiniteKinkGeneratorTubes.translation_norm_lt_outer k hc, fun a => ?_⟩
  obtain ⟨j, b⟩ := a
  by_cases hj : j = k
  · subst hj
    rw [← FiniteKinkGeneratorTubes.center_formula, dist_add_left]
    cases b
    · exact hbs.2.1
    · exact hbs.2.2
  · have hz := corridor_norm_lt hc
    have hjk : (4 : ℝ) ≤ |4 * (j : ℝ) - 4 * (k : ℝ)| := by
      have : (j : ℕ) ≠ (k : ℕ) := fun h => hj (Fin.ext h)
      rcases lt_or_gt_of_ne this with h | h
      · have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have : ((k : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    rw [← FiniteKinkGeneratorTubes.center_formula, dist_eq_norm]
    have hcb : ‖GlobalSelfPlumbing.center b‖ = 1 := by cases b <;> simp [GlobalSelfPlumbing.center]
    have hdiff : FiniteKinkGeneratorTubes.blockCenter k + gamma t u - (FiniteKinkGeneratorTubes.blockCenter j + GlobalSelfPlumbing.center b) =
        ((4 * (k : ℝ) - 4 * (j : ℝ) : ℝ) : ℂ) + (gamma t u - GlobalSelfPlumbing.center b) := by
      simp [FiniteKinkGeneratorTubes.blockCenter]; ring
    rw [hdiff]
    have h1 := norm_sub_norm_le (((4 * (k : ℝ) - 4 * (j : ℝ) : ℝ) : ℂ)) (-(gamma t u - GlobalSelfPlumbing.center b))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h1
    have h2 := norm_sub_le (gamma t u) (GlobalSelfPlumbing.center b)
    have hpr : portRadius = 1 / 4 := rfl
    rw [hpr]
    linarith

theorem child_base_mem (nC : ℕ) {im re : ℝ} (him0 : 0 ≤ im) (him1 : im < 1 / 16) :
    (outerRadius nC - im) • eArg re ∈ FiniteKinkPorts.outsideBase nC ∧
    (0 < im → (outerRadius nC - im) • eArg re ∈ FiniteKinkAtlas.freeBase nC) := by
  have hR : (4 : ℝ) ≤ outerRadius nC := by
    unfold outerRadius; have : (0 : ℝ) ≤ nC := Nat.cast_nonneg nC; linarith
  have hn : ‖(outerRadius nC - im) • eArg re‖ = outerRadius nC - im := by
    rw [norm_smul, norm_eArg, mul_one, Real.norm_of_nonneg (by linarith)]
  have hfar : ∀ a : Label nC, portRadius < dist ((outerRadius nC - im) • eArg re) (center a) := by
    intro a
    have hc := FiniteKinkPorts.norm_center_le a
    have := norm_sub_norm_le ((outerRadius nC - im) • eArg re) (center a)
    rw [hn, ← dist_eq_norm] at this
    have hpr : portRadius = 1 / 4 := rfl
    rw [hpr]
    have hRv : outerRadius nC = 4 * ((nC : ℝ) + 1) := rfl
    linarith
  refine ⟨⟨mem_closedBall_zero_iff.mpr (by rw [hn]; linarith), fun h => ?_⟩, fun hpos => ⟨by rw [hn]; linarith, hfar⟩⟩
  obtain ⟨a, ha⟩ := mem_iUnion.mp h
  exact absurd (mem_ball.mp ha) (not_lt.mpr (hfar a).le)

/-- Basic facts about a seam-chart source point. -/
theorem seamSrc_facts {δ : ℝ} (hδ : δ < 1 / 16) {q : ℂ × ℂ} (hq : q ∈ seamSrc δ seamEps) :
    2 - 2 * q.1.re ∈ Ioo (0 : ℝ) 1 ∧ q.1.re ∈ Ioo (1 / 2 : ℝ) 1 ∧ |q.1.im| < 1 / 16 ∧
      |q.2.re| < δ ∧ |q.2.re| ≤ 1 / 16 ∧ 0 < normalRadius + q.1.im := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have hre : |q.2.re| < δ := (Complex.abs_re_le_norm q.2).trans_lt h4
  have h3' : |q.1.im| < 1 / 16 := by unfold seamEps at h3; exact h3
  refine ⟨⟨by linarith, by linarith⟩, ⟨h1, h2⟩, h3', hre, (hre.trans hδ).le, ?_⟩
  have := (abs_lt.mp h3').1
  norm_num [normalRadius]
  linarith

section chart

variable (T : LevelTree) (w : Vertex T 2)

theorem seamDelta_pos : 0 < seamDelta T w := ExplicitFiniteGeneratorTubes.radius_pos _ _

theorem seamDelta_lt : seamDelta T w < 1 / 16 := seamRadius_lt _ _ _

theorem seamDelta_lt_outsideWidth : seamDelta T w < BoundaryPeriodicFamily.outsideWidth :=
  seamRadius_lt_outsideWidth _ _

/-- The parent half as an ORIGINAL outside point of block `v`. -/
def parentOut (q : ℂ × ℂ) (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : q.1.im ≤ 0) :
    FiniteKinkPorts.Outside (T.kinkCount 1 (T.children 1 w).1) :=
  (⟨(parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 q).1,
      (parent_base_free (T.children 1 w).2 (seamSrc_facts (seamDelta_lt T w) hq).1
        (((seamSrc_facts (seamDelta_lt T w) hq).2.2.2.1).trans (seamDelta_lt_outsideWidth T w))
        (seamSrc_facts (seamDelta_lt T w) hq).2.2.2.2.1).1⟩,
    ⟨(parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 q).2, by
      rw [mem_closedBall_zero_iff]
      change ‖(normalRadius + q.1.im) • expI _‖ ≤ normalRadius
      rw [norm_smul, norm_expI, mul_one, Real.norm_of_nonneg (seamSrc_facts (seamDelta_lt T w) hq).2.2.2.2.2.le]
      linarith⟩)

/-- The child half as an ORIGINAL outside point of block `w`. -/
def childOut (q : ℂ × ℂ) (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : 0 ≤ q.1.im) :
    FiniteKinkPorts.Outside (T.kinkCount 2 w) :=
  (⟨(childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q).1,
      (child_base_mem (T.kinkCount 2 w) him (abs_lt.mp (seamSrc_facts (seamDelta_lt T w) hq).2.2.1).2).1⟩,
    ⟨(childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q).2, by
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
    blockIn T 2 w (FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (childOut T w q q.2 h))
  else
    blockIn T 1 (T.children 1 w).1
      (FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1) (parentOut T w q q.2 (not_le.mp h).le))

end chart

section seam

variable (T : LevelTree) (w : Vertex T 2)

/-- The corrected-mark parameter of a seam-chart point. -/
def seamPoint (q : ℂ × ℂ) (hq : q ∈ seamSrc (seamDelta T w) seamEps) : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w) :=
  ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm ((q.1.re : ℝ) : loopCircle),
    ⟨(normalRadius / seamDelta T w) • q.2, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le]
      calc normalRadius / seamDelta T w * ‖q.2‖ ≤ normalRadius / seamDelta T w * seamDelta T w :=
            mul_le_mul_of_nonneg_left hq.2.2.2.le (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le
        _ = normalRadius := div_mul_cancel₀ _ (seamDelta_pos T w).ne'⟩)

theorem phase_eq_eArg (τ : ℝ) :
    ((AddCircle.homeomorphCircle (one_ne_zero (α := ℝ)) (τ : loopCircle) : Circle) : ℂ) = eArg τ := by
  have := FiniteOuterTorusTwist.phaseCoordinate_real τ
  unfold eArg
  rw [← this]
  rfl

theorem cm_seamPoint {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : q.1.im = 0) :
    cmW T w (seamPoint T w q hq) =
      FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (childOut T w q hq him.ge) := by
  change FiniteKinkPlumbing.outsideInclusion (T.sign 2 w)
    (FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist (T.sign 2 w) (seamPoint T w q hq))) = _
  congr 1
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change ((FiniteCorrectedOuterMark.markingTwist (T.sign 2 w) (seamPoint T w q hq)).1 : Plane) =
      (outerRadius (T.kinkCount 2 w) - q.1.im) • eArg q.1.re
    rw [FiniteCorrectedOuterMark.markingTwist_base, him, sub_zero]
    change ((FiniteOuterCoordinates.circleCoordinate _).symm ((q.1.re : ℝ) : loopCircle) : Plane) = _
    rw [FiniteOuterCoordinates.circleCoordinate_symm_coe, phase_eq_eArg]
  · change ((FiniteCorrectedOuterMark.markingTwist (T.sign 2 w) (seamPoint T w q hq)).2 : Plane) =
      eArg q.1.re ^ FiniteCorrectedOuterMark.correction (T.sign 2 w) * ((normalRadius / seamDelta T w) • q.2)
    rw [FiniteCorrectedOuterMark.markingTwist_normal]
    change ((FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate _
      ((FiniteOuterCoordinates.circleCoordinate _).symm ((q.1.re : ℝ) : loopCircle))) ^ _ : Circle) : ℂ) * _ = _
    rw [Homeomorph.apply_symm_apply, Circle.coe_zpow]
    congr 2
    exact phase_eq_eArg q.1.re

theorem eam_seamPoint {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : q.1.im = 0) :
    eamW T w (seamPoint T w q hq) =
      FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1) (parentOut T w q hq him.le) := by
  have hδ := seamDelta_pos T w
  have hnR : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  obtain ⟨o, ho, hco⟩ := outsideArcFormula_holds _ (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w)
    (T.children 1 w).2 q.1.re ⟨hq.1.le, hq.2.1.le⟩ (seamPoint T w q hq).2
  change eamW T w (seamPoint T w q hq) = _ at ho
  rw [ho]
  congr 1
  have hq1 : q.1 = ((q.1.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
  have hback : (ExplicitFiniteGeneratorTubes.radius (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 / normalRadius) •
      (((seamPoint T w q hq).2 : closedBall (0 : ℂ) normalRadius) : ℂ) = q.2 := by
    change (seamDelta T w / normalRadius) • ((normalRadius / seamDelta T w) • q.2) = q.2
    rw [smul_smul, div_mul_div_cancel₀ hnR.ne', div_self hδ.ne', one_smul]
  rw [hback] at hco
  have hp : parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 q =
      parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 (((q.1.re : ℝ) : ℂ), q.2) := by
    conv_lhs => rw [show q = (q.1, q.2) from rfl, hq1]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact (congrArg Prod.fst hco).trans (congrArg Prod.fst hp).symm
  · exact (congrArg Prod.snd hco).trans (congrArg Prod.snd hp).symm

theorem seam_agree {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : q.1.im = 0) :
    blockIn T 2 w (FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (childOut T w q hq him.ge)) =
      blockIn T 1 (T.children 1 w).1
        (FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1) (parentOut T w q hq him.le)) := by
  rw [← cm_seamPoint T w hq him, ← eam_seamPoint T w hq him]
  exact (Quotient.sound (Relation.EqvGen.rel _ _
    (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam 1 w (seamPoint T w q hq)))).symm

end seam

section props

variable (T : LevelTree) (w : Vertex T 2)

theorem seamChart_child (q : seamSrc (seamDelta T w) seamEps) (h : 0 ≤ (q : ℂ × ℂ).1.im) :
    seamChart T w q = blockIn T 2 w (FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (childOut T w q q.2 h)) :=
  dite_eq_left h

theorem seamChart_parent (q : seamSrc (seamDelta T w) seamEps) (h : (q : ℂ × ℂ).1.im ≤ 0) :
    seamChart T w q = blockIn T 1 (T.children 1 w).1
      (FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1) (parentOut T w q q.2 h)) := by
  by_cases h0 : 0 ≤ (q : ℂ × ℂ).1.im
  · rw [seamChart_child T w q h0]
    exact seam_agree T w q.2 (le_antisymm h h0)
  · exact dite_eq_right h0

theorem continuous_parentOut_coords : Continuous (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2) :=
  (contDiff_parentCoord _ _).continuous

theorem continuous_seamChart : Continuous (seamChart T w) := by
  let s₁ : Set (seamSrc (seamDelta T w) seamEps) := {q | 0 ≤ (q : ℂ × ℂ).1.im}
  let s₂ : Set (seamSrc (seamDelta T w) seamEps) := {q | (q : ℂ × ℂ).1.im ≤ 0}
  have him : Continuous fun q : seamSrc (seamDelta T w) seamEps => (q : ℂ × ℂ).1.im :=
    contDiff_im_fst.continuous.comp continuous_subtype_val
  have hs₁ : IsClosed s₁ := isClosed_le continuous_const him
  have hs₂ : IsClosed s₂ := isClosed_le him continuous_const
  have hc := (contDiff_childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
    (seamDelta T w)).continuous
  have hp := continuous_parentOut_coords T w
  have h₁ : ContinuousOn (seamChart T w) s₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : s₁.domRestrict (seamChart T w) = fun q : s₁ => blockIn T 2 w (FiniteKinkPlumbing.outsideInclusion (T.sign 2 w)
        (childOut T w q.1 q.1.2 q.2)) := by
      funext q; exact seamChart_child T w q.1 q.2
    rw [this]
    refine (blockIn T 2 w).continuous.comp ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).continuous.comp ?_)
    exact (((continuous_fst.comp hc).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
      (((continuous_snd.comp hc).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
  have h₂ : ContinuousOn (seamChart T w) s₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : s₂.domRestrict (seamChart T w) = fun q : s₂ => blockIn T 1 (T.children 1 w).1
        (FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1) (parentOut T w q.1 q.1.2 q.2)) := by
      funext q; exact seamChart_parent T w q.1 q.2
    rw [this]
    refine (blockIn T 1 _).continuous.comp ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).continuous.comp ?_)
    exact (((continuous_fst.comp hp).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
      (((continuous_snd.comp hp).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
  have hu : s₁ ∪ s₂ = univ := eq_univ_of_forall fun q => (le_total 0 ((q : ℂ × ℂ).1.im) : _)
  rw [← continuousOn_univ, ← hu]
  exact h₁.union_of_isClosed h₂ hs₁ hs₂

/-- A parent point with negative normal depth is off the physical boundary. -/
theorem parentOut_not_boundary {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : q.1.im < 0) :
    FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1) (parentOut T w q hq him.le) ∉
      FiniteKinkBoundary.boundarySet _ := by
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff]
  have hf := seamSrc_facts (seamDelta_lt T w) hq
  have hfree := (parent_base_free (T.children 1 w).2 hf.1 (hf.2.2.2.1.trans (seamDelta_lt_outsideWidth T w))
    hf.2.2.2.2.1).2
  rintro (h | h)
  · exact absurd h (ne_of_lt hfree.1)
  · change ‖(normalRadius + q.1.im) • expI _‖ = normalRadius at h
    rw [norm_smul, norm_expI, mul_one, Real.norm_of_nonneg hf.2.2.2.2.2.le] at h
    linarith

/-- A child point with positive depth is off the physical boundary. -/
theorem childOut_not_boundary {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : 0 < q.1.im) :
    FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (childOut T w q hq him.le) ∉ FiniteKinkBoundary.boundarySet _ := by
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff]
  have hf := seamSrc_facts (seamDelta_lt T w) hq
  have hfree := (child_base_mem (T.kinkCount 2 w) him.le (abs_lt.mp hf.2.2.1).2 (re := q.1.re)).2 him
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
    obtain ⟨a, ha, -⟩ := (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 1 w _ _).mp he.symm
    apply parentOut_not_boundary T w q'.2 hq'
    rw [ha]
    exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary (T.sign 1 (T.children 1 w).1)
      (fun _ => T.kinkCount 2 w) (T.children 1 w).2 a
  by_cases hq : 0 ≤ (q : ℂ × ℂ).1.im <;> by_cases hq' : 0 ≤ (q' : ℂ × ℂ).1.im
  · rw [seamChart_child T w q hq, seamChart_child T w q' hq'] at hqq
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 2 w).injective hqq
    have h2 := outsideCoords_eq ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).injective h1)
    have h3 : childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q =
        childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q' := h2
    have hf := seamSrc_facts (seamDelta_lt T w) q.2
    have hf' := seamSrc_facts (seamDelta_lt T w) q'.2
    have hR : ∀ x : ℝ, |x| < 1 / 16 → x < outerRadius (T.kinkCount 2 w) := by
      intro x hx
      have : (4 : ℝ) ≤ outerRadius (T.kinkCount 2 w) := by
        unfold outerRadius; have : (0 : ℝ) ≤ (T.kinkCount 2 w : ℝ) := Nat.cast_nonneg _; linarith
      linarith [(abs_lt.mp hx).2]
    apply Subtype.ext
    rw [← childInv_childCoord _ _ hδ hf.2.1 (hR _ hf.2.2.1), h3, childInv_childCoord _ _ hδ hf'.2.1 (hR _ hf'.2.2.1)]
  · exact absurd hqq (key q q' hq (not_le.mp hq'))
  · exact absurd hqq.symm (key q' q hq' (not_le.mp hq))
  · rw [seamChart_parent T w q (not_le.mp hq).le, seamChart_parent T w q' (not_le.mp hq').le] at hqq
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 1 _).injective hqq
    have h2 := outsideCoords_eq ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).injective h1)
    exact Subtype.ext (parentCoord_injOn (T.sign 1 (T.children 1 w).1) (T.children 1 w).2
      (by norm_num [seamEps, normalRadius]) ⟨q.2, (not_le.mp hq).le⟩ ⟨q'.2, (not_le.mp hq').le⟩ h2)

end props

section openness

variable (T : LevelTree) (w : Vertex T 2)

theorem isOpen_seamSrc (δ ε : ℝ) : IsOpen (seamSrc δ ε) := by
  have h1 : Continuous fun q : ℂ × ℂ => q.1.re := contDiff_re_fst.continuous
  have h2 : Continuous fun q : ℂ × ℂ => q.1.im := contDiff_im_fst.continuous
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    ((isOpen_lt h2.abs continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const)))

theorem parentCoord_invertible_on {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) :
    (fderiv ℝ (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2) q).IsInvertible := by
  have hf := seamSrc_facts (seamDelta_lt T w) hq
  exact fderiv_parentCoord_isInvertible _ _ ⟨hf.2.1.1.le, hf.2.1.2.le⟩ (hf.2.2.2.1.trans (seamDelta_lt T w)) hf.2.2.2.2.2

theorem childCoord_image_eq {W' : Set (ℂ × ℂ)} (hW : W' ⊆ seamSrc (seamDelta T w) seamEps) :
    childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) '' W' =
      childDom ∩ childInv (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) ⁻¹' W' := by
  have hδ := seamDelta_pos T w
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hf := seamSrc_facts (seamDelta_lt T w) (hW hq)
    have hR : q.1.im < outerRadius (T.kinkCount 2 w) := by
      have : (4 : ℝ) ≤ outerRadius (T.kinkCount 2 w) := by
        unfold outerRadius; have : (0 : ℝ) ≤ (T.kinkCount 2 w : ℝ) := Nat.cast_nonneg _; linarith
      linarith [(abs_lt.mp hf.2.2.1).2]
    refine ⟨?_, by rw [mem_preimage, childInv_childCoord _ _ hδ hf.2.1 hR]; exact hq⟩
    -- the base lies in the slit plane: its imaginary part is negative
    change (childCoord _ _ _ q).1 ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff]
    right
    have hpos : 0 < outerRadius (T.kinkCount 2 w) - q.1.im := by linarith
    have hb : (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q).1.im =
        (outerRadius (T.kinkCount 2 w) - q.1.im) * Real.sin (2 * Real.pi * q.1.re) := by
      change ((outerRadius (T.kinkCount 2 w) - q.1.im) • eArg q.1.re).im = _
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
    IsOpen (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) '' W') := by
  rw [childCoord_image_eq T w hW]
  exact (contDiffOn_childInv _ _ _).continuousOn.isOpen_inter_preimage isOpen_childDom hWo

/-- Points of the two halves avoid every port: no patch point equals them. -/
theorem parentOut_ne_cell {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : q.1.im ≤ 0)
    (j : Fin (T.kinkCount 1 (T.children 1 w).1)) (p : GlobalSelfPlumbing.LocalPatch (T.sign 1 (T.children 1 w).1 j)) :
    FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1) (parentOut T w q hq him) ≠
      FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) j p := by
  intro h
  obtain ⟨b, hb⟩ := lower_eq_cell _ j p _ h
  have hf := seamSrc_facts (seamDelta_lt T w) hq
  have hfree := (parent_base_free (T.children 1 w).2 hf.1 (hf.2.2.2.1.trans (seamDelta_lt_outsideWidth T w))
    hf.2.2.2.2.1).2
  exact absurd hb (ne_of_gt (hfree.2 (j, b)))

theorem childOut_ne_cell {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : 0 ≤ q.1.im)
    (j : Fin (T.kinkCount 2 w)) (p : GlobalSelfPlumbing.LocalPatch (T.sign 2 w j)) :
    FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (childOut T w q hq him) ≠
      FiniteKinkPlumbing.localInclusion (T.sign 2 w) j p := by
  intro h
  obtain ⟨b, hb⟩ := lower_eq_cell _ j p _ h
  have hf := seamSrc_facts (seamDelta_lt T w) hq
  have hR : (4 : ℝ) ≤ outerRadius (T.kinkCount 2 w) := by
    unfold outerRadius; have : (0 : ℝ) ≤ (T.kinkCount 2 w : ℝ) := Nat.cast_nonneg _; linarith
  have hn : ‖(outerRadius (T.kinkCount 2 w) - q.1.im) • eArg q.1.re‖ = outerRadius (T.kinkCount 2 w) - q.1.im := by
    rw [norm_smul, norm_eArg, mul_one, Real.norm_of_nonneg (by linarith [(abs_lt.mp hf.2.2.1).2])]
  have hc := FiniteKinkPorts.norm_center_le (j, b)
  have := norm_sub_norm_le ((outerRadius (T.kinkCount 2 w) - q.1.im) • eArg q.1.re) (center (j, b))
  rw [hn, ← dist_eq_norm] at this
  change dist ((outerRadius (T.kinkCount 2 w) - q.1.im) • eArg q.1.re) (center (j, b)) = portRadius at hb
  rw [hb] at this
  have hRv : outerRadius (T.kinkCount 2 w) = 4 * ((T.kinkCount 2 w : ℝ) + 1) := rfl
  have hpr : portRadius = 1 / 4 := rfl
  rw [hpr] at this
  linarith [(abs_lt.mp hf.2.2.1).2]

end openness

section openMap

open DifferentialGeometry.Topology (adjunctionMk isQuotientMap_adjunctionMk)

variable (T : LevelTree) (w : Vertex T 2)

/-- Openness of the outside-point set of a coordinate image, in an actual block. -/
theorem isOpen_outside_set {n : ℕ} (sign : Fin n → Bool) (X : Set (FiniteKinkPorts.Outside n))
    (hX : IsOpen X) (hcell : ∀ (j : Fin n) (p : GlobalSelfPlumbing.LocalPatch (sign j)) (o : FiniteKinkPorts.Outside n),
      o ∈ X → FiniteKinkPlumbing.outsideInclusion sign o ≠ FiniteKinkPlumbing.localInclusion sign j p) :
    IsOpen (FiniteKinkPlumbing.outsideInclusion sign '' X) := by
  apply (isQuotientMap_adjunctionMk (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort).isCoinducing.isOpen_preimage.mp
  rw [isOpen_sum_iff]
  constructor
  · rw [isOpen_sigma_iff]
    intro j
    have he : (fun q : GlobalSelfPlumbing.LocalPatch (sign j) => (⟨j, q⟩ : FiniteKinkPlumbing.LocalPatches sign)) ⁻¹'
        (Sum.inl ⁻¹' (adjunctionMk (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort ⁻¹'
          (FiniteKinkPlumbing.outsideInclusion sign '' X))) = ∅ := by
      ext q
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro o ho he
      exact hcell j q o ho he
    rw [he]; exact isOpen_empty
  · have he : Sum.inr ⁻¹' (adjunctionMk (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort ⁻¹'
        (FiniteKinkPlumbing.outsideInclusion sign '' X)) = X := by
      ext o
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨o', ho', he⟩
        have := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he
        exact this ▸ ho'
      · intro ho; exact ⟨o, ho, rfl⟩
    rw [he]; exact hX

theorem isOpenMap_seamChart : IsOpenMap (seamChart T w) := by
  intro V hV
  obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.mp hV
  set W' := V' ∩ seamSrc (seamDelta T w) seamEps with hW'
  have hWo : IsOpen W' := hV'.inter (isOpen_seamSrc _ _)
  have hWS : W' ⊆ seamSrc (seamDelta T w) seamEps := inter_subset_right
  have hδ := seamDelta_pos T w
  -- the outside-point sets of the two halves
  let XA : Set (FiniteKinkPorts.Outside (T.kinkCount 1 (T.children 1 w).1)) :=
    {o | ((o.1 : ℂ), (o.2 : ℂ)) ∈ parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 '' W'}
  let XB : Set (FiniteKinkPorts.Outside (T.kinkCount 2 w)) :=
    {o | ((o.1 : ℂ), (o.2 : ℂ)) ∈ childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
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
      have h2 : (o.2 : ℂ) = (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 q).2 :=
        (congrArg Prod.snd hc).symm
      rw [h2]
      change ‖(normalRadius + q.1.im) • expI _‖ = _
      rw [norm_smul, norm_expI, mul_one, Real.norm_of_nonneg hf.2.2.2.2.2.le]
    have him : q.1.im ≤ 0 := by have := mem_closedBall_zero_iff.mp o.2.2; linarith
    exact ⟨q, hq, him, Prod.ext (Subtype.ext (congrArg Prod.fst hc).symm) (Subtype.ext (congrArg Prod.snd hc).symm)⟩
  have hXB_char : ∀ o ∈ XB, ∃ q, ∃ hq : q ∈ W', ∃ him : 0 ≤ q.1.im, o = childOut T w q (hWS hq) him := by
    rintro o ⟨q, hq, hc⟩
    have hf := seamSrc_facts (seamDelta_lt T w) (hWS hq)
    have hR : (4 : ℝ) ≤ outerRadius (T.kinkCount 2 w) := by
      unfold outerRadius; have : (0 : ℝ) ≤ (T.kinkCount 2 w : ℝ) := Nat.cast_nonneg _; linarith
    have hnorm : ‖(o.1 : ℂ)‖ = outerRadius (T.kinkCount 2 w) - q.1.im := by
      have h1 : (o.1 : ℂ) = (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
          (seamDelta T w) q).1 := (congrArg Prod.fst hc).symm
      rw [h1]
      change ‖(outerRadius (T.kinkCount 2 w) - q.1.im) • eArg q.1.re‖ = _
      rw [norm_smul, norm_eArg, mul_one, Real.norm_of_nonneg (by linarith [(abs_lt.mp hf.2.2.1).2])]
    have him : 0 ≤ q.1.im := by have := mem_closedBall_zero_iff.mp o.1.2.1; linarith
    exact ⟨q, hq, him, Prod.ext (Subtype.ext (congrArg Prod.fst hc).symm) (Subtype.ext (congrArg Prod.snd hc).symm)⟩
  set A := FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1) '' XA with hAdef
  set B := FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) '' XB with hBdef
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
      blockIn T 1 (T.children 1 w).1 '' A ∪ blockIn T 2 w '' B := by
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

variable (T : LevelTree) (w : Vertex T 2)

theorem parentOut_normal_norm {q : ℂ × ℂ} (hq : q ∈ seamSrc (seamDelta T w) seamEps) (him : q.1.im ≤ 0) :
    ‖((parentOut T w q hq him).2 : Plane)‖ = normalRadius + q.1.im := by
  change ‖(normalRadius + q.1.im) • expI _‖ = _
  rw [norm_smul, norm_expI, mul_one, Real.norm_of_nonneg (seamSrc_facts (seamDelta_lt T w) hq).2.2.2.2.2.le]

/-- **The seam chart lies in `T₃ − C₁₋₂`.** Child half: every depth-2 point (`depth2_mem`). Parent half: a
depth-1 outside point with nonzero normal, off every port circle, hence off the depth-1 core (`child_mem`). -/
theorem seamChart_mem (q : seamSrc (seamDelta T w) seamEps) :
    seamChart T w q ∈ threeStagePrefix T \ lowSpine T := by
  by_cases h0 : 0 ≤ (q : ℂ × ℂ).1.im
  · rw [seamChart_child T w q h0]
    exact ThreeStageMeridian.depth2_mem T w _
  · have him : (q : ℂ × ℂ).1.im ≤ 0 := (not_le.mp h0).le
    rw [seamChart_parent T w q him]
    apply ThreeStageMeridian.child_mem
    have hf := seamSrc_facts (seamDelta_lt T w) q.2
    apply ThreeStageMeridian.outside_not_core
    · intro h
      have hn := parentOut_normal_norm T w q.2 him
      rw [h, norm_zero] at hn
      linarith [hf.2.2.2.2.2]
    · rintro ⟨⟨k', b⟩, t⟩ ha
      have hfree := (parent_base_free (T.children 1 w).2 hf.1 (hf.2.2.2.1.trans (seamDelta_lt_outsideWidth T w))
        hf.2.2.2.2.1).2
      have hd : dist ((parentOut T w q q.2 him).1 : Plane) (center (k', b)) = portRadius := by
        rw [← ha]
        change dist (center (k', b) + (t.1 : Plane)) (center (k', b)) = portRadius
        rw [dist_eq_norm, add_sub_cancel_left]
        exact mem_sphere_zero_iff_norm.mp t.1.2
      exact absurd hd (ne_of_gt (hfree.2 (k', b)))

/-- Parent half value: the ORIGINAL outside chart of block `v` at `parentCoord`. -/
theorem seamChart_parent_value (q : seamSrc (seamDelta T w) seamEps) (him : (q : ℂ × ℂ).1.im < 0) :
    ∃ h : parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 q ∈
        FiniteNormalGerms.outsideSource (T.kinkCount 1 (T.children 1 w).1),
      seamChart T w q = blockIn T 1 (T.children 1 w).1
        (FiniteNormalGerms.outsideChart (T.sign 1 (T.children 1 w).1) ⟨_, h⟩) := by
  have hf := seamSrc_facts (seamDelta_lt T w) q.2
  refine ⟨⟨(parent_base_free (T.children 1 w).2 hf.1 (hf.2.2.2.1.trans (seamDelta_lt_outsideWidth T w))
      hf.2.2.2.2.1).2, ?_⟩, ?_⟩
  · have hn := parentOut_normal_norm T w q.2 him.le
    change ‖((parentOut T w q q.2 him.le).2 : Plane)‖ < normalRadius
    rw [hn]
    linarith
  · rw [seamChart_parent T w q him.le]
    rfl

/-- Child half value: the ORIGINAL outside chart of block `w` at `childCoord`. -/
theorem seamChart_child_value (q : seamSrc (seamDelta T w) seamEps) (him : 0 < (q : ℂ × ℂ).1.im) :
    ∃ h : childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q ∈
        FiniteNormalGerms.outsideSource (T.kinkCount 2 w),
      seamChart T w q = blockIn T 2 w (FiniteNormalGerms.outsideChart (T.sign 2 w) ⟨_, h⟩) := by
  have hf := seamSrc_facts (seamDelta_lt T w) q.2
  have hδ := seamDelta_pos T w
  refine ⟨⟨(child_base_mem (T.kinkCount 2 w) him.le (abs_lt.mp hf.2.2.1).2 (re := (q : ℂ × ℂ).1.re)).2 him, ?_⟩, ?_⟩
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
    ∃ a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
      a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (((q : ℂ × ℂ).1.re : ℝ) : loopCircle) ∧
      (a.2 : ℂ) = (normalRadius / seamDelta T w) • (q : ℂ × ℂ).2 ∧
      seamChart T w q = blockIn T 2 w (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a) :=
  ⟨seamPoint T w q q.2, rfl, rfl,
    (seamChart_child T w q him.ge).trans (congrArg (blockIn T 2 w) (cm_seamPoint T w q.2 him).symm)⟩

/-- Coverage of every interior seam point over the open outside arc. -/
theorem seamChart_cover (a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w)) (ha : ‖(a.2 : ℂ)‖ < normalRadius)
    (hτ : ∃ τ ∈ Ioo (1 / 2 : ℝ) 1,
      a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)) :
    blockIn T 2 w (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a) ∈ range (seamChart T w) := by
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
    (congrArg (blockIn T 2 w) (cm_seamPoint T w hq him).symm)).trans
      (congrArg (fun b => blockIn T 2 w (cmW T w b)) hpt)⟩

/-- **The outside-arc crossing seam chart (frozen `outsideArcSeamChartTarget`).** -/
theorem outsideArcSeamChart_holds : outsideArcSeamChartTarget := by
  intro T w
  have hδ := seamDelta_pos T w
  refine ⟨seamEps, seamEps_pos, seamChart T w, isOpenEmbedding_seamChart T w, seamChart_mem T w,
    seamChart_parent_value T w, seamChart_child_value T w, seamChart_seam_value T w,
    seamChart_cover T w, (contDiff_parentCoord _ _).contDiffOn, ?_, (contDiff_childCoord _ _ _).contDiffOn, ?_⟩
  · -- the parent inverse, by the inverse function theorem on the whole half
    set U := seamSrc (seamDelta T w) seamEps ∩ {q : ℂ × ℂ | q.1.im < 0} with hU
    have hUo : IsOpen U := (isOpen_seamSrc _ _).inter (isOpen_lt contDiff_im_fst.continuous continuous_const)
    have hpk := ift_package (contDiff_parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2) (U := U)
      (fun a ha => parentCoord_invertible_on T w ha.1)
    have hinj : InjOn (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2) U :=
      (parentCoord_injOn _ _ (ε := seamEps) (by norm_num [seamEps, normalRadius])).mono
        (fun q (hq : q ∈ U) =>
          (⟨hq.1, show q.1.im ≤ 0 from le_of_lt hq.2⟩ : q ∈ seamSrc (seamDelta T w) seamEps ∩ {q : ℂ × ℂ | q.1.im ≤ 0}))
    obtain ⟨Q, hQ, hQl⟩ := hpk.2 hinj hUo
    exact ⟨Q, hpk.1 U subset_rfl hUo, hQ, hQl⟩
  · -- the child inverse, explicit through `arg`
    set U := seamSrc (seamDelta T w) seamEps ∩ {q : ℂ × ℂ | 0 < q.1.im} with hU
    have hUo : IsOpen U := (isOpen_seamSrc _ _).inter (isOpen_lt continuous_const contDiff_im_fst.continuous)
    have hUS : U ⊆ seamSrc (seamDelta T w) seamEps := inter_subset_left
    refine ⟨childInv (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w),
      isOpen_childCoord_image T w hUS hUo, ?_, fun q hq => ?_⟩
    · rw [childCoord_image_eq T w hUS]
      exact (contDiffOn_childInv _ _ _).mono inter_subset_left
    · have hf := seamSrc_facts (seamDelta_lt T w) hq.1
      have hR : q.1.im < outerRadius (T.kinkCount 2 w) := by
        have : (4 : ℝ) ≤ outerRadius (T.kinkCount 2 w) := by
          unfold outerRadius; have : (0 : ℝ) ≤ (T.kinkCount 2 w : ℝ) := Nat.cast_nonneg _; linarith
        linarith [(abs_lt.mp hf.2.2.1).2]
      exact childInv_childCoord _ _ hδ hf.2.1 hR

end final

end Poincare4D.ThreeStageSmoothAtlas
