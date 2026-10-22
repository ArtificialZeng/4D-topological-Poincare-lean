import LocalArcCrossingCoords

/-!
# CL-ACTUAL-LOCAL-ARC-CROSSING-CHART: the crossing chart over the open local arc

`localArcCrossing_holds : localArcCrossingTarget`.

**Input.** The proved half-collar `localArcHalfCollar_holds` is unpacked into `HalfCollarData`
(`halfCollarData_exists`). Its `V`, `ε`, `c₁`, `c₂`, `C` and their proved properties are the SAME witnesses used
throughout. The crossing width is `min ε (1/16)`.

**The chart (`crossChart`).**
- `Im x ≥ 0`: the ORIGINAL child outside point at the EXACT twisted `childCoord` (`childOutL`).
- `Im x < 0`: `blockIn` of the half-collar `C` at depth `−Im x`.
- At `Im x = 0`:
  - `cm_seamA`: the child point is the ORIGINAL `correctedMark (circleCoordinate.symm τ, (normalRadius/δ)ζ)`.
  - `eam_seamA`: the half-collar's depth-zero clause makes `C` the ORIGINAL `explicitAttachMap` of the same
    parameter.
  - `cross_seam_agree`: the two agree in the quotient by the ORIGINAL `Edge.seam`.

**Open embedding.**
- Continuity over the two closed halves.
- Injectivity:
  - child side: through the new local-arc inverse `childInvL`;
  - parent side: through the half-collar's injectivity;
  - across: a positive-depth parent point is a block-interior point, which is never a depth-2 point
    (`child_ne_parent`).
- Openness: the parent part `C '' PA` is open by the half-collar's open embedding. The child part is open
  through `childInvL` and the adjunction criterion. They are glued by the proved `isOpen_seam_blockUnion`. The
  matched boundary condition comes from the half-collar's boundary clause and the depth-zero seam identities.

**Off the spine.**
- Child side: `depth2_mem`.
- Parent side: both realization components are nonzero (radii `≥ normalRadius − d > 0`), so `local_not_core`
  and then `child_mem` apply.

**Half-side smoothness.**
- Negative half: `crossParent` is `C^∞` (`cda_collarReal` at nonzero depth). Its image is open: it is the
  half-collar's open positive-depth image cut out by the continuous explicit inverse. `crossParentInv` is a
  `C^∞` left inverse.
- Positive half: `childCoord` and `childInvL`.
- `collarReal` is not claimed smooth across zero depth.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle adjunctionMk isQuotientMap_adjunctionMk)
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree (nodeBlock region)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)

/-! ### The proved half-collar, unpacked -/

/-- The outputs of `localArcHalfCollar_holds` for one centre, kept as data. -/
structure HalfCollarData (T : LevelTree) (w : Vertex T 2) where
  ε : ℝ
  hε : 0 < ε
  V : Set (ℝ × ℂ)
  hV : IsOpen V
  hVsub : V ⊆ Ioo (0 : ℝ) (1 / 2) ×ˢ ball (0 : ℂ) (seamDelta T w)
  c₁ : ℝ
  c₂ : ℝ
  C : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)) → FiniteKinkPlumbing.Space (T.sign 1 (T.children 1 w).1)
  emb : IsOpenEmbedding C
  form : ∀ p : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)),
    ∃ h : collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) p ∈
        KinkyPlumbing.closedCrossSet normalRadius portRadius,
      C p = FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2
        ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
          (by norm_num : normalRadius ≤ portRadius)).symm ⟨_, h⟩)
  zero : ∀ p : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)), (p : (ℝ × ℂ) × ℝ).2 = 0 →
    ∃ a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
      a.1 = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
        (((p : (ℝ × ℂ) × ℝ).1.1 : ℝ) : loopCircle) ∧
      (a.2 : ℂ) = (normalRadius / seamDelta T w) • (p : (ℝ × ℂ) × ℝ).1.2 ∧
      C p = CoreFramedTubeBridge.explicitAttachMap (T.sign 1 (T.children 1 w).1)
        (fun _ => T.kinkCount 2 w) (T.children 1 w).2 a
  bd : ∀ p : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)),
    C p ∈ FiniteKinkBoundary.boundarySet (T.sign 1 (T.children 1 w).1) ↔ (p : (ℝ × ℂ) × ℝ).2 = 0
  pos : ∀ p : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)), 0 < (p : (ℝ × ℂ) × ℝ).2 →
    C p ∈ blockInterior (T.sign 1 (T.children 1 w).1) ∧
    ∃ h : collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) p ∈
        GlobalPlumbingInteriorCharts.localSource,
      C p = FiniteNormalGerms.localChart (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 ⟨_, h⟩
  left : ∀ p ∈ V ×ˢ Ico (0 : ℝ) ε,
    collarInv (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) c₁ c₂
      (collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) p) = p
  cont : ContinuousOn (collarInv (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) c₁ c₂)
    (collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) '' (V ×ˢ Ico (0 : ℝ) ε))
  openJ : IsOpen (collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) '' (V ×ˢ Ioo (0 : ℝ) ε))
  smoothF : ContDiffOn ℝ ∞ (collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)) (V ×ˢ Ioo (0 : ℝ) ε)
  smoothG : ContDiffOn ℝ ∞ (collarInv (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) c₁ c₂)
    (collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) '' (V ×ˢ Ioo (0 : ℝ) ε))

/-- The proved half-collar supplies the data, with the centre in `V`. -/
theorem halfCollarData_exists (T : LevelTree) (w : Vertex T 2) (τ₀ : ℝ) (ζ₀ : ℂ)
    (hτ : τ₀ ∈ Ioo (0 : ℝ) (1 / 2)) (hζ : ‖ζ₀‖ < seamDelta T w) :
    ∃ D : HalfCollarData T w, (τ₀, ζ₀) ∈ D.V := by
  obtain ⟨ε, hε, V, hV, hV0, hVsub, c₁, c₂, C, hC, hform, hzero, hbd, hpos, hleft, hcont, hJ, hF, hG⟩ :=
    localArcHalfCollar_holds T w τ₀ ζ₀ hτ hζ
  exact ⟨⟨ε, hε, V, hV, hVsub, c₁, c₂, C, hC, hform, hzero, hbd, hpos, hleft, hcont, hJ, hF, hG⟩, hV0⟩

section crossing

variable {T : LevelTree} {w : Vertex T 2} (D : HalfCollarData T w)

/-- The crossing width: inside the half-collar and below `1/16`. -/
def crossEps : ℝ := min D.ε (1 / 16)

theorem crossEps_pos : 0 < crossEps D := lt_min D.hε (by norm_num)
theorem crossEps_le : crossEps D ≤ D.ε := min_le_left _ _
theorem crossEps_le16 : crossEps D ≤ 1 / 16 := min_le_right _ _

theorem cross_facts {q : ℂ × ℂ} (hq : q ∈ crossSrc D.V (crossEps D)) :
    q.1.re ∈ Ioo (0 : ℝ) (1 / 2) ∧ ‖q.2‖ < seamDelta T w ∧ |q.1.im| < 1 / 16 ∧ |q.1.im| < D.ε := by
  have h := D.hVsub hq.1
  exact ⟨h.1, mem_ball_zero_iff.mp h.2, hq.2.trans_le (crossEps_le16 D), hq.2.trans_le (crossEps_le D)⟩

/-- The half-collar parameter of a crossing point on the parent side. -/
theorem parent_mem {q : ℂ × ℂ} (hq : q ∈ crossSrc D.V (crossEps D)) (h : q.1.im ≤ 0) :
    ((q.1.re, q.2), -q.1.im) ∈ D.V ×ˢ Ico (0 : ℝ) D.ε :=
  ⟨hq.1, by linarith, by have := (abs_lt.mp (cross_facts D hq).2.2.2).1; linarith⟩

/-- The child side as an ORIGINAL outside point of block `w`. -/
def childOutL {q : ℂ × ℂ} (hq : q ∈ crossSrc D.V (crossEps D)) (h : 0 ≤ q.1.im) :
    FiniteKinkPorts.Outside (T.kinkCount 2 w) :=
  (⟨(childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q).1,
      (child_base_mem (T.kinkCount 2 w) h (abs_lt.mp (cross_facts D hq).2.2.1).2).1⟩,
    ⟨(childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q).2, by
      rw [mem_closedBall_zero_iff]
      change ‖eArg q.1.re ^ _ * ((normalRadius / seamDelta T w) • q.2)‖ ≤ normalRadius
      rw [norm_mul, norm_zpow, norm_eArg, one_zpow, one_mul, norm_smul,
        Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le]
      calc normalRadius / seamDelta T w * ‖q.2‖ ≤ normalRadius / seamDelta T w * seamDelta T w :=
            mul_le_mul_of_nonneg_left (cross_facts D hq).2.1.le (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le
        _ = normalRadius := div_mul_cancel₀ _ (seamDelta_pos T w).ne'⟩)

/-- **The crossing chart over the open local arc.** -/
def crossChart (q : crossSrc D.V (crossEps D)) : BlockUnion T :=
  if h : 0 ≤ (q : ℂ × ℂ).1.im then
    blockIn T 2 w (FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (childOutL D q.2 h))
  else
    blockIn T 1 (T.children 1 w).1 (D.C ⟨_, parent_mem D q.2 (not_le.mp h).le⟩)

/-! ### The seam -/

/-- The corrected-mark parameter of a seam point. -/
def seamA {q : ℂ × ℂ} (hq : q ∈ crossSrc D.V (crossEps D)) : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w) :=
  ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm ((q.1.re : ℝ) : loopCircle),
    ⟨(normalRadius / seamDelta T w) • q.2, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le]
      calc normalRadius / seamDelta T w * ‖q.2‖ ≤ normalRadius / seamDelta T w * seamDelta T w :=
            mul_le_mul_of_nonneg_left (cross_facts D hq).2.1.le (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le
        _ = normalRadius := div_mul_cancel₀ _ (seamDelta_pos T w).ne'⟩)

/-- The child side at the seam is the ORIGINAL corrected mark. -/
theorem cm_seamA {q : ℂ × ℂ} (hq : q ∈ crossSrc D.V (crossEps D)) (him : q.1.im = 0) :
    FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) (seamA D hq) =
      FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (childOutL D hq him.ge) := by
  change FiniteKinkPlumbing.outsideInclusion (T.sign 2 w)
    (FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist (T.sign 2 w) (seamA D hq))) = _
  congr 1
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change ((FiniteCorrectedOuterMark.markingTwist (T.sign 2 w) (seamA D hq)).1 : Plane) =
      (outerRadius (T.kinkCount 2 w) - q.1.im) • eArg q.1.re
    rw [FiniteCorrectedOuterMark.markingTwist_base, him, sub_zero]
    change ((FiniteOuterCoordinates.circleCoordinate _).symm ((q.1.re : ℝ) : loopCircle) : Plane) = _
    rw [FiniteOuterCoordinates.circleCoordinate_symm_coe, phase_eq_eArg]
  · change ((FiniteCorrectedOuterMark.markingTwist (T.sign 2 w) (seamA D hq)).2 : Plane) =
      eArg q.1.re ^ FiniteCorrectedOuterMark.correction (T.sign 2 w) * ((normalRadius / seamDelta T w) • q.2)
    rw [FiniteCorrectedOuterMark.markingTwist_normal]
    change ((FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate _
      ((FiniteOuterCoordinates.circleCoordinate _).symm ((q.1.re : ℝ) : loopCircle))) ^ _ : Circle) : ℂ) * _ = _
    rw [Homeomorph.apply_symm_apply, Circle.coe_zpow]
    congr 2
    exact phase_eq_eArg q.1.re

/-- The parent side at the seam is the ORIGINAL attaching map of the same parameter (half-collar depth zero). -/
theorem eam_seamA {q : ℂ × ℂ} (hq : q ∈ crossSrc D.V (crossEps D)) (him : q.1.im = 0) :
    D.C ⟨_, parent_mem D hq him.le⟩ = eamW T w (seamA D hq) := by
  obtain ⟨a, ha1, ha2, ha⟩ := D.zero ⟨_, parent_mem D hq him.le⟩ (by simp [him])
  rw [ha]
  congr 1
  refine Prod.ext ha1 (Subtype.ext ha2)

/-- **Seam agreement through the ORIGINAL quotient relation `Edge.seam`.** -/
theorem cross_seam_agree {q : ℂ × ℂ} (hq : q ∈ crossSrc D.V (crossEps D)) (him : q.1.im = 0) :
    blockIn T 2 w (FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (childOutL D hq him.ge)) =
      blockIn T 1 (T.children 1 w).1 (D.C ⟨_, parent_mem D hq him.le⟩) := by
  rw [← cm_seamA D hq him, eam_seamA D hq him]
  exact (Quotient.sound (Relation.EqvGen.rel _ _
    (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam 1 w (seamA D hq)))).symm

theorem crossChart_child (q : crossSrc D.V (crossEps D)) (h : 0 ≤ (q : ℂ × ℂ).1.im) :
    crossChart D q = blockIn T 2 w (FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (childOutL D q.2 h)) :=
  dite_eq_left h

theorem crossChart_parent (q : crossSrc D.V (crossEps D)) (h : (q : ℂ × ℂ).1.im ≤ 0) :
    crossChart D q = blockIn T 1 (T.children 1 w).1 (D.C ⟨_, parent_mem D q.2 h⟩) := by
  by_cases h0 : 0 ≤ (q : ℂ × ℂ).1.im
  · rw [crossChart_child D q h0]
    exact cross_seam_agree D q.2 (le_antisymm h h0)
  · exact dite_eq_right h0

/-! ### Continuity -/

theorem continuous_crossChart : Continuous (crossChart D) := by
  let s₁ : Set (crossSrc D.V (crossEps D)) := {q | 0 ≤ (q : ℂ × ℂ).1.im}
  let s₂ : Set (crossSrc D.V (crossEps D)) := {q | (q : ℂ × ℂ).1.im ≤ 0}
  have him : Continuous fun q : crossSrc D.V (crossEps D) => (q : ℂ × ℂ).1.im :=
    contDiff_im_fst.continuous.comp continuous_subtype_val
  have hs₁ : IsClosed s₁ := isClosed_le continuous_const him
  have hs₂ : IsClosed s₂ := isClosed_le him continuous_const
  have hc := (contDiff_childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
    (seamDelta T w)).continuous
  have h₁ : ContinuousOn (crossChart D) s₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : s₁.domRestrict (crossChart D) = fun q : s₁ => blockIn T 2 w (FiniteKinkPlumbing.outsideInclusion (T.sign 2 w)
        (childOutL D q.1.2 q.2)) := by
      funext q; exact crossChart_child D q.1 q.2
    rw [this]
    refine (blockIn T 2 w).continuous.comp ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).continuous.comp ?_)
    exact (((continuous_fst.comp hc).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
      (((continuous_snd.comp hc).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
  have h₂ : ContinuousOn (crossChart D) s₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : s₂.domRestrict (crossChart D) = fun q : s₂ => blockIn T 1 (T.children 1 w).1
        (D.C ⟨_, parent_mem D q.1.2 q.2⟩) := by
      funext q; exact crossChart_parent D q.1 q.2
    rw [this]
    refine (blockIn T 1 _).continuous.comp (D.emb.continuous.comp ?_)
    have hm : Continuous fun q : s₂ => ((((q : crossSrc D.V (crossEps D)) : ℂ × ℂ).1.re,
        ((q : crossSrc D.V (crossEps D)) : ℂ × ℂ).2), -((q : crossSrc D.V (crossEps D)) : ℂ × ℂ).1.im) := by
      have hv : Continuous fun q : s₂ => ((q : crossSrc D.V (crossEps D)) : ℂ × ℂ) :=
        continuous_subtype_val.comp continuous_subtype_val
      exact ((Complex.continuous_re.comp (continuous_fst.comp hv)).prodMk (continuous_snd.comp hv)).prodMk
        (Complex.continuous_im.comp (continuous_fst.comp hv)).neg
    exact hm.subtype_mk _
  have hu : s₁ ∪ s₂ = univ := eq_univ_of_forall fun q => (le_total 0 ((q : ℂ × ℂ).1.im) : _)
  rw [← continuousOn_univ, ← hu]
  exact h₁.union_of_isClosed h₂ hs₁ hs₂

end crossing

/-! ### Injectivity, boundary and the spine -/

section props

variable {T : LevelTree} {w : Vertex T 2} (D : HalfCollarData T w)

theorem outerRadius_gt (n : ℕ) : (1 / 16 : ℝ) < outerRadius n := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hR : outerRadius n = 4 * ((n : ℝ) + 1) := rfl
  rw [hR]; linarith

theorem parent_interior {q : ℂ × ℂ} (hq : q ∈ crossSrc D.V (crossEps D)) (h : q.1.im < 0) :
    D.C ⟨_, parent_mem D hq h.le⟩ ∈ blockInterior (T.sign 1 (T.children 1 w).1) :=
  (D.pos _ (show 0 < -q.1.im by linarith)).1

theorem injective_crossChart : Injective (crossChart D) := by
  have hδ := seamDelta_pos T w
  intro q q' hqq
  have hf := cross_facts D q.2
  have hf' := cross_facts D q'.2
  rcases le_or_gt 0 (q : ℂ × ℂ).1.im with h | h <;> rcases le_or_gt 0 (q' : ℂ × ℂ).1.im with h' | h'
  · rw [crossChart_child D q h, crossChart_child D q' h'] at hqq
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 2 w).injective hqq
    have h2 := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).injective h1
    have hc : childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q =
        childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w)) (seamDelta T w) q' :=
      Prod.ext (congrArg (fun o : FiniteKinkPorts.Outside (T.kinkCount 2 w) => (o.1 : ℂ)) h2)
        (congrArg (fun o : FiniteKinkPorts.Outside (T.kinkCount 2 w) => (o.2 : ℂ)) h2)
    apply Subtype.ext
    have hR := outerRadius_gt (T.kinkCount 2 w)
    rw [← childInvL_childCoord _ _ hδ hf.1 (by linarith [(abs_lt.mp hf.2.2.1).2]), hc,
      childInvL_childCoord _ _ hδ hf'.1 (by linarith [(abs_lt.mp hf'.2.2.1).2])]
  · rw [crossChart_child D q h, crossChart_parent D q' h'.le] at hqq
    exact absurd hqq (child_ne_parent T w rfl _ _ (parent_interior D q'.2 h'))
  · rw [crossChart_parent D q h.le, crossChart_child D q' h'] at hqq
    exact absurd hqq.symm (child_ne_parent T w rfl _ _ (parent_interior D q.2 h))
  · rw [crossChart_parent D q h.le, crossChart_parent D q' h'.le] at hqq
    have h1 := (DistinguishedTorus.isEmbedding_blockIn T 1 _).injective hqq
    have h3 := congrArg Subtype.val (D.emb.injective h1)
    have hre := congrArg (fun p : (ℝ × ℂ) × ℝ => p.1.1) h3
    have hz := congrArg (fun p : (ℝ × ℂ) × ℝ => p.1.2) h3
    have him := congrArg (fun p : (ℝ × ℂ) × ℝ => p.2) h3
    simp only at hre hz him
    exact Subtype.ext (Prod.ext (Complex.ext hre (by linarith)) hz)

/-- The realization of a parent-side point has both components nonzero. -/
theorem collarReal_ne (negative : Bool) {p : (ℝ × ℂ) × ℝ} (hd0 : 0 ≤ p.2) (hd : p.2 < 1 / 16) :
    (collarReal negative p).1 ≠ 0 ∧ (collarReal negative p).2 ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := collarRadius_bounds hd0 (cA negative p).1
  have hnR : normalRadius = 1 / 8 := rfl
  rw [hnR] at h1 h2
  rw [collarReal_eq]
  exact ⟨smul_ne_zero (by linarith) (Circle.coe_ne_zero _), smul_ne_zero (by linarith) (Circle.coe_ne_zero _)⟩

/-- **The crossing chart lies in `T₃ − C₁₋₂`.** -/
theorem crossChart_mem (q : crossSrc D.V (crossEps D)) : crossChart D q ∈ threeStagePrefix T \ lowSpine T := by
  by_cases h0 : 0 ≤ (q : ℂ × ℂ).1.im
  · rw [crossChart_child D q h0]
    exact ThreeStageMeridian.depth2_mem T w _
  · have him : (q : ℂ × ℂ).1.im < 0 := not_le.mp h0
    rw [crossChart_parent D q him.le]
    apply ThreeStageMeridian.child_mem
    obtain ⟨hx, hC⟩ := D.form ⟨_, parent_mem D q.2 him.le⟩
    rw [hC]
    have hf := cross_facts D q.2
    have hne := collarReal_ne (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
      (p := (((q : ℂ × ℂ).1.re, (q : ℂ × ℂ).2), -(q : ℂ × ℂ).1.im)) (show 0 ≤ -(q : ℂ × ℂ).1.im by linarith)
      (show -(q : ℂ × ℂ).1.im < 1 / 16 by linarith [(abs_lt.mp hf.2.2.1).1])
    apply ThreeStageMeridian.local_not_core
    · rw [realization_symm (T.sign 1 (T.children 1 w).1) (T.children 1 w).2]; exact hne.1
    · rw [realization_symm (T.sign 1 (T.children 1 w).1) (T.children 1 w).2]; exact hne.2

theorem childOutL_not_boundary {q : ℂ × ℂ} (hq : q ∈ crossSrc D.V (crossEps D)) (him : 0 < q.1.im) :
    FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (childOutL D hq him.le) ∉ FiniteKinkBoundary.boundarySet _ := by
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff]
  have hf := cross_facts D hq
  have hfree := (child_base_mem (T.kinkCount 2 w) him.le (abs_lt.mp hf.2.2.1).2 (re := q.1.re)).2 him
  rintro (h | h)
  · exact absurd h (ne_of_lt hfree.1)
  · change ‖eArg q.1.re ^ _ * ((normalRadius / seamDelta T w) • q.2)‖ = normalRadius at h
    rw [norm_mul, norm_zpow, norm_eArg, one_zpow, one_mul, norm_smul,
      Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w)).le] at h
    have : normalRadius / seamDelta T w * ‖q.2‖ < normalRadius / seamDelta T w * seamDelta T w :=
      mul_lt_mul_of_pos_left hf.2.1 (div_pos (by norm_num [normalRadius]) (seamDelta_pos T w))
    rw [div_mul_cancel₀ _ (seamDelta_pos T w).ne'] at this
    linarith

theorem childOutL_ne_cell {q : ℂ × ℂ} (hq : q ∈ crossSrc D.V (crossEps D)) (him : 0 ≤ q.1.im)
    (j : Fin (T.kinkCount 2 w)) (p : GlobalSelfPlumbing.LocalPatch (T.sign 2 w j)) :
    FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) (childOutL D hq him) ≠
      FiniteKinkPlumbing.localInclusion (T.sign 2 w) j p := by
  intro h
  obtain ⟨b, hb⟩ := lower_eq_cell _ j p _ h
  have hf := cross_facts D hq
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

end props

/-! ### Openness -/

section openMap

variable {T : LevelTree} {w : Vertex T 2} (D : HalfCollarData T w)

theorem isOpen_crossSrc {V : Set (ℝ × ℂ)} (hV : IsOpen V) (ε : ℝ) : IsOpen (crossSrc V ε) := by
  have h1 : Continuous fun q : ℂ × ℂ => (q.1.re, q.2) := (Complex.continuous_re.comp continuous_fst).prodMk continuous_snd
  have h2 : Continuous fun q : ℂ × ℂ => q.1.im := Complex.continuous_im.comp continuous_fst
  exact (hV.preimage h1).inter (isOpen_lt h2.abs continuous_const)

/-- Back from half-collar parameters to crossing coordinates. -/
def toQ (p : (ℝ × ℂ) × ℝ) : ℂ × ℂ := (⟨p.1.1, -p.2⟩, p.1.2)

theorem continuous_toQ : Continuous toQ := by
  have : toQ = fun p => (((p.1.1 : ℂ) + ((-p.2 : ℝ) : ℂ) * Complex.I), p.1.2) := by
    funext p; refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [toQ]
  rw [this]; fun_prop

theorem toQ_parent (q : ℂ × ℂ) : toQ ((q.1.re, q.2), -q.1.im) = q :=
  Prod.ext (Complex.ext rfl (neg_neg _)) rfl

theorem isOpenMap_crossChart : IsOpenMap (crossChart D) := by
  have hδ := seamDelta_pos T w
  intro W hW
  obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.mp hW
  set W' := V' ∩ crossSrc D.V (crossEps D) with hW'
  have hWo : IsOpen W' := hV'.inter (isOpen_crossSrc D.hV _)
  have hWS : W' ⊆ crossSrc D.V (crossEps D) := inter_subset_right
  -- the parent part, open by the half-collar's open embedding
  set PA : Set (D.V ×ˢ Ico (0 : ℝ) D.ε : Set ((ℝ × ℂ) × ℝ)) := {p | toQ p ∈ W'} with hPA
  have hPAo : IsOpen PA := hWo.preimage (continuous_toQ.comp continuous_subtype_val)
  set A := D.C '' PA with hAdef
  have hA : IsOpen A := D.emb.isOpenMap _ hPAo
  -- the child part
  have hR := outerRadius_gt (T.kinkCount 2 w)
  let XB : Set (FiniteKinkPorts.Outside (T.kinkCount 2 w)) :=
    {o | ((o.1 : ℂ), (o.2 : ℂ)) ∈ childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
      (seamDelta T w) '' W'}
  have hcoords : ∀ {n : ℕ}, Continuous fun o : FiniteKinkPorts.Outside n => ((o.1 : ℂ), (o.2 : ℂ)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hXB : IsOpen XB := hcoords.isOpen_preimage _ (isOpen_childCoord_imageL _ _ hδ hWo (fun q hq =>
    ⟨(cross_facts D (hWS hq)).1, by linarith [(abs_lt.mp (cross_facts D (hWS hq)).2.2.1).2]⟩))
  have hXB_char : ∀ o ∈ XB, ∃ q, ∃ hq : q ∈ W', ∃ him : 0 ≤ q.1.im, o = childOutL D (hWS hq) him := by
    rintro o ⟨q, hq, hc⟩
    have hf := cross_facts D (hWS hq)
    have hnorm : ‖(o.1 : ℂ)‖ = outerRadius (T.kinkCount 2 w) - q.1.im := by
      have h1 : (o.1 : ℂ) = (childCoord (T.kinkCount 2 w) (FiniteCorrectedOuterMark.correction (T.sign 2 w))
          (seamDelta T w) q).1 := (congrArg Prod.fst hc).symm
      rw [h1]
      change ‖(outerRadius (T.kinkCount 2 w) - q.1.im) • eArg q.1.re‖ = _
      rw [norm_smul, norm_eArg, mul_one, Real.norm_of_nonneg (by linarith [(abs_lt.mp hf.2.2.1).2])]
    have him : 0 ≤ q.1.im := by have := mem_closedBall_zero_iff.mp o.1.2.1; linarith
    exact ⟨q, hq, him, Prod.ext (Subtype.ext (congrArg Prod.fst hc).symm) (Subtype.ext (congrArg Prod.snd hc).symm)⟩
  set B := FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) '' XB with hBdef
  have hB : IsOpen B := isOpen_outside_set _ XB hXB fun j p o ho => by
    obtain ⟨q, hq, him, rfl⟩ := hXB_char o ho
    exact childOutL_ne_cell D (hWS hq) him j p
  have hmemB : ∀ q (hq : q ∈ W') (him : 0 ≤ q.1.im),
      FiniteKinkPlumbing.outsideInclusion _ (childOutL D (hWS hq) him) ∈ B :=
    fun q hq him => ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  have hmemA : ∀ q (hq : q ∈ W') (him : q.1.im ≤ 0), D.C ⟨_, parent_mem D (hWS hq) him⟩ ∈ A :=
    fun q hq him => ⟨_, show toQ ((q.1.re, q.2), -q.1.im) ∈ W' by rw [toQ_parent]; exact hq, rfl⟩
  have hAb : ∀ x ∈ A, x ∉ FiniteKinkBoundary.boundarySet _ ∨ ∃ a, x = eamW T w a ∧ cmW T w a ∈ B := by
    rintro x ⟨p, hp, rfl⟩
    rcases (p.2.2.1 : 0 ≤ (p : (ℝ × ℂ) × ℝ).2).lt_or_eq with hpos | hzero
    · exact Or.inl fun hb => absurd ((D.bd p).mp hb) hpos.ne'
    · have hq : toQ p ∈ W' := hp
      have hq0 : (toQ p).1.im = 0 := by change -(p : (ℝ × ℂ) × ℝ).2 = 0; rw [← hzero, neg_zero]
      have hpe : p = ⟨_, parent_mem D (hWS hq) hq0.le⟩ :=
        Subtype.ext (Prod.ext rfl (by change (p : (ℝ × ℂ) × ℝ).2 = -(-(p : (ℝ × ℂ) × ℝ).2); ring))
      refine Or.inr ⟨seamA D (hWS hq), (congrArg D.C hpe).trans (eam_seamA D (hWS hq) hq0), ?_⟩
      rw [cmW, cm_seamA D (hWS hq) hq0]
      exact hmemB _ hq hq0.ge
  have hBb : ∀ y ∈ B, y ∉ FiniteKinkBoundary.boundarySet _ ∨ ∃ a, y = cmW T w a ∧ eamW T w a ∈ A := by
    rintro y ⟨o, ho, rfl⟩
    obtain ⟨q, hq, him, rfl⟩ := hXB_char o ho
    rcases him.lt_or_eq with hlt | heq
    · exact Or.inl (childOutL_not_boundary D (hWS hq) hlt)
    · refine Or.inr ⟨seamA D (hWS hq), (cm_seamA D (hWS hq) heq.symm).symm, ?_⟩
      rw [← eam_seamA D (hWS hq) heq.symm]
      exact hmemA q hq heq.symm.le
  have himage : crossChart D '' (Subtype.val ⁻¹' V') =
      blockIn T 1 (T.children 1 w).1 '' A ∪ blockIn T 2 w '' B := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqW : (q : ℂ × ℂ) ∈ W' := ⟨hq, q.2⟩
      by_cases h0 : 0 ≤ (q : ℂ × ℂ).1.im
      · rw [crossChart_child D q h0]
        exact Or.inr ⟨_, hmemB _ hqW h0, rfl⟩
      · rw [crossChart_parent D q (not_le.mp h0).le]
        exact Or.inl ⟨_, hmemA _ hqW (not_le.mp h0).le, rfl⟩
    · rintro (⟨x, ⟨p, hp, rfl⟩, rfl⟩ | ⟨y, ⟨o, ho, rfl⟩, rfl⟩)
      · have hq : toQ p ∈ W' := hp
        have him : (toQ p).1.im ≤ 0 := by
          change -(p : (ℝ × ℂ) × ℝ).2 ≤ 0; linarith [p.2.2.1]
        have hpe : p = ⟨_, parent_mem D (hWS hq) him⟩ := by
          apply Subtype.ext
          change _ = (((toQ p).1.re, (toQ p).2), -(toQ p).1.im)
          change _ = (((p : (ℝ × ℂ) × ℝ).1.1, (p : (ℝ × ℂ) × ℝ).1.2), -(-(p : (ℝ × ℂ) × ℝ).2))
          rw [neg_neg]
        refine ⟨⟨toQ p, hWS hq⟩, hq.1, ?_⟩
        rw [crossChart_parent D ⟨toQ p, hWS hq⟩ him, ← hpe]
      · obtain ⟨q, hq, him, rfl⟩ := hXB_char o ho
        exact ⟨⟨q, hWS hq⟩, hq.1, crossChart_child D ⟨q, hWS hq⟩ him⟩
  rw [himage]
  exact isOpen_seam_blockUnion T w A B hA hB hAb hBb

/-- **The crossing chart is an open embedding into the ORIGINAL quotient.** -/
theorem isOpenEmbedding_crossChart : IsOpenEmbedding (crossChart D) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_crossChart D) (injective_crossChart D)
    (isOpenMap_crossChart D)

end openMap

/-! ### The frozen target -/

theorem contDiff_toQ : ContDiff ℝ ∞ toQ := by
  have : toQ = fun p => (((p.1.1 : ℂ) + ((-p.2 : ℝ) : ℂ) * Complex.I), p.1.2) := by
    funext p; refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [toQ]
  rw [this]
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd.neg).mul contDiff_const)).prodMk (contDiff_snd.comp contDiff_fst)

theorem crossParentInv_eq (negative : Bool) (c₁ c₂ : ℝ) (x : Ambient) :
    crossParentInv negative c₁ c₂ x = toQ (collarInv negative c₁ c₂ x) := rfl

theorem crossParent_eq (negative : Bool) (q : ℂ × ℂ) :
    crossParent negative q = collarReal negative ((q.1.re, q.2), -q.1.im) := rfl

/-- **The original crossing chart over the open local arc (frozen `localArcCrossingTarget`).** -/
theorem localArcCrossing_holds : localArcCrossingTarget := by
  intro T w τ₀ ζ₀ hτ hζ
  obtain ⟨D, hD0⟩ := halfCollarData_exists T w τ₀ ζ₀ hτ hζ
  have hδ := seamDelta_pos T w
  have hR := outerRadius_gt (T.kinkCount 2 w)
  have hcen : ((τ₀ : ℂ), ζ₀) ∈ crossSrc D.V (crossEps D) :=
    ⟨hD0, by rw [Complex.ofReal_im, abs_zero]; exact crossEps_pos D⟩
  have hpar : ∀ q ∈ crossSrc D.V (crossEps D) ∩ {q : ℂ × ℂ | q.1.im < 0},
      ((q.1.re, q.2), -q.1.im) ∈ D.V ×ˢ Ioo (0 : ℝ) D.ε := fun q hq =>
    ⟨hq.1.1, by linarith [hq.2.out], (parent_mem D hq.1 (le_of_lt hq.2)).2.2⟩
  refine ⟨crossEps D, crossEps_pos D, D.V, D.hV, hD0, D.hVsub, D.c₁, D.c₂, crossChart D,
    isOpenEmbedding_crossChart D, crossChart_mem D, fun q h => ?_, fun q h => ?_, fun q h => ?_, fun q h => ?_,
    ⟨hcen, seamA D hcen, rfl, rfl, (crossChart_child D ⟨_, hcen⟩ (by rw [Complex.ofReal_im])).trans
      (congrArg (blockIn T 2 w) (cm_seamA D hcen (Complex.ofReal_im τ₀)).symm)⟩, ?_, ?_, ?_, ?_,
    (contDiff_childCoord _ _ _).contDiffOn, ?_, ?_, ?_⟩
  · -- parent side: the half-collar
    obtain ⟨hx, hC⟩ := D.form ⟨_, parent_mem D q.2 h⟩
    exact ⟨hx, (crossChart_parent D q h).trans (congrArg (blockIn T 1 _) hC)⟩
  · -- strictly inside: the CP3 local chart
    obtain ⟨-, hx, hC⟩ := D.pos ⟨_, parent_mem D q.2 h.le⟩ (show 0 < -(q : ℂ × ℂ).1.im by linarith)
    exact ⟨hx, (crossChart_parent D q h.le).trans (congrArg (blockIn T 1 _) hC)⟩
  · -- child side: the ORIGINAL outside chart at the twisted childCoord
    have hf := cross_facts D q.2
    refine ⟨⟨(child_base_mem (T.kinkCount 2 w) h.le (abs_lt.mp hf.2.2.1).2 (re := (q : ℂ × ℂ).1.re)).2 h, ?_⟩,
      crossChart_child D q h.le⟩
    change ‖eArg (q : ℂ × ℂ).1.re ^ _ * ((normalRadius / seamDelta T w) • (q : ℂ × ℂ).2)‖ < normalRadius
    rw [norm_mul, norm_zpow, norm_eArg, one_zpow, one_mul, norm_smul,
      Real.norm_of_nonneg (div_pos (by norm_num [normalRadius]) hδ).le]
    have : normalRadius / seamDelta T w * ‖(q : ℂ × ℂ).2‖ < normalRadius / seamDelta T w * seamDelta T w :=
      mul_lt_mul_of_pos_left hf.2.1 (div_pos (by norm_num [normalRadius]) hδ)
    rwa [div_mul_cancel₀ _ hδ.ne'] at this
  · -- the seam: exact corrected mark and the parent's attaching map
    exact ⟨seamA D q.2, rfl, rfl, (crossChart_child D q h.ge).trans (congrArg (blockIn T 2 w) (cm_seamA D q.2 h).symm),
      (crossChart_parent D q h.le).trans (congrArg (blockIn T 1 _) (eam_seamA D q.2 h))⟩
  · -- parent coordinates are C^∞ on the open negative half
    intro q hq
    have hm : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ((q.1.re, q.2), -q.1.im)) q :=
      ((contDiff_re_fst.prodMk contDiff_snd).prodMk contDiff_im_fst.neg).contDiffAt
    have hc := cda_collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
      (p := ((q.1.re, q.2), -q.1.im)) (show -q.1.im ≠ 0 from (neg_pos.mpr (show q.1.im < 0 from hq.2)).ne')
    exact (hc.comp q hm).contDiffWithinAt
  · -- the open negative-half image
    have hJ := D.openJ
    have hcJ : ContinuousOn (crossParentInv (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) D.c₁ D.c₂)
        (collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) '' (D.V ×ˢ Ioo (0 : ℝ) D.ε)) :=
      continuous_toQ.comp_continuousOn (D.cont.mono (image_mono (prod_mono subset_rfl Ioo_subset_Ico_self)))
    have he : crossParent (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) '' (crossSrc D.V (crossEps D) ∩ {q | q.1.im < 0}) =
        collarReal (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) '' (D.V ×ˢ Ioo (0 : ℝ) D.ε) ∩
          crossParentInv (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) D.c₁ D.c₂ ⁻¹'
            (crossSrc D.V (crossEps D) ∩ {q | q.1.im < 0}) := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨⟨_, hpar q hq, rfl⟩, ?_⟩
        rw [mem_preimage, crossParentInv_eq, crossParent_eq,
          D.left _ ⟨(hpar q hq).1, (hpar q hq).2.1.le, (hpar q hq).2.2⟩, toQ_parent]
        exact hq
      · rintro ⟨⟨p, hp, rfl⟩, hq⟩
        refine ⟨_, hq, ?_⟩
        rw [crossParentInv_eq, D.left p ⟨hp.1, hp.2.1.le, hp.2.2⟩, crossParent_eq]
        exact congrArg _ (Prod.ext rfl (neg_neg _))
    rw [he]
    exact hcJ.isOpen_inter_preimage hJ ((isOpen_crossSrc D.hV _).inter (isOpen_lt contDiff_im_fst.continuous continuous_const))
  · -- the explicit parent inverse is C^∞ there
    refine (contDiff_toQ.comp_contDiffOn D.smoothG).mono ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, hpar q hq, rfl⟩
  · -- and a left inverse
    intro q hq
    rw [crossParentInv_eq, crossParent_eq, D.left _ ⟨(hpar q hq).1, (hpar q hq).2.1.le, (hpar q hq).2.2⟩, toQ_parent]
  · -- the open positive-half image
    exact isOpen_childCoord_imageL _ _ hδ ((isOpen_crossSrc D.hV _).inter (isOpen_lt continuous_const
      contDiff_im_fst.continuous)) (fun q hq => ⟨(cross_facts D hq.1).1,
        by linarith [(abs_lt.mp (cross_facts D hq.1).2.2.1).2]⟩)
  · -- the explicit child inverse is C^∞ there
    refine (contDiffOn_childInvL _ _ _).mono ?_
    rintro _ ⟨q, hq, rfl⟩
    exact childCoord_mem_childDom _ _ _ (cross_facts D hq.1).1 (by linarith [(abs_lt.mp (cross_facts D hq.1).2.2.1).2])
  · -- and a left inverse
    intro q hq
    exact childInvL_childCoord _ _ hδ (cross_facts D hq.1).1 (by linarith [(abs_lt.mp (cross_facts D hq.1).2.2.1).2])

end Poincare4D.ThreeStageSmoothAtlas
