import SeamNullityTarget

/-!
# CL-ACTUAL-SEAM-WORKING-NULLITY: the two frozen geometric leaves

**Leaf 1 (`pushOffInterior_holds : pushOffInteriorTarget`).** The ORIGINAL `jointPush` is pasted on the closed source
pieces (`pushOff_on_outerPiece`, `pushOff_on_holePiece`):
- outer piece: an outside point. `outsideInclusion_interior_iff` is exactly the two strict bounds.
- hole piece of a port `(k, b)`: a local sheet point. By `localSheet_realization`, the normal `w` is one realization
  coordinate, the second for `b = false` and, through `signedSwap` and `norm_planeTwist`, the first for `b = true`, for
  either sign. `localInclusion_interior_iff` then needs only `‖w‖ < normalRadius`.

`n = 0` needs no extra premise: there are no hole pieces.

**Leaf 2 (`depthTwoContractionInSeam_holds : depthTwoContractionInSeamTarget`).** The FIXED map `depthTwoRadial`,
unchanged, at every time:
- `t = 0`: by `pushOff_outerCircle` it is the ORIGINAL corrected longitude `outerMark (depthTwoMark θ)`, that is
  `correctedMark` of `(circleCoordinate.symm (faceTheta + θ), longitudeNormal)`. Its normal has norm
  `meridianRadius = normalRadius / 2` (`markingTwist_norm`), so `seam_mem_saSet` places it in `saSet T v` at EVERY
  angle, including both former junctions.
- `t > 0`: the source radius is `(1 − t) · outerRadius < outerRadius` and the normal norm is at most
  `meridianRadius < normalRadius`. Leaf 1 gives a non-boundary point of the child block, which is a child-interior point
  of the footprint. This includes `t = 1`, where both coordinates are zero.
- low-spine avoidance at all times: `depth2_mem`.

`F` is the literal map with subtype continuity from `continuous_shrinkSource`, `continuous_shrinkNormal`,
`continuous_depthTwoMark` and `jointPush.continuous`. It is NOT the old existential null homotopy recast into `W`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualSeamAtlasNullityDispatch

open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian
open ThreeStageSmoothAtlas

/-- **Leaf 1.** Strictly inside both the source and the normal disk, the ORIGINAL joint push-off is a non-boundary
block point. -/
theorem pushOffInterior_holds : pushOffInteriorTarget := by
  intro n sign x w hx hw
  change FiniteNormalPushOff.pushOff sign w x ∈ blockInterior sign
  rcases FiniteKinkCore.source_cases x with ho | ⟨a, ha⟩
  · rw [FiniteNormalPushOff.pushOff_on_outerPiece sign w ⟨x, ho⟩]
    exact (outsideInclusion_interior_iff sign _).mpr ⟨hx, hw⟩
  · rw [FiniteNormalPushOff.pushOff_on_holePiece sign a w ⟨x, ha⟩]
    change FiniteKinkPlumbing.localInclusion sign a.1 _ ∈ blockInterior sign
    rw [localInclusion_interior_iff, GlobalPlumbingPushOff.localSheet_realization]
    rcases a with ⟨k, b⟩
    cases b
    · right
      exact hw
    · left
      simp only [ite_true, KinkyPlumbing.signedSwap_apply, KinkyPlumbing.norm_planeTwist]
      exact hw

/-! ### Leaf 2: the fixed radial contraction stays in the SAME seam footprint -/

section radial

variable (T : LevelTree) (u : Vertex T 2)

/-- The source point of the child generator longitude, on the outer circle of the depth-2 source disk. -/
def radialBase (θ : loopCircle) : FiniteKinkCore.SourceDisk (T.kinkCount 2 u) :=
  ⟨((depthTwoMark T u θ).1 : Plane), sphere_subset_closedBall (depthTwoMark T u θ).1.2⟩

theorem depthTwoRadial_eq (p : I × loopCircle) :
    depthTwoRadial T u p = blockIn T 2 u (FiniteNormalPushOff.jointPush (T.sign 2 u)
      (shrinkSource _ p.1 (radialBase T u p.2), shrinkNormal p.1 (depthTwoMark T u p.2).2)) := rfl

theorem continuous_radialBase : Continuous (radialBase T u) :=
  (continuous_subtype_val.comp (continuous_fst.comp (continuous_depthTwoMark T u))).subtype_mk _

theorem continuous_depthTwoRadial : Continuous (depthTwoRadial T u) :=
  (blockIn T 2 u).continuous.comp ((FiniteNormalPushOff.jointPush _).continuous.comp
    (((continuous_shrinkSource _).comp (continuous_fst.prodMk ((continuous_radialBase T u).comp continuous_snd))).prodMk
      (continuous_shrinkNormal.comp (continuous_fst.prodMk
        (continuous_snd.comp ((continuous_depthTwoMark T u).comp continuous_snd))))))

theorem depthTwoRadial_mem (p : I × loopCircle) : depthTwoRadial T u p ∈ threeStagePrefix T \ lowSpine T :=
  depth2_mem T u _

/-- The normal of the longitude keeps the norm `meridianRadius = normalRadius / 2` through `markingTwist`. -/
theorem depthTwoMark_normal_lt (θ : loopCircle) : ‖((depthTwoMark T u θ).2 : Plane)‖ < normalRadius := by
  unfold depthTwoMark
  rw [FiniteCorrectedOuterMark.markingTwist_norm]
  change ‖((meridianRadius : ℝ) : ℂ)‖ < normalRadius
  rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num [meridianRadius, normalRadius])]
  norm_num [meridianRadius, normalRadius]

theorem radialBase_norm (θ : loopCircle) :
    ‖(radialBase T u θ : Plane)‖ = FiniteKinkPorts.outerRadius (T.kinkCount 2 u) :=
  mem_sphere_zero_iff_norm.mp (depthTwoMark T u θ).1.2

/-- **Time zero is the ORIGINAL corrected longitude.** -/
theorem depthTwoRadial_zero (θ : loopCircle) : depthTwoRadial T u (0, θ) = (depthTwoLoop T u θ).val := by
  rw [depthTwoRadial_eq]
  have hs : shrinkSource _ (0, θ).1 (radialBase T u (0, θ).2) = radialBase T u θ := Subtype.ext (by simp [shrinkSource])
  have hn : shrinkNormal (0, θ).1 (depthTwoMark T u (0, θ).2).2 = (depthTwoMark T u θ).2 :=
    Subtype.ext (by simp [shrinkNormal])
  rw [hs, hn]
  change blockIn T 2 u (FiniteNormalPushOff.pushOff (T.sign 2 u) (depthTwoMark T u θ).2 (radialBase T u θ)) = _
  unfold radialBase
  rw [FiniteNormalPushOff.pushOff_outerCircle]
  rfl

/-- **Time one is the centre of the depth-2 core disk, for every angle.** -/
theorem depthTwoRadial_one (θ : loopCircle) : depthTwoRadial T u (1, θ) = depthTwoRadial T u (1, 0) := by
  rw [depthTwoRadial_eq, depthTwoRadial_eq]
  have hs : ∀ x, shrinkSource (T.kinkCount 2 u) 1 x =
      ⟨0, by simp [(FiniteKinkPorts.outerRadius_pos (T.kinkCount 2 u)).le]⟩ :=
    fun x => Subtype.ext (by simp [shrinkSource])
  have hn : ∀ w, shrinkNormal 1 w = ⟨0, by simp⟩ := fun w => Subtype.ext (by simp [shrinkNormal])
  change blockIn T 2 u (FiniteNormalPushOff.jointPush (T.sign 2 u)
      (shrinkSource _ 1 (radialBase T u θ), shrinkNormal 1 (depthTwoMark T u θ).2)) =
    blockIn T 2 u (FiniteNormalPushOff.jointPush (T.sign 2 u)
      (shrinkSource _ 1 (radialBase T u 0), shrinkNormal 1 (depthTwoMark T u 0).2))
  rw [hs, hs, hn, hn]

/-- At positive time both strict bounds hold, so the radial point is a non-boundary point of the child block. -/
theorem depthTwoRadial_interior (p : I × loopCircle) (ht : 0 < (p.1 : ℝ)) :
    FiniteNormalPushOff.jointPush (T.sign 2 u)
      (shrinkSource _ p.1 (radialBase T u p.2), shrinkNormal p.1 (depthTwoMark T u p.2).2) ∈
      blockInterior (T.sign 2 u) := by
  have hR := FiniteKinkPorts.outerRadius_pos (T.kinkCount 2 u)
  have h1 : (1 : ℝ) - p.1 < 1 := by linarith
  have h0 : (0 : ℝ) ≤ 1 - p.1 := by linarith [p.1.2.2]
  refine pushOffInterior_holds _ _ _ _ ?_ ?_
  · change ‖(1 - (p.1 : ℝ)) • (radialBase T u p.2 : Plane)‖ < _
    rw [norm_smul, Real.norm_of_nonneg h0, radialBase_norm]
    nlinarith
  · change ‖(1 - (p.1 : ℝ)) • ((depthTwoMark T u p.2).2 : Plane)‖ < _
    rw [norm_smul, Real.norm_of_nonneg h0]
    have hw := depthTwoMark_normal_lt T u p.2
    have hn0 := norm_nonneg ((depthTwoMark T u p.2).2 : Plane)
    nlinarith

/-- **Every time, the SAME footprint.** Time zero is a corrected seam point, covered at every angle including both
former junctions (`seam_mem_saSet`); positive time is a child-block interior point. -/
theorem depthTwoRadial_mem_saSet (v : Vertex T 1) (hu : (T.children 1 u).1 = v) (p : I × loopCircle) :
    (⟨depthTwoRadial T u p, depthTwoRadial_mem T u p⟩ : ThreeStageLowSpineComplement T) ∈ saSet T v := by
  obtain ⟨t, θ⟩ := p
  rcases eq_or_lt_of_le t.2.1 with ht | ht
  · have ht0 : t = 0 := Subtype.ext ht.symm
    subst ht0
    let b : FiniteKinkPorts.OuterTorus (T.kinkCount 2 u) :=
      ((FiniteOuterCoordinates.circleCoordinate _).symm
        (faceTheta (T.sign 1 (T.children 1 u).1 (T.children 1 u).2) + θ), longitudeNormal)
    have hb : ‖(b.2 : ℂ)‖ < normalRadius := by
      change ‖((meridianRadius : ℝ) : ℂ)‖ < normalRadius
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num [meridianRadius, normalRadius])]
      norm_num [meridianRadius, normalRadius]
    have hval : depthTwoRadial T u (0, θ) =
        blockIn T 2 u (FiniteCorrectedOuterMark.correctedMark (T.sign 2 u) b) :=
      depthTwoRadial_zero T u θ
    have he : (⟨depthTwoRadial T u (0, θ), depthTwoRadial_mem T u (0, θ)⟩ : ThreeStageLowSpineComplement T) =
        ⟨_, depth2_mem T u (FiniteCorrectedOuterMark.correctedMark (T.sign 2 u) b)⟩ := Subtype.ext hval
    rw [he]
    exact seam_mem_saSet T v u hu b hb _
  · exact Or.inl (Or.inl (Or.inr ⟨u, hu, Or.inl ⟨_, depthTwoRadial_interior T u (t, θ) ht, rfl⟩⟩))

end radial

/-- **Leaf 2.** The fixed radial contraction of the child generator longitude, as a genuinely continuous map into the
SAME seam footprint `saSet T v`, with the literal formula, the ORIGINAL corrected longitude at time zero and a
constant endpoint. -/
theorem depthTwoContractionInSeam_holds : depthTwoContractionInSeamTarget := by
  intro T v u hu
  refine ⟨fun p => ⟨depthTwoRadial_mem T u p, depthTwoRadial_mem_saSet T u v hu p⟩,
    ⟨fun p => ⟨⟨depthTwoRadial T u p, depthTwoRadial_mem T u p⟩, depthTwoRadial_mem_saSet T u v hu p⟩,
      ((continuous_depthTwoRadial T u).subtype_mk _).subtype_mk _⟩,
    fun p => rfl, fun θ => depthTwoRadial_zero T u θ, fun θ => ?_⟩
  exact Subtype.ext (Subtype.ext (depthTwoRadial_one T u θ))

end Poincare4D.ActualSeamAtlasNullityDispatch
