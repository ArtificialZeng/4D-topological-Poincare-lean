import TorusCommutatorTarget

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP2 leaf L3: the descended meridian is a torus square, proved

We prove the frozen `torusCommutatorTarget`.

**Part A: the single plumbing.** At the crossing `ℓ_B` the local coordinates are
`(-gap/2, P + shear(u, v))`, and `polarMap` puts them on the face-B torus. The shear is
- positive: `(u/2 + v, -u/2)`;
- negative: `(u/2 - v, u/2)`.

In the negative case, the transverse range keeps `ℓ_B + u/2` on the right piece of `graph`.

**`coreCircle_face`.** The generator core curve meets the face-B torus only at `P`.
- On the local half, the second radius forces `σ = -gap/2`, hence `ℓ = ℓ_B` (`longitudinal_of_face`),
  hence the angles `P`.
- On the outside half, a coincidence would be a port point, which has a coordinate of norm `pR`; the
  face-B torus has norms `nR` and `nR + gap/2`.

**Part B: the root block.**
- Face-B torus points are boundary points of the root, off the outer torus.
- **`face_track_cylinder`.** Suppose the SDR image of a face-B torus point equals a cylinder point
  with `t < 1`.
  - A cylinder of another kink lies in another compact block.
  - For the same kink, the CP1b injectivity `track_injective` makes the torus point a generator core
    point, so its angles are `P`.
- **`torusLoopPoint_mem`.** For `0 < s < 1`, every face-B torus point off `P` lies in `T₃ − C₁₋₂`.
- **`explicitAttach_face`.** The parent's explicit attaching map at the crossing, with normal `w`, is
  the face-B torus point at `P + shear((δ/nR) w)`. This uses the corrected tube coordinates, the local
  half of the periodic family and `localCoordinates`.

**Part C: the homotopy.** Three stages, all in angle coordinates around `P`, with nonzero displacement
of sup-norm at most `π`, so never at `P` modulo `2π`:
1. rotate the phase `c` to `1`;
2. deform the shear linearly to the identity (determinant `(1 - τ + 2τ²)/2 > 0`);
3. push radially to the boundary of the square of half-side `π`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ThreeStageMeridian

open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex_unique)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open BoundaryPeriodicLocal (gap)

/-- The linear part of the local angles at the crossing. -/
def faceShear (negative : Bool) (u v : ℝ) : ℝ × ℝ :=
  if negative then (u / 2 - v, u / 2) else (u / 2 + v, -u / 2)

theorem gap_eq : gap = normalRadius := by
  norm_num [gap, portRadius, normalRadius]

theorem weight_face : BoundaryPeriodicLocal.weight (-(gap / 2)) = 1 := by
  norm_num [BoundaryPeriodicLocal.weight, gap, portRadius, normalRadius]

theorem localCoordinates_face (negative : Bool) (u v : ℝ) (hu : -gap < u) :
    BoundaryPeriodicLocal.localCoordinates negative (faceLongitudinal negative, u, v) =
      (-(gap / 2), (facePuncture negative).1 + (faceShear negative u v).1,
        (facePuncture negative).2 + (faceShear negative u v).2) := by
  cases negative
  · change BoundaryPeriodicLocal.angleMap false
        (-(gap / 2), Real.pi / 2 + u / 2, v) = _
    simp only [BoundaryPeriodicLocal.angleMap, weight_face, BoundaryPeriodicLocal.epsilon,
      BoundaryPeriodicLocal.phaseConstant, facePuncture, faceShear, Bool.false_eq_true, ↓reduceIte]
    ext <;> simp <;> ring
  · have hr : 3 * Real.pi / 2 ≤ 3 * Real.pi / 2 + gap / 2 + u / 2 := by linarith
    have hg := BoundaryLocalFlowbox.graph_right hr
    change BoundaryPeriodicLocal.angleMap true
        ((BoundaryLocalFlowbox.graph (3 * Real.pi / 2 + gap / 2 + u / 2) -
            (3 * Real.pi / 2 + gap / 2) + u / 2) / 2,
          (BoundaryLocalFlowbox.graph (3 * Real.pi / 2 + gap / 2 + u / 2) +
            (3 * Real.pi / 2 + gap / 2) + 3 * u / 2) / 2, v) = _
    rw [hg]
    have hs : (3 * Real.pi - (3 * Real.pi / 2 + gap / 2 + u / 2) - (3 * Real.pi / 2 + gap / 2) + u / 2) / 2 =
        -(gap / 2) := by ring
    rw [hs]
    simp only [BoundaryPeriodicLocal.angleMap, weight_face, BoundaryPeriodicLocal.epsilon,
      BoundaryPeriodicLocal.phaseConstant, facePuncture, faceShear, ↓reduceIte]
    ext <;> simp <;> ring

theorem polarMap_face (a : ℝ × ℝ) :
    BoundaryPeriodicLocal.polarMap (-(gap / 2), a.1, a.2) = faceAmbient a := by
  have h1 : LocalPlumbingBoundary.firstRadius normalRadius (-(gap / 2)) = normalRadius := by
    norm_num [LocalPlumbingBoundary.firstRadius, gap, portRadius, normalRadius]
  have h2 : LocalPlumbingBoundary.secondRadius normalRadius (-(gap / 2)) = faceRadius := by
    norm_num [LocalPlumbingBoundary.secondRadius, faceRadius, gap, portRadius, normalRadius]
  simp only [BoundaryPeriodicLocal.polarMap, h1, h2, faceAmbient]


theorem exists_interval_rep (θ : loopCircle) : ∃ t : I, θ = ((t : ℝ) : loopCircle) := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩
    apply QuotientAddGroup.eq.mpr
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-⌊x⌋, ?_⟩
    simp only [Int.fract, zsmul_eq_mul, mul_one, Int.cast_neg]
    ring

theorem realization_facePatch (negative : Bool) (a : ℝ × ℝ) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (facePatch negative a) = faceAmbient a := by
  change ((KinkyPlumbing.closedPlumbingHomeomorph negative _)
    ((KinkyPlumbing.closedPlumbingHomeomorph negative _).symm ⟨faceAmbient a, faceAmbient_mem a⟩) :
      KinkyPlumbing.Ambient) = _
  rw [Homeomorph.apply_symm_apply]

theorem faceAmbient_norm_fst (a : ℝ × ℝ) : ‖(faceAmbient a).1‖ = normalRadius := by
  change ‖normalRadius • (Circle.exp a.1 : Plane)‖ = _
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by norm_num [normalRadius])]

theorem faceRadius_pos : 0 < faceRadius := by
  norm_num [faceRadius, gap, portRadius, normalRadius]

theorem faceAmbient_norm_snd (a : ℝ × ℝ) : ‖(faceAmbient a).2‖ = faceRadius := by
  change ‖faceRadius • (Circle.exp a.2 : Plane)‖ = _
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg faceRadius_pos.le]

theorem faceAmbient_eq_iff (a b : ℝ × ℝ) (h : faceAmbient a = faceAmbient b) :
    Circle.exp a.1 = Circle.exp b.1 ∧ Circle.exp a.2 = Circle.exp b.2 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change normalRadius • (Circle.exp a.1 : Plane) = normalRadius • (Circle.exp b.1 : Plane) at h1
  change faceRadius • (Circle.exp a.2 : Plane) = faceRadius • (Circle.exp b.2 : Plane) at h2
  exact ⟨Circle.ext (smul_right_injective Plane (by norm_num [normalRadius]) h1),
    Circle.ext (smul_right_injective Plane faceRadius_pos.ne' h2)⟩

theorem faceShear_zero (negative : Bool) : faceShear negative 0 0 = (0, 0) := by
  cases negative <;> simp [faceShear]

/-- The local longitudinal parameter of a generator point on the face-B torus. -/
theorem longitudinal_of_face (negative : Bool) (ℓ : ℝ)
    (h : (BoundaryPeriodicLocal.localCoordinates negative (ℓ, 0, 0)).1 = -(gap / 2)) :
    ℓ = faceLongitudinal negative := by
  have hg := BoundaryPeriodicLocal.gap_pos
  cases negative
  · change -ℓ = -(gap / 2) at h
    change ℓ = gap / 2
    linarith
  · change (BoundaryLocalFlowbox.graph (ℓ + 0 / 2) - ℓ + 0 / 2) / 2 = -(gap / 2) at h
    change ℓ = 3 * Real.pi / 2 + gap / 2
    simp only [zero_div, add_zero] at h
    have hπ := Real.pi_pos
    by_cases h1 : ℓ ≤ Real.pi / 2
    · rw [BoundaryLocalFlowbox.graph_left h1] at h
      linarith
    · by_cases h2 : ℓ ≤ 3 * Real.pi / 2
      · rw [BoundaryLocalFlowbox.graph_middle (le_of_not_ge h1) h2] at h
        linarith
      · rw [BoundaryLocalFlowbox.graph_right (le_of_not_ge h2)] at h
        linarith

/-- **The generator core curve meets the face-B torus only at the puncture.** -/
theorem coreCircle_face (negative : Bool) (θ : loopCircle) (a : ℝ × ℝ)
    (h : (BoundaryPeriodicFamily.coreCircle negative θ : GlobalSelfPlumbing.Space negative) =
      GlobalSelfPlumbing.localInclusion negative (facePatch negative a)) :
    Circle.exp a.1 = Circle.exp (facePuncture negative).1 ∧
      Circle.exp a.2 = Circle.exp (facePuncture negative).2 := by
  obtain ⟨t, rfl⟩ := exists_interval_rep θ
  rw [BoundaryPeriodicFamily.coreCircle_apply, BoundaryPeriodicFamily.periodicFamily_interval] at h
  unfold ParametricCirclePasting.closedPath at h
  rw [Path.trans_apply] at h
  split_ifs at h with ht
  · change GlobalSelfPlumbing.localInclusion negative
        ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).symm
          ⟨BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates negative
            (BoundaryPeriodicLocal.longitudinal negative ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩,
              0, 0)), _⟩) = _ at h
    have hloc := (GlobalSelfPlumbing.isClosedEmbedding_localInclusion negative).injective h
    have hval := congrArg (fun q => ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius) q) : KinkyPlumbing.Ambient)) hloc
    simp only [Homeomorph.apply_symm_apply] at hval
    have hfa : ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)
        (facePatch negative a)) : KinkyPlumbing.Ambient) = faceAmbient a := by
      unfold facePatch
      rw [Homeomorph.apply_symm_apply]
    rw [hfa] at hval
    set ℓ := BoundaryPeriodicLocal.longitudinal negative ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩
    set L := BoundaryPeriodicLocal.localCoordinates negative (ℓ, 0, 0) with hL
    have hn2 := congrArg (fun p : KinkyPlumbing.Ambient => ‖p.2‖) hval
    change ‖LocalPlumbingBoundary.secondRadius normalRadius L.1 • (Circle.exp L.2.2 : Plane)‖ =
      ‖(faceAmbient a).2‖ at hn2
    rw [norm_smul, Circle.norm_coe, mul_one, faceAmbient_norm_snd] at hn2
    have hσ : L.1 = -(gap / 2) := by
      have hg := BoundaryPeriodicLocal.gap_pos
      dsimp [LocalPlumbingBoundary.secondRadius, faceRadius] at hn2
      rw [abs_of_nonneg (by have := le_max_right (-L.1) 0; nlinarith [normalRadius_pos])] at hn2
      by_cases hs : 0 ≤ -L.1
      · rw [max_eq_left hs] at hn2
        linarith
      · rw [max_eq_right (le_of_not_ge hs)] at hn2
        linarith
    have hℓ := longitudinal_of_face negative ℓ hσ
    rw [hL, hℓ, localCoordinates_face negative 0 0 (by linarith [BoundaryPeriodicLocal.gap_pos]),
      faceShear_zero] at hval
    simp only [add_zero] at hval
    have hp := polarMap_face (facePuncture negative)
    rw [show ((facePuncture negative).1, (facePuncture negative).2) = facePuncture negative from rfl] at hval
    rw [hp] at hval
    obtain ⟨h1, h2⟩ := faceAmbient_eq_iff _ _ hval
    exact ⟨h1.symm, h2.symm⟩
  · exfalso
    obtain ⟨o, ho⟩ : ∃ o, ((ParametricCirclePasting.returnPath (BoundaryPeriodicFamily.localFamily negative)
        (BoundaryPeriodicFamily.outsideFamily negative) (BoundaryPeriodicFamily.faces_zero negative)
        (BoundaryPeriodicFamily.faces_one negative) BoundaryPeriodicFamily.zeroTransverse
        ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩ : GlobalPlumbingBoundaryDefs.BoundarySpace negative) :
          GlobalSelfPlumbing.Space negative) = GlobalSelfPlumbing.outsideInclusion negative o := ⟨_, rfl⟩
    rw [ho] at h
    obtain ⟨⟨b, sv⟩, ha, -⟩ := (adjunction_cell_eq_lower_iff (GlobalSelfPlumbing.localPorts negative)
      GlobalSelfPlumbing.outsidePorts GlobalSelfPlumbing.injective_outsidePorts (facePatch negative a) o).mp h.symm
    have hr := congrArg (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)) ha
    rw [GlobalPlumbingCore.localPorts_realization, realization_facePatch] at hr
    have hs := mem_sphere_zero_iff_norm.mp sv.1.2
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hr
      have := congrArg (fun p : KinkyPlumbing.Ambient => ‖p.1‖) hr
      simp only [faceAmbient_norm_fst] at this
      rw [hs] at this
      norm_num [portRadius, normalRadius] at this
    · simp only [↓reduceIte, KinkyPlumbing.signedSwap_apply] at hr
      have := congrArg (fun p : KinkyPlumbing.Ambient => ‖p.2‖) hr
      simp only [faceAmbient_norm_snd, norm_planeTwist] at this
      rw [hs] at this
      norm_num [portRadius, faceRadius, gap, normalRadius] at this


/-! ### Part B: the face-B torus in the root block -/

variable {n : ℕ}

theorem facePatch_boundary (negative : Bool) (a : ℝ × ℝ) :
    facePatch negative a ∈ GlobalPlumbingBoundaryDefs.localBoundary negative := by
  change ¬ (‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
    (facePatch negative a)).1‖ < normalRadius ∨ ‖(KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius) (facePatch negative a)).2‖ < normalRadius)
  rw [realization_facePatch, faceAmbient_norm_fst, faceAmbient_norm_snd]
  push Not
  exact ⟨le_rfl, by norm_num [faceRadius, gap, portRadius, normalRadius]⟩

theorem faceLocal_boundary (sign : Fin n → Bool) (k : Fin n) (a : ℝ × ℝ) :
    FiniteKinkPlumbing.localInclusion sign k (facePatch (sign k) a) ∈ FiniteKinkBoundary.boundarySet sign :=
  (FiniteKinkBoundary.localInclusion_mem_iff sign k _).mpr (facePatch_boundary (sign k) a)

theorem faceLocal_ne_outerMark (sign : Fin n → Bool) (k : Fin n) (a : ℝ × ℝ)
    (b : FiniteKinkPorts.OuterTorus n) :
    FiniteKinkPlumbing.localInclusion sign k (facePatch (sign k) a) ≠ FiniteKinkPlumbing.outerMark sign b :=
  fun h => disjoint_left.mp (FiniteKinkPlumbing.disjoint_outerMark_locals sign) ⟨b, h.symm⟩ ⟨_, rfl⟩

theorem explicitAttach_core_eq_block (sign : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n)
    (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (count k))) :
    CoreFramedTubeBridge.explicitAttachMap sign count k (z, GlobalPlumbingCore.normalZero) =
      CassonDesignRealization.ArbitraryFinite.block sign k
        (BoundaryPeriodicFamily.coreCircle (sign k) (FiniteOuterCoordinates.circleCoordinate (count k) z)) := by
  change ExplicitFiniteGeneratorTubes.tube sign k (FiniteOuterCoordinates.torusCoordinates (count k)
    (ExplicitFiniteGeneratorTubes.radius sign k) (ExplicitFiniteGeneratorTubes.radius_pos sign k)
    (z, GlobalPlumbingCore.normalZero)) = _
  rw [FiniteOuterCoordinates.torusCoordinates_core, ← CassonDesignRealization.ArbitraryFinite.block_tube,
    ← ExplicitProtectedTube.tube_center]
  rfl

theorem face_track_cylinder (T : LevelTree) (v : Vertex T 1) (s : I) (a : ℝ × ℝ) (hs : (s : ℝ) < 1)
    (w' : Vertex T 1) (t' : I) (z' : ChildCircle T w') (ht' : (t' : ℝ) < 1)
    (h : torusLoopPoint T v s a = attachCylinder T w' (t', z')) :
    Circle.exp a.1 = Circle.exp (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v))).1 ∧
      Circle.exp a.2 = Circle.exp (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v))).2 := by
  change blockIn T 0 (T.children 0 v).1 (FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 v).1)
      (s, FiniteKinkPlumbing.localInclusion (T.sign 0 (T.children 0 v).1) (T.children 0 v).2
        (facePatch (T.sign 0 (T.children 0 v).1 (T.children 0 v).2) a))) =
    blockIn T 0 (T.children 0 w').1 (FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 w').1)
      (t', CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (T.children 0 w').1)
        (fun _ => T.kinkCount 1 w') (T.children 0 w').2 (z', GlobalPlumbingCore.normalZero))) at h
  change Circle.exp a.1 = Circle.exp (facePuncture (T.sign 0 (T.children 0 v).1 (T.children 0 v).2)).1 ∧
      Circle.exp a.2 = Circle.exp (facePuncture (T.sign 0 (T.children 0 v).1 (T.children 0 v).2)).2
  generalize T.children 0 v = c at h ⊢
  generalize T.children 0 w' = c' at h
  obtain ⟨u, k⟩ := c
  obtain ⟨u', k'⟩ := c'
  obtain rfl : u' = u := (rootVertex_unique T u').trans (rootVertex_unique T u).symm
  have hp := blockIn_root_injective T u' h
  by_cases hkk : k = k'
  · subst hkk
    obtain ⟨-, hy⟩ := track_injective (T.sign 0 u') _ _ (faceLocal_boundary (T.sign 0 u') k a)
      (CoreFramedTubeBridge.explicitAttachMap_mem_boundary (T.sign 0 u') (fun _ => T.kinkCount 1 w') k _)
      (faceLocal_ne_outerMark (T.sign 0 u') k a)
      (explicitAttach_ne_outerMark (T.sign 0 u') (T.kinkCount 1 w') k _) s t' hs ht' hp
    rw [explicitAttach_core_eq_block] at hy
    have hb : CassonDesignRealization.ArbitraryFinite.block (T.sign 0 u') k
        (GlobalSelfPlumbing.localInclusion (T.sign 0 u' k) (facePatch (T.sign 0 u' k) a)) =
      CassonDesignRealization.ArbitraryFinite.block (T.sign 0 u') k
        (BoundaryPeriodicFamily.coreCircle (T.sign 0 u' k) _) := hy
    exact coreCircle_face _ _ a (CassonDesignRealization.ArbitraryFinite.injective_block _ k hb).symm
  · exfalso
    have m1 : FiniteKinkRetraction.homotopyFun (T.sign 0 u') (s, FiniteKinkPlumbing.localInclusion
        (T.sign 0 u') k (facePatch (T.sign 0 u' k) a)) ∈
        range (CassonDesignRealization.ArbitraryFinite.block (T.sign 0 u') k) :=
      track_mem_block (T.sign 0 u') k (GlobalSelfPlumbing.localInclusion (T.sign 0 u' k) (facePatch _ a)) s
    have m2 := explicitTrack_mem_block (T.sign 0 u') (fun _ => T.kinkCount 1 w') k'
      (z', GlobalPlumbingCore.normalZero) t'
    rw [← hp] at m2
    exact disjoint_left.mp (CassonDesignRealization.ArbitraryFinite.disjoint_blocks (T.sign 0 u') hkk) m1 m2

theorem torusLoopPoint_not_rootCore (T : LevelTree) (v : Vertex T 1) (s : I) (a : ℝ × ℝ) (hs : (s : ℝ) < 1) :
    torusLoopPoint T v s a ∉ rootCore T := by
  intro hm
  obtain ⟨u, c', ⟨c₀, rfl⟩, he⟩ := mem_iUnion.mp hm
  have h' := blockIn_eq_nodeBlock T he
  obtain rfl : u = parentOf T v := (rootVertex_unique T u).trans (rootVertex_unique T _).symm
  have hcq := (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 0 _).injective h'
  apply (track_props _ _ (faceLocal_boundary _ _ a) (faceLocal_ne_outerMark _ _ a) s).1 hs
  rw [← FiniteKinkRetraction.range_coreDisk]
  exact ⟨c₀, hcq⟩

/-- **Face-B torus points off the puncture lie in `T₃ − C₁₋₂`.** -/
theorem torusLoopPoint_mem (T : LevelTree) (v : Vertex T 1) (s : I) (a : ℝ × ℝ) (hs0 : 0 < (s : ℝ))
    (hs : (s : ℝ) < 1)
    (ha : ¬ (Circle.exp a.1 = Circle.exp (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v))).1 ∧
      Circle.exp a.2 = Circle.exp (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v))).2)) :
    torusLoopPoint T v s a ∈ threeStagePrefix T \ lowSpine T := by
  refine ⟨mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨parentOf T v, ⟨_, rfl⟩⟩⟩, ?_⟩
  rintro ((h | h) | h)
  · exact torusLoopPoint_not_rootCore T v s a hs h
  · obtain ⟨w', c', ⟨c₁, rfl⟩, he⟩ := mem_iUnion.mp h
    have hb := (root_child_coincidence T _ _ w' _ (blockIn_eq_nodeBlock T he.symm)).1
    exact (track_props _ _ (faceLocal_boundary _ _ a) (faceLocal_ne_outerMark _ _ a) s).2 hs0 hb
  · obtain ⟨w', ⟨t', z'⟩, he⟩ := mem_iUnion.mp h
    by_cases ht' : (t' : ℝ) = 1
    · obtain rfl : t' = 1 := Subtype.ext ht'
      apply torusLoopPoint_not_rootCore T v s a hs
      rw [← he]
      exact mem_iUnion.mpr ⟨parentOf T w', attachCylinder_one T w' z'⟩
    · exact ha (face_track_cylinder T v s a hs w' t' z' (t_lt_one_of_ne ht') he.symm)


/-! ### The tube normal circle at the crossing is a face-B torus loop -/

theorem faceLocalTime_mem (negative : Bool) : faceLocalTime negative ∈ Icc (0 : ℝ) 1 := by
  have hg := BoundaryPeriodicLocal.gap_pos
  have hπ := Real.pi_pos
  cases negative
  · have : faceLocalTime false = 3 / 4 := by
      simp only [faceLocalTime, faceLongitudinal, BoundaryPeriodicLocal.leftParameter,
        BoundaryPeriodicLocal.rightParameter, Bool.false_eq_true, ↓reduceIte]
      field_simp
      ring
    rw [this]
    norm_num
  · simp only [faceLocalTime, faceLongitudinal, BoundaryPeriodicLocal.leftParameter,
      BoundaryPeriodicLocal.rightParameter, ↓reduceIte]
    constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_one (by linarith)]
      linarith

theorem longitudinal_faceLocalTime (negative : Bool) :
    BoundaryPeriodicLocal.longitudinal negative ⟨faceLocalTime negative, faceLocalTime_mem negative⟩ =
      faceLongitudinal negative := by
  have hne : BoundaryPeriodicLocal.rightParameter negative - BoundaryPeriodicLocal.leftParameter negative ≠ 0 := by
    have hg := BoundaryPeriodicLocal.gap_pos
    have hπ := Real.pi_pos
    cases negative <;> simp [BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter] <;>
      linarith
  simp only [BoundaryPeriodicLocal.longitudinal, AffineMap.lineMap_apply_ring', faceLocalTime]
  field_simp
  ring

/-- The parent's explicit attaching map at the crossing, with normal `w`, is the face-B torus point at
`P + shear((δ/nR) w)`. -/
theorem explicitAttach_face (sign : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n)
    (w : closedBall (0 : Plane) normalRadius) :
    CoreFramedTubeBridge.explicitAttachMap sign count k
        ((FiniteOuterCoordinates.circleCoordinate (count k)).symm (faceTheta (sign k)), w) =
      FiniteKinkPlumbing.localInclusion sign k (facePatch (sign k)
        (facePuncture (sign k) + faceShear (sign k)
          (((ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) • (w : Plane)).re)
          (((ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) • (w : Plane)).im))) := by
  have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
  have hu : -gap < ((ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) • (w : Plane)).re := by
    have h1 : |((ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) • (w : Plane)).re| ≤
        ExplicitFiniteGeneratorTubes.radius sign k := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (div_pos hδ normalRadius_pos).le]
      calc ExplicitFiniteGeneratorTubes.radius sign k / normalRadius * ‖(w : Plane)‖
          ≤ ExplicitFiniteGeneratorTubes.radius sign k / normalRadius * normalRadius :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.2) (div_pos hδ normalRadius_pos).le
        _ = ExplicitFiniteGeneratorTubes.radius sign k := div_mul_cancel₀ _ normalRadius_pos.ne'
    have h2 := ExplicitFiniteGeneratorTubes.radius_lt sign k
    have h3 := ExplicitProtectedTube.radius_lt_width (sign k)
    have h4 := BoundaryPeriodicFamily.width_lt_local
    have h5 := neg_abs_le ((ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) • (w : Plane)).re
    linarith
  have htB : faceLocalTime (sign k) / 2 ∈ Icc (0 : ℝ) 1 := by
    have := faceLocalTime_mem (sign k)
    constructor <;> linarith [this.1, this.2]
  change ExplicitFiniteGeneratorTubes.tube sign k (FiniteOuterCoordinates.torusCoordinates (count k)
    (ExplicitFiniteGeneratorTubes.radius sign k) hδ
    ((FiniteOuterCoordinates.circleCoordinate (count k)).symm (faceTheta (sign k)), w)) = _
  change ExplicitFiniteGeneratorTubes.tube sign k
    ((FiniteOuterCoordinates.circleCoordinate (count k))
      ((FiniteOuterCoordinates.circleCoordinate (count k)).symm (faceTheta (sign k))),
      BoundaryTubeMarking.diskScale normalRadius (ExplicitFiniteGeneratorTubes.radius sign k)
        (by norm_num [normalRadius]) hδ w) = _
  rw [Homeomorph.apply_symm_apply, ← CassonDesignRealization.ArbitraryFinite.block_tube,
    ExplicitProtectedTube.tube_apply]
  rw [show faceTheta (sign k) = (((⟨faceLocalTime (sign k) / 2, htB⟩ : I) : ℝ) : loopCircle) from rfl,
    BoundaryPeriodicFamily.periodicFamily_interval]
  unfold ParametricCirclePasting.closedPath
  rw [Path.trans_apply, dite_eq_left_of_eq_true (eq_true (show ((⟨faceLocalTime (sign k) / 2, htB⟩ : I) : ℝ) ≤ 1 / 2 by
    have := (faceLocalTime_mem (sign k)).2
    change faceLocalTime (sign k) / 2 ≤ 1 / 2
    linarith))]
  have h2t : (⟨2 * ((⟨faceLocalTime (sign k) / 2, htB⟩ : I) : ℝ), by
      constructor <;> linarith [(faceLocalTime_mem (sign k)).1, (faceLocalTime_mem (sign k)).2]⟩ : I) =
      ⟨faceLocalTime (sign k), faceLocalTime_mem (sign k)⟩ := Subtype.ext (by
    change 2 * (faceLocalTime (sign k) / 2) = faceLocalTime (sign k)
    ring)
  rw [h2t]
  change CassonDesignRealization.ArbitraryFinite.block sign k (GlobalSelfPlumbing.localInclusion (sign k)
    ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm
      ⟨BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates (sign k)
        (BoundaryPeriodicLocal.longitudinal (sign k) ⟨faceLocalTime (sign k), faceLocalTime_mem (sign k)⟩,
          ((ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) • (w : Plane)).re,
          ((ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) • (w : Plane)).im)), _⟩)) = _
  change _ = CassonDesignRealization.ArbitraryFinite.block sign k
    (GlobalSelfPlumbing.localInclusion (sign k) (facePatch (sign k) _))
  congr 3
  apply Subtype.ext
  change BoundaryPeriodicLocal.polarMap _ = faceAmbient _
  rw [longitudinal_faceLocalTime, localCoordinates_face (sign k) _ _ hu]
  exact polarMap_face (facePuncture (sign k) + faceShear (sign k)
    ((ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) • (w : Plane)).re
    ((ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) • (w : Plane)).im)


/-! ### Part C: the homotopy in angle coordinates -/

theorem angle_ne_puncture (P d : ℝ × ℝ) (hd : d ≠ 0) (h1 : |d.1| ≤ Real.pi) (h2 : |d.2| ≤ Real.pi) :
    ¬ (Circle.exp (P + d).1 = Circle.exp P.1 ∧ Circle.exp (P + d).2 = Circle.exp P.2) := by
  have key : ∀ x y : ℝ, |y| ≤ Real.pi → Circle.exp (x + y) = Circle.exp x → y = 0 := by
    intro x y hy he
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp he
    have hy' : y = m * (2 * Real.pi) := by linarith
    have hπ := Real.pi_pos
    have hm0 : m = 0 := by
      apply Int.abs_lt_one_iff.mp
      have h3 : |(m : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
        rw [hy', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hy
        exact hy
      have h' : |(m : ℝ)| < 1 := by nlinarith
      exact_mod_cast h'
    rw [hy', hm0]
    simp
  rintro ⟨e1, e2⟩
  exact hd (Prod.ext (key P.1 d.1 h1 e1) (key P.2 d.2 h2 e2))

theorem continuous_facePatch (negative : Bool) : Continuous (facePatch negative) := by
  unfold facePatch
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative _).symm.continuous.comp
  apply Continuous.subtype_mk
  unfold faceAmbient
  fun_prop

theorem continuous_torusLoopPoint (T : LevelTree) (v : Vertex T 1) (s : I) :
    Continuous (torusLoopPoint T v s) :=
  (blockIn T 0 (parentOf T v)).continuous.comp ((FiniteKinkRetraction.continuous_homotopyFun _).comp
    (continuous_const.prodMk ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion _ _).continuous.comp
      (continuous_facePatch _))))

/-- A family of displacements from the puncture, nonzero and within the open square. -/
def angleFamily (T : LevelTree) (v : Vertex T 1) (s : I) (hs0 : 0 < (s : ℝ)) (hs : (s : ℝ) < 1)
    (D : I × sphere (0 : ℂ) 1 → ℝ × ℝ) (hDc : Continuous D)
    (hD : ∀ p, D p ≠ 0 ∧ |(D p).1| ≤ Real.pi ∧ |(D p).2| ≤ Real.pi) :
    C(I × sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
  ⟨fun p => ⟨torusLoopPoint T v s (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v)) + D p),
      torusLoopPoint_mem T v s _ hs0 hs (angle_ne_puncture _ (D p) (hD p).1 (hD p).2.1 (hD p).2.2)⟩,
    ((continuous_torusLoopPoint T v s).comp (continuous_const.add hDc)).subtype_mk _⟩

theorem faceShear_eq_zero (negative : Bool) (a b : ℝ) (h : faceShear negative a b = 0) : a = 0 ∧ b = 0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  cases negative <;> simp only [faceShear, Bool.false_eq_true, ↓reduceIte, Prod.fst_zero,
    Prod.snd_zero] at h1 h2 <;> constructor <;> linarith

theorem faceShear_abs (negative : Bool) (a b : ℝ) :
    |(faceShear negative a b).1| ≤ |a| + |b| ∧ |(faceShear negative a b).2| ≤ |a| + |b| := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  cases negative <;> simp only [faceShear, Bool.false_eq_true, ↓reduceIte] <;> constructor
  · calc |a / 2 + b| ≤ |a / 2| + |b| := abs_add_le _ _
      _ ≤ |a| + |b| := by rw [abs_div, abs_two]; linarith
  · rw [abs_div, abs_neg, abs_two]; linarith
  · calc |a / 2 - b| ≤ |a / 2| + |b| := abs_sub _ _
      _ ≤ |a| + |b| := by rw [abs_div, abs_two]; linarith
  · rw [abs_div, abs_two]; linarith

theorem shear_homotopy_ne (negative : Bool) (τ a b : ℝ) (hτ0 : 0 ≤ τ) (hab : (a, b) ≠ 0) :
    (1 - τ) • faceShear negative a b + τ • (a, b) ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have hq : 0 < 1 - τ + 2 * τ ^ 2 := by nlinarith
  apply hab
  cases negative <;> simp only [faceShear, Bool.false_eq_true, ↓reduceIte, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
  · have ha : a * (1 - τ + 2 * τ ^ 2) = 0 := by linear_combination 2 * τ * h1 - 2 * (1 - τ) * h2
    have ha0 : a = 0 := by
      rcases mul_eq_zero.mp ha with h | h
      · exact h
      · linarith
    subst ha0
    have hb0 : b = 0 := by linear_combination h1 + h2
    rw [hb0]; rfl
  · have ha : a * (1 - τ + 2 * τ ^ 2) = 0 := by linear_combination 2 * τ * h1 + 2 * (1 - τ) * h2
    have ha0 : a = 0 := by
      rcases mul_eq_zero.mp ha with h | h
      · exact h
      · linarith
    subst ha0
    have hb0 : b = 0 := by linear_combination -h1 + h2
    rw [hb0]; rfl


theorem continuous_faceShear (negative : Bool) :
    Continuous (fun p : ℝ × ℝ => faceShear negative p.1 p.2) := by
  cases negative <;> simp only [faceShear, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

/-- The tube scale at the crossing, `(δ / nR) · meridianRadius`. -/
def tubeScale (T : LevelTree) (v : Vertex T 1) : ℝ :=
  ExplicitFiniteGeneratorTubes.radius (T.sign 0 (parentOf T v)) (kinkOf T v) / normalRadius * meridianRadius

theorem tubeScale_pos (T : LevelTree) (v : Vertex T 1) : 0 < tubeScale T v :=
  mul_pos (div_pos (ExplicitFiniteGeneratorTubes.radius_pos _ _) normalRadius_pos) meridianRadius_pos

theorem tubeScale_le (T : LevelTree) (v : Vertex T 1) : tubeScale T v ≤ 1 / 16 := by
  have h1 := ExplicitFiniteGeneratorTubes.radius_lt (T.sign 0 (parentOf T v)) (kinkOf T v)
  have h2 := ExplicitProtectedTube.radius_lt_width (T.sign 0 (parentOf T v) (kinkOf T v))
  have h3 : BoundaryPeriodicFamily.width ≤ gap / 2 := min_le_left _ _
  have he : tubeScale T v = ExplicitFiniteGeneratorTubes.radius (T.sign 0 (parentOf T v)) (kinkOf T v) / 2 := by
    simp only [tubeScale, meridianRadius]
    field_simp
  rw [he]
  norm_num [gap, portRadius, normalRadius] at h3
  linarith

theorem unit_re_im (x : ℂ) (hx : ‖x‖ = 1) : |x.re| ≤ 1 ∧ |x.im| ≤ 1 ∧ (x.re, x.im) ≠ 0 := by
  refine ⟨(Complex.abs_re_le_norm x).trans hx.le, (Complex.abs_im_le_norm x).trans hx.le, ?_⟩
  intro h
  have hz : x = 0 := Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [hz, norm_zero] at hx
  norm_num at hx

/-- The rotation of the phase `c` to `1`. -/
def phaseRot (c : Circle) (τ : I) : Circle := Circle.exp ((1 - (τ : ℝ)) * Complex.arg (c : ℂ))

theorem phaseRot_zero (c : Circle) : phaseRot c 0 = c := by
  apply Circle.ext
  rw [phaseRot, Circle.coe_exp]
  have h := Complex.norm_mul_exp_arg_mul_I (c : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  simpa using h

theorem phaseRot_one (c : Circle) : phaseRot c 1 = 1 := by
  simp [phaseRot]

theorem continuous_phaseRot (c : Circle) : Continuous fun τ : I => ((phaseRot c τ : Circle) : ℂ) := by
  unfold phaseRot
  fun_prop

/-- Stage 1: rotate the phase. -/
def dispRot (T : LevelTree) (v : Vertex T 1) (c : Circle) (p : I × sphere (0 : ℂ) 1) : ℝ × ℝ :=
  faceShear (T.sign 0 (parentOf T v) (kinkOf T v))
    (tubeScale T v * (((phaseRot c p.1 : Circle) : ℂ) * (p.2 : ℂ)).re)
    (tubeScale T v * (((phaseRot c p.1 : Circle) : ℂ) * (p.2 : ℂ)).im)

/-- Stage 2: deform the shear to the identity. -/
def dispLin (T : LevelTree) (v : Vertex T 1) (p : I × sphere (0 : ℂ) 1) : ℝ × ℝ :=
  (1 - (p.1 : ℝ)) • faceShear (T.sign 0 (parentOf T v) (kinkOf T v))
      (tubeScale T v * (p.2 : ℂ).re) (tubeScale T v * (p.2 : ℂ).im) +
    (p.1 : ℝ) • (tubeScale T v * (p.2 : ℂ).re, tubeScale T v * (p.2 : ℂ).im)

/-- The `∞`-norm of a point of the unit circle. -/
def supNorm (z : sphere (0 : ℂ) 1) : ℝ := max |(z : ℂ).re| |(z : ℂ).im|

theorem supNorm_pos (z : sphere (0 : ℂ) 1) : 0 < supNorm z := by
  have hz := unit_re_im (z : ℂ) (mem_sphere_zero_iff_norm.mp z.2)
  by_contra h
  have h0 : supNorm z = 0 := le_antisymm (le_of_not_gt h) (le_max_of_le_left (abs_nonneg _))
  have h1 : |(z : ℂ).re| = 0 := le_antisymm (h0 ▸ le_max_left _ _) (abs_nonneg _)
  have h2 : |(z : ℂ).im| = 0 := le_antisymm (h0 ▸ le_max_right _ _) (abs_nonneg _)
  exact hz.2.2 (Prod.ext (abs_eq_zero.mp h1) (abs_eq_zero.mp h2))

/-- Stage 3: push radially to the boundary of the square of half-side `π`. -/
def dispRad (T : LevelTree) (v : Vertex T 1) (p : I × sphere (0 : ℂ) 1) : ℝ × ℝ :=
  ((1 - (p.1 : ℝ)) * tubeScale T v + (p.1 : ℝ) * (Real.pi / supNorm p.2)) •
    ((p.2 : ℂ).re, (p.2 : ℂ).im)

theorem dispRot_good (T : LevelTree) (v : Vertex T 1) (c : Circle) (p : I × sphere (0 : ℂ) 1) :
    dispRot T v c p ≠ 0 ∧ |(dispRot T v c p).1| ≤ Real.pi ∧ |(dispRot T v c p).2| ≤ Real.pi := by
  set x : ℂ := ((phaseRot c p.1 : Circle) : ℂ) * (p.2 : ℂ)
  have hx : ‖x‖ = 1 := by
    rw [norm_mul, Circle.norm_coe, one_mul, mem_sphere_zero_iff_norm.mp p.2.2]
  obtain ⟨h1, h2, h3⟩ := unit_re_im x hx
  have hρ := tubeScale_pos T v
  have hρ' := tubeScale_le T v
  have hπ := Real.two_le_pi
  have ha : |tubeScale T v * x.re| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_pos hρ]; nlinarith [abs_nonneg x.re]
  have hb : |tubeScale T v * x.im| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_pos hρ]; nlinarith [abs_nonneg x.im]
  obtain ⟨hs1, hs2⟩ := faceShear_abs (T.sign 0 (parentOf T v) (kinkOf T v))
    (tubeScale T v * x.re) (tubeScale T v * x.im)
  refine ⟨fun h => h3 ?_, by unfold dispRot; linarith, by unfold dispRot; linarith⟩
  obtain ⟨e1, e2⟩ := faceShear_eq_zero _ _ _ h
  have e1' : x.re = 0 := (mul_eq_zero.mp e1).resolve_left hρ.ne'
  have e2' : x.im = 0 := (mul_eq_zero.mp e2).resolve_left hρ.ne'
  rw [e1', e2']; rfl

theorem dispLin_good (T : LevelTree) (v : Vertex T 1) (p : I × sphere (0 : ℂ) 1) :
    dispLin T v p ≠ 0 ∧ |(dispLin T v p).1| ≤ Real.pi ∧ |(dispLin T v p).2| ≤ Real.pi := by
  obtain ⟨h1, h2, h3⟩ := unit_re_im (p.2 : ℂ) (mem_sphere_zero_iff_norm.mp p.2.2)
  have hρ := tubeScale_pos T v
  have hρ' := tubeScale_le T v
  have hπ := Real.two_le_pi
  have ht0 := p.1.2.1
  have ht1 := p.1.2.2
  have ha : |tubeScale T v * (p.2 : ℂ).re| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_pos hρ]; nlinarith [abs_nonneg (p.2 : ℂ).re]
  have hb : |tubeScale T v * (p.2 : ℂ).im| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_pos hρ]; nlinarith [abs_nonneg (p.2 : ℂ).im]
  obtain ⟨hs1, hs2⟩ := faceShear_abs (T.sign 0 (parentOf T v) (kinkOf T v))
    (tubeScale T v * (p.2 : ℂ).re) (tubeScale T v * (p.2 : ℂ).im)
  refine ⟨shear_homotopy_ne _ _ _ _ ht0 ?_, ?_, ?_⟩
  · intro h
    apply h3
    have e1 := (mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left hρ.ne'
    have e2 := (mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left hρ.ne'
    rw [e1, e2]; rfl
  · unfold dispLin
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    calc |(1 - (p.1 : ℝ)) * (faceShear _ _ _).1 + (p.1 : ℝ) * (tubeScale T v * (p.2 : ℂ).re)|
        ≤ |(1 - (p.1 : ℝ)) * (faceShear _ _ _).1| + |(p.1 : ℝ) * (tubeScale T v * (p.2 : ℂ).re)| :=
          abs_add_le _ _
      _ ≤ Real.pi := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - p.1), abs_of_nonneg ht0]
          nlinarith [abs_nonneg (faceShear (T.sign 0 (parentOf T v) (kinkOf T v))
            (tubeScale T v * (p.2 : ℂ).re) (tubeScale T v * (p.2 : ℂ).im)).1]
  · unfold dispLin
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    calc |(1 - (p.1 : ℝ)) * (faceShear _ _ _).2 + (p.1 : ℝ) * (tubeScale T v * (p.2 : ℂ).im)|
        ≤ |(1 - (p.1 : ℝ)) * (faceShear _ _ _).2| + |(p.1 : ℝ) * (tubeScale T v * (p.2 : ℂ).im)| :=
          abs_add_le _ _
      _ ≤ Real.pi := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - p.1), abs_of_nonneg ht0]
          nlinarith [abs_nonneg (faceShear (T.sign 0 (parentOf T v) (kinkOf T v))
            (tubeScale T v * (p.2 : ℂ).re) (tubeScale T v * (p.2 : ℂ).im)).2]

theorem dispRad_good (T : LevelTree) (v : Vertex T 1) (p : I × sphere (0 : ℂ) 1) :
    dispRad T v p ≠ 0 ∧ |(dispRad T v p).1| ≤ Real.pi ∧ |(dispRad T v p).2| ≤ Real.pi := by
  obtain ⟨h1, h2, h3⟩ := unit_re_im (p.2 : ℂ) (mem_sphere_zero_iff_norm.mp p.2.2)
  have hρ := tubeScale_pos T v
  have hρ' := tubeScale_le T v
  have hπ := Real.two_le_pi
  have ht0 := p.1.2.1
  have ht1 := p.1.2.2
  have hm := supNorm_pos p.2
  have hrm : |(p.2 : ℂ).re| ≤ supNorm p.2 := le_max_left _ _
  have him : |(p.2 : ℂ).im| ≤ supNorm p.2 := le_max_right _ _
  have hscal : 0 < (1 - (p.1 : ℝ)) * tubeScale T v + (p.1 : ℝ) * (Real.pi / supNorm p.2) := by
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h]; simp [hρ]
    · have : 0 < (p.1 : ℝ) * (Real.pi / supNorm p.2) := mul_pos h (div_pos (by linarith) hm)
      nlinarith
  have hq1 : Real.pi / supNorm p.2 * |(p.2 : ℂ).re| ≤ Real.pi := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]; nlinarith
  have hq2 : Real.pi / supNorm p.2 * |(p.2 : ℂ).im| ≤ Real.pi := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]; nlinarith
  have key : ∀ y : ℝ, |y| ≤ 1 → Real.pi / supNorm p.2 * |y| ≤ Real.pi →
      ((1 - (p.1 : ℝ)) * tubeScale T v + (p.1 : ℝ) * (Real.pi / supNorm p.2)) * |y| ≤ Real.pi := by
    intro y hy1 hy2
    have hA : tubeScale T v * |y| ≤ Real.pi := by nlinarith [abs_nonneg y]
    have hA' : (1 - (p.1 : ℝ)) * (tubeScale T v * |y|) ≤ (1 - (p.1 : ℝ)) * Real.pi :=
      mul_le_mul_of_nonneg_left hA (by linarith)
    have hB : (p.1 : ℝ) * (Real.pi / supNorm p.2 * |y|) ≤ (p.1 : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_left hy2 ht0
    calc ((1 - (p.1 : ℝ)) * tubeScale T v + (p.1 : ℝ) * (Real.pi / supNorm p.2)) * |y|
        = (1 - (p.1 : ℝ)) * (tubeScale T v * |y|) + (p.1 : ℝ) * (Real.pi / supNorm p.2 * |y|) := by ring
      _ ≤ (1 - (p.1 : ℝ)) * Real.pi + (p.1 : ℝ) * Real.pi := add_le_add hA' hB
      _ = Real.pi := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply h3
    have e1 := (mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left hscal.ne'
    have e2 := (mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left hscal.ne'
    exact Prod.ext e1 e2
  · change |((1 - (p.1 : ℝ)) * tubeScale T v + (p.1 : ℝ) * (Real.pi / supNorm p.2)) * (p.2 : ℂ).re| ≤ _
    rw [abs_mul, abs_of_pos hscal]
    exact key _ h1 hq1
  · change |((1 - (p.1 : ℝ)) * tubeScale T v + (p.1 : ℝ) * (Real.pi / supNorm p.2)) * (p.2 : ℂ).im| ≤ _
    rw [abs_mul, abs_of_pos hscal]
    exact key _ h2 hq2


theorem continuous_dispRot (T : LevelTree) (v : Vertex T 1) (c : Circle) : Continuous (dispRot T v c) := by
  have hx : Continuous fun p : I × sphere (0 : ℂ) 1 => ((phaseRot c p.1 : Circle) : ℂ) * (p.2 : ℂ) :=
    ((continuous_phaseRot c).comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  exact (continuous_faceShear _).comp
    ((continuous_const.mul (Complex.continuous_re.comp hx)).prodMk
      (continuous_const.mul (Complex.continuous_im.comp hx)))

theorem continuous_dispLin (T : LevelTree) (v : Vertex T 1) : Continuous (dispLin T v) := by
  have hz : Continuous fun p : I × sphere (0 : ℂ) 1 => (p.2 : ℂ) := continuous_subtype_val.comp continuous_snd
  have ht : Continuous fun p : I × sphere (0 : ℂ) 1 => ((p.1 : I) : ℝ) := continuous_subtype_val.comp continuous_fst
  have hab : Continuous fun p : I × sphere (0 : ℂ) 1 =>
      (tubeScale T v * (p.2 : ℂ).re, tubeScale T v * (p.2 : ℂ).im) :=
    (continuous_const.mul (Complex.continuous_re.comp hz)).prodMk
      (continuous_const.mul (Complex.continuous_im.comp hz))
  exact ((continuous_const.sub ht).smul ((continuous_faceShear _).comp hab)).add (ht.smul hab)

theorem continuous_supNorm : Continuous supNorm :=
  ((Complex.continuous_re.comp continuous_subtype_val).abs).max
    ((Complex.continuous_im.comp continuous_subtype_val).abs)

theorem continuous_dispRad (T : LevelTree) (v : Vertex T 1) : Continuous (dispRad T v) := by
  have hz : Continuous fun p : I × sphere (0 : ℂ) 1 => (p.2 : ℂ) := continuous_subtype_val.comp continuous_snd
  have ht : Continuous fun p : I × sphere (0 : ℂ) 1 => ((p.1 : I) : ℝ) := continuous_subtype_val.comp continuous_fst
  have hm : Continuous fun p : I × sphere (0 : ℂ) 1 => Real.pi / supNorm p.2 :=
    continuous_const.div (continuous_supNorm.comp continuous_snd) (fun p => (supNorm_pos p.2).ne')
  exact (((continuous_const.sub ht).mul continuous_const).add (ht.mul hm)).smul
    ((Complex.continuous_re.comp hz).prodMk (Complex.continuous_im.comp hz))

theorem dispRot_zero (T : LevelTree) (v : Vertex T 1) (c : Circle) (z : sphere (0 : ℂ) 1) :
    dispRot T v c (0, z) = faceShear (T.sign 0 (parentOf T v) (kinkOf T v))
      ((ExplicitFiniteGeneratorTubes.radius (T.sign 0 (parentOf T v)) (kinkOf T v) / normalRadius) •
        (meridianRadius • ((c : ℂ) * (z : ℂ)))).re
      ((ExplicitFiniteGeneratorTubes.radius (T.sign 0 (parentOf T v)) (kinkOf T v) / normalRadius) •
        (meridianRadius • ((c : ℂ) * (z : ℂ)))).im := by
  rw [dispRot, phaseRot_zero]
  simp only [Complex.smul_re, Complex.smul_im, tubeScale, smul_eq_mul]
  ring_nf

theorem dispRot_one (T : LevelTree) (v : Vertex T 1) (c : Circle) (z : sphere (0 : ℂ) 1) :
    dispRot T v c (1, z) = dispLin T v (0, z) := by
  rw [dispRot, phaseRot_one, dispLin]
  simp

theorem dispLin_one (T : LevelTree) (v : Vertex T 1) (z : sphere (0 : ℂ) 1) :
    dispLin T v (1, z) = dispRad T v (0, z) := by
  rw [dispLin, dispRad]
  ext <;> simp

theorem dispRad_one (T : LevelTree) (v : Vertex T 1) (z : sphere (0 : ℂ) 1) :
    dispRad T v (1, z) = Real.pi • squareDir z := by
  rw [dispRad, squareDir]
  ext <;> simp [supNorm] <;> ring

theorem descendedAt_face (T : LevelTree) (v : Vertex T 1) (c : Circle) (s : I) (z : sphere (0 : ℂ) 1) :
    descendedAt T v (faceBPoint T v) c s z =
      torusLoopPoint T v s (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v)) +
        faceShear (T.sign 0 (parentOf T v) (kinkOf T v))
          ((ExplicitFiniteGeneratorTubes.radius (T.sign 0 (parentOf T v)) (kinkOf T v) / normalRadius) •
            (meridianRadius • ((c : ℂ) * (z : ℂ)))).re
          ((ExplicitFiniteGeneratorTubes.radius (T.sign 0 (parentOf T v)) (kinkOf T v) / normalRadius) •
            (meridianRadius • ((c : ℂ) * (z : ℂ)))).im) := by
  change blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v))
    (s, CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T v)) (fun _ => T.kinkCount 1 v) (kinkOf T v)
      ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 1 v)).symm
        (faceTheta (T.sign 0 (parentOf T v) (kinkOf T v))), (tubeNormal (T.kinkCount 1 v) c z).2))) = _
  rw [explicitAttach_face]
  rfl

/-- **L3.** -/
theorem torusCommutator_holds : torusCommutatorTarget := by
  intro T v c s hs0 hs
  let A₁ := angleFamily T v s hs0 hs (dispRot T v c) (continuous_dispRot T v c) (dispRot_good T v c)
  let A₂ := angleFamily T v s hs0 hs (dispLin T v) (continuous_dispLin T v) (dispLin_good T v)
  let A₃ := angleFamily T v s hs0 hs (dispRad T v) (continuous_dispRad T v) (dispRad_good T v)
  let e₀ : C(sphere (0 : ℂ) 1, I × sphere (0 : ℂ) 1) := ⟨fun z => (0, z), by fun_prop⟩
  let e₁ : C(sphere (0 : ℂ) 1, I × sphere (0 : ℂ) 1) := ⟨fun z => (1, z), by fun_prop⟩
  let F₁ : (A₁.comp e₀).Homotopy (A₁.comp e₁) :=
    { toContinuousMap := A₁
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  let F₂ : (A₁.comp e₁).Homotopy (A₂.comp e₁) :=
    { toContinuousMap := A₂
      map_zero_left := fun z => Subtype.ext (congrArg (fun d => torusLoopPoint T v s
        (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v)) + d)) (dispRot_one T v c z).symm)
      map_one_left := fun _ => rfl }
  let F₃ : (A₂.comp e₁).Homotopy (A₃.comp e₁) :=
    { toContinuousMap := A₃
      map_zero_left := fun z => Subtype.ext (congrArg (fun d => torusLoopPoint T v s
        (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v)) + d)) (dispLin_one T v z).symm)
      map_one_left := fun _ => rfl }
  refine ⟨((F₁.trans F₂).trans F₃).toContinuousMap, fun z => ?_, fun z => ?_⟩
  · change (((F₁.trans F₂).trans F₃) (0, z)).val = _
    rw [ContinuousMap.Homotopy.apply_zero]
    change torusLoopPoint T v s (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v)) + dispRot T v c (0, z)) = _
    rw [dispRot_zero, descendedAt_face]
  · change (((F₁.trans F₂).trans F₃) (1, z)).val = _
    rw [ContinuousMap.Homotopy.apply_one]
    change torusLoopPoint T v s (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v)) + dispRad T v (1, z)) = _
    rw [dispRad_one]
    rfl

end Poincare4D.ThreeStageMeridian
