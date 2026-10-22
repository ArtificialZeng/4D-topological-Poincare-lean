import MeridianFillingTarget

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP2 first leaf: the meridian slides onto the cylinder top

We prove the frozen `seamSlideTarget`. The CP2 target `lemma41_meridian_filling_target` is NOT
proved here.

* `child_point_not_mem_lowSpine`: a depth-1 block point off its own core avoids ALL of `C₁₋₂`.
  - A root point coinciding with a depth-1 point is an explicit tube point, never a root core point
    (`root_point_not_core`, the CP1 track at time zero).
  - A cylinder point coinciding with a depth-1 point is at time zero (the track leaves the parent
    boundary for `t > 0`), so it is that child's core-boundary point.
* The slide keeps the normal `meridianRadius • z`. It moves the base along `((1-s)·2 + s·R)·i` from
  the meridian base `2i` to `seamPoint = R·i`, staying at imaginary part ≥ 2, i.e. at distance ≥ 2 from
  every port. Every intermediate loop is a depth-1 point off the core, hence in `T₃ − C₁₋₂`.
* The final loop is the seam meridian. Through `markingTwist⁻¹` and the corrected `Edge.seam`, it is
  the parent's explicit tube at `seamPoint` with normal `meridianRadius • (c · z)`, where
  `c = phase(θ₀)^(-correction)`.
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

variable {n : ℕ}

/-! ### Depth-1 points off their core avoid the whole low spine -/

/-- A root point coinciding with a depth-1 point is never a root core point. -/
theorem root_point_not_core (T : LevelTree) (u : Vertex T 0) (p : FiniteKinkPlumbing.Space (T.sign 0 u))
    (w : Vertex T 1) (q : FiniteKinkPlumbing.Space (T.sign 1 w))
    (h : CassonDesignRealization.ArbitraryTree.nodeBlock T 0 u p =
      CassonDesignRealization.ArbitraryTree.nodeBlock T 1 w q) :
    p ∉ FiniteKinkRetraction.coreSet (T.sign 0 u) := by
  obtain rfl : u = (T.children 0 w).1 := (rootVertex_unique T u).trans (rootVertex_unique T _).symm
  obtain ⟨a, rfl, -⟩ :=
    (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 0 w p q).mp h
  have h0 : FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 w).1)
      (0, CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (T.children 0 w).1)
        (fun _ => T.kinkCount (0 + 1) w) (T.children 0 w).2 a) ∉
      FiniteKinkRetraction.coreSet (T.sign 0 (T.children 0 w).1) :=
    (track_props _ _ (CoreFramedTubeBridge.explicitAttachMap_mem_boundary
        (T.sign 0 (T.children 0 w).1) (fun _ => T.kinkCount (0 + 1) w) (T.children 0 w).2 a)
      (explicitAttach_ne_outerMark (T.sign 0 (T.children 0 w).1) (T.kinkCount (0 + 1) w)
        (T.children 0 w).2 a) 0).1 (by norm_num)
  rwa [FiniteKinkRetraction.homotopyFun_zero] at h0

/-- **A depth-1 block point off its own core avoids all of `C₁₋₂`.** -/
theorem child_point_not_mem_lowSpine (T : LevelTree) (v : Vertex T 1)
    (q : FiniteKinkPlumbing.Space (T.sign 1 v)) (hq : q ∉ FiniteKinkRetraction.coreSet (T.sign 1 v)) :
    blockIn T 1 v q ∉ lowSpine T := by
  have hcore : ∀ (v' : Vertex T 1) (c : FiniteKinkCore.SourceDisk (T.kinkCount 1 v')),
      blockIn T 1 v' (FiniteKinkCore.coreDisk (T.sign 1 v') c) ≠ blockIn T 1 v q := by
    intro v' c he
    have h' := blockIn_eq_nodeBlock T he
    by_cases hvv : v' = v
    · subst hvv
      have hcq := (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 1 v').injective h'
      apply hq
      rw [← hcq, ← FiniteKinkRetraction.range_coreDisk]
      exact ⟨c, rfl⟩
    · exact Set.disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T 1 hvv)
        ⟨_, rfl⟩ ⟨_, h'.symm⟩
  rintro ((h | h) | h)
  · obtain ⟨u, hu⟩ := mem_iUnion.mp h
    obtain ⟨c, ⟨c₀, rfl⟩, he⟩ := hu
    have h' := blockIn_eq_nodeBlock T he
    apply root_point_not_core T u _ v q h'
    rw [← FiniteKinkRetraction.range_coreDisk]
    exact ⟨c₀, rfl⟩
  · obtain ⟨v', hv'⟩ := mem_iUnion.mp h
    obtain ⟨c, ⟨c₀, rfl⟩, he⟩ := hv'
    exact hcore v' c₀ he
  · obtain ⟨w, hw⟩ := mem_iUnion.mp h
    obtain ⟨⟨t, z'⟩, he⟩ := hw
    have h' := blockIn_eq_nodeBlock T he
    have hb := (root_child_coincidence T _ _ v q h').1
    have ht : t = 0 := by
      by_contra hne
      have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h0 => hne (Subtype.ext h0.symm))
      exact attachTrack_not_boundary T w t z' htpos hb
    subst ht
    rw [attachCylinder_zero] at he
    exact hcore w _ he

/-- An outside point with nonzero normal that is not a port is not a core point. -/
theorem outside_not_core (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n)
    (hn : (o.2 : Plane) ≠ 0) (hp : ∀ a, FiniteKinkPorts.outsidePort a ≠ o) :
    FiniteKinkPlumbing.outsideInclusion sign o ∉ FiniteKinkRetraction.coreSet sign := by
  rintro (⟨x, hx, he⟩ | ⟨p, -, he⟩)
  · have hxo := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he
    rw [hxo] at hx
    exact hn hx
  · obtain ⟨a, -, hao⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
      FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n) p o).mp he
    exact hp a hao

/-! ### The slide path -/

/-- The imaginary height of the slide: from `2` to `outerRadius`. -/
def slideHeight (n : ℕ) (s : I) : ℝ := (1 - (s : ℝ)) * 2 + (s : ℝ) * FiniteKinkPorts.outerRadius n

theorem two_le_outerRadius (n : ℕ) : 2 ≤ FiniteKinkPorts.outerRadius n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold FiniteKinkPorts.outerRadius
  linarith

theorem slideHeight_bounds (n : ℕ) (s : I) :
    2 ≤ slideHeight n s ∧ slideHeight n s ≤ FiniteKinkPorts.outerRadius n := by
  have h2 := two_le_outerRadius n
  have hs0 := s.2.1
  have hs1 := s.2.2
  unfold slideHeight
  constructor <;> nlinarith

theorem imaginary_dist_center (y : ℝ) (hy : 2 ≤ y) (a : FiniteKinkPorts.Label n) :
    2 ≤ dist ((y : ℂ) * Complex.I) (FiniteKinkPorts.center a) := by
  rw [dist_eq_norm, FiniteKinkPorts.center]
  have h := Complex.abs_im_le_norm ((y : ℂ) * Complex.I - (FiniteKinkPorts.centerReal a : ℂ))
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero, mul_one, sub_zero] at h
  rw [abs_of_nonneg (by linarith)] at h
  linarith

theorem slideBase_mem (n : ℕ) (s : I) :
    ((slideHeight n s : ℂ) * Complex.I) ∈ FiniteKinkPorts.outsideBase n := by
  obtain ⟨h2, hR⟩ := slideHeight_bounds n s
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact hR
  · intro h
    obtain ⟨a, ha⟩ := mem_iUnion.mp h
    have hd : dist ((slideHeight n s : ℂ) * Complex.I) (FiniteKinkPorts.center a) < portRadius :=
      mem_ball.mp ha
    have hge := imaginary_dist_center (slideHeight n s) h2 a
    norm_num [GlobalSelfPlumbing.portRadius] at hd
    linarith

/-- The outside point of the slide at time `s`, with the meridian normal `meridianRadius • z`. -/
def slideOutside (n : ℕ) (p : I × sphere (0 : ℂ) 1) : FiniteKinkPorts.Outside n :=
  (⟨(slideHeight n p.1 : ℂ) * Complex.I, slideBase_mem n p.1⟩, (meridianOutside n p.2).2)

theorem continuous_slideOutside (n : ℕ) : Continuous (slideOutside n) := by
  refine Continuous.prodMk ?_ (continuous_snd.comp ((continuous_meridianOutside n).comp continuous_snd))
  apply Continuous.subtype_mk
  unfold slideHeight
  fun_prop

theorem slideOutside_not_port (p : I × sphere (0 : ℂ) 1) (a : FiniteKinkPorts.Trace n) :
    FiniteKinkPorts.outsidePort a ≠ slideOutside n p := by
  intro h
  have hb := congrArg (fun y : FiniteKinkPorts.Outside n => (y.1 : Plane)) h
  change FiniteKinkPorts.center a.1 + (a.2.1 : Plane) = (slideHeight n p.1 : ℂ) * Complex.I at hb
  have hd := imaginary_dist_center (slideHeight n p.1) (slideHeight_bounds n p.1).1 a.1
  rw [← hb, dist_eq_norm, add_sub_cancel_left, mem_sphere_zero_iff_norm.mp a.2.1.2] at hd
  norm_num [GlobalSelfPlumbing.portRadius] at hd

theorem slide_mem (T : LevelTree) (v : Vertex T 1) (p : I × sphere (0 : ℂ) 1) :
    blockIn T 1 v (FiniteKinkPlumbing.outsideInclusion (T.sign 1 v) (slideOutside (T.kinkCount 1 v) p)) ∈
      threeStagePrefix T \ lowSpine T :=
  ⟨mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨v, _, rfl⟩⟩,
    child_point_not_mem_lowSpine T v _
      (outside_not_core _ _ (meridianOutside_normal_ne (n := T.kinkCount 1 v) p.2) (fun a => slideOutside_not_port (n := T.kinkCount 1 v) p a))⟩

/-- The slide as a free homotopy of loops in `T₃ − C₁₋₂`. -/
def seamSlide (T : LevelTree) (v : Vertex T 1) :
    C(I × sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
  ⟨fun p => ⟨_, slide_mem T v p⟩,
    (((blockIn T 1 v).continuous.comp
      ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion _).continuous.comp
        (continuous_slideOutside _)))).subtype_mk _⟩

theorem slideOutside_zero (z : sphere (0 : ℂ) 1) : slideOutside n (0, z) = meridianOutside n z := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  change ((slideHeight n 0 : ℝ) : ℂ) * Complex.I = meridianBase
  simp [slideHeight, meridianBase]

theorem slideOutside_one (z : sphere (0 : ℂ) 1) :
    slideOutside n (1, z) = FiniteKinkPorts.outerMark (seamPoint n, (meridianOutside n z).2) := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  change ((slideHeight n 1 : ℝ) : ℂ) * Complex.I = (FiniteKinkPorts.outerRadius n : ℂ) * Complex.I
  simp [slideHeight]

/-! ### The seam meridian is a full normal circle of the parent tube -/

theorem seamMeridian_eq_tube (T : LevelTree) (v : Vertex T 1) :
    ∃ c : Circle, ∀ z : sphere (0 : ℂ) 1,
      seamMeridian T v z =
        blockIn T 0 (parentOf T v)
          (CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T v))
            (fun _ => T.kinkCount 1 v) (kinkOf T v)
            (seamPoint (T.kinkCount 1 v), ⟨meridianRadius • ((c : ℂ) * (z : ℂ)), by
              rw [mem_closedBall_zero_iff, norm_smul, norm_mul, Circle.norm_coe, one_mul,
                mem_sphere_zero_iff_norm.mp z.2,
                Real.norm_of_nonneg (by norm_num [meridianRadius, GlobalSelfPlumbing.normalRadius])]
              norm_num [meridianRadius, GlobalSelfPlumbing.normalRadius]⟩)) := by
  set m := T.kinkCount 1 v
  refine ⟨(FiniteOuterTorusTwist.phaseCoordinate
      (FiniteOuterCoordinates.circleCoordinate m (seamPoint m))) ^
      (-(FiniteCorrectedOuterMark.correction (T.sign 1 v))), fun z => ?_⟩
  set b : FiniteKinkPorts.OuterTorus m := (seamPoint m, (meridianOutside m z).2)
  set a := (FiniteCorrectedOuterMark.markingTwist (T.sign 1 v)).symm b
  have hb : FiniteKinkPlumbing.outerMark (T.sign 1 v) b =
      FiniteCorrectedOuterMark.correctedMark (T.sign 1 v) a := by
    change _ = FiniteKinkPlumbing.outerMark (T.sign 1 v)
      ((FiniteCorrectedOuterMark.markingTwist (T.sign 1 v)) a)
    rw [Homeomorph.apply_symm_apply]
  have hseam : blockIn T 1 v (FiniteCorrectedOuterMark.correctedMark (T.sign 1 v) a) =
      blockIn T 0 (parentOf T v)
        (CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T v)) (fun _ => m) (kinkOf T v) a) :=
    (Quotient.sound (Relation.EqvGen.rel _ _
      (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam 0 v a))).symm
  change blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v) b) = _
  rw [hb, hseam]
  congr 2
  have ha : a = FiniteOuterTorusTwist.outerTwist m (-(FiniteCorrectedOuterMark.correction (T.sign 1 v))) b :=
    FiniteOuterTorusTwist.outerTwist_symm_apply m _ b
  apply Prod.ext
  · rw [ha, FiniteOuterTorusTwist.outerTwist_base]
  · apply Subtype.ext
    rw [ha, FiniteOuterTorusTwist.outerTwist_normal]
    change _ * (meridianRadius • (z : ℂ)) = meridianRadius • (_ * (z : ℂ))
    rw [mul_smul_comm]

/-- **First CP2 leaf.** -/
theorem seamSlide_holds : seamSlideTarget := by
  intro T v
  refine ⟨⟨seamSlide T v, fun z => ?_, fun z => ?_⟩, seamMeridian_eq_tube T v⟩
  · change blockIn T 1 v (FiniteKinkPlumbing.outsideInclusion _ (slideOutside _ (0, z))) = _
    rw [slideOutside_zero]
    rfl
  · change blockIn T 1 v (FiniteKinkPlumbing.outsideInclusion _ (slideOutside _ (1, z))) = _
    rw [slideOutside_one]
    rfl

end Poincare4D.ThreeStageMeridian
