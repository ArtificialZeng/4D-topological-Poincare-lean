import ThreeStageMeridianTarget

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP1: the attachment cylinder and the meridian, proved

We prove the frozen `cp1Target`.

**Contact laws of the actual SDR track** (`track_props`). The parent generator core is a
physical-boundary point that is not on the outer torus. Under the parent's actual strong deformation
retraction there are two cases.
* Outside representative `(b, w)`, with `‖w‖ = normalRadius`. The track is `(b, (1 - t) • w)`.
* Local representative with realization `(z, w)`, where `normalRadius ≤ ‖z‖, ‖w‖`. The track is the
  straight line to the axis retraction, `((1 - t + t c₁) • z, (1 - t + t c₂) • w)`. The coefficient of
  the smaller coordinate is `0`.

In both cases the track is off the core for `t < 1` (no zero coordinate, and no port to an axis), and
off the physical boundary for `t > 0`. Together with the corrected seam and
`homotopyFun_one_mem_core`, the cylinder therefore has:
- its top on the child core boundary;
- its bottom in the parent core;
- no other contact with the parent core or boundary;
- contact with second-stage blocks exactly along its top (`adjacent_block_equal_iff`).

These are endpoint, avoidance and containment facts only. They do NOT by themselves identify the
track image with a mapping cylinder. That identification (joint injectivity, disjointness of distinct
cylinders and the exact fibre law) is the separate checkpoint CP1b, `SpineFaithful.cp1b`.

**The meridian.** It is the normal circle of radius `normalRadius / 2` over the base `2i`, which lies at
distance ≥ 2 from every port. It lies:
- off its own core: its normal is nonzero and it is not a port point;
- off the depth-0 block, cores and cylinders included: a depth-0/depth-1 coincidence forces the
  depth-1 point onto the outer torus, whose base norm is `outerRadius ≥ 4 ≠ 2`;
- off every other depth-1 block, by `disjoint_regions`.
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

theorem normalRadius_pos : (0 : ℝ) < normalRadius := by norm_num [GlobalSelfPlumbing.normalRadius]

/-! ### The local straight-line retraction in realization coordinates -/

theorem realization_localHomotopy (negative : Bool) (t : I) (q : GlobalSelfPlumbing.LocalPatch negative) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
        (GlobalPlumbingRetraction.localHomotopy negative (t, q)) =
      LocalPlumbingRetraction.homotopyAmbient GlobalPlumbingRetraction.C
        (t, KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q) := by
  simp only [GlobalPlumbingRetraction.localHomotopy, KinkyPlumbing.closedRealization,
    Homeomorph.apply_symm_apply]
  rfl

theorem homotopyAmbient_fst (C : ℝ) (t : I) (x : KinkyPlumbing.Ambient) :
    (LocalPlumbingRetraction.homotopyAmbient C (t, x)).1 =
      ((1 - (t : ℝ)) + (t : ℝ) * LocalPlumbingRetraction.coefficient C ‖x.1‖ ‖x.2‖) • x.1 := by
  simp only [LocalPlumbingRetraction.homotopyAmbient, AffineMap.lineMap_apply_module,
    LocalPlumbingRetraction.retractionAmbient, LocalPlumbingRetraction.scaled, Prod.fst_add,
    Prod.smul_fst, smul_smul, ← add_smul]

theorem homotopyAmbient_snd (C : ℝ) (t : I) (x : KinkyPlumbing.Ambient) :
    (LocalPlumbingRetraction.homotopyAmbient C (t, x)).2 =
      ((1 - (t : ℝ)) + (t : ℝ) * LocalPlumbingRetraction.coefficient C ‖x.2‖ ‖x.1‖) • x.2 := by
  simp only [LocalPlumbingRetraction.homotopyAmbient, AffineMap.lineMap_apply_module,
    LocalPlumbingRetraction.retractionAmbient, LocalPlumbingRetraction.scaled, Prod.snd_add,
    Prod.smul_snd, Prod.fst_swap, Prod.snd_swap, smul_smul, ← add_smul]

theorem factor_pos (t : I) (c : ℝ) (hc : 0 ≤ c) (ht : (t : ℝ) < 1) : 0 < (1 - (t : ℝ)) + (t : ℝ) * c := by
  have := t.2.1
  nlinarith

/-- A port of the finite plumbing is a local-axis point only at normal zero. -/
theorem port_normal_eq_zero_of_axes (sign : Fin n → Bool) (a : FiniteKinkPorts.Trace n)
    (h : FiniteKinkPlumbing.localPorts sign a ∈ FiniteKinkRetraction.localAxes sign) :
    (a.2.2 : Plane) = 0 := by
  change GlobalSelfPlumbing.localPorts (sign a.1.1) (a.1.2, a.2) ∈
    GlobalPlumbingCore.localAxes (sign a.1.1) at h
  change (KinkyPlumbing.closedRealization _ _ _).1 = 0 ∨ (KinkyPlumbing.closedRealization _ _ _).2 = 0 at h
  rw [GlobalPlumbingCore.localPorts_realization] at h
  have h1 : (a.2.1 : Plane) ≠ 0 := by
    intro h0
    have hn := mem_sphere_zero_iff_norm.mp a.2.1.2
    rw [h0, norm_zero] at hn
    norm_num [GlobalSelfPlumbing.portRadius] at hn
  cases hb : a.1.2
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    rcases h with h | h
    · exact absurd h h1
    · exact h
  · simp only [hb, ↓reduceIte, KinkyPlumbing.signedSwap_apply,
      ContinuousLinearEquiv.map_eq_zero_iff] at h
    rcases h with h | h
    · exact h
    · exact absurd h h1

/-! ### The track of a non-outer physical boundary point -/

theorem local_track_props (sign : Fin n → Bool) (k : Fin n) (q : GlobalSelfPlumbing.LocalPatch (sign k))
    (hb : FiniteKinkPlumbing.localInclusion sign k q ∈ FiniteKinkBoundary.boundarySet sign) (t : I) :
    ((t : ℝ) < 1 → FiniteKinkRetraction.homotopyFun sign (t, FiniteKinkPlumbing.localInclusion sign k q) ∉
        FiniteKinkRetraction.coreSet sign) ∧
    (0 < (t : ℝ) → FiniteKinkRetraction.homotopyFun sign (t, FiniteKinkPlumbing.localInclusion sign k q) ∉
        FiniteKinkBoundary.boundarySet sign) := by
  rw [FiniteKinkBoundary.localInclusion_mem_iff] at hb
  set x := KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q with hx
  have hb' : normalRadius ≤ ‖x.1‖ ∧ normalRadius ≤ ‖x.2‖ := by
    change ¬ (‖x.1‖ < normalRadius ∨ ‖x.2‖ < normalRadius) at hb
    push Not at hb
    exact hb
  have hcross : x ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius :=
    (KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius) q).2
  rw [FiniteKinkRetraction.homotopyFun_local]
  set q' := GlobalPlumbingRetraction.localHomotopy (sign k) (t, q) with hq'
  have hy := realization_localHomotopy (sign k) t q
  rw [← hq'] at hy
  have hc1 := LocalPlumbingRetraction.coefficient_nonneg GlobalPlumbingRetraction.C ‖x.1‖ ‖x.2‖
  have hc2 := LocalPlumbingRetraction.coefficient_nonneg GlobalPlumbingRetraction.C ‖x.2‖ ‖x.1‖
  have hx1 : x.1 ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hb'
    exact absurd hb'.1 (not_le.mpr normalRadius_pos)
  have hx2 : x.2 ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hb'
    exact absurd hb'.2 (not_le.mpr normalRadius_pos)
  constructor
  · intro ht hcore
    have hy1 : (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q').1 ≠ 0 := by
      rw [hy, homotopyAmbient_fst]
      exact smul_ne_zero (factor_pos t _ hc1 ht).ne' hx1
    have hy2 : (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q').2 ≠ 0 := by
      rw [hy, homotopyAmbient_snd]
      exact smul_ne_zero (factor_pos t _ hc2 ht).ne' hx2
    rcases hcore with ⟨o, ho, he⟩ | ⟨p, hp, he⟩
    · obtain ⟨a, ha, hao⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
        FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n) ⟨k, q'⟩ o).mp he.symm
      have hz : (a.2.2 : Plane) = 0 := by
        have h2 := congrArg (fun y : FiniteKinkPorts.Outside n => (y.2 : Plane)) hao
        exact h2.trans ho
      have hax : FiniteKinkPlumbing.localPorts sign a ∈ FiniteKinkRetraction.localAxes sign := by
        change GlobalSelfPlumbing.localPorts (sign a.1.1) (a.1.2, a.2) ∈
          GlobalPlumbingCore.localAxes (sign a.1.1)
        change (KinkyPlumbing.closedRealization _ _ _).1 = 0 ∨ (KinkyPlumbing.closedRealization _ _ _).2 = 0
        rw [GlobalPlumbingCore.localPorts_realization]
        cases a.1.2
        · exact Or.inr hz
        · left
          simp [KinkyPlumbing.signedSwap_apply, hz]
      rw [ha] at hax
      change (KinkyPlumbing.closedRealization _ _ q').1 = 0 ∨ (KinkyPlumbing.closedRealization _ _ q').2 = 0 at hax
      rcases hax with h0 | h0
      · exact hy1 h0
      · exact hy2 h0
    · have hpq := (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective he
      rw [hpq] at hp
      change (KinkyPlumbing.closedRealization _ _ q').1 = 0 ∨ (KinkyPlumbing.closedRealization _ _ q').2 = 0 at hp
      rcases hp with h0 | h0
      · exact hy1 h0
      · exact hy2 h0
  · intro ht hbd
    rw [FiniteKinkBoundary.localInclusion_mem_iff] at hbd
    change ¬ (‖(KinkyPlumbing.closedRealization _ _ q').1‖ < normalRadius ∨
      ‖(KinkyPlumbing.closedRealization _ _ q').2‖ < normalRadius) at hbd
    apply hbd
    rw [hy, homotopyAmbient_fst, homotopyAmbient_snd, norm_smul, norm_smul]
    have ht1 := t.2.2
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hw : ‖x.2‖ = normalRadius := le_antisymm h2 hb'.2
      have hc : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C ‖x.2‖ ‖x.1‖ = 0 :=
        LocalPlumbingRetraction.coefficient_eq_zero (by norm_num [GlobalPlumbingRetraction.C,
          GlobalSelfPlumbing.portRadius, GlobalSelfPlumbing.normalRadius]) (norm_nonneg _)
          (hw.trans_le hb'.1)
      right
      rw [hc, mul_zero, add_zero, hw, Real.norm_of_nonneg (by linarith)]
      nlinarith [normalRadius_pos]
    · have hz : ‖x.1‖ = normalRadius := le_antisymm h1 hb'.1
      have hc : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C ‖x.1‖ ‖x.2‖ = 0 :=
        LocalPlumbingRetraction.coefficient_eq_zero (by norm_num [GlobalPlumbingRetraction.C,
          GlobalSelfPlumbing.portRadius, GlobalSelfPlumbing.normalRadius]) (norm_nonneg _)
          (hz.trans_le hb'.2)
      left
      rw [hc, mul_zero, add_zero, hz, Real.norm_of_nonneg (by linarith)]
      nlinarith [normalRadius_pos]

theorem outside_track_props (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n)
    (hb : FiniteKinkPlumbing.outsideInclusion sign o ∈ FiniteKinkBoundary.boundarySet sign)
    (ho : ∀ a, FiniteKinkPlumbing.outsideInclusion sign o ≠ FiniteKinkPlumbing.outerMark sign a) (t : I) :
    ((t : ℝ) < 1 → FiniteKinkRetraction.homotopyFun sign (t, FiniteKinkPlumbing.outsideInclusion sign o) ∉
        FiniteKinkRetraction.coreSet sign) ∧
    (0 < (t : ℝ) → FiniteKinkRetraction.homotopyFun sign (t, FiniteKinkPlumbing.outsideInclusion sign o) ∉
        FiniteKinkBoundary.boundarySet sign) := by
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff] at hb
  have hbase : ‖(o.1 : Plane)‖ ≠ FiniteKinkPorts.outerRadius n := by
    intro h
    apply ho (⟨⟨(o.1 : Plane), mem_sphere_zero_iff_norm.mpr h⟩, o.2⟩)
    rfl
  have hnormal : ‖(o.2 : Plane)‖ = normalRadius := hb.resolve_left hbase
  rw [FiniteKinkRetraction.homotopyFun_outside]
  set o' := FiniteKinkRetraction.outsideHomotopy n (t, o) with ho'
  have hn' : ‖(o'.2 : Plane)‖ = (1 - (t : ℝ)) * normalRadius := by
    change ‖(1 - (t : ℝ)) • (o.2 : Plane)‖ = _
    rw [norm_smul, hnormal, Real.norm_of_nonneg (by linarith [t.2.2])]
  have hb' : (o'.1 : Plane) = o.1 := rfl
  constructor
  · intro ht hcore
    have hnz : (o'.2 : Plane) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn'
      have : 0 < (1 - (t : ℝ)) * normalRadius := mul_pos (by linarith) normalRadius_pos
      linarith
    rcases hcore with ⟨x, hx, he⟩ | ⟨p, hp, he⟩
    · have hxo := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he
      rw [hxo] at hx
      exact hnz hx
    · obtain ⟨a, ha, hao⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
        FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n) p o').mp he
      have hz := port_normal_eq_zero_of_axes sign a (ha ▸ hp)
      apply hnz
      have h2 := congrArg (fun y : FiniteKinkPorts.Outside n => (y.2 : Plane)) hao
      exact h2.symm.trans hz
  · intro ht hbd
    rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff] at hbd
    rcases hbd with h | h
    · exact hbase h
    · rw [hn'] at h
      have : (1 - (t : ℝ)) * normalRadius < normalRadius := by nlinarith [normalRadius_pos]
      linarith

/-- **Contact law of the track.** The track of a physical-boundary point off the outer torus is off the
core before time one and off the physical boundary after time zero. -/
theorem track_props (sign : Fin n → Bool) (p : FiniteKinkPlumbing.Space sign)
    (hb : p ∈ FiniteKinkBoundary.boundarySet sign)
    (ho : ∀ a, p ≠ FiniteKinkPlumbing.outerMark sign a) (t : I) :
    ((t : ℝ) < 1 → FiniteKinkRetraction.homotopyFun sign (t, p) ∉ FiniteKinkRetraction.coreSet sign) ∧
    (0 < (t : ℝ) → FiniteKinkRetraction.homotopyFun sign (t, p) ∉ FiniteKinkBoundary.boundarySet sign) := by
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl q =>
      rcases q with ⟨k, q⟩
      exact local_track_props sign k q hb t
    | inr o =>
      exact outside_track_props sign o hb ho t

/-! ### The generator core is a non-outer boundary point -/

theorem explicitAttach_ne_outerMark (sign : Fin n → Bool) (q : ℕ) (k : Fin n)
    (a : FiniteKinkPorts.OuterTorus q) (b : FiniteKinkPorts.OuterTorus n) :
    CoreFramedTubeBridge.explicitAttachMap sign (fun _ => q) k a ≠ FiniteKinkPlumbing.outerMark sign b := by
  intro h
  have hc : FiniteKinkPlumbing.outerMark sign b = FiniteCorrectedOuterMark.correctedMark sign
      ((FiniteCorrectedOuterMark.markingTwist sign).symm b) := by
    change _ = FiniteKinkPlumbing.outerMark sign ((FiniteCorrectedOuterMark.markingTwist sign)
      ((FiniteCorrectedOuterMark.markingTwist sign).symm b))
    rw [Homeomorph.apply_symm_apply]
  have hin : CassonDesignRealization.ArbitraryTree.block sign
      (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => q) k a) ∈
      range (CassonDesignRealization.ArbitraryTree.cap sign k q) :=
    (CassonDesignRealization.ArbitraryTree.block_mem_cap_iff sign k q _).mpr ⟨a, rfl⟩
  rw [h, hc, CassonDesignRealization.ArbitraryTree.block_outer] at hin
  exact CassonDesignRealization.ArbitraryTree.outer_not_mem_cap sign k q _ hin

theorem tubeCore_mem_boundary (T : LevelTree) (w : Vertex T 1) (z : ChildCircle T w) :
    tubeCore T w z ∈ FiniteKinkBoundary.boundarySet (T.sign 0 (parentOf T w)) :=
  CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ _

theorem tubeCore_ne_outerMark (T : LevelTree) (w : Vertex T 1) (z : ChildCircle T w)
    (b : FiniteKinkPorts.OuterTorus (T.kinkCount 0 (parentOf T w))) :
    tubeCore T w z ≠ FiniteKinkPlumbing.outerMark (T.sign 0 (parentOf T w)) b :=
  explicitAttach_ne_outerMark _ _ _ _ b

/-! ### Coincidences between blocks -/

theorem blockIn_eq_nodeBlock (T : LevelTree) {d d' : ℕ} {v : Vertex T d} {v' : Vertex T d'}
    {p : FiniteKinkPlumbing.Space (T.sign d v)} {p' : FiniteKinkPlumbing.Space (T.sign d' v')}
    (h : blockIn T d v p = blockIn T d' v' p') :
    CassonDesignRealization.ArbitraryTree.nodeBlock T d v p =
      CassonDesignRealization.ArbitraryTree.nodeBlock T d' v' p' := by
  have h' := congrArg (fun x => ((CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T x :
    CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Complement T) :
    CassonDesignRealization.ArbitraryTree.RootHandle T)) h
  simpa only [CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block] using h'

/-- A depth-0 / depth-1 coincidence lies on the parent's explicit tube and the child's corrected
outer torus. -/
theorem root_child_coincidence (T : LevelTree) (u : Vertex T 0) (p : FiniteKinkPlumbing.Space (T.sign 0 u))
    (w : Vertex T 1) (q : FiniteKinkPlumbing.Space (T.sign 1 w))
    (h : CassonDesignRealization.ArbitraryTree.nodeBlock T 0 u p =
      CassonDesignRealization.ArbitraryTree.nodeBlock T 1 w q) :
    p ∈ FiniteKinkBoundary.boundarySet (T.sign 0 u) ∧
      q ∈ range (FiniteCorrectedOuterMark.correctedMark (T.sign 1 w)) := by
  obtain rfl : u = (T.children 0 w).1 := (rootVertex_unique T u).trans (rootVertex_unique T _).symm
  obtain ⟨a, hp, hq⟩ :=
    (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 0 w p q).mp h
  exact ⟨hp ▸ CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ _, ⟨a, hq.symm⟩⟩

/-! ### The cylinder -/

theorem attachCylinder_zero (T : LevelTree) (w : Vertex T 1) (z : ChildCircle T w) :
    attachCylinder T w (0, z) =
      blockIn T 1 w (FiniteKinkCore.coreDisk (T.sign 1 w) ⟨(z : Plane), sphere_subset_closedBall z.2⟩) := by
  change blockIn T 0 (parentOf T w)
      (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T w)) (0, tubeCore T w z)) = _
  rw [FiniteKinkRetraction.homotopyFun_zero]
  have hseam : blockIn T 0 (parentOf T w) (tubeCore T w z) =
      blockIn T 1 w (FiniteCorrectedOuterMark.correctedMark (T.sign 1 w) (z, GlobalPlumbingCore.normalZero)) :=
    Quotient.sound (Relation.EqvGen.rel _ _
      (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam 0 w (z, GlobalPlumbingCore.normalZero)))
  rw [hseam]
  congr 1
  change FiniteKinkPlumbing.outerMark (T.sign 1 w)
      (FiniteCorrectedOuterMark.markingTwist (T.sign 1 w) (z, GlobalPlumbingCore.normalZero)) = _
  rw [FiniteCorrectedOuterMark.markingTwist_center, ← FiniteKinkCore.core_outerCircle]

theorem attachTrack_one_mem (T : LevelTree) (w : Vertex T 1) (z : ChildCircle T w) :
    attachTrack T w (1, z) ∈ range (FiniteKinkCore.coreDisk (T.sign 0 (parentOf T w))) := by
  rw [FiniteKinkRetraction.range_coreDisk]
  exact FiniteKinkRetraction.homotopyFun_one_mem_core _ _

theorem attachCylinder_one (T : LevelTree) (w : Vertex T 1) (z : ChildCircle T w) :
    attachCylinder T w (1, z) ∈ coreImage T 0 (parentOf T w) :=
  ⟨attachTrack T w (1, z), attachTrack_one_mem T w z, rfl⟩

theorem attachTrack_not_core (T : LevelTree) (w : Vertex T 1) (t : I) (z : ChildCircle T w)
    (ht : (t : ℝ) < 1) :
    attachTrack T w (t, z) ∉ range (FiniteKinkCore.coreDisk (T.sign 0 (parentOf T w))) := by
  rw [FiniteKinkRetraction.range_coreDisk]
  exact (track_props _ _ (tubeCore_mem_boundary T w z) (tubeCore_ne_outerMark T w z) t).1 ht

theorem attachTrack_not_boundary (T : LevelTree) (w : Vertex T 1) (t : I) (z : ChildCircle T w)
    (ht : 0 < (t : ℝ)) :
    attachTrack T w (t, z) ∉ FiniteKinkBoundary.boundarySet (T.sign 0 (parentOf T w)) :=
  (track_props _ _ (tubeCore_mem_boundary T w z) (tubeCore_ne_outerMark T w z) t).2 ht

theorem attachCylinder_ne_child (T : LevelTree) (w : Vertex T 1) (t : I) (z : ChildCircle T w)
    (ht : 0 < (t : ℝ)) (w' : Vertex T 1) (q : FiniteKinkPlumbing.Space (T.sign 1 w')) :
    attachCylinder T w (t, z) ≠ blockIn T 1 w' q := by
  intro h
  have h' := blockIn_eq_nodeBlock T h
  exact attachTrack_not_boundary T w t z ht (root_child_coincidence T _ _ w' q h').1

/-! ### The meridian -/

theorem meridianBase_dist (a : FiniteKinkPorts.Label n) :
    2 ≤ dist meridianBase (FiniteKinkPorts.center a) := by
  rw [dist_eq_norm, meridianBase, FiniteKinkPorts.center]
  have h := Complex.abs_im_le_norm (2 * Complex.I - (FiniteKinkPorts.centerReal a : ℂ))
  simp at h
  exact h

theorem meridianOutside_ne_port (z : sphere (0 : ℂ) 1) (a : FiniteKinkPorts.Trace n) :
    FiniteKinkPorts.outsidePort a ≠ meridianOutside n z := by
  intro h
  have hb := congrArg (fun y : FiniteKinkPorts.Outside n => (y.1 : Plane)) h
  change FiniteKinkPorts.center a.1 + (a.2.1 : Plane) = meridianBase at hb
  have hd := meridianBase_dist a.1
  rw [← hb, dist_eq_norm, add_sub_cancel_left, mem_sphere_zero_iff_norm.mp a.2.1.2] at hd
  norm_num [GlobalSelfPlumbing.portRadius] at hd

theorem meridianOutside_normal_ne (z : sphere (0 : ℂ) 1) :
    ((meridianOutside n z).2 : Plane) ≠ 0 := by
  change meridianRadius • (z : ℂ) ≠ 0
  refine smul_ne_zero (by norm_num [meridianRadius, GlobalSelfPlumbing.normalRadius]) ?_
  intro h0
  have hn := mem_sphere_zero_iff_norm.mp z.2
  rw [h0, norm_zero] at hn
  norm_num at hn

theorem meridian_not_core (sign : Fin n → Bool) (z : sphere (0 : ℂ) 1) :
    FiniteKinkPlumbing.outsideInclusion sign (meridianOutside n z) ∉ FiniteKinkRetraction.coreSet sign := by
  rintro (⟨x, hx, he⟩ | ⟨p, hp, he⟩)
  · have hxo := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he
    rw [hxo] at hx
    exact meridianOutside_normal_ne z hx
  · obtain ⟨a, -, hao⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
      FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n) p _).mp he
    exact meridianOutside_ne_port z a hao

theorem meridian_not_corrected (sign : Fin n → Bool) (z : sphere (0 : ℂ) 1) :
    FiniteKinkPlumbing.outsideInclusion sign (meridianOutside n z) ∉
      range (FiniteCorrectedOuterMark.correctedMark sign) := by
  rintro ⟨a, ha⟩
  have he : FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign a) = meridianOutside n z :=
    (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective ha
  have hb := congrArg (fun y : FiniteKinkPorts.Outside n => ‖(y.1 : Plane)‖) he
  change ‖((FiniteCorrectedOuterMark.markingTwist sign a).1 : Plane)‖ = ‖meridianBase‖ at hb
  rw [mem_sphere_zero_iff_norm.mp (FiniteCorrectedOuterMark.markingTwist sign a).1.2, meridianBase,
    norm_mul, Complex.norm_I, mul_one, Complex.norm_two] at hb
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold FiniteKinkPorts.outerRadius at hb
  linarith

theorem meridianPoint_mem (T : LevelTree) (v : Vertex T 1) (z : sphere (0 : ℂ) 1) :
    meridianPoint T v z ∈ threeStagePrefix T \ lowSpine T := by
  refine ⟨mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨v, _, rfl⟩⟩, ?_⟩
  rintro ((h | h) | h)
  · obtain ⟨u, c, -, hc⟩ := by simpa only [mem_iUnion, mem_image] using h
    have h' := blockIn_eq_nodeBlock T hc
    exact meridian_not_corrected _ z (root_child_coincidence T u c v _ h').2
  · obtain ⟨v', c, hc, he⟩ := by simpa only [mem_iUnion, mem_image] using h
    have h' := blockIn_eq_nodeBlock T he
    by_cases hvv : v' = v
    · subst hvv
      have hcq := (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 1 v').injective h'
      rw [FiniteKinkRetraction.range_coreDisk, hcq] at hc
      exact meridian_not_core _ z hc
    · exact Set.disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T 1 hvv)
        ⟨_, rfl⟩ ⟨_, h'.symm⟩
  · obtain ⟨w, p, he⟩ := by simpa only [mem_iUnion, mem_range] using h
    have h' := blockIn_eq_nodeBlock T he
    exact meridian_not_corrected _ z (root_child_coincidence T _ _ v _ h').2

theorem lowSpine_subset (T : LevelTree) : lowSpine T ⊆ threeStagePrefix T := by
  rintro x ((h | h) | h)
  · obtain ⟨u, c, -, rfl⟩ := by simpa only [mem_iUnion, mem_image] using h
    exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨u, _, rfl⟩⟩
  · obtain ⟨v, c, -, rfl⟩ := by simpa only [mem_iUnion, mem_image] using h
    exact mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨v, _, rfl⟩⟩
  · obtain ⟨w, p, rfl⟩ := by simpa only [mem_iUnion, mem_range] using h
    exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨parentOf T w, _, rfl⟩⟩

/-- **CP1.** -/
theorem cp1 : cp1Target := fun T =>
  ⟨attachCylinder_zero T, attachCylinder_one T, attachTrack_not_core T, attachTrack_not_boundary T,
    attachCylinder_ne_child T, lowSpine_subset T, meridianPoint_mem T⟩

/-- The second-core meridian as a loop in `T₃ − C₁₋₂`. -/
def secondCoreMeridian (T : LevelTree) (v : Vertex T 1) :
    C(sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
  ⟨fun z => ⟨meridianPoint T v z, meridianPoint_mem T v z⟩,
    (meridianPoint T v).continuous.subtype_mk _⟩

end Poincare4D.ThreeStageMeridian
