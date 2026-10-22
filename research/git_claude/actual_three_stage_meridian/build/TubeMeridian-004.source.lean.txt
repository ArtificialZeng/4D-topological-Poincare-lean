import TubeMeridianTarget

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP2 leaf L2b: the tube meridian at any tube parameter, proved

We prove the frozen `tubeMeridianTarget`. The free homotopy has three parts.
1. The first-leaf slide, from the second-core meridian to the seam meridian.
2. A slide of the child's normal circle along the child's outer circle, from `seamPoint` to `b`. Every
   intermediate loop is a depth-1 point off the child core, because an outer mark with nonzero
   normal is not a core point (`outerMark_not_mem_core`). So it lies in `T₃ − C₁₋₂`
   (`child_point_not_mem_lowSpine`).
3. The SDR descent of L2, at the tube parameter `b`.

The corrected seam at `b` (`outerMark_eq_tube`) is the computation of `seamMeridian_eq_tube` with
`seamPoint` replaced by `b`. The phase is `c = phase(θ_b)^(-correction)`.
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

/-! ### The corrected seam at any outer-circle point -/

theorem outerMark_eq_tube (T : LevelTree) (v : Vertex T 1)
    (b : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 1 v))) :
    ∃ c : Circle, ∀ z : sphere (0 : ℂ) 1,
      blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
          (b, (meridianOutside (T.kinkCount 1 v) z).2)) =
        blockIn T 0 (parentOf T v)
          (CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T v))
            (fun _ => T.kinkCount 1 v) (kinkOf T v) (tubeNormalAt (T.kinkCount 1 v) b c z)) := by
  refine ⟨(FiniteOuterTorusTwist.phaseCoordinate
      (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 1 v) b)) ^
      (-(FiniteCorrectedOuterMark.correction (T.sign 1 v))), fun z => ?_⟩
  have hb : FiniteKinkPlumbing.outerMark (T.sign 1 v) (b, (meridianOutside (T.kinkCount 1 v) z).2) =
      FiniteCorrectedOuterMark.correctedMark (T.sign 1 v)
        ((FiniteCorrectedOuterMark.markingTwist (T.sign 1 v)).symm
          (b, (meridianOutside (T.kinkCount 1 v) z).2)) := by
    change _ = FiniteKinkPlumbing.outerMark (T.sign 1 v)
      ((FiniteCorrectedOuterMark.markingTwist (T.sign 1 v))
        ((FiniteCorrectedOuterMark.markingTwist (T.sign 1 v)).symm _))
    rw [Homeomorph.apply_symm_apply]
  have key : ∀ A : FiniteKinkPorts.OuterTorus (T.kinkCount 1 v),
      blockIn T 1 v (FiniteCorrectedOuterMark.correctedMark (T.sign 1 v) A) =
        blockIn T 0 (parentOf T v) (CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T v))
          (fun _ => T.kinkCount 1 v) (kinkOf T v) A) := fun A =>
    (Quotient.sound (Relation.EqvGen.rel _ _
      (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam 0 v A))).symm
  rw [hb, key]
  congr 2
  have ha : (FiniteCorrectedOuterMark.markingTwist (T.sign 1 v)).symm
      (b, (meridianOutside (T.kinkCount 1 v) z).2) =
      FiniteOuterTorusTwist.outerTwist (T.kinkCount 1 v)
        (-(FiniteCorrectedOuterMark.correction (T.sign 1 v))) (b, (meridianOutside (T.kinkCount 1 v) z).2) :=
    FiniteOuterTorusTwist.outerTwist_symm_apply _ _ _
  apply Prod.ext
  · rw [ha, FiniteOuterTorusTwist.outerTwist_base]
    rfl
  · apply Subtype.ext
    rw [ha, FiniteOuterTorusTwist.outerTwist_normal]
    change _ * (meridianRadius • (z : ℂ)) = meridianRadius • (_ * (z : ℂ))
    rw [mul_smul_comm]

/-! ### The slide along the child's outer circle -/

/-- The arc of the outer circle from `seamPoint` (angle `π/2`) to `b` (angle `arg b`). -/
def outerArc (n : ℕ) (b : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) (τ : I) :
    sphere (0 : Plane) (FiniteKinkPorts.outerRadius n) :=
  ⟨(FiniteKinkPorts.outerRadius n : ℂ) *
      Complex.exp ((((1 - (τ : ℝ)) * (Real.pi / 2) + (τ : ℝ) * Complex.arg (b : ℂ) : ℝ) : ℂ) * Complex.I), by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos n).le]⟩

theorem continuous_outerArc (n : ℕ) (b : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) :
    Continuous (outerArc n b) := by
  apply Continuous.subtype_mk
  fun_prop

theorem outerArc_zero (n : ℕ) (b : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) :
    outerArc n b 0 = seamPoint n := by
  apply Subtype.ext
  change (FiniteKinkPorts.outerRadius n : ℂ) *
      Complex.exp ((((1 - 0) * (Real.pi / 2) + 0 * Complex.arg (b : ℂ) : ℝ) : ℂ) * Complex.I) =
    (FiniteKinkPorts.outerRadius n : ℂ) * Complex.I
  have harg : ((((1 - 0) * (Real.pi / 2) + 0 * Complex.arg (b : ℂ) : ℝ) : ℂ) * Complex.I) =
      Real.pi / 2 * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

theorem outerArc_one (n : ℕ) (b : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) :
    outerArc n b 1 = b := by
  apply Subtype.ext
  change (FiniteKinkPorts.outerRadius n : ℂ) *
      Complex.exp ((((1 - 1) * (Real.pi / 2) + 1 * Complex.arg (b : ℂ) : ℝ) : ℂ) * Complex.I) = b
  have hb : ‖(b : ℂ)‖ = FiniteKinkPorts.outerRadius n := mem_sphere_zero_iff_norm.mp b.2
  have harg : ((((1 - 1) * (Real.pi / 2) + 1 * Complex.arg (b : ℂ) : ℝ) : ℂ)) = (Complex.arg (b : ℂ) : ℂ) := by
    push_cast
    ring
  rw [harg]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (b : ℂ), hb]

/-- A child outer mark with nonzero normal lies in `T₃ − C₁₋₂`. -/
theorem outerMark_mem (T : LevelTree) (v : Vertex T 1)
    (b : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 1 v))) (z : sphere (0 : ℂ) 1) :
    blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v) (b, (meridianOutside (T.kinkCount 1 v) z).2)) ∈
      threeStagePrefix T \ lowSpine T := by
  refine ⟨mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨v, ⟨_, rfl⟩⟩⟩, ?_⟩
  apply child_point_not_mem_lowSpine
  rw [← FiniteKinkRetraction.range_coreDisk]
  exact FinitePeripheralHomotopy.outerMark_not_mem_core (T.sign 1 v) b
    ⟨(meridianOutside (T.kinkCount 1 v) z).2, meridianOutside_normal_ne z⟩

/-! ### The SDR descent at the tube parameter `b` -/

theorem descendedAt_not_rootCore (T : LevelTree) (v : Vertex T 1)
    (b : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 1 v))) (c : Circle) (t : I)
    (ht : (t : ℝ) < 1) (z : sphere (0 : ℂ) 1) : descendedAt T v b c t z ∉ rootCore T := by
  intro hm
  obtain ⟨u, c', ⟨c₀, rfl⟩, he⟩ := mem_iUnion.mp hm
  have h' := blockIn_eq_nodeBlock T he
  obtain rfl : u = parentOf T v := (rootVertex_unique T u).trans (rootVertex_unique T _).symm
  have hcq := (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 0 _).injective h'
  apply (track_props _ _ (CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ _)
    (explicitAttach_ne_outerMark _ _ _ _) t).1 ht
  rw [← FiniteKinkRetraction.range_coreDisk]
  exact ⟨c₀, hcq⟩

theorem descendedAt_mem (T : LevelTree) (v : Vertex T 1)
    (b : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 1 v))) (c : Circle) (t : I)
    (ht : (t : ℝ) < 1) (ht0 : 0 < (t : ℝ)) (z : sphere (0 : ℂ) 1) :
    descendedAt T v b c t z ∈ threeStagePrefix T \ lowSpine T := by
  refine ⟨mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨parentOf T v, ⟨_, rfl⟩⟩⟩, ?_⟩
  rintro ((h | h) | h)
  · exact descendedAt_not_rootCore T v b c t ht z h
  · obtain ⟨w', c', ⟨c₁, rfl⟩, he⟩ := mem_iUnion.mp h
    have hb := (root_child_coincidence T _ _ w' _ (blockIn_eq_nodeBlock T he.symm)).1
    exact (track_props _ _ (CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ _)
      (explicitAttach_ne_outerMark _ _ _ _) t).2 ht0 hb
  · obtain ⟨w', ⟨t', z'⟩, he⟩ := mem_iUnion.mp h
    by_cases ht' : (t' : ℝ) = 1
    · obtain rfl : t' = 1 := Subtype.ext ht'
      apply descendedAt_not_rootCore T v b c t ht z
      rw [← he]
      exact mem_iUnion.mpr ⟨parentOf T w', attachCylinder_one T w' z'⟩
    · have hs := (tubeTrack_eq T w' v t' t (z', GlobalPlumbingCore.normalZero)
        (tubeNormalAt (T.kinkCount 1 v) b c z) he).2 (t_lt_one_of_ne ht') ht
      obtain ⟨rfl, hh⟩ := Sigma.mk.inj hs
      have hp := eq_of_heq hh
      apply tubeNormal_ne_zero (T.kinkCount 1 w') c z
      have h2 := congrArg (fun p : I × FiniteKinkPorts.OuterTorus (T.kinkCount 1 w') => (p.2.2 : Plane)) hp
      exact h2.symm

theorem continuous_descendedAt (T : LevelTree) (v : Vertex T 1)
    (b : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 1 v))) (c : Circle) :
    Continuous fun p : I × sphere (0 : ℂ) 1 => descendedAt T v b c p.1 p.2 :=
  (blockIn T 0 (parentOf T v)).continuous.comp ((FiniteKinkRetraction.continuous_homotopyFun _).comp
    (continuous_fst.prodMk ((CoreFramedTubeBridge.explicitAttachMap _ _ _).continuous.comp
      ((continuous_tubeNormalAt _ b c).comp continuous_snd))))

/-- **L2b.** -/
theorem tubeMeridian_holds : tubeMeridianTarget := by
  intro T v b
  obtain ⟨c, hc⟩ := outerMark_eq_tube T v b
  have hzero : ∀ z, blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
      (b, (meridianOutside (T.kinkCount 1 v) z).2)) = descendedAt T v b c 0 z := fun z => by
    rw [hc z]
    change _ = blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun _ (0, _))
    rw [FiniteKinkRetraction.homotopyFun_zero]
  refine ⟨c, hzero, fun s hs => ?_⟩
  obtain ⟨⟨H₁, h0, h1⟩, -⟩ := seamSlide_holds T v
  have harc : ∀ (τ : I) (z : sphere (0 : ℂ) 1),
      blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v) (outerArc (T.kinkCount 1 v) b τ, (meridianOutside (T.kinkCount 1 v) z).2)) ∈
        threeStagePrefix T \ lowSpine T := fun τ z => outerMark_mem T v _ z
  have hmem : ∀ t : I, (t : ℝ) < 1 → ∀ z, descendedAt T v b c t z ∈ threeStagePrefix T \ lowSpine T := by
    intro t ht z
    by_cases ht0 : (t : ℝ) = 0
    · obtain rfl : t = 0 := Subtype.ext ht0
      rw [← hzero z]
      exact outerMark_mem T v b z
    · exact descendedAt_mem T v b c t ht (lt_of_le_of_ne t.2.1 (Ne.symm ht0)) z
  let τs : I → I := fun r => ⟨(r : ℝ) * s, unitInterval.mul_mem r.2 s.2⟩
  have hτc : Continuous τs := ((continuous_subtype_val).mul continuous_const).subtype_mk _
  have hτ0 : τs 0 = 0 := Subtype.ext (by simp [τs])
  have hτ1 : τs 1 = s := Subtype.ext (by simp [τs])
  have hτlt : ∀ r, (τs r : ℝ) < 1 := fun r => lt_of_le_of_lt (mul_le_of_le_one_left s.2.1 r.2.2) hs
  have hcarc : Continuous fun p : I × sphere (0 : ℂ) 1 =>
      blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v) (outerArc (T.kinkCount 1 v) b p.1, (meridianOutside (T.kinkCount 1 v) p.2).2)) :=
    (blockIn T 1 v).continuous.comp ((FiniteKinkPlumbing.isClosedEmbedding_outerMark _).continuous.comp
      (((continuous_outerArc _ b).comp continuous_fst).prodMk
        (continuous_snd.comp ((continuous_meridianOutside _).comp continuous_snd))))
  let f₀ : C(sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
    ⟨fun z => H₁ (0, z), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let f₁ : C(sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
    ⟨fun z => H₁ (1, z), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let f₂ : C(sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
    ⟨fun z => ⟨_, harc 1 z⟩, (hcarc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let f₃ : C(sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
    ⟨fun z => ⟨descendedAt T v b c s z, hmem s hs z⟩,
      (descendedAt T v b c s).continuous.subtype_mk _⟩
  let F : ContinuousMap.Homotopy f₀ f₁ :=
    { toFun := H₁
      continuous_toFun := H₁.continuous
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  let G : ContinuousMap.Homotopy f₁ f₂ :=
    { toFun := fun p => ⟨_, harc p.1 p.2⟩
      continuous_toFun := hcarc.subtype_mk _
      map_zero_left := fun z => Subtype.ext (by
        change blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
          (outerArc (T.kinkCount 1 v) b 0, (meridianOutside (T.kinkCount 1 v) z).2)) = (H₁ (1, z)).val
        rw [outerArc_zero, h1 z]
        rfl)
      map_one_left := fun _ => rfl }
  let K : ContinuousMap.Homotopy f₂ f₃ :=
    { toFun := fun p => ⟨descendedAt T v b c (τs p.1) p.2, hmem _ (hτlt p.1) p.2⟩
      continuous_toFun := ((continuous_descendedAt T v b c).comp
        ((hτc.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
      map_zero_left := fun z => Subtype.ext (by
        change descendedAt T v b c (τs 0) z = blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
          (outerArc (T.kinkCount 1 v) b 1, (meridianOutside (T.kinkCount 1 v) z).2))
        rw [hτ0, outerArc_one, hzero z])
      map_one_left := fun z => Subtype.ext (by
        change descendedAt T v b c (τs 1) z = descendedAt T v b c s z
        rw [hτ1]) }
  refine ⟨((F.trans G).trans K).toContinuousMap, fun z => ?_, fun z => ?_⟩
  · change (((F.trans G).trans K) (0, z)).val = _
    rw [ContinuousMap.Homotopy.apply_zero]
    exact h0 z
  · change (((F.trans G).trans K) (1, z)).val = _
    rw [ContinuousMap.Homotopy.apply_one]
    rfl

end Poincare4D.ThreeStageMeridian
