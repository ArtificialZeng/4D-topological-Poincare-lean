import CylinderDescentTarget

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP2 leaf L2: descent along the attachment cylinder, proved

We prove the frozen `cylinderDescentTarget`.

The tube normal circle `x_z` at the seam is a physical-boundary point of the root, off the outer torus,
with nonzero tube normal. For `0 < t < 1` its SDR track `H(t, x_z)` avoids `C₁₋₂`:
- **root core:** `track_props` (no zero coordinate before time one);
- **second-stage cores:** after time zero the track is off the physical boundary, and a root point
  coinciding with a depth-1 point lies on the boundary (`root_child_coincidence`);
- **cylinders:** a cylinder point at time `1` lies in the root core. Before time one,
  `tubeTrack_eq` (the CP1b injectivity `track_injective`, together with block disjointness) forces
  equal vertex, time and tube parameter. That is impossible because the tube normal of `x_z` is
  nonzero while a cylinder has tube normal zero.

At `t = 0` the circle is the seam meridian, already in the complement by the first leaf. The free
homotopy is the first-leaf slide followed by the SDR descent `r ↦ H(r s, x_z)`.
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

/-- **Root tube tracks.** Equal points have equal vertices. Before time one they also have equal time
and tube parameter. -/
theorem tubeTrack_eq (T : LevelTree) (w w' : Vertex T 1) (t t' : I)
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount 1 w)) (a' : FiniteKinkPorts.OuterTorus (T.kinkCount 1 w'))
    (h : blockIn T 0 (parentOf T w) (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T w))
        (t, CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T w))
          (fun _ => T.kinkCount 1 w) (kinkOf T w) a)) =
      blockIn T 0 (parentOf T w') (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T w'))
        (t', CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T w'))
          (fun _ => T.kinkCount 1 w') (kinkOf T w') a'))) :
    w = w' ∧ ((t : ℝ) < 1 → (t' : ℝ) < 1 →
      (⟨w, (t, a)⟩ : Σ w : Vertex T 1, I × FiniteKinkPorts.OuterTorus (T.kinkCount 1 w)) =
        ⟨w', (t', a')⟩) := by
  change blockIn T 0 (T.children 0 w).1 (FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 w).1)
      (t, CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (T.children 0 w).1)
        (fun _ => T.kinkCount 1 w) (T.children 0 w).2 a)) =
    blockIn T 0 (T.children 0 w').1 (FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 w').1)
      (t', CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (T.children 0 w').1)
        (fun _ => T.kinkCount 1 w') (T.children 0 w').2 a')) at h
  generalize hc : T.children 0 w = c at h
  generalize hc' : T.children 0 w' = c' at h
  obtain ⟨u, k⟩ := c
  obtain ⟨u', k'⟩ := c'
  obtain rfl : u' = u := (rootVertex_unique T u').trans (rootVertex_unique T u).symm
  have hp := blockIn_root_injective T u' h
  have hww : w = w' := by
    by_contra hne
    have hkk : k ≠ k' := by
      rintro rfl
      exact hne ((T.children 0).injective (hc.trans hc'.symm))
    have m1 := explicitTrack_mem_block (T.sign 0 u') (fun _ => T.kinkCount 1 w) k a t
    have m2 := explicitTrack_mem_block (T.sign 0 u') (fun _ => T.kinkCount 1 w') k' a' t'
    rw [← hp] at m2
    exact disjoint_left.mp (CassonDesignRealization.ArbitraryFinite.disjoint_blocks (T.sign 0 u') hkk) m1 m2
  subst hww
  refine ⟨rfl, fun ht ht' => ?_⟩
  have hkk : k = k' := by
    have := hc.symm.trans hc'
    exact eq_of_heq (Sigma.mk.inj this).2
  subst hkk
  obtain ⟨rfl, haa⟩ := track_injective (T.sign 0 u')
    (CoreFramedTubeBridge.explicitAttachMap (T.sign 0 u') (fun _ => T.kinkCount 1 w) k a)
    (CoreFramedTubeBridge.explicitAttachMap (T.sign 0 u') (fun _ => T.kinkCount 1 w) k a')
    (CoreFramedTubeBridge.explicitAttachMap_mem_boundary (T.sign 0 u') (fun _ => T.kinkCount 1 w) k a)
    (CoreFramedTubeBridge.explicitAttachMap_mem_boundary (T.sign 0 u') (fun _ => T.kinkCount 1 w) k a')
    (explicitAttach_ne_outerMark (T.sign 0 u') (T.kinkCount 1 w) k a)
    (explicitAttach_ne_outerMark (T.sign 0 u') (T.kinkCount 1 w) k a') t t' ht ht' hp
  obtain rfl : a = a' := (CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap (T.sign 0 u')
    (fun _ => T.kinkCount 1 w) k).injective haa
  rfl

theorem tubeNormal_ne_zero (n : ℕ) (c : Circle) (z : sphere (0 : ℂ) 1) :
    ((tubeNormal n c z).2 : Plane) ≠ 0 := by
  change meridianRadius • ((c : ℂ) * (z : ℂ)) ≠ 0
  refine smul_ne_zero meridianRadius_pos.ne' (mul_ne_zero (Circle.coe_ne_zero c) ?_)
  intro h0
  have hz := mem_sphere_zero_iff_norm.mp z.2
  rw [h0, norm_zero] at hz
  norm_num at hz

theorem descended_not_rootCore (T : LevelTree) (v : Vertex T 1) (c : Circle) (t : I) (ht : (t : ℝ) < 1)
    (z : sphere (0 : ℂ) 1) : descendedMeridian T v c t z ∉ rootCore T := by
  intro hm
  obtain ⟨u, c', ⟨c₀, rfl⟩, he⟩ := mem_iUnion.mp hm
  have h' := blockIn_eq_nodeBlock T he
  obtain rfl : u = parentOf T v := (rootVertex_unique T u).trans (rootVertex_unique T _).symm
  have hcq := (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 0 _).injective h'
  apply (track_props _ _ (CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ _)
    (explicitAttach_ne_outerMark _ _ _ _) t).1 ht
  rw [← FiniteKinkRetraction.range_coreDisk]
  exact ⟨c₀, hcq⟩

/-- **The descended circle avoids the low spine strictly inside the cylinder.** -/
theorem descended_mem (T : LevelTree) (v : Vertex T 1) (c : Circle) (t : I) (ht : (t : ℝ) < 1)
    (ht0 : 0 < (t : ℝ)) (z : sphere (0 : ℂ) 1) :
    descendedMeridian T v c t z ∈ threeStagePrefix T \ lowSpine T := by
  refine ⟨mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨parentOf T v, ⟨_, rfl⟩⟩⟩, ?_⟩
  rintro ((h | h) | h)
  · exact descended_not_rootCore T v c t ht z h
  · obtain ⟨w', c', ⟨c₁, rfl⟩, he⟩ := mem_iUnion.mp h
    have hb := (root_child_coincidence T _ _ w' _ (blockIn_eq_nodeBlock T he.symm)).1
    exact (track_props _ _ (CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ _)
      (explicitAttach_ne_outerMark _ _ _ _) t).2 ht0 hb
  · obtain ⟨w', ⟨t', z'⟩, he⟩ := mem_iUnion.mp h
    by_cases ht' : (t' : ℝ) = 1
    · obtain rfl : t' = 1 := Subtype.ext ht'
      apply descended_not_rootCore T v c t ht z
      rw [← he]
      exact mem_iUnion.mpr ⟨parentOf T w', attachCylinder_one T w' z'⟩
    · have hs := (tubeTrack_eq T w' v t' t (z', GlobalPlumbingCore.normalZero)
        (tubeNormal (T.kinkCount 1 v) c z) he).2 (t_lt_one_of_ne ht') ht
      obtain ⟨rfl, hh⟩ := Sigma.mk.inj hs
      have hp := eq_of_heq hh
      apply tubeNormal_ne_zero (T.kinkCount 1 w') c z
      have h2 := congrArg (fun p : I × FiniteKinkPorts.OuterTorus (T.kinkCount 1 w') => (p.2.2 : Plane)) hp
      exact h2.symm

theorem continuous_descended (T : LevelTree) (v : Vertex T 1) (c : Circle) :
    Continuous fun p : I × sphere (0 : ℂ) 1 => descendedMeridian T v c p.1 p.2 :=
  (blockIn T 0 (parentOf T v)).continuous.comp ((FiniteKinkRetraction.continuous_homotopyFun _).comp
    (continuous_fst.prodMk ((CoreFramedTubeBridge.explicitAttachMap _ _ _).continuous.comp
      ((continuous_tubeNormal _ c).comp continuous_snd))))

/-- **L2.** -/
theorem cylinderDescent_holds : cylinderDescentTarget := by
  intro T v
  obtain ⟨⟨H₁, h0, h1⟩, c, hc⟩ := seamSlide_holds T v
  have hseam : ∀ z, seamMeridian T v z = descendedMeridian T v c 0 z := fun z => by
    rw [hc z]
    change _ = blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun _ (0, _))
    rw [FiniteKinkRetraction.homotopyFun_zero]
    rfl
  refine ⟨c, hseam, fun s hs => ?_⟩
  have hmem : ∀ t : I, (t : ℝ) < 1 → ∀ z, descendedMeridian T v c t z ∈ threeStagePrefix T \ lowSpine T := by
    intro t ht z
    by_cases ht0 : (t : ℝ) = 0
    · obtain rfl : t = 0 := Subtype.ext ht0
      rw [← hseam z, ← h1 z]
      exact (H₁ (1, z)).2
    · exact descended_mem T v c t ht (lt_of_le_of_ne t.2.1 (Ne.symm ht0)) z
  let τ : I → I := fun r => ⟨(r : ℝ) * s, unitInterval.mul_mem r.2 s.2⟩
  have hτc : Continuous τ := ((continuous_subtype_val).mul continuous_const).subtype_mk _
  have hτ0 : τ 0 = 0 := Subtype.ext (by simp [τ])
  have hτ1 : τ 1 = s := Subtype.ext (by simp [τ])
  have hτlt : ∀ r, (τ r : ℝ) < 1 := fun r => lt_of_le_of_lt (mul_le_of_le_one_left s.2.1 r.2.2) hs
  let f₀ : C(sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
    ⟨fun z => H₁ (0, z), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let f₁ : C(sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
    ⟨fun z => H₁ (1, z), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let f₂ : C(sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
    ⟨fun z => ⟨descendedMeridian T v c s z, hmem s hs z⟩,
      (descendedMeridian T v c s).continuous.subtype_mk _⟩
  let F : ContinuousMap.Homotopy f₀ f₁ :=
    { toFun := H₁
      continuous_toFun := H₁.continuous
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  let G : ContinuousMap.Homotopy f₁ f₂ :=
    { toFun := fun p => ⟨descendedMeridian T v c (τ p.1) p.2, hmem _ (hτlt p.1) p.2⟩
      continuous_toFun := ((continuous_descended T v c).comp
        ((hτc.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
      map_zero_left := fun z => Subtype.ext (by
        change descendedMeridian T v c (τ 0) z = (H₁ (1, z)).val
        rw [hτ0, h1 z, hseam z])
      map_one_left := fun z => Subtype.ext (by
        change descendedMeridian T v c (τ 1) z = descendedMeridian T v c s z
        rw [hτ1]) }
  refine ⟨(F.trans G).toContinuousMap, fun z => ?_, fun z => ?_⟩
  · change ((F.trans G) (0, z)).val = _
    rw [ContinuousMap.Homotopy.apply_zero]
    exact h0 z
  · change ((F.trans G) (1, z)).val = _
    rw [ContinuousMap.Homotopy.apply_one]
    rfl

end Poincare4D.ThreeStageMeridian
