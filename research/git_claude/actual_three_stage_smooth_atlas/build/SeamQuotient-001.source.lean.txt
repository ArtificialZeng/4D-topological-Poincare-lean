import SeamCoords
import MarkedAtlas

/-!
# Corrected seam: openness across the depth-1↔2 seam in the ORIGINAL quotient

- **`actualMap_cases`.** Every point of the common-space transport is either a patch point or an outside point
  whose base is a translated corridor point, of norm `< outerRadius − 1`. The proof uses `Quot.ind` on the
  original common adjunction space.
- **Separation.**
  - `explicitAttachMap_ne_correctedMark`: no generator-tube point is a corrected outer mark of the same block.
  - `core_ne_tube`: no core point (the original `coreSet`) is a tube point.
- **`isOpen_seam_design`.** Let `A` be an open set of the parent block and `B` an open set of the child
  block, consistent across the seam: every boundary point of `A` is a seam point `eam a` whose partner
  `cm a` lies in `B`, and symmetrically. Then `nodeBlock v '' A ∪ nodeBlock w '' B` is open in the root
  handle.
  - The complement is a finite union of closed sets, read through the original layer cover
    `region_layer_cover` and the original `disjoint_regions`, `node_overlap` and `adjacent_block_equal_iff`.
- **`isOpen_seam_blockUnion`.** The same set is open in `BlockUnion T`, through the original
  `InfiniteCorrected.homeomorph`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open DifferentialGeometry.Topology (adjunctionMk adjunctionLower adjunctionCell AdjunctionSpace)
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)

theorem corridor_norm_lt {z : Plane} (hz : z ∈ TwoKinkGeneratorTubes.corridor) : ‖z‖ < 2 := by
  have := Complex.norm_le_abs_re_add_abs_im z
  have h1 := hz.1
  have h2 := hz.2
  linarith

/-- Every point of the common-space transport is a patch point or an outside point whose base is a
translated corridor point, hence of norm `< outerRadius n − 1`. -/
theorem actualMap_cases {n : ℕ} (sign : Fin n → Bool) (c : FiniteKinkGeneratorTubes.CommonSpace sign) :
    (∃ j q, FiniteKinkGeneratorTubes.actualMap sign c = FiniteKinkPlumbing.localInclusion sign j q) ∨
    ∃ o : FiniteKinkPorts.Outside n, FiniteKinkGeneratorTubes.actualMap sign c = FiniteKinkPlumbing.outsideInclusion sign o ∧
      ‖(o.1 : Plane)‖ < outerRadius n - 1 := by
  induction c using Quot.ind with
  | mk z =>
  cases z with
  | inl x =>
    obtain ⟨j, q⟩ := x
    exact Or.inl ⟨j, q, FiniteKinkGeneratorTubes.actualMap_local sign j q⟩
  | inr y =>
    obtain ⟨j, p⟩ := y
    refine Or.inr ⟨FiniteKinkGeneratorTubes.translatedOutside j p, FiniteKinkGeneratorTubes.actualMap_outside sign j p, ?_⟩
    change ‖FiniteKinkGeneratorTubes.translation j (p.1 : Plane)‖ < _
    rw [FiniteKinkGeneratorTubes.translation, Homeomorph.coe_addLeft]
    have hc := corridor_norm_lt p.1.2
    have hb : ‖FiniteKinkGeneratorTubes.blockCenter j‖ ≤ 4 * ((n : ℝ) - 1) := by
      rw [FiniteKinkGeneratorTubes.blockCenter, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : (j : ℝ) ≤ (n : ℝ) - 1 := by
        have := j.isLt
        have : (j : ℕ) + 1 ≤ n := this
        have : ((j : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      linarith
    have := norm_add_le (FiniteKinkGeneratorTubes.blockCenter j) (p.1 : Plane)
    unfold outerRadius
    linarith

/-- **No generator-tube point is a corrected outer mark** of the same block. -/
theorem explicitAttachMap_ne_correctedMark {n : ℕ} (sign : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n)
    (a : FiniteKinkPorts.OuterTorus (count k)) (b : FiniteKinkPorts.OuterTorus n) :
    CoreFramedTubeBridge.explicitAttachMap sign count k a ≠ FiniteCorrectedOuterMark.correctedMark sign b := by
  intro h
  have hcm : FiniteCorrectedOuterMark.correctedMark sign b =
      FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign b)) := rfl
  have hnorm : ‖((FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign b)).1 : Plane)‖ = outerRadius n :=
    mem_sphere_zero_iff_norm.mp (FiniteCorrectedOuterMark.markingTwist sign b).1.2
  change FiniteKinkGeneratorTubes.actualMap sign (ExplicitFiniteGeneratorTubes.coordinateLift sign k _) = _ at h
  generalize ExplicitFiniteGeneratorTubes.coordinateLift sign k _ = c at h
  rw [hcm] at h
  rcases actualMap_cases sign c with ⟨j, q, hq⟩ | ⟨o, ho, hon⟩
  · rw [hq] at h
    obtain ⟨b', hb'⟩ := lower_eq_cell sign j q _ h.symm
    have hc := FiniteKinkPorts.norm_center_le (j, b')
    have ht : ‖((FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign b)).1 : Plane)‖ ≤
        ‖center (j, b')‖ + portRadius := by
      rw [← hb']
      calc _ = ‖center (j, b') + (((FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign b)).1 : Plane) - center (j, b'))‖ := by
            rw [add_sub_cancel]
        _ ≤ _ := by rw [dist_eq_norm]; exact norm_add_le _ _
    rw [hnorm] at ht
    unfold outerRadius at ht
    norm_num [portRadius] at ht
    linarith
  · rw [ho] at h
    have := outsideCoords_eq ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective h)
    have h1 : (o.1 : Plane) = ((FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign b)).1 : Plane) :=
      (Prod.ext_iff.mp this).1
    rw [h1, hnorm] at hon
    linarith

section design

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree (nodeBlock nodeEmbedding region RootHandle)

theorem nodeBlock_mem_region (T : LevelTree) (d : ℕ) (u : Vertex T d) (p : FiniteKinkPlumbing.Space (T.sign d u)) :
    nodeBlock T d u p ∈ region T d u :=
  ⟨_, rfl⟩

theorem region_child_subset (T : LevelTree) (d : ℕ) (u : Vertex T d) (k' : Fin (T.kinkCount d u)) :
    region T (d + 1) ((T.children d).symm ⟨u, k'⟩) ⊆ region T d u := by
  rw [CassonDesignRealization.ArbitraryTree.region_layer_cover T d u]
  exact (subset_iUnion (fun k => region T (d + 1) ((T.children d).symm ⟨u, k⟩)) k').trans subset_union_right

theorem mem_child_region (T : LevelTree) (d : ℕ) (u : Vertex T d) (k' : Fin (T.kinkCount d u))
    (p : FiniteKinkPlumbing.Space (T.sign d u))
    (h : nodeBlock T d u p ∈ region T (d + 1) ((T.children d).symm ⟨u, k'⟩)) :
    ∃ (count : Fin (T.kinkCount d u) → ℕ) (a : FiniteKinkPorts.OuterTorus (count k')),
      p = CoreFramedTubeBridge.explicitAttachMap (T.sign d u) count k' a := by
  have key : ∀ (c : Vertex T (d + 1)) (q : FiniteKinkPlumbing.Space (T.sign d (T.children d c).1)),
      nodeBlock T d (T.children d c).1 q ∈ region T (d + 1) c →
      ∃ (count : Fin (T.kinkCount d (T.children d c).1) → ℕ) (a : FiniteKinkPorts.OuterTorus (count (T.children d c).2)),
        q = CoreFramedTubeBridge.explicitAttachMap (T.sign d (T.children d c).1) count (T.children d c).2 a := by
    intro c q hq
    obtain ⟨a, ha⟩ := (CassonDesignRealization.ArbitraryTree.node_overlap T d c q).mp hq
    exact ⟨fun _ => T.kinkCount (d + 1) c, a, ha.symm⟩
  have hk := key ((T.children d).symm ⟨u, k'⟩)
  rw [Equiv.apply_symm_apply] at hk
  exact hk p h

theorem region_two_subset (T : LevelTree) (w : Vertex T 2) : region T 2 w ⊆ region T 1 (T.children 1 w).1 := by
  have h := region_child_subset T 1 (T.children 1 w).1 (T.children 1 w).2
  have hw : (T.children 1).symm ⟨(T.children 1 w).1, (T.children 1 w).2⟩ = w := by
    rw [Sigma.eta, Equiv.symm_apply_apply]
  rwa [hw] at h

end design

section design2

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree (nodeBlock nodeEmbedding region RootHandle)

variable (T : LevelTree) (w : Vertex T 2)

/-- The corrected seam maps of the edge at `w`. -/
abbrev eamW (a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w)) : FiniteKinkPlumbing.Space (T.sign 1 (T.children 1 w).1) :=
  CoreFramedTubeBridge.explicitAttachMap (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w) (T.children 1 w).2 a

abbrev cmW (a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w)) : FiniteKinkPlumbing.Space (T.sign 2 w) :=
  FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a

theorem seam_nodeBlock (a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w)) :
    nodeBlock T 1 (T.children 1 w).1 (eamW T w a) = nodeBlock T 2 w (cmW T w a) :=
  (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 1 w _ _).mpr ⟨a, rfl, rfl⟩

/-- **Openness across the corrected seam in the design.** -/
theorem isOpen_seam_design (A : Set (FiniteKinkPlumbing.Space (T.sign 1 (T.children 1 w).1)))
    (B : Set (FiniteKinkPlumbing.Space (T.sign 2 w))) (hA : IsOpen A) (hB : IsOpen B)
    (hAb : ∀ x ∈ A, x ∉ FiniteKinkBoundary.boundarySet _ ∨ ∃ a, x = eamW T w a ∧ cmW T w a ∈ B)
    (hBb : ∀ y ∈ B, y ∉ FiniteKinkBoundary.boundarySet _ ∨ ∃ a, y = cmW T w a ∧ eamW T w a ∈ A) :
    IsOpen (nodeBlock T 1 (T.children 1 w).1 '' A ∪ nodeBlock T 2 w '' B) := by
  -- A-points are never v's outer marks
  have hAout : ∀ x ∈ A, ∀ b, x ≠ FiniteCorrectedOuterMark.correctedMark (T.sign 1 (T.children 1 w).1) b := by
    intro x hx b hxb
    rcases hAb x hx with hn | ⟨a, rfl, -⟩
    · exact hn (hxb ▸ TorusNeighborhood.correctedMark_mem_boundary _ b)
    · exact explicitAttachMap_ne_correctedMark (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w)
        (T.children 1 w).2 a b hxb
  -- B-points are never on w's own tubes
  have hBtube : ∀ y ∈ B, ∀ (k3 : Fin (T.kinkCount 2 w)) (count : Fin (T.kinkCount 2 w) → ℕ) a,
      y ≠ CoreFramedTubeBridge.explicitAttachMap (T.sign 2 w) count k3 a := by
    intro y hy k3 count a hya
    rcases hBb y hy with hn | ⟨b, rfl, -⟩
    · exact hn (hya ▸ CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ a)
    · exact explicitAttachMap_ne_correctedMark (T.sign 2 w) count k3 a b hya.symm
  let C : Set (RootHandle T) :=
    range (nodeBlock T 0 (T.children 0 (T.children 1 w).1).1) ∪
      (⋃ k1 : Fin (T.kinkCount 0 (T.children 0 (T.children 1 w).1).1), ⋃ (_ : (T.children 0).symm ⟨(T.children 0 (T.children 1 w).1).1, k1⟩ ≠ (T.children 1 w).1), region T 1 ((T.children 0).symm ⟨(T.children 0 (T.children 1 w).1).1, k1⟩)) ∪
      nodeBlock T 1 (T.children 1 w).1 '' Aᶜ ∪
      (⋃ k2 : Fin (T.kinkCount 1 (T.children 1 w).1), ⋃ (_ : (T.children 1).symm ⟨(T.children 1 w).1, k2⟩ ≠ w), region T 2 ((T.children 1).symm ⟨(T.children 1 w).1, k2⟩)) ∪
      nodeBlock T 2 w '' Bᶜ ∪
      ⋃ k3 : Fin (T.kinkCount 2 w), region T 3 ((T.children 2).symm ⟨w, k3⟩)
  have hC : IsClosed C := by
    refine ((((IsClosed.union ?_ ?_).union ?_).union ?_).union ?_).union ?_
    · exact (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 0 (T.children 0 (T.children 1 w).1).1).isClosed_range
    · exact isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => TorusNeighborhood.isClosed_region T 1 _
    · exact (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 1 (T.children 1 w).1).isClosedMap _ hA.isClosed_compl
    · exact isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => TorusNeighborhood.isClosed_region T 2 _
    · exact (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 2 w).isClosedMap _ hB.isClosed_compl
    · exact isClosed_iUnion_of_finite fun _ => TorusNeighborhood.isClosed_region T 3 _
  have himgv : ∀ X ∈ nodeBlock T 1 (T.children 1 w).1 '' A ∪ nodeBlock T 2 w '' B, X ∈ region T 1 (T.children 1 w).1 := by
    rintro X (⟨a, -, rfl⟩ | ⟨b, -, rfl⟩)
    · exact nodeBlock_mem_region T 1 (T.children 1 w).1 a
    · exact region_two_subset T w (nodeBlock_mem_region T 2 w b)
  have hcompl : (nodeBlock T 1 (T.children 1 w).1 '' A ∪ nodeBlock T 2 w '' B)ᶜ = C := by
    ext x
    constructor
    · intro hx
      have hxr : x ∈ region T 0 (T.children 0 (T.children 1 w).1).1 := by rw [TorusNeighborhood.region_root_univ]; trivial
      rw [CassonDesignRealization.ArbitraryTree.region_layer_cover] at hxr
      rcases hxr with hroot | hreg
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hroot))))
      obtain ⟨k1, hk1⟩ := mem_iUnion.mp hreg
      by_cases hv1 : (T.children 0).symm ⟨(T.children 0 (T.children 1 w).1).1, k1⟩ = (T.children 1 w).1
      swap
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k1, mem_iUnion.mpr ⟨hv1, hk1⟩⟩)))))
      rw [hv1, CassonDesignRealization.ArbitraryTree.region_layer_cover] at hk1
      rcases hk1 with ⟨p, rfl⟩ | hreg2
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨p, fun hp => hx (Or.inl ⟨p, hp, rfl⟩), rfl⟩)))
      obtain ⟨k2, hk2⟩ := mem_iUnion.mp hreg2
      by_cases hw2 : (T.children 1).symm ⟨(T.children 1 w).1, k2⟩ = w
      swap
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k2, mem_iUnion.mpr ⟨hw2, hk2⟩⟩)))
      rw [hw2, CassonDesignRealization.ArbitraryTree.region_layer_cover] at hk2
      rcases hk2 with ⟨p, rfl⟩ | hreg3
      · exact Or.inl (Or.inr ⟨p, fun hp => hx (Or.inr ⟨p, hp, rfl⟩), rfl⟩)
      · exact Or.inr hreg3
    · intro hxC hxI
      have hxv := himgv x hxI
      rcases hxC with ((((hroot | hreg) | hAc) | hreg2) | hBc) | hreg3
      · -- the root block
        obtain ⟨q, rfl⟩ := hroot
        rcases hxI with ⟨a, ha, he⟩ | ⟨b, hb, he⟩
        · obtain ⟨a', -, ha'⟩ := (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff
            T 0 (T.children 1 w).1 q a).mp he.symm
          exact hAout a ha a' ha'
        · obtain ⟨a', ha'⟩ := (CassonDesignRealization.ArbitraryTree.node_overlap T 0 (T.children 1 w).1 q).mp hxv
          have hs : nodeBlock T 0 (T.children 0 (T.children 1 w).1).1 q =
              nodeBlock T 1 (T.children 1 w).1
                (FiniteCorrectedOuterMark.correctedMark (T.sign 1 (T.children 1 w).1) a') :=
            (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 0 (T.children 1 w).1 q
              (FiniteCorrectedOuterMark.correctedMark (T.sign 1 (T.children 1 w).1) a')).mpr ⟨a', ha'.symm, rfl⟩
          rw [hs] at he
          obtain ⟨a'', h1, h2⟩ := (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff
            T 1 w (FiniteCorrectedOuterMark.correctedMark (T.sign 1 (T.children 1 w).1) a') b).mp he.symm
          rcases hBb b hb with hn | ⟨a3, hb3, hA3⟩
          · exact hn (h2 ▸ TorusNeighborhood.correctedMark_mem_boundary _ a'')
          · have : a3 = a'' := (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _).injective (hb3.symm.trans h2)
            subst this
            exact hAout _ hA3 a' h1.symm
      · -- other depth-1 regions
        obtain ⟨k1, hk1⟩ := mem_iUnion.mp hreg
        obtain ⟨hne, hk1⟩ := mem_iUnion.mp hk1
        exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T 1 hne) hk1 hxv
      · -- the complement of A in block (T.children 1 w).1
        obtain ⟨p, hp, rfl⟩ := hAc
        rcases hxI with ⟨a, ha, he⟩ | ⟨b, hb, he⟩
        · exact hp ((CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 1 (T.children 1 w).1).injective he ▸ ha)
        · obtain ⟨a', h1, h2⟩ := (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff
            T 1 w p b).mp he.symm
          rcases hBb b hb with hn | ⟨a3, hb3, hA3⟩
          · exact hn (h2 ▸ TorusNeighborhood.correctedMark_mem_boundary _ a')
          · have : a3 = a' := (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _).injective (hb3.symm.trans h2)
            subst this
            exact hp (h1 ▸ hA3)
      · -- other children of (T.children 1 w).1
        obtain ⟨k2, hk2⟩ := mem_iUnion.mp hreg2
        obtain ⟨hne, hk2⟩ := mem_iUnion.mp hk2
        have hxw : x ∈ region T 2 w := by
          rcases hxI with ⟨a, ha, rfl⟩ | ⟨b, -, rfl⟩
          · rcases hAb a ha with hn | ⟨a', rfl, -⟩
            · obtain ⟨count, a', ha'⟩ := mem_child_region T 1 (T.children 1 w).1 k2 a hk2
              apply absurd _ hn
              rw [ha']
              exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary (T.sign 1 (T.children 1 w).1) count k2 a'
            · rw [seam_nodeBlock]; exact nodeBlock_mem_region T 2 w _
          · exact nodeBlock_mem_region T 2 w b
        exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T 2 hne) hk2 hxw
      · -- the complement of B in block w
        obtain ⟨y, hy, rfl⟩ := hBc
        rcases hxI with ⟨a, ha, he⟩ | ⟨b, hb, he⟩
        · obtain ⟨a', h1, h2⟩ := (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff
            T 1 w a y).mp he
          rcases hAb a ha with hn | ⟨a3, ha3, hB3⟩
          · apply hn
            rw [h1]
            exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary (T.sign 1 (T.children 1 w).1)
              (fun _ => T.kinkCount 2 w) (T.children 1 w).2 a'
          · have : a3 = a' := (CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap (T.sign 1 (T.children 1 w).1)
              (fun _ => T.kinkCount 2 w) (T.children 1 w).2).injective (ha3.symm.trans h1)
            subst this
            exact hy (h2 ▸ hB3)
        · exact hy ((CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 2 w).injective he ▸ hb)
      · -- the children of w
        obtain ⟨k3, hk3⟩ := mem_iUnion.mp hreg3
        rcases hxI with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
        · have hw' : nodeBlock T 1 (T.children 1 w).1 a ∈ region T 2 w := region_child_subset T 2 w k3 hk3
          obtain ⟨a', ha'⟩ := (CassonDesignRealization.ArbitraryTree.node_overlap T 1 w a).mp hw'
          rw [← ha', seam_nodeBlock] at hk3
          obtain ⟨count, a'', h⟩ := mem_child_region T 2 w k3 _ hk3
          exact explicitAttachMap_ne_correctedMark (T.sign 2 w) count k3 a'' a' h.symm
        · obtain ⟨count, a'', h⟩ := mem_child_region T 2 w k3 b hk3
          exact hBtube b hb k3 count a'' h
  rw [← isClosed_compl_iff, hcompl]
  exact hC

end design2

section union

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree (nodeBlock nodeEmbedding region RootHandle)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)

theorem blockIn_eq_iff (T : LevelTree) {d d' : ℕ} (u : Vertex T d) (u' : Vertex T d')
    (p : FiniteKinkPlumbing.Space (T.sign d u)) (p' : FiniteKinkPlumbing.Space (T.sign d' u')) :
    blockIn T d u p = blockIn T d' u' p' ↔ nodeBlock T d u p = nodeBlock T d' u' p' := by
  let h := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T
  constructor
  · intro he
    have := congrArg (fun x => ((h x : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Complement T) :
      RootHandle T)) he
    rw [CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block,
      CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block] at this
    exact this
  · intro he
    apply h.injective
    apply Subtype.ext
    rw [CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block,
      CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block]
    exact he

/-- **Openness across the corrected seam in the original quotient.** -/
theorem isOpen_seam_blockUnion (T : LevelTree) (w : Vertex T 2)
    (A : Set (FiniteKinkPlumbing.Space (T.sign 1 (T.children 1 w).1)))
    (B : Set (FiniteKinkPlumbing.Space (T.sign 2 w))) (hA : IsOpen A) (hB : IsOpen B)
    (hAb : ∀ x ∈ A, x ∉ FiniteKinkBoundary.boundarySet _ ∨ ∃ a, x = eamW T w a ∧ cmW T w a ∈ B)
    (hBb : ∀ y ∈ B, y ∉ FiniteKinkBoundary.boundarySet _ ∨ ∃ a, y = cmW T w a ∧ eamW T w a ∈ A) :
    IsOpen (blockIn T 1 (T.children 1 w).1 '' A ∪ blockIn T 2 w '' B) := by
  let h := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T
  have he : blockIn T 1 (T.children 1 w).1 '' A ∪ blockIn T 2 w '' B =
      h ⁻¹' ((Subtype.val : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Complement T → RootHandle T) ⁻¹'
        (nodeBlock T 1 (T.children 1 w).1 '' A ∪ nodeBlock T 2 w '' B)) := by
    ext y
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact Or.inl ⟨p, hp, (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block T 1 _ p).symm⟩
      · exact Or.inr ⟨p, hp, (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block T 2 w p).symm⟩
    · rintro (⟨p, hp, hyp⟩ | ⟨p, hp, hyp⟩)
      · refine Or.inl ⟨p, hp, h.injective (Subtype.ext ?_)⟩
        rw [CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block]; exact hyp
      · refine Or.inr ⟨p, hp, h.injective (Subtype.ext ?_)⟩
        rw [CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block]; exact hyp
  rw [he]
  exact (continuous_subtype_val.isOpen_preimage _ (isOpen_seam_design T w A B hA hB hAb hBb)).preimage h.continuous

/-- A core point is never a generator-tube point. -/
theorem core_ne_tube {n : ℕ} (sign : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n)
    (a : FiniteKinkPorts.OuterTorus (count k)) {z : FiniteKinkPlumbing.Space sign}
    (hz : z ∈ FiniteKinkRetraction.coreSet sign) :
    z ≠ CoreFramedTubeBridge.explicitAttachMap sign count k a := by
  intro hza
  have hb := CoreFramedTubeBridge.explicitAttachMap_mem_boundary sign count k a
  rw [← hza] at hb
  rcases hz with ⟨o, ho0, rfl⟩ | ⟨⟨j, p⟩, hp, rfl⟩
  · have ho0' : (o.2 : Plane) = 0 := ho0
    have hb' := (FiniteKinkBoundary.outsideInclusion_mem_iff sign o).mp hb
    rw [FiniteKinkBoundary.outsideBoundary_iff] at hb'
    rcases hb' with hR | hN
    · let b : FiniteKinkPorts.OuterTorus n := (⟨(o.1 : Plane), mem_sphere_zero_iff_norm.mpr hR⟩,
        ⟨0, mem_closedBall_self (by norm_num [normalRadius])⟩)
      apply explicitAttachMap_ne_correctedMark sign count k a b
      rw [← hza]
      change FiniteKinkPlumbing.outsideInclusion sign o =
        FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign b))
      congr 1
      have htw := FiniteCorrectedOuterMark.markingTwist_center sign ⟨(o.1 : Plane), mem_sphere_zero_iff_norm.mpr hR⟩
      change o = FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign
        (⟨(o.1 : Plane), mem_sphere_zero_iff_norm.mpr hR⟩, GlobalPlumbingCore.normalZero))
      rw [htw]
      exact Prod.ext (Subtype.ext rfl) (Subtype.ext (by rw [ho0']; rfl))
    · rw [ho0', norm_zero] at hN
      norm_num [normalRadius] at hN
  · have hp' : (KinkyPlumbing.closedRealization (sign j) (by norm_num : normalRadius ≤ portRadius) p).1 = 0 ∨
        (KinkyPlumbing.closedRealization (sign j) (by norm_num : normalRadius ≤ portRadius) p).2 = 0 := hp
    change FiniteKinkPlumbing.localInclusion sign j p ∈ _ at hb
    rw [FiniteKinkBoundary.localInclusion_mem_iff] at hb
    have := (FiniteKinkBoundary.localBoundary_iff sign ⟨j, p⟩).mp hb
    have hnR : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
    rcases hp' with h0 | h0
    · have := this.1; rw [h0, norm_zero] at this; linarith
    · have := this.2; rw [h0, norm_zero] at this; linarith

end union

end Poincare4D.ThreeStageSmoothAtlas
