/-
DS-002-PROPER-RAY-GEOMETRY
Whole-segment avoidance in a chart-local open convex set of E4.

This is the corrected bounded target of DS-002: in a chart codomain
`U ⊆ E4 = EuclideanSpace ℝ (Fin 4)` that is open and convex, given finitely
many closed affine segments `[u i, v i]` and distinct points `a b ∈ U` outside
all of them, produce a vertex `z ∈ U` such that `a, z, b` are noncollinear,
the whole closed segments `[a,z]` and `[z,b]` avoid every whole forbidden
segment, and `[a,z] ∩ [z,b] = {z}`.

The vertex is chosen in the open set `U` outside the finite union of the
closed proper affine spans `affineSpan {a,b,u i,v i}` and `affineSpan {a,b}`.
Every such span has direction of dimension < 4 and hence empty interior, so a
finite union cannot contain the nonempty open `U`.

The parameterized injective two-piece path is deliberately NOT constructed in
this file; the exact open statement is recorded in `NEXT_TARGET.md` and
`REPORT.md`.
-/
import Submission.P4D.Port436
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set
open scoped Convex

namespace Freedman4D

abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-! ## Proper affine spans have empty interior -/

/-- The direction of the affine span of three points has dimension at most two. -/
theorem finrank_direction_affineSpan_three_le (x y z : E4) :
    Module.finrank ℝ (affineSpan ℝ ({x, y, z} : Set E4)).direction ≤ 2 := by
  rw [direction_affineSpan]
  have hset : ({x, y, z} : Set E4) = Set.range ![x, y, z] := by
    simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, Set.union_empty]
  rw [hset]
  exact finrank_vectorSpan_range_le ℝ ![x, y, z] (by simp)

/-- The direction of the affine span of two points has dimension at most one. -/
theorem finrank_direction_affineSpan_two_le (x y : E4) :
    Module.finrank ℝ (affineSpan ℝ ({x, y} : Set E4)).direction ≤ 1 := by
  rw [direction_affineSpan]
  have hset : ({x, y} : Set E4) = Set.range ![x, y] := by
    simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, Set.union_empty]
  rw [hset]
  exact finrank_vectorSpan_range_le ℝ ![x, y] (by simp)

/-- The direction of the affine span of four points has dimension at most three. -/
theorem finrank_direction_affineSpan_four_le (x₁ x₂ x₃ x₄ : E4) :
    Module.finrank ℝ (affineSpan ℝ ({x₁, x₂, x₃, x₄} : Set E4)).direction ≤ 3 := by
  rw [direction_affineSpan]
  have hset : ({x₁, x₂, x₃, x₄} : Set E4) = Set.range ![x₁, x₂, x₃, x₄] := by
    simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, Set.union_empty]
  rw [hset]
  exact finrank_vectorSpan_range_le ℝ ![x₁, x₂, x₃, x₄] (by simp)

/-- A proper affine subspace of `E4` has empty interior.  The ball argument is
explicit: if a ball around `x` were contained in the affine subspace, then the
ball around `0` would be contained in its direction, so every vector would be
in the direction by scaling; the direction would be `⊤`, of dimension four,
contradicting the dimension bound. -/
theorem affineSubspace_interior_eq_empty_of_finrank_lt_four
    (s : AffineSubspace ℝ E4) (h : Module.finrank ℝ s.direction < 4) :
    interior (s : Set E4) = ∅ := by
  by_contra hne
  have hnon : (interior (s : Set E4)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨x, hx⟩ := hnon
  have hxs : x ∈ (s : Set E4) := interior_subset hx
  rw [mem_interior_iff_mem_nhds] at hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hx
  have htop : s.direction = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    by_cases hv : v = 0
    · subst hv
      exact Submodule.zero_mem _
    · let t : ℝ := ε / (2 * ‖v‖)
      have hnormpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have htpos : 0 < t := div_pos hε (mul_pos two_pos hnormpos)
      have htv_norm : ‖t • v‖ < ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
        have ht : t * ‖v‖ = ε / 2 := by
          simp only [t]
          field_simp [hnormpos.ne']
        rw [ht]
        linarith
      have hxv : x + t • v ∈ (s : Set E4) := by
        apply hball
        rw [Metric.mem_ball]
        simpa [dist_eq_norm] using htv_norm
      have hmem : (x + t • v) -ᵥ x ∈ s.direction := AffineSubspace.vsub_mem_direction hxv hxs
      have hmem' : t • v ∈ s.direction := by simpa using hmem
      have := s.direction.smul_mem t⁻¹ hmem'
      simpa [smul_smul, htpos.ne'] using this
  have h4 : Module.finrank ℝ s.direction = 4 := by
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  omega

/-! ## Avoiding a finite union of interior-empty closed sets -/

/-- In a nonempty open set `U`, one can avoid any finite subfamily of a family
of closed sets with empty interior. -/
theorem exists_mem_open_forall_notMem_finset
    {ι : Type*} {U : Set E4} (hUopen : IsOpen U) (hUne : U.Nonempty)
    (S : ι → Set E4) (hSclosed : ∀ i, IsClosed (S i))
    (hSint : ∀ i, interior (S i) = ∅) (s : Finset ι) :
    ∃ z, z ∈ U ∧ ∀ i ∈ s, z ∉ S i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨hUne.choose, hUne.choose_spec, by simp⟩
  | insert a s ha ih =>
      obtain ⟨z, hzU, hzs⟩ := ih
      let W : Set E4 := U \ ⋃ i ∈ s, S i
      have hWopen : IsOpen W :=
        hUopen.sdiff (isClosed_biUnion_finset fun i _ => hSclosed i)
      have hzW : z ∈ W := by
        refine ⟨hzU, ?_⟩
        intro hz
        simp only [mem_iUnion] at hz
        obtain ⟨i, hi, hzi⟩ := hz
        exact hzs i hi hzi
      have hWnotsub : ¬ W ⊆ S a := by
        intro hsub
        have hWint : W ⊆ interior (S a) := hWopen.subset_interior_iff.mpr hsub
        have hzint : z ∈ interior (S a) := hWint hzW
        rw [hSint a] at hzint
        exact hzint
      obtain ⟨w, hwW, hwa⟩ := Set.not_subset.1 hWnotsub
      refine ⟨w, hwW.1, ?_⟩
      intro i hi
      by_cases hia : i = a
      · subst hia
        exact hwa
      · have his : i ∈ s := by
          simp only [Finset.mem_insert] at hi
          exact hi.resolve_left hia
        have hnot : w ∉ ⋃ j ∈ s, S j := hwW.2
        exact fun hwS => hnot (by
          simp only [mem_iUnion]
          exact ⟨i, his, hwS⟩)

/-! ## A general-position vertex -/

/-- **General-position vertex.**  Given an open set `U` with `a b ∈ U` and
finitely many forbidden segments, there is `z ∈ U` outside `affineSpan {a,b}`
and outside every `affineSpan {a,b,u i,v i}`. -/
theorem exists_generalPosition_point
    {ι : Type*} [Fintype ι]
    {U : Set E4} (hUopen : IsOpen U)
    (u v : ι → E4) {a b : E4} (haU : a ∈ U) (_hbU : b ∈ U) :
    ∃ z, z ∈ U ∧ z ∉ affineSpan ℝ ({a, b} : Set E4) ∧
      ∀ i, z ∉ affineSpan ℝ ({a, b, u i, v i} : Set E4) := by
  classical
  let S : ι ⊕ Unit → Set E4 :=
    Sum.rec (fun i => (affineSpan ℝ ({a, b, u i, v i} : Set E4) : Set E4))
      (fun _ => (affineSpan ℝ ({a, b} : Set E4) : Set E4))
  have hSclosed : ∀ j, IsClosed (S j) := by
    rintro (i | ⟨⟩)
    · exact AffineSubspace.closed_of_finiteDimensional _
    · exact AffineSubspace.closed_of_finiteDimensional _
  have hSint : ∀ j, interior (S j) = ∅ := by
    rintro (i | ⟨⟩)
    · apply affineSubspace_interior_eq_empty_of_finrank_lt_four
      have hle := finrank_direction_affineSpan_four_le a b (u i) (v i)
      omega
    · apply affineSubspace_interior_eq_empty_of_finrank_lt_four
      have hle := finrank_direction_affineSpan_two_le a b
      omega
  obtain ⟨z, hzU, hz⟩ :=
    exists_mem_open_forall_notMem_finset hUopen ⟨a, haU⟩ S hSclosed hSint Finset.univ
  refine ⟨z, hzU, hz (Sum.inr ()) (Finset.mem_univ _), ?_⟩
  intro i
  exact hz (Sum.inl i) (Finset.mem_univ _)

/-! ## Segment inclusion in affine spans -/

/-- A closed affine segment is contained in the affine span of its endpoints. -/
theorem segment_subset_affineSpan_pair (x y : E4) :
    segment ℝ x y ⊆ affineSpan ℝ ({x, y} : Set E4) := by
  rw [segment_eq_image_lineMap]
  rintro p ⟨t, -, rfl⟩
  exact AffineMap.lineMap_mem_affineSpan_pair t x y

/-- **Left segment avoidance.**  If `a` is outside the forbidden segment and
`z` is outside the affine span of `a` together with its endpoints, then the
whole closed segment `[a,z]` avoids the whole forbidden segment. -/
theorem segment_inter_eq_empty_left
    {a z x y : E4} (haz : a ∉ segment ℝ x y)
    (hz : z ∉ affineSpan ℝ ({a, x, y} : Set E4)) :
    segment ℝ a z ∩ segment ℝ x y = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro q ⟨hqaz, hqxy⟩
  have hqa : a ≠ q := by
    intro h
    exact haz (h.symm ▸ hqxy)
  have hqxy' : q ∈ affineSpan ℝ ({x, y} : Set E4) :=
    segment_subset_affineSpan_pair x y hqxy
  have hcol : Collinear ℝ ({a, z, q} : Set E4) := by
    have h := collinear_insert_of_mem_affineSpan_pair
      (p₁ := q) (p₂ := a) (p₃ := z) (segment_subset_affineSpan_pair a z hqaz)
    refine h.subset ?_
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
    tauto
  have hzline : z ∈ affineSpan ℝ ({a, q} : Set E4) :=
    hcol.mem_affineSpan_of_mem_of_ne (p₁ := a) (p₂ := q) (p₃ := z)
      (by simp) (by simp) (by simp) hqa
  apply hz
  have hle : affineSpan ℝ ({a, q} : Set E4) ≤ affineSpan ℝ ({a, x, y} : Set E4) := by
    rw [affineSpan_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact (affineSpan_mono ℝ (by
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
        tauto)) hqxy'
  exact hle hzline

/-- **Right segment avoidance.**  Symmetric form for the segment from `z` to
`b` (the forbidden affine span is written with `b` first). -/
theorem segment_inter_eq_empty_right
    {b z x y : E4} (hbz : b ∉ segment ℝ x y)
    (hz : z ∉ affineSpan ℝ ({b, x, y} : Set E4)) :
    segment ℝ z b ∩ segment ℝ x y = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro q ⟨hqzb, hqxy⟩
  have hqb : b ≠ q := by
    intro h
    exact hbz (h.symm ▸ hqxy)
  have hqxy' : q ∈ affineSpan ℝ ({x, y} : Set E4) :=
    segment_subset_affineSpan_pair x y hqxy
  have hcol : Collinear ℝ ({b, z, q} : Set E4) := by
    have h := collinear_insert_of_mem_affineSpan_pair
      (p₁ := q) (p₂ := z) (p₃ := b)
      (segment_subset_affineSpan_pair z b hqzb)
    refine h.subset ?_
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
    tauto
  have hzline : z ∈ affineSpan ℝ ({b, q} : Set E4) :=
    hcol.mem_affineSpan_of_mem_of_ne (p₁ := b) (p₂ := q) (p₃ := z)
      (by simp) (by simp) (by simp) hqb
  apply hz
  have hle : affineSpan ℝ ({b, q} : Set E4) ≤ affineSpan ℝ ({b, x, y} : Set E4) := by
    rw [affineSpan_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact (affineSpan_mono ℝ (by
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
        tauto)) hqxy'
  exact hle hzline

/-! ## The corrected whole-segment vertex theorem -/

/-- **Whole-segment vertex avoidance.**

Let `U ⊆ E4` be open and convex, `u v : ι → E4` finitely many forbidden
closed affine segments, and `a b ∈ U` distinct points outside every forbidden
segment.  Then there is `z ∈ U` such that:

* `a, z, b` are noncollinear;
* the whole closed segments `[a,z]` and `[z,b]` are contained in `U`;
* the whole closed segments `[a,z]` and `[z,b]` each avoid every whole
  forbidden segment `[u i, v i]`;
* the two closed segments meet exactly in `{z}`.

The proof chooses `z` outside the finite union of the proper affine spans
`affineSpan {a,b,u i,v i}` and `affineSpan {a,b}`; every such span has empty
interior in `E4`. -/
theorem exists_vertex_avoiding_forbidden_segments
    {ι : Type*} [Fintype ι]
    {U : Set E4} (hUopen : IsOpen U) (hUconv : Convex ℝ U)
    (u v : ι → E4) {a b : E4} (haU : a ∈ U) (hbU : b ∈ U) (hab : a ≠ b)
    (ha_forbid : ∀ i, a ∉ segment ℝ (u i) (v i))
    (hb_forbid : ∀ i, b ∉ segment ℝ (u i) (v i)) :
    ∃ z, z ∈ U ∧
      segment ℝ a z ⊆ U ∧
      segment ℝ z b ⊆ U ∧
      z ∉ affineSpan ℝ ({a, b} : Set E4) ∧
      (∀ i, z ∉ affineSpan ℝ ({a, u i, v i} : Set E4)) ∧
      (∀ i, z ∉ affineSpan ℝ ({b, u i, v i} : Set E4)) ∧
      (∀ i, segment ℝ a z ∩ segment ℝ (u i) (v i) = ∅) ∧
      (∀ i, segment ℝ z b ∩ segment ℝ (u i) (v i) = ∅) ∧
      segment ℝ a z ∩ segment ℝ z b = {z} ∧
      ¬ Collinear ℝ ({a, z, b} : Set E4) := by
  obtain ⟨z, hzU, hzAB, hzbig⟩ :=
    exists_generalPosition_point (U := U) hUopen u v haU hbU
  have hsubA : ∀ i, ({a, u i, v i} : Set E4) ⊆ {a, b, u i, v i} := by
    intro i p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
    tauto
  have hsubB : ∀ i, ({b, u i, v i} : Set E4) ⊆ {a, b, u i, v i} := by
    intro i p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
    tauto
  have hzA : ∀ i, z ∉ affineSpan ℝ ({a, u i, v i} : Set E4) := by
    intro i hzi
    exact hzbig i ((affineSpan_mono ℝ (hsubA i)) hzi)
  have hzB : ∀ i, z ∉ affineSpan ℝ ({b, u i, v i} : Set E4) := by
    intro i hzi
    exact hzbig i ((affineSpan_mono ℝ (hsubB i)) hzi)
  have hdisjA : ∀ i, segment ℝ a z ∩ segment ℝ (u i) (v i) = ∅ := by
    intro i
    exact segment_inter_eq_empty_left (ha_forbid i) (hzA i)
  have hdisjB : ∀ i, segment ℝ z b ∩ segment ℝ (u i) (v i) = ∅ := by
    intro i
    exact segment_inter_eq_empty_right (hb_forbid i) (hzB i)
  have hncol : ¬ Collinear ℝ ({a, z, b} : Set E4) := by
    intro hcol
    exact hzAB (hcol.mem_affineSpan_of_mem_of_ne (p₁ := a) (p₂ := b) (p₃ := z)
      (by simp) (by simp) (by simp) hab)
  have hinter : segment ℝ a z ∩ segment ℝ z b = {z} := by
    apply Set.Subset.antisymm
    · rintro q ⟨hqaz, hqzb⟩
      by_contra hqz
      have hqz' : q ≠ z := hqz
      have hcolA : Collinear ℝ ({a, z, q} : Set E4) := by
        have h := collinear_insert_of_mem_affineSpan_pair
          (p₁ := q) (p₂ := a) (p₃ := z) (segment_subset_affineSpan_pair a z hqaz)
        refine h.subset ?_
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
        tauto
      have hcolB : Collinear ℝ ({b, z, q} : Set E4) := by
        have h := collinear_insert_of_mem_affineSpan_pair
          (p₁ := q) (p₂ := z) (p₃ := b) (segment_subset_affineSpan_pair z b hqzb)
        refine h.subset ?_
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
        tauto
      have hlineA : a ∈ affineSpan ℝ ({q, z} : Set E4) :=
        hcolA.mem_affineSpan_of_mem_of_ne (p₁ := q) (p₂ := z) (p₃ := a)
          (by simp) (by simp) (by simp) hqz'
      have hlineB : b ∈ affineSpan ℝ ({q, z} : Set E4) :=
        hcolB.mem_affineSpan_of_mem_of_ne (p₁ := q) (p₂ := z) (p₃ := b)
          (by simp) (by simp) (by simp) hqz'
      have hcolAB : Collinear ℝ ({a, z, b} : Set E4) := by
        have h := collinear_insert_insert_of_mem_affineSpan_pair
          (p₁ := a) (p₂ := b) (p₃ := q) (p₄ := z) hlineA hlineB
        refine h.subset ?_
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
        tauto
      exact hncol hcolAB
    · intro q hq
      rw [Set.mem_singleton_iff] at hq
      rw [hq]
      exact ⟨right_mem_segment ℝ a z, left_mem_segment ℝ z b⟩
  exact ⟨z, hzU, hUconv.segment_subset haU hzU, hUconv.segment_subset hzU hbU,
    hzAB, hzA, hzB, hdisjA, hdisjB, hinter, hncol⟩

end Freedman4D
