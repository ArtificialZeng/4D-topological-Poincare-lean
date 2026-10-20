import CollarPairGluing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology

namespace Poincare4D.CollarPairAmbientGluing

variable {W : Type*} [TopologicalSpace W] {A C B : Set W}
variable (D : ClosedCollarPair A C B)

/-- The first side of every actual image is precisely an image under the first
half collar. This also handles the shared zero section without changing base. -/
theorem left_preimage_glued_image (V : Set (B × SignedTime)) :
    (Subtype.val : A → W) ⁻¹' (gluedCollar D '' V) =
      D.left '' (negativeInclusion ⁻¹' V) := by
  ext x
  constructor
  · rintro ⟨q, hq, hqx⟩
    have hqA : gluedCollar D q ∈ A := hqx.symm ▸ x.property
    have ht := (gluedCollar_mem_left_iff D q).mp hqA
    refine ⟨negativeCoordinates q, ?_, ?_⟩
    · change negativeInclusion (negativeCoordinates q) ∈ V
      rw [negativeInclusion_negativeCoordinates q ht]
      exact hq
    · apply Subtype.ext
      change leftMap D (negativeCoordinates q) = (x : W)
      rw [← gluedCollar_nonpos D q ht]
      exact hqx
  · rintro ⟨q, hq, hqx⟩
    refine ⟨negativeInclusion q, hq, ?_⟩
    rw [gluedCollar_negativeInclusion D q]
    exact congrArg Subtype.val hqx

/-- The positive half gives the corresponding exact second-side formula. -/
theorem right_preimage_glued_image (V : Set (B × SignedTime)) :
    (Subtype.val : C → W) ⁻¹' (gluedCollar D '' V) =
      D.right '' (positiveInclusion ⁻¹' V) := by
  ext x
  constructor
  · rintro ⟨q, hq, hqx⟩
    have hqC : gluedCollar D q ∈ C := hqx.symm ▸ x.property
    have ht := (gluedCollar_mem_right_iff D q).mp hqC
    refine ⟨positiveCoordinates q, ?_, ?_⟩
    · change positiveInclusion (positiveCoordinates q) ∈ V
      rw [positiveInclusion_positiveCoordinates q ht]
      exact hq
    · apply Subtype.ext
      change rightMap D (positiveCoordinates q) = (x : W)
      rw [← gluedCollar_nonneg D q ht]
      exact hqx
  · rintro ⟨q, hq, hqx⟩
    refine ⟨positiveInclusion q, hq, ?_⟩
    rw [gluedCollar_positiveInclusion D q]
    exact congrArg Subtype.val hqx

/-- Ambient openness is obtained from the closed cover and the actual relative
open embeddings; no ambient union-openness premise occurs. -/
theorem isOpenMap_gluedCollar : IsOpenMap (gluedCollar D) := by
  intro V hV
  apply isOpen_of_closed_cover D.left_closed D.right_closed D.cover
  · rw [left_preimage_glued_image D V]
    exact D.left_openEmbedding.isOpenMap _ (hV.preimage negativeInclusion.continuous)
  · rw [right_preimage_glued_image D V]
    exact D.right_openEmbedding.isOpenMap _ (hV.preimage positiveInclusion.continuous)

/-- The intersection laws force any cross-side equality onto the common zero
section. Same-side injectivity then preserves the original parameter `b`. -/
theorem gluedCollar_injective : Injective (gluedCollar D) := by
  intro x y hxy
  by_cases hx : (x.2 : ℝ) ≤ 0
  · have hy : (y.2 : ℝ) ≤ 0 := (gluedCollar_mem_left_iff D y).mp
      (hxy ▸ (gluedCollar_mem_left_iff D x).mpr hx)
    have hleft : D.left (negativeCoordinates x) = D.left (negativeCoordinates y) := by
      apply Subtype.ext
      change leftMap D (negativeCoordinates x) = leftMap D (negativeCoordinates y)
      rw [← gluedCollar_nonpos D x hx, ← gluedCollar_nonpos D y hy]
      exact hxy
    have hcoords := D.left_openEmbedding.injective hleft
    have hfull := congrArg (negativeInclusion : B × HalfTime → B × SignedTime) hcoords
    simpa only [negativeInclusion_negativeCoordinates x hx,
      negativeInclusion_negativeCoordinates y hy] using hfull
  · have hx' : 0 ≤ (x.2 : ℝ) := (lt_of_not_ge hx).le
    have hy : 0 ≤ (y.2 : ℝ) := (gluedCollar_mem_right_iff D y).mp
      (hxy ▸ (gluedCollar_mem_right_iff D x).mpr hx')
    have hright : D.right (positiveCoordinates x) = D.right (positiveCoordinates y) := by
      apply Subtype.ext
      change rightMap D (positiveCoordinates x) = rightMap D (positiveCoordinates y)
      rw [← gluedCollar_nonneg D x hx', ← gluedCollar_nonneg D y hy]
      exact hxy
    have hcoords := D.right_openEmbedding.injective hright
    have hfull := congrArg (positiveInclusion : B × HalfTime → B × SignedTime) hcoords
    simpa only [positiveInclusion_positiveCoordinates x hx',
      positiveInclusion_positiveCoordinates y hy] using hfull

/-- Genuine signed ambient collar obtained by gluing the two given half collars. -/
theorem isOpenEmbedding_gluedCollar : IsOpenEmbedding (gluedCollar D) :=
  .of_continuous_injective_isOpenMap (gluedCollar D).continuous
    (gluedCollar_injective D) (isOpenMap_gluedCollar D)

/-- The glued ambient range is exactly the union of the original two ranges. -/
theorem range_gluedCollar : range (gluedCollar D) = range (leftMap D) ∪ range (rightMap D) := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    by_cases ht : (q.2 : ℝ) ≤ 0
    · exact Or.inl ⟨negativeCoordinates q, (gluedCollar_nonpos D q ht).symm⟩
    · exact Or.inr ⟨positiveCoordinates q, (gluedCollar_nonneg D q (lt_of_not_ge ht).le).symm⟩
  · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · exact ⟨negativeInclusion q, gluedCollar_negativeInclusion D q⟩
    · exact ⟨positiveInclusion q, gluedCollar_positiveInclusion D q⟩

/-- The actual common boundary occurs exactly at signed time zero. -/
theorem gluedCollar_boundary_iff (q : B × SignedTime) :
    gluedCollar D q ∈ B ↔ (q.2 : ℝ) = 0 := by
  constructor
  · intro hq
    have hAC := D.intersection.symm.subset hq
    exact le_antisymm ((gluedCollar_mem_left_iff D q).mp hAC.1)
      ((gluedCollar_mem_right_iff D q).mp hAC.2)
  · intro ht
    exact D.intersection.subset ⟨(gluedCollar_mem_left_iff D q).mpr ht.le,
      (gluedCollar_mem_right_iff D q).mpr ht.ge⟩

/-- Any one common controlled ambient set is inherited by the entire collar. -/
theorem range_gluedCollar_subset (O : Set W)
    (hAO : ∀ q, (D.left q : W) ∈ O) (hCO : ∀ q, (D.right q : W) ∈ O) :
    range (gluedCollar D) ⊆ O := by
  rw [range_gluedCollar]
  rintro x (⟨q, rfl⟩ | ⟨q, rfl⟩)
  · exact hAO q
  · exact hCO q

/-- An arbitrary marker preserved by both given collars is preserved by the
same signed gluing. It can be instantiated for bottom and top simultaneously. -/
theorem gluedCollar_marker (E : Set W)
    (hAE : ∀ q, (D.left q : W) ∈ E ↔ (q.1 : W) ∈ E)
    (hCE : ∀ q, (D.right q : W) ∈ E ↔ (q.1 : W) ∈ E)
    (q : B × SignedTime) : gluedCollar D q ∈ E ↔ (q.1 : W) ∈ E := by
  by_cases ht : (q.2 : ℝ) ≤ 0
  · rw [gluedCollar_nonpos D q ht]
    exact hAE (negativeCoordinates q)
  · rw [gluedCollar_nonneg D q (lt_of_not_ge ht).le]
    exact hCE (positiveCoordinates q)

end Poincare4D.CollarPairAmbientGluing
