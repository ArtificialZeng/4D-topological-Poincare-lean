import CompactCollapseQuotientContract

noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped Manifold ContDiff

namespace DS070CompactCollapseQuotient

open Poincare4D.BingShrinking.Whitehead
open Poincare4D.BingShrinking.Whitehead.PrototypeLimitQuotientContract
open Poincare4D.BingShrinking.Whitehead.CompactCollapseQuotientContract

universe u

/-- Checkpoint 1: the original metric collapse of a nonempty compact set is
proper and a quotient map, with no proper/compact assumption on the ambient
metric space.  The closedness is Claude's existing `isClosedMap_collapseMap`. -/
theorem compact_collapse_checkpoint : CompactCollapseCheckpoint.{u} := by
  intro X _ K hK hne
  have hcont : Continuous (collapseMap K) := continuous_collapseMap K
  have hclosed : IsClosedMap (collapseMap K) := isClosedMap_collapseMap hK hne
  have hsurj : Function.Surjective (collapseMap K) := surjective_collapseMap K
  constructor
  · rw [isProperMap_iff_isClosedMap_and_compact_fibers]
    refine ⟨hcont, hclosed, ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    -- the fibre over `collapseMap K x` lies in `{x} ∪ K`
    have hsub : collapseMap K ⁻¹' {collapseMap K x} ⊆ {x} ∪ K := by
      intro z hz
      rw [mem_preimage, mem_singleton_iff] at hz
      rcases (collapseMap_eq_iff K hK.isClosed hne z x).mp hz with h | ⟨hzK, -⟩
      · exact Or.inl h
      · exact Or.inr hzK
    exact (isCompact_singleton.union hK).of_isClosed_subset
      (isClosed_singleton.preimage hcont) hsub
  · exact IsClosedMap.isQuotientMap hclosed hcont hsurj

/-- Checkpoint 2: the literal actual levelwise Whitehead collapse is proper and a
quotient map, transported through the coordinate permutation and the product of
the spatial collapse with the identity on the radial coordinate. -/
theorem actual_level_collapse_checkpoint : ActualLevelCollapseCheckpoint := by
  classical
  -- the coordinate permutation `Ambient ≃ (Real.Angle × ℂ) × ℝ`
  let φ : Ambient ≃ₜ (Real.Angle × ℂ) × ℝ :=
    (Homeomorph.prodCongr (Homeomorph.refl Real.Angle) (Homeomorph.prodComm ℝ ℂ)).trans
      (Homeomorph.prodAssoc Real.Angle ℂ ℝ).symm
  -- the original map is exactly the composed one
  have hmap : PrototypeLimitQuotientContract.levelCollapse
      = (Prod.map (collapseMap whSpatial) id) ∘ φ := by
    funext x
    rfl
  obtain ⟨hproper, -⟩ := compact_collapse_checkpoint (X := Real.Angle × ℂ) whSpatial
    PrototypeLimitQuotientContract.isCompact_whSpatial
    PrototypeLimitQuotientContract.whSpatial_nonempty
  have hproper_level : IsProperMap PrototypeLimitQuotientContract.levelCollapse := by
    rw [hmap]
    exact (hproper.prodMap isProperMap_id).comp φ.isProperMap
  have hsurj_level : Function.Surjective PrototypeLimitQuotientContract.levelCollapse := by
    rintro ⟨y, r⟩
    obtain ⟨x', hx'⟩ := surjective_collapseMap (K := whSpatial) y
    refine ⟨φ.symm (x', r), ?_⟩
    rw [hmap]
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
    show (collapseMap whSpatial x', r) = (y, r)
    rw [hx']
  exact ⟨hproper_level,
    IsClosedMap.isQuotientMap hproper_level.isClosedMap
      PrototypeLimitQuotientContract.continuous_levelCollapse hsurj_level⟩

end DS070CompactCollapseQuotient

#print axioms DS070CompactCollapseQuotient.compact_collapse_checkpoint
#print axioms DS070CompactCollapseQuotient.actual_level_collapse_checkpoint
