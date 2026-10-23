import StageMappingCylinderGeometry

/-! Exact geometric obligation for the remaining all-height construction.
The assembly theorem below does NOT assert existence of these data. In
particular positive-time injectivity and covering cannot be replaced by SDR. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageMappingCylinder
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageConnectingSpine

structure StageRayData (T : LevelTree) (N : ℕ) where
  projection : C(PositiveBoundary T N,Spine T N)
  ray : C(PositiveBoundary T N × I,Stage T N)
  zero : ∀ a, ray (a,0) = (projection a).val
  one : ∀ a, ray (a,1) = a.val
  positive_injective : InjOn ray {p | p.2 ≠ 0}
  positive_away : ∀ a t, t ≠ 0 → ray (a,t) ∉ connectingSpine T N
  positive_cover : ∀ x : Stage T N, x ∉ connectingSpine T N →
    ∃ a t, t ≠ 0 ∧ ray (a,t) = x
  corner_eq : positiveBoundary T N ∩ negativeFace T N =
    stageRootMark T N '' FiniteCorrectedOuterMark.torusBoundary (T.kinkCount 0 (rootVertex T))
  projection_edge : MapsTo projection (edge T N) (coreEdge T N)
  negative_range : ray '' (edge T N ×ˢ (univ : Set I)) ∪ coreBoundary T N = negativeFace T N

namespace StageRayData
variable {T : LevelTree} {N : ℕ} (D : StageRayData T N)

def realization : C(MappingCylinder D.projection,Stage T N) :=
  mappingCylinderDesc D.projection D.ray ⟨Subtype.val,continuous_subtype_val⟩ D.zero

@[simp] theorem realization_product (p : PositiveBoundary T N × I) :
    D.realization (mappingCylinderProduct D.projection p) = D.ray p := rfl

@[simp] theorem realization_core (c : Spine T N) :
    D.realization (mappingCylinderOriginal D.projection c) = c.val := rfl

theorem time_zero_of_core (a : PositiveBoundary T N) (t : I) (c : Spine T N)
    (h : D.ray (a,t) = c.val) : t = 0 := by
  by_contra ht
  exact D.positive_away a t ht (h.symm ▸ c.property)

theorem injective_realization : Injective D.realization := by
  intro x y h
  obtain ⟨x,rfl⟩ := Quot.exists_rep x
  obtain ⟨y,rfl⟩ := Quot.exists_rep y
  rcases x with x | x <;> rcases y with y | y
  · change D.ray x = D.ray y at h
    rcases x with ⟨a,s⟩
    rcases y with ⟨b,t⟩
    by_cases hs : s = 0
    · subst s
      have ht : t = 0 := D.time_zero_of_core b t (D.projection a) (h.symm.trans (D.zero a))
      subst t
      change mappingCylinderProduct D.projection (a,0) = mappingCylinderProduct D.projection (b,0)
      rw [mappingCylinder_seam,mappingCylinder_seam]
      exact congrArg (mappingCylinderOriginal D.projection)
        (Subtype.ext ((D.zero a).symm.trans (h.trans (D.zero b))))
    · have ht : t ≠ 0 := by
        intro ht
        subst t
        exact hs (D.time_zero_of_core a s (D.projection b) (h.trans (D.zero b)))
      exact congrArg (mappingCylinderProduct D.projection) (D.positive_injective hs ht h)
  · change D.ray x = y.val at h
    have ht := D.time_zero_of_core x.1 x.2 y h
    apply (mappingCylinder_product_eq_original_iff D.projection x y).mpr
    refine ⟨ht,Subtype.ext ?_⟩
    have hx : x = (x.1,0) := Prod.ext rfl ht
    rw [hx,D.zero] at h
    exact h
  · change x.val = D.ray y at h
    have ht := D.time_zero_of_core y.1 y.2 x h.symm
    symm
    apply (mappingCylinder_product_eq_original_iff D.projection y x).mpr
    refine ⟨ht,Subtype.ext ?_⟩
    have hy : y = (y.1,0) := Prod.ext rfl ht
    rw [hy,D.zero] at h
    exact h.symm
  · change x.val = y.val at h
    exact congrArg (mappingCylinderOriginal D.projection) (Subtype.ext h)

theorem surjective_realization : Surjective D.realization := by
  intro x
  by_cases hx : x ∈ connectingSpine T N
  · exact ⟨mappingCylinderOriginal D.projection ⟨x,hx⟩,rfl⟩
  · obtain ⟨a,t,_,h⟩ := D.positive_cover x hx
    exact ⟨mappingCylinderProduct D.projection (a,t),h⟩

instance compactCylinder : CompactSpace (MappingCylinder D.projection) :=
  (isQuotientMap_adjunctionMk (fun a : PositiveBoundary T N => (a,(0:I)))
    D.projection).surjective.compactSpace (continuous_adjunctionMk _ _)

def homeomorph : MappingCylinder D.projection ≃ₜ Stage T N :=
  (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨D.realization.continuous,D.realization.continuous.isClosedMap,
      D.injective_realization,D.surjective_realization⟩).homeomorph

theorem realization_negative :
    D.realization '' negativeCylinder T N D.projection = negativeFace T N := by
  rw [← D.negative_range]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases hz with ⟨p,hp,rfl⟩ | ⟨c,hc,rfl⟩
    · exact Or.inl ⟨p,hp,rfl⟩
    · exact Or.inr hc
  · rintro (⟨p,hp,rfl⟩ | hx)
    · exact ⟨mappingCylinderProduct D.projection p,Or.inl ⟨p,hp,rfl⟩,rfl⟩
    · let c : Spine T N := ⟨x,coreBoundary_subset_spine T N hx⟩
      exact ⟨mappingCylinderOriginal D.projection c,Or.inr ⟨c,hx,rfl⟩,rfl⟩

/-- Exact assembly, conditional on the explicitly listed ORIGINAL ray geometry. -/
def presentation : StageMappingCylinderPresentation T N where
  projection := D.projection
  realization := D.homeomorph
  on_core := fun _ => rfl
  on_positive_boundary := D.one
  corner_eq := D.corner_eq
  projection_edge := D.projection_edge
  relative_negative_face := D.realization_negative

end StageRayData

/-- The remaining producer is visible. This theorem does NOT supply it. -/
theorem finiteStageMappingCylinder_of_rays
    (h : ∀ (T : LevelTree) (N : ℕ), Nonempty (StageRayData T N)) :
    finiteStageMappingCylinderTarget := by
  intro T N
  obtain ⟨D⟩ := h T N
  exact ⟨D.presentation⟩

end Poincare4D.ActualFiniteStageMappingCylinder
