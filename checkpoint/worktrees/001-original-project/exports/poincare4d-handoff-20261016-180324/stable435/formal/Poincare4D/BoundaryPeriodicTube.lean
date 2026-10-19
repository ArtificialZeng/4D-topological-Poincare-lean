import Poincare4D.BoundaryPeriodicInteriorInjectivity
import Poincare4D.BoundaryPeriodicSeamInjectivity
import Poincare4D.BoundaryPeriodicDiskRestriction
import Poincare4D.BoundaryPeriodicGenerator

/-! Actual uniform closed-disk tube about the constructed boundary generator.
All local inverse obligations are discharged using the actual two arc maps
and both actual seam maps before compactness is applied. -/

noncomputable section

namespace Poincare4D.BoundaryPeriodicTube

open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicFamily

theorem center_mem_inverseLocus (negative side : Bool) :
    ((BoundaryPeriodicSeamSource.centerTime side : loopCircle), zeroTransverse) ∈
      CompactCoreTube.inverseLocus (periodicFamily negative) := by
  obtain ⟨W, hW, hp, he⟩ :=
    BoundaryPeriodicSeamInjectivity.exists_open_embedding_seam negative side
  exact ⟨W, hW.mem_nhds hp, he⟩

/-- Every point of the actual core, including both quotient joins, has a
proved local open inverse for the same actual periodic family. -/
theorem core_mem_inverseLocus (negative : Bool) (z : loopCircle) :
    (z, zeroTransverse) ∈ CompactCoreTube.inverseLocus (periodicFamily negative) := by
  obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective z
  by_cases h₀ : (t : ℝ) = 0
  · have hh := center_mem_inverseLocus negative false
    change ((0 : loopCircle), zeroTransverse) ∈ _ at hh
    simpa [h₀] using hh
  by_cases h₁ : (t : ℝ) = 1
  · have hh := center_mem_inverseLocus negative false
    change ((0 : loopCircle), zeroTransverse) ∈ _ at hh
    simpa only [h₁, AddCircle.coe_period] using hh
  by_cases hhalf : (t : ℝ) = 1/2
  · have hh := center_mem_inverseLocus negative true
    change (((1/2 : ℝ) : loopCircle), zeroTransverse) ∈ _ at hh
    simpa only [hhalf] using hh
  have ht₀ : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h₀)
  have ht₁ : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 h₁
  rcases lt_or_gt_of_ne hhalf with hleft | hright
  · obtain ⟨W, hW, hp, he⟩ :=
      BoundaryPeriodicInteriorInjectivity.exists_open_embedding_first negative ⟨ht₀,hleft⟩
    exact ⟨W, hW.mem_nhds hp, he⟩
  · obtain ⟨W, hW, hp, he⟩ :=
      BoundaryPeriodicInteriorInjectivity.exists_open_embedding_second negative ⟨hright,ht₁⟩
    exact ⟨W, hW.mem_nhds hp, he⟩

/-- The actual tube exists without supplying any tubular-neighborhood,
injectivity, local-inverse or generator field. -/
theorem exists_closedDisk_tube (negative : Bool) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ,
      ∃ G : C(loopCircle × closedBall (0 : Plane) δ, BoundarySpace negative),
      IsClosedEmbedding G ∧
      (∀ z, G (z, ⟨0, by simp [hδ.le]⟩) = coreCircle negative z) ∧
      IsOpenEmbedding (fun p : loopCircle × ball (0 : Plane) δ =>
        G (p.1, ⟨p.2, ball_subset_closedBall p.2.2⟩)) :=
  BoundaryPeriodicDiskRestriction.exists_closedDisk_restriction negative
    (core_mem_inverseLocus negative)

def radius (negative : Bool) : ℝ := (exists_closedDisk_tube negative).choose

theorem radius_pos (negative : Bool) : 0 < radius negative :=
  (exists_closedDisk_tube negative).choose_spec.choose

abbrev SolidTorus (negative : Bool) := loopCircle × closedBall (0 : Plane) (radius negative)

def tube (negative : Bool) : C(SolidTorus negative, BoundarySpace negative) :=
  (exists_closedDisk_tube negative).choose_spec.choose_spec.choose

theorem isClosedEmbedding_tube (negative : Bool) : IsClosedEmbedding (tube negative) :=
  (exists_closedDisk_tube negative).choose_spec.choose_spec.choose_spec.1

def center (negative : Bool) : closedBall (0 : Plane) (radius negative) :=
  ⟨0, by simp [(radius_pos negative).le]⟩

theorem tube_center (negative : Bool) (z : loopCircle) :
    tube negative (z, center negative) = coreCircle negative z :=
  (exists_closedDisk_tube negative).choose_spec.choose_spec.choose_spec.2.1 z

def interiorTube (negative : Bool) : loopCircle × ball (0 : Plane) (radius negative) →
    BoundarySpace negative :=
  fun p => tube negative (p.1, ⟨p.2, ball_subset_closedBall p.2.2⟩)

theorem isOpenEmbedding_interiorTube (negative : Bool) :
    IsOpenEmbedding (interiorTube negative) :=
  (exists_closedDisk_tube negative).choose_spec.choose_spec.choose_spec.2.2

theorem isOpen_range_interiorTube (negative : Bool) : IsOpen (range (interiorTube negative)) :=
  (isOpenEmbedding_interiorTube negative).isOpen_range

theorem core_mem_range_interiorTube (negative : Bool) (z : loopCircle) :
    coreCircle negative z ∈ range (interiorTube negative) := by
  refine ⟨(z, ⟨0, by simpa using radius_pos negative⟩), tube_center negative z⟩

def rangeHomeomorph (negative : Bool) : SolidTorus negative ≃ₜ range (tube negative) :=
  (isClosedEmbedding_tube negative).isEmbedding.toHomeomorph

/-- The central marking in the whole actual plumbing has the already
proved generator homotopy equivalence, with the forward map equal to this
new tube's actual central inclusion. -/
theorem central_inclusion_eq_generator (negative : Bool) :
    (fun z : loopCircle => (tube negative (z, center negative) : Space negative)) =
      BoundaryPeriodicGenerator.coreCircleHomotopyEquiv negative := by
  funext z
  rw [tube_center]
  rfl

end Poincare4D.BoundaryPeriodicTube
