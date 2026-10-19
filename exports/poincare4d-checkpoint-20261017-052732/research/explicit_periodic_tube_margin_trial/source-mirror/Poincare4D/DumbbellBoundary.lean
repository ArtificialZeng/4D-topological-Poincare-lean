import Poincare4D.DumbbellBall
import Poincare4D.CocoreBallNeighborhood
import DifferentialGeometry.Topology.FixedPoint.Brouwer

/-! Ambient interior and frontier of the actual joined ball in S3.
Invariance of domain compares its embedding with the already constructed
whole ambient chart of one co-core. No exterior collar is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutDumbbell
open Set Metric Topology
open DifferentialGeometry.Topology
open scoped Manifold

private theorem footBall_mem_interior_iff (negative b : Bool)
    (x : closedBall (0 : CocoreBall.E3) 1) :
    footBall negative b x ∈ interior (range (footBall negative b)) ↔
      (x : CocoreBall.E3) ∈ ball 0 1 := by
  rw [range_footBall]
  change CutParentCocore.sphereCocore negative b (CocoreBall.parameterization x) ∈
    interior (CocoreBallNeighborhood.foot negative b) ↔ _
  rw [← CocoreBallNeighborhood.ambientChart_restrict negative b x]
  change (x : CocoreBall.E3) ∈ CocoreBallNeighborhood.ambientChart negative b ⁻¹'
    interior (CocoreBallNeighborhood.foot negative b) ↔ _
  rw [CocoreBallNeighborhood.preimage_interior_foot]

/-- The interior here is taken in the entire original S3. Both implications
use invariance of domain, so an embedded ball's boundary cannot enter it. -/
theorem sphereBall_mem_interior_iff (negative : Bool)
    (x : closedBall (0 : CocoreBall.E3) 1) :
    sphereBall negative x ∈ interior (range (sphereBall negative)) ↔
      (x : CocoreBall.E3) ∈ ball 0 1 := by
  have hfoot := (isClosedEmbedding_footBall negative false).isEmbedding
  have hball := (isClosedEmbedding_sphereBall negative).isEmbedding
  constructor
  · intro hx
    apply (footBall_mem_interior_iff negative false x).mp
    exact mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint
      (𝓡 3) hball hfoot hx BoundarylessManifold.isInteriorPoint
  · intro hx
    exact mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint
      (𝓡 3) hfoot hball ((footBall_mem_interior_iff negative false x).mpr hx)
      BoundarylessManifold.isInteriorPoint

theorem sphereBall_image_openBall (negative : Bool) :
    sphereBall negative '' {x : closedBall (0 : CocoreBall.E3) 1 |
      (x : CocoreBall.E3) ∈ ball 0 1} = interior (range (sphereBall negative)) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (sphereBall_mem_interior_iff negative x).mpr hx
  · intro hy
    obtain ⟨x,rfl⟩ := interior_subset hy
    exact ⟨x,(sphereBall_mem_interior_iff negative x).mp hy,rfl⟩

/-- A point of the closed ball maps to the ambient frontier precisely when
its original Euclidean parameter is on the unit sphere. -/
theorem sphereBall_mem_frontier_iff (negative : Bool)
    (x : closedBall (0 : CocoreBall.E3) 1) :
    sphereBall negative x ∈ frontier (range (sphereBall negative)) ↔
      (x : CocoreBall.E3) ∈ sphere 0 1 := by
  rw [(isClosedEmbedding_sphereBall negative).isClosed_range.frontier_eq]
  simp only [mem_sdiff,mem_range_self,true_and,sphereBall_mem_interior_iff]
  have hx : dist (x : CocoreBall.E3) 0 ≤ 1 := x.property
  rw [mem_ball,mem_sphere,not_lt]
  exact ⟨fun h => le_antisymm hx h,fun h => h.ge⟩

theorem sphereBall_image_sphere (negative : Bool) :
    sphereBall negative '' {x : closedBall (0 : CocoreBall.E3) 1 |
      (x : CocoreBall.E3) ∈ sphere 0 1} = frontier (range (sphereBall negative)) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (sphereBall_mem_frontier_iff negative x).mpr hx
  · intro hy
    have hr : y ∈ range (sphereBall negative) :=
      (isClosedEmbedding_sphereBall negative).isClosed_range.frontier_subset hy
    obtain ⟨x,rfl⟩ := hr
    exact ⟨x,(sphereBall_mem_frontier_iff negative x).mp hy,rfl⟩

/-- The complete boundary parameterization inherited from the same ball. -/
def sphereBoundary (negative : Bool) :
    C(sphere (0 : CocoreBall.E3) 1,sphere (0 : CutParentBall.E4) 1) where
  toFun x := sphereBall negative ⟨x.val,sphere_subset_closedBall x.property⟩
  continuous_toFun := (sphereBall negative).continuous.comp
    (continuous_subtype_val.subtype_mk _)

theorem isClosedEmbedding_sphereBoundary (negative : Bool) :
    IsClosedEmbedding (sphereBoundary negative) := by
  apply (sphereBoundary negative).continuous.isClosedEmbedding
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : closedBall (0 : CocoreBall.E3) 1 => (z : CocoreBall.E3))
    ((isClosedEmbedding_sphereBall negative).injective h)

theorem range_sphereBoundary (negative : Bool) :
    range (sphereBoundary negative) = frontier (range (sphereBall negative)) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact (sphereBall_mem_frontier_iff negative _).mpr x.property
  · intro hy
    obtain ⟨x,hx,rfl⟩ := (sphereBall_image_sphere negative).symm ▸ hy
    exact ⟨⟨x.val,hx⟩,rfl⟩

/-- This is the actual ambient frontier, with the whole inherited marking.
It does not supply an ambient product neighborhood or local flatness. -/
def boundaryHomeomorph (negative : Bool) :
    sphere (0 : CocoreBall.E3) 1 ≃ₜ frontier (range (sphereBall negative)) :=
  (isClosedEmbedding_sphereBoundary negative).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_sphereBoundary negative))

theorem boundaryHomeomorph_apply (negative : Bool) (x : sphere (0 : CocoreBall.E3) 1) :
    (boundaryHomeomorph negative x : sphere (0 : CutParentBall.E4) 1) =
      sphereBall negative ⟨x.val,sphere_subset_closedBall x.property⟩ := rfl

end Poincare4D.CutDumbbell
