import Poincare4D.SpanLoopTriviality
import Poincare4D.IndexedSpanOverlaps

/-! Actual finite indexed Span loop-map generation. The actual parent open
region and pairwise disjoint child stars supply the finite van Kampen cover.
The whole Sigma of children is never assumed path connected. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.AdjunctionGroupGeneration
open Set Topology ContinuousMap
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
universe u
variable {ι P Y : Type u} {A B : ι → Type u}
  [∀k,TopologicalSpace (A k)] [∀k,TopologicalSpace (B k)]
  [TopologicalSpace P] [TopologicalSpace Y]

/-- Restrict the actual whole-child-region loop-map triviality to a child
star. This uses the actual proved star containment, not a new retraction. -/
theorem killsPi1_indexedStar (i : ∀k,C(A k,B k)) (f : C((Σk,A k),P))
    (F : C(Span (SpanOpenCover.Indexed.familyMap i) f,Y))
    (hB : KillsPi1 (F.comp (SpanOpenCover.childInclusion (SpanOpenCover.Indexed.familyMap i) f)))
    (k : ι) : KillsPi1 (F.comp (subsetInclusion (SpanOpenCover.Indexed.starRegion i f k))) := by
  let j : C(SpanOpenCover.Indexed.starRegion i f k,
      SpanOpenCover.childRegion (SpanOpenCover.Indexed.familyMap i) f) :=
    ⟨fun x=>⟨x.val,SpanOpenCover.Indexed.starRegion_subset_childRegion i f k x.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  exact (killsPi1_childRegion (SpanOpenCover.Indexed.familyMap i) f F hB).precomp j

/-- A finite family of actual child attachments introduces no additional
loop-map generators beyond the parent and the individual children. -/
theorem killsPi1_indexedSpan [Finite ι] [PathConnectedSpace P]
    [∀k,PathConnectedSpace (A k)] [∀k,PathConnectedSpace (B k)]
    (i : ∀k,C(A k,B k)) (f : C((Σk,A k),P))
    (F : C(Span (SpanOpenCover.Indexed.familyMap i) f,Y))
    (hP : KillsPi1 (F.comp (lower (SpanOpenCover.Indexed.familyMap i) f)))
    (hB : ∀k,KillsPi1 (F.comp ((SpanOpenCover.childInclusion (SpanOpenCover.Indexed.familyMap i) f).comp
      (ContinuousMap.sigmaMk k)))) : KillsPi1 F := by
  have hWhole : KillsPi1 (F.comp (SpanOpenCover.childInclusion (SpanOpenCover.Indexed.familyMap i) f)) := by
    apply killsPi1_of_sigma
    exact hB
  let : PathConnectedSpace (SpanOpenCover.parentRegion (SpanOpenCover.Indexed.familyMap i) f) :=
    SpanOpenCover.Indexed.pathConnected_parentRegion i f
  let : ∀k,PathConnectedSpace (SpanOpenCover.Indexed.starRegion i f k) :=
    fun k=>SpanOpenCover.Indexed.pathConnected_starRegion i f k
  let : ∀k,PathConnectedSpace ↥(SpanOpenCover.parentRegion (SpanOpenCover.Indexed.familyMap i) f ∩
      SpanOpenCover.Indexed.starRegion i f k) :=
    fun k=>SpanOpenCover.Indexed.pathConnected_overlap i f k
  exact killsPi1_of_finite_star _ _
    (SpanOpenCover.isOpen_parentRegion (SpanOpenCover.Indexed.familyMap i) f)
    (SpanOpenCover.Indexed.isOpen_starRegion i f)
    (SpanOpenCover.Indexed.stars_cover i f)
    (SpanOpenCover.Indexed.pairwise_disjoint_starRegion i f) F
    (killsPi1_parentRegion (SpanOpenCover.Indexed.familyMap i) f F hP)
    (killsPi1_indexedStar i f F hWhole)

end Poincare4D.AdjunctionGroupGeneration
