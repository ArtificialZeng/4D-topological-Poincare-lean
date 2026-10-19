import Poincare4D.FiniteStarLoopTriviality
import Poincare4D.SpanHeightCover
import Poincare4D.SpanMiddleCoordinates

/-! The actual height cover transfers actual parent and child loop-map
triviality to its actual open regions through their proved joint homotopies.
The finite Sigma child family is not assumed path connected. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.AdjunctionGroupGeneration
open Set Topology ContinuousMap
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
universe u
variable {A B P Y : Type u} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace P] [TopologicalSpace Y]

 theorem killsPi1_parentRegion (i : C(A,B)) (f : C(A,P)) (F : C(Span i f,Y))
    (hP : KillsPi1 (F.comp (lower i f))) :
    KillsPi1 (F.comp (subsetInclusion (SpanOpenCover.parentRegion i f))) := by
  exact killsPi1_of_homotopy ((Homotopy.refl F).comp (SpanOpenCover.parentAmbientHomotopy i f))
    (hP.precomp (SpanOpenCover.parentRetraction i f))

 theorem killsPi1_childRegion (i : C(A,B)) (f : C(A,P)) (F : C(Span i f,Y))
    (hB : KillsPi1 (F.comp (SpanOpenCover.childInclusion i f))) :
    KillsPi1 (F.comp (subsetInclusion (SpanOpenCover.childRegion i f))) := by
  exact killsPi1_of_homotopy ((Homotopy.refl F).comp (SpanOpenCover.childAmbientHomotopy i f))
    (hB.precomp (SpanOpenCover.childRetraction i f))

private theorem pathConnected_of_equiv {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    [PathConnectedSpace Z] (e : X ≃ₕ Z) : PathConnectedSpace X where
  nonempty := ⟨e.invFun (Classical.choice (PathConnectedSpace.nonempty (X := Z)))⟩
  joined x y := ⟨(e.left_inv.some.evalAt x).symm.trans
    (((PathConnectedSpace.somePath (e x) (e y)).map e.invFun.continuous).trans
      (e.left_inv.some.evalAt y))⟩

/-- The genuine two-region Span conclusion. The overlap-PC hypothesis is
explicit here; the actual middle coordinates supply it from PC of A. -/
 theorem killsPi1_span_of_overlap (i : C(A,B)) (f : C(A,P))
    [PathConnectedSpace B] [PathConnectedSpace P]
    [PathConnectedSpace (SpanOpenCover.parentRegion i f ∩ SpanOpenCover.childRegion i f : Set (Span i f))]
    (F : C(Span i f,Y)) (hP : KillsPi1 (F.comp (lower i f)))
    (hB : KillsPi1 (F.comp (SpanOpenCover.childInclusion i f))) : KillsPi1 F := by
  let : PathConnectedSpace (SpanOpenCover.parentRegion i f) :=
    pathConnected_of_equiv (SpanOpenCover.parentEquiv i f)
  let : PathConnectedSpace (SpanOpenCover.childRegion i f) :=
    pathConnected_of_equiv (SpanOpenCover.childEquiv i f)
  exact killsPi1_of_open_cover _ _ (SpanOpenCover.isOpen_parentRegion i f)
    (SpanOpenCover.isOpen_childRegion i f) (SpanOpenCover.regions_cover i f) F
    (killsPi1_parentRegion i f F hP) (killsPi1_childRegion i f F hB)


/-- Actual binary collared-attachment Span generation, with the overlap
connectivity derived from its real middle cylinder coordinates. -/
theorem killsPi1_span (i : C(A,B)) (f : C(A,P))
    [PathConnectedSpace A] [PathConnectedSpace B] [PathConnectedSpace P]
    (F : C(Span i f,Y)) (hP : KillsPi1 (F.comp (lower i f)))
    (hB : KillsPi1 (F.comp (SpanOpenCover.childInclusion i f))) : KillsPi1 F := by
  let : PathConnectedSpace (SpanOpenCover.parentRegion i f ∩ SpanOpenCover.childRegion i f : Set (Span i f)) :=
    SpanMiddleCoordinates.pathConnected_intersection i f
  exact killsPi1_span_of_overlap i f F hP hB

 theorem killsPi1_of_precomp_homeomorph {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    (e : X ≃ₜ Z) (F : C(Z,Y)) (h : KillsPi1 (F.comp (e : C(X,Z)))) : KillsPi1 F := by
  have hh := h.precomp (e.symm : C(Z,X))
  have he : (F.comp (e : C(X,Z))).comp (e.symm : C(Z,X)) = F := by
    ext z
    exact congrArg F (e.apply_symm_apply z)
  rwa [he] at hh

end Poincare4D.AdjunctionGroupGeneration
