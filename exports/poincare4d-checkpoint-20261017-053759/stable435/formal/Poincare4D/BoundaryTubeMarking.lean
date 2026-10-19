import Poincare4D.SolidTorusCoordinates
import Poincare4D.BoundaryProtectedTube

/-! The child's actual outer solid torus is marked onto the actual protected
generator tube in the parent boundary. The entire map avoids the retained
outer collar. The center is the proved generator, without a generation or
tubular-neighborhood input. No zero-framing comparison is claimed. -/

noncomputable section

namespace Poincare4D.BoundaryTubeMarking

open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs

def boundaryMark (negative : Bool) : OuterTorus → BoundarySpace negative :=
  BoundaryProtectedTube.tube negative ∘
    torusCoordinates (BoundaryProtectedTube.radius negative) (BoundaryProtectedTube.radius_pos negative)

theorem isClosedEmbedding_boundaryMark (negative : Bool) :
    IsClosedEmbedding (boundaryMark negative) :=
  (BoundaryProtectedTube.isClosedEmbedding_tube negative).comp
    (torusCoordinates (BoundaryProtectedTube.radius negative)
      (BoundaryProtectedTube.radius_pos negative)).isClosedEmbedding

def attachMap (negative : Bool) : OuterTorus → Space negative := Subtype.val ∘ boundaryMark negative

theorem isClosedEmbedding_attachMap (negative : Bool) : IsClosedEmbedding (attachMap negative) :=
  (isClosed_boundarySet negative).isClosedEmbedding_subtypeVal.comp
    (isClosedEmbedding_boundaryMark negative)

def attachMapContinuous (negative : Bool) : C(OuterTorus, Space negative) :=
  ⟨attachMap negative, (isClosedEmbedding_attachMap negative).continuous⟩

theorem attachMapContinuous_apply (negative : Bool) (p : OuterTorus) :
    attachMapContinuous negative p = attachMap negative p := rfl

theorem attachMap_core (negative : Bool) (z : sphere (0 : Plane) 3) :
    attachMap negative (z, GlobalPlumbingCore.normalZero) =
      BoundaryPeriodicGenerator.spaceCircle negative (circleCoordinate z) := by
  change (BoundaryProtectedTube.tube negative
    (torusCoordinates (BoundaryProtectedTube.radius negative)
      (BoundaryProtectedTube.radius_pos negative) (z, GlobalPlumbingCore.normalZero)) : Space negative) = _
  rw [torusCoordinates_core]
  change (BoundaryProtectedTube.tube negative
    (circleCoordinate z, BoundaryProtectedTube.center negative) : Space negative) = _
  rw [BoundaryProtectedTube.tube_center]
  rfl

theorem attachMap_avoids_collar (negative : Bool) (p : OuterTorus) :
    attachMap negative p ∉ range (GlobalPlumbingCollar.collar negative) := by
  exact Set.disjoint_left.mp (BoundaryProtectedTube.disjoint_tube_collar negative)
    ⟨torusCoordinates (BoundaryProtectedTube.radius negative)
      (BoundaryProtectedTube.radius_pos negative) p, rfl⟩

theorem disjoint_attachMap_collar (negative : Bool) :
    Disjoint (range (attachMap negative)) (range (GlobalPlumbingCollar.collar negative)) := by
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ h
  exact attachMap_avoids_collar negative p h

theorem attachMap_ne_outerMark (negative : Bool) (p q : OuterTorus) :
    attachMap negative p ≠ outerMark negative q := by
  intro h
  apply attachMap_avoids_collar negative p
  exact ⟨(q, 0), (GlobalPlumbingCollar.collar_zero negative q).trans h.symm⟩

end Poincare4D.BoundaryTubeMarking
