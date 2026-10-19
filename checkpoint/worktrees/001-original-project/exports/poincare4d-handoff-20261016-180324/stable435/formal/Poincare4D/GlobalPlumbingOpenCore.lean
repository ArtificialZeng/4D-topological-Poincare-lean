import Poincare4D.GlobalPlumbingInterior
import Poincare4D.PinchedConvexQuotient

/-!
The actual open interior core is the quotient of the actual open radius-three
disk by its two centers. Its quotient topology is proved by restricting the
compact core quotient to an open target set. No compactness of the open disk
is assumed. The actual open interior consequently has its actual marked
connector circle's homotopy type.
-/

noncomputable section

namespace Poincare4D.GlobalPlumbingOpenCore

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingCore GlobalPlumbingCoreCircle GlobalPlumbingInterior

abbrev OpenDisk := ball (0 : Plane) 3

def closedPoint (x : OpenDisk) : SourceDisk :=
  ⟨x, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp x.2).le⟩

theorem continuous_closedPoint : Continuous closedPoint := continuous_subtype_val.subtype_mk _

def coreMap (negative : Bool) : C(OpenDisk, interiorCore negative) :=
  ⟨fun x => ⟨⟨core negative (closedPoint x),
      (core_mem_interior_iff negative (closedPoint x)).mpr (mem_ball_zero_iff.mp x.2)⟩,
      ⟨closedPoint x, rfl⟩⟩,
    (((continuous_core negative).comp continuous_closedPoint).subtype_mk _).subtype_mk _⟩

def coreOpenSet (negative : Bool) : Set (CoreImage negative) :=
  {p | (p : Space negative) ∈ interiorSet negative}

theorem isOpen_coreOpenSet (negative : Bool) : IsOpen (coreOpenSet negative) :=
  (isOpen_interiorSet negative).preimage continuous_subtype_val

def sourceHomeomorph (negative : Bool) :
    OpenDisk ≃ₜ (coreImageMap negative ⁻¹' coreOpenSet negative) where
  toFun x := ⟨closedPoint x,
    (core_mem_interior_iff negative (closedPoint x)).mpr (mem_ball_zero_iff.mp x.2)⟩
  invFun x := ⟨(x.1 : Plane), mem_ball_zero_iff.mpr
    ((core_mem_interior_iff negative x.1).mp x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_closedPoint.subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def targetHomeomorph (negative : Bool) :
    coreOpenSet negative ≃ₜ interiorCore negative where
  toFun x := ⟨⟨(x.1 : Space negative), x.2⟩, x.1.2⟩
  invFun x := ⟨⟨(x.1 : Space negative), x.2⟩, x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Actual quotient topology on the noncompact source follows from an open
restriction of the proved compact Hausdorff core quotient, not compactness. -/
theorem coreMap_isQuotientMap (negative : Bool) : IsQuotientMap (coreMap negative) := by
  have hq : IsQuotientMap (coreImageMap negative) :=
    IsQuotientMap.of_surjective_continuous (pinchData negative).surjective
      (coreImageMap negative).continuous
  have hrestricted := hq.restrictPreimage_isOpen (isOpen_coreOpenSet negative)
  have h := (targetHomeomorph negative).isQuotientMap.comp
    (hrestricted.comp (sourceHomeomorph negative).isQuotientMap)
  exact h

def firstPoint : OpenDisk := ⟨center false, by
  rw [mem_ball_zero_iff, norm_center]
  norm_num⟩

def secondPoint : OpenDisk := ⟨center true, by
  rw [mem_ball_zero_iff, norm_center]
  norm_num⟩

theorem closedPoint_injective : Function.Injective closedPoint := by
  intro x y h
  exact Subtype.ext (congrArg (fun p : SourceDisk => (p : Plane)) h)

def pinchDataOpen (negative : Bool) :
    PinchedConvexCore.Data OpenDisk (interiorCore negative) where
  convex := convex_ball (0 : Plane) 3
  map := coreMap negative
  surjective := (coreMap_isQuotientMap negative).surjective
  first := firstPoint
  second := secondPoint
  first_ne_second := fun h => sourceCenter_ne (congrArg closedPoint h)
  fiber_eq_iff x y := by
    change (⟨⟨core negative (closedPoint x), _⟩, _⟩ : interiorCore negative) =
      ⟨⟨core negative (closedPoint y), _⟩, _⟩ ↔ _
    rw [Subtype.ext_iff, Subtype.ext_iff, core_eq_iff]
    constructor
    · rintro (h | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl (closedPoint_injective h)
      · exact Or.inr (Or.inl ⟨closedPoint_injective hx, closedPoint_injective hy⟩)
      · exact Or.inr (Or.inr ⟨closedPoint_injective hx, closedPoint_injective hy⟩)
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

def markedCircleInCore (negative : Bool) : C(loopCircle, interiorCore negative) :=
  (pinchDataOpen negative).circleLoop

def markedCircle (negative : Bool) : C(loopCircle, InteriorSpace negative) :=
  (((ContinuousMap.id (InteriorSpace negative)).restrict (interiorCore negative)).comp
    (markedCircleInCore negative))

theorem markedCircle_isClosedEmbedding (negative : Bool) :
    IsClosedEmbedding (markedCircle negative) := by
  apply (markedCircle negative).continuous.isClosedEmbedding
  intro x y h
  apply (pinchDataOpen negative).circleLoop_injective
  exact Subtype.ext h

def homotopyEquivCircle (negative : Bool) : InteriorSpace negative ≃ₕ loopCircle :=
  (homotopyEquivInteriorCore negative).trans
    (PinchedConvexQuotient.homotopyEquivCircle (pinchDataOpen negative)
      (coreMap_isQuotientMap negative))

theorem homotopyEquivCircle_symm_apply (negative : Bool) (z : loopCircle) :
    (homotopyEquivCircle negative).symm z = markedCircle negative z := rfl

end Poincare4D.GlobalPlumbingOpenCore
