import Poincare4D.ActualAttachmentAtlas
import Poincare4D.PlumbingBoundaryCompatibleAtlas

/-! The actual physical boundary after deleting the interiors of the two
identified solid-torus markings. The attaching-edge points are retained. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualAttachmentBoundary

open Set Metric Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs

def markInterior : Set OuterTorus := {a | ‖(a.2:Plane)‖<normalRadius}

def removedChild (c : Bool) : Set (Space c) := outerMark c '' markInterior
def removedParent (p : Bool) : Set (Space p) := BoundaryTubeMarking.attachMap p '' markInterior

def keptChild (c : Bool) : Set (Space c) := boundarySet c \ removedChild c
def keptParent (p : Bool) : Set (Space p) := boundarySet p \ removedParent p

def physicalBoundary (p c : Bool) : Set (ActualPlumbingAttachment.Next p c) :=
  ActualPlumbingAttachment.childInclusion p c '' keptChild c ∪
    ActualPlumbingAttachment.parentInclusion p c '' keptParent p

theorem outerMark_mem_boundary (c : Bool) (a : OuterTorus) : outerMark c a ∈ boundarySet c := by
  apply (outsideInclusion_mem_iff c (outerMarkOutside a)).mpr
  change ¬(‖(a.1:Plane)‖<3 ∧ ‖(a.2:Plane)‖<normalRadius)
  rw [mem_sphere_zero_iff_norm.mp a.1.2]
  exact fun h => (lt_irrefl (3:ℝ)) h.1

theorem attachMap_mem_boundary (p : Bool) (a : OuterTorus) :
    BoundaryTubeMarking.attachMap p a ∈ boundarySet p := (BoundaryTubeMarking.boundaryMark p a).2

theorem removedChild_subset_boundary (c : Bool) : removedChild c ⊆ boundarySet c := by
  rintro _ ⟨a,_,rfl⟩
  exact outerMark_mem_boundary c a

theorem removedParent_subset_boundary (p : Bool) : removedParent p ⊆ boundarySet p := by
  rintro _ ⟨a,_,rfl⟩
  exact attachMap_mem_boundary p a

theorem outerMark_mem_removedChild_iff (c : Bool) (a : OuterTorus) :
    outerMark c a ∈ removedChild c ↔ a ∈ markInterior := by
  constructor
  · rintro ⟨b,hb,he⟩
    exact (isClosedEmbedding_outerMark c).injective he ▸ hb
  · intro ha
    exact ⟨a,ha,rfl⟩

theorem attachMap_mem_removedParent_iff (p : Bool) (a : OuterTorus) :
    BoundaryTubeMarking.attachMap p a ∈ removedParent p ↔ a ∈ markInterior := by
  constructor
  · rintro ⟨b,hb,he⟩
    exact (BoundaryTubeMarking.isClosedEmbedding_attachMap p).injective he ▸ hb
  · intro ha
    exact ⟨a,ha,rfl⟩

theorem outerMark_mem_keptChild_iff (c : Bool) (a : OuterTorus) :
    outerMark c a ∈ keptChild c ↔ ‖(a.2:Plane)‖=normalRadius := by
  simp only [keptChild,mem_sdiff,outerMark_mem_boundary,true_and,outerMark_mem_removedChild_iff]
  change ¬ ‖(a.2:Plane)‖<normalRadius ↔ ‖(a.2:Plane)‖=normalRadius
  constructor
  · intro h
    exact le_antisymm (mem_closedBall_zero_iff.mp a.2.2) (le_of_not_gt h)
  · intro h
    rw [h]
    exact lt_irrefl _

theorem attachMap_mem_keptParent_iff (p : Bool) (a : OuterTorus) :
    BoundaryTubeMarking.attachMap p a ∈ keptParent p ↔ ‖(a.2:Plane)‖=normalRadius := by
  simp only [keptParent,mem_sdiff,attachMap_mem_boundary,true_and,attachMap_mem_removedParent_iff]
  change ¬ ‖(a.2:Plane)‖<normalRadius ↔ ‖(a.2:Plane)‖=normalRadius
  constructor
  · intro h
    exact le_antisymm (mem_closedBall_zero_iff.mp a.2.2) (le_of_not_gt h)
  · intro h
    rw [h]
    exact lt_irrefl _

end Poincare4D.ActualAttachmentBoundary
