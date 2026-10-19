import Poincare4D.PhysicalBoundaryQuotient

/-! Boundary compatibility is preserved by actual open-coordinate transport. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAttachmentBoundary
open Set Topology
open ActualAttachmentAtlas HalfSpaceBoundaryRestriction

theorem transportChart_apply {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [Nonempty Y] (f : Y→X) (hf : IsOpenEmbedding f)
    (g : Y→Z) (hg : IsOpenEmbedding g) (e : OpenPartialHomeomorph X Model) (y : Y) :
    transportChart f hf g hg e (g y)=e (f y) := by
  rw [transportChart,OpenPartialHomeomorph.lift_openEmbedding_apply,OpenPartialHomeomorph.trans_apply]
  exact congrFun (hf.toOpenPartialHomeomorph_apply f) y ▸ rfl

theorem transportChart_compatible {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [Nonempty Y] (f : Y→X) (hf : IsOpenEmbedding f)
    (g : Y→Z) (hg : IsOpenEmbedding g) (e : OpenPartialHomeomorph X Model) (B : Set Z)
    (h : ∀y, f y∈e.source→((e (f y)).val 0=0 ↔ g y∈B)) :
    Compatible (transportChart f hf g hg e) B := by
  intro z hz
  rw [transportChart,OpenPartialHomeomorph.lift_openEmbedding_source] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  have hfye : f y∈e.source := by
    rw [OpenPartialHomeomorph.trans_source,IsOpenEmbedding.toOpenPartialHomeomorph_source] at hy
    exact hy.2
  rw [transportChart_apply]
  exact h y hfye
end Poincare4D.ActualAttachmentBoundary
