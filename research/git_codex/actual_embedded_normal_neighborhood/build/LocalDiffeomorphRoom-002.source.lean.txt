import NativeLocalInverse
import CompactInjectionRoom

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEmbeddedNormalNeighborhood
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion

theorem open_embedding_of_local_homeomorph_on {E Y : Type*}
    [TopologicalSpace E] [TopologicalSpace Y] (f : E → Y) (U : Set E)
    (hU : IsOpen U) (hl : IsLocalHomeomorphOn f U) (hi : InjOn f U) :
    IsOpenEmbedding (fun x : U => f x.val) := by
  have hv : IsLocalHomeomorph (Subtype.val : U → E) := hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hc : IsLocalHomeomorphOn (f ∘ (Subtype.val : U → E)) univ :=
    hl.comp hv.isLocalHomeomorphOn (fun x _ => x.property)
  exact (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hc).isOpenEmbedding_of_injective
    (injOn_iff_injective.mp hi)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem isOpen_local_diffeomorph_room (H : ℂ × ℂ → X) :
    IsOpen {p | IsLocalDiffeomorphAt (IPlane.prod IPlane) JFour ∞ H p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨C,hpC,hEq⟩ := hp
  exact mem_of_superset (C.open_source.mem_nhds hpC) (fun q hq => ⟨C,hq,hEq⟩)

theorem local_diffeomorph_injection_room (H : ℂ × ℂ → X) (p : ℂ × ℂ)
    (hp : IsLocalDiffeomorphAt (IPlane.prod IPlane) JFour ∞ H p) :
    ∃ U : Set (ℂ × ℂ), U ∈ 𝓝 p ∧ InjOn H U := by
  obtain ⟨C,hpC,hEq⟩ := hp
  refine ⟨C.source,C.open_source.mem_nhds hpC,?_⟩
  intro x hx y hy hxy
  apply C.toOpenPartialHomeomorph.injOn hx hy
  change C x = C y
  rw [← hEq hx,← hEq hy]
  exact hxy

/-- A concrete inverse on the full open image, derived from the established
open embedding; no inverse is supplied as an input. -/
def imageHomeomorph {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    (f : E → Y) (h : IsOpenEmbedding f) : E ≃ₜ range f := h.isEmbedding.toHomeomorph

theorem imageHomeomorph_apply {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    (f : E → Y) (h : IsOpenEmbedding f) (x : E) : (imageHomeomorph f h x).val = f x := rfl

end Poincare4D.ActualEmbeddedNormalNeighborhood
