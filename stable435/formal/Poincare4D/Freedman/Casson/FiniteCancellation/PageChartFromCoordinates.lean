import Poincare4D.Freedman.Casson.FiniteCancellation.ActualUncutBoundary

/-! Immediate consumers: the concrete outer-boundary half-plane chart and
outside/local page charts. This only packages invariance of domain for
actual injective maps from open E3 coordinate sets; all such maps and their
whole-disk equations must be constructed by the consumers. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Poincare4D.Round7PageChartFromCoordinates
open Set Metric Topology
open scoped Manifold
open DifferentialGeometry.Topology
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev S3 := sphere (0:StandardKirbyReference.E4) 1

variable {U : Set E3}

theorem openEmbedding (hU : IsOpen U) (f : C(U,S3)) (hf : Function.Injective f) : IsOpenEmbedding f := by
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨f.continuous,hf,?_⟩
  intro V hV
  let W : Set E3 := Subtype.val '' V
  have hW : IsOpen W := hU.isOpenEmbedding_subtypeVal.isOpenMap V hV
  let inc : W→U := fun y=>⟨y.val,by obtain ⟨x,_,hx⟩ := y.property; exact hx ▸ x.property⟩
  have hi : Continuous inc := continuous_subtype_val.subtype_mk _
  let g : W→S3 := f ∘ inc
  have hgc : Continuous g := f.continuous.comp hi
  have hgi : Function.Injective g := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : U=>z.val) (hf h))
  have hg := isOpen_range_of_isOpen_of_continuous_injective (𝓡 3) hW g hgc hgi
  have he : f '' V=range g := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x.val,⟨x,hx,rfl⟩⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨x,hx,hxy⟩ := y.property
      exact ⟨x,hx,congrArg f (Subtype.ext hxy)⟩
  rwa [he]

def ambientChart (hU : IsOpen U) (f : C(U,S3)) (hf : Function.Injective f) [Nonempty U] :
    OpenPartialHomeomorph S3 E3 :=
  ((openEmbedding hU f hf).toOpenPartialHomeomorph f).symm.trans
    (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)

theorem ambientChart_source (hU : IsOpen U) (f : C(U,S3)) (hf : Function.Injective f) [Nonempty U] :
    (ambientChart hU f hf).source=range f := by simp [ambientChart]

theorem ambientChart_apply (hU : IsOpen U) (f : C(U,S3)) (hf : Function.Injective f) [Nonempty U] (y : U) :
    ambientChart hU f hf (f y)=y.val := by
  change (((openEmbedding hU f hf).toOpenPartialHomeomorph f).symm (f y)).val=y.val
  exact congrArg Subtype.val ((openEmbedding hU f hf).toOpenPartialHomeomorph_left_inv f)

end Poincare4D.Round7PageChartFromCoordinates
