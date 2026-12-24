import Submission.P4D.Port436
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section

/-! Joint inversion on the actual images of a compact family of embeddings.
The parameter space need not be compact. This supplies the inverse used in
the Edwards--Kirby cylinder conjugation; it does not supply the cylinder
gluing, periodicity or neighbourhood deformation theorem. -/

noncomputable section
set_option autoImplicit false

namespace CompactEmbeddingFamily
open Set Topology
open scoped ContinuousMap

variable {P K Y : Type*} [TopologicalSpace P] [TopologicalSpace K]
  [TopologicalSpace Y] [T2Space P] [T2Space Y] [CompactSpace K]

/-- A jointly continuous compact-source family of injective maps has a
closedly embedded total graph over the same parameter. -/
theorem isClosedEmbedding_total (f : C(P × K, Y))
    (hf : ∀ p, Function.Injective (fun x => f (p, x))) :
    IsClosedEmbedding (fun z : P × K => (z.1, f z)) := by
  have hc : Continuous (fun z : P × K => (z.1, f z)) :=
    continuous_fst.prodMk f.continuous
  have hp : IsProperMap (fun z : P × K => (z.1, f z)) :=
    isProperMap_of_comp_of_t2 hc continuous_fst isProperMap_fst_of_compactSpace
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap hc ?_ hp.isClosedMap
  rintro ⟨p, x⟩ ⟨q, y⟩ he
  have hpq : p = q := congrArg Prod.fst he
  subst q
  exact Prod.ext rfl (hf p (congrArg Prod.snd he))

/-- The image consists of the actual pairs `(parameter, image point)`. -/
abbrev Image (f : C(P × K, Y)) :=
  range (fun z : P × K => (z.1, f z))

/-- Inversion is jointly continuous in the original parameter and image
point, on its actual image domain. No chosen extension outside the image is used. -/
def inverse (f : C(P × K, Y))
    (hf : ∀ p, Function.Injective (fun x => f (p, x))) : C(Image f, K) :=
  ⟨fun z => ((isClosedEmbedding_total f hf).isEmbedding.toHomeomorph.symm z).2,
    continuous_snd.comp
      (isClosedEmbedding_total f hf).isEmbedding.toHomeomorph.symm.continuous⟩

@[simp] theorem inverse_apply (f : C(P × K, Y))
    (hf : ∀ p, Function.Injective (fun x => f (p, x))) (p : P) (x : K) :
    inverse f hf ⟨(p, f (p, x)), ⟨(p, x), rfl⟩⟩ = x := by
  exact congrArg Prod.snd
    ((isClosedEmbedding_total f hf).isEmbedding.toHomeomorph_symm_apply (p, x))

theorem apply_inverse (f : C(P × K, Y))
    (hf : ∀ p, Function.Injective (fun x => f (p, x))) (z : Image f) :
    f (z.val.1, inverse f hf z) = z.val.2 := by
  obtain ⟨⟨p, x⟩, h⟩ := z.property
  have hz : z = ⟨(p, f (p, x)), ⟨(p, x), rfl⟩⟩ := Subtype.ext h.symm
  rw [hz, inverse_apply]

end CompactEmbeddingFamily
