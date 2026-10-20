import SmoothLocalInjectivity

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.TransverseSphereIntersections

/-- The ACTUAL parameter meeting set is compact. This proof even avoids
assuming ambient Hausdorffness: the closed embedding supplies a genuine
inverse on its image and the other compact source parameterizes all meetings. -/
theorem compact_parameter_meetings
    {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    [CompactSpace A] [CompactSpace B]
    (e : A→X) (he : IsClosedEmbedding e) (f : B→X) (hf : Continuous f) :
    IsCompact {q : A×B | e q.1=f q.2} := by
  let S : Set B := {v | f v∈range e}
  have hS : IsCompact S := (he.isClosed_range.preimage hf).isCompact
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let u : S→A := fun v=>v.property.choose
  have hu (v : S) : e (u v)=f v.val := v.property.choose_spec
  have hcu : Continuous u := by
    apply he.isEmbedding.continuous_iff.mpr
    have heq : e ∘ u=f ∘ (Subtype.val : S→B) := funext hu
    rw [heq]
    exact hf.comp continuous_subtype_val
  let Q : S→A×B := fun v=>(u v,v.val)
  have hQ : Continuous Q := hcu.prodMk continuous_subtype_val
  have hrange : range Q={q : A×B | e q.1=f q.2} := by
    ext q
    constructor
    · rintro ⟨v,rfl⟩
      exact hu v
    · intro hq
      let v : S := ⟨q.2,⟨q.1,hq⟩⟩
      refine ⟨v,Prod.ext ?_ rfl⟩
      exact he.injective ((hu v).trans hq.symm)
  rw [←hrange]
  exact isCompact_range hQ

/-- Final compactness step; actual isolatedness must be supplied by the
proved transverse derivative/IFT argument, not by a terminal hypothesis. -/
theorem finite_compact_of_local_unique
    {A : Type*} [TopologicalSpace A] (S : Set A) (hS : IsCompact S)
    (hlocal : ∀x∈S, ∃V : Set A,V∈𝓝 x ∧ ∀y∈V,y∈S→y=x) : S.Finite := by
  apply hS.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨V,hV,hunique⟩ := hlocal x hx
  obtain ⟨U,hUV,hU,hxU⟩ := mem_nhds_iff.mp hV
  refine ⟨U,hU,?_⟩
  ext y
  constructor
  · rintro ⟨hyU,hyS⟩
    exact mem_singleton_iff.mpr (hunique y (hUV hyU) hyS)
  · rintro rfl
    exact ⟨hxU,hx⟩

end Poincare4D.TransverseSphereIntersections
