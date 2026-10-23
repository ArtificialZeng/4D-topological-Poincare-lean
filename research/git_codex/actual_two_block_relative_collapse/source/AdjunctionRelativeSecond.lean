import AdjunctionRelativeFirst

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTwoBlockRelativeCollapse.Generic
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homotopy
open DifferentialGeometry.Topology.Manifold.Attachment

universe u v w
variable {A : Type u} {B : Type v} {X : Type w}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
variable [CompactSpace A] [T2Space B] [T2Space X]
variable (i : C(A,B)) (f : C(A,X)) (hi : Injective i) (hf : Injective f)
variable (K : Set B) (hK : IsClosed K) (P : Set X)

include hi hf hK in
/-- The second phase is on the actual first-stage image. Its overlap condition
is only on the child core's original seam, not the whole attaching torus. -/
theorem exists_second_phase
    (D : StrongDeformationRetract P) (hattach : ∀ a, i a ∈ K → f a ∈ P) :
    ∃ F : C(I × firstCore i f K,Q i f),
      (∀ q, F (0,q) = q.val) ∧
      (∀ (s : I) (b : K),
        F (s,⟨cell i f b.val,Or.inl ⟨b.val,b.property,rfl⟩⟩) = cell i f b.val) ∧
      (∀ (s : I) (x : X),
        F (s,⟨lower i f x,Or.inr (mem_iUnion.mpr ⟨(),x,rfl⟩)⟩) =
          lower i f (D.homotopy (s,x))) ∧
      (∀ q, F (1,q) ∈ finalCore i f K P) ∧
      ∀ (s : I) (q : firstCore i f K), q.val ∈ finalCore i f K P → F (s,q) = q.val := by
  have hc : IsClosedEmbedding (cell i f) :=
    isClosedEmbedding_adjunctionCell i f hi hf i.continuous f.continuous
  have hl : IsClosedEmbedding (lower i f) :=
    isClosedEmbedding_adjunctionLower i f hi hf i.continuous f.continuous
  let e : X ≃ₜ range (lower i f) := hl.isEmbedding.toHomeomorph
  have he (x : X) : (e x).val = lower i f x := rfl
  have hei (y : range (lower i f)) : lower i f (e.symm y) = y.val := by
    exact congrArg Subtype.val (e.apply_symm_apply y)
  let H : C(I × (cell i f '' K),Q i f) :=
    ⟨fun p => p.2.val,continuous_subtype_val.comp continuous_snd⟩
  let G : C(I × range (lower i f),Q i f) :=
    ⟨fun p => lower i f (D.homotopy (p.1,e.symm p.2)),
      (lower i f).continuous.comp (D.homotopy.continuous.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩
  have hg0 (y : range (lower i f)) : G (0,y) = y.val := by
    change lower i f (D.homotopy (0,e.symm y)) = y.val
    rw [D.homotopy.apply_zero]
    exact hei y
  have hcompat (s : I) (q : Q i f) (hqc : q ∈ cell i f '' K)
      (hql : q ∈ range (lower i f)) : G (s,⟨q,hql⟩) = H (s,⟨q,hqc⟩) := by
    obtain ⟨b,hb,rfl⟩ := hqc
    have heq : adjunctionCell i f b = adjunctionLower f (e.symm ⟨cell i f b,hql⟩) :=
      (hei ⟨cell i f b,hql⟩).symm
    obtain ⟨a,ha,hfa⟩ := (adjunction_cell_eq_lower_iff i f hf b _).mp heq
    have hP : e.symm ⟨cell i f b,hql⟩ ∈ P := hfa ▸ hattach a (ha.symm ▸ hb)
    change lower i f (D.homotopy (s,e.symm ⟨cell i f b,hql⟩)) = cell i f b
    rw [D.homotopy_fixed_on s hP]
    exact hei ⟨cell i f b,hql⟩
  obtain ⟨F,hF0,hFc,hFl⟩ := exists_continuous_homotopy_gluing
    (cell i f '' K) (fun _ : Unit => range (lower i f))
    (hc.isClosedMap K hK) (fun _ => hl.isClosed_range)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim)
    (ContinuousMap.id (Q i f)) H (fun _ => rfl) (fun _ => G)
    (fun _ y => hg0 y) (fun _ => hcompat)
  have hparent (s : I) (x : X) :
      F (s,⟨lower i f x,Or.inr (mem_iUnion.mpr ⟨(),x,rfl⟩)⟩) =
        lower i f (D.homotopy (s,x)) := by
    rw [hFl () s ⟨lower i f x,mem_range_self x⟩]
    change lower i f (D.homotopy (s,e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have hchild (s : I) (b : K) :
      F (s,⟨cell i f b.val,Or.inl ⟨b.val,b.property,rfl⟩⟩) = cell i f b.val :=
    hFc s ⟨cell i f b.val,⟨b.val,b.property,rfl⟩⟩
  refine ⟨F,hF0,hchild,hparent,?_,?_⟩
  · intro q
    rcases q.property with ⟨b,hb,hbq⟩ | hq
    · have hqeq : q = ⟨cell i f b,Or.inl ⟨b,hb,rfl⟩⟩ := Subtype.ext hbq.symm
      have hv := (congrArg (fun z => F (1,z)) hqeq).trans (hchild 1 ⟨b,hb⟩)
      exact hv.symm ▸ Or.inl ⟨b,hb,rfl⟩
    · obtain ⟨_,x,hx⟩ := mem_iUnion.mp hq
      have hqeq : q = ⟨lower i f x,Or.inr (mem_iUnion.mpr ⟨(),x,rfl⟩)⟩ := Subtype.ext hx.symm
      have hv := (congrArg (fun z => F (1,z)) hqeq).trans (hparent 1 x)
      rw [D.homotopy.apply_one] at hv
      exact hv.symm ▸ Or.inr ⟨(D.retraction x).val,(D.retraction x).property,rfl⟩
  · intro s q hq
    rcases hq with ⟨b,hb,hbq⟩ | ⟨x,hx,hxq⟩
    · have hqeq : q = ⟨cell i f b,Or.inl ⟨b,hb,rfl⟩⟩ := Subtype.ext hbq.symm
      exact ((congrArg (fun z => F (s,z)) hqeq).trans (hchild s ⟨b,hb⟩)).trans hbq
    · have hqeq : q = ⟨lower i f x,Or.inr (mem_iUnion.mpr ⟨(),x,rfl⟩)⟩ := Subtype.ext hxq.symm
      have hv := (congrArg (fun z => F (s,z)) hqeq).trans (hparent s x)
      rw [D.homotopy_fixed_on s hx] at hv
      exact hv.trans hxq

end Poincare4D.ActualTwoBlockRelativeCollapse.Generic
