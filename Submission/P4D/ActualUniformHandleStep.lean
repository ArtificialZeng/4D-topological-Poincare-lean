import Submission.P4D.Port436
import Submission.P4D.UniformRawEntry
import Submission.P4D.UniformHandleAddition

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The all-indices original-map consumer. Raw local embeddings are made
inside their actual neighborhoods from the same original h. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyUniformHandle
open Set Topology Function Metric
open scoped ContinuousMap Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  (k : Index) (c : OpenPartialHomeomorph E4 X)
  (hc : closedBall (0 : E4) 5 ⊆ c.source)
  (U : TopologicalSpace.Opens X) (hcU : MapsTo c (closedBall (0 : E4) 5) U) (V : Set X)
  (hattach : ∀v : Target k,attaching k v.val → freeSize k v.val ≤ 5 → c v.val ∈ V)
local instance : LocallyCompactSpace U := U.isOpen.locallyCompactSpace

include hattach in
/-- Every actual index zero through four can be added to the same original
embedding. The raw e, source reparametrization, extension, global deformation
and arbitrary-neighborhood control are all produced. The expanded chart and
its old fixed attaching collar remain explicit original geometric input. -/
theorem exists_actual_uniform_handle_step
    (D : Set U)
    (hD : ∀x,domainHandle k c hc U hcU x ∈ D → x ∈ sourceBoundary k)
    (Q : TopologicalSpace.Opens C(U,X)) (hQ : (originalInclusion U V).val ∈ Q) :
    ∃ (P : TopologicalSpace.Opens (OriginalEmbeddings U V))
      (hi : originalInclusion U V ∈ P) (Ψ : C(P × unitInterval,C(U,X))),
      (∀p,Ψ (p,0) = p.val.val) ∧
      (∀p t,Injective (Ψ (p,t))) ∧
      (∀p t x,x ∉ interior (range (domainHandle k c hc U hcU)) →
        Ψ (p,t) x = p.val.val x) ∧
      (∀p t x,x ∈ sourceBoundary k →
        Ψ (p,t) (domainHandle k c hc U hcU x) = p.val.val (domainHandle k c hc U hcU x)) ∧
      (∀p t x,x ∈ D → Ψ (p,t) x = p.val.val x) ∧
      (∀p x,x ∈ core k → Ψ (p,1) (domainHandle k c hc U hcU x) = physicalHandle k c hc x) ∧
      (∀t,Ψ (⟨originalInclusion U V,hi⟩,t) = (originalInclusion U V).val) ∧
      (∀p t,Ψ (p,t) ∈ Q) := by
  obtain ⟨P₀,hi₀,e,he,heincl⟩ := exists_original_raw_entry k c hc U hcU V hattach
    (actualLocalData k).neighborhood (actualLocalData k).inclusion_mem
  let h : C(P₀ × U,X) :=
    ⟨fun q => q.1.val.val q.2,
      continuous_eval.comp ((continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩
  let μ : Target k → X := fun y => c y.val
  have hlocal (p : P₀) (x : Source k) :
      h (p,domainHandle k c hc U hcU x) = μ ((e p).val.val x) := (he p x).symm
  obtain ⟨R,G,_,_,_,_,_,_,hGinj,hG0,hGout,hGD,hGlocal,hGcentral,hGincl⟩ :=
    exists_uniform_handle_addition k h (fun p => p.val.property.1)
      (domainHandle k c hc U hcU) (isClosedEmbedding_domainHandle k c hc U hcU)
      (domainHandle_frontier k c hc U hcU) μ e hlocal D hD
  let F : C(P₀ × unitInterval,C(U,X)) := G.curry
  let S : TopologicalSpace.Opens P₀ :=
    ⟨{p | MapsTo (F.curry p) univ Q},
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ Q.isOpen).preimage F.curry.continuous⟩
  have hF0 (p : P₀) : F (p,0) = p.val.val := by
    apply ContinuousMap.ext
    exact hG0 p
  have hFident (t : unitInterval) : F (⟨originalInclusion U V,hi₀⟩,t) =
      (originalInclusion U V).val := by
    apply ContinuousMap.ext
    exact (hGincl ⟨originalInclusion U V,hi₀⟩ heincl t).2
  have hS : (⟨originalInclusion U V,hi₀⟩ : P₀) ∈ S := by
    intro t _
    change F (_,t) ∈ Q
    rw [hFident]
    exact hQ
  let P : TopologicalSpace.Opens (OriginalEmbeddings U V) :=
    ⟨Subtype.val '' (S : Set P₀),P₀.isOpenEmbedding'.isOpenMap _ S.isOpen⟩
  have hi : originalInclusion U V ∈ P := ⟨⟨originalInclusion U V,hi₀⟩,hS,rfl⟩
  have hsub : (P : Set (OriginalEmbeddings U V)) ⊆ P₀ := by
    rintro p ⟨q,_,rfl⟩
    exact q.property
  let base : C(P,P₀) := ⟨fun p => ⟨p.val,hsub p.property⟩,continuous_subtype_val.subtype_mk _⟩
  let Ψ : C(P × unitInterval,C(U,X)) :=
    F.comp ⟨fun q => (base q.1,q.2),(base.continuous.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨P,hi,Ψ,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p
    exact hF0 (base p)
  · intro p t
    exact hGinj (base p) t
  · intro p t x hx
    exact hGout (base p) t x hx
  · intro p t x hx
    change G ((base p,t),domainHandle k c hc U hcU x) = _
    rw [hGlocal,(actualLocalData k).boundary (e (base p)) t hx]
    exact he (base p) x
  · intro p t x hx
    exact hGD (base p) t x hx
  · intro p x hx
    exact hGcentral (base p) x hx
  · intro t
    have hb : base ⟨originalInclusion U V,hi⟩ = ⟨originalInclusion U V,hi₀⟩ := rfl
    change F (base _,t) = _
    rw [hb,hFident]
  · intro p t
    obtain ⟨q,hq,hqp⟩ := p.property
    have hb : base p = q := Subtype.ext hqp.symm
    change F (base p,t) ∈ Q
    rw [hb]
    exact hq (mem_univ t)


end EdwardsKirbyUniformHandle
