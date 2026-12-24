import Submission.P4D.Port436
import Submission.P4D.ActualUniformHandleStep
import Submission.P4D.ProtectedHandleNeighborhood

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The finite-gluing invariant: the new endpoint fixes an actual OPEN
neighborhood of the old protected region and the new handle. The endpoint
is jointly continuous into that next fixed embedding space. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyUniformHandle
open Set Topology Function Metric
open scoped ContinuousMap Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  (k : Index) (c : OpenPartialHomeomorph E4 X)
  (hc : closedBall (0 : E4) 5 ⊆ c.source)
  (U : TopologicalSpace.Opens X) (hcU : MapsTo c (closedBall (0 : E4) 5) U)
  (V : Set X) (hV : IsOpen V)
  (hattach : ∀v : Target k,attaching k v.val → freeSize k v.val ≤ 5 → c v.val ∈ V)
local instance : LocallyCompactSpace U := U.isOpen.locallyCompactSpace

include hV hattach in
/-- One actual protected handle step for every index. The raw local input,
all five local deformation witnesses, source reparametrization and extension
are produced. Expanded open chart, old fixed collar, strict core placement
and separation from the actual closed annulus are explicit geometry. -/
theorem exists_protected_uniform_handle_step
    (D A : Set U)
    (hD : ∀x,domainHandle k c hc U hcU x ∈ D → x ∈ sourceBoundary k)
    (hDV : ∀x∈D,(x : X) ∈ V)
    (hDA : Disjoint ((Subtype.val : U → X) '' D) (handleAnnulus k c hc))
    (hA : ∀x∈A,∃y : Source k,domainHandle k c hc U hcU y = x ∧ freeSize k y.val < 1)
    (Q : TopologicalSpace.Opens C(U,X)) (hQ : (originalInclusion U V).val ∈ Q) :
    ∃ Vplus : TopologicalSpace.Opens X,
    ∃ (P : TopologicalSpace.Opens (OriginalEmbeddings U V))
      (hi : originalInclusion U V ∈ P) (Ψ : C(P × unitInterval,C(U,X)))
      (endpoint : C(P,OriginalEmbeddings U Vplus)),
      (∀x∈D ∪ A,(x : X) ∈ Vplus) ∧
      (∀p,(endpoint p).val = Ψ (p,1)) ∧
      (∀p,Ψ (p,0) = p.val.val) ∧
      (∀p t,Injective (Ψ (p,t))) ∧
      (∀p t x,x ∉ interior (range (domainHandle k c hc U hcU)) →
        Ψ (p,t) x = p.val.val x) ∧
      (∀p t x,x ∈ sourceBoundary k →
        Ψ (p,t) (domainHandle k c hc U hcU x) = p.val.val (domainHandle k c hc U hcU x)) ∧
      (∀p t x,x ∈ D → Ψ (p,t) x = p.val.val x) ∧
      (∀p t x,x ∈ D → Ψ (p,t) x = (x : X)) ∧
      (∀p x,x ∈ core k → Ψ (p,1) (domainHandle k c hc U hcU x) = physicalHandle k c hc x) ∧
      (∀t,Ψ (⟨originalInclusion U V,hi⟩,t) = (originalInclusion U V).val) ∧
      (endpoint ⟨originalInclusion U V,hi⟩ = originalInclusion U Vplus) ∧
      (∀p t,Ψ (p,t) ∈ Q) := by
  obtain ⟨P,hi,Ψ,hzero,hinj,hout,hboundary,hprotect,hcore,hident,hQall⟩ :=
    exists_actual_uniform_handle_step k c hc U hcU V hattach D hD Q hQ
  let Vplus : TopologicalSpace.Opens X :=
    ⟨enlargedFixedRegion k c hc V,isOpen_enlargedFixedRegion k c hc hV⟩
  have hfixed (p : P) (x : U) (hx : (x : X) ∈ Vplus) : Ψ (p,1) x = (x : X) := by
    rcases enlargedFixedRegion_cases k c hc hx with ⟨hv,houtx⟩ | ⟨y,hy,he⟩
    · have houtside : x ∉ interior (range (domainHandle k c hc U hcU)) := by
        intro hm
        obtain ⟨z,hz⟩ := interior_subset hm
        exact houtx ⟨z,congrArg Subtype.val hz⟩
      rw [hout p 1 x houtside,p.val.property.2 x hv]
    · have hjx : domainHandle k c hc U hcU y = x := Subtype.ext he
      rw [← hjx,hcore p y hy]
      rfl
  let F : C(P,C(U,X)) := Ψ.comp ⟨fun p => (p,1),continuous_id.prodMk continuous_const⟩
  let endpoint : C(P,OriginalEmbeddings U Vplus) :=
    ⟨fun p => ⟨F p,hinj p 1,hfixed p⟩,F.continuous.subtype_mk _⟩
  refine ⟨Vplus,P,hi,Ψ,endpoint,?_,fun _ => rfl,hzero,hinj,hout,hboundary,hprotect,?_,hcore,hident,?_,hQall⟩
  · intro x hx
    rcases hx with hx | hx
    · exact subset_enlargedFixedRegion k c hc
        (D := (Subtype.val : U → X) '' D) (by
          rintro y ⟨z,hz,rfl⟩
          exact hDV z hz) hDA ⟨x,hx,rfl⟩
    · apply strict_core_image_subset_enlargedFixedRegion k c hc V hattach
        (A := (Subtype.val : U → X) '' A) _ ⟨x,hx,rfl⟩
      rintro y ⟨z,hz,rfl⟩
      obtain ⟨w,hw,hfree⟩ := hA z hz
      exact ⟨w,congrArg Subtype.val hw,hfree⟩
  · intro p t x hx
    rw [hprotect p t x hx,p.val.property.2 x (hDV x hx)]
  · apply Subtype.ext
    exact hident 1

end EdwardsKirbyUniformHandle
