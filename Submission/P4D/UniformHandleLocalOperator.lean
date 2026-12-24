import Submission.P4D.Port436
import Submission.P4D.ProtectedUniformHandleStep
import Submission.P4D.LocalDeformationComposition

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual all-index handle correction supplies the accepted finite
composition operator. No deformation/endpoint certificate is a caller input.
Time and parameter factors are swapped explicitly, retaining the same h. -/
noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyFiniteGluing
open Set Topology Function Metric
open EdwardsKirbyUniformHandle
open scoped ContinuousMap Classical

variable {X : Type*} [TopologicalSpace X]

def originalMapForget (U : TopologicalSpace.Opens X) (V : Set X) :
    C(OriginalEmbeddings U V,C(U,X)) := ⟨Subtype.val,continuous_subtype_val⟩

def uniformHandleControl {U : TopologicalSpace.Opens X}
    (Q : TopologicalSpace.Opens C(U,X)) (f : C(U,X)) : Prop :=
  Injective f ∧ f ∈ Q

def protectedValues {U : TopologicalSpace.Opens X} (D₀ : Set U)
    (f g : C(U,X)) : Prop := EqOn f g D₀

/-- The common original-value relation required by finite concatenation. -/
theorem protectedValues_trans {U : TopologicalSpace.Opens X} (D₀ : Set U)
    {f g h : C(U,X)} (hfg : protectedValues D₀ f g)
    (hgh : protectedValues D₀ g h) : protectedValues D₀ f h := by
  intro x hx
  exact (hfg hx).trans (hgh hx)

variable [T2Space X] [LocallyCompactSpace X]
  (k : Index) (c : OpenPartialHomeomorph E4 X)
  (hc : closedBall (0 : E4) 5 ⊆ c.source)
  (U : TopologicalSpace.Opens X) (hcU : MapsTo c (closedBall (0 : E4) 5) U)
  (V : Set X) (hV : IsOpen V)
  (hattach : ∀v : Target k,attaching k v.val → freeSize k v.val ≤ 5 → c v.val ∈ V)

include hV hattach in
/-- The same original raw embedding now has an actual controlled local
operator into the NEXT fixed-map space. The only remaining inputs are the
expanded chart and protected-handle geometry, not the wanted deformation. -/
theorem exists_uniform_handle_local_operator
    (D₀ D A : Set U) (hD₀ : D₀ ⊆ D)
    (hD : ∀x,domainHandle k c hc U hcU x ∈ D → x ∈ sourceBoundary k)
    (hDV : ∀x∈D,(x : X) ∈ V)
    (hDA : Disjoint ((Subtype.val : U → X) '' D) (handleAnnulus k c hc))
    (hA : ∀x∈A,∃y : Source k,domainHandle k c hc U hcU y = x ∧ freeSize k y.val < 1)
    (Q : TopologicalSpace.Opens C(U,X)) (hQ : (originalInclusion U V).val ∈ Q) :
    ∃ Vplus : TopologicalSpace.Opens X,
      (∀x∈D ∪ A,(x : X) ∈ Vplus) ∧
      ∃ F : EdwardsKirbyFiniteComposition.LocalDeformation
        (originalMapForget U V) (originalMapForget U Vplus)
        (originalInclusion U V) (originalInclusion U Vplus),
        F.Controlled (uniformHandleControl Q) (protectedValues D₀) ∧
        (∀p t x,x ∈ sourceBoundary k →
          F.homotopy (t,p) (domainHandle k c hc U hcU x) =
            p.val.val (domainHandle k c hc U hcU x)) ∧
        (∀p t x,x ∉ interior (range (domainHandle k c hc U hcU)) →
          F.homotopy (t,p) x = p.val.val x) ∧
        (∀p x,x ∈ core k →
          F.homotopy (1,p) (domainHandle k c hc U hcU x) = physicalHandle k c hc x) := by
  obtain ⟨Vplus,P,hi,Ψ,endpoint,hcover,hend,hzero,hinj,hout,hboundary,hDsame,
    _,hcore,hident,hendpoint,hQall⟩ :=
      exists_protected_uniform_handle_step k c hc U hcU V hV hattach
        D A hD hDV hDA hA Q hQ
  let F : EdwardsKirbyFiniteComposition.LocalDeformation
      (originalMapForget U V) (originalMapForget U Vplus)
      (originalInclusion U V) (originalInclusion U Vplus) :=
    { domain := P
      base_mem := hi
      endpoint := endpoint
      endpoint_base := hendpoint
      homotopy :=
        { toContinuousMap := Ψ.comp
            ⟨fun q => (q.2,q.1),continuous_snd.prodMk continuous_fst⟩
          map_zero_left := fun p => hzero p
          map_one_left := fun p => (hend p).symm }
      stationary := hident }
  refine ⟨Vplus,hcover,F,?_,?_,?_,?_⟩
  · intro p t
    refine ⟨⟨hinj p t,hQall p t⟩,?_⟩
    intro x hx
    exact hDsame p t x (hD₀ hx)
  · exact hboundary
  · exact hout
  · exact hcore

end EdwardsKirbyFiniteGluing
