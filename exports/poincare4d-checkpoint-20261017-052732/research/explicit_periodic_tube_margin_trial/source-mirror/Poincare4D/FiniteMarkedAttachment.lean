import Poincare4D.ActualPlumbingAttachment
import Poincare4D.AdjunctionOffTrace

/-! A genuine finite family of actual child plumbing blocks is attached by
one ordinary adjunction. The topology and its separation are derived from
the quotient; no atlas or manifold property is part of the input data. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteMarkedAttachment
open Set Metric Topology Function GlobalSelfPlumbing
open DifferentialGeometry.Topology
universe u v
variable {ι : Type u} {P : Type v} [TopologicalSpace P]

abbrev Trace (ι : Type u) := Σ _ : ι, OuterTorus
abbrev Children (sign : ι→Bool) := Σi,Space (sign i)

def childMark (sign : ι→Bool) : Trace ι→Children sign :=
  fun a=>⟨a.1,outerMark (sign a.1) a.2⟩

def parentMark (f : ι→C(OuterTorus,P)) : Trace ι→P := fun a=>f a.1 a.2

theorem injective_childMark (sign : ι→Bool) : Injective (childMark sign) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hij : i=j := congrArg Sigma.fst h
  subst j
  exact congrArg (Sigma.mk i) ((isClosedEmbedding_outerMark (sign i)).injective
    (eq_of_heq (Sigma.mk.inj h).2))

theorem injective_parentMark (f : ι→C(OuterTorus,P)) (hf : ∀i,Injective (f i))
    (hdisj : Pairwise (fun i j=>Disjoint (range (f i)) (range (f j)))) :
    Injective (parentMark f) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  by_cases hij : i=j
  · subst j
    exact congrArg (Sigma.mk i) (hf i h)
  · exact (disjoint_left.mp (hdisj hij) ⟨a,rfl⟩ ⟨b,h.symm⟩).elim

theorem continuous_childMark (sign : ι→Bool) : Continuous (childMark sign) :=
  continuous_sigma fun i=>continuous_sigmaMk.comp (isClosedEmbedding_outerMark (sign i)).continuous

theorem continuous_parentMark (f : ι→C(OuterTorus,P)) : Continuous (parentMark f) :=
  continuous_sigma fun i=>(f i).continuous

abbrev Space (sign : ι→Bool) (f : ι→C(OuterTorus,P)) := AdjunctionSpace (childMark sign) (parentMark f)

def parentInclusion (sign : ι→Bool) (f : ι→C(OuterTorus,P)) : C(P,Space sign f) :=
  ⟨adjunctionLower (i:=childMark sign) (parentMark f),continuous_adjunctionLower _ _⟩

def childrenInclusion (sign : ι→Bool) (f : ι→C(OuterTorus,P)) : C(Children sign,Space sign f) :=
  ⟨adjunctionCell (childMark sign) (parentMark f),continuous_adjunctionCell _ _⟩

def childInclusion (sign : ι→Bool) (f : ι→C(OuterTorus,P)) (i : ι) :
    C(GlobalSelfPlumbing.Space (sign i),Space sign f) :=
  (childrenInclusion sign f).comp
    ⟨(fun x : GlobalSelfPlumbing.Space (sign i)=>(⟨i,x⟩ : Children sign)),by
      exact @continuous_sigmaMk ι (fun j=>GlobalSelfPlumbing.Space (sign j)) (fun _=>inferInstance) i⟩

theorem coherence (sign : ι→Bool) (f : ι→C(OuterTorus,P)) (i : ι) (a : OuterTorus) :
    childInclusion sign f i (outerMark (sign i) a)=parentInclusion sign f (f i a) :=
  adjunction_coherence (childMark sign) (parentMark f) ⟨i,a⟩

instance instCompactSpace [Finite ι] [CompactSpace P] (sign : ι→Bool) (f : ι→C(OuterTorus,P)) :
    CompactSpace (Space sign f) :=
  (isQuotientMap_adjunctionMk (childMark sign) (parentMark f)).surjective.compactSpace
    (continuous_adjunctionMk _ _)

theorem t2Space [Finite ι] [T2Space P] (sign : ι→Bool) (f : ι→C(OuterTorus,P))
    (hf : ∀i,Injective (f i))
    (hdisj : Pairwise (fun i j=>Disjoint (range (f i)) (range (f j)))) :
    T2Space (Space sign f) :=
  Manifold.Attachment.adjunction_t2Space (childMark sign) (parentMark f)
    (injective_childMark sign) (injective_parentMark f hf hdisj)
    (continuous_childMark sign) (continuous_parentMark f)

theorem isClosedEmbedding_parentInclusion [Finite ι] [T2Space P]
    (sign : ι→Bool) (f : ι→C(OuterTorus,P)) (hf : ∀i,Injective (f i))
    (hdisj : Pairwise (fun i j=>Disjoint (range (f i)) (range (f j)))) :
    IsClosedEmbedding (parentInclusion sign f) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionLower (childMark sign) (parentMark f)
    (injective_childMark sign) (injective_parentMark f hf hdisj)
    (continuous_childMark sign) (continuous_parentMark f)

theorem isClosedEmbedding_childrenInclusion [Finite ι] [T2Space P]
    (sign : ι→Bool) (f : ι→C(OuterTorus,P)) (hf : ∀i,Injective (f i))
    (hdisj : Pairwise (fun i j=>Disjoint (range (f i)) (range (f j)))) :
    IsClosedEmbedding (childrenInclusion sign f) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionCell (childMark sign) (parentMark f)
    (injective_childMark sign) (injective_parentMark f hf hdisj)
    (continuous_childMark sign) (continuous_parentMark f)

theorem isClosedEmbedding_childInclusion [Finite ι] [T2Space P]
    (sign : ι→Bool) (f : ι→C(OuterTorus,P)) (hf : ∀i,Injective (f i))
    (hdisj : Pairwise (fun i j=>Disjoint (range (f i)) (range (f j)))) (i : ι) :
    IsClosedEmbedding (childInclusion sign f i) :=
  (isClosedEmbedding_childrenInclusion sign f hf hdisj).comp
    (@IsClosedEmbedding.sigmaMk ι (fun j=>GlobalSelfPlumbing.Space (sign j)) (fun _=>inferInstance) i)

theorem disjoint_child_images [Finite ι] [T2Space P]
    (sign : ι→Bool) (f : ι→C(OuterTorus,P)) (hf : ∀i,Injective (f i))
    (hdisj : Pairwise (fun i j=>Disjoint (range (f i)) (range (f j)))) :
    Pairwise (fun i j=>Disjoint (range (childInclusion sign f i)) (range (childInclusion sign f j))) := by
  intro i j hij
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  have he : (⟨j,y⟩ : Children sign)=⟨i,x⟩ :=
    (isClosedEmbedding_childrenInclusion sign f hf hdisj).injective h
  exact hij (congrArg Sigma.fst he).symm

theorem cover (sign : ι→Bool) (f : ι→C(OuterTorus,P)) :
    range (childrenInclusion sign f) ∪ range (parentInclusion sign f)=univ :=
  Manifold.Attachment.adjunction_inclusions_cover _ _

def protectedMap (sign : ι→Bool) (f : ι→C(OuterTorus,P)) (U : Set P) : U→Space sign f :=
  parentInclusion sign f ∘ Subtype.val

theorem preimage_protected_image (sign : ι→Bool) (f : ι→C(OuterTorus,P)) (U : Set P)
    (hU : Disjoint U (range (parentMark f))) (S : Set U) :
    adjunctionMk (childMark sign) (parentMark f) ⁻¹' (protectedMap sign f U '' S)=
      Sum.inr '' (Subtype.val '' S) := by
  ext z
  constructor
  · rintro ⟨x,hx,he⟩
    cases z with
    | inl b =>
      obtain ⟨a,_,ha⟩ := (Manifold.Attachment.adjunctionCell_eq_lower_iff
        (childMark sign) (parentMark f) (injective_childMark sign) b x.val).mp he.symm
      exact (disjoint_left.mp hU x.2 ⟨a,ha⟩).elim
    | inr y =>
      have hxy : x.val=y := Manifold.Attachment.adjunctionLower_injective _ _ (injective_childMark sign) he
      exact ⟨x.val,⟨x,hx,rfl⟩,congrArg Sum.inr hxy⟩
  · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩

/-- Every actual old open region missing all attaching traces survives as
an open embedded region, with the full quotient preimage proved above. -/
theorem isOpenEmbedding_protectedMap (sign : ι→Bool) (f : ι→C(OuterTorus,P)) (U : Set P)
    (hU : IsOpen U) (hd : Disjoint U (range (parentMark f))) :
    IsOpenEmbedding (protectedMap sign f U) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (parentInclusion sign f).continuous.comp continuous_subtype_val
  · exact (Manifold.Attachment.adjunctionLower_injective _ _ (injective_childMark sign)).comp Subtype.val_injective
  · intro S hS
    apply (isQuotientMap_adjunctionMk (childMark sign) (parentMark f)).isCoinducing.isOpen_preimage.mp
    rw [preimage_protected_image sign f U hd]
    exact isOpenMap_inr _ (hU.isOpenMap_subtype_val _ hS)
end Poincare4D.FiniteMarkedAttachment
