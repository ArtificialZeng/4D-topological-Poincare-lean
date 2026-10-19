import Poincare4D.FiberGraphPush
import Poincare4D.AdjunctionAway
import DifferentialGeometry.Topology.Manifold.Attachment.AdjunctionSeparation

/-! Connelly's actual collar-added compact space and its graph invariant.
The added cylinder is an ordinary adjunction with its quotient topology.
No collar on X or good pair is declared as an existence assumption. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ConnellyCollaring
open Set Topology unitInterval
open DifferentialGeometry.Topology
variable {X : Type*} [TopologicalSpace X]

abbrev NegativeTime := Icc (-1:ℝ) 0

def zeroTime : NegativeTime := ⟨0,by constructor <;> norm_num⟩
def bottomTime : NegativeTime := ⟨-1,by constructor <;> norm_num⟩

def zeroFace (B : Set X) (b : B) : B×NegativeTime := (b,zeroTime)

abbrev ExtensionSpace (B : Set X) := AdjunctionSpace (zeroFace B) (Subtype.val : B→X)

def old (B : Set X) : C(X,ExtensionSpace B) :=
  ⟨adjunctionLower (i:=zeroFace B) Subtype.val,continuous_adjunctionLower _ _⟩

def added (B : Set X) : C(B×NegativeTime,ExtensionSpace B) :=
  ⟨adjunctionCell (zeroFace B) Subtype.val,continuous_adjunctionCell _ _⟩

omit [TopologicalSpace X] in
theorem zeroFace_injective (B : Set X) : Function.Injective (zeroFace B) := by
  intro x y h
  exact congrArg Prod.fst h

theorem continuous_zeroFace (B : Set X) : Continuous (zeroFace B) :=
  continuous_id.prodMk continuous_const

@[simp] theorem seam (B : Set X) (b : B) : added B (b,zeroTime)=old B b :=
  adjunction_coherence _ _ b

theorem added_injective (B : Set X) : Function.Injective (added B) :=
  Manifold.Attachment.adjunctionCell_injective _ _ Subtype.val_injective

theorem old_injective (B : Set X) : Function.Injective (old B) :=
  Manifold.Attachment.adjunctionLower_injective _ _ (zeroFace_injective B)

theorem added_eq_old_iff (B : Set X) (p : B×NegativeTime) (x : X) :
    added B p=old B x ↔ p.2=zeroTime ∧ p.1.val=x := by
  change adjunctionCell (zeroFace B) Subtype.val p = adjunctionLower (i:=zeroFace B) Subtype.val x ↔ _
  rw [adjunction_cell_eq_lower_iff (zeroFace B) Subtype.val Subtype.val_injective]
  constructor
  · rintro ⟨b,hb,hx⟩
    exact ⟨(congrArg Prod.snd hb).symm,(congrArg (fun z:B×NegativeTime=>z.1.val) hb).symm.trans hx⟩
  · rintro ⟨ht,hx⟩
    exact ⟨p.1,Prod.ext rfl ht.symm,hx⟩

instance extensionCompactSpace (B : Set X) [CompactSpace X] [CompactSpace B] :
    CompactSpace (ExtensionSpace B) :=
  (isQuotientMap_adjunctionMk (zeroFace B) Subtype.val).surjective.compactSpace
    (continuous_adjunctionMk _ _)

instance extensionT2Space (B : Set X) [T2Space X] [CompactSpace B] :
    T2Space (ExtensionSpace B) :=
  Manifold.Attachment.adjunction_t2Space _ _ (zeroFace_injective B) Subtype.val_injective
    (continuous_zeroFace B) continuous_subtype_val

theorem isClosedEmbedding_old (B : Set X) [T2Space X] [CompactSpace B] :
    IsClosedEmbedding (old B) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionLower _ _
    (zeroFace_injective B) Subtype.val_injective (continuous_zeroFace B) continuous_subtype_val

theorem isClosedEmbedding_added (B : Set X) [T2Space X] [CompactSpace B] :
    IsClosedEmbedding (added B) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionCell _ _
    (zeroFace_injective B) Subtype.val_injective (continuous_zeroFace B) continuous_subtype_val

/-- The whole part of the artificial cylinder below height zero is open. -/
theorem isOpen_added_below (B : Set X) [T2Space X] [CompactSpace B] :
    IsOpen (added B '' {p:B×NegativeTime | (p.2:ℝ)<0}) := by
  let S:Set (AdjunctionOffTrace.CellAway (zeroFace B)) := {p | (p.val.2:ℝ)<0}
  have hS:IsOpen S := isOpen_lt (continuous_subtype_val.snd.subtype_val) continuous_const
  have hR:IsClosed (range (zeroFace B)) :=
    by simpa only [image_univ] using (isCompact_univ.image (continuous_zeroFace B)).isClosed
  have hU:=SpanOpenCover.Away.isOpenMap_cellAwayMap (zeroFace B)
    (Subtype.val:B→X) hR S hS
  have heq : added B '' {p:B×NegativeTime | (p.2:ℝ)<0} =
      AdjunctionOffTrace.cellAwayMap (zeroFace B) (Subtype.val:B→X) '' S := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      have hn:p∉range (zeroFace B) := by
        rintro ⟨b,hb⟩
        have ht:=congrArg (fun p:B×NegativeTime=>(p.2:ℝ)) hb
        exact (ne_of_lt hp) ht.symm
      exact ⟨⟨p,hn⟩,hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.val,hp,rfl⟩
  rw [heq]
  exact hU

/-- The literal part added between the graph f and the old boundary. -/
def graphAdded (B : Set X) (f : B→ℝ) : Set (ExtensionSpace B) :=
  added B '' {p:B×NegativeTime | f p.1≤(p.2:ℝ)}

def graphRegion (B : Set X) (f : B→ℝ) : Set (ExtensionSpace B) :=
  range (old B) ∪ graphAdded B f

/-- A proof-state invariant: the complete image is the region above the
specified graph, and every boundary point is exactly on that graph. -/
def GoodPair (B : Set X) (f : C(B,ℝ)) (g : C(X,ExtensionSpace B)) : Prop :=
  ∃ hf : ∀ b,-1≤f b ∧ f b≤0, IsClosedEmbedding g ∧ range g=graphRegion B f ∧
    ∀ b:B,g b=added B (b,⟨f b,hf b⟩)

end Poincare4D.ConnellyCollaring

namespace Poincare4D.ConnellyCollaring
open Set Topology unitInterval
variable {X : Type*} [TopologicalSpace X]

theorem initialGoodPair (B : Set X) [T2Space X] [CompactSpace B] :
    GoodPair B (ContinuousMap.const B 0) (old B) := by
  refine ⟨fun _=>by constructor <;> norm_num,isClosedEmbedding_old B,?_,fun b=>?_⟩
  · apply subset_antisymm
    · exact fun q hq=>Or.inl hq
    · rintro q (hq | ⟨⟨b,t⟩,ht,rfl⟩)
      · exact hq
      · have he:t=zeroTime := Subtype.ext (le_antisymm t.property.2 ht)
        rw [he,seam]
        exact mem_range_self b.val
  · exact (seam B b).symm

/-- The reparametrization used in the final collar, with both endpoints
and the full half-open initial strip retained. -/
def negativeTimeHomeomorph : unitInterval ≃ₜ NegativeTime where
  toFun t:=⟨(t:ℝ)-1,by constructor <;> linarith [t.property.1,t.property.2]⟩
  invFun t:=⟨(t:ℝ)+1,by constructor <;> linarith [t.property.1,t.property.2]⟩
  left_inv t:=by apply Subtype.ext; dsimp; ring
  right_inv t:=by apply Subtype.ext; dsimp; ring
  continuous_toFun:=(continuous_subtype_val.sub continuous_const).subtype_mk
    (fun t=>by
      change -1≤(t:ℝ)-1 ∧ (t:ℝ)-1≤0
      constructor <;> linarith [t.property.1,t.property.2])
  continuous_invFun:=(continuous_subtype_val.add continuous_const).subtype_mk
    (fun t=>by
      change 0≤(t:ℝ)+1 ∧ (t:ℝ)+1≤1
      constructor <;> linarith [t.property.1,t.property.2])

@[simp] theorem negativeTimeHomeomorph_zero : negativeTimeHomeomorph 0=bottomTime := by
  apply Subtype.ext
  norm_num [negativeTimeHomeomorph,bottomTime]

/-- Completion of the graph induction really gives an onto map of X to
its collar-added space. This is stronger than engulfing a compact set. -/
theorem surjective_of_goodPair_complete (B : Set X) (f : C(B,ℝ))
    (g : C(X,ExtensionSpace B)) (h : GoodPair B f g) (hf : ∀b,f b = -1) :
    Function.Surjective g := by
  rcases h with ⟨_,_,hr,_⟩
  intro q
  have hq:q∈graphRegion B f := by
    induction q using Quot.ind with
    | mk q=>
      cases q with
      | inr x=>exact Or.inl ⟨x,rfl⟩
      | inl p=>exact Or.inr ⟨p,by change f p.1≤(p.2:ℝ);rw [hf];exact p.2.property.1,rfl⟩
  change q∈range g
  rw [hr]
  exact hq

/-- The actual homeomorphism at the completed induction. -/
def completedHomeomorph (B : Set X) [CompactSpace X] [T2Space X] [CompactSpace B]
    (f : C(B,ℝ)) (g : C(X,ExtensionSpace B))
    (h : GoodPair B f g) (hf : ∀b,f b = -1) : X ≃ₜ ExtensionSpace B := by
  let e := Equiv.ofBijective g
    ⟨h.choose_spec.1.injective,surjective_of_goodPair_complete B f g h hf⟩
  exact (show Continuous e from g.continuous).homeoOfEquivCompactToT2

/-- The genuine closed collar obtained from a complete GoodPair. -/
def completedCollar (B : Set X) [CompactSpace X] [T2Space X] [CompactSpace B]
    (f : C(B,ℝ)) (g : C(X,ExtensionSpace B))
    (h : GoodPair B f g) (hf : ∀b,f b = -1) : C(B×unitInterval,X) :=
  ⟨fun p=>(completedHomeomorph B f g h hf).symm
      (added B (p.1,negativeTimeHomeomorph p.2)),
    (completedHomeomorph B f g h hf).symm.continuous.comp
      ((added B).continuous.comp
        (continuous_fst.prodMk (negativeTimeHomeomorph.continuous.comp continuous_snd)))⟩

theorem completedCollar_zero (B : Set X) [CompactSpace X] [T2Space X] [CompactSpace B]
    (f : C(B,ℝ)) (g : C(X,ExtensionSpace B))
    (h : GoodPair B f g) (hf : ∀b,f b = -1) (b : B) :
    completedCollar B f g h hf (b,0)=b := by
  apply (completedHomeomorph B f g h hf).injective
  change (completedHomeomorph B f g h hf)
    ((completedHomeomorph B f g h hf).symm
      (added B (b,negativeTimeHomeomorph 0)))=g b
  rw [Homeomorph.apply_symm_apply,negativeTimeHomeomorph_zero]
  rcases h with ⟨hb,_,_,hgb⟩
  rw [hgb]
  congr 2
  exact Subtype.ext (hf b).symm

theorem isClosedEmbedding_completedCollar (B : Set X)
    [CompactSpace X] [T2Space X] [CompactSpace B]
    (f : C(B,ℝ)) (g : C(X,ExtensionSpace B))
    (h : GoodPair B f g) (hf : ∀b,f b = -1) :
    IsClosedEmbedding (completedCollar B f g h hf) := by
  exact (completedHomeomorph B f g h hf).symm.isClosedEmbedding.comp
    ((isClosedEmbedding_added B).comp
      (((Homeomorph.refl B).prodCongr negativeTimeHomeomorph).isClosedEmbedding))

theorem completedCollar_boundary_iff (B : Set X)
    [CompactSpace X] [T2Space X] [CompactSpace B]
    (f : C(B,ℝ)) (g : C(X,ExtensionSpace B))
    (h : GoodPair B f g) (hf : ∀b,f b = -1) (p : B×unitInterval) :
    completedCollar B f g h hf p∈B ↔ p.2=0 := by
  constructor
  · intro hp
    let b:B:=⟨_,hp⟩
    have he:=completedCollar_zero B f g h hf b
    have he':completedCollar B f g h hf p=completedCollar B f g h hf (b,0):=he.symm
    exact congrArg Prod.snd ((isClosedEmbedding_completedCollar B f g h hf).injective he')
  · rintro ht
    have he:p=(p.1,0):=Prod.ext rfl ht
    rw [he,completedCollar_zero]
    exact p.1.property

theorem isOpen_completedCollar_initial (B : Set X)
    [CompactSpace X] [T2Space X] [CompactSpace B]
    (f : C(B,ℝ)) (g : C(X,ExtensionSpace B))
    (h : GoodPair B f g) (hf : ∀b,f b = -1) :
    IsOpen (completedCollar B f g h hf '' {p:B×unitInterval | (p.2:ℝ)<1}) := by
  have heq : completedCollar B f g h hf '' {p:B×unitInterval | (p.2:ℝ)<1} =
      (completedHomeomorph B f g h hf).symm ''
        (added B '' {p:B×NegativeTime | (p.2:ℝ)<0}) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨added B (p.1,negativeTimeHomeomorph p.2),
        ⟨(p.1,negativeTimeHomeomorph p.2),by change (p.2:ℝ)-1<0; change (p.2:ℝ)<1 at hp;linarith,rfl⟩,rfl⟩
    · rintro ⟨q,⟨p,hp,rfl⟩,rfl⟩
      refine ⟨(p.1,negativeTimeHomeomorph.symm p.2),?_,?_⟩
      · change (p.2:ℝ)+1<1
        change (p.2:ℝ)<0 at hp
        linarith
      · change (completedHomeomorph B f g h hf).symm
          (added B (p.1,negativeTimeHomeomorph (negativeTimeHomeomorph.symm p.2)))=_
        rw [Homeomorph.apply_symm_apply]
  rw [heq]
  exact (completedHomeomorph B f g h hf).symm.isOpenMap _ (isOpen_added_below B)

end Poincare4D.ConnellyCollaring
