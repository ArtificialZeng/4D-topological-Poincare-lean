import DifferentialGeometry.Topology.ClosedCover
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! Gluing two genuine closed one-sided collars along their same zero
marking. The open neighborhood is proved in the whole ambient space. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoSidedCollarGlue
open Set Topology unitInterval
variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
abbrev Time := Icc (-1:ℝ) 1
abbrev Domain (B : Type*) := B × Time

def initial (B : Type*) : Set (B × unitInterval) := {p | (p.2:ℝ)<1}
def middle (B : Type*) : Set (Domain B) := {p | -1<(p.2:ℝ) ∧ (p.2:ℝ)<1}

private def pieces (B : Type*) (b:Bool) : Set (Domain B) :=
  if b then {p | 0≤(p.2:ℝ)} else {p | (p.2:ℝ)≤0}

private def branch {A C:Set X} (i:C(B×unitInterval,A)) (o:C(B×unitInterval,C))
    (b:Bool) : C(pieces B b,X) := by
  cases b
  · exact ⟨fun p=>(o (p.val.1,⟨-(p.val.2:ℝ),by
        have hp:(p.val.2:ℝ)≤0:=p.property
        constructor <;> linarith [p.val.2.property.1]⟩):X),by
      apply continuous_subtype_val.comp
      apply o.continuous.comp
      fun_prop⟩
  · exact ⟨fun p=>(i (p.val.1,⟨p.val.2,p.property,p.val.2.property.2⟩):X),by
      apply continuous_subtype_val.comp
      apply i.continuous.comp
      fun_prop⟩

private theorem pieces_closed (b:Bool) : IsClosed (pieces B b) := by
  cases b
  · exact isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  · exact isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)

omit [TopologicalSpace B] in
private theorem pieces_cover : ⋃b,pieces B b=univ := by
  apply eq_univ_of_forall
  intro p
  rcases le_total (p.2:ℝ) 0 with hp|hp
  · exact mem_iUnion.mpr ⟨false,hp⟩
  · exact mem_iUnion.mpr ⟨true,hp⟩

private theorem branch_agree {A C:Set X} (i:C(B×unitInterval,A)) (o:C(B×unitInterval,C))
    (hz:∀b:B,(i (b,0):X)=(o (b,0):X)) (a b:Bool) (p:Domain B)
    (ha:p∈pieces B a) (hb:p∈pieces B b) :
    branch i o a ⟨p,ha⟩=branch i o b ⟨p,hb⟩ := by
  have cross (hn:(p.2:ℝ)≤0) (hp:0≤(p.2:ℝ)) :
      branch i o false ⟨p,hn⟩=branch i o true ⟨p,hp⟩ := by
    have ht:(p.2:ℝ)=0:=le_antisymm hn hp
    change (o (p.1,⟨-(p.2:ℝ),_⟩):X)=(i (p.1,⟨p.2,_⟩):X)
    have h0:(⟨-(p.2:ℝ),by constructor <;> linarith [p.2.property.1]⟩:unitInterval)=0:=Subtype.ext (by simp [ht])
    have h1:(⟨(p.2:ℝ),hp,p.2.property.2⟩:unitInterval)=0:=Subtype.ext ht
    rw [h0,h1]
    exact (hz p.1).symm
  cases a <;> cases b
  · rfl
  · exact cross ha hb
  · exact (cross hb ha).symm
  · rfl

/-- The actual continuous two-sided map, pasted on the two closed halves. -/
def glue {A C:Set X} (i:C(B×unitInterval,A)) (o:C(B×unitInterval,C))
    (hz:∀b:B,(i (b,0):X)=(o (b,0):X)) : C(Domain B,X) :=
  ContinuousMap.liftClosedCover (pieces B) (branch i o) (branch_agree i o hz)
    pieces_cover pieces_closed (locallyFinite_of_finite _)

theorem glue_nonneg {A C:Set X} (i:C(B×unitInterval,A)) (o:C(B×unitInterval,C))
    (hz:∀b:B,(i (b,0):X)=(o (b,0):X)) (p:Domain B) (hp:0≤(p.2:ℝ)) :
    glue i o hz p=(i (p.1,⟨p.2,hp,p.2.property.2⟩):X) :=
  ContinuousMap.liftClosedCover_coe (i:=true) ⟨p,hp⟩

theorem glue_nonpos {A C:Set X} (i:C(B×unitInterval,A)) (o:C(B×unitInterval,C))
    (hz:∀b:B,(i (b,0):X)=(o (b,0):X)) (p:Domain B) (hp:(p.2:ℝ)≤0) :
    glue i o hz p=(o (p.1,⟨-(p.2:ℝ),by constructor <;> linarith [p.2.property.1]⟩):X) :=
  ContinuousMap.liftClosedCover_coe (i:=false) ⟨p,hp⟩

theorem glue_zero {A C:Set X} (i:C(B×unitInterval,A)) (o:C(B×unitInterval,C))
    (hz:∀b:B,(i (b,0):X)=(o (b,0):X)) (b:B) :
    glue i o hz (b,⟨0,by norm_num⟩)=(i (b,0):X) :=
  glue_nonneg i o hz _ (by norm_num)

private theorem cross_equal {A C:Set X} (i:C(B×unitInterval,A)) (o:C(B×unitInterval,C))
    (hz:∀b:B,(i (b,0):X)=(o (b,0):X)) (hi:Function.Injective i)
    (ho:∀p:B×unitInterval,(o p:X)∈A↔p.2=0)
    (p q:B×unitInterval) (he:(i p:X)=(o q:X)) : p=(q.1,0) ∧ q.2=0 := by
  have hq:q.2=0:=(ho q).mp (he ▸ (i p).property)
  have hq':q=(q.1,0):=Prod.ext rfl hq
  rw [hq',←hz] at he
  exact ⟨hi (Subtype.ext he),hq⟩

theorem injective_glue {A C:Set X} (i:C(B×unitInterval,A)) (o:C(B×unitInterval,C))
    (hz:∀b:B,(i (b,0):X)=(o (b,0):X)) (hi:Function.Injective i) (hoi:Function.Injective o)
    (ho:∀p:B×unitInterval,(o p:X)∈A↔p.2=0) : Function.Injective (glue i o hz) := by
  have cross (p q:Domain B) (hp:0≤(p.2:ℝ)) (hq:(q.2:ℝ)≤0)
      (he:glue i o hz p=glue i o hz q) : p=q := by
    rw [glue_nonneg i o hz p hp,glue_nonpos i o hz q hq] at he
    obtain ⟨h1,h2⟩:=cross_equal i o hz hi ho _ _ he
    apply Prod.ext (show p.1=q.1 from congrArg (fun z:B×unitInterval=>z.1) h1)
    apply Subtype.ext
    have hpt:=congrArg (fun z:B×unitInterval=>(z.2:ℝ)) h1
    have hqt:=congrArg (fun z:unitInterval=>(z:ℝ)) h2
    dsimp at hpt hqt
    linarith
  intro p q he
  rcases le_total (p.2:ℝ) 0 with hp|hp
  · rcases le_total (q.2:ℝ) 0 with hq|hq
    · rw [glue_nonpos i o hz p hp,glue_nonpos i o hz q hq] at he
      have hh:=hoi (Subtype.ext he)
      apply Prod.ext (show p.1=q.1 from congrArg (fun z:B×unitInterval=>z.1) hh)
      apply Subtype.ext
      have ht:=congrArg (fun z:B×unitInterval=>(z.2:ℝ)) hh
      dsimp at ht
      linarith
    · exact (cross q p hq hp he.symm).symm
  · rcases le_total (q.2:ℝ) 0 with hq|hq
    · exact cross p q hp hq he
    · rw [glue_nonneg i o hz p hp,glue_nonneg i o hz q hq] at he
      have hh:=hi (Subtype.ext he)
      exact Prod.ext (show p.1=q.1 from congrArg (fun z:B×unitInterval=>z.1) hh)
        (Subtype.ext (congrArg (fun z:B×unitInterval=>(z.2:ℝ)) hh))

theorem isClosedEmbedding_glue [CompactSpace B] [T2Space X]
    {A C:Set X} (i:C(B×unitInterval,A)) (o:C(B×unitInterval,C))
    (hz:∀b:B,(i (b,0):X)=(o (b,0):X)) (hi:Function.Injective i) (hoi:Function.Injective o)
    (ho:∀p:B×unitInterval,(o p:X)∈A↔p.2=0) : IsClosedEmbedding (glue i o hz) :=
  (glue i o hz).continuous.isClosedEmbedding (injective_glue i o hz hi hoi ho)

/-- The middle image consists of both entire relative initial strips. -/
theorem image_middle {A C:Set X} (i:C(B×unitInterval,A)) (o:C(B×unitInterval,C))
    (hz:∀b:B,(i (b,0):X)=(o (b,0):X)) :
    glue i o hz '' middle B =
      (Subtype.val:A→X) '' (i '' initial B) ∪ (Subtype.val:C→X) '' (o '' initial B) := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    rcases le_total (p.2:ℝ) 0 with ht|ht
    · right
      rw [glue_nonpos i o hz p ht]
      exact ⟨_,⟨(p.1,⟨-(p.2:ℝ),by constructor <;> linarith [p.2.property.1]⟩),
        by change -(p.2:ℝ)<1; have h:=hp.1; linarith,rfl⟩,rfl⟩
    · left
      rw [glue_nonneg i o hz p ht]
      exact ⟨_,⟨(p.1,⟨p.2,ht,p.2.property.2⟩),hp.2,rfl⟩,rfl⟩
  · rintro (⟨_,⟨p,hp,rfl⟩,rfl⟩ | ⟨_,⟨p,hp,rfl⟩,rfl⟩)
    · refine ⟨(p.1,⟨p.2,by linarith [p.2.property.1],p.2.property.2⟩),?_,?_⟩
      · exact ⟨by dsimp; linarith [p.2.property.1],hp⟩
      · exact glue_nonneg i o hz _ p.2.property.1
    · refine ⟨(p.1,⟨-(p.2:ℝ),by constructor <;> linarith [p.2.property.1,p.2.property.2]⟩),?_,?_⟩
      · change -1< -(p.2:ℝ) ∧ -(p.2:ℝ)<1
        change (p.2:ℝ)<1 at hp
        constructor <;> linarith [p.2.property.1]
      · rw [glue_nonpos i o hz _ (by dsimp; linarith [p.2.property.1])]
        congr 2
        refine Prod.ext (by rfl) ?_
        exact Subtype.ext (neg_neg (p.2:ℝ))

private theorem preimage_initial_union {A C:Set X}
    (i:C(B×unitInterval,A)) (o:C(B×unitInterval,C))
    (hz:∀b:B,(i (b,0):X)=(o (b,0):X))
    (ho:∀p:B×unitInterval,(o p:X)∈A↔p.2=0) :
    (Subtype.val:A→X) ⁻¹'
      ((Subtype.val:A→X) '' (i '' initial B) ∪ (Subtype.val:C→X) '' (o '' initial B))
       = i '' initial B := by
  ext a
  constructor
  · rintro (⟨a',ha',he⟩ | ⟨_,⟨p,_,rfl⟩,he⟩)
    · exact (Subtype.ext he : a'=a) ▸ ha'
    · have ht:p.2=0:=(ho p).mp (he.symm ▸ a.property)
      have hp:p=(p.1,0):=Prod.ext rfl ht
      rw [hp] at he
      exact ⟨(p.1,0),by norm_num [initial],Subtype.ext ((hz p.1).trans he)⟩
  · intro ha
    exact Or.inl ⟨a,ha,rfl⟩

/-- Relative openness on an actual finite closed cover implies ambient
openness; the two complements are explicitly pasted as closed sets. -/
theorem isOpen_of_closed_cover {A C S:Set X} (hA:IsClosed A) (hC:IsClosed C)
    (hc:A∪C=univ) (hi:IsOpen ((Subtype.val:A→X) ⁻¹' S))
    (ho:IsOpen ((Subtype.val:C→X) ⁻¹' S)) : IsOpen S := by
  have he : Sᶜ =
      (Subtype.val:A→X) '' ((Subtype.val:A→X) ⁻¹' S)ᶜ ∪
      (Subtype.val:C→X) '' ((Subtype.val:C→X) ⁻¹' S)ᶜ := by
    ext x
    constructor
    · intro hx
      have hx':x∈A∪C:=hc.symm ▸ mem_univ x
      rcases hx' with hxA|hxC
      · exact Or.inl ⟨⟨x,hxA⟩,hx,rfl⟩
      · exact Or.inr ⟨⟨x,hxC⟩,hx,rfl⟩
    · rintro (⟨a,ha,rfl⟩ | ⟨c,hc,rfl⟩)
      · exact ha
      · exact hc
  apply isClosed_compl_iff.mp
  rw [he]
  exact (hA.isClosedEmbedding_subtypeVal.isClosedMap _ hi.isClosed_compl).union
    (hC.isClosedEmbedding_subtypeVal.isClosedMap _ ho.isClosed_compl)

/-- The two-sided collar really contains an ambient open neighborhood:
its entire middle product has open image in X. -/
theorem isOpen_image_middle {A C:Set X} (hA:IsClosed A) (hC:IsClosed C) (hc:A∪C=univ)
    (i:C(B×unitInterval,A)) (o:C(B×unitInterval,C))
    (hz:∀b:B,(i (b,0):X)=(o (b,0):X))
    (hi:∀p:B×unitInterval,(i p:X)∈C↔p.2=0)
    (ho:∀p:B×unitInterval,(o p:X)∈A↔p.2=0)
    (hio:IsOpen (i '' initial B)) (hoo:IsOpen (o '' initial B)) :
    IsOpen (glue i o hz '' middle B) := by
  rw [image_middle]
  apply isOpen_of_closed_cover hA hC hc
  · rw [preimage_initial_union i o hz ho]
    exact hio
  · rw [union_comm,preimage_initial_union o i (fun b=>(hz b).symm) hi]
    exact hoo

theorem zero_mem_image_middle {A C:Set X} (i:C(B×unitInterval,A)) (o:C(B×unitInterval,C))
    (hz:∀b:B,(i (b,0):X)=(o (b,0):X)) (b:B) :
    (i (b,0):X) ∈ glue i o hz '' middle B :=
  ⟨(b,⟨0,by norm_num⟩),by constructor <;> norm_num,glue_zero i o hz b⟩

/-- The signed collar coordinate recognizes the entire first side. -/
theorem glue_mem_left_iff {A C:Set X} (i:C(B×unitInterval,A)) (o:C(B×unitInterval,C))
    (hz:∀b:B,(i (b,0):X)=(o (b,0):X))
    (ho:∀p:B×unitInterval,(o p:X)∈A↔p.2=0) (p:Domain B) :
    glue i o hz p∈A ↔ 0≤(p.2:ℝ) := by
  rcases le_total (p.2:ℝ) 0 with ht|ht
  · rw [glue_nonpos i o hz p ht,ho]
    constructor
    · intro h
      have hh:=congrArg (fun t:unitInterval=>(t:ℝ)) h
      dsimp at hh
      linarith
    · intro hp
      apply Subtype.ext
      change -(p.2:ℝ)=0
      linarith
  · rw [glue_nonneg i o hz p ht]
    exact iff_of_true (i _).property ht

/-- The signed collar coordinate recognizes the entire second side. -/
theorem glue_mem_right_iff {A C:Set X} (i:C(B×unitInterval,A)) (o:C(B×unitInterval,C))
    (hz:∀b:B,(i (b,0):X)=(o (b,0):X))
    (hi:∀p:B×unitInterval,(i p:X)∈C↔p.2=0) (p:Domain B) :
    glue i o hz p∈C ↔ (p.2:ℝ)≤0 := by
  rcases le_total (p.2:ℝ) 0 with ht|ht
  · rw [glue_nonpos i o hz p ht]
    exact iff_of_true (o _).property ht
  · rw [glue_nonneg i o hz p ht,hi]
    constructor
    · intro h
      have hh:=congrArg (fun t:unitInterval=>(t:ℝ)) h
      dsimp at hh
      linarith
    · intro hp
      exact Subtype.ext (le_antisymm hp ht)

end Poincare4D.TwoSidedCollarGlue
