import Poincare4D.AdjunctionAway
import Poincare4D.ParametricAdjunction

/-! Height stars in the literal double mapping cylinder. A low star is an
actual open mapping-cylinder region; the high star is obtained by the actual
cylinder flip. No injectivity of either attaching leg is required. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.SpanOpenCover
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
variable {A B P : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace P]
variable (i : C(A,B)) (f : C(A,P))

def height : C(Span i f,I) :=
  ⟨Quot.lift (Sum.elim (mappingCylinderHeight i) (fun _=>1)) (by
      rintro _ _ ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> rfl),
    continuous_adjunction_lift _ _ _ ((mappingCylinderHeight i).continuous.sumElim continuous_const)⟩

theorem height_cell (x : MappingCylinder i) : height i f (cell i f x)=mappingCylinderHeight i x := rfl
theorem height_product (a : A) (t : I) :
    height i f (cell i f (mappingCylinderProduct i (a,t)))=t := rfl
theorem height_child (b : B) :
    height i f (cell i f (mappingCylinderOriginal i b))=0 := rfl
theorem height_parent (p : P) : height i f (lower i f p)=1 := rfl

theorem range_freeEnd : range (freeEnd i)=(mappingCylinderHeight i) ⁻¹' {1} := by
  ext x
  induction x using Quot.ind with
  | mk x=>
    cases x with
    | inl a=>
      change (∃b,freeEnd i b=mappingCylinderProduct i a) ↔ a.2=1
      constructor
      · rintro ⟨b,hb⟩
        exact (congrArg (mappingCylinderHeight i) hb).symm
      · intro ht
        rcases a with ⟨a,t⟩
        dsimp at ht
        subst t
        exact ⟨a,rfl⟩
    | inr b=>
      change (∃a,freeEnd i a=mappingCylinderOriginal i b) ↔ (0:I)=1
      have hn : (0:I)≠1 := by intro h; have hh:=congrArg Subtype.val h; norm_num at hh
      constructor
      · rintro ⟨a,ha⟩
        exact hn ((congrArg (mappingCylinderHeight i) ha).symm) |>.elim
      · exact fun h=>(hn h).elim

theorem isClosed_range_freeEnd : IsClosed (range (freeEnd i)) := by
  rw [range_freeEnd]
  exact isClosed_singleton.preimage (mappingCylinderHeight i).continuous

def childRegion : Set (Span i f) := {x | (height i f x:ℝ)<2/3}
def parentRegion : Set (Span i f) := {x | (1:ℝ)/3<(height i f x:ℝ)}
theorem isOpen_childRegion : IsOpen (childRegion i f) :=
  isOpen_lt (continuous_subtype_val.comp (height i f).continuous) continuous_const
theorem isOpen_parentRegion : IsOpen (parentRegion i f) :=
  isOpen_lt continuous_const (continuous_subtype_val.comp (height i f).continuous)
theorem regions_cover : parentRegion i f ∪ childRegion i f=univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx:(1:ℝ)/3<(height i f x:ℝ)
  · exact Or.inl hx
  · exact Or.inr (by dsimp [childRegion]; linarith)

abbrev Low := {x : MappingCylinder i | (mappingCylinderHeight i x:ℝ)<2/3}
theorem isOpen_low : IsOpen {x : MappingCylinder i | (mappingCylinderHeight i x:ℝ)<2/3} :=
  isOpen_lt (continuous_subtype_val.comp (mappingCylinderHeight i).continuous) continuous_const

def lowToAway (x : Low i) : AdjunctionOffTrace.CellAway (freeEnd i) :=
  ⟨x.val,by
    rintro ⟨a,ha⟩
    have hh:=congrArg (fun y : MappingCylinder i=>(mappingCylinderHeight i y:ℝ)) ha
    change (1:ℝ)=(mappingCylinderHeight i x.val:ℝ) at hh
    have hx : (mappingCylinderHeight i x.val:ℝ)<2/3 := x.property
    linarith⟩

theorem isOpenEmbedding_lowToAway : IsOpenEmbedding (lowToAway i) := by
  apply IsOpenEmbedding.of_comp (lowToAway i)
    (isClosed_range_freeEnd i).isOpen_compl.isOpenEmbedding_subtypeVal
  exact (isOpen_low i).isOpenEmbedding_subtypeVal

def lowMap (x : Low i) : Span i f := cell i f x.val

theorem isOpenEmbedding_lowMap : IsOpenEmbedding (lowMap i f) :=
  (Away.isOpenEmbedding_cellAwayMap (freeEnd i) f (isClosed_range_freeEnd i)).comp
    (isOpenEmbedding_lowToAway i)

theorem range_lowMap : range (lowMap i f)=childRegion i f := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact x.property
  · intro hz
    induction z using Quot.ind with
    | mk z=>
      cases z with
      | inl x=>exact ⟨⟨x,hz⟩,rfl⟩
      | inr p=>
        change (1:ℝ)<2/3 at hz
        norm_num at hz

def lowToRegion (x : Low i) : childRegion i f := ⟨lowMap i f x,x.property⟩

theorem isOpenEmbedding_lowToRegion : IsOpenEmbedding (lowToRegion i f) := by
  apply IsOpenEmbedding.of_comp (lowToRegion i f) (isOpen_childRegion i f).isOpenEmbedding_subtypeVal
  exact isOpenEmbedding_lowMap i f

theorem surjective_lowToRegion : Surjective (lowToRegion i f) := by
  intro x
  obtain ⟨y,hy⟩:x.val∈range (lowMap i f):=by rw [range_lowMap]; exact x.property
  exact ⟨y,Subtype.ext hy⟩

def lowHomeomorph : Low i ≃ₜ childRegion i f :=
  (Equiv.ofBijective (lowToRegion i f)
    ⟨(isOpenEmbedding_lowToRegion i f).injective,surjective_lowToRegion i f⟩).toHomeomorphOfContinuousOpen
      (isOpenEmbedding_lowToRegion i f).continuous (isOpenEmbedding_lowToRegion i f).isOpenMap

theorem contraction_height (u : I) (x : MappingCylinder i) :
    mappingCylinderHeight i (contraction i (u,x))=contractionTime u (mappingCylinderHeight i x) := by
  induction x using Quot.ind with
  | mk x=>
    cases x with
    | inl a=>rfl
    | inr b=>
      change mappingCylinderHeight i (contraction i (u,mappingCylinderOriginal i b))=
        contractionTime u (mappingCylinderHeight i (mappingCylinderOriginal i b))
      rw [contraction_original,mappingCylinderHeight_original]
      apply Subtype.ext
      simp [contractionTime]

theorem contraction_retract (u : I) (x : MappingCylinder i) :
    mappingCylinderRetract i (contraction i (u,x))=mappingCylinderRetract i x := by
  induction x using Quot.ind with
  | mk x=>cases x <;> rfl

def lowRetraction : C(Low i,B) := (mappingCylinderRetract i).comp ⟨Subtype.val,continuous_subtype_val⟩
theorem original_mem_low (b : B) : mappingCylinderOriginal i b∈Low i := by
  change (0:ℝ)<2/3
  norm_num

def lowOriginal : C(B,Low i) :=
  ⟨fun b=>⟨mappingCylinderOriginal i b,original_mem_low i b⟩,
    (mappingCylinderOriginal i).continuous.subtype_mk (original_mem_low i)⟩

theorem contraction_mem_low (u : I) (x : Low i) : contraction i (u,x.val)∈Low i := by
  change (mappingCylinderHeight i (contraction i (u,x.val)):ℝ)<2/3
  rw [contraction_height]
  change (1-(u:ℝ))*(mappingCylinderHeight i x.val:ℝ)<2/3
  have hnon:= (mappingCylinderHeight i x.val).2.1
  have hlo : (mappingCylinderHeight i x.val:ℝ)<2/3 := x.property
  have hmul:0≤(u:ℝ)*(mappingCylinderHeight i x.val:ℝ):=mul_nonneg u.2.1 hnon
  nlinarith

def lowHomotopy : (ContinuousMap.id (Low i)).Homotopy ((lowOriginal i).comp (lowRetraction i)) where
  toFun p:=⟨contraction i (p.1,p.2.val),contraction_mem_low i p.1 p.2⟩
  continuous_toFun:=((continuous_contraction i).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left x:=Subtype.ext (contraction_zero i x.val)
  map_one_left x:=Subtype.ext (contraction_one i x.val)

def lowEquiv : Low i≃ₕB where
  toFun:=lowRetraction i
  invFun:=lowOriginal i
  left_inv:=⟨(lowHomotopy i).symm⟩
  right_inv:=by
    have he:(lowRetraction i).comp (lowOriginal i)=ContinuousMap.id B:=by ext b; rfl
    exact ⟨(Homotopy.refl (ContinuousMap.id B)).cast he.symm rfl⟩

def childRetraction : C(childRegion i f,B) :=
  (lowRetraction i).comp (lowHomeomorph i f).symm

def childOriginal : C(B,childRegion i f) :=
  (lowHomeomorph i f : C(Low i,childRegion i f)).comp (lowOriginal i)

theorem childRetraction_original (b : B) : childRetraction i f (childOriginal i f b)=b := by
  change lowRetraction i ((lowHomeomorph i f).symm (lowHomeomorph i f (lowOriginal i b)))=b
  rw [Homeomorph.symm_apply_apply]
  rfl

def childHomotopy : (ContinuousMap.id (childRegion i f)).Homotopy
    ((childOriginal i f).comp (childRetraction i f)) where
  toFun p:=lowHomeomorph i f (lowHomotopy i (p.1,(lowHomeomorph i f).symm p.2))
  continuous_toFun:=(lowHomeomorph i f).continuous.comp ((lowHomotopy i).continuous.comp
    (continuous_fst.prodMk ((lowHomeomorph i f).symm.continuous.comp continuous_snd)))
  map_zero_left x:=by
    rw [Homotopy.apply_zero]
    exact (lowHomeomorph i f).apply_symm_apply x
  map_one_left x:=by rw [Homotopy.apply_one]; rfl

def childEquiv : childRegion i f≃ₕB := (lowHomeomorph i f).symm.toHomotopyEquiv.trans (lowEquiv i)

def childInclusion : C(B,Span i f) := (cell i f).comp (mappingCylinderOriginal i)
def regionInclusion (S : Set (Span i f)) : C(S,Span i f) := ⟨Subtype.val,continuous_subtype_val⟩

def childAmbientHomotopy : (regionInclusion i f (childRegion i f)).Homotopy
    ((childInclusion i f).comp (childRetraction i f)) := by
  have H:=(Homotopy.refl (regionInclusion i f (childRegion i f))).comp (childHomotopy i f)
  exact H.cast rfl rfl

theorem height_flip (x : Span i f) :
    (height f i (flip i f x):ℝ)=1-(height i f x:ℝ) := by
  induction x using Quot.ind with
  | mk x=>
    cases x with
    | inr p=>change (0:ℝ)=1-1; norm_num
    | inl x=>
      induction x using Quot.ind with
      | mk x=>
        cases x with
        | inl a=>rfl
        | inr b=>change (1:ℝ)=1-0; norm_num

theorem flip_parent_mem_child (x : parentRegion i f) : flip i f x.val∈childRegion f i := by
  change (height f i (flip i f x.val):ℝ)<2/3
  rw [height_flip]
  have hx : (1:ℝ)/3<(height i f x.val:ℝ) := x.property
  linarith

theorem flip_child_mem_parent (x : childRegion f i) : flip f i x.val∈parentRegion i f := by
  change (1:ℝ)/3<(height i f (flip f i x.val):ℝ)
  rw [height_flip]
  have hx : (height f i x.val:ℝ)<2/3 := x.property
  linarith

def parentFlip : parentRegion i f≃ₜchildRegion f i where
  toFun x:=⟨flip i f x.val,flip_parent_mem_child i f x⟩
  invFun x:=⟨flip f i x.val,flip_child_mem_parent i f x⟩
  left_inv x:=Subtype.ext (flip_flip i f x.val)
  right_inv x:=Subtype.ext (flip_flip f i x.val)
  continuous_toFun:=((flip i f).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun:=((flip f i).continuous.comp continuous_subtype_val).subtype_mk _

def parentRetraction : C(parentRegion i f,P) := (childRetraction f i).comp (parentFlip i f)
def parentOriginal : C(P,parentRegion i f) :=
  ((parentFlip i f).symm : C(childRegion f i,parentRegion i f)).comp (childOriginal f i)

theorem parentRetraction_original (p : P) : parentRetraction i f (parentOriginal i f p)=p := by
  change childRetraction f i (parentFlip i f ((parentFlip i f).symm (childOriginal f i p)))=p
  rw [Homeomorph.apply_symm_apply]
  exact childRetraction_original f i p

def parentHomotopy : (ContinuousMap.id (parentRegion i f)).Homotopy
    ((parentOriginal i f).comp (parentRetraction i f)) where
  toFun p:=(parentFlip i f).symm (childHomotopy f i (p.1,parentFlip i f p.2))
  continuous_toFun:=(parentFlip i f).symm.continuous.comp ((childHomotopy f i).continuous.comp
    (continuous_fst.prodMk ((parentFlip i f).continuous.comp continuous_snd)))
  map_zero_left x:=by
    rw [Homotopy.apply_zero]
    exact (parentFlip i f).symm_apply_apply x
  map_one_left x:=by rw [Homotopy.apply_one]; rfl

def parentEquiv : parentRegion i f≃ₕP := (parentFlip i f).toHomotopyEquiv.trans (childEquiv f i)

def parentAmbientHomotopy : (regionInclusion i f (parentRegion i f)).Homotopy
    ((lower i f).comp (parentRetraction i f)) := by
  have H:=(Homotopy.refl (regionInclusion i f (parentRegion i f))).comp (parentHomotopy i f)
  exact H.cast rfl rfl

end Poincare4D.SpanOpenCover
