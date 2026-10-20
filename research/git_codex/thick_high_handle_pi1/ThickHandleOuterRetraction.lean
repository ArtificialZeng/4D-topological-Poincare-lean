import ThickHandleRadialPush

noncomputable section
set_option autoImplicit false
open Set Metric Function
open scoped ContinuousMap

universe u
namespace Poincare4D.ThickHighHandlePi1
open DifferentialGeometry.Topology
open unitInterval

def outerHandleDomain (k l : ℕ) : Set (Handle.StandardHandle k l) :=
  {d | (1/3:ℝ)<‖(d.1 : EuclideanSpace ℝ (Fin k))‖}

def rawOuter {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l→X) :
    Set (Handle.StandardHandle k l ⊕ X) :=
  adjunctionMk (Handle.attachingInclusion k l) φ ⁻¹' outer k l φ

def rawOuterInclusion {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l→X) :
    outerHandleDomain k l ⊕ X → rawOuter k l φ
  | Sum.inl d=>⟨Sum.inl d.1,d.2⟩
  | Sum.inr x=>⟨Sum.inr x,by change (1/3:ℝ)<1;norm_num⟩

theorem continuous_rawOuterInclusion {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) : Continuous (rawOuterInclusion k l φ) := by
  have h : Continuous (Sum.elim
      (fun d : outerHandleDomain k l=>(⟨Sum.inl d.1,d.2⟩ : rawOuter k l φ))
      (fun x : X=>(⟨Sum.inr x,by change (1/3:ℝ)<1;norm_num⟩ : rawOuter k l φ))) := by
    apply Continuous.sumElim
    · exact (continuous_inl.comp continuous_subtype_val).subtype_mk _
    · exact continuous_inr.subtype_mk _
  have heq : rawOuterInclusion k l φ=Sum.elim
      (fun d : outerHandleDomain k l=>(⟨Sum.inl d.1,d.2⟩ : rawOuter k l φ))
      (fun x : X=>(⟨Sum.inr x,by change (1/3:ℝ)<1;norm_num⟩ : rawOuter k l φ)) := by
    funext z;cases z <;> rfl
  rw [heq]
  exact h

theorem isOpen_outerHandleDomain (k l : ℕ) : IsOpen (outerHandleDomain k l) :=
  isOpen_lt continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))

theorem isOpenMap_rawOuterInclusion {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) : IsOpenMap (rawOuterInclusion k l φ) := by
  rw [isOpenMap_sum]
  constructor
  · apply IsOpenMap.codRestrict
    exact isOpenMap_inl.comp (isOpen_outerHandleDomain k l).isOpenEmbedding_subtypeVal.isOpenMap
  · apply IsOpenMap.codRestrict
    exact isOpenMap_inr

theorem rawOuterInclusion_bijective {X : Type u} (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) : Bijective (rawOuterInclusion k l φ) := by
  constructor
  · intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have hab : (a.1 : Handle.StandardHandle k l)=b.1 := by
          injection congrArg Subtype.val h
        exact congrArg Sum.inl (Subtype.ext hab)
      | inr b => cases congrArg Subtype.val h
    | inr a =>
      cases b with
      | inl b => cases congrArg Subtype.val h
      | inr b =>
        have hab : a=b := by injection congrArg Subtype.val h
        exact congrArg Sum.inr hab
  · rintro ⟨z,hz⟩
    cases z with
    | inl d=>exact ⟨Sum.inl ⟨d,hz⟩,rfl⟩
    | inr x=>exact ⟨Sum.inr x,rfl⟩

def rawOuterHomeomorph {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) : outerHandleDomain k l ⊕ X ≃ₜ rawOuter k l φ :=
  (Equiv.ofBijective (rawOuterInclusion k l φ) (rawOuterInclusion_bijective k l φ))
    |>.toHomeomorphOfContinuousOpen (continuous_rawOuterInclusion k l φ)
      (isOpenMap_rawOuterInclusion k l φ)

/-- Normalize the actual core coordinate while retaining the original y. -/
def outerHandleToAttaching (k l : ℕ) : outerHandleDomain k l → Handle.AttachingRegion k l :=
  fun d=>(CellAttachment.outerCellToBoundary k ⟨d.1.1,d.2⟩,d.1.2)

theorem continuous_outerHandleToAttaching (k l : ℕ) : Continuous (outerHandleToAttaching k l) :=
  ((CellAttachment.continuous_outerCellToBoundary k).comp
    ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun d=>d.2))).prodMk
      (continuous_snd.comp continuous_subtype_val)

def rawRetraction {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) : rawOuter k l φ → X :=
  (Sum.elim (φ ∘ outerHandleToAttaching k l) id) ∘ (rawOuterHomeomorph k l φ).symm

theorem continuous_rawRetraction {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (hφ : Continuous φ) : Continuous (rawRetraction k l φ) :=
  ((hφ.comp (continuous_outerHandleToAttaching k l)).sumElim continuous_id).comp
    (rawOuterHomeomorph k l φ).symm.continuous

theorem rawRetraction_inl {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (d : Handle.StandardHandle k l)
    (hd : Sum.inl d∈rawOuter k l φ) :
    rawRetraction k l φ ⟨Sum.inl d,hd⟩=φ (outerHandleToAttaching k l ⟨d,hd⟩) := by
  have hinv : (rawOuterHomeomorph k l φ).symm ⟨Sum.inl d,hd⟩=
      Sum.inl (⟨d,hd⟩ : outerHandleDomain k l) := by
    apply (rawOuterHomeomorph k l φ).injective
    rw [(rawOuterHomeomorph k l φ).apply_symm_apply]
    rfl
  change (Sum.elim (φ ∘ outerHandleToAttaching k l) id)
    ((rawOuterHomeomorph k l φ).symm ⟨Sum.inl d,hd⟩)=_
  rw [hinv]
  rfl

@[simp] theorem rawRetraction_inr {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (x : X) (hx : Sum.inr x∈rawOuter k l φ) :
    rawRetraction k l φ ⟨Sum.inr x,hx⟩=x := by
  have hinv : (rawOuterHomeomorph k l φ).symm ⟨Sum.inr x,hx⟩=Sum.inr x := by
    apply (rawOuterHomeomorph k l φ).injective
    rw [(rawOuterHomeomorph k l φ).apply_symm_apply]
    rfl
  change (Sum.elim (φ ∘ outerHandleToAttaching k l) id)
    ((rawOuterHomeomorph k l φ).symm ⟨Sum.inr x,hx⟩)=_
  rw [hinv]
  rfl

def outerMk {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l→X) :
    rawOuter k l φ → outer k l φ :=
  (outer k l φ).restrictPreimage (adjunctionMk (Handle.attachingInclusion k l) φ)

theorem continuous_outerMk {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) : Continuous (outerMk k l φ) :=
  (continuous_adjunctionMk (Handle.attachingInclusion k l) φ).restrictPreimage

theorem isQuotientMap_outerMk {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) : Topology.IsQuotientMap (outerMk k l φ) :=
  (isQuotientMap_adjunctionMk (Handle.attachingInclusion k l) φ).restrictPreimage_isOpen
    (isOpen_outer k l φ)

theorem push_one_eq_lower_rawRetraction {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (z : rawOuter k l φ) :
    push k l φ (1,(outerMk k l φ z : outer k l φ))=Handle.lower φ (rawRetraction k l φ z) := by
  rcases z with ⟨z,hz⟩
  cases z with
  | inl d =>
    rw [rawRetraction_inl]
    change Handle.cell φ (CellAttachment.outerPushCell k 1 d.1,d.2)=_
    rw [CellAttachment.outerPushCell_one_of_gt k d.1 hz]
    exact Handle.adjunction_coherence φ (outerHandleToAttaching k l ⟨d,hz⟩)
  | inr x => rw [rawRetraction_inr];rfl

theorem rawRetraction_factorsThrough {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) :
    FactorsThrough (rawRetraction k l φ) (outerMk k l φ) := by
  intro z w hzw
  apply lower_injective k l φ
  rw [←push_one_eq_lower_rawRetraction k l φ z,←push_one_eq_lower_rawRetraction k l φ w]
  exact congrArg (fun q : outer k l φ=>push k l φ (1,(q : H.Space k l φ))) hzw

def outerMkContinuousMap {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) : C(rawOuter k l φ,outer k l φ) :=
  ⟨outerMk k l φ,continuous_outerMk k l φ⟩

def rawRetractionContinuousMap {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (hφ : Continuous φ) : C(rawOuter k l φ,X) :=
  ⟨rawRetraction k l φ,continuous_rawRetraction k l φ hφ⟩

theorem isQuotientMap_outerMkContinuousMap {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) :
    Topology.IsQuotientMap ⇑(outerMkContinuousMap k l φ) := isQuotientMap_outerMk k l φ

theorem rawRetractionContinuousMap_factorsThrough {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (hφ : Continuous φ) :
    FactorsThrough ⇑(rawRetractionContinuousMap k l φ hφ) ⇑(outerMkContinuousMap k l φ) :=
  rawRetraction_factorsThrough k l φ

def outerRetraction {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (hφ : Continuous φ) : C(outer k l φ,X) :=
  (isQuotientMap_outerMkContinuousMap k l φ).lift
    (rawRetractionContinuousMap k l φ hφ) (rawRetractionContinuousMap_factorsThrough k l φ hφ)

theorem outerRetraction_comp_outerMk {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (hφ : Continuous φ) :
    (outerRetraction k l φ hφ).comp (outerMkContinuousMap k l φ)=
      rawRetractionContinuousMap k l φ hφ :=
  (isQuotientMap_outerMkContinuousMap k l φ).lift_comp _ _

def outerLower {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) : C(X,outer k l φ) where
  toFun x:=⟨Handle.lower φ x,by change (1/3:ℝ)<1;norm_num⟩
  continuous_toFun:= (Handle.continuous_lower φ).subtype_mk _

@[simp] theorem outerRetraction_outerLower {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (hφ : Continuous φ) (x : X) :
    outerRetraction k l φ hφ (outerLower k l φ x)=x := by
  let z : rawOuter k l φ:=⟨Sum.inr x,by change (1/3:ℝ)<1;norm_num⟩
  have hc:=ContinuousMap.congr_fun (outerRetraction_comp_outerMk k l φ hφ) z
  change outerRetraction k l φ hφ (outerMk k l φ z)=rawRetraction k l φ z at hc
  have hlower : outerLower k l φ x=outerMk k l φ z:=Subtype.ext rfl
  rw [hlower,hc]
  exact rawRetraction_inr k l φ x z.2

theorem push_one_eq_lower_outerRetraction {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (hφ : Continuous φ) (q : outer k l φ) :
    push k l φ (1,(q : H.Space k l φ))=Handle.lower φ (outerRetraction k l φ hφ q) := by
  obtain ⟨z,rfl⟩:=(isQuotientMap_outerMk k l φ).surjective q
  have hc:=ContinuousMap.congr_fun (outerRetraction_comp_outerMk k l φ hφ) z
  change outerRetraction k l φ hφ (outerMk k l φ z)=rawRetraction k l φ z at hc
  rw [hc]
  exact push_one_eq_lower_rawRetraction k l φ z

def outerHomotopyEquiv {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (hφ : Continuous φ) : X ≃ₕ outer k l φ where
  toFun:=outerLower k l φ
  invFun:=outerRetraction k l φ hφ
  left_inv:=by
    rw [show (outerRetraction k l φ hφ).comp (outerLower k l φ)=ContinuousMap.id X by
      ext x;exact outerRetraction_outerLower k l φ hφ x]
  right_inv:=by
    let H : ContinuousMap.Homotopy (ContinuousMap.id (outer k l φ))
        ((outerLower k l φ).comp (outerRetraction k l φ hφ)) := {
      toContinuousMap:=⟨pushRestricted k l φ,continuous_pushRestricted k l φ⟩
      map_zero_left:=pushRestricted_zero k l φ
      map_one_left:=by
        intro q;apply Subtype.ext
        exact push_one_eq_lower_outerRetraction k l φ hφ q }
    exact ⟨H.symm⟩

end Poincare4D.ThickHighHandlePi1
