import HighCellOverlap
import DifferentialGeometry.Topology.Handle.Attachment.Basic

noncomputable section
set_option autoImplicit false
open Set Metric Function
open scoped ContinuousMap

universe u
namespace Poincare4D.ThickHighHandlePi1
open DifferentialGeometry.Topology
namespace H
abbrev Space {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l → X) :=
  Handle.AdjunctionSpace k l φ
end H

abbrev ThickInterior (k l : ℕ) := CellInterior k × ClosedCell l

def interiorInclusion (k l : ℕ) : ThickInterior k l → Handle.StandardHandle k l :=
  Prod.map (cellInteriorInclusion k) id

def lowerContinuousMap {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l → X) : C(X,H.Space k l φ) :=
  ⟨Handle.lower φ,Handle.continuous_lower φ⟩

def radiusRaw {X : Type u} (k l : ℕ) : Handle.StandardHandle k l ⊕ X → ℝ
  | Sum.inl d => ‖(d.1 : EuclideanSpace ℝ (Fin k))‖
  | Sum.inr _ => 1

theorem radiusRaw_related {X : Type u} (k l : ℕ)
    (φ : Handle.AttachingRegion k l → X) (a b : Handle.StandardHandle k l ⊕ X)
    (hab : adjunctionRel (Handle.attachingInclusion k l) φ a b) :
    radiusRaw k l a = radiusRaw k l b := by
  rcases hab with ⟨x,hx|hx⟩ <;> rcases hx with ⟨rfl,rfl⟩
  · exact x.1.2
  · exact x.1.2.symm

def radius {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l → X) :
    H.Space k l φ → ℝ := Quot.lift (radiusRaw k l) (radiusRaw_related k l φ)

theorem continuous_radius {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l → X) : Continuous (radius k l φ) := by
  apply continuous_quot_lift
  rw [continuous_sum_dom]
  exact ⟨continuous_norm.comp (continuous_subtype_val.comp continuous_fst),continuous_const⟩

def outer {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l → X) :
    Set (H.Space k l φ) := {q | (1/3:ℝ) < radius k l φ q}
def inner {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l → X) :
    Set (H.Space k l φ) := {q | radius k l φ q < (2/3:ℝ)}

theorem isOpen_outer {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l → X) : IsOpen (outer k l φ) :=
  isOpen_lt continuous_const (continuous_radius k l φ)
theorem isOpen_inner {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l → X) : IsOpen (inner k l φ) :=
  isOpen_lt (continuous_radius k l φ) continuous_const

theorem outer_union_inner {X : Type u} (k l : ℕ)
    (φ : Handle.AttachingRegion k l → X) : outer k l φ ∪ inner k l φ = univ := by
  ext q
  simp only [mem_union,mem_univ,iff_true]
  by_cases h : (1/3:ℝ)<radius k l φ q
  · exact Or.inl h
  · exact Or.inr (by change radius k l φ q < (2/3:ℝ);linarith)

def interiorCodeRaw {X : Type u} (k l : ℕ) :
    Handle.StandardHandle k l ⊕ X → Option (ThickInterior k l)
  | Sum.inl d => if h : ‖(d.1 : EuclideanSpace ℝ (Fin k))‖ < 1 then
      some (⟨d.1,h⟩,d.2) else none
  | Sum.inr _ => none

theorem interiorCodeRaw_related {X : Type u} (k l : ℕ)
    (φ : Handle.AttachingRegion k l → X) (a b : Handle.StandardHandle k l ⊕ X)
    (hab : adjunctionRel (Handle.attachingInclusion k l) φ a b) :
    interiorCodeRaw k l a = interiorCodeRaw k l b := by
  rcases hab with ⟨x,hx|hx⟩ <;> rcases hx with ⟨rfl,rfl⟩
  all_goals simp [interiorCodeRaw,Handle.attachingInclusion,cellBoundaryInclusion,x.1.2]

def interiorCode {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l → X) :
    H.Space k l φ → Option (ThickInterior k l) :=
  Quot.lift (interiorCodeRaw k l) (interiorCodeRaw_related k l φ)

def interiorMap {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l → X) :
    ThickInterior k l → H.Space k l φ := fun z=>Handle.cell φ (interiorInclusion k l z)

theorem interiorCode_interiorMap {X : Type u} (k l : ℕ)
    (φ : Handle.AttachingRegion k l → X) (z : ThickInterior k l) :
    interiorCode k l φ (interiorMap k l φ z)=some z := by
  change (if h : ‖(z.1 : EuclideanSpace ℝ (Fin k))‖<1 then
    some (⟨cellInteriorInclusion k z.1,h⟩,z.2) else none)=some z
  rw [dite_eq_left z.1.2]
  congr 2

theorem interiorMap_injective {X : Type u} (k l : ℕ)
    (φ : Handle.AttachingRegion k l → X) : Injective (interiorMap k l φ) := by
  intro a b h
  have h' := congrArg (interiorCode k l φ) h
  rw [interiorCode_interiorMap,interiorCode_interiorMap] at h'
  exact Option.some.inj h'

theorem continuous_interiorInclusion (k l : ℕ) : Continuous (interiorInclusion k l) :=
  (CellAttachment.continuous_cellInteriorInclusion k).prodMap continuous_id

theorem continuous_interiorMap {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l → X) : Continuous (interiorMap k l φ) :=
  (Handle.continuous_cell φ).comp (continuous_interiorInclusion k l)

theorem raw_preimage_interiorMap_image {X : Type u} (k l : ℕ)
    (φ : Handle.AttachingRegion k l → X) (s : Set (ThickInterior k l)) :
    adjunctionMk (Handle.attachingInclusion k l) φ ⁻¹' (interiorMap k l φ '' s) =
      Sum.inl '' (interiorInclusion k l '' s) := by
  ext z
  cases z with
  | inl d =>
    constructor
    · rintro ⟨w,hw,heq⟩
      have hcode:=congrArg (interiorCode k l φ) heq
      rw [interiorCode_interiorMap] at hcode
      change some w=(if h : ‖(d.1 : EuclideanSpace ℝ (Fin k))‖<1 then
        some (⟨d.1,h⟩,d.2) else none) at hcode
      split at hcode
      next hd =>
        have hw':w=(⟨d.1,hd⟩,d.2):=Option.some.inj hcode
        subst w
        refine ⟨d,⟨(⟨d.1,hd⟩,d.2),hw,?_⟩,rfl⟩
        exact Prod.ext (Subtype.ext rfl) rfl
      next _ => simp at hcode
    · rintro ⟨_,⟨w,hw,rfl⟩,h⟩
      cases h
      exact ⟨w,hw,rfl⟩
  | inr x =>
    constructor
    · rintro ⟨w,hw,h⟩
      have hc:=congrArg (interiorCode k l φ) h
      rw [interiorCode_interiorMap] at hc
      change some w=none at hc
      cases hc
    · rintro ⟨d,_,h⟩
      cases h

theorem isOpenEmbedding_interiorMap {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l → X) : Topology.IsOpenEmbedding (interiorMap k l φ) := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_interiorMap k l φ) (interiorMap_injective k l φ)
  intro s hs
  rw [←(isQuotientMap_adjunctionMk (Handle.attachingInclusion k l) φ).isOpen_preimage,
    raw_preimage_interiorMap_image]
  apply isOpenMap_inl
  exact ((CellAttachment.isOpenMap_cellInteriorInclusion k).prodMap (Homeomorph.refl (ClosedCell l)).isOpenMap) s hs

theorem inner_subset_interiorMap_range {X : Type u} (k l : ℕ)
    (φ : Handle.AttachingRegion k l → X) : inner k l φ ⊆ range (interiorMap k l φ) := by
  intro q hq
  refine Quot.inductionOn q ?_ hq
  intro z hz
  cases z with
  | inl d =>
    have hd : ‖(d.1 : EuclideanSpace ℝ (Fin k))‖<(2/3:ℝ):=hz
    have hd1 : ‖(d.1 : EuclideanSpace ℝ (Fin k))‖<1:=by linarith
    exact ⟨(⟨d.1,hd1⟩,d.2),rfl⟩
  | inr x => norm_num [inner,radius,radiusRaw] at hz

def innerHomeomorphDomain {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l → X) :
    (interiorMap k l φ ⁻¹' inner k l φ) ≃ₜ inner k l φ :=
  (isOpenEmbedding_interiorMap k l φ).isEmbedding.homeomorphOfSubsetRange
    (inner_subset_interiorMap_range k l φ)

def overlapHomeomorphDomain {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l → X) :
    (interiorMap k l φ ⁻¹' (outer k l φ ∩ inner k l φ)) ≃ₜ ↑(outer k l φ ∩ inner k l φ) :=
  (isOpenEmbedding_interiorMap k l φ).isEmbedding.homeomorphOfSubsetRange
    (fun _ h=>inner_subset_interiorMap_range k l φ h.2)

end Poincare4D.ThickHighHandlePi1
