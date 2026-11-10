import IdealAmbientRelationTarget
import IdealStepTwo

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealWholeModel
open Set Topology
open Poincare4D.IdealDesign
open Poincare4D.BingShrinking (restrictPiece)
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

variable {P : List Bool → Set (List Step)} {θ : List Bool → List Step → ℝ × ℝ → ℝ}

theorem minusGen_support {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}
    (hn : ∀ e, ([] : List Step) ∉ P e) (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e)
    (hF : IsDiskFamily P ρ ε κ W θ) {x y : Ambient} (h : AmbientMinusGen P θ x y) :
    x ∈ coreU ∧ y ∈ coreU := by
  rcases h with h | ⟨e, p, hp, hx, hy⟩ | ⟨e, p, _, hx, hy⟩
  · obtain ⟨e, p, _, _, hx, hy⟩ := h 0
    exact ⟨piece4_subset_coreU e p hx, piece4_subset_coreU e p hy⟩
  · exact ⟨placedDisk_subset_coreU hn hρ hF hp hx, placedDisk_subset_coreU hn hρ hF hp hy⟩
  · exact ⟨closedHole_subset_coreU e p hx, closedHole_subset_coreU e p hy⟩

theorem eqvGen_support {X : Type} {r : X → X → Prop} {U : Set X}
    (hs : ∀ x y, r x y → x ∈ U ∧ y ∈ U) {x y : X} (h : Relation.EqvGen r x y) :
    x = y ∨ x ∈ U ∧ y ∈ U := by
  induction h with
  | rel x y h => exact Or.inr (hs x y h)
  | refl => exact Or.inl rfl
  | symm x y _ ih => exact ih.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩)
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with rfl | ih1
    · exact ih2
    rcases ih2 with rfl | ih2
    · exact Or.inr ih1
    exact Or.inr ⟨ih1.1, ih2.2⟩

def coreBase : ↥coreK := ⟨(0,0,0), by change (0 : ℝ) ∈ Icc (-1 : ℝ) 2 ∧ ‖(0 : ℂ)‖ ≤ 3; norm_num⟩
def extendCore {Y : Type} (f : ↥coreK → Y) (x : Ambient) : Y := by
  classical
  exact if hx : x ∈ coreK then f ⟨x,hx⟩ else f coreBase

theorem extendCore_apply {Y : Type} (f : ↥coreK → Y) (x : ↥coreK) : extendCore f x = f x := by
  simp [extendCore, x.property]

theorem rel_of_pi_eq {Q : Type} [MetricSpace Q] (π : Ambient → Q) (hπ : IsStepOneMap P π)
    {x y : Ambient} (h : π x = π y) : AmbientMinusRel P θ x y := by
  rcases (hπ.2.2.2 x y).1 h with rfl | h
  · exact .refl _
  · exact .rel _ _ (Or.inl h)

theorem rel_of_disk_eq {Q X₂ : Type} [MetricSpace Q] [TopologicalSpace X₂]
    (π : Ambient → Q) (hπ : IsStepOneMap P π) (α₂ : ↥(π '' coreK) → X₂)
    (h₂ : IsDiskQuotient P θ π α₂) (x y : ↥coreK)
    (h : α₂ (restrictPiece π coreK x) = α₂ (restrictPiece π coreK y)) :
    AmbientMinusRel P θ x y := by
  rcases (h₂.2.2 _ _).1 h with h | ⟨e,p,hp,⟨d,hd,hdx⟩,⟨b,hb,hby⟩⟩
  · exact rel_of_pi_eq π hπ (congrArg Subtype.val h)
  · exact .trans _ _ _ (rel_of_pi_eq π hπ hdx.symm)
      (.trans _ _ _ (.rel _ _ (Or.inr (Or.inl ⟨e,p,hp,hd,hb⟩))) (rel_of_pi_eq π hπ hby))

theorem composite_eq_imp_rel {Q X₂ Y : Type} [MetricSpace Q] [TopologicalSpace X₂] [TopologicalSpace Y]
    (π : Ambient → Q) (hπ : IsStepOneMap P π) (α₂ : ↥(π '' coreK) → X₂)
    (h₂ : IsDiskQuotient P θ π α₂) (α₃ : X₂ → Y) (h₃ : IsHoleQuotient P π α₂ α₃)
    (x y : ↥coreK) (h : α₃ (α₂ (restrictPiece π coreK x)) = α₃ (α₂ (restrictPiece π coreK y))) :
    AmbientMinusRel P θ x y := by
  rcases (h₃.2.2 _ _).1 h with h | ⟨e,p,hp,⟨u,⟨a,ha,hau⟩,hu⟩,⟨v,⟨b,hb,hbv⟩,hv⟩⟩
  · exact rel_of_disk_eq π hπ α₂ h₂ x y h
  · let a' : ↥coreK := ⟨a, coreU_subset_coreK (closedHole_subset_coreU e p ha)⟩
    let b' : ↥coreK := ⟨b, coreU_subset_coreK (closedHole_subset_coreU e p hb)⟩
    have hau' : restrictPiece π coreK a' = u := Subtype.ext hau
    have hbv' : restrictPiece π coreK b' = v := Subtype.ext hbv
    have hx : AmbientMinusRel P θ x a := rel_of_disk_eq π hπ α₂ h₂ x a' (by rw [hau']; exact hu.symm)
    have hy : AmbientMinusRel P θ b y := rel_of_disk_eq π hπ α₂ h₂ b' y (by rw [hbv']; exact hv)
    exact .trans _ _ _ hx (.trans _ _ _ (.rel _ _ (Or.inr (Or.inr ⟨e,p,hp,ha,hb⟩))) hy)

theorem composite_constant_gen {Q X₂ Y : Type} [MetricSpace Q] [TopologicalSpace X₂] [TopologicalSpace Y]
    (π : Ambient → Q) (hπ : IsStepOneMap P π) (α₂ : ↥(π '' coreK) → X₂)
    (h₂ : IsDiskQuotient P θ π α₂) (α₃ : X₂ → Y) (h₃ : IsHoleQuotient P π α₂ α₃)
    (x y : ↥coreK) (h : AmbientMinusGen P θ x y) :
    α₃ (α₂ (restrictPiece π coreK x)) = α₃ (α₂ (restrictPiece π coreK y)) := by
  rcases h with h | ⟨e,p,hp,hx,hy⟩ | ⟨e,p,hp,hx,hy⟩
  · apply congrArg (α₃ ∘ α₂)
    apply Subtype.ext
    exact (hπ.2.2.2 _ _).2 (Or.inr h)
  · apply congrArg α₃
    exact (h₂.2.2 _ _).2 (Or.inr ⟨e,p,hp,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩)
  · exact (h₃.2.2 _ _).2 (Or.inr ⟨e,p,hp,
      ⟨restrictPiece π coreK x,⟨x,hx,rfl⟩,rfl⟩,⟨restrictPiece π coreK y,⟨y,hy,rfl⟩,rfl⟩⟩)

theorem idealAmbientRelation_holds : idealAmbientRelationTarget := by
  intro P hP hn ρ ε κ W θ hρ hF
  have hs := fun x y => @minusGen_support P θ ρ ε κ W hn hρ hF x y
  refine ⟨fun x y h hne => (eqvGen_support hs h).resolve_left hne, ?_⟩
  intro Q _ π hπ X₂ _ α₂ h₂ Y _ α₃ h₃ x y
  refine ⟨composite_eq_imp_rel π hπ α₂ h₂ α₃ h₃ x y, ?_⟩
  intro h
  let F : ↥coreK → Y := α₃ ∘ α₂ ∘ restrictPiece π coreK
  have he : ∀ a b, AmbientMinusGen P θ a b → extendCore F a = extendCore F b := by
    intro a b hab
    have hh := hs a b hab
    let a' : ↥coreK := ⟨a, coreU_subset_coreK hh.1⟩
    let b' : ↥coreK := ⟨b, coreU_subset_coreK hh.2⟩
    rw [show a = (a' : Ambient) from rfl, show b = (b' : Ambient) from rfl,
      extendCore_apply, extendCore_apply]
    exact composite_constant_gen π hπ α₂ h₂ α₃ h₃ a' b' hab
  have hall : ∀ a b, AmbientMinusRel P θ a b → extendCore F a = extendCore F b := by
    intro a b hab
    induction hab with
    | rel a b hab => exact he a b hab
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  simpa only [extendCore_apply, F, Function.comp_apply] using hall x y h
end Poincare4D.IdealWholeModel
