import IdealHandleTargets
import IdealHandleRelationSanity
noncomputable section
set_option autoImplicit false
open Set Topology
open Poincare4D.IdealDesign
open Poincare4D.IdealWholeModel
open Poincare4D.IdealHandleModel
open Poincare4D.BingShrinking.Whitehead (Ambient)
namespace Poincare4D.IdealHandleModel
variable (P : List Bool → Set (List Step))
  (θ : List Bool → List Step → ℝ × ℝ → ℝ)

-- Exact kernel classification; argument adapted from the independent review scratch.
theorem class_shape {x y : Handle} (h : HandleAlphaRel P θ x y) :
    x = y ∨ HandleMinusGen P θ x y ∨ (x ∈ typeIII ∧ y ∈ typeIII) := by
  change Relation.EqvGen (HandleAlphaGen P θ) x y at h
  induction h with
  | rel x y h => exact Or.inr h
  | refl x => exact Or.inl rfl
  | symm x y h ih =>
    rcases ih with h | ⟨X,Y,hXY,hx,hy⟩ | ⟨hx,hy⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl ⟨Y,X,Relation.EqvGen.symm _ _ hXY,hy,hx⟩)
    · exact Or.inr (Or.inr ⟨hy,hx⟩)
  | trans x y z hxy hyz ihxy ihyz =>
    rcases ihxy with rfl | ⟨X,Y,hXY,rfl,rfl⟩ | ⟨hx,hy⟩
    · exact ihyz
    · rcases ihyz with hz | ⟨Y',Z,hYZ,he,rfl⟩ | ⟨hy,hz⟩
      · exact Or.inr (Or.inl ⟨X,Y,hXY,rfl,hz.symm⟩)
      · have heq := chart_injective he
        subst Y'
        exact Or.inr (Or.inl ⟨X,Z,Relation.EqvGen.trans _ _ _ hXY hYZ,rfl,rfl⟩)
      · exact False.elim (Set.disjoint_left.1 typeIII_disjoint_chart hy (mem_range_self Y))
    · rcases ihyz with rfl | ⟨Y,Z,hYZ,he,rfl⟩ | ⟨hy',hz⟩
      · exact Or.inr (Or.inr ⟨hx,hy⟩)
      · exact False.elim (Set.disjoint_left.1 typeIII_disjoint_chart hy ⟨Y,he.symm⟩)
      · exact Or.inr (Or.inr ⟨hx,hz⟩)

theorem annular_relation_exact (X Y : Annular) :
    HandleAlphaRel P θ (chart X) (chart Y) ↔ AmbientMinusRel P θ (X : Ambient) (Y : Ambient) := by
  constructor
  · intro h
    rcases class_shape P θ h with he | ⟨X',Y',hXY,hX,hY⟩ | ⟨hx,hy⟩
    · have heq := chart_injective he
      subst Y
      exact Relation.EqvGen.refl _
    · have hXX := chart_injective hX
      have hYY := chart_injective hY
      simpa [← hXX,← hYY] using hXY
    · exact False.elim (Set.disjoint_left.1 typeIII_disjoint_chart hx (mem_range_self X))
  · intro h
    exact Relation.EqvGen.rel _ _ (Or.inl ⟨X,Y,h,rfl,rfl⟩)

-- What c1 actually supplies for collar singleton fibres.
theorem collar_singleton_of_support
    (hs : ∀ X Y : Ambient, AmbientMinusRel P θ X Y → X ≠ Y → X ∈ coreU ∧ Y ∈ coreU)
    {x y : Handle} (hx : x ∈ collarRegion) (h : HandleAlphaRel P θ x y) : x = y := by
  rcases class_shape P θ h with he | ⟨X,Y,hXY,rfl,rfl⟩ | ⟨hc,hy⟩
  · exact he
  · by_cases he : (X : Ambient) = (Y : Ambient)
    · exact congrArg chart (Subtype.ext he)
    · have hsmall := (hs X Y hXY he).1.2
      change ‖(X : Ambient).2.2‖ < 3 at hsmall
      change 3 < ‖(X : Ambient).2.2‖ at hx
      exact False.elim (lt_asymm hx hsmall)
  · change 3 < ‖(x : ℂ × ℂ).1‖ at hx
    exact False.elim (not_lt_of_ge hc.1 hx)

end Poincare4D.IdealHandleModel

namespace Poincare4D.IdealHandleModel
open Set Topology
open Poincare4D.IdealWholeModel
open Poincare4D.IdealDesign
open Poincare4D.BingShrinking.Whitehead (Ambient)

theorem canonical_handle_spec (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) :
    IsHandleAlphaQuotient P θ (handleAlphaProjection P θ) :=
  ⟨isQuotientMap_quot_mk, fun _ _ => ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩⟩

theorem annularImage_saturated (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ)
    {Y : Type} [TopologicalSpace Y] {q : Handle → Y} (hq : IsHandleAlphaQuotient P θ q) :
    q ⁻¹' (q '' annularImage) = annularImage := by
  ext y
  constructor
  · rintro ⟨x,hx,he⟩
    rcases class_shape P θ ((hq.2 x y).1 he) with rfl | ⟨X,Y,_,_,rfl⟩ | ⟨hc,_⟩
    · exact hx
    · rw [← chart_range]; exact mem_range_self Y
    · exact False.elim (Set.disjoint_left.1 typeIII_disjoint_chart hc (chart_range ▸ hx))
  · intro hy; exact ⟨y,hy,rfl⟩

theorem collarRegion_open : IsOpen collarRegion :=
  isOpen_lt continuous_const ((continuous_fst.comp continuous_subtype_val).norm)

theorem annularImage_open : IsOpen annularImage := by
  rw [← chart_range, ← image_univ]
  exact isOpenMap_chart _ isOpen_univ

end Poincare4D.IdealHandleModel
