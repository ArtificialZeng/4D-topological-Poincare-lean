import WordPieces
import Mathlib.Topology.LocalAtTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Topology
open Poincare4D.IdealHandleModel Poincare4D.IdealWholeModel
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

theorem imageRestriction_proper (q : X → Y) (hp : IsProperMap q)
    (U : Set X) (hsat : q ⁻¹' (q '' U) = U) : IsProperMap (imageRestriction q U) := by
  exact (hp.restrictPreimage (q '' U)).comp (Homeomorph.setCongr hsat.symm).isProperMap

def nestedImageHomeo (q : X → Y) (U K : Set X) (h : K ⊆ U) :
    ↥(imageRestriction q U '' (Subtype.val ⁻¹' K : Set ↥U)) ≃ₜ ↥(q '' K) := by
  let f : ↥(imageRestriction q U '' (Subtype.val ⁻¹' K : Set ↥U)) → ↥(q '' K) := fun y =>
    ⟨y.1.1,by
      rcases y.2 with ⟨x,hx,he⟩
      exact ⟨x.1,hx,congrArg Subtype.val he⟩⟩
  let g : ↥(q '' K) → ↥(imageRestriction q U '' (Subtype.val ⁻¹' K : Set ↥U)) := fun y =>
    ⟨⟨y.1,image_mono h y.2⟩,by
      rcases y.2 with ⟨x,hx,he⟩
      exact ⟨⟨x,h hx⟩,hx,Subtype.ext he⟩⟩
  exact { toFun := f
          invFun := g
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

theorem nested_approx (q : X → Y) (U K : Set X) (h : K ⊆ U) (A : Set X)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ e : ↥K ≃ₜ ↥(q '' K),
      (∀ x : ↥K, dist (q x) (e x : Y) < ε) ∧ ∀ x : ↥K, (x : X) ∈ A → (e x : Y) = q x) :
    ∀ ε : ℝ, 0 < ε → ∃ e : ↥(Subtype.val ⁻¹' K : Set ↥U) ≃ₜ
      ↥(imageRestriction q U '' (Subtype.val ⁻¹' K : Set ↥U)),
      (∀ x : ↥(Subtype.val ⁻¹' K : Set ↥U), dist (imageRestriction q U x) (e x : ↥(q '' U)) < ε) ∧
      ∀ x : ↥(Subtype.val ⁻¹' K : Set ↥U), (x : ↥U).1 ∈ A → (e x : ↥(q '' U)) = imageRestriction q U x := by
  intro ε hε
  obtain ⟨e,he,hfix⟩ := approx ε hε
  let s := nestedHomeo U K h
  let t := nestedImageHomeo q U K h
  refine ⟨(s.trans e).trans t.symm,fun x => he (s x),fun x hx => ?_⟩
  exact Subtype.ext (hfix (s x) hx)

theorem compact_nested (U K : Set X) (h : K ⊆ U) (hc : IsCompact K) :
    IsCompact (Subtype.val ⁻¹' K : Set ↥U) := by
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.1 hc
  exact isCompact_iff_compactSpace.2 (nestedHomeo U K h).symm.compactSpace

theorem majorant_mono (q : X → Y) {A B : Set X} (h : A ⊆ B)
    (hb : MajorantNearHomeomorphismRel q B) : MajorantNearHomeomorphismRel q A := by
  intro η hc hp
  obtain ⟨e,he,hfix⟩ := hb η hc hp
  exact ⟨e,he,fun x hx => hfix x (h hx)⟩
end Poincare4D.AnnularLayers
