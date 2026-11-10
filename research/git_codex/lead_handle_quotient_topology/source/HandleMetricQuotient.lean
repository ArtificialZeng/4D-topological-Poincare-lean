import HandleCompactRelation
import Mathlib.Topology.LocalAtTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Topology
open Poincare4D.IdealDesign
open Poincare4D.IdealWholeModel

section Restriction
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (q : X → Y) (U : Set X)

def restrictionDomainHomeo (hsat : q ⁻¹' (q '' U) = U) : ↥U ≃ₜ ↥(q ⁻¹' (q '' U)) :=
  Homeomorph.setCongr hsat.symm

theorem imageRestriction_factor (hsat : q ⁻¹' (q '' U) = U) :
    imageRestriction q U = (q '' U).restrictPreimage q ∘ restrictionDomainHomeo q U hsat := by
  funext x; apply Subtype.ext; rfl

theorem open_image_saturated (hq : IsQuotientMap q) (hU : IsOpen U)
    (hsat : q ⁻¹' (q '' U) = U) : IsOpen (q '' U) := by
  apply hq.isCoinducing.isOpen_preimage.mp
  rwa [hsat]

theorem quotient_imageRestriction (hq : IsQuotientMap q) (hU : IsOpen U)
    (hsat : q ⁻¹' (q '' U) = U) : IsQuotientMap (imageRestriction q U) := by
  rw [imageRestriction_factor q U hsat]
  exact (hq.restrictPreimage_isOpen (open_image_saturated q U hq hU hsat)).comp
    (restrictionDomainHomeo q U hsat).isQuotientMap

theorem proper_imageRestriction (hq : IsProperMap q)
    (hsat : q ⁻¹' (q '' U) = U) : IsProperMap (imageRestriction q U) := by
  rw [imageRestriction_factor q U hsat]
  exact (hq.restrictPreimage _).comp (restrictionDomainHomeo q U hsat).isProperMap
end Restriction

variable {P : List Bool → Set (List Step)} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
abbrev CompactHandleQuotient (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) := Quot (compactHandleRel P θ)

theorem exists_compact_quotient (hA : AdmissibleDesign P θ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (q : ClosedHandle → Y), IsQuotientMap q ∧
      (∀ x y, q x = q y ↔ compactHandleRel P θ x y) ∧ IsProperMap q := by
  let q : ClosedHandle → CompactHandleQuotient P θ := Quot.mk _
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  have hk : ∀ x y, q x = q y ↔ compactHandleRel P θ x y := by
    intro x y
    exact ⟨fun h => (compact_rel_eqvGen hA x y).1 (Quot.eqvGen_exact h),
      fun h => Quot.eqvGen_sound (.rel _ _ h)⟩
  have hR : IsCompact (coreKernel q univ) := by
    convert compact_compactHandleRel hA using 1
    ext z
    simp only [coreKernel,mem_setOf_eq,mem_univ,true_and]
    exact hk _ _
  have hs : ∀ x y, q x = q y → x ≠ y → x ∈ (univ : Set ClosedHandle) ∧ y ∈ univ :=
    fun _ _ _ _ => ⟨mem_univ _,mem_univ _⟩
  haveI : TopologicalSpace.MetrizableSpace (CompactHandleQuotient P θ) :=
    supported_metrizable q hq isCompact_univ hR hs
  letI : MetricSpace (CompactHandleQuotient P θ) := TopologicalSpace.metrizableSpaceMetric _
  have hc := supported_closed q hq hR hs
  refine ⟨CompactHandleQuotient P θ,inferInstance,q,hq,hk,?_⟩
  exact isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hq.continuous,hc,supported_fibres q hq isCompact_univ hs⟩

theorem exists_handle_metric_quotient (hA : AdmissibleDesign P θ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (q : Handle → Y),
      IsHandleAlphaQuotient P θ q ∧ IsProperMap q := by
  obtain ⟨Y,mY,q,hq,hk,hproper⟩ := exists_compact_quotient hA
  have hs : q ⁻¹' (q '' retainedClosed) = retainedClosed := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact (compact_retained_invariant hA ((hk y x).1 he)).1 hy
    · intro hx; exact ⟨x,hx,rfl⟩
  have hU : IsOpen retainedClosed :=
    isOpen_lt ((continuous_snd.comp continuous_subtype_val).norm) continuous_const
  let f : Handle → ↥(q '' retainedClosed) := imageRestriction q retainedClosed ∘ retainedHomeo
  have hf : IsQuotientMap f := (quotient_imageRestriction q retainedClosed hq hU hs).comp retainedHomeo.isQuotientMap
  have hp : IsProperMap f := (proper_imageRestriction q retainedClosed hproper hs).comp retainedHomeo.isProperMap
  refine ⟨↥(q '' retainedClosed),inferInstance,f,⟨hf,?_⟩,hp⟩
  intro x y
  change (⟨q (intoClosed x),_⟩ : ↥(q '' retainedClosed)) = ⟨q (intoClosed y),_⟩ ↔ _
  rw [Subtype.ext_iff,hk,compact_rel_on_handle hA]

theorem handle_quotient_proper (hA : AdmissibleDesign P θ)
    {Y : Type} [MetricSpace Y] (q : Handle → Y) (hq : IsHandleAlphaQuotient P θ q) : IsProperMap q := by
  obtain ⟨Z,mZ,f,hf,hp⟩ := exists_handle_metric_quotient hA
  obtain ⟨e,he⟩ := quotient_comparison f q hf.1 hq.1 (fun x y => (hf.2 x y).trans (hq.2 x y).symm)
  have heq : q = e ∘ f := funext fun x => (he x).symm
  rw [heq]
  exact e.isProperMap.comp hp

end Poincare4D.IdealHandleModel
