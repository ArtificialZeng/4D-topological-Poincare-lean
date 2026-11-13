import AmbientCoreAnnular
import AnnularMajorantTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Topology Metric
open Poincare4D.IdealDesign Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel
open Poincare4D.BingShrinking.Whitehead (Ambient)

def annularCore : Set ↥annularDomain := Subtype.val ⁻¹' coreK

def annularCoreSwap : ↥annularCore ≃ₜ ↥coreAnnulus := by
  let f : ↥annularCore → ↥coreAnnulus := fun x => ⟨⟨x.1.1,x.2⟩,x.1.2⟩
  let g : ↥coreAnnulus → ↥annularCore := fun x => ⟨⟨x.1.1,x.2⟩,x.1.2⟩
  exact { toFun := f
          invFun := g
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
          continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }

theorem annular_for_model {P θ} (M : AlphaCoreModel P θ) (hs : idealStepThreeTarget)
    (hA : AdmissibleDesign P θ) {Z : Type} [MetricSpace Z] (qa : Ambient → Z)
    (hq : IsAmbientMinusQuotient P θ qa) :
    MajorantNearHomeomorphismRel (imageRestriction qa annularDomain) (Subtype.val ⁻¹' coreUᶜ) := by
  have hcore := ambientCore_annular M hs hA qa hq
  obtain ⟨hP,hne,ρ,ε,κ,W,hρ,hF,hsep⟩ := hA
  have hA : AdmissibleDesign P θ := ⟨hP,hne,ρ,ε,κ,W,hρ,hF,hsep⟩
  have hsupport : ∀ x y, qa x = qa y → x ≠ y → x ∈ coreU ∧ y ∈ coreU := by
    intro x y he hn
    exact (idealAmbientRelation_holds P hP hne ρ ε κ W θ hρ hF).1 x y ((hq.2 _ _).1 he) hn
  have hqa := (minus_metric_result M hs hP hne hρ hF hsep qa hq).1
  have hsatD : qa ⁻¹' (qa '' annularDomain) = annularDomain := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact annularSaturation_holds P θ hA y x hy ((hq.2 _ _).1 he)
    · exact fun hx => ⟨x,hx,rfl⟩
  let q := imageRestriction qa annularDomain
  have hpq : IsProperMap q := imageRestriction_proper qa hqa _ hsatD
  let B : Set ↥annularDomain := Subtype.val ⁻¹' coreUᶜ
  have hK : IsClosed annularCore := isCompact_coreK.isClosed.preimage continuous_subtype_val
  have hB : IsClosed B := isOpen_coreU.isClosed_compl.preimage continuous_subtype_val
  have hcover : annularCore ∪ B = univ := by
    ext x
    constructor
    · exact fun _ => mem_univ _
    · intro _
      by_cases hx : (x : Ambient) ∈ coreU
      · exact Or.inl (coreU_subset_coreK hx)
      · exact Or.inr hx
  have satK : q ⁻¹' (q '' annularCore) = annularCore := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      by_cases hxy : (y : Ambient) = x
      · change (x : Ambient) ∈ coreK
        change (y : Ambient) ∈ coreK at hy
        exact hxy ▸ hy
      · exact coreU_subset_coreK (hsupport y x (congrArg Subtype.val he) hxy).2
    · exact fun hx => ⟨x,hx,rfl⟩
  have hinj : Set.InjOn q B := by
    intro x hx y hy he
    by_contra hn
    have hxy : (x : Ambient) ≠ y := fun he => hn (Subtype.ext he)
    exact hx (hsupport x y (congrArg Subtype.val he) hxy).1
  apply majorant_closed_extension q hpq (imageRestriction_surj _ _) annularCore B hK hB hcover satK hinj
  let q₀ := imageRestriction (qa ∘ Subtype.val : ↥coreK → Z) coreAnnulus
  have hp₀ : IsProperMap q₀ := by
    letI : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
    apply imageRestriction_proper _ (hq.1.continuous.comp continuous_subtype_val).isProperMap
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact annularSaturation_holds P θ hA y x hy ((hq.2 _ _).1 he)
    · exact fun hx => ⟨x,hx,rfl⟩
  have hp₁ := hp₀.comp annularCoreSwap.isProperMap
  have hp₂ := imageRestriction_proper q hpq annularCore satK
  have hs₁ : Function.Surjective (q₀ ∘ annularCoreSwap) :=
    (imageRestriction_surj _ _).comp annularCoreSwap.surjective
  apply majorant_of_same_fibres (q₀ ∘ annularCoreSwap) (imageRestriction q annularCore)
    (hp₁.isClosedMap.isQuotientMap hp₁.continuous hs₁)
    (hp₂.isClosedMap.isQuotientMap hp₂.continuous (imageRestriction_surj _ _)) ?_
    (Subtype.val ⁻¹' B) (majorant_precompose q₀ annularCoreSwap _ hcore)
  intro x y
  constructor
  · intro he
    have he0 := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext he0)
  · intro he
    exact Subtype.ext (congrArg (fun z => z.1.1) he)
end Poincare4D.AnnularLayers

namespace Poincare4D.IdealHandleModel
open Poincare4D.IdealDesign Poincare4D.IdealWholeModel

theorem annularMajorant_holds : annularMajorantTarget := by
  intro hs P θ hA Z mZ qa hq
  obtain ⟨hP,hne,ρ,ε,κ,W,hρ,hF,hsep⟩ := hA
  obtain ⟨M⟩ := exists_alphaCoreModel hP hne hρ hF
  exact Poincare4D.AnnularLayers.annular_for_model M hs ⟨hP,hne,ρ,ε,κ,W,hρ,hF,hsep⟩ qa hq
end Poincare4D.IdealHandleModel
