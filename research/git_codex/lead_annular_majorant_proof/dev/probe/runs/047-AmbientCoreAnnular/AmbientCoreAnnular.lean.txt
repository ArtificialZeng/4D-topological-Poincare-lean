import ClosedExtension
import IdealAmbientLocalization
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Topology Metric
open Poincare4D.IdealDesign Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel
open Poincare4D.BingShrinking.Whitehead (Ambient)

theorem ambientCore_annular {P θ} (M : AlphaCoreModel P θ) (hs : idealStepThreeTarget)
    (hA : AdmissibleDesign P θ) {Z : Type} [MetricSpace Z] (qa : Ambient → Z)
    (hq : IsAmbientMinusQuotient P θ qa) :
    MajorantNearHomeomorphismRel (imageRestriction (qa ∘ Subtype.val : ↥coreK → Z) coreAnnulus)
      (Subtype.val ⁻¹' coreFixed) := by
  letI : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  have hpM := imageRestriction_proper M.F M.continuous_F.isProperMap coreAnnulus (model_annular_saturated M hA)
  let f : ↥coreK → Z := qa ∘ Subtype.val
  have hcf : Continuous f := hq.1.continuous.comp continuous_subtype_val
  have hsat : f ⁻¹' (f '' coreAnnulus) = coreAnnulus := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact annularSaturation_holds P θ hA y x hy ((hq.2 _ _).1 he)
    · exact fun hx => ⟨x,hx,rfl⟩
  have hpf := imageRestriction_proper f hcf.isProperMap coreAnnulus hsat
  apply majorant_of_same_fibres (imageRestriction M.F coreAnnulus) (imageRestriction f coreAnnulus)
    (hpM.isClosedMap.isQuotientMap hpM.continuous (imageRestriction_surj _ _))
    (hpf.isClosedMap.isQuotientMap hpf.continuous (imageRestriction_surj _ _)) ?_
    (Subtype.val ⁻¹' coreFixed) (coreComposite_annular M hs hA)
  obtain ⟨hP,hne,ρ,ε,κ,W,hρ,hF,hsep⟩ := hA
  intro x y
  constructor
  · intro he
    apply Subtype.ext
    exact (hq.2 _ _).2 ((M.fibres hP hne hρ hF _ _).1 (congrArg Subtype.val he))
  · intro he
    apply Subtype.ext
    exact (M.fibres hP hne hρ hF _ _).2 ((hq.2 _ _).1 (congrArg Subtype.val he))
end Poincare4D.AnnularLayers
