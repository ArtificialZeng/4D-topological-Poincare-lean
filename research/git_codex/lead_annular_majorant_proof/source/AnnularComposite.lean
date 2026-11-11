import IdealFirstFactorOpen
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Topology Metric
open Poincare4D.IdealDesign Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel
variable {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

theorem imageMajorant_comp (f : X → Y) (g : Y → Z) (U A : Set X) (B : Set Y)
    (h₁ : MajorantNearHomeomorphismRel (imageRestriction f U) (Subtype.val ⁻¹' A))
    (h₂ : MajorantNearHomeomorphismRel (imageRestriction g (f '' U)) (Subtype.val ⁻¹' B))
    (hm : ∀ x ∈ A, f x ∈ B) :
    MajorantNearHomeomorphismRel (imageRestriction (g ∘ f) U) (Subtype.val ⁻¹' A) := by
  have hsub : imageRestriction f U '' (Subtype.val ⁻¹' A) ⊆ Subtype.val ⁻¹' B := by
    rintro _ ⟨x,hx,rfl⟩
    exact hm x hx
  have hc := majorant_comp (imageRestriction f U) (imageRestriction g (f '' U))
    (majorant_continuous h₁) (majorant_continuous h₂) (Subtype.val ⁻¹' A) h₁ (majorant_mono _ hsub h₂)
  have heq : g '' (f '' U) = (g ∘ f) '' U := image_image g f U
  intro η hη hp
  obtain ⟨e,he,hfix⟩ := hc η hη hp
  refine ⟨e.trans (Homeomorph.setCongr heq),he,fun x hx => ?_⟩
  apply Subtype.ext
  change (e x).val = g (f x)
  exact congrArg Subtype.val (hfix x hx)

theorem coreComposite_annular {P θ} (M : AlphaCoreModel P θ)
    (hs : idealStepThreeTarget) (hA : AdmissibleDesign P θ) :
    MajorantNearHomeomorphismRel (imageRestriction M.F coreAnnulus) (Subtype.val ⁻¹' coreFixed) := by
  have h12 := imageMajorant_comp (firstMap M) M.α₂ coreAnnulus coreFixed (firstMap M '' coreFixed)
    (stepOne_annular M hA) (stepTwo_annular M hA) (fun x hx => ⟨x,hx,rfl⟩)
  apply imageMajorant_comp (M.α₂ ∘ firstMap M) M.α₃ coreAnnulus coreFixed
    (M.α₂ '' (firstMap M '' coreFixed)) h12 ?_ (fun x hx => ⟨firstMap M x,⟨x,hx,rfl⟩,rfl⟩)
  have hu : (M.α₂ ∘ firstMap M) '' coreAnnulus = secondOpen M := (image_image M.α₂ (firstMap M) coreAnnulus).symm
  rw [hu]
  exact stepThree_annular M hs hA

theorem majorant_postcompose (q : X → Y) (e : Y ≃ₜ Z) (A : Set X)
    (hq : MajorantNearHomeomorphismRel q A) : MajorantNearHomeomorphismRel (e ∘ q) A := by
  intro η hη hp
  obtain ⟨δ,hδ,hpδ,hctrl⟩ := continuous_error_control q (majorant_continuous hq) e e.continuous η hη hp
  obtain ⟨h,he,hfix⟩ := hq δ hδ hpδ
  exact ⟨h.trans e,fun x => hctrl x (h x) (he x),fun x hx => congrArg e (hfix x hx)⟩

theorem majorant_of_same_fibres (q : X → Y) (f : X → Z)
    (hq : IsQuotientMap q) (hf : IsQuotientMap f) (hk : ∀ x y, q x = q y ↔ f x = f y)
    (A : Set X) (ha : MajorantNearHomeomorphismRel q A) : MajorantNearHomeomorphismRel f A := by
  obtain ⟨e,he⟩ := quotient_comparison q f hq hf hk
  have hcomp : e ∘ q = f := funext he
  simpa only [hcomp] using majorant_postcompose q e A ha
end Poincare4D.AnnularLayers
