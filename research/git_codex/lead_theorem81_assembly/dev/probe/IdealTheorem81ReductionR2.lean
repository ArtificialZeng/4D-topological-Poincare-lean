import IdealTheorem81ReductionR2Target
import IdealHandleSanity
import QuotientComparison
import Mathlib.Topology.Compactness.LocallyCompact

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Topology
open Poincare4D.IdealDesign
open Poincare4D.IdealWholeModel
open Poincare4D.BingShrinking.Whitehead (Ambient)

/-- The literal chart, corestricted to its proved image. -/
def annularChartHomeomorph : Annular ≃ₜ ↥annularImage := by
  let j : Annular → ↥annularImage := fun x => ⟨chart x,by rw [← chart_range]; exact mem_range_self x⟩
  have hj : Function.Bijective j := by
    constructor
    · intro x y hxy
      exact chart_injective (congrArg Subtype.val hxy)
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx⟩ := chart_range.symm ▸ hy
      exact ⟨x,Subtype.ext hx⟩
  exact (Equiv.ofBijective j hj).toHomeomorphOfContinuousOpen
    (continuous_chart.subtype_mk _) (isOpenMap_chart.subtype_mk _)

theorem chart_homeomorph_apply (x : Annular) : (annularChartHomeomorph x : Handle) = chart x := rfl

theorem chart_homeomorph_inverse (x : ↥annularImage) : chart (annularChartHomeomorph.symm x) = x :=
  congrArg Subtype.val (annularChartHomeomorph.apply_symm_apply x)

theorem protected_chart_outside_core (x : Annular) (hx : chart x ∈ protectedCollar) :
    (x : Ambient) ∉ coreU := by
  intro hu
  have hc : (7/2 : ℝ) ≤ ‖(x : Ambient).2.2‖ := hx
  linarith [hu.2]

theorem majorant_rel_mono {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {q : X → Y} {A B : Set X} (h : MajorantNearHomeomorphismRel q A) (hBA : B ⊆ A) :
    MajorantNearHomeomorphismRel q B := by
  intro η hη hp
  obtain ⟨e,he,hfix⟩ := h η hη hp
  exact ⟨e,he,fun x hx => hfix x (hBA hx)⟩

theorem locallyCompact_handle : LocallyCompactSpace Handle := by
  have hC : IsClosed {z : ℂ × ℂ | ‖z.1‖ ≤ (4 : ℝ)} := isClosed_le continuous_fst.norm continuous_const
  have hO : IsOpen {z : ℂ × ℂ | ‖z.2‖ < (4 : ℝ)} := isOpen_lt continuous_snd.norm continuous_const
  have hL : IsLocallyClosed handleSet := hC.isLocallyClosed.inter hO.isLocallyClosed
  exact hL.locallyCompactSpace

theorem canonical_handle_spec (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) :
    IsHandleAlphaQuotient P θ (handleAlphaProjection P θ) :=
  ⟨isQuotientMap_quot_mk,fun _ _ => ⟨Quot.eqvGen_exact,Quot.eqvGen_sound⟩⟩

theorem idealTheorem81ReductionR2_holds : idealTheorem81ReductionR2Target := by
  intro hS hR hL _ hFlat hT _ hAnn hTransport hGlue hComplete P θ hadm
  obtain ⟨hP,hn,ρ,ε,κ,W,hρ,hF,hsep⟩ := hadm
  have hadm : AdmissibleDesign P θ := ⟨hP,hn,ρ,ε,κ,W,hρ,hF,hsep⟩
  obtain ⟨Z,mZ,qa,hqa⟩ := (hL hS P hP hn ρ ε κ W θ hρ hF hsep).1
  have hAnnA := hAnn hS P θ hadm qa hqa
  have ht := hT hR P θ hadm
  haveI : LocallyCompactSpace Annular := isOpen_annularDomain.locallyCompactSpace
  haveI : LocallyCompactSpace Handle := locallyCompact_handle
  have hall : ∀ {Y : Type} [MetricSpace Y] (q : Handle → Y), IsHandleAlphaQuotient P θ q →
      IsProperMap q ∧ MajorantNearHomeomorphismRel q protectedCollar := by
    intro Y _ q hq
    obtain ⟨hpr,⟨y₀,hfib⟩,hV,hsat,hCol,hColQ,hColI,hcomp⟩ := ht.2 q hq
    obtain ⟨e,he⟩ := hcomp qa hqa
    have htrans := hTransport (imageRestriction qa annularDomain) annularChartHomeomorph.symm e
      (Subtype.val ⁻¹' coreUᶜ) hAnnA
    have heq : (fun x : ↥annularImage => e (imageRestriction qa annularDomain
        (annularChartHomeomorph.symm x))) = imageRestriction q annularImage := by
      funext x
      apply Subtype.ext
      have hh := he (annularChartHomeomorph.symm x)
      rw [chart_homeomorph_inverse] at hh
      exact hh
    rw [heq] at htrans
    have hrel : MajorantNearHomeomorphismRel (imageRestriction q annularImage)
        (Subtype.val ⁻¹' protectedCollar) := majorant_rel_mono htrans (by
      intro x hx
      apply protected_chart_outside_core
      rw [chart_homeomorph_inverse]
      exact hx)
    have hpunc := hGlue q hpr hq.1 y₀ hfib hV hsat hCol hColQ hColI hrel
    exact ⟨hpr,hComplete q hpr hq.1 typeIII protectedCollar y₀ hfib hFlat
      protectedCollar_closed typeIII_disjoint_protectedCollar hpunc⟩
  obtain ⟨Y,mY,q,hq⟩ := ht.1
  obtain ⟨h,_,hfix⟩ := (hall q hq).2 (fun _ => 1) continuous_const (fun _ => by norm_num)
  have hcan := canonical_handle_spec P θ
  obtain ⟨e,he⟩ := quotient_comparison q (handleAlphaProjection P θ) hq.1 hcan.1 (by
    intro x y
    exact (hq.2 x y).trans (hcan.2 x y).symm)
  refine ⟨⟨Y,mY,q,hq⟩,⟨h.trans e,?_⟩,fun q' hq' => hall q' hq'⟩
  intro x hx
  change e (h x) = handleAlphaProjection P θ x
  rw [hfix x hx,he]
end Poincare4D.IdealHandleModel
