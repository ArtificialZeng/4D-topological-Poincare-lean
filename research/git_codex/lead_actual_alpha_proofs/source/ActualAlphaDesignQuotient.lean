import ActualAlphaRepresentatives
import Mathlib.Topology.Maps.Proper.Basic
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAlphaDesign
open Set Topology
open Poincare4D.IdealDesign (Step)
open Poincare4D.IdealHandleModel
variable {S : CantorTreeCode} {θ : List Bool → List Step → ℝ × ℝ → ℝ}

/-- Descent of the selected alpha quotient through the seam-inclusive Wh quotient. -/
theorem exists_design_descent (hA : AdmissibleDesign (pathDesignOf S) θ)
    {Y : Type} [MetricSpace Y] (q : Handle → Y) (hq : IsAlphaQuotient S θ q) :
    ∃ f : DesignSpace S → Y, IsQuotientMap f ∧ IsProperMap f ∧
      (∀ a : ↥(designCarrier S), f (designProjection S a) = q (a : Handle)) ∧
      (∀ a b : ↥(designCarrier S), f (designProjection S a) = f (designProjection S b) ↔
        HandleAlphaRel (pathDesignOf S) θ (a : Handle) (b : Handle)) := by
  let g : ↥(designCarrier S) → Y := fun a => q a
  have hgconst : ∀ a b, designWhGen S a b → g a = g b :=
    fun a b h => (hq.2 a b).2 (designWhGen_imp_alpha hA h)
  let f : DesignSpace S → Y := Quot.lift g hgconst
  have hf : Continuous f := continuous_quot_lift hgconst (hq.1.continuous.comp continuous_subtype_val)
  have hp : IsQuotientMap (designProjection S) := isQuotientMap_quot_mk
  have hgproper : IsProperMap g :=
    ((idealTheorem81_holds (pathDesignOf S) θ hA).2.2 q hq).1.restrict (designCarrier_closed S)
  have hgsurj : Function.Surjective g := by
    rw [← range_eq_univ]
    exact carrier_quotient_range hA q hq
  have hgquot : IsQuotientMap g := hgproper.isClosedMap.isQuotientMap hgproper.continuous hgsurj
  have hcomp : f ∘ designProjection S = g := rfl
  have hfquot : IsQuotientMap f := IsQuotientMap.of_comp hp.continuous hf (hcomp ▸ hgquot)
  have hfproper : IsProperMap f :=
    isProperMap_of_comp_of_surj hp.continuous hf (hcomp ▸ hgproper) hp.surjective
  refine ⟨f,hfquot,hfproper,fun _ => rfl,?_⟩
  intro a b
  exact hq.2 a b

theorem actualAlphaDesignQuotient_holds : actualAlphaDesignQuotientTarget := by
  intro T hT S hS θ hA Y _ q hq
  exact ⟨protected_mem_carrier S,carrier_quotient_range hA q hq,exists_design_descent hA q hq⟩

end Poincare4D.ActualAlphaDesign
