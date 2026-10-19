import Poincare4D.CircleGeneratorIndex
import Poincare4D.PuncturedNormalWinding

/-! Actual positive circle generator and the action of based circle maps.
The native winding is used directly, with no chosen cyclic isomorphism sign. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CircleHomologyWinding
open DifferentialGeometry.Topology TwoKinkFundamentalGroup
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def positiveClass : FundamentalGroup loopCircle 0 :=
  FundamentalGroup.fromPath ⟦standardCircleLoop⟧

theorem winding_positiveClass : AddCircle.windingNumber positiveClass=1 := by
  have he : standardCircleLoop=AddCircle.zsmulLoop (1:ℝ) 0 1 := by
    ext t
    change ((t:ℝ):loopCircle)=(((1:ℤ) • ((t:ℝ)*1)+0:ℝ):loopCircle)
    simp
  rw [positiveClass,he]
  exact AddCircle.windingNumber_zsmulLoop 0 1

theorem positiveClass_power (a : FundamentalGroup loopCircle 0) :
    a=positiveClass^(AddCircle.windingNumber a) := by
  apply (AddCircle.windingNumberIso (0:loopCircle)).injective
  have hg : AddCircle.windingNumberIso (0:loopCircle) positiveClass=Multiplicative.ofAdd (1:ℤ) := by
    apply Multiplicative.toAdd.injective
    exact winding_positiveClass
  rw [map_zpow,hg,←ofAdd_zsmul,zsmul_eq_mul,mul_one]
  rfl

def basedWinding (ρ : C(loopCircle,loopCircle)) (hρ : ρ 0=0) : ℤ :=
  AddCircle.windingNumber (FundamentalGroup.mapOfEq ρ hρ positiveClass)

theorem map_positiveClass (ρ : C(loopCircle,loopCircle)) (hρ : ρ 0=0) :
    FundamentalGroup.mapOfEq ρ hρ positiveClass=positiveClass^(basedWinding ρ hρ) :=
  positiveClass_power _

theorem mapOfEq_action (ρ : C(loopCircle,loopCircle)) (hρ : ρ 0=0)
    (a : FundamentalGroup loopCircle 0) :
    FundamentalGroup.mapOfEq ρ hρ a=a^(basedWinding ρ hρ) := by
  have ha:=positiveClass_power a
  calc
    FundamentalGroup.mapOfEq ρ hρ a=
        FundamentalGroup.mapOfEq ρ hρ (positiveClass^(AddCircle.windingNumber a)) := congrArg _ ha
    _=(positiveClass^(basedWinding ρ hρ))^(AddCircle.windingNumber a) := by
      rw [map_zpow,map_positiveClass]
    _=(positiveClass^(AddCircle.windingNumber a))^(basedWinding ρ hρ) := by
      rw [←zpow_mul,←zpow_mul,mul_comm]
    _=a^(basedWinding ρ hρ) := by rw [←ha]

theorem windingNumber_cast {x y : loopCircle} (h : x=y) (a : FundamentalGroup loopCircle x) :
    AddCircle.windingNumber
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.cast a.asHom h.symm h.symm))=AddCircle.windingNumber a := by
  subst y
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

theorem basedWinding_eq_native (ρ : C(loopCircle,loopCircle)) (hρ : ρ 0=0) :
    basedWinding ρ hρ=
      AddCircle.windingNumber (FundamentalGroup.fromPath ⟦standardCircleLoop.map ρ.continuous⟧) := by
  unfold basedWinding
  rw [FundamentalGroup.mapOfEq_apply]
  exact windingNumber_cast hρ (FundamentalGroup.map ρ 0 positiveClass)

end Poincare4D.CircleHomologyWinding
