import UnitSelfPairTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapSelfPairPreservation
open ActualIntegerFrequencyTwistPatch ClosedBoundaryTwistPatch

theorem unitSelfModelZeroTarget_holds : unitSelfModelZeroTarget := by
  intro m ⟨u,v⟩ hX hY
  change amplitude v*Real.sin (angle_m m u)=0 at hX
  change -amplitude v*Real.sin (angle_m m u)/2+v*amplitude v*(1-Real.cos (angle_m m u))=0 at hY
  by_cases hv : v=0
  · subst v
    simpa only [straightBaseline,Prod.fst,Prod.snd] using multi_bottom m u
  have hp : v*(amplitude v*(1-Real.cos (angle_m m u)))=0 := by nlinarith [hX,hY]
  have hz := (mul_eq_zero.mp hp).resolve_left hv
  have hthird : amplitude v*(Real.cos (angle_m m u)-1)=0 := by nlinarith [hz]
  ext i
  fin_cases i
  · rfl
  · exact hX
  · change v+amplitude v*(Real.cos (angle_m m u)-1)=v
    rw [hthird,add_zero]
  · exact hY
end Poincare4D.ActualUnitCapSelfPairPreservation
#print axioms Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfModelZeroTarget_holds
