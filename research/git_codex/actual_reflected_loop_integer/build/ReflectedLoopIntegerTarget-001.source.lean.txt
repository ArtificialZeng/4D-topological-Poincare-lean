import RoundMarkerTarget
import PuncturedWinding

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualReflectedLoopInteger
open Set Function Metric Topology unitInterval
open ActualIntegerFramingObstruction ActualRoundMarkerPullback

/-- The actual source-model marker: conjugate the normalized old loop at the
conjugated original unit-circle argument. Both conjugations are literal. -/
def reflectedNormalizedLoop (c : C(Circle,Punctured)) : C(Circle,Punctured) where
  toFun u := ⟨star (normalizedValue (c (conjugateCircle u))), by
    exact star_ne_zero.mpr (phase (c (conjugateCircle u))).coe_ne_zero⟩
  continuous_toFun := by
    have hc : Continuous conjugateCircle := continuous_subtype_val.star.subtype_mk _
    exact ((continuous_subtype_val.comp phase.continuous).comp
      (c.continuous.comp hc)).star.subtype_mk _

/-- Double conjugation preserves the genuine lifted integer. No zero winding,
chosen replacement loop, fixed initial argument or framing repair is an input. -/
def reflectedLoopIntegerTarget : Prop :=
  ∀ (c : C(Circle,Punctured)) (D : IntegerLoopData c),
    ∃ E : IntegerLoopData (reflectedNormalizedLoop c), E.value=D.value

end Poincare4D.ActualReflectedLoopInteger
