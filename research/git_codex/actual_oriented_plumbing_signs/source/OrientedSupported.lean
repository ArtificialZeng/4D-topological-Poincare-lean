import OrientedSupportedTarget
import SameSignedSwap
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualOrientedPlumbingSigns
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy ActualSupportedPlumbingIsotopy
open ManifoldRelativeImmersion ActualImmersionSelfPairs OriginalRawGenericWhitneyFilling
open ActualDoublePointPlumbing

theorem actualOrientedSupportedTarget_holds : actualOrientedSupportedTarget := by
  intro X _ _ _ _ d S _ P G oX
  obtain ⟨ε,hε,h⟩ := rawActualGSupportedConsumer X d S P G
  refine ⟨ε,hε,?_⟩
  intro i
  obtain ⟨NL,NR,hl,hr,hel,her⟩ := h i
  refine ⟨NL,NR,hl,hr,?_,?_,actual_endpoint_signedSwap P G oX i⟩
  · intro p hp
    simpa only [reflection_planeTwist] using hel p hp
  · intro p hp
    rw [her p hp,← actual_reflection_eq P G oX i,reflection_planeTwist]
end Poincare4D.ActualOrientedPlumbingSigns
