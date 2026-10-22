import OrientedGlobalTarget
import OriginalHPrime
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualGlobalSourceNormalization
open ActualGlobalPlumbingCompatibility ActualGlobalPlumbingPasting ActualSupportedPlumbingIsotopy
open ActualTriangularPlumbingIsotopy ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualDoublePointPlumbing ActualOrientedPlumbingSigns

theorem actualOrientedGlobalSourceNormalizationTarget_holds :
    actualOrientedGlobalSourceNormalizationTarget := by
  intro X _ _ _ _ d S _ P G oX
  obtain ⟨ε,hε,N,⟨Z⟩⟩ := actualGlobalSourceNormalizationTarget_holds X d S P G
  refine ⟨ε,hε,N,Z,?_,?_,?_⟩
  · intro i p hp
    have h := Z.endpoint (i,false) p hp
    change movedMap G Z.K 1 (i.val.val.1+p.1,p.2) =
      H0 (P.normal_form i) (p.1,reflection (G.jets.left i).change p.2) at h
    simpa only [reflection_planeTwist] using h
  · intro i p hp
    have h := Z.endpoint (i,true) p hp
    change movedMap G Z.K 1 (i.val.val.2+p.1,p.2) =
      H1 (P.normal_form i) (p.1,reflection (G.jets.right i).change p.2) at h
    rw [← actual_reflection_eq P G oX i,reflection_planeTwist] at h
    exact h
  · intro i u w
    exact actual_endpoint_signedSwap P G oX i u w
end Poincare4D.ActualGlobalSourceNormalization
