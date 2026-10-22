import CanonicalPlumbingTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCanonicalPlumbingRealization
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualFrameFromThickening
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualDoublePointPlumbing ActualPlumbingCutPresentation ActualRealizedPlumbingCut
open ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy

/-- The global source change supplies the actual native map and its endpoints;
the derivative construction then rebuilds the compatible packet. -/
theorem actualCanonicalPlumbingRealizationTarget_holds :
    actualCanonicalPlumbingRealizationTarget := by
  intro X _ _ _ _ d hd S hS _ P G oX
  obtain ⟨ε,hε,N,Z,hL,hR,hσ⟩ := rawOrientedGlobalSourceConsumer X d S P G oX
  obtain ⟨G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,hleft,hright,htrans⟩ :=
    actualNormalizedPacketFromEndpointsTarget_holds X d hd S P G ε hε
      (fun i => decide (normalDet (G.jets.left i).change < 0)) (finalMap Z)
      (finalMap_smooth Z) (finalMap_axis Z) (finalMap_rank Z)
      (fun i p hp => hL i p hp) (fun i p hp => hR i p hp)
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,hleft,hright,htrans,?_,?_⟩
  · intro z hz w
    rw [hH]
    exact finalMap_frontier Z z hz w
  · intro rmax hrmax
    obtain ⟨a,r,ha,hr,hrr,_,_,_,_,_,hreal⟩ :=
      actualRealizedCutTarget_holds X d S hS P G' rmax hrmax
    exact ⟨a,r,ha,hr,hrr,hreal⟩

end Poincare4D.ActualCanonicalPlumbingRealization
