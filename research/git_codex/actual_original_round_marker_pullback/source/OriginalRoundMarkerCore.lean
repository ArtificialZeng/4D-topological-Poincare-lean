import OriginalRoundMarkerTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalRoundMarkerPullback
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualOriginalCanonicalBoundaryJet
open ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark
open ActualSameGAnnularJetRoom ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualOriginalProtectedMarkedWholeCut ActualSameGProtectedAmbientCollar
open ActualProtectedMarkedWholeCut ActualProtectedRoundMarkedWholeCut ActualSameGMarkedRadialGauge
open ActualRealizedPlumbingCut ActualPlumbingCutPresentation

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

open ActualOriginalProtectedRoundMarkedWholeCut ActualRoundMarkerPullback

/-- Retain the ENTIRE old callback as the left conjunct for the SAME Dov/B/W;
append actual marker data for every caller bound, using original G signs. -/
theorem normalizedRealizedWithRoundMarkerPullback_of_marker
    (hMarker : roundMarkerPullbackTarget)
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (hNorm : NormalizedRealizedWithProtectedRoundMarkedWholeCut cap g C P G U c β a) :
    NormalizedRealizedWithRoundMarkerPullback cap g C P G U c β a := by
  rcases hNorm with ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,hprotected,hwhole⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,?_,hwhole⟩
  intro S R
  obtain ⟨Dov,hJ,B,hParent,W,hRound⟩ := hprotected S R
  refine ⟨Dov,hJ,B,hParent,W,hRound,?_⟩
  let : Fintype P.representatives := P.representatives_finite.fintype
  let n := Fintype.card P.representatives
  let κ : P.representatives ≃ Fin n := Fintype.equivFin P.representatives
  let sign : Fin n → Bool := fun k =>
    decide (ActualTriangularPlumbingIsotopy.normalDet (G.jets.left (κ.symm k)).change < 0)
  intro rmax hmax
  obtain ⟨aCut,rCut,haCut,hrCut,hBound,hAC,Rc,⟨Q⟩⟩ := hRound rmax hmax
  refine ⟨aCut,rCut,haCut,hrCut,hBound,hAC,Rc,Q,?_⟩
  intro M D
  exact hMarker X cap g C P G' c β a S R U Dov B W n κ sign aCut rCut haCut Rc Q hrCut M D

theorem normalizedRealizedWithRoundMarkerPullback_forget
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ} :
    NormalizedRealizedWithRoundMarkerPullback cap g C P G U c β a →
      NormalizedRealizedWithProtectedRoundMarkedWholeCut cap g C P G U c β a := by
  rintro ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,?_,hwhole⟩
  intro S R
  obtain ⟨Dov,hJ,B,hParent,W,hRound,_hMarker⟩ := htransport S R
  exact ⟨Dov,hJ,B,hParent,W,hRound⟩

end Poincare4D.ActualOriginalRoundMarkerPullback
#print axioms Poincare4D.ActualOriginalRoundMarkerPullback.normalizedRealizedWithRoundMarkerPullback_of_marker
#print axioms Poincare4D.ActualOriginalRoundMarkerPullback.normalizedRealizedWithRoundMarkerPullback_forget
