import OriginalProtectedFieldTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalProtectedFieldEuler
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark
open ActualSameGAnnularJetRoom ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualSameGProtectedAmbientCollar ActualOriginalRoundMarkerPullback
open ActualSameGProtectedNormalField ActualSameGGlobalPushOff ActualOriginalGlobalPushOff

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Supply the actual global protected field on the SAME G'/E/Dov/B/M/D.
Only the middle generic lemma takes an orientation; the original consumer
constructs the real original atlas orientation from T/hT/w. -/
theorem normalizedRealizedWithProtectedFieldEuler_of_field
    (hActual : sameGProtectedNormalFieldTarget)
    (cap g : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (hNorm : NormalizedRealizedWithGlobalPushOff cap g C P G U c β a) :
    NormalizedRealizedWithProtectedFieldEuler cap g C P G U c β a := by
  rcases hNorm with ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole,E,hImage⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole,E,hImage,?_⟩
  intro S R Dov B M D
  have hfree : G'.jets.free.H=G'.H := hFH.trans hH.symm
  obtain ⟨L⟩ := hActual X cap g hc C P G' hfree oX c β a S R U Dov B M D E
  refine ⟨L,?_⟩
  intro u hu
  exact hImage (L.h u) (mem_ball_zero_iff.mpr (L.small u)) u hu

/-- Forget only the added field callback, retaining literally SAME E/hImage,
normalization choices and the ENTIRE old cuts/marks/round endpoint callbacks. -/
theorem normalizedRealizedWithProtectedFieldEuler_forget
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ} :
    NormalizedRealizedWithProtectedFieldEuler cap g C P G U c β a →
      NormalizedRealizedWithGlobalPushOff cap g C P G U c β a := by
  rintro ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole,E,hImage,_hField⟩
  exact ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole,E,hImage⟩

end Poincare4D.ActualOriginalProtectedFieldEuler
#print axioms Poincare4D.ActualOriginalProtectedFieldEuler.normalizedRealizedWithProtectedFieldEuler_of_field
#print axioms Poincare4D.ActualOriginalProtectedFieldEuler.normalizedRealizedWithProtectedFieldEuler_forget
