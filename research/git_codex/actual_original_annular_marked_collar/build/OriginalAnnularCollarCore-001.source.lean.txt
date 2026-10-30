import OriginalAnnularCollarTarget
import SameGAnnularJetMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalAnnularMarkedCollar
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualOriginalCanonicalBoundaryJet
open ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark
open ActualSameGAnnularJetRoom ActualOriginalMarkedBoundaryNonlinearOverlap

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem normalizedRealizedWithAnnularMarkedCollar_of_annular
    (hAnnular : sameGAnnularJetRoomTarget)
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (hNorm : ActualOriginalUnitWholeOuterAssembly.NormalizedRealizedWithUnitWholeOuter
      cap g C P G U c β a) :
    NormalizedRealizedWithAnnularMarkedCollar cap g C P G U c β a := by
  rcases hNorm with ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,hoverlap,hwhole⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,?_,hwhole⟩
  intro S R
  obtain ⟨Dov⟩ := hoverlap S R
  exact ⟨Dov,hAnnular X cap g C P G' (hFH.trans hH.symm) c β a S R U Dov⟩

/-- Only forget the newly appended annular family: all selected old witnesses
and all previous concrete whole-outer-cut callbacks are retained. -/
theorem normalizedRealizedWithAnnularMarkedCollar_forget
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ} :
    NormalizedRealizedWithAnnularMarkedCollar cap g C P G U c β a →
      ActualOriginalUnitWholeOuterAssembly.NormalizedRealizedWithUnitWholeOuter
        cap g C P G U c β a := by
  rintro ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,hannular,hwhole⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,?_,hwhole⟩
  intro S R
  obtain ⟨Dov,_⟩ := hannular S R
  exact ⟨Dov⟩

end Poincare4D.ActualOriginalAnnularMarkedCollar
#print axioms Poincare4D.ActualOriginalAnnularMarkedCollar.normalizedRealizedWithAnnularMarkedCollar_of_annular
