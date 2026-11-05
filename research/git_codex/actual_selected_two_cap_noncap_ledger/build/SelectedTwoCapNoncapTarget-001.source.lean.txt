import TwoCapSphereMain
import TwoLiftOpposingAvoidance
import TwoLiftCentralHit

noncomputable section
set_option autoImplicit false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSelectedTwoCapNoncapLedger
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualPhaseLiftCompression ActualCompressionCapPairing ActualCompressionWholeImage
open ActualTwoCapCompressionSphere

/-- Exact incidence-only consumer of the ALREADY selected cap/profile data.
The true compact opposing singleton controls the collar internally. No new
filling or profiles are selected and no unit/avoidance success is assumed. -/
def selectedTwoCapNoncapLedgerTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (R : ℝ) (_hR : 0<R) (_hsrc : NativeImmersedCap.annulus R⊆c.source)
    (u β : Circle) (Y : Type) [TopologicalSpace Y] [CompactSpace Y]
    (f : Y → X) (y0 : Y) (_hf : Continuous f)
    (_hi : OriginalSingleTorusIncidence c u β f y0),
    ∃ r : ℝ,0<r ∧
      ∀ (ε δ a b : ℝ) (_hε : 0<ε) (_hεR : ε<R) (_hεr : ε<r)
        (_hδ : 0<δ) (_hδπ : δ<Real.pi/4)
        (_hP : fixedProfileFacts ε δ a b)
        (_hleft : phaseClock δ b (-a)<2*δ)
        (_hright : 2*Real.pi-2*δ<phaseClock δ b a)
        (dl du : ℂ → X),
        let S := twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b)
        ∃ p : CellBoundary 3,|CompressionSphere.sh p|<a ∧
          p∉lowerCore ε∪upperCore ε ∧ S p=f y0 ∧
          ∀ (q : CellBoundary 3) (y : Y),
            (S q=f y ∧ q∉lowerCore ε∪upperCore ε ↔ q=p ∧ y=y0)

end Poincare4D.ActualSelectedTwoCapNoncapLedger
#print axioms Poincare4D.ActualSelectedTwoCapNoncapLedger.selectedTwoCapNoncapLedgerTarget
