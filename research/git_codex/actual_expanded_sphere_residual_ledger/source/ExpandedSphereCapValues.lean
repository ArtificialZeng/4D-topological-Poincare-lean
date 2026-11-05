import ExpandedSphereResidualTarget
import CompressionMarkings

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualExpandedSphereResidualLedger
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualSameGMixedHitContinuation ActualOriginalMixedHitApplication
open ActualTwoCapCompressionSphere ActualRoundedCompressionProfiles
open ActualIncomingJointCollar ActualPhaseLiftCompression ActualCompressionCapPairing
open ActualMaskedTwoCapSphere ActualMaskedCapSphereFeet

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap sourceDisk}

/-- Every point of the CLOSED deep source cap, including its boundary,
uses the genuine changed cap. This supplies the reverse incidence direction. -/
theorem lower_core_cap_value
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (ao κ : ℝ) (hao : 0<ao) (hao1 : ao<1) (hκ : 0<κ) (hκao : κ<ao/2)
    (hsupport : tsupport χ⊆G.Omega \ protectedSource ao)
    (β : Circle) (δ a b : ℝ) (hP : fixedProfileFacts κ δ a b)
    (hcol : ∀ z : ℂ,|‖z‖-1|<ao/2 → cap z=c (z,(β:ℂ)))
    (v : ℂ) (q : CellBoundary 3) (hq : q∈lowerCore κ) :
    selectedSphere c G χ κ β δ a b v q=
      maskedParallel G χ v (CompressionSphere.capCoord q) := by
  have hab := hP.2.1
  have hb : 0<b := hP.1.trans hab
  have hbh := hP.2.2.1
  have hq0 : CompressionSphere.sh q≤0 := by linarith [hq.1]
  have hqmark : CompressionSphere.sh q≤-b := by linarith [hq.1]
  have hnorm : κ/2≤|‖CompressionSphere.capCoord q‖-1| := by
    rw [abs_of_nonpos (by linarith [hq.2])]
    linarith [hq.2]
  have hcollar : ∀ z : ℂ,|‖z‖-1|<κ → maskedParallel G χ v z=c (z,(β:ℂ)) :=
    maskedParallel_literal_collar G χ ao hao hao1 hsupport c hκao β
      (fun z hz=>hcol z (hz.trans hκao)) v
  rw [selectedSphere,twoCapCompressionMap,ite_eq_left hq0]
  exact (roundedCompression_lower_mark c (maskedParallel G χ v) κ δ β hab hb q hqmark).trans
    (jointCap_fixed c hκ β (maskedParallel G χ v) hcollar hnorm)

theorem upper_core_cap_value
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (ao κ : ℝ) (hao : 0<ao) (hao1 : ao<1) (hκ : 0<κ) (hκao : κ<ao/2)
    (hsupport : tsupport χ⊆G.Omega \ protectedSource ao)
    (β : Circle) (δ a b : ℝ) (hP : fixedProfileFacts κ δ a b)
    (hcol : ∀ z : ℂ,|‖z‖-1|<ao/2 → cap z=c (z,(β:ℂ)))
    (v : ℂ) (q : CellBoundary 3) (hq : q∈upperCore κ) :
    selectedSphere c G χ κ β δ a b v q=
      maskedParallel G χ (-v) (CompressionSphere.capCoord q) := by
  have hab := hP.2.1
  have hb : 0<b := hP.1.trans hab
  have hbh := hP.2.2.1
  have hq0 : ¬ CompressionSphere.sh q≤0 := by linarith [hq.1]
  have hqmark : b≤CompressionSphere.sh q := by linarith [hq.1]
  have hnorm : κ/2≤|‖CompressionSphere.capCoord q‖-1| := by
    rw [abs_of_nonpos (by linarith [hq.2])]
    linarith [hq.2]
  have hcollar : ∀ z : ℂ,|‖z‖-1|<κ → maskedParallel G χ (-v) z=c (z,(β:ℂ)) :=
    maskedParallel_literal_collar G χ ao hao hao1 hsupport c hκao β
      (fun z hz=>hcol z (hz.trans hκao)) (-v)
  rw [selectedSphere,twoCapCompressionMap,ite_eq_right hq0,roundedCompressionMap,
    phaseClock_high δ hb hqmark,radialProfile_outer hab (hqmark.trans (le_abs_self _))]
  have ht : 2*Real.pi-δ-2*Real.pi = -δ := by ring
  rw [ht]
  exact jointCap_fixed c hκ β (maskedParallel G χ (-v)) hcollar hnorm

end Poincare4D.ActualExpandedSphereResidualLedger
#print axioms Poincare4D.ActualExpandedSphereResidualLedger.lower_core_cap_value
#print axioms Poincare4D.ActualExpandedSphereResidualLedger.upper_core_cap_value
