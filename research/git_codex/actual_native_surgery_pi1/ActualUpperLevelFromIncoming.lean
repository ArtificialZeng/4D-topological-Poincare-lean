import NativeLiteralComplementPi1
import ActualUpperLevelSimplyConnected

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualNativeSurgeryPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualRadialExteriorPatch ActualSmoothMorseNormalProducts
open ActualLiteralCriticalTubeComplements ActualSmoothLiteralCriticalComplement
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary ActualUpperSurgeryAdjunction
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperJointHandles
open OriginalSmoothSphereTubes

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {a b ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}
  (D₀ : OriginalMorseData U g f₀ f₁) (J : JointFamily U g f₀ f₁ a b N)
  (q : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x})
  (hq : J.interior.k q=2)
  (hρ : 0 < ρ) (hρr : ρ < handleRadius (indexTwoChart (J.interior.D q) hq))
  {F : ActualRadialExteriorField (indexTwoChart (J.interior.D q) hq)
    (safeSlab (indexTwoChart (J.interior.D q) hq) ρ)
    (matchingAnnulus (indexTwoChart (J.interior.D q) hq) ρ)}
  (Φ : ActualRadialExteriorFlow F)
  [SimplyConnectedSpace (AttachingLevel (indexTwoChart (J.interior.D q) hq))]

include D₀ hρ hρr Φ

/-- The genuine single critical index-two surgery step: simple connectivity
of the SAME original whole incoming level implies simple connectivity of the
ENTIRE original upper full level. The actual incoming complement is derived. -/
theorem actual_upper_simplyConnected_of_incomingLevel :
    SimplyConnectedSpace (FullLevel U g
      (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)) := by
  let : SimplyConnectedSpace (incomingLiteralOpen hρ hρr) :=
    NativeLiteralComplementPi1.incomingLiteralOpen_simplyConnected
      (indexTwoChart (J.interior.D q) hq) hρ hρr
  exact ActualUpperLevelPi1.actual_upper_simplyConnected_of_incomingLiteral
    D₀ J q hq hρ hρr Φ

/-- The genuine original surgery adjunction is simply connected under the
SAME whole incoming-level hypothesis, without a complement certificate. -/
theorem actual_surgeryAdjunction_simplyConnected_of_incomingLevel :
    SimplyConnectedSpace (surgeryAdjunction hρ hρr) := by
  let : SimplyConnectedSpace (incomingLiteralOpen hρ hρr) :=
    NativeLiteralComplementPi1.incomingLiteralOpen_simplyConnected
      (indexTwoChart (J.interior.D q) hq) hρ hρr
  exact ActualUpperLevelPi1.actual_surgeryAdjunction_simplyConnected
    D₀ J q hq hρ hρr Φ

end Poincare4D.ActualNativeSurgeryPi1
