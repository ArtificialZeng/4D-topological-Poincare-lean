import UpperBeltOpenCover
import UpperSurgeryAdjunction

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualUpperLevelPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualRadialExteriorPatch ActualSmoothMorseNormalProducts ActualGlobalCriticalSurgeryComplement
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
  [SimplyConnectedSpace (incomingLiteralOpen hρ hρr)]

include D₀ hρ hρr Φ

/-- The SAME canonical literal complement map gives simple connectivity
of the actual upper exterior. The input is the actual incoming open exterior. -/
theorem actual_outgoingLiteral_simplyConnected :
    SimplyConnectedSpace (outgoingLiteralOpen hρ hρr) :=
  (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).symm.toHomotopyEquiv.simplyConnectedSpace

/-- Simple connectivity of the entire SAME original upper full level follows
from the actual incoming literal complement. The second cover piece is the
original open belt tube; the whole actual overlap is proved path connected. -/
theorem actual_upper_simplyConnected_of_incomingLiteral :
    SimplyConnectedSpace (FullLevel U g
      (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)) := by
  let Dq := indexTwoChart (J.interior.D q) hq
  let A := outgoingLiteralOpen hρ hρr
  let B := upperBeltOpen Dq
  let : SimplyConnectedSpace A :=
    actual_outgoingLiteral_simplyConnected D₀ J q hq hρ hρr Φ
  let : SimplyConnectedSpace B := upperBeltOpen_simplyConnected Dq
  let : PathConnectedSpace (upperBeltOverlap hρ hρr) := upperBeltOverlap_pathConnected hρ hρr
  let : PathConnectedSpace (↑((A : Set _) ∩ (B : Set _))) := by
    change PathConnectedSpace (upperBeltOverlap hρ hρr)
    exact upperBeltOverlap_pathConnected hρ hρr
  let x : upperBeltOverlap hρ hρr := Classical.choice inferInstance
  exact DifferentialGeometry.Topology.VanKampen.simplyConnectedSpace_of_open_cover
    A B A.isOpen B.isOpen (upperBelt_open_cover hρ hρr) x.val x.property

/-- This is also simple connectivity of the genuine original surgery
quotient already homeomorphic to the entire upper full level. -/
theorem actual_surgeryAdjunction_simplyConnected :
    SimplyConnectedSpace (surgeryAdjunction hρ hρr) := by
  let : SimplyConnectedSpace (FullLevel U g
      (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)) :=
    actual_upper_simplyConnected_of_incomingLiteral D₀ J q hq hρ hρr Φ
  exact (upperSurgeryHomeomorph D₀ J q hq hρ hρr Φ).toHomotopyEquiv.simplyConnectedSpace

end Poincare4D.ActualUpperLevelPi1
