import SameGProtectedFieldTarget
import ProtectedBoundarySeedMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGProtectedNormalField
open Set Function Metric Topology
open scoped Manifold ContDiff BigOperators
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGProtectedAmbientCollar
open ActualIntegerFramingObstruction ActualOriginalNormalGermFootInputs
open ActualProtectedBoundaryNormalSeed ActualRelativeProtectedNormalField
open ActualSameGGlobalPushOff ActualSameGGlobalSignedPushOff ActualSameGPushOffNativeSign
open ActualSameGVariablePushOffCollisions ActualSameGVariableFieldEuler ActualBoundaryIntegerDegreeBridge
open ActualPrescribedGammaComplementHomotopy

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {beta : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c beta a}
  {R : MarkedBoundaryRefinement cap g C c beta a S} {U : Set X}

/-- Actual original germ/whole-foot geometry and actual Gamma comparison choose
this SAME bounded seed internally, with no global seed success input. -/
theorem exists_actual_seed
    (Dov : SameGMarkedOverlap cap g C P G c beta a S R U)
    (B : ProtectedAmbientCollar Dov) {M : MarkedBoundaryFrame cap c beta}
    (D : NormalizedMarkedComparison cap P G c beta M) (GD : SameGGlobalPushOffData G) :
    ∃ gamma : GammaComplementHomotopyData Dov B M D,
      Nonempty (ProtectedBoundarySeed (wholeSourceFeet G) (normalGerm Dov)
        (GD.epsilon/2) gamma.radius) := by
  obtain ⟨hf,hn,_htrace,hK,_hInt,hSep⟩ :=
    normalGermFootInputsTarget_holds X cap g C P G c beta a S R U Dov M D
  obtain ⟨gamma⟩ := prescribedGammaComplementTarget_holds X cap g C P G c beta a S R U
    Dov B M D
  have hcircle : sphere (0 : ℂ) 1⊆germAnnulus Dov :=
    ActualSameGAnnularJetRoom.actual_circle_in_base Dov
  exact ⟨gamma,protectedBoundarySeedTarget_holds (wholeSourceFeet G) (germAnnulus Dov)
    (normalGerm Dov) hK hSep isOpen_thickening hcircle hf
    (fun z hz => hn z (hcircle hz)) (GD.epsilon/2) gamma.radius
    (half_pos GD.epsilon_pos) gamma.radius_pos⟩
end Poincare4D.ActualSameGProtectedNormalField
#print axioms Poincare4D.ActualSameGProtectedNormalField.exists_actual_seed
