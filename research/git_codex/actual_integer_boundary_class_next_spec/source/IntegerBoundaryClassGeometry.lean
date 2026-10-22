import IntegerBoundaryClassCore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualIntegerBoundaryClass
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ActualImmersionSelfPairs ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualNativeTwistRoom ActualNativeTwistFitting
open ActualFramingCoordinateNaturality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}


variable {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}


open ActualPrescribedFramingConsumerSpec ActualIntegerGlobalInsertionSpec

open ActualIntegerFrequencyTwistPatch ActualIntegerFrequencyQuotient
open ActualGlobalBoundaryTwistInsertion ClosedBoundaryTwistPatch ActualBoundaryTwistStrip EndpointFlatTwistStrip

variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}


open ActualIntegerPrescribedSection

/-- The whole upper edge, including its endpoints, has the SAME actual ambient
open germ. The inserted strip cannot meet it: any frontier point in the strip
is a strict interior lower-edge point, by the original fitting inequalities. -/
theorem actual_upper_unchanged_germ (room : NativeRoom A E W F N B)
    {U : Set X} {τ ε η : ℝ} {m : ℤ} {V D Vg : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V)
    (hil : multiInsertionLaws room U τ ε η m V D Vg)
    (hbeta : B'.beta=multiReplacement room τ ε η D m) (t : unitInterval) :
    B'.beta =ᶠ[𝓝 (frontierBase (upperFrontier t) : ℂ)] B.beta := by
  apply (insertionGeometry room hf hil hbeta).outside_germ
    (frontierBase (upperFrontier t)) (frontierBase (upperFrontier t)).property
  intro hp
  obtain ⟨u,he⟩ := inside_frontier_bottom room hf (upperFrontier t) hp
  have hx := congrArg (fun p : Frontier => p.val.1) he
  have hy := congrArg (fun p : Frontier => p.val.2) he
  change (t:ℝ)=time τ ε ((u:ℝ),0) at hx
  change (t:ℝ)*(1-(t:ℝ))=0 at hy
  have hb := multi_bottom_bounds room hf u
  have h0 : 0 < (t:ℝ) := by rw [hx]; exact lt_of_lt_of_le (endpointRoom_pos E) hb.2.1
  have h1 : (t:ℝ) < 1 := by rw [hx]; linarith [endpointRoom_pos E,hb.2.2.1]
  exact (ne_of_gt (mul_pos h0 (sub_pos.mpr h1))) hy

#print axioms actual_upper_unchanged_germ
end Poincare4D.ActualIntegerBoundaryClass
