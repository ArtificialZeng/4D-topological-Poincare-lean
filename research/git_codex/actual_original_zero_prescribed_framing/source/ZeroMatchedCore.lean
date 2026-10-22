import ZeroPrescribedTarget
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalZeroPrescribedFraming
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

open ActualIntegerPrescribedSection ActualGeneralRelativeMatching
open ActualIntegerUniformFitting ActualIntegerNativeRatioTraces
open ActualIntegerNativeQuotientTransition ActualIntegerCommonOrientation
open ActualOriginalDiskIsolation EndpointFlatTwistStrip

variable {B : ProtectedGenericDisk W.collar F N}

/-- Construct the actual section and full-vector matched smooth coordinates from
raw insertion clauses. No matching or prescribed nonzero certificate is an input. -/
theorem matchedInsertion_exists (theta : WholeBoundarySection B) (hlit : LiteralTheta theta)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (Dold : WholeBoundaryIntegerData B e he theta)
    (room : NativeRoom A E W F N B) {Ui:Set X} {τ ε η:ℝ} {m:ℤ}
    {V D Vg:Set ActualBoundaryTwistStrip.Plane}
    (hf:multiFittingLaws room Ui τ ε m V)
    (hi:multiInsertionLaws room Ui τ ε η m V D Vg) :
    Nonempty (MatchedInsertion B theta e he Dold room Ui τ ε m) := by
  let B' := integerReplacementDisk room hi
  have hb : B'.beta=multiReplacement room τ ε η D m := rfl
  obtain ⟨prescribed⟩ := integerPrescribedSectionTarget_holds B B' theta hlit
    room Ui τ ε η m V D Vg hf hi hb
  let sigma := integerInsertedSigma prescribed e he
  let P := integerPatchDisk room hf hi hb
  have hgerm : ∀ z∈ActualWholeWhitneyBoundarySection.complexLens,
      z∉relativePatchInterior τ ε → B'.beta =ᶠ[𝓝 z] B.beta := by
    intro z hz hout
    exact (insertionGeometry room hf hi hb).outside_germ z hz hout
  obtain ⟨Dn,hm⟩ := generalRelativeMatchingTarget_holds B B' theta e he Dold sigma τ ε
    hf.1 P.source_mem hgerm
  exact ⟨⟨η,V,D,Vg,B',hf,hi,hb,prescribed,Dn,hm⟩⟩

/-- The circle extension reaches every physical frontier point, including vertices. -/
theorem actual_whole_extension_of_zero {theta : WholeBoundarySection B}
    {e:Lens ≃ₜ ClosedDisk} {he:BoundaryComparison e}
    {Dold:WholeBoundaryIntegerData B e he theta}
    {room:NativeRoom A E W F N B} {Ui:Set X} {τ ε:ℝ} {m:ℤ}
    (J:MatchedInsertion B theta e he Dold room Ui τ ε m)
    (hz:integerWinding J.integer.loop=0) :
    Nonempty (ZeroPrescribedCorrection B theta e he Dold room Ui τ ε m) := by
  have hext := (actual_extension_iff_integer_zero J.integer).2 hz
  refine ⟨{ J with winding_zero:=hz, extension:=hext, whole_extension:=?_ }⟩
  obtain ⟨sec,hc,hn,hb⟩ := hext
  refine ⟨sec,hc,hn,?_⟩
  intro p
  obtain ⟨z,rfl⟩ := circleFrontier_surjective e he p
  exact hb z

/-- The genuine patch supplied by the SAME actual selected insertion. -/
theorem matchedPatch {theta : WholeBoundarySection B} {e:Lens ≃ₜ ClosedDisk}
    {he:BoundaryComparison e} {Dold:WholeBoundaryIntegerData B e he theta}
    {room:NativeRoom A E W F N B} {Ui:Set X} {τ ε:ℝ} {m:ℤ}
    (J:MatchedInsertion B theta e he Dold room Ui τ ε m) :
    ActualIntegerNativeQuotientTransition.PatchDisk room τ ε m J.disk.beta :=
  integerPatchDisk room J.fitting J.insertion J.same_map

#print axioms matchedInsertion_exists
#print axioms actual_whole_extension_of_zero
end Poincare4D.ActualOriginalZeroPrescribedFraming
