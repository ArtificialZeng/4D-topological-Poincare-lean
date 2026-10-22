import WholeBoundaryParameter

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWholeBoundaryInteger
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle

/-- The same actual physical Whitney boundary has the genuine integer
obstruction supplied by its lifted argument. Every source-frontier value,
including both vertices, is retained in the extension criterion. -/
theorem wholeBoundaryIntegerTarget_holds : wholeBoundaryIntegerTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B e he theta
  let sigma := prescribedActualBoundarySection B e he theta
  obtain ⟨D⟩ := actualIntegerFramingTarget_holds X B.beta B.smooth complexLens
    (compact_coordinate_preimage isCompact_lens)
    (sameSourceDiskHomeo e) B.rank B.interior_target sigma
  exact ⟨{
    sigma := sigma
    sigma_value := fun _ => rfl
    integer := D
    whole_extension_iff := (whole_frontier_extension_iff B e he theta).trans D.extension_iff
  }⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
variable {W : OpenWholeCollar O T Q S a b E}
  {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

/-- No arbitrary numeric flag: the reported obstruction is the actual
integerWinding of the coordinate loop of this SAME theta. -/
theorem whole_extension_iff_integerWinding_zero
    {B : ProtectedGenericDisk W.collar F N} {e : Lens ≃ₜ ClosedDisk}
    {he : BoundaryComparison e} {theta : WholeBoundarySection B}
    (D : WholeBoundaryIntegerData B e he theta) :
    HasWholeFrontierExtension B theta ↔ integerWinding D.integer.loop=0 := by
  rw [←D.integer.winding.value_eq_integerWinding]
  exact D.whole_extension_iff

end Poincare4D.ActualWholeBoundaryInteger
#print axioms Poincare4D.ActualWholeBoundaryInteger.wholeBoundaryIntegerTarget_holds
#print axioms Poincare4D.ActualWholeBoundaryInteger.whole_extension_iff_integerWinding_zero
