import IntegerGermAllAnchors

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualIntegerSmoothPrescribedBoundaryGerm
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

open ActualIntegerPrescribedSection ActualZeroFramingNextSpec

open ActualIntegerSmoothGermNextSpec ActualSmoothPrescribedBoundaryGerm
open ActualMiddleGermNextSpec ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle
set_option linter.style.haveILetI false

variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}
  {theta : WholeBoundarySection B} {room : NativeRoom A E W F N B}
  {τ ε : ℝ} {m : ℤ} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}
variable (G : IntegerGermGeometry B B' theta room τ ε m U V)
  {e : Lens ≃ₜ ClosedDisk} {he : BoundaryComparison e}
  (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
    (sameSourceDiskHomeo e) (insertedSigma G e he))

/-- The relative approximation is now APPLIED to the PRODUCED all-anchor germ,
continuous extension, and positive margin. It preserves every original anchor. -/
theorem actual_relative_smooth_coefficient :
    ∃ h : ℂ → ℂ, ContMDiff IPlane IPlane ∞ h ∧
      (∀ p : Frontier, prescribedAnchor E p → h (frontierBase p)=prescribedCoefficient G D' p) ∧
      ∃ δ : ℝ, 0<δ ∧ (∀ p : Frontier, 2*δ≤‖prescribedCoefficient G D' p‖) ∧
        ∀ p : Frontier, dist (h (frontierBase p)) (prescribedCoefficient G D' p)<δ := by
  obtain ⟨Ω,hΩ,hcover,g,hg,hgval⟩ :=
    all_anchor_coefficient_germ G D'
  obtain ⟨f,hf⟩ := prescribedCoefficient_continuous_extension G D'
  obtain ⟨δ,hδ,hmargin⟩ := prescribedCoefficient_uniform_margin G D'
  let A : Set ℂ := (fun p : Frontier => (frontierBase p : ℂ)) '' {p | prescribedAnchor E p}
  have hA : IsClosed A :=
    frontierBase_isClosedEmbedding.isClosedMap _ prescribedAnchor_closed
  have hAΩ : A⊆Ω := by
    rintro _ ⟨p,hp,rfl⟩
    exact hcover p hp
  have hfg : EqOn f g A := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hf p).trans (hgval p hp).symm
  obtain ⟨h,hh,hfix,hclose⟩ := ActualRelativeNormalCoordinates.smooth_relative_approximation
    A Ω hA hΩ hAΩ f g f.continuous hg hfg δ hδ
  refine ⟨h,hh,?_,δ,hδ,hmargin,?_⟩
  · intro p hp
    exact (hfix ⟨p,hp,rfl⟩).trans (hgval p hp)
  · intro p
    simpa only [hf p] using hclose (frontierBase p)

end Poincare4D.ActualIntegerSmoothPrescribedBoundaryGerm
