import IntegerPrescribedGeometry
import InsertedFrontierCover
import WholeUnchanged

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualIntegerPrescribedSection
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

def bottomFrontier (room : NativeRoom A E W F N B) {τ ε : ℝ} {U : Set X}
    {m : ℤ} {V : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V) (u : unitInterval) : Frontier :=
  lowerFrontier ⟨time τ ε ((u:ℝ),0),(multi_bottom_bounds room hf u).1⟩

theorem sourceMap_bottom (room : NativeRoom A E W F N B) {τ ε : ℝ} {U : Set X}
    {m : ℤ} {V : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V) (u : unitInterval) :
    sourceMap τ ε ((u:ℝ),0)=(frontierBase (bottomFrontier room hf u):ℂ) := by
  apply planeCoordinates.injective
  simp only [sourceMap,planeCoordinates.apply_symm_apply,frontierBase,bottomFrontier]
  change oldSource τ ε ((u:ℝ),0)=(time τ ε ((u:ℝ),0),0)
  simp only [oldSource,mul_zero,(ribbon_sources_edge (time τ ε ((u:ℝ),0))).1]
  rfl

theorem inside_frontier_bottom (room : NativeRoom A E W F N B) {τ ε : ℝ} {U : Set X}
    {m : ℤ} {V : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V) (p : Frontier)
    (hp : (frontierBase p:ℂ)∈relativeStrip τ ε) :
    ∃ u : unitInterval,p=bottomFrontier room hf u := by
  obtain ⟨q,⟨h0,h1,hv0,hv2⟩,hq⟩ := hp
  have hrect : q∈rectangle := ⟨⟨h0.le,h1.le⟩,⟨hv0,hv2.le⟩⟩
  have hi : inverseSource τ ε (frontierBase p)=q := by
    rw [←hq,ActualGlobalBoundaryTwistInsertion.inverse_source hf.1]
  have hv : q.2=0 := by
    have hh := ActualInsertedPrescribedInteger.frontier_source_height_zero room hf.1
      hf.2.2.2.1 (Subset.rfl (s:=V)) p (by rw [hi];exact hf.2.2.1 hrect)
    simpa only [hi] using hh
  let u : unitInterval := ⟨q.1,⟨h0.le,h1.le⟩⟩
  have hq0 : q=((u:ℝ),0) := Prod.ext rfl hv
  refine ⟨u,?_⟩
  apply Subtype.ext
  have h := congrArg planeCoordinates (hq.symm.trans ((hq0 ▸ sourceMap_bottom room hf u)))
  simpa only [ActualInsertedPrescribedInteger.frontier_coordinate] using h

open ActualIntegerNativeQuotientTransition

theorem native_bottom_class_nonzero {room : NativeRoom A E W F N B} {τ ε : ℝ} {m : ℤ}
    {d : ℂ→X} (P : PatchDisk room τ ε m d) (u : unitInterval) :
    (Submodule.Quotient.mk (nativePush P ⟨((u:ℝ),0),⟨u.property,⟨le_rfl,by norm_num⟩⟩⟩
      ClosedBoundaryTwistPatch.e1) : DiskNormalQuotient d (sourceMap τ ε ((u:ℝ),0))) ≠0 := by
  let q : rectangle := ⟨((u:ℝ),0),⟨u.property,⟨le_rfl,by norm_num⟩⟩⟩
  intro h
  change (Submodule.Quotient.mk (nativePush P q ClosedBoundaryTwistPatch.e1) :
    DiskNormalQuotient d (sourceMap τ ε q.val))=0 at h
  rw [Submodule.Quotient.mk_eq_zero] at h
  rw [actual_range P q] at h
  obtain ⟨v,hv⟩ := h
  exact bottom_e1_not_range m (u:ℝ) ⟨v,(nativePush_bijective P _).1 hv⟩

theorem bottom_lift_push (theta : WholeBoundarySection B) (hlit : LiteralTheta theta)
    (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ} {m : ℤ}
    {V D Vg : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V)
    (hil : multiInsertionLaws room U τ ε η m V D Vg)
    (hbeta : B'.beta=multiReplacement room τ ε η D m) (u : unitInterval) :
    transportedPrescribedLift B B' theta (bottomFrontier room hf u)=
      (theta.sign/ε) • nativePush (integerPatchDisk room hf hil hbeta)
        ⟨((u:ℝ),0),⟨u.property,⟨le_rfl,by norm_num⟩⟩⟩ ClosedBoundaryTwistPatch.e1 := by
  unfold transportedPrescribedLift
  rw [show theta.lift (bottomFrontier room hf u)=_ from multi_actual_bottom_lift theta hlit room hf u]
  change theta.sign • mfderiv sourceModel JFour room.chart
      (affine τ ε (straightBaseline ((u:ℝ),0))) ClosedBoundaryTwistPatch.e1 =
    (theta.sign/ε) • mfderiv sourceModel JFour room.chart
      (affine τ ε (multiPatch m ((u:ℝ),0))) (ε • ClosedBoundaryTwistPatch.e1)
  rw [multi_bottom]
  have hb : straightBaseline ((u:ℝ),0)=![((u:ℝ)),0,0,0] := by
    ext i;fin_cases i <;> simp [straightBaseline]
  rw [hb,map_smul,smul_smul]
  congr 1
  exact (div_mul_cancel₀ theta.sign hf.1.ne').symm

theorem bottom_prescribed_nonzero (theta : WholeBoundarySection B) (hlit : LiteralTheta theta)
    (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ} {m : ℤ}
    {V D Vg : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V)
    (hil : multiInsertionLaws room U τ ε η m V D Vg)
    (hbeta : B'.beta=multiReplacement room τ ε η D m) (u : unitInterval) :
    (Submodule.Quotient.mk (transportedPrescribedLift B B' theta (bottomFrontier room hf u)) :
      DiskNormalQuotient B'.beta (frontierBase (bottomFrontier room hf u))) ≠0 := by
  have hp := native_bottom_class_nonzero (integerPatchDisk room hf hil hbeta) u
  rw [sourceMap_bottom room hf u] at hp
  rw [bottom_lift_push theta hlit room hf hil hbeta u]
  change (theta.sign/ε) •
    (Submodule.Quotient.mk (nativePush (integerPatchDisk room hf hil hbeta)
      ⟨((u:ℝ),0),⟨u.property,⟨le_rfl,by norm_num⟩⟩⟩ ClosedBoundaryTwistPatch.e1) :
        DiskNormalQuotient B'.beta (frontierBase (bottomFrontier room hf u)))≠0
  exact smul_ne_zero (div_ne_zero (ActualTwistedWholePrescribedSection.theta_sign_ne_zero theta) hf.1.ne') hp

end Poincare4D.ActualIntegerPrescribedSection
