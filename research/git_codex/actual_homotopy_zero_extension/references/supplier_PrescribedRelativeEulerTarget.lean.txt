import WholeBoundaryIntegerCore
import WholePatchMain
import FittingTarget
import OriginalGermTarget
import FramingNaturalityConsumer

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualPrescribedFramingConsumerSpec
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


/-- The source is the literal original ribbon source, not a newly chosen disk chart. -/
def sourcePoint (τ ε : ℝ) (q : ActualBoundaryTwistStrip.Plane) : ℂ :=
  planeCoordinates.symm (ActualNativeTwistFitting.oldSource τ ε q)

/-- The relative interior includes the physical BOTTOM edge. The other three
sides belong to the unchanged part. Thus bottom tangent planes may really change. -/
def relativePatchInterior (τ ε : ℝ) : Set ℂ :=
  sourcePoint τ ε '' {q | 0<q.1 ∧ q.1<1 ∧ 0≤q.2 ∧ q.2<2}

def interiorSheetIncidences (f : ℂ→X) : Set ℂ :=
  {z | z∈interior complexLens ∧ f z∈range (normalSlice O T a)}

def LiteralTheta {B : ProtectedGenericDisk W.collar F N}
    (theta : WholeBoundarySection B) : Prop :=
  ∀ p,theta.lift p=actualFrontierLift B theta.sign p

/-- Specification container for the genuinely changed disk. It deliberately
DOES NOT require the old normal-only ribbon model: its inward vector has a
real tangent-to-sheet component after twisting. No canonical library is altered. -/
structure InsertedDisk where
  beta : ℂ→X
  smooth : ContMDiff IPlane JFour ∞ beta
  rank : ∀ z∈complexLens,Injective (mfderiv IPlane JFour beta z)
  interior_target : ∀ z∈complexLens,JFour.IsInteriorPoint (beta z)

/-- The exact OLD prescribed native vector; only its base is transported to
the new disk. No free frame is used to choose a favorable new section. -/
def transportedPrescribedLift
    (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (p : Frontier) :
    TangentSpace JFour (B'.beta (frontierBase p)) :=
  tangentSpaceCast JFour (B.beta (frontierBase p)) (B'.beta (frontierBase p)) (theta.lift p)

/-- Missing genuine insertion OUTPUT. Every clause is source/native geometry
or exact incidence bookkeeping; no winding, extension, or desired Euler integer
is an input. A new collar is mandatory because the bottom inward derivative changes. -/
structure RelativeTwistGeometry
    (B : ProtectedGenericDisk W.collar F N)
    (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B)
    (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane) where
  tau_left : 1/4<τ
  tau_right : τ<3/4
  tau_flat : EndpointFlatTwistStrip.flatTime τ=1/4
  tau_derivative : 0<deriv EndpointFlatTwistStrip.flatTime τ
  fitting : fittingData room U τ ε V
  old_germ : originalGermLaws room τ ε V
  source_mem : ∀ q∈ClosedBoundaryTwistPatch.rectangle,sourcePoint τ ε q∈complexLens
  new_patch : EqOn (fun q=>B'.beta (sourcePoint τ ε q)) (nativePatch room τ ε sg) V
  outside_germ : ∀ z∈complexLens,z∉relativePatchInterior τ ε →
    B'.beta =ᶠ[𝓝 z] B.beta
  boundary_value : ∀ p : Frontier,B'.beta (frontierBase p)=B.beta (frontierBase p)
  literal_old : LiteralTheta theta
  new_quotient_continuous : Continuous (fun p : Frontier =>
    (⟨frontierBase p,Submodule.Quotient.mk (transportedPrescribedLift B B' theta p)⟩ :
      NormalTotal B'.beta complexLens))
  new_quotient_nonzero : ∀ p : Frontier,
    (Submodule.Quotient.mk (transportedPrescribedLift B B' theta p) :
      DiskNormalQuotient B'.beta (frontierBase p))≠0
  bottom_time : ∀ u : unitInterval, time τ ε ((u:ℝ),0)∈Icc (0:ℝ) 1
  bottom_lift : ∀ u : unitInterval,
    theta.lift (lowerFrontier ⟨time τ ε ((u:ℝ),0),bottom_time u⟩)=
      tangentSpaceCast JFour
        (room.chart (affine τ ε (ClosedBoundaryTwistPatch.straightBaseline ((u:ℝ),0))))
        (B.beta (frontierBase (lowerFrontier ⟨time τ ε ((u:ℝ),0),bottom_time u⟩)))
        (theta.sign • mfderiv sourceModel JFour room.chart
          (affine τ ε (ClosedBoundaryTwistPatch.straightBaseline ((u:ℝ),0)))
          ClosedBoundaryTwistPatch.e1)
  self_pairs : selfPairs B'.beta complexLens=selfPairs B.beta complexLens
  added_source : sourcePoint τ ε (τ,1/2)∈interior complexLens
  new_incidence : sourcePoint τ ε (τ,1/2)∉interiorSheetIncidences (O:=O) (T:=T) (a:=a) B.beta
  sheet_ledger : interiorSheetIncidences (O:=O) (T:=T) (a:=a) B'.beta=
    insert (sourcePoint τ ε (τ,1/2)) (interiorSheetIncidences (O:=O) (T:=T) (a:=a) B.beta)
  actual_sheet_coordinates : ∀ q∈V,
    ((room.chart.symm (B'.beta (sourcePoint τ ε q))) 2,
      (room.chart.symm (B'.beta (sourcePoint τ ε q))) 3)=
      (ε*(patch sg q) 2,ε*(patch sg q) 3)

/-- Literal actual boundary section of the changed disk. Whether this has
been identified with a NEW general geometric Whitney collar is a separate
explicit source-correspondence obligation, never a free-frame definition. -/
def insertedSigma
    {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}
    {theta : WholeBoundarySection B} {room : NativeRoom A E W F N B}
    {τ ε : ℝ} {sg : Bool} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e) :
    ActualBoundarySection B'.beta complexLens (sameSourceDiskHomeo e) where
  value u := Submodule.Quotient.mk
    (transportedPrescribedLift B B' theta (circleFrontier e he u))
  continuous_value := by
    convert G.new_quotient_continuous.comp (circleFrontier_continuous e he) using 1
    rfl
  nonzero u := G.new_quotient_nonzero (circleFrontier e he u)

/-- Genuine relative frame agreement on the unchanged outside, including
all three gluing sides. It must be PRODUCED, not assumed of independent frames. -/
def RelativeCoordinateAgreement
    {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}
    {theta : WholeBoundarySection B} {room : NativeRoom A E W F N B}
    {τ ε : ℝ} {sg : Bool} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he)) : Prop :=
  ∀ z : complexLens,z.val∉relativePatchInterior τ ε →
    ∀ v : TangentSpace JFour (B.beta z),
      (D.integer.diskCoordinates ⟨z,Submodule.Quotient.mk v⟩).2=
      (D'.diskCoordinates ⟨z,Submodule.Quotient.mk
        (tangentSpaceCast JFour (B.beta z) (B'.beta z) v)⟩).2

def modelReading (sg : Bool) (q : ActualBoundaryTwistStrip.Plane) :
    ActualBoundaryTwistStrip.Four→L[ℝ]ℂ :=
  if sg then (-Complex.conjCLE.toContinuousLinearMap).comp
    ((ActualWholePatchQuotient.globalReading q).comp ActualPositiveBoundaryTwist.T)
  else ActualWholePatchQuotient.globalReading q

def modelIndex (sg : Bool) : ℤ := if sg then 1 else -1

/-- The genuine reading of a scaled native room vector in the actual NEW
normal quotient, not a newly chosen auxiliary circle field. -/
def nativeReading
    {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}
    {theta : WholeBoundarySection B} {room : NativeRoom A E W F N B}
    {τ ε : ℝ} {sg : Bool} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    {e : Lens ≃ₜ ClosedDisk} {he : BoundaryComparison e}
    (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he))
    (q : ClosedBoundaryTwistPatch.rectangle) (w : ActualBoundaryTwistStrip.Four) : ℂ :=
  (D'.diskCoordinates
    ⟨⟨sourcePoint τ ε q.val,G.source_mem q.val q.property⟩,
      Submodule.Quotient.mk (tangentSpaceCast JFour
        (room.chart (affine τ ε (patch sg q.val)))
        (B'.beta (sourcePoint τ ε q.val))
        (mfderiv sourceModel JFour room.chart (affine τ ε (patch sg q.val)) (ε • w)))⟩).2

/-- SPECIFICATION ONLY: the still-missing relative-frame PRODUCER, independent
of the actual Euler difference. It assumes no frame matching or integer value. -/
def relativeCoordinateMatchingTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta),
    ∃ D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he),
      RelativeCoordinateAgreement G e he D D'

/-- SPECIFICATION ONLY. The exact relative-Euler comparison is UNPROVED.
It constructs the actual transition; no index equation is an input. The minus
sign is the explicit orientation-reversing ORIGINAL circleFrontier obligation. -/
def prescribedRelativeEulerTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he)),
    RelativeCoordinateAgreement G e he D D' →
    ∃ (L : ClosedBoundaryTwistPatch.rectangle→(ℂ ≃L[ℝ]ℂ)),
      Continuous (fun p : ClosedBoundaryTwistPatch.rectangle × ℂ => L p.1 p.2) ∧
      (∀ (q : ClosedBoundaryTwistPatch.rectangle) (w : ActualBoundaryTwistStrip.Four),
        nativeReading G D' q w=L q (modelReading sg q.val w)) ∧
      ∃ hq : (τ,(1/4:ℝ))∈ClosedBoundaryTwistPatch.rectangle,
        integerWinding D'.loop=integerWinding D.integer.loop-
          orientationSign (L ⟨(τ,1/4),hq⟩)*modelIndex sg

#print axioms relativeCoordinateMatchingTarget
#print axioms prescribedRelativeEulerTarget
end Poincare4D.ActualPrescribedFramingConsumerSpec
