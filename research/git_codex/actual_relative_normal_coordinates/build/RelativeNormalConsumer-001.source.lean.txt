import RelativeCorrectionMain
import RelativeAPI
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeNormalCoordinates
open ActualNativeTwistFitting ActualPrescribedFramingConsumerSpec
open ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle
open ActualWholeBoundaryInteger ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualWhitneyCircle
open ActualWholeWhitneyBoundarySection ActualImmersionNormalFrame ActualNormalQuotientBundle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}



/-- Literal expansion of the UNCHANGED primary target. This is a type,
not a producer theorem; the original obligation remains OPEN. -/
def expandedRelativeMatchingTarget : Prop :=
  ∀ (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (sg : Bool) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta),
    ∃ D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he),
      ∀ z : complexLens,z.val∉relativePatchInterior τ ε →
        ∀ v : TangentSpace JFour (B.beta z),
          (D.integer.diskCoordinates ⟨z,Submodule.Quotient.mk v⟩).2=
          (D'.diskCoordinates ⟨z,Submodule.Quotient.mk
            (tangentSpaceCast JFour (B.beta z) (B'.beta z) v)⟩).2

theorem primary_exact_expanded_type : relativeNormalCoordinatesTarget
    (X:=X) (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) (A:=A) (E:=E)
    (W:=W) (F:=F) (N:=N) ↔ expandedRelativeMatchingTarget
      (X:=X) (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) (A:=A) (E:=E)
      (W:=W) (F:=F) (N:=N) := Iff.rfl

/-- Expanded true smooth-matrix leaf, explicitly retaining its comparison
inputs. It is not renamed as the primary target producer. -/
theorem smooth_relative_matrix_raw_consumer
    (K A0 U0 : Set ℂ) (hK : IsCompact K) (hA : IsClosed A0) (hU : IsOpen U0)
    (hAU : A0⊆U0) (f g : ℂ→(ℂ→L[ℝ]ℂ)) (hf : Continuous f)
    (hg : ContMDiffOn IPlane 𝓘(ℝ,ℂ→L[ℝ]ℂ) ∞ g U0)
    (hfg : EqOn f g A0) (hfinv : ∀ z∈K,Bijective (f z)) :
    ∃ h : ℂ→(ℂ→L[ℝ]ℂ),ContMDiff IPlane 𝓘(ℝ,ℂ→L[ℝ]ℂ) ∞ h ∧
      EqOn h g A0 ∧ ∃ W0 : Set ℂ,IsOpen W0 ∧ K⊆W0 ∧
        (∀ z∈W0,Bijective (h z)) ∧
        ContMDiffOn IPlane 𝓘(ℝ,ℂ→L[ℝ]ℂ) ∞
          (fun z=>ContinuousLinearMap.inverse (h z)) W0 :=
  smooth_relative_normal_matrix K A0 U0 hK hA hU hAU f g hf hg hfg hfinv

/-- Actual smooth coordinate record consumer: every forward quotient value
is the prescribed real matrix applied to the ORIGINAL coordinates. -/
theorem smooth_coordinate_reframe_raw_consumer
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d) (S0 : Set ℂ)
    (C : SmoothNormalCoordinateData d hd S0) (M : ℂ→(ℂ→L[ℝ]ℂ))
    (W0 : Set ℂ) (hW : IsOpen W0) (hSW : S0⊆W0)
    (hM : ∀ z∈W0,Bijective (M z))
    (hInv : ContMDiffOn IPlane 𝓘(ℝ,ℂ→L[ℝ]ℂ) ∞
      (fun z=>ContinuousLinearMap.inverse (M z)) W0) :
    ∃ C' : SmoothNormalCoordinateData d hd S0,
      (∀ i z,C'.frame i z=correctedNativeFrame C M i z) ∧
      ∀ (z : S0) (q : DiskNormalQuotient d z),
        (diskTrivialization C' ⟨z,q⟩).2=M z ((diskTrivialization C ⟨z,q⟩).2) :=
  reframe_smooth_normal_coordinates C M W0 hW hSW hM hInv

end Poincare4D.ActualRelativeNormalCoordinates
