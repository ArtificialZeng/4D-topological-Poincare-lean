import TwoSignModel
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualTwoSignTransitionOrientation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualWholeBoundaryInteger ActualNormalQuotientBundle ActualImmersionNormalFrame
open ActualPrescribedFramingConsumerSpec ActualFramingCoordinateNaturality
open ActualNativeQuotientTransition ActualNativePatchBoundaryIndex
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction ActualWhitneyCircle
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

/-- The anchor is outside the actual relative patch interior by the true
source inverse, not by confusing model and original source coordinates. -/
theorem anchor_outside {τ ε : ℝ} (he : 0<ε) :
    sourcePoint τ ε anchor.val∉relativePatchInterior τ ε := by
  rintro ⟨q,hq,heq⟩
  have hinj : Injective (ActualGlobalBoundaryTwistInsertion.sourceMap τ ε) :=
    Function.LeftInverse.injective (ActualGlobalBoundaryTwistInsertion.inverse_source (τ:=τ) he)
  have heq0 : q=anchor.val := hinj heq
  have hh := hq.1
  rw [heq0] at hh
  exact (lt_irrefl (0:ℝ)) hh

/-- Both signed actual model maps have exactly the baseline value at anchor. -/
theorem patch_anchor (sg : Bool) :
    patch sg anchor.val=straightBaseline anchor.val := by
  have h := ClosedBoundaryTwistPatch.fixed_germs (x:=anchor.val)
    (Or.inl (by norm_num [anchor] : anchor.val.1<1/4))
  cases sg
  · exact h
  · change ActualPositiveBoundaryTwist.T (completePatch anchor.val)=straightBaseline anchor.val
    rw [h]
    ext i
    fin_cases i <;> simp [ActualPositiveBoundaryTwist.T_apply,straightBaseline]

/-- SAME old all-vector coordinates identify the two genuine native readings
at the unchanged anchor, including the true source point and tangent casts. -/
theorem native_anchor_agreement
    (Bn : Bool→InsertedDisk (X:=X)) (theta : WholeBoundarySection B)
    (room : NativeRoom A E W F N B) (τ ε : ℝ) (U : Set X)
    (V : Set ActualBoundaryTwistStrip.Plane)
    (G : ∀ sg,RelativeTwistGeometry B (Bn sg) theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (Dn : ∀ sg,ActualIntegerFramingData (Bn sg).beta (Bn sg).smooth
      ActualWholeWhitneyBoundarySection.complexLens (sameSourceDiskHomeo e)
      (insertedSigma (G sg) e he))
    (hm : ∀ sg,RelativeCoordinateAgreement (G sg) e he D (Dn sg))
    (P : ∀ sg,PatchDisk room τ ε sg (Bn sg).beta) (w : ActualBoundaryTwistStrip.Four) :
    nativeValue (P false) (Dn false).diskCoordinates anchor w=
      nativeValue (P true) (Dn true).diskCoordinates anchor w := by
  let z : ActualWholeWhitneyBoundarySection.complexLens :=
    ⟨sourcePoint τ ε anchor.val,(G false).source_mem anchor.val anchor.property⟩
  have hout : z.val∉relativePatchInterior τ ε := anchor_outside (G false).fitting.1
  let v : TangentSpace JFour (B.beta z) := tangentSpaceCast JFour
    (room.chart (affine τ ε (straightBaseline anchor.val))) (B.beta z)
    (mfderiv sourceModel JFour room.chart (affine τ ε (straightBaseline anchor.val)) (ε • w))
  have h0 := hm false z hout v
  have h1 := hm true z hout v
  have hv (sg : Bool) : nativeValue (P sg) (Dn sg).diskCoordinates anchor w=
      ((Dn sg).diskCoordinates ⟨z,Submodule.Quotient.mk
        (tangentSpaceCast JFour (B.beta z) ((Bn sg).beta z) v)⟩).2 := by
    unfold nativeValue
    rw [patch_anchor sg]
    rfl
  exact (hv false).trans (h0.symm.trans (h1.trans (hv true).symm))

theorem twoSignNativeOrientationTarget_holds : twoSignNativeOrientationTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B Bn theta room τ ε U V G e he D Dn hm P q0 q1
  apply twoSignFactorOrientationTarget_holds
    (actualTransition (P false) (Dn false).diskCoordinates (Dn false).disk_baseSet (Dn false).disk_linear)
    (actualTransition (P true) (Dn true).diskCoordinates (Dn true).disk_baseSet (Dn true).disk_linear)
    (actualTransition_continuous _ _ _ _) (actualTransition_continuous _ _ _ _) _ q0 q1
  intro w
  rw [←actualTransition_value,←actualTransition_value]
  exact native_anchor_agreement Bn theta room τ ε U V G e he D Dn hm P w
end Poincare4D.ActualTwoSignTransitionOrientation
