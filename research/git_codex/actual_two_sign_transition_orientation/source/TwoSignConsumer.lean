import TwoSignNative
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

/-- Literal fully expanded frozen native target; no new premise is introduced. -/
theorem expanded_two_sign_native_orientation :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ→CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set (ℝ×ℝ))
    (B : ProtectedGenericDisk W.collar F N) (Bn : Bool→InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : ∀ sg,RelativeTwistGeometry B (Bn sg) theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (Dn : ∀ sg,ActualIntegerFramingData (Bn sg).beta (Bn sg).smooth
      ActualWholeWhitneyBoundarySection.complexLens (sameSourceDiskHomeo e)
      (insertedSigma (G sg) e he)),
    (∀ sg,RelativeCoordinateAgreement (G sg) e he D (Dn sg)) →
    ∀ P : ∀ sg,PatchDisk room τ ε sg (Bn sg).beta,
    ∀ q0 q1 : rectangle,
      orientationSign (actualTransition (P false) (Dn false).diskCoordinates
        (Dn false).disk_baseSet (Dn false).disk_linear q0)=
      orientationSign (actualTransition (P true) (Dn true).diskCoordinates
        (Dn true).disk_baseSet (Dn true).disk_linear q1)
 := twoSignNativeOrientationTarget_holds

/-- Both signs can realize either unit value of the scalar Euler-change
term. This is an algebraic consumer of the actual orientation theorem,
not an assertion that the relative Euler formula or iteration is proved. -/
theorem original_two_sign_euler_direction_choice :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ→CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set (ℝ×ℝ))
    (B : ProtectedGenericDisk W.collar F N) (Bn : Bool→InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane)
    (G : ∀ sg,RelativeTwistGeometry B (Bn sg) theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (Dn : ∀ sg,ActualIntegerFramingData (Bn sg).beta (Bn sg).smooth
      ActualWholeWhitneyBoundarySection.complexLens (sameSourceDiskHomeo e)
      (insertedSigma (G sg) e he)),
    (∀ sg,RelativeCoordinateAgreement (G sg) e he D (Dn sg)) →
    ∀ P : ∀ sg,PatchDisk room τ ε sg (Bn sg).beta,
    ∀ (q : rectangle) (k : ℤ), k=1 ∨ k= -1 →
      ∃ sg : Bool,-(orientationSign (actualTransition (P sg) (Dn sg).diskCoordinates
        (Dn sg).disk_baseSet (Dn sg).disk_linear q)*modelIndex sg)=k := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B Bn theta room τ ε U V G e he D Dn hm P q k hk
  have heq := twoSignNativeOrientationTarget_holds X r s O T Q S a b A γL γR E W F N B Bn theta room τ ε U V G e he D Dn hm P q q
  have hsign : orientationSign (actualTransition (P false) (Dn false).diskCoordinates
      (Dn false).disk_baseSet (Dn false).disk_linear q)=1 ∨
      orientationSign (actualTransition (P false) (Dn false).diskCoordinates
      (Dn false).disk_baseSet (Dn false).disk_linear q)= -1 := by
    unfold orientationSign
    split <;> simp
  rcases hsign with hs|hs
  · rcases hk with rfl|rfl
    · exact ⟨false,by simp [modelIndex,hs]⟩
    · refine ⟨true,?_⟩
      rw [←heq]
      simp [modelIndex,hs]
  · rcases hk with rfl|rfl
    · refine ⟨true,?_⟩
      rw [←heq]
      simp [modelIndex,hs]
    · exact ⟨false,by simp [modelIndex,hs]⟩

#print axioms expanded_two_sign_native_orientation
#print axioms original_two_sign_euler_direction_choice
end Poincare4D.ActualTwoSignTransitionOrientation
