import IntegerRelativeGerms
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerGlobalInsertion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualOriginalDiskIsolation ActualImmersionSelfPairs ActualFiniteTripleExclusion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}


open ActualIntegerGlobalInsertionSpec
theorem multi_plateau_derivative (room : NativeRoom A E W F N B) (m : ℤ) {τ ε η : ℝ}
    {U : Set X} {V D : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V) (hη : 0<η) (hD : IsOpen D) (hDV : D⊆V)
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈multiPlateau η D) :
    mfderiv IPlane JFour (multiReplacement room τ ε η D m) (sourceMap τ ε q)=
      (tangentSpaceCast JFour (multiNative room τ ε m q) (multiReplacement room τ ε η D m (sourceMap τ ε q)) :
        TangentSpace JFour (multiNative room τ ε m q) →L[ℝ]
        TangentSpace JFour (multiReplacement room τ ε η D m (sourceMap τ ε q))) ∘L
      ((mfderiv sourceModel JFour room.chart (affine τ ε (multiPatch m q))) ∘L
        ((fderiv ℝ (affine τ ε ∘ multiPatch m) q) ∘L fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q))) := by
  have he := hf.1
  have hpoint := multi_plateau_values room m (τ:=τ) he hη hq
  change multiReplacement room τ ε η D m (sourceMap τ ε q)=multiNative room τ ε m q at hpoint
  have hcast : (tangentSpaceCast JFour (multiNative room τ ε m q) (multiReplacement room τ ε η D m (sourceMap τ ε q)) :
      TangentSpace JFour (multiNative room τ ε m q) →L[ℝ]
      TangentSpace JFour (multiReplacement room τ ε η D m (sourceMap τ ε q)))=
      ContinuousLinearMap.id ℝ (TangentSpace JFour (multiNative room τ ε m q)) := by
    rw [hpoint];rfl
  rw [hcast,ContinuousLinearMap.id_comp]
  have hge : multiReplacement room τ ε η D m =ᶠ[𝓝 (sourceMap τ ε q)]
      multiNative room τ ε m ∘ inverseSource τ ε := multi_plateau_germ room m he hη hD q hq
  rw [hge.mfderiv_eq]
  have hs := (hf.2.2.2.2.1 q (hDV hq.1)).2.1
  have hi := multi_native_smoothAt room m q hs
  rw [mfderiv_comp _ (by simpa only [inverse_source he] using hi.mdifferentiableAt (by simp))
    ((inverseSource_smooth τ ε).contMDiff.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,inverse_source he,
    multi_native_derivative room m q hs,ContinuousLinearMap.comp_assoc]
  simp only [Function.comp_apply]
  ext v;rfl

theorem multi_replacement_zero (room : NativeRoom A E W F N B) {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (he : 0<ε)
    (hg : originalGermLaws room τ ε V) (hDV : D⊆V) :
    multiReplacement room τ ε η D 0=B.beta := by
  funext z
  by_cases hd : inverseSource τ ε z∈D
  · rw [multi_replacement_local room 0 hd,multiCut,integerFrequencyGeometryTarget_holds.1]
    simp only [sub_self,smul_zero,add_zero]
    have hb := hg.2.1 (hDV hd)
    change room.chart (affine τ ε (straightBaseline (inverseSource τ ε z)))=B.beta (sourceMap τ ε (inverseSource τ ε z)) at hb
    rw [source_inverse he] at hb
    exact hb
  · simp [multiReplacement,hd]

theorem multi_native_sheet_incidence (room : NativeRoom A E W F N B) (m : ℤ) {τ ε η : ℝ}
    {U : Set X} {V D : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V) (hη : 0<η) (hrect : rectangle⊆D)
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈rectangle) :
    multiReplacement room τ ε η D m (sourceMap τ ε q)∈range (normalSlice O T a) ↔
      q.2=0 ∨ q∈addedSource m := by
  rw [multi_replacement_rectangle room m hf.1 hη hrect q hq,multiNative,
    room.sheet _ ((hf.2.2.2.2.1 q (hf.2.2.1 hq)).2.1)]
  change affine τ ε (multiPatch m q)∈sheet ↔ _
  rw [affine_sheet hf.1]
  simpa only [added_source_eq,mem_ofPred_eq,hq,true_and] using
    ((integerFrequencyIncidenceTarget_holds m).1 q.1 q.2 hq.1.1 hq.1.2 hq.2.1 hq.2.2)
#print axioms multi_plateau_derivative
#print axioms multi_native_sheet_incidence
end Poincare4D.ActualIntegerGlobalInsertion
