import IntegerNativeGeometry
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
theorem multi_plateau_open (η : ℝ) {D : Set ActualBoundaryTwistStrip.Plane} (hD : IsOpen D) :
    IsOpen (multiPlateau η D) := hD.inter (isOpen_lt continuous_const continuous_snd)

theorem multi_plateau_rectangle {η : ℝ} {D : Set ActualBoundaryTwistStrip.Plane}
    (hη : 0<η) (hr : rectangle⊆D) : rectangle⊆multiPlateau η D := by
  intro q hq
  exact ⟨hr hq,by dsimp;linarith [hq.2.1]⟩

theorem multi_plateau_values (room : NativeRoom A E W F N B) (m : ℤ) {τ ε η : ℝ}
    {D : Set ActualBoundaryTwistStrip.Plane} (he : 0<ε) (hη : 0<η) :
    EqOn (fun q=>multiReplacement room τ ε η D m (sourceMap τ ε q))
      (multiNative room τ ε m) (multiPlateau η D) := by
  intro q hq
  change multiReplacement room τ ε η D m (sourceMap τ ε q)=multiNative room τ ε m q
  rw [multi_replacement_local room m (τ:=τ) (ε:=ε) (η:=η) (D:=D)
    (z:=sourceMap τ ε q) (by rw [inverse_source he];exact hq.1),inverse_source he,
    multi_cut_plateau hη m q hq.2.le]
  rfl

theorem multi_plateau_germ (room : NativeRoom A E W F N B) (m : ℤ) {τ ε η : ℝ}
    {D : Set ActualBoundaryTwistStrip.Plane} (he : 0<ε) (hη : 0<η) (hD : IsOpen D)
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈multiPlateau η D) :
    multiReplacement room τ ε η D m =ᶠ[𝓝 (sourceMap τ ε q)]
      (fun z=>multiNative room τ ε m (inverseSource τ ε z)) :=
  multi_uncut_germ room m hη hD _ (by rw [inverse_source he];exact hq.1)
    (by rw [inverse_source he];exact hq.2)

theorem support_lens_rectangle {τ ε η : ℝ} (he : 0<ε) {z : ℂ} (hz : z∈complexLens)
    (hs : inverseSource τ ε z∈sourceSupport η) : inverseSource τ ε z∈rectangle := by
  have hv := source_lens_side he (inverseSource τ ε z) (by rw [source_inverse he];exact hz)
  exact ⟨⟨by linarith [hs.1.1],by linarith [hs.1.2]⟩,⟨hv,by linarith [hs.2.2]⟩⟩

theorem outside_relative_support {τ ε η : ℝ} (he : 0<ε) {z : ℂ}
    (hz : z∈complexLens) (hout : z∉relativeStrip τ ε) : inverseSource τ ε z∉sourceSupport η := by
  intro hs
  have hv := source_lens_side he (inverseSource τ ε z) (by rw [source_inverse he];exact hz)
  apply hout
  exact ⟨inverseSource τ ε z,⟨by linarith [hs.1.1],by linarith [hs.1.2],hv,
    by linarith [hs.2.2]⟩,source_inverse he z⟩

theorem multi_entire_complement_germ (room : NativeRoom A E W F N B) (m : ℤ) {τ ε η : ℝ}
    {U : Set X} {V D : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V) (hη : 0<η) (hDV : D⊆V)
    (z : ℂ) (hz : z∈complexLens) (hout : z∉relativeStrip τ ε) :
    multiReplacement room τ ε η D m =ᶠ[𝓝 z] B.beta :=
  multi_replacement_outside_germ room m hf.1 hη hf.2.2.2.1 hDV
    (outside_relative_support hf.1 hz hout)

theorem multi_rectangle_time_strict (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X}
    {τ ε : ℝ} {V : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V) {q : ActualBoundaryTwistStrip.Plane} (hq : q∈rectangle) :
    0<(oldSource τ ε q).1 ∧ (oldSource τ ε q).1<1 := by
  obtain ⟨p,hp,he⟩ := (hf.2.2.2.2.2 q hq).2.2.2.1
  have ht := hp.2
  have he1 := congrArg Prod.fst he
  change p.2=(oldSource τ ε q).1 at he1
  rw [←he1]
  constructor <;> linarith [ht.1,ht.2,E.edges.F.width_pos]

theorem multi_corners_outside_support (room : NativeRoom A E W F N B) (m : ℤ) {U : Set X}
    {τ ε η : ℝ} {V : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V) :
    inverseSource τ ε (planeCoordinates.symm ((0:ℝ),(0:ℝ)))∉sourceSupport η ∧
    inverseSource τ ε (planeCoordinates.symm ((1:ℝ),(0:ℝ)))∉sourceSupport η := by
  have h0 : planeCoordinates.symm ((0:ℝ),(0:ℝ))∈complexLens := by
    change planeCoordinates (planeCoordinates.symm ((0:ℝ),(0:ℝ)))∈lens
    rw [planeCoordinates.apply_symm_apply];norm_num [lens]
  have h1 : planeCoordinates.symm ((1:ℝ),(0:ℝ))∈complexLens := by
    change planeCoordinates (planeCoordinates.symm ((1:ℝ),(0:ℝ)))∈lens
    rw [planeCoordinates.apply_symm_apply];norm_num [lens]
  constructor
  · intro hs
    have ht := multi_rectangle_time_strict room m hf (support_lens_rectangle hf.1 h0 hs)
    have he := congrArg (fun z : ℂ=>(planeCoordinates z).1) (source_inverse (τ:=τ) hf.1 (planeCoordinates.symm ((0:ℝ),(0:ℝ))))
    simp only [sourceMap,planeCoordinates.apply_symm_apply] at he
    linarith [ht.1]
  · intro hs
    have ht := multi_rectangle_time_strict room m hf (support_lens_rectangle hf.1 h1 hs)
    have he := congrArg (fun z : ℂ=>(planeCoordinates z).1) (source_inverse (τ:=τ) hf.1 (planeCoordinates.symm ((1:ℝ),(0:ℝ))))
    simp only [sourceMap,planeCoordinates.apply_symm_apply] at he
    linarith [ht.2]
#print axioms multi_entire_complement_germ
#print axioms multi_corners_outside_support
end Poincare4D.ActualIntegerGlobalInsertion
