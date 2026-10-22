import IntegerPlateauDerivative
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
theorem actual_multi_insertion_laws (room : NativeRoom A E W F N B) (m : ℤ) {τ ε η : ℝ}
    {U : Set X} {V D : Set ActualBoundaryTwistStrip.Plane}
    (hf : multiFittingLaws room U τ ε m V) (hη : 0<η) (hD : IsOpen D)
    (hrect : rectangle⊆D) (hK : sourceSupport η⊆D) (hDV : D⊆V)
    (hsource : ∀ q∈D, affine τ ε (multiCut η m q)∈room.chart.source ∧
      room.chart (affine τ ε (multiCut η m q))∈U) :
    multiInsertionLaws room U τ ε η m V D (multiPlateau η D) := by
  have he := hf.1
  have hg := hf.2.2.2.1
  have hcorners := multi_corners_outside_support room m (η:=η) hf
  refine ⟨hη,hD,hrect,hK,hDV,rfl,multi_plateau_open η hD,multi_plateau_rectangle hη hrect,
    (fun _ hq=>hDV hq.1),sourceMap_smooth τ ε,inverseSource_smooth τ ε,inverse_source he,
    source_inverse he,(isCompact_Icc.prod isCompact_Icc).image (sourceMap_smooth τ ε).continuous,
    hsource,(fun q _ hq=>source_lens_side he q hq),
    multi_replacement_smooth room m he hη hg hD hK hDV (fun q hq=>(hsource q hq).1),
    multi_replacement_rank room m hf hη hD hK hDV,
    multi_replacement_interior room m (fun q hq=>(hsource q hq).1),
    multi_replacement_boundary room m he hg hDV,?_,
    multi_entire_complement_germ room m hf hη hDV,
    multi_replacement_outside_germ room m he hη hg hDV hcorners.1,
    multi_replacement_outside_germ room m he hη hg hDV hcorners.2,
    multi_plateau_values room m he hη,multi_plateau_germ room m he hη hD,?_,
    multi_plateau_derivative room m hf hη hD hDV,
    multi_native_sheet_incidence room m hf hη hrect,
    ((integerFrequencyIncidenceTarget_holds m).2.1).image (sourceMap τ ε),?_⟩
  · intro z hz
    apply multi_replacement_old room m he hη hg hDV z
    intro hs
    exact hz ⟨inverseSource τ ε z,hs,source_inverse he z⟩
  · intro q hq
    have hp := multi_plateau_values room m (τ:=τ) he hη hq
    change multiReplacement room τ ε η D m (sourceMap τ ε q)=multiNative room τ ε m q at hp
    rw [hp]
    exact room.chart.left_inv ((hf.2.2.2.2.1 q (hDV hq.1)).2.1)
  · intro hm
    subst m
    exact multi_replacement_zero room he hg hDV

theorem integerGlobalInsertionTarget_holds :
    integerGlobalInsertionTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) := by
  intro A γL γR E W F N B U hU hc m
  obtain ⟨room,Ui,τ,ε,η,V,D,hcenter,hread,hUi,hp,hsub,hdis,h0,h1,ht,hder,hf,hη,hD,hrect,hK,hDV,hsource⟩ :=
    integer_negative_extension (B:=B) U hU hc m
  exact ⟨room,Ui,τ,ε,η,V,D,multiPlateau η D,hcenter,hread,hUi,hp,hsub,hdis,h0,h1,ht,hder,hf,
    actual_multi_insertion_laws room m hf hη hD hrect hK hDV hsource⟩
#print axioms integerGlobalInsertionTarget_holds
end Poincare4D.ActualIntegerGlobalInsertion
