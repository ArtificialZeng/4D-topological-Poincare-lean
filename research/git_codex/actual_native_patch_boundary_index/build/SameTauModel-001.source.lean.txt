import NativeBoundaryTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativePatchBoundaryIndex
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualWholeBoundaryInteger
open ActualGlobalBoundaryTwistInsertion ActualNormalQuotientBundle ActualImmersionNormalFrame ActualWholePatchQuotient
open ActualPrescribedFramingConsumerSpec ActualFramingCoordinateNaturality Bundle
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




open ActualNativeQuotientTransition ActualTwistWholeBoundaryIndex ActualIntegerFramingObstruction

/-- The crossing uniqueness is transferred to the literal caller-supplied tau. -/
theorem same_tau_unique (τ : ℝ) (ht : flatTime τ=1/4) :
    ∀ u : ℝ, flatTime u=1/4 ↔ u=τ := by
  obtain ⟨σ,_h0,_h1,_ht,_hp,hu⟩ := crossing_parameter
  have he : τ=σ := (hu τ).mp ht
  simpa only [he] using hu

/-- The exact globalReading tuple, with no new existential coordinates. -/
theorem same_tau_wholeCoordinates (τ : ℝ) (h0 : 1/4<τ) (h1 : τ<3/4)
    (ht : flatTime τ=1/4) (hp : 0<deriv flatTime τ) : WholeCoordinates τ globalReading := by
  have hu := same_tau_unique τ ht
  refine ⟨globalReading_continuous,?_,center_normalization ht,
    global_section_continuous,global_section_zero ht hu,?_,transition_continuous,
    transition_center ht,global_local_loops τ h0 h1 ht hp⟩
  · intro q hq
    exact ⟨globalReading_kernel q hq.2.1,globalReading_surjective q hq.2.1,
      globalQuotientEquiv q hq.2.1,globalQuotientEquiv_mk q hq.2.1⟩
  · intro q hq ha
    exact ⟨transition_bijective q hq.2.1 ha,actual_transition q hq.2.1 ha⟩

/-- Same original rectangle boundary, both exact signed model readings. -/
theorem same_tau_model_boundaries (τ : ℝ) (h0 : 1/4<τ) (h1 : τ<3/4)
    (ht : flatTime τ=1/4) (hp : 0<deriv flatTime τ) :
    ∃ b : Circle ≃ₜ frontier RectangleRadialExcision.rectangle,
      (∀ z, (b z).val=RectangleRadialExcision.boundaryPoint τ z) ∧
      ∃ c : Bool→C(Circle,Punctured),
        (∀ sg z, (c sg z).val=modelReading sg (planeOf (b z).val) ClosedBoundaryTwistPatch.e1) ∧
        (∀ sg, integerWinding (c sg)=modelIndex sg) := by
  have ht0 : 0<τ := by linarith
  have ht1 : τ<1 := by linarith
  have hR := same_tau_wholeCoordinates τ h0 h1 ht hp
  rcases hR with ⟨hcont,hquot,hnorm,hsec,hzeros,htrans,htranscont,htid,ρ,hρ,hloops⟩
  let f : ℂ→ℂ := fun z => globalReading (planeOf z) ClosedBoundaryTwistPatch.e1
  have hplane : Continuous planeOf := Complex.continuous_re.prodMk Complex.continuous_im
  have hf : ContinuousOn f RectangleRadialExcision.rectangle :=
    hsec.comp hplane.continuousOn (fun z hz => (planeOf_mem z).mpr hz)
  have hzero : ∀ z∈RectangleRadialExcision.rectangle, f z=0 ↔ z=RectangleRadialExcision.center τ := by
    intro z hz
    exact (hzeros _ ((planeOf_mem z).mpr hz)).trans (planeOf_center_eq τ z)
  let r : ℝ := min ρ (1/4)/2
  have hr : 0<r := div_pos (lt_min hρ (by norm_num)) (by norm_num)
  have hre : r<ρ := by have := min_le_left ρ (1/4); dsimp [r]; linarith
  have hrq : r<(1/4:ℝ) := by have := min_le_right ρ (1/4); dsimp [r]; linarith
  have hrτ : r<τ := by linarith
  have hr1 : r<1-τ := by linarith
  obtain ⟨_hd,cLocal,hcLocal,_hcompare,hLocal⟩ := hloops r hr hre
  obtain ⟨_hg,b,hb,hh⟩ := RectangleExcisionTakeover.scalarToFullTarget_holds
    scalarInput_produced τ ht0 ht1
  obtain ⟨cSmall,cOuter,hSmall,hOuter,_H,hwind⟩ := hh f r hf hzero hr hrτ hr1 hrq
  have he : cSmall=cLocal := by
    ext z
    rw [hSmall z,hcLocal z]
    change globalReading (planeOf (RectangleRadialExcision.center τ+(r:ℂ)*(z:ℂ))) ClosedBoundaryTwistPatch.e1=_
    rw [planeOf_small]
  have hminus : integerWinding cOuter= -1 := hwind.trans (he ▸ hLocal)
  refine ⟨b,hb,(fun sg=>if sg then conjugateLoop cOuter else cOuter),?_,?_⟩
  · intro sg z
    cases sg
    · exact hOuter z
    · change (starRingEnd ℂ) (cOuter z).val=
        mirroredReading globalReading (planeOf (b z).val) ClosedBoundaryTwistPatch.e1
      rw [mirroredReading_e1,hOuter z]
  · intro sg
    cases sg
    · exact hminus
    · change integerWinding (conjugateLoop cOuter)=1
      rw [integerWinding_conjugateLoop,hminus]
      norm_num
end Poincare4D.ActualNativePatchBoundaryIndex
