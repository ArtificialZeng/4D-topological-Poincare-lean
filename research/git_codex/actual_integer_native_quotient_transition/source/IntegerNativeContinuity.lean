import IntegerPointwiseTransition
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerNativeQuotientTransition
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualIntegerFrequencyTwistPatch ActualIntegerFrequencyQuotient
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



theorem nativeValue_continuous {room : NativeRoom A E W F N B} {τ ε : ℝ} {m : ℤ} {d : ℂ→X}
    (G : PatchDisk room τ ε m d) (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (he : e.baseSet=univ) :
    Continuous (fun p : rectangle × ActualBoundaryTwistStrip.Four=>nativeValue G e p.1 p.2) := by
  have hb : Continuous (nativeBase G) :=
    ((sourceMap_smooth τ ε).continuous.comp continuous_subtype_val).subtype_mk _
  let inp : rectangle × ActualBoundaryTwistStrip.Four→TangentBundle sourceModel ActualBoundaryTwistStrip.Four :=
    fun p=>⟨affine τ ε (multiPatch m p.1.val),ε • p.2⟩
  have hin : Continuous inp := by
    have hpair : Continuous (fun p : rectangle × ActualBoundaryTwistStrip.Four=>
        (affine τ ε (multiPatch m p.1.val),ε • p.2)) :=
      (((affine_smooth τ ε).continuous.comp (multi_smooth m).continuous).comp
        (continuous_subtype_val.comp continuous_fst)).prodMk (by fun_prop)
    convert! (tangentBundleModelSpaceHomeomorph sourceModel).symm.continuous.comp hpair using 1
  have htan : Continuous (fun p=>tangentMap sourceModel JFour room.chart (inp p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hx := G.chart_mem p.1.val p.1.property
    have hs := (room.smooth _ hx).contMDiffAt (room.chart.open_source.mem_nhds hx)
    exact (hs.continuousAt_tangentMap (by simp)).comp hin.continuousAt
  have hp : Continuous (fun p : rectangle × ActualBoundaryTwistStrip.Four=>
      (⟨nativeBase G p.1,nativePush G p.1 p.2⟩ : NativePullback d complexLens)) := by
    apply (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 4))
      (TangentSpace JFour) (fun z : complexLens=>d z)).continuous_iff.mpr
    refine (hb.comp continuous_fst).prodMk ?_
    apply htan.congr
    intro p
    change (⟨room.chart (affine τ ε (multiPatch m p.1.val)),
        mfderiv sourceModel JFour room.chart (affine τ ε (multiPatch m p.1.val)) (ε • p.2)⟩ : TangentBundle JFour X)=
      ⟨d (sourceMap τ ε p.1.val),nativePush G p.1 p.2⟩
    rw [G.point_eq p.1.val p.1.property]
    rfl
  have hquot := (nativeQuotient_continuous d complexLens).comp hp
  exact (e.continuousOn.comp_continuous hquot (fun p=>e.mem_source.mpr (by rw [he]; trivial))).snd

theorem actualTransition_continuous {room : NativeRoom A E W F N B} {τ ε : ℝ} {m : ℤ} {d : ℂ→X}
    (G : PatchDisk room τ ε m d) (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (he : e.baseSet=univ) (hlin : e.IsLinear ℝ) :
    Continuous (fun p : rectangle × ℂ=>actualTransition G e he hlin p.1 p.2) := by
  have h := (nativeValue_continuous G e he).comp
    (continuous_fst.prodMk (((modelLift_continuous m).comp continuous_fst).clm_apply continuous_snd))
  apply h.congr
  intro p
  exact (nativeLinear_value G e he hlin p.1 (multiRightInverse m p.1.val p.2)).symm
end Poincare4D.ActualIntegerNativeQuotientTransition
