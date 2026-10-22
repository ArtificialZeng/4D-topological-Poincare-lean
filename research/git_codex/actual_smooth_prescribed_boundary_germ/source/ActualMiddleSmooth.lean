import ActualCornerSmooth

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothPrescribedBoundaryGerm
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


open ActualPrescribedFramingConsumerSpec


open ActualZeroFramingNextSpec ActualMorseSphereNormalFraming

theorem native_constant_smul_smooth (f : ℝ→X) (v : ∀ t,TangentSpace JFour (f t))
    (hf : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ f)
    (hv : ContMDiff 𝓘(ℝ,ℝ) JFour.tangent ∞
      (fun t=>(⟨f t,v t⟩ : TangentBundle JFour X))) (c : ℝ) :
    ContMDiff 𝓘(ℝ,ℝ) JFour.tangent ∞
      (fun t=>(⟨f t,c • v t⟩ : TangentBundle JFour X)) := by
  intro t
  let et := trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace JFour) (f t)
  have he : f t∈et.baseSet := mem_baseSet_trivializationAt _ _ _
  have hv' := (et.contMDiffAt_iff (et.mem_source.mpr he)).mp (hv t)
  apply (et.contMDiffAt_iff (et.mem_source.mpr he)).mpr
  refine ⟨hf.contMDiffAt,?_⟩
  apply ((contMDiffAt_const : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun _ : ℝ=>c) t).smul hv'.2).congr_of_eventuallyEq
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (et.open_baseSet.mem_nhds he)] with y hy
  exact (et.linear ℝ hy).map_smul c (v y)

theorem tubeCoordinateLift_smooth (γ : ℝ→CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (w : ℝ→E2) (hw : ContDiff ℝ ∞ w) :
    ContMDiff 𝓘(ℝ,ℝ) JFour.tangent ∞ (fun t=>
      (⟨normalSlice O T a (γ t),tubeCoordinateLift O T a (γ t) (w t)⟩ : TangentBundle JFour X)) := by
  let L := openInclusionDerivative («I» :=𝓘(ℝ,E2)) (normalBallOpen r) a
  have hn : ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,E2)).tangent ∞ (fun t=>
      (⟨a,L.symm (w t)⟩ : TangentBundle 𝓘(ℝ,E2) (NormalBall r))) := by
    intro t
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨contMDiffAt_const,?_⟩
    let et := trivializationAt E2 (TangentSpace 𝓘(ℝ,E2)) a
    let K : TangentSpace 𝓘(ℝ,E2) a→L[ℝ]E2 :=
      (et.continuousLinearEquivAt ℝ a (mem_baseSet_trivializationAt _ _ _)).toContinuousLinearMap
    let M : E2→L[ℝ]E2 := K.comp L.symm.toContinuousLinearMap
    exact (M.contDiff.comp hw).contMDiff.contMDiffAt
  have hs : ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,E2)).tangent ∞
      (fun t=>(⟨γ t,0⟩ : TangentBundle 𝓘(ℝ,E2) (CellBoundary 3))) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ,E2)) (F:=E2)).comp hγ
  have hp := (contMDiff_equivTangentBundleProd_symm
    («I» :=𝓘(ℝ,E2)) (M:=NormalBall r) (I':=𝓘(ℝ,E2)) (M':=CellBoundary 3) (n:=∞)).comp (hn.prodMk hs)
  have hh := ((NormalTubeParallelTransversality.wholeTube_smooth O T).contMDiff_tangentMap
    (m:=∞) (by simp)).comp hp
  convert! hh using 1
  funext t
  apply congrArg (fun v : TangentSpace JFour (normalSlice O T a (γ t))=>
    (⟨normalSlice O T a (γ t),v⟩ : TangentBundle JFour X))
  change wholeTubeDerivativeAt O T (a,γ t) (L.symm (w t),0)=
    mfderiv NormalProductModel JFour (NormalTubeParallelTransversality.wholeTube O T)
      (a,γ t) (L.symm (w t),0)
  rw [←wholeTubeDerivativeAt_eq]
  rfl

/-- BOTH actual prescribed middle vector fields are native smooth curves. -/
theorem middleNative_smooth (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (c : ℝ) (side : Bool) :
    ContMDiff 𝓘(ℝ,ℝ) JFour.tangent ∞
      (fun t=>(⟨edgeBase E side t,middleNative E c side t⟩ : TangentBundle JFour X)) := by
  cases side
  · have hγ := actual_ribbon_curve_smooth E.edges.F.P
    have hv := ((normalSlice_smooth O T a).contMDiff_tangentMap (m:=∞) (by simp)).comp
      (CanonicalSphereArcNormal.canonicalNativeNormal_smooth γL hγ)
    exact native_constant_smul_smooth (fun t=>normalSlice O T a (γL t)) _
      ((normalSlice_smooth O T a).comp hγ) hv c
  · apply tubeCoordinateLift_smooth γR (actual_ribbon_curve_smooth E.edges.F.V)
    have he : normalQuarterTurn=(MixedCornerFrame.quarterTurn : E2→E2) := by
      funext x
      ext i
      fin_cases i <;> rfl
    rw [he]
    exact MixedCornerFrame.quarterTurn.contDiff.comp E.edges.F.V.normal_smooth
end Poincare4D.ActualSmoothPrescribedBoundaryGerm
