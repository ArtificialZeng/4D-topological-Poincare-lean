import ActualFrameNormalContinuity
import DifferentialGeometry.Topology.Manifold.OrientationTransportVariation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeEndpointOrientation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualEndpointWhitneyDeterminants
open ActualEndpointIntersectionCoefficients ActualSphereCoorientationIndex
open ActualOrientedPlumbingSigns ActualIntersectionSign ManifoldRelativeImmersion
open CleanSphereArcs ActualWhitneyCircle
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open ActualNativeOrientationNextSpec

open CanonicalSphereArcNormal
open ActualMorseSphereNormalFraming (openInclusionDerivative)


variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

open DifferentialGeometry.Topology.Manifold

/-- A continuous total tangent section gives continuous vectors in any genuine preferred
chart containing its base curve. This is a transported assertion. -/
theorem preferred_chart_column_continuous
    {Y : Type} [TopologicalSpace Y] (p : X) (f : Y → X)
    (v : Y → NativeFour)
    (h : Continuous (fun y => (⟨f y,v y⟩ : TangentBundle JFour X)))
    (hf : ∀ y, f y∈(chartAt (EuclideanHalfSpace 4) p).source) :
    Continuous (fun y => preferredChartTangentEquiv JFour p (f y) (hf y) (v y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hc := ((trivializationAt NativeFour (TangentSpace JFour) p).toOpenPartialHomeomorph.continuousAt
    (show (⟨f y,v y⟩ : TangentBundle JFour X)∈
      (trivializationAt NativeFour (TangentSpace JFour) p).source from hf y)).comp (f := fun z : Y => (⟨f z,v z⟩ : TangentBundle JFour X)) h.continuousAt
  have he : (fun z => preferredChartTangentEquiv JFour p (f z) (hf z) (v z))=
      (fun z => ((trivializationAt NativeFour (TangentSpace JFour) p)
        (⟨f z,v z⟩ : TangentBundle JFour X)).2) := by
    funext z
    rw [preferredChartTangentEquiv_apply,
      ←TangentBundle.continuousLinearMapAt_trivializationAt (hf z)]
    exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (hf z) _
  rw [he]
  exact hc.snd

/-- On the finite-dimensional native model, continuity on every vector gives
operator-norm continuity. Proved by the finite native basis reconstruction. -/
theorem continuous_native_linear_family {Y : Type} [TopologicalSpace Y]
    (f : Y → NativeFour →L[ℝ] NativeFour)
    (h : ∀ v, Continuous (fun y => f y v)) : Continuous f := by
  let B := (Pi.basisFun ℝ (Fin 4)).map euclideanCoordinates4.symm.toLinearEquiv
  let c : Fin 4 → NativeFour →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj i).comp B.equivFunL.toContinuousLinearMap
  have he : f=fun y => ∑ i : Fin 4, (c i).smulRight (f y (B i)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    simp only [sum_apply,ContinuousLinearMap.smulRight_apply]
    change f y v=∑ i : Fin 4, B.repr v i • f y (B i)
    simpa only [map_sum,map_smul] using congrArg (f y) (B.sum_repr v).symm
  rw [he]
  exact continuous_finsetSum _ (fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ NativeFour NativeFour (c i)).continuous.comp (h (B i)))

/-- The real four-frame transported into one ambient preferred chart is an
operator-norm continuous family, on any continuous Icc parameterization in that chart. -/
theorem actual_preferred_chart_frame_continuous
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    {Y : Type} [TopologicalSpace Y] (τ : Y → Icc (0:ℝ) 1) (hτ : Continuous τ)
    (p : X) (hp : ∀ y, wholeTube Q S (b,γR (τ y))∈(chartAt (EuclideanHalfSpace 4) p).source) :
    Continuous (fun y => ((rightNativeFrame E (τ y) (τ y).property).trans
      (preferredChartTangentEquiv JFour p (wholeTube Q S (b,γR (τ y))) (hp y)) :
        NativeFour →L[ℝ] NativeFour)) := by
  apply continuous_native_linear_family
  intro v
  let w := splitEuclideanEquiv (euclideanCoordinates4 v)
  let c₀ := euclideanCoordinates2 w.2 0
  let c₁ := euclideanCoordinates2 w.2 1
  have ht : Continuous (fun y => ((τ y).val : ℝ)) := continuous_subtype_val.comp hτ
  have hn := preferred_chart_column_continuous p _ _
    ((right_normal_column_total_continuous E w.1).comp ht) hp
  have hv := preferred_chart_column_continuous p _ _
    ((right_velocity_column_total_continuous E).comp ht) hp
  have hc := preferred_chart_column_continuous p _ _
    ((right_cross_column_total_continuous E).comp ht) hp
  have he : (fun y => ((rightNativeFrame E (τ y) (τ y).property).trans
      (preferredChartTangentEquiv JFour p (wholeTube Q S (b,γR (τ y))) (hp y))) v)=
    (fun y => preferredChartTangentEquiv JFour p (wholeTube Q S (b,γR (τ y))) (hp y)
       (wholeTubeDerivativeAt Q S (b,γR (τ y)) ((ballInclusion b).symm w.1,0)) +
      c₀ • preferredChartTangentEquiv JFour p (wholeTube Q S (b,γR (τ y))) (hp y)
       (mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) JFour (normalSlice Q S b) (γR (τ y))
         (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) γR (τ y) 1)) +
      c₁ • preferredChartTangentEquiv JFour p (wholeTube Q S (b,γR (τ y))) (hp y)
       (mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) JFour (normalSlice Q S b) (γR (τ y))
         (canonicalNativeNormal γR (τ y)))) := by
    funext y
    change preferredChartTangentEquiv JFour p _ (hp y)
      (wholeTubeDerivativeAt Q S (b,γR (τ y))
        ((ballInclusion b).symm w.1,rightSpherePair E (τ y) (τ y).property w.2))=_
    rw [rightSpherePair_apply,normalSlice_derivative]
    have hs : ((ballInclusion b).symm w.1,
        sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) γR (τ y) 1)
          (canonicalNativeNormal γR (τ y)) w.2)=
        ((ballInclusion b).symm w.1,0) +
        c₀ • (0,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) γR (τ y) 1) +
        c₁ • (0,canonicalNativeNormal γR (τ y)) := by
      apply Prod.ext
      · simp
      · simp [sourcePair,c₀,c₁]
    rw [hs]
    simp only [map_add,map_smul]
    rfl
  change Continuous (fun y => ((rightNativeFrame E (τ y) (τ y).property).trans
      (preferredChartTangentEquiv JFour p (wholeTube Q S (b,γR (τ y))) (hp y))) v)
  rw [he]
  exact (hn.add ((continuous_const (y := c₀)).smul hv)).add ((continuous_const (y := c₁)).smul hc)

end Poincare4D.ActualNativeEndpointOrientation
