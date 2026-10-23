import OriginalComplexSourceOrientation
import ActualPreferredChartFrame

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalSignedCornerCoordinates
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualNativeStartData ManifoldRelativeImmersion CleanArcRealization
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualEndpointWhitneyDeterminants
open ActualEndpointIntersectionCoefficients ActualSphereCoorientationIndex
open ActualNativeEndpointOrientation ActualNativeOrientationNextSpec ActualIntersectionSign
open CanonicalSphereArcNormal
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] in
/-- A genuine total tangent section becomes continuous in the actual partial
ambient chart, on its actual target. No continuity of native tangent-coordinate
values is assumed. -/
theorem partial_chart_column_continuous
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    {Y : Type} [TopologicalSpace Y] (f : Y → X) (v : Y → NativeFour)
    (h : Continuous (fun y => (⟨f y,v y⟩ : TangentBundle JFour X)))
    (hf : ∀ y, f y ∈ Φ.target) :
    Continuous (fun y => mfderiv JFour (IPlane.prod IPlane) Φ.symm (f y) (v y)) := by
  have htm : Continuous (fun y => tangentMap JFour (IPlane.prod IPlane) Φ.symm
      (⟨f y,v y⟩ : TangentBundle JFour X)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact ((Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (hf y))).continuousAt_tangentMap (by simp)).comp
      h.continuousAt
  have hp := (contMDiff_equivTangentBundleProd (I := IPlane) (M := ℂ)
    (I' := IPlane) (M' := ℂ) (n := 0)).continuous.comp htm
  have hfst := (tangentBundleModelSpaceHomeomorph IPlane).continuous.comp hp.fst
  have hsnd := (tangentBundleModelSpaceHomeomorph IPlane).continuous.comp hp.snd
  exact hfst.snd.prodMk hsnd.snd

variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- Transport of the original second-tube frame into the SAME ambient chart. -/
def chartRightFrame (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hΦ : wholeTube Q S (b,γR t) ∈ Φ.target) : NativeFour ≃L[ℝ] FourSpace :=
  (rightNativeFrame E t ht).trans
    ((Φ.symm.isLocalDiffeomorphAt JFour (IPlane.prod IPlane) ∞ hΦ).mfderivToContinuousLinearEquiv (by simp))

/-- The full right frame is continuous only after actual transport into Phi;
this is the genuine geometric orientation factor used at both endpoints. -/
theorem chartRightFrame_continuous
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (hΦ : ∀ t ∈ Icc (0:ℝ) 1, wholeTube Q S (b,γR t) ∈ Φ.target) :
    Continuous (fun t : Icc (0:ℝ) 1 =>
      (chartRightFrame E Φ t t.property (hΦ t t.property) : NativeFour →L[ℝ] FourSpace)) := by
  apply continuous_clm_apply.mpr
  intro v
  let w := splitEuclideanEquiv (euclideanCoordinates4 v)
  let c₀ := euclideanCoordinates2 w.2 0
  let c₁ := euclideanCoordinates2 w.2 1
  let K (t : Icc (0:ℝ) 1) := mfderiv JFour (IPlane.prod IPlane) Φ.symm
    (wholeTube Q S (b,γR t))
  have hn := partial_chart_column_continuous Φ _ _
    ((right_normal_column_total_continuous E w.1).comp continuous_subtype_val)
    (fun t : Icc (0:ℝ) 1 => hΦ t t.property)
  have hv := partial_chart_column_continuous Φ _ _
    ((right_velocity_column_total_continuous E).comp continuous_subtype_val)
    (fun t : Icc (0:ℝ) 1 => hΦ t t.property)
  have hc := partial_chart_column_continuous Φ _ _
    ((right_cross_column_total_continuous E).comp continuous_subtype_val)
    (fun t : Icc (0:ℝ) 1 => hΦ t t.property)
  have he : (fun t : Icc (0:ℝ) 1 =>
      (chartRightFrame E Φ t t.property (hΦ t t.property)) v) =
      (fun t => K t (wholeTubeDerivativeAt Q S (b,γR t) ((ballInclusion b).symm w.1,0)) +
        c₀ • K t (mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) JFour (normalSlice Q S b) (γR t)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) γR t 1)) +
        c₁ • K t (mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) JFour (normalSlice Q S b) (γR t)
          (canonicalNativeNormal γR t))) := by
    funext t
    change K t (wholeTubeDerivativeAt Q S (b,γR t)
      ((ballInclusion b).symm w.1,rightSpherePair E t t.property w.2)) = _
    rw [rightSpherePair_apply,normalSlice_derivative]
    have hs : ((ballInclusion b).symm w.1,
        sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) γR t 1) (canonicalNativeNormal γR t) w.2) =
        ((ballInclusion b).symm w.1,0) +
        c₀ • (0,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) γR t 1) +
        c₁ • (0,canonicalNativeNormal γR t) := by
      apply Prod.ext
      · simp
      · simp [sourcePair,c₀,c₁]
    rw [hs]
    simp only [map_add,map_smul]
    rfl
  change Continuous (fun t : Icc (0:ℝ) 1 =>
    (chartRightFrame E Φ t t.property (hΦ t t.property)) v)
  rw [he]
  exact (hn.add ((continuous_const (y := c₀)).smul hv)).add ((continuous_const (y := c₁)).smul hc)

end Poincare4D.ActualOriginalSignedCornerCoordinates
