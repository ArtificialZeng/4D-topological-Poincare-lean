import EndpointDeterminantGeometry

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEndpointWhitneyDeterminants
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualOneCornerLowerCoefficient
open ActualZeroCornerLowerDeterminant ActualZeroCornerSignConstancy
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}


/-- Actual tube source includes the ZERO endpoint of the near-corner room. -/
theorem zero_endpoint_source (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    {t : ℝ} (ht : t ∈ Ico 0 (endpointRoom E)) : A.arcs.leftExtension t ∈ Q := by
  have hs : t < E.edges.F.width/8 := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.1,E.edges.F.width_pos]
  exact (E.edges.F.C₀.chart.source_subset
    (E.edges.F.C₀.patch.curves_source t
      (zero_lower_corner_axis_mem O T Q S a b A E.edges.F htime).1).1).2

/-- Actual reflected tube source includes the ONE endpoint. -/
theorem one_endpoint_source (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    {t : ℝ} (ht : t ∈ Ioc (1-endpointRoom E) 1) : A.arcs.leftExtension t ∈ Q := by
  have hs : 1-t < E.edges.F.width/8 := by
    have := min_le_right (1:ℝ) (E.edges.F.width/8)
    dsimp [endpointRoom] at ht
    linarith [ht.1]
  have htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.2,E.edges.F.width_pos]
  have hsrc : A.arcs.leftExtension t ∈ E.edges.F.C₁.chart.chart.source := by
    simpa only [sub_sub_cancel] using (E.edges.F.C₁.patch.curves_source (1-t)
      (one_lower_corner_axis_mem E.edges.F htime).1).1
  exact (E.edges.F.C₁.chart.source_subset hsrc).2

/-- Genuine native continuity of the canonical second-normal reading at any
actual point in the original second tube; this includes the intersections. -/
theorem canonical_reading_continuousAt_of_source
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ)
    (hsrc : A.arcs.leftExtension t ∈ Q) :
    ContinuousAt (canonicalSecondNormalReading E) t := by
  have hQ : normalSlice O T a (γL t) ∈ Q := by rwa [E.edges.F.left_arc]
  let u : ℝ → TangentBundle (𝓡∂ 4) X := fun q =>
    ⟨normalSlice O T a (γL q),
      lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) q⟩
  have hu : Continuous u := actual_lower_native_lift_continuous O T a γL _
    (CanonicalSphereArcNormal.canonicalNativeNormal_continuous γL (actual_ribbon_curve_smooth E.edges.F.P))
  have hN : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E2) ∞ (ambientNormal Q S) (u t).1 :=
    ambientNormal_smoothAt Q S hQ
  have hsnd : Continuous (fun p : TangentBundle 𝓘(ℝ,E2) E2 => p.2) :=
    (contMDiff_snd_tangentBundle_modelSpace E2 𝓘(ℝ,E2) (n:=∞)).continuous
  have hh := hsnd.continuousAt.comp
    ((hN.continuousAt_tangentMap (x₀:=u t) (by simp)).comp hu.continuousAt)
  convert hh using 1
  funext q
  change mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension q)
    (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) q) =
      mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a (γL q))
        (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) q)
  rw [E.edges.F.left_arc]

/-- Forward velocity continuity uses the genuine tangent map of the original
arc, never a global continuous ambient tangent-coordinate identification. -/
theorem forward_reading_continuousAt_of_source
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ)
    (hsrc : A.arcs.leftExtension t ∈ Q) :
    ContinuousAt (forwardNormalReading E) t := by
  let v : ℝ → TangentBundle 𝓘(ℝ,ℝ) ℝ := fun q => ⟨q,1⟩
  have hv : Continuous v :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  let u := tangentMap 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension ∘ v
  have hu : Continuous u := (A.arcs.left_smooth.continuous_tangentMap (by simp)).comp hv
  have hN : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E2) ∞ (ambientNormal Q S) (u t).1 :=
    ambientNormal_smoothAt Q S hsrc
  have hsnd : Continuous (fun p : TangentBundle 𝓘(ℝ,E2) E2 => p.2) :=
    (contMDiff_snd_tangentBundle_modelSpace E2 𝓘(ℝ,E2) (n:=∞)).continuous
  exact hsnd.continuousAt.comp
    ((hN.continuousAt_tangentMap (x₀:=u t) (by simp)).comp hu.continuousAt)

theorem endpointDelta_continuousAt_of_source
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ)
    (hsrc : A.arcs.leftExtension t ∈ Q) : ContinuousAt (endpointDelta E) t := by
  have hdet : Continuous (fun z : E2 × E2 => normalDet z.1 z.2) := by
    unfold normalDet
    fun_prop
  exact hdet.continuousAt.comp ((forward_reading_continuousAt_of_source E t hsrc).prodMk
    (canonical_reading_continuousAt_of_source E t hsrc))

theorem actual_endpoint_continuity (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ContinuousOn (endpointDelta E) (Ico 0 (endpointRoom E)) ∧
    ContinuousOn (endpointDelta E) (Ioc (1-endpointRoom E) 1) :=
  ⟨fun t ht => (endpointDelta_continuousAt_of_source E t (zero_endpoint_source E ht)).continuousWithinAt,
   fun t ht => (endpointDelta_continuousAt_of_source E t (one_endpoint_source E ht)).continuousWithinAt⟩

end Poincare4D.ActualEndpointWhitneyDeterminants
#print axioms Poincare4D.ActualEndpointWhitneyDeterminants.actual_endpoint_continuity
