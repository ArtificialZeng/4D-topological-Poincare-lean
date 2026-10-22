import WholeBoundaryMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWholeWhitneyBoundarySection
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

/-- Expanded ORIGINAL A/D consumer. It preserves the chosen e, EXACT rich
E/W, final beta and all ten OPEN native comparisons. The forward determinant
product is visibly an unclosed pairing input; transversality does NOT close
it. This theorem supplies actual transition prerequisites, NOT theta. -/
theorem expanded_original_boundary_transition_consumer
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (D : C(ActualWhitneyCircle.ClosedDisk,X))
    (hD : ∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ =
      ActualWhitneyCircle.circleMap A.arcs.pair z) :
    ∃ (γL γR : ℝ → CellBoundary 3)
      (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
      (W : OpenWholeCollar O T Q S a b E),
      RichBoundaryGeometry W ∧ ∃ e : Lens ≃ₜ ActualWhitneyCircle.ClosedDisk,
      BoundaryComparison e ∧ ∃ F : C(Lens,X),
      (∀ t : unitInterval, F (lensDiam t)=A.arcs.leftExtension t) ∧
      (∀ t : unitInterval, F (lensUpper t)=A.arcs.rightExtension t) ∧
      ∃ N : Set WholeWhitneyCollar.Plane,
      IsOpen N ∧ frontier lens ⊆ N ∧ N ⊆ W.collar.neighborhood ∧
      (∀ z : Lens, z.val ∈ N → F z = W.collar.map z.val) ∧
      ∃ B : ProtectedGenericDisk W.collar F N,
      FinalBoundaryGeometry B ∧ TenSameBetaIdentities B ∧
      (EndpointCompatibility E ↔
        forwardNormalDeterminant E (endpointRoom E/2) *
          forwardNormalDeterminant E (1-endpointRoom E/2) < 0) ∧
      ((forwardNormalDeterminant E (endpointRoom E/2) *
          forwardNormalDeterminant E (1-endpointRoom E/2) < 0) →
        ∃ ε : ℝ, (ε=1 ∨ ε= -1) ∧
          (∀ t ∈ Ioo 0 (endpointRoom E), 0 < ε * zeroRatio E t) ∧
          (∀ t ∈ Ioo (1-endpointRoom E) 1, 0 < ε * oneCornerDeterminantRatio E t)) ∧
      (∀ side : Bool, Continuous (fun q : CornerRoom E =>
        (⟨E.edges.F.C₀.map (cornerAxis side q),zeroCornerNative E side q⟩ : TangentBundle JFour X))) ∧
      (∀ side : Bool, Continuous (fun q : CornerRoom E =>
        (⟨E.edges.F.C₁.map (cornerAxis side q),oneCornerNative E side q⟩ : TangentBundle JFour X))) ∧
      ∀ (t : ℝ) (_ht : t ∈ Ioo (0:ℝ) 1),
        (Submodule.Quotient.mk (tangentSpaceCast JFour (normalSlice O T a (γL t))
          (B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam t)))
          (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t)) :
          DiskNormalQuotient B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam t))) ≠ 0 ∧
        (Submodule.Quotient.mk (tangentSpaceCast JFour (normalSlice Q S b (γR t))
          (B.beta (planeCoordinates.symm (upper t)))
          (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t)))) :
          DiskNormalQuotient B.beta (planeCoordinates.symm (upper t))) ≠ 0 := by
  obtain ⟨γL,γR,E,W,hG,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,B,hfinal,hten⟩ :=
    expanded_original_same_beta_consumer X r s O T Q S a b A D hD
  refine ⟨γL,γR,E,W,hG,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,B,hfinal,hten,
    endpointCompatibility_iff_forward_product W,?_,zeroCornerNative_continuous E,
    oneCornerNative_continuous E,?_⟩
  · intro h
    exact compatible_single_sign W ((endpointCompatibility_iff_forward_product W).mpr h)
  · intro t ht
    exact ⟨beta_canonical_lower_ne_zero B ht,beta_upper_normal_ne_zero B ht⟩

end Poincare4D.ActualWholeWhitneyBoundarySection
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.expanded_original_boundary_transition_consumer
