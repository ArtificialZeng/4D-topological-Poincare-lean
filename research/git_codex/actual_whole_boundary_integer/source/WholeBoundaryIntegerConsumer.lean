import WholeBoundaryIntegerCore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWholeBoundaryInteger
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Literal raw consumer, exactly the frozen same-beta/e/theta contract. -/
theorem exact_raw_whole_boundary_integer_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E)
    (F : C(Lens,X)) (N : Set WholeWhitneyCollar.Plane)
    (B : ProtectedGenericDisk W.collar F N)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (theta : WholeBoundarySection B), Nonempty (WholeBoundaryIntegerData B e he theta) :=
  wholeBoundaryIntegerTarget_holds

/-- Original A/D-only input. The actual endpoint-sign condition stays visible;
it supplies the canonical whole section, never a winding-zero premise. The
output integer is genuine and gives an IFF criterion, not its vanishing. -/
theorem original_AD_whole_boundary_integer
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (D : C(ClosedDisk,X))
    (hD : ∀ u : Circle, D ⟨u.val,sphere_subset_closedBall u.property⟩=circleMap A.arcs.pair u) :
    ∃ (γL γR : ℝ → CellBoundary 3)
      (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
      (W : OpenWholeCollar O T Q S a b E),
      RichBoundaryGeometry W ∧ ∃ e : Lens ≃ₜ ClosedDisk,
      ∃ he : BoundaryComparison e,
      ∃ F : C(Lens,X),
      (∀ t : unitInterval, F (lensDiam t)=A.arcs.leftExtension t) ∧
      (∀ t : unitInterval, F (lensUpper t)=A.arcs.rightExtension t) ∧
      ∃ N : Set WholeWhitneyCollar.Plane,
      IsOpen N ∧ frontier lens ⊆ N ∧ N ⊆ W.collar.neighborhood ∧
      (∀ z : Lens, z.val∈N → F z=W.collar.map z.val) ∧
      ∃ B : ProtectedGenericDisk W.collar F N,
      FinalBoundaryGeometry B ∧ TenSameBetaIdentities B ∧
      ((forwardNormalDeterminant E (endpointRoom E/2) *
          forwardNormalDeterminant E (1-endpointRoom E/2) < 0) →
        ∃ theta : WholeBoundarySection B, Nonempty (WholeBoundaryIntegerData B e he theta)) := by
  obtain ⟨γL,γR,E,W,hG,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,B,hfinal,hten⟩ :=
    expanded_original_same_beta_consumer X r s O T Q S a b A D hD
  refine ⟨γL,γR,E,W,hG,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,B,hfinal,hten,?_⟩
  intro hsign
  obtain ⟨theta⟩ := actualWholeBoundarySectionTarget_holds X r s O T Q S a b A γL γR E W F N B
    ((endpointCompatibility_iff_forward_product W).mpr hsign)
  exact ⟨theta,wholeBoundaryIntegerTarget_holds X r s O T Q S a b A γL γR E W F N B e he theta⟩

end Poincare4D.ActualWholeBoundaryInteger
#print axioms Poincare4D.ActualWholeBoundaryInteger.exact_raw_whole_boundary_integer_consumer
#print axioms Poincare4D.ActualWholeBoundaryInteger.original_AD_whole_boundary_integer
