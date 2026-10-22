import CoorientedBoundaryCore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCoorientedBoundaryPair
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
open ActualWholeBoundaryInteger ActualEndpointWhitneyDeterminants
open ActualEndpointIntersectionCoefficients ActualSphereCoorientationIndex
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

theorem exact_raw_cooriented_boundary_consumer
    (W : OpenWholeCollar O T Q S a b E) : actualBoundaryCoorientedPairTarget W :=
  actualBoundaryCoorientedPairTarget_holds W

/-- The original cooriented pair supplies the actual full boundary section;
the integer remains the genuine obstruction and is NOT asserted to vanish. -/
theorem whole_frontier_integer_of_cooriented_pair
    (W : OpenWholeCollar O T Q S a b E)
    {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}
    (B : ProtectedGenericDisk W.collar F N)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (hcancel : actualCoorientedArcIndex O T Q S a γL 0 +
      actualCoorientedArcIndex O T Q S a γL 1 = 0) :
    ∃ theta : WholeBoundarySection B, Nonempty (WholeBoundaryIntegerData B e he theta) := by
  have hc := (actualBoundaryCoorientedPairTarget_holds W).2.mpr hcancel
  obtain ⟨theta⟩ := actualWholeBoundarySectionTarget_holds X r s O T Q S a b A γL γR E W F N B hc
  exact ⟨theta,wholeBoundaryIntegerTarget_holds X r s O T Q S a b A γL γR E W F N B e he theta⟩

/-- Arbitrary regular curves at the SAME original intersection points give
the same criterion. No orientation of arbitrary native chart frames is used. -/
theorem whole_frontier_integer_of_independent_arc_pair
    (W : OpenWholeCollar O T Q S a b E)
    {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}
    (B : ProtectedGenericDisk W.collar F N)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (eta0 eta1 : ℝ → CellBoundary 3) (t0 t1 : ℝ)
    (hs0 : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ eta0)
    (hs1 : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ eta1)
    (hp0 : γL 0 = eta0 t0) (hp1 : γL 1 = eta1 t1)
    (hr0 : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) eta0 t0))
    (hr1 : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) eta1 t1))
    (hcancel : actualCoorientedArcIndex O T Q S a eta0 t0 +
      actualCoorientedArcIndex O T Q S a eta1 t1 = 0) :
    ∃ theta : WholeBoundarySection B, Nonempty (WholeBoundaryIntegerData B e he theta) := by
  rw [original_endpoint_index_independent E 0 (Or.inl rfl) eta0 t0 hs0 hp0 hr0,
    original_endpoint_index_independent E 1 (Or.inr rfl) eta1 t1 hs1 hp1 hr1] at hcancel
  apply whole_frontier_integer_of_cooriented_pair W B e he
  simpa only [actualCoorientedArcIndex,original_arcReadingDet_eq_endpointDelta E] using hcancel

/-- Raw original A/D-only producer. Its sole cancellation premise concerns
the true cooriented indices at the actual intersections 0,1, not nearby times.
No global algebraic intersection theorem or framing-zero is manufactured. -/
theorem original_AD_cooriented_whole_boundary_integer
    (A : TubeArcData O T Q S a b) (D : C(ClosedDisk,X))
    (hD : ∀ u : Circle, D ⟨u.val,Metric.sphere_subset_closedBall u.property⟩=circleMap A.arcs.pair u) :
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
      ((actualCoorientedArcIndex O T Q S a γL 0 +
          actualCoorientedArcIndex O T Q S a γL 1 = 0) →
        ∃ theta : WholeBoundarySection B, Nonempty (WholeBoundaryIntegerData B e he theta)) := by
  obtain ⟨γL,γR,E,W,hG,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,B,hfinal,hten⟩ :=
    expanded_original_same_beta_consumer X r s O T Q S a b A D hD
  exact ⟨γL,γR,E,W,hG,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,B,hfinal,hten,
    whole_frontier_integer_of_cooriented_pair W B e he⟩

end Poincare4D.ActualCoorientedBoundaryPair
#print axioms Poincare4D.ActualCoorientedBoundaryPair.exact_raw_cooriented_boundary_consumer
#print axioms Poincare4D.ActualCoorientedBoundaryPair.whole_frontier_integer_of_independent_arc_pair
#print axioms Poincare4D.ActualCoorientedBoundaryPair.original_AD_cooriented_whole_boundary_integer
