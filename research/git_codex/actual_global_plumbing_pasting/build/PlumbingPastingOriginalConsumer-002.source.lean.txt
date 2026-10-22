import PlumbingPastingOriginalTarget
import PlumbingPastingFinalConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval Classical
namespace Poincare4D.ActualGlobalPlumbingPasting
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge ActualImmersionSelfPairs
open ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling
open NormalTubeParallelTransversality ActualWhitneyCircle ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
open SameRichCollarGenericDisk ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

/-- Actual coordinate-source homeomorphism; no extra geometric premise. -/
def complexLensHomeomorph : (planeCoordinates⁻¹'lens) ≃ₜ Lens where
  toFun z := ⟨planeCoordinates z.val,z.property⟩
  invFun z := ⟨planeCoordinates.symm z.val,by simpa using z.property⟩
  left_inv z := by apply Subtype.ext; exact planeCoordinates.symm_apply_apply z.val
  right_inv z := by apply Subtype.ext; exact planeCoordinates.apply_symm_apply z.val
  continuous_toFun := (planeCoordinates.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (planeCoordinates.symm.continuous.comp continuous_subtype_val).subtype_mk (fun z=>by simpa using z.property)

theorem originalADPlumbingTarget_holds : originalADPlumbingTarget := by
  intro X _ _ _ _ r s O T Q S a b A D hD
  obtain ⟨γL,γR,E,W,hG,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,⟨B⟩⟩ :=
    SameRichCollarGenericDisk.exact_original_raw_target X r s O T Q S a b A D hD
  let _ : ContractibleSpace ClosedDisk :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0,by simp⟩
  let _ : ContractibleSpace Lens := e.contractibleSpace
  let _ : ContractibleSpace (planeCoordinates⁻¹'lens) := complexLensHomeomorph.contractibleSpace
  have hC := exact_old_full_raw_target_holds X B.beta B.smooth (planeCoordinates⁻¹'lens)
    (compact_coordinate_preimage isCompact_lens) B.rank B.interior_target B.points B.centers_interior
  exact ⟨γL,γR,E,W,hG,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,B,hC⟩

/-- Expanded ORIGINAL A/D-only consumer, retaining this SAME W, beta and P. -/
theorem expanded_original_AD_plumbing_consumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (D : C(ClosedDisk,X)),
    (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩=circleMap A.arcs.pair z) →
    ∃ (γL γR : ℝ → CellBoundary 3)
      (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
      (W : OpenWholeCollar O T Q S a b E),
      RichBoundaryGeometry W ∧ ∃ e : Lens ≃ₜ ClosedDisk,
      BoundaryComparison e ∧ ∃ F : C(Lens,X),
      (∀ t : unitInterval, F (lensDiam t)=A.arcs.leftExtension t) ∧
      (∀ t : unitInterval, F (lensUpper t)=A.arcs.rightExtension t) ∧
      ∃ N : Set WholeWhitneyCollar.Plane, IsOpen N ∧ frontier lens⊆N ∧ N⊆W.collar.neighborhood ∧
      (∀ z : Lens, z.val∈N → F z=W.collar.map z.val) ∧
      ∃ B : ProtectedGenericDisk W.collar F N,
      Nonempty (CompatiblePlumbingData B.beta (planeCoordinates⁻¹'lens) B.points) := originalADPlumbingTarget_holds

end Poincare4D.ActualGlobalPlumbingPasting
