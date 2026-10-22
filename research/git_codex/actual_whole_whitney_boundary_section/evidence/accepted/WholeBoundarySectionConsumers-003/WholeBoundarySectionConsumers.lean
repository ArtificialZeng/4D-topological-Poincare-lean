import WholeBoundarySectionFinal
import WhitneyBoundaryFrameTarget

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

open ActualWhitneyCircle ActualWhitneyBoundaryFraming

/-- The SAME source comparison maps every actual boundary parameter back
to the literal lens frontier. Only its proved original branch/time equations
are used; no manifold-boundary invariance theorem or new source is chosen. -/
theorem comparison_inverse_frontier (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e) (u : Circle) :
    (e.symm ⟨u.val,sphere_subset_closedBall u.property⟩).val ∈ frontier lens := by
  by_cases hu : 0 ≤ u.val.im
  · obtain ⟨w,hw,ht,hs⟩ := he.1 (circleTime u)
    have hwu : w=u := circle_eq_of_time_and_side w u ht (iff_of_true hs hu)
    have hp : e.symm ⟨u.val,sphere_subset_closedBall u.property⟩=lensDiam (circleTime u) := by
      rw [←hwu,←hw,e.symm_apply_apply,ht]
    rw [hp]
    exact (lowerFrontier (circleTime u)).property
  · obtain ⟨w,hw,ht,hs⟩ := he.2 (circleTime u)
    have hwneg : w.val.im < 0 := by
      by_contra hn
      have hw0 : w.val.im=0 := le_antisymm hs (le_of_not_gt hn)
      have hend := circleTime_eq_of_im_zero w hw0
      rw [ht] at hend
      have hu0 := circleTime_endpoint_im_zero u hend
      exact hu hu0.ge
    have hwu : w=u := circle_eq_of_time_and_side w u ht
      (iff_of_false (not_le.mpr hwneg) hu)
    have hp : e.symm ⟨u.val,sphere_subset_closedBall u.property⟩=lensUpper (circleTime u) := by
      rw [←hwu,←hw,e.symm_apply_apply,ht]
    rw [hp]
    exact (upperFrontier (circleTime u)).property

def sourceLensHomeo : complexLens ≃ₜ Lens where
  toFun z := ⟨planeCoordinates z.val,z.property⟩
  invFun z := ⟨planeCoordinates.symm z.val,by
    change planeCoordinates (planeCoordinates.symm z.val) ∈ lens
    rw [planeCoordinates.apply_symm_apply]
    exact z.property⟩
  left_inv z := Subtype.ext (planeCoordinates.symm_apply_apply z.val)
  right_inv z := Subtype.ext (planeCoordinates.apply_symm_apply z.val)
  continuous_toFun := (planeCoordinates.continuous.comp continuous_subtype_val).subtype_mk (fun z => z.property)
  continuous_invFun := (planeCoordinates.symm.continuous.comp continuous_subtype_val).subtype_mk (fun z => by
    change planeCoordinates (planeCoordinates.symm z.val) ∈ lens
    rw [planeCoordinates.apply_symm_apply]
    exact z.property)

def sameSourceDiskHomeo (e : Lens ≃ₜ ClosedDisk) : complexLens ≃ₜ ClosedDisk := sourceLensHomeo.trans e

def circleFrontier (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e) (u : Circle) : Frontier :=
  ⟨(e.symm ⟨u.val,sphere_subset_closedBall u.property⟩).val,comparison_inverse_frontier e he u⟩

theorem circleFrontier_continuous (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e) :
    Continuous (circleFrontier e he) := by
  have hu : Continuous (fun u : Circle => (⟨u.val,sphere_subset_closedBall u.property⟩ : ClosedDisk)) :=
    continuous_subtype_val.subtype_mk _
  exact (continuous_subtype_val.comp (e.symm.continuous.comp hu)).subtype_mk _

variable {W : OpenWholeCollar O T Q S a b E}
  {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

def prescribedActualBoundarySection (B : ProtectedGenericDisk W.collar F N)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e) (θ : WholeBoundarySection B) :
    ActualBoundarySection B.beta complexLens (sameSourceDiskHomeo e) where
  value u := Submodule.Quotient.mk (θ.lift (circleFrontier e he u))
  continuous_value := by
    convert θ.quotient_continuous.comp (circleFrontier_continuous e he) using 1; rfl
  nonzero u := θ.nonzero (circleFrontier e he u)

/-- SAME selected E/W/beta core consumer of the ACTUAL UNCHANGED frozen
Target, additionally carrying its continuous nonzero section through SAME e
and the literal real-linear planeCoordinates, with no new frame/section input. -/
theorem same_beta_whole_section_consumer
    (B : ProtectedGenericDisk W.collar F N) (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (hcompat : EndpointCompatibility E) :
    ∃ θ : WholeBoundarySection B,
      ∃ sec : ActualBoundarySection B.beta complexLens (sameSourceDiskHomeo e),
        ∀ u : Circle, sec.value u=Submodule.Quotient.mk (θ.lift (circleFrontier e he u)) := by
  obtain ⟨θ⟩ := actualWholeBoundarySectionTarget_holds X r s O T Q S a b A γL γR E W F N B hcompat
  exact ⟨θ,prescribedActualBoundarySection B e he θ,fun _ => rfl⟩

/-- Expanded ORIGINAL A/D consumer, retaining the SAME γL/γR/E/W/e/F/N/beta
and all ten open native comparisons. The remaining compatibility is an
explicit computed actual determinant sign input; it is not inferred from
transversality. No winding-zero, extender, twist, embedding or DET is assumed. -/
theorem original_actual_whole_boundary_section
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
      RichBoundaryGeometry W ∧ ∃ e : Lens ≃ₜ ClosedDisk, BoundaryComparison e ∧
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
        ∃ θ : WholeBoundarySection B,
          ∃ sec : ActualBoundarySection B.beta complexLens (sameSourceDiskHomeo e),
            ∃ he' : BoundaryComparison e,
              ∀ u : Circle, sec.value u=Submodule.Quotient.mk (θ.lift (circleFrontier e he' u))) := by
  obtain ⟨γL,γR,E,W,hG,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,B,hfinal,hten⟩ :=
    expanded_original_same_beta_consumer X r s O T Q S a b A D hD
  refine ⟨γL,γR,E,W,hG,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,B,hfinal,hten,?_⟩
  intro hsign
  obtain ⟨θ,sec,hsec⟩ := same_beta_whole_section_consumer B e he ((endpointCompatibility_iff_forward_product W).mpr hsign)
  exact ⟨θ,sec,he,hsec⟩

end Poincare4D.ActualWholeWhitneyBoundarySection
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.same_beta_whole_section_consumer
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.original_actual_whole_boundary_section
