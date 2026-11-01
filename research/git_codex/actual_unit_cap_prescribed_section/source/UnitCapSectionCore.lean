import UnitCapSectionGeometry
import UnitCapSectionRay

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapPrescribedSection
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualOriginalSameCapBoundaryFrame ActualWhitneyBoundaryFraming ActualDoublePointNormalForm
open ActualGlobalBoundaryTwistInsertion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

lemma inside_column_not_tangent (L : UnitCapIntegerInsertionData E m caller)
    (hb : ∀ u : Circle,L.capNew (u : ℂ)=c ((u : ℂ),beta))
    (hsource : ∀ u : Circle,((u : ℂ),beta)∈c.source)
    (u : Circle) (hu : (u : ℂ)∈L.sourceChart '' sourceSupport L.eta) :
    markedColumn L.capNew c beta hb u 0 ∉ (mfderiv IPlane JFour L.capNew (u : ℂ)).range := by
  obtain ⟨s,hs,hV,hpoint⟩ := footprint_circle_coordinates L u hu
  have hrect : (s,(0 : ℝ))∈ClosedBoundaryTwistPatch.rectangle := ⟨hs,by norm_num⟩
  have hparam : unitSource theta0 L.P.epsilon (s,0)=(u : ℂ) :=
    (L.source_formula (s,0)).symm.trans hpoint
  have hbase : L.capNew (u : ℂ)=physicalPatch E L.P.epsilon m (s,0) := by
    rw [←hparam]
    exact L.rectangle_formula _ hrect
  have hrayBase : oldPrescribedRay c theta0 beta L.P.epsilon s 0=L.capNew (u : ℂ) := by
    simpa [oldPrescribedRay,hparam] using (hb u).symm
  have hray := actual_old_ray_is_literal_column L.capNew c theta0 beta L.P.epsilon s
    hb u hparam (hsource u) hrayBase
  obtain ⟨he,hder,hnot⟩ := L.P.prescribed_normal s hs
  have hnotColumn : (show EuclideanSpace ℝ (Fin 4) from
      L.P.epsilon • markedColumn L.capNew c beta hb u 0) ∉
      (show ActualUnitCapIntegerInsertion.Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv ActualUnitCapIntegerInsertion.planeModel JFour
          (physicalPatch E L.P.epsilon m) (s,0)).range := by
    rw [←hray]
    simpa only [transport_apply] using hnot
  have hR := plateau_native_range L (s,0) hV (by dsimp;linarith [L.eta_pos])
  have hrange :
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour L.capNew (u : ℂ)).range=
      (show ActualUnitCapIntegerInsertion.Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv ActualUnitCapIntegerInsertion.planeModel JFour
          (physicalPatch E L.P.epsilon m) (s,0)).range := by
    have hpointRange := congrArg (fun z : ℂ =>
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour L.capNew z).range) hpoint
    exact hpointRange.symm.trans hR
  intro hin
  apply hnotColumn
  rw [←hrange]
  exact Submodule.smul_mem _ L.P.epsilon hin

lemma outside_column_not_tangent (L : UnitCapIntegerInsertionData E m caller)
    (hb : ∀ u : Circle,L.capNew (u : ℂ)=c ((u : ℂ),beta))
    (M : MarkedBoundaryFrame cap c beta)
    (u : Circle) (hu : (u : ℂ)∉L.sourceChart '' sourceSupport L.eta) :
    markedColumn L.capNew c beta hb u 0 ∉ (mfderiv IPlane JFour L.capNew (u : ℂ)).range := by
  have hcol : (show EuclideanSpace ℝ (Fin 4) from markedColumn L.capNew c beta hb u 0)=
      (show EuclideanSpace ℝ (Fin 4) from markedColumn cap c beta M.boundary_eq u 0) :=
    (literal_column_native L.capNew hb u).trans (literal_column_native cap M.boundary_eq u).symm
  intro hin
  apply old_column_not_tangent M u
  change (show EuclideanSpace ℝ (Fin 4) from markedColumn L.capNew c beta hb u 0)∈
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour L.capNew (u : ℂ)).range at hin
  rw [outside_native_derivative L (u : ℂ) hu,hcol] at hin
  exact hin

lemma unitCapPrescribedSectionChosenTarget_holds : unitCapPrescribedSectionChosenTarget := by
  intro X _ _ _ _ cap hc _himm c theta0 beta a U E m caller L ha hcol hsource
  obtain ⟨M⟩ := markedBoundaryFrameTarget_holds X cap hc c beta a ha hcol hsource
  let hb := inserted_boundary_eq L ha hcol
  have hnot : ∀ u : Circle,markedColumn L.capNew c beta hb u 0 ∉
      (mfderiv IPlane JFour L.capNew (u : ℂ)).range := by
    intro u
    by_cases hu : (u : ℂ)∈L.sourceChart '' sourceSupport L.eta
    · exact inside_column_not_tangent L hb hsource u hu
    · exact outside_column_not_tangent L hb M u hu
  let sigma : ActualBoundarySection L.capNew disk (Homeomorph.refl _) := {
    value := fun u=>Submodule.Quotient.mk (markedColumn L.capNew c beta hb u 0)
    continuous_value := markedQuotientColumn_continuous L.capNew c beta hb hsource 0
    nonzero := by
      intro u hz
      exact hnot u ((Submodule.Quotient.mk_eq_zero _).mp hz) }
  exact ⟨{boundary_eq:=hb,non_tangent:=hnot,sigma:=sigma,sigma_value:=fun _=>rfl}⟩
end Poincare4D.ActualUnitCapPrescribedSection
#print axioms Poincare4D.ActualUnitCapPrescribedSection.unitCapPrescribedSectionChosenTarget_holds
