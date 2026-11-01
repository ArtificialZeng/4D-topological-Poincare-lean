import UnitCapRectangleAlgebra
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleCoordinates
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualUnitCapPrescribedSection ActualUnitCapNativeBottomCoordinates ActualIntegerFrequencyQuotient

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

lemma rectA_bottom_compat (L : UnitCapIntegerInsertionData E m caller)
    (Sec : UnitCapPrescribedSectionData L) (Bot : UnitCapBottomCoordinatesData L Sec) (u : Arc) :
    rectA L (bottomRect u)=Bot.A u := by
  apply ContinuousLinearEquiv.ext
  funext v
  calc
    rectA L (bottomRect u) v = actualA L u v := rfl
    _ = _ := (actualA_actual L u v).trans (Bot.A_actual u v).symm

lemma rectQ_bottom_compat (L : UnitCapIntegerInsertionData E m caller)
    (Sec : UnitCapPrescribedSectionData L) (Bot : UnitCapBottomCoordinatesData L Sec) (u : Arc) :
    rectQ L (bottomRect u)=Bot.Q u := by
  apply LinearEquiv.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro v
  have hAI : (rectA L (bottomRect u)).symm v=(Bot.A u).symm v :=
    congrArg (fun A : ActualUnitCapNativeBottomCoordinates.Four ≃L[ℝ] Native=>A.symm v) (rectA_bottom_compat L Sec Bot u)
  calc
    _ = multiReading m ((u : ℝ),0) ((rectA L (bottomRect u)).symm v) := rectQ_mk L (bottomRect u) v
    _ = multiReading m ((u : ℝ),0) ((Bot.A u).symm v) := congrArg (multiReading m ((u : ℝ),0)) hAI
    _ = _ := (Bot.Q_mk u v).symm

lemma rect_prescribed_bottom (L : UnitCapIntegerInsertionData E m caller)
    (Sec : UnitCapPrescribedSectionData L) (u : Arc) :
    rectQ L (bottomRect u) (Sec.sigma.value (bottomTheta L u))=bottomReading m (u : ℝ) := by
  obtain ⟨Bot⟩ := actual_chosen_unit_cap_bottom_coordinates X cap c theta0 beta a U E m caller L Sec
  exact (congrArg (fun Q : DiskNormalQuotient L.capNew (bottomSource L u) ≃ₗ[ℝ] ℂ=>
    Q (Sec.sigma.value (bottomTheta L u))) (rectQ_bottom_compat L Sec Bot u)).trans (Bot.prescribed_reading u)
end Poincare4D.ActualUnitCapNativeRectangleCoordinates
#print axioms Poincare4D.ActualUnitCapNativeRectangleCoordinates.rect_prescribed_bottom
