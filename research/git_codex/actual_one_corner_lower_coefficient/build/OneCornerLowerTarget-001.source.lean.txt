import LowerZeroCornerCoefficient

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOneCornerLowerCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

/-- The actual reflected lower axis lies in the original one-corner patch. -/
theorem one_lower_corner_axis_mem (F : FourCornerJoins O T Q S a b A γL γR)
    {t : ℝ} (ht : 1-t ∈ Ioo (-F.width) F.width) :
    (1-t,0) ∈ openSquare F.C₁.radius := by
  have h := one_upper_corner_axis_mem O T Q S a b A F ht
  exact ⟨h.2,h.1⟩

/-- Literal original C₁ column 1, evaluated on the reflected LOWER axis and
transported to the SAME actual whole disk's native tangent quotient. -/
def oneCornerLowerClass (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) :
    TangentSpace (𝓡∂ 4) (W.collar.map (diam t)) ⧸
      (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range :=
  let htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width :=
    ⟨by linarith [ht.2,E.edges.F.width_pos],by linarith [E.edges.F.width_pos]⟩
  Submodule.Quotient.mk (tangentSpaceCast (𝓡∂ 4) (E.edges.F.C₁.map (1-t,0))
    (W.collar.map (diam t))
    (actualNormalVector O T Q S a b E.edges.F.C₁.chart
      (fun σ => A.arcs.leftExtension (1-σ)) (fun σ => A.arcs.rightExtension (1-σ))
      E.edges.F.C₁.map E.edges.F.C₁.patch
        ⟨(1-t,0),one_lower_corner_axis_mem E.edges.F htime⟩ 1))

/-- Frozen raw original-geometry target. SAME γL and the actual canonical
sphere normal are retained. No desired normal/frame/coefficient/sign input.
The output coefficient is unique and nonzero, with NO positivity assertion. -/
def actualOneCornerLowerCoefficientTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8),
    oneCornerLowerClass W t ht hsmall ≠ 0 ∧ canonicalLowerClass W t ht ≠ 0 ∧
    ∃! c : ℝ, c ≠ 0 ∧ canonicalLowerClass W t ht = c • oneCornerLowerClass W t ht hsmall

end Poincare4D.ActualOneCornerLowerCoefficient
#print axioms Poincare4D.ActualOneCornerLowerCoefficient.actualOneCornerLowerCoefficientTarget
