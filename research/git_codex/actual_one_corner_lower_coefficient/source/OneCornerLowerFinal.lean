import OneCornerLowerGeometry

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOneCornerLowerCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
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

/-- Unique nonzero real scalar in the actual one-dimensional original sheet
image. This theorem makes no assertion that the scalar is positive. -/
theorem actual_one_corner_lower_coefficient (W : OpenWholeCollar O T Q S a b E)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) :
    ∃! c : ℝ, c ≠ 0 ∧ canonicalLowerClass W t ht = c • oneCornerLowerClass W t ht hsmall := by
  let L := quotientSheetImage (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t))
    (originalSheetTangent O T a (γL t))
  have hvL : oneCornerLowerClass W t ht hsmall ∈ L :=
    ⟨oneCornerVector E t ht hsmall,(actual_one_corner_vector_readings W t ht hsmall).1,rfl⟩
  have hv0 := actual_one_corner_lower_class_ne_zero W t ht hsmall
  have hw0 := canonical_lower_class_ne_zero W t ht
  have hwL : canonicalLowerClass W t ht ∈ L :=
    ⟨lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t,
      ⟨CanonicalSphereArcNormal.canonicalNativeNormal γL t,rfl⟩,rfl⟩
  have hG := actualCornerCollarGermsTarget_holds X r s O T Q S a b A γL γR E W
  have hdim : Module.finrank ℝ L = 1 := (actual_whole_open_edge_lines_of_germs W hG ht).1.2
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hdim hvL hv0
  rw [hspan] at hwL
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hwL
  have hc0 : c ≠ 0 := by
    intro he
    apply hw0
    rw [←hc,he,zero_smul]
  refine ⟨c,⟨hc0,hc.symm⟩,?_⟩
  intro d hd
  exact (smul_left_injective ℝ hv0) (hd.2.symm.trans hc.symm)

theorem actualOneCornerLowerCoefficientTarget_holds :
    actualOneCornerLowerCoefficientTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) := by
  intro A γL γR E W t ht hs
  exact ⟨actual_one_corner_lower_class_ne_zero W t ht hs,
    canonical_lower_class_ne_zero W t ht,actual_one_corner_lower_coefficient W t ht hs⟩

end Poincare4D.ActualOneCornerLowerCoefficient
#print axioms Poincare4D.ActualOneCornerLowerCoefficient.actualOneCornerLowerCoefficientTarget_holds
