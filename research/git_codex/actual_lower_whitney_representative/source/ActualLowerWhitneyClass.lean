import SameOriginalGamma
import NativeSphereTangentLift

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLowerWhitneyRepresentative
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

/-- A genuinely transverse ORIGINAL sphere tangent vector gives a nonzero
class in the SAME whole collar's actual lower normal quotient. The sphere
field supplier remains explicit here and is discharged in the final raw
producer; neither the desired quotient class nor a free frame is assumed. -/
theorem actual_whole_lower_class_of_transverse_sphere_field
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E)
    (ν : (t : ℝ) → TangentSpace 𝓘(ℝ,E2) (γL t))
    (hν : ∀ t ∈ Icc (0:ℝ) 1,
      ν t ∉ ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (Submodule.Quotient.mk
      (tangentSpaceCast (𝓡∂ 4) (normalSlice O T a (γL t)) (W.collar.map (diam t))
        (lowerNativeLift O T a γL ν t)) :
      TangentSpace (𝓡∂ 4) (W.collar.map (diam t)) ⧸
        (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range) ≠ 0 := by
  have hcc : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have hbase : normalSlice O T a (γL t) = W.collar.map (diam t) :=
    (E.edges.F.left_arc t).trans (W.collar.left t hcc).symm
  have hG := actualCornerCollarGermsTarget_holds X r s O T Q S a b A γL γR E W
  have hline := (actual_whole_open_edge_lines_of_germs W hG ht).1.1
  intro hzero
  change (Submodule.Quotient.mk (lowerNativeLift O T a γL ν t) :
    VFour ⧸ (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range) = 0 at hzero
  have hdisk := (Submodule.Quotient.mk_eq_zero
    (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range).mp hzero
  have hsheet : lowerNativeLift O T a γL ν t ∈ originalSheetTangent O T a (γL t) :=
    ⟨ν t,rfl⟩
  have hint : lowerNativeLift O T a γL ν t ∈
      ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1) := by
    rw [←hline]
    exact ⟨hdisk,hsheet⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hint
  have he : (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γL t))
      (c • (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1)) =
        (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γL t)) (ν t) := by
    rw [map_smul,same_original_left_arc_velocity A E t]
    exact hc
  have hv := normalSlice_derivative_injective O T a (γL t) he
  exact hν t hcc (Submodule.mem_span_singleton.mpr ⟨c,hv⟩)

/-- The produced nonzero quotient class spans EXACTLY the original lower
sheet-prescribed quotient line, not an unrelated line from a free frame. -/
theorem actual_whole_lower_class_spans_sheet_line
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E)
    (ν : (t : ℝ) → TangentSpace 𝓘(ℝ,E2) (γL t))
    (hν : ∀ t ∈ Icc (0:ℝ) 1,
      ν t ∉ ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    quotientSheetImage (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t))
      (originalSheetTangent O T a (γL t)) =
      ℝ ∙ (Submodule.Quotient.mk
        (tangentSpaceCast (𝓡∂ 4) (normalSlice O T a (γL t)) (W.collar.map (diam t))
          (lowerNativeLift O T a γL ν t))) := by
  have hclass := actual_whole_lower_class_of_transverse_sphere_field A E W ν hν ht
  have hG := actualCornerCollarGermsTarget_holds X r s O T Q S a b A γL γR E W
  have hdim := (actual_whole_open_edge_lines_of_germs W hG ht).1.2
  apply eq_span_singleton_of_mem_of_finrank_eq_one hdim _ hclass
  change Submodule.Quotient.mk (lowerNativeLift O T a γL ν t) ∈
    (originalSheetTangent O T a (γL t)).map
      (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range.mkQ
  exact ⟨lowerNativeLift O T a γL ν t,⟨ν t,rfl⟩,rfl⟩

end Poincare4D.ActualLowerWhitneyRepresentative
#print axioms Poincare4D.ActualLowerWhitneyRepresentative.actual_whole_lower_class_of_transverse_sphere_field

#print axioms Poincare4D.ActualLowerWhitneyRepresentative.actual_whole_lower_class_spans_sheet_line
