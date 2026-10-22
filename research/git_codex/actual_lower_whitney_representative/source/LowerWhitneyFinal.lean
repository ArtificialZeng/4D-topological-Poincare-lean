import LowerWhitneyCore
import CanonicalSphereNormal

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLowerWhitneyRepresentative
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The frozen raw target, with its canonical sphere producer ACTUALLY
supplied. No desired normal field, transversality, free frame or prescribed
boundary success remains as an input. -/
theorem actualLowerWhitneyRepresentativeTarget_holds :
    actualLowerWhitneyRepresentativeTarget O T Q S a b :=
  lower_representative_of_canonical_sphere_producer O T Q S a b
    CanonicalSphereArcNormal.canonicalSphereArcNormalTarget_holds

/-- RAW original A-only output; the exact same E/W selected by the already
proved original open-edge producer is retained. No replacement sphere lift
or independent collar is substituted to make the field work. -/
theorem original_actual_lower_whitney_representative
    (A : TubeArcData O T Q S a b) :
    ∃ (γL γR : ℝ → CellBoundary 3)
      (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
      (W : OpenWholeCollar O T Q S a b E)
      (ν : (t : ℝ) → TangentSpace 𝓘(ℝ,E2) (γL t)),
      (∀ t, normalSlice O T a (γL t) = A.arcs.leftExtension t) ∧
      (∀ t, normalSlice Q S b (γR t) = A.arcs.rightExtension t) ∧
      Continuous (fun t : ℝ => (⟨γL t,ν t⟩ : TangentBundle 𝓘(ℝ,E2) (CellBoundary 3))) ∧
      CanonicalSourceNormal γL ν ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        ν t ∉ ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1)) ∧
      Continuous (fun t : ℝ =>
        (⟨normalSlice O T a (γL t),lowerNativeLift O T a γL ν t⟩ : TangentBundle (𝓡∂ 4) X)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1,
        (Submodule.Quotient.mk
          (tangentSpaceCast (𝓡∂ 4) (normalSlice O T a (γL t)) (W.collar.map (diam t))
            (lowerNativeLift O T a γL ν t)) :
          TangentSpace (𝓡∂ 4) (W.collar.map (diam t)) ⧸
            (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range) ≠ 0 ∧
        quotientSheetImage (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t))
          (originalSheetTangent O T a (γL t)) =
          ℝ ∙ (Submodule.Quotient.mk
            (tangentSpaceCast (𝓡∂ 4) (normalSlice O T a (γL t)) (W.collar.map (diam t))
              (lowerNativeLift O T a γL ν t))) := by
  obtain ⟨γL,γR,E,W,hleft,hright,_hupper,_hgeometry⟩ :=
    originalOpenEdgeGeometryTarget_holds O T Q S a b A
  obtain ⟨ν,hcont,hformula,htrans,hcontLift,hclass⟩ :=
    actualLowerWhitneyRepresentativeTarget_holds O T Q S a b A γL γR E W
  exact ⟨γL,γR,E,W,ν,hleft,hright,hcont,hformula,htrans,hcontLift,
    fun t ht => ⟨hclass t ht,actual_whole_lower_class_spans_sheet_line A E W ν htrans ht⟩⟩

end Poincare4D.ActualLowerWhitneyRepresentative
#print axioms Poincare4D.ActualLowerWhitneyRepresentative.actualLowerWhitneyRepresentativeTarget_holds
#print axioms Poincare4D.ActualLowerWhitneyRepresentative.original_actual_lower_whitney_representative
