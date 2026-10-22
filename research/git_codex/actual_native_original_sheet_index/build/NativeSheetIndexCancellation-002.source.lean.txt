import NativeSheetIndexRawConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeOriginalSheetIndex
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open FramedSphereTransport TransverseSphereIntersections NormalTubeParallelTransversality
open ManifoldRelativeImmersion
open CleanSphereArcs ActualWhitneyCircle WholeWhitneyCollar ActualMatchedWhitneyCollar
open OpenEqOnWhitneyCollar ActualEndpointIntersectionCoefficients
open ActualSphereCoorientationIndex CanonicalSphereArcNormal ActualEndpointWhitneyDeterminants
open ActualNativeOrientationNextSpec ActualOriginalSphereIdentification
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open ActualNativeSheetIndexSpec
open ActualNativeEndpointOrientation

/-- A common actual unit factor preserves vanishing of the sum; this lemma
proves neither sum zero. -/
theorem unit_factor_sum_zero_iff (χ x₀ x₁ y₀ y₁ : ℤ)
    (hχ : χ=1 ∨ χ= -1) (h₀ : y₀=χ*x₀) (h₁ : y₁=χ*x₁) :
    (x₀+x₁=0 ↔ y₀+y₁=0) := by
  rw [h₀,h₁,←mul_add]
  rcases hχ with rfl|rfl
  · simp
  · rw [neg_one_mul]
    exact neg_eq_zero.symm

/-- Exact SAME selected original-band maps and actual original endpoints.
This is a vanishing-equivalence interface, not a vanishing producer or label assignment. -/
theorem original_band_two_endpoint_geometric_sum_zero_iff :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (a b : ℝ)
    (R : RegularBand U g a b) (c₂ c₃ : ℝ)
    (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
    (h₂ : c₂+(handleRadius D₂)^2/2 ∈ Icc a b)
    (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (h₃ : c₃-handleHeight D₃ ∈ Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b),
    let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
    let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
    let _ := bandLevelChartedSpace R hg t ht
    let _ : IsManifold JFour ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
      (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    let O := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
    let T := bandBeltTube D₂ h₂ B t ht
    let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
    let S := bandAttachingTube D₃ h₃ B t ht
    let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
    ∀ (oX : DifferentialGeometry.ManifoldOrientation JFour (FullLevel U g t) 4)
      (v : NormalBall (handleRadius D₂))
      (A : TubeArcData O T Q S v z₃) (γL γR : ℝ → CellBoundary 3)
      (_E : OpenTwoMatchedEdges O T Q S v z₃ A γL γR),
    let f := originalParallelBeltFamily D₂ h₂ B t ht v
    let k := originalAttachingFamily D₃ h₃ B t ht
    (orientedSphereIndex oX f k γL γR 0 0 + orientedSphereIndex oX f k γL γR 1 1=0 ↔
      actualCoorientedArcIndex O T Q S v γL 0 + actualCoorientedArcIndex O T Q S v γL 1=0) := by
  intro P _ _ _ _ U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold JFour ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  let O := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
  let T := bandBeltTube D₂ h₂ B t ht
  let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
  let S := bandAttachingTube D₃ h₃ B t ht
  let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
  dsimp only
  intro oX v A γL γR E
  have h₀time : (0:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
  have h₁time : (1:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
  have H := originalBandSphereIndexTarget_holds P U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht
    oX v A γL γR E
  have h₀ := H 0 (Or.inl rfl) γL γR 0 0
    (local_ribbon_curve_smooth E.edges.F.P) (local_ribbon_curve_smooth E.edges.F.V)
    (local_left_gamma_regular E 0 h₀time) (same_original_right_gamma_regular E 0 h₀time) rfl rfl
  have h₁ := H 1 (Or.inr rfl) γL γR 1 1
    (local_ribbon_curve_smooth E.edges.F.P) (local_ribbon_curve_smooth E.edges.F.V)
    (local_left_gamma_regular E 1 h₁time) (same_original_right_gamma_regular E 1 h₁time) rfl rfl
  have hχ := (nativeEndpointOrientationConstancyTarget_holds (FullLevel U g t) oX
    (handleRadius D₂) (handleRadius D₃) O T Q S v z₃ A γL γR E).2.1
  exact unit_factor_sum_zero_iff _ _ _ _ _ hχ h₀.2.2 h₁.2.2

end Poincare4D.ActualNativeOriginalSheetIndex
#print axioms Poincare4D.ActualNativeOriginalSheetIndex.original_band_two_endpoint_geometric_sum_zero_iff
