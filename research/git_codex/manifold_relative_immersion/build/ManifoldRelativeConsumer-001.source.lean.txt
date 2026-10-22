import ChartInteriorControl

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeImmersion
open CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Expanded local CP1 consumer. The genuine chart is an explicit LOCAL
input, with derived cutoffs/range control, not an alleged full raw Final. -/
theorem exact_raw_chart_patch_smoothing
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (δ : ℂ→X) (hδ : Continuous δ)
    (V U B K : Set ℂ) (hV : IsOpen V) (hU : IsOpen U) (hB : IsCompact B) (hK : IsCompact K)
    (hKU : K⊆U) (hUB : U⊆B) (hBV : B⊆V) (hchart : MapsTo δ V e.source) :
    ∃ d : ℂ→X, (∀ z∈K, ContMDiffAt IPlane JFour ∞ d z) ∧
      (∀ z, ContMDiffAt IPlane JFour ∞ δ z → ContMDiffAt IPlane JFour ∞ d z) ∧
      Continuous d ∧ ∃ C : Set ℂ, IsCompact C ∧ C⊆U ∧
      (∀ z, z∉C → d=ᶠ[𝓝 z] δ) ∧ ∃ H : ContinuousMap (unitInterval × ℂ) X,
      (∀ z, H (0,z)=δ z ∧ H (1,z)=d z) ∧ (∀ t z, z∉U → H (t,z)=δ z) := by
  obtain ⟨d,hd,hold,hrep⟩ := chart_patch_smoothing e δ hδ hV hU hB hK hKU hUB hBV hchart
  exact ⟨d,hd,hold,hrep⟩

/-- Expanded native-derivative consumer preserving arbitrary old compact A.
No successful local output, C1 stability or desired homotopy is an input. -/
theorem exact_raw_chart_immersion
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (δ : ℂ→X) (hδ : ContMDiff IPlane JFour ∞ δ)
    (V U B K A : Set ℂ) (hV : IsOpen V) (hU : IsOpen U) (hB : IsCompact B)
    (hK : IsCompact K) (hA : IsCompact A) (hKU : K⊆U) (hUB : U⊆B) (hBV : B⊆V)
    (hchart : MapsTo δ V e.source) (himmA : ∀ z∈A, Injective (mfderiv IPlane JFour δ z)) :
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈K∪A, Injective (mfderiv IPlane JFour d z)) ∧ Continuous d ∧
      ∃ C : Set ℂ, IsCompact C ∧ C⊆U ∧ (∀ z, z∉C → d=ᶠ[𝓝 z] δ) ∧
      ∃ H : ContinuousMap (unitInterval × ℂ) X,
      (∀ z, H (0,z)=δ z ∧ H (1,z)=d z) ∧ (∀ t z, z∉U → H (t,z)=δ z) := by
  obtain ⟨d,hd,himm,hrep⟩ := chartSupportedImmersionTarget_holds e δ hδ V U B K A
    hV hU hB hK hA hKU hUB hBV hchart himmA
  exact ⟨d,hd,himm,hrep⟩

/-- Native finite cover from ORIGINAL raw working-image hypotheses alone.
There is no global-chart or successful replacement hypothesis here. -/
theorem original_raw_finite_cover (δ : ℂ→X) (hδ : Continuous δ)
    (S N U : Set ℂ) (hN : IsCompact N) (hU : IsOpen U) (hNU : N⊆U) (hUS : U⊆S)
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)) :
    ∃ (r : N→ℝ) (F : Finset N), (∀ z, 0<r z) ∧
      N⊆⋃ z∈F, Metric.ball (z:ℂ) (r z) ∧
      ∀ z : N, IsCompact (Metric.closedBall (z:ℂ) (3*r z)) ∧
        Metric.closedBall (z:ℂ) (3*r z)⊆U ∧
        MapsTo δ (Metric.closedBall (z:ℂ) (3*r z))
          ((chartAt (EuclideanHalfSpace 4) (δ z)).source ∩ JFour.interior X) :=
  finite_native_chart_cover δ hδ hN hU hNU (fun z hz=>hinterior z (hUS (hNU hz)))

/-- An actual degenerate branch of the frozen RAW target, with U=empty.
It uses the original map itself and the empty-support constant homotopy. -/
theorem empty_raw_modification (δ : ℂ→X) (hδ : Continuous δ)
    (S N : Set ℂ) (_hS : IsCompact S) (_hN : IsCompact N) (hNU : N⊆∅)
    (hsmooth : ∀ z, z∉N → ContMDiffAt IPlane JFour ∞ δ z)
    (himm : ∀ z∈S, z∉(∅:Set ℂ) → Injective (mfderiv IPlane JFour δ z))
    (_hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)) :
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour d z)) ∧ RelativeReplacement δ d ∅ := by
  exact ⟨δ,fun z=>hsmooth z (fun hz=>hNU hz),fun z hz=>himm z hz (notMem_empty z),
    relativeReplacement_refl δ hδ ∅⟩

end Poincare4D.ManifoldRelativeImmersion
