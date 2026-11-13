import HNFStatements
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem HNFimmersion {k : ℕ} {s : Set (MS k)} {f : MS k → W U}
    {g : W U → MS k} (hf : ContMDiffOn 𝓘(ℝ, MS k) nativeModel ∞ f s)
    (hg : ContMDiffOn nativeModel 𝓘(ℝ, MS k) ∞ g (f '' s))
    (hleft : ∀ w ∈ s, g (f w) = w) (hu : UniqueMDiffOn 𝓘(ℝ, MS k) s)
    (w : MS k) (hw : w ∈ s) :
    Injective (mfderivWithin 𝓘(ℝ, MS k) nativeModel f s w) := by
  have hc := mfderivWithin_comp w
    (hg.mdifferentiableOn (by simp) _ ⟨w, hw, rfl⟩)
    (hf.mdifferentiableOn (by simp) w hw) (by intro x hx; exact ⟨x, hx, rfl⟩)
    (hu w hw)
  have hid := mfderivWithin_congr (I := 𝓘(ℝ, MS k)) (I' := 𝓘(ℝ, MS k))
    (f := id) (f₁ := g ∘ f) hleft (hleft w hw)
  rw [mfderivWithin_id (hu w hw)] at hid
  have hinj : Injective (mfderivWithin 𝓘(ℝ, MS k) 𝓘(ℝ, MS k) (g ∘ f) s w) := by
    rw [hid]
    exact (tangentSpaceCast _ _ _).injective.comp (fun _ _ h => h)
  intro v v' hv
  apply hinj
  rw [hc]
  exact congrArg (mfderivWithin nativeModel 𝓘(ℝ, MS k) g (f '' s) (f w)) hv
end Poincare4D.H1.Handle
