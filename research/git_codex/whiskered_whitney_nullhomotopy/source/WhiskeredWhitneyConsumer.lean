import WhiskeredSphereNullhomotopy
import WhitneyCircleLoopAdapter
import ActualWhitneyCircleConsumer

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped unitInterval

namespace Poincare4D.WhiskeredWhitney
universe w
open CleanSphereArcs ActualWhitneyCircle

/-- Both actual label comparisons and the original Circle/disk adapter are
discharged here. The final consumer has no ambient-SC, loop-nullhomotopy,
circle-nullhomotopy, or disk premise. -/
theorem sphereWhiskeredWhitneyTarget_holds : sphereWhiskeredWhitneyTarget.{w} := by
  intro V _ _ f g hf hg W A hleft hright aₓ aᵧ bₓ bᵧ hf₀ hf₁ hg₀ hg₁ pₓ pᵧ qₓ qᵧ he
  have hpaths := actual_clean_arcs_homotopic_of_labels f g hf hg W A hleft hright
    aₓ aᵧ bₓ bᵧ hf₀ hf₁ hg₀ hg₁ pₓ pᵧ qₓ qᵧ he
  have hloop : (cleanWhitneyLoop A).Homotopic (Path.refl (A.left 0)) :=
    homotopic_paths_loop_null _ _ hpaths
  have hc := conjugate_null (arcConjugatingPath W A hf₀ pₓ) _ hloop
  have hd := whitneyCircleLoopAdapterTarget_holds V A hloop
  exact ⟨hloop,hc,hd.1,circleMap_isClosedEmbedding A,hd.2⟩

section Native
open ProperCobordism ActualRegularMiddleLevelBoundary ActualDETLevelComponent

/-- The original working component, with G literally its based fundamental
group. This removes ActualWorkingComponentSC from the filling step, replacing
it by equality of the two actual whiskered intersection labels. All points,
sphere maps, circle values and disk values remain in this SAME component. -/
theorem actual_component_whiskered_whitney_filling
    {P : Type} [TopologicalSpace P] [T2Space P]
    (U : TopologicalSpace.Opens P) (g : CappedCylinder (U : Set P) → ℝ) (c : ℝ)
    (v₀ : FullLevel U g c)
    (f h : C(SphereTwo,LevelComponent U g c v₀)) (hf : Injective f) (hh : Injective h)
    (W : SheetWhiskers f h) (A : CleanArcPair (LevelComponent U g c v₀))
    (hleft : ∀ t, A.left t ∈ range f) (hright : ∀ t, A.right t ∈ range h)
    (aₓ aᵧ bₓ bᵧ : SphereTwo)
    (hf₀ : f aₓ = A.left 0) (hf₁ : f aᵧ = A.left 1)
    (hh₀ : h bₓ = A.left 0) (hh₁ : h bᵧ = A.left 1)
    (pₓ : Path W.leftAnchor aₓ) (pᵧ : Path W.leftAnchor aᵧ)
    (qₓ : Path W.rightAnchor bₓ) (qᵧ : Path W.rightAnchor bᵧ)
    (he : whiskeredIntersectionLabel W (hf₀.trans hh₀.symm) pₓ qₓ =
      whiskeredIntersectionLabel W (hf₁.trans hh₁.symm) pᵧ qᵧ) :
    (circleMap A).Nullhomotopic ∧ IsClosedEmbedding (circleMap A) ∧
      ∃ D : C(ClosedDisk,LevelComponent U g c v₀), ∀ z : Circle,
        D ⟨z.val,sphere_subset_closedBall z.property⟩ = circleMap A z :=
  (sphereWhiskeredWhitneyTarget_holds _ f h hf hh W A hleft hright
    aₓ aᵧ bₓ bᵧ hf₀ hf₁ hh₀ hh₁ pₓ pᵧ qₓ qᵧ he).2.2

end Native
end Poincare4D.WhiskeredWhitney
