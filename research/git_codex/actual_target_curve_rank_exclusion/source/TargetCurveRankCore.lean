import SphereIntervalParameter

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualTargetCurveRankExclusion
open ManifoldRelativeImmersion
open ActualFixedSheetTransverseStep
open DifferentialGeometry.Topology (CellBoundary)

/-- The true mixed derivative factors through complex × real, of real dimension three. -/
theorem disk_curve_mixed_not_surjective
    (A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    ¬ Surjective (A.comp (ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 2))) -
      (B.comp L).comp (ContinuousLinearMap.snd ℝ ℂ (EuclideanSpace ℝ (Fin 2)))) := by
  intro hs
  let D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    A.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) - B.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)
  have hD : Surjective D := by
    intro w
    obtain ⟨⟨u, v⟩, huv⟩ := hs w
    exact ⟨(u, L v), huv⟩
  have hd := LinearMap.finrank_le_finrank_of_surjective (f := D.toLinearMap) hD
  norm_num [Module.finrank_prod] at hd

/-- The chain rule is on the actual source models and the original X tangent fibers. -/
theorem native_curve_mixed_not_surjective
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X] (β : ℂ → X) (γ : ℝ → X)
    (hβ : ContMDiff IPlane JFour ∞ β) (hγ : ContMDiff 𝓘(ℝ, ℝ) JFour ∞ γ)
    (q : MixedSpace) :
    ¬ Surjective
      ((show MixedVector →L[ℝ] EuclideanSpace ℝ (Fin 4) from
         mfderiv MixedModel JFour (β ∘ Prod.fst) q) -
       (show MixedVector →L[ℝ] EuclideanSpace ℝ (Fin 4) from
         mfderiv MixedModel JFour ((γ ∘ theta) ∘ Prod.snd) q)) := by
  have hg : ContMDiff SphereModel JFour ∞ (γ ∘ theta) := hγ.comp smooth_theta
  have hfst := mfderiv_comp q (hβ.mdifferentiableAt (x := q.1) (by simp))
    (mdifferentiableAt_fst : MDifferentiableAt MixedModel IPlane Prod.fst q)
  have hsnd := mfderiv_comp q (hg.mdifferentiableAt (x := q.2) (by simp))
    (mdifferentiableAt_snd : MDifferentiableAt MixedModel SphereModel Prod.snd q)
  have hcurve := mfderiv_comp q.2 (hγ.mdifferentiableAt (x := theta q.2) (by simp))
    (smooth_theta.mdifferentiableAt (x := q.2) (by simp))
  rw [hfst, hsnd, mfderiv_fst, mfderiv_snd, hcurve]
  exact disk_curve_mixed_not_surjective _ _ _

/-- Native mixed surjectivity excludes the whole image of an arbitrary fixed target curve. -/
theorem target_curve_disjoint_of_native_mixed
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X] (β : ℂ → X) (γ : ℝ → X)
    (hβ : ContMDiff IPlane JFour ∞ β) (hγ : ContMDiff 𝓘(ℝ, ℝ) JFour ∞ γ)
    (C : Set ℂ) (hC : NativeMixedSurjectiveOn β (γ ∘ theta) (C ×ˢ Set.univ)) :
    ∀ z ∈ C, ∀ t ∈ Set.Icc (0 : ℝ) 1, β z ≠ γ t := by
  intro z hz t ht he
  obtain ⟨u, hu⟩ := (range_theta.symm ▸ ht : t ∈ Set.range theta)
  have hq : (z, u) ∈ C ×ˢ Set.univ := ⟨hz, Set.mem_univ _⟩
  have heq : β z = (γ ∘ theta) u := by simpa only [Function.comp_apply, hu] using he
  exact native_curve_mixed_not_surjective β γ hβ hγ (z, u) (hC (z, u) hq heq)

end Poincare4D.ActualTargetCurveRankExclusion
