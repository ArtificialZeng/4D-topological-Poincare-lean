import ManifoldArcEuclideanCoordinates

/-! Chain-rule readout for actual local coordinate extensions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Metric Topology Filter Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.ManifoldArcRealization
open Poincare4D.CleanArcRealization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem chart_coordinate_derivative
    (A : PartialDiffeomorph 𝓘(ℝ,FourSpace) I FourSpace M ∞)
    {f : ℂ → M} {F : ℂ → FourSpace} (hF : ContDiff ℝ ∞ F)
    {z : ℂ} (hz : F z∈A.source)
    (he : (fun p => A (F p))=ᶠ[𝓝 z] f) (v : ℂ) :
    mfderiv 𝓘(ℝ,ℂ) I f z v=
      mfderiv 𝓘(ℝ,FourSpace) I A (F z) (fderiv ℝ F z v) := by
  have hh := congrArg (fun L => L v)
    (he.symm.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := I))
  change mfderiv 𝓘(ℝ,ℂ) I f z v=
    mfderiv 𝓘(ℝ,ℂ) I (fun p => A (F p)) z v at hh
  rw [hh]
  erw [mfderiv_comp_apply (I' := 𝓘(ℝ,FourSpace)) z
    (A.mdifferentiableAt (by simp) hz)
    (hF.contMDiff.mdifferentiable (by simp) z)]
  congr 1
  have hd := congrArg (fun L => L v) (mfderiv_eq_fderiv (𝕜 := ℝ) (f := F) (x := z))
  exact hd

theorem injective_coordinate_derivative
    (A : PartialDiffeomorph 𝓘(ℝ,FourSpace) I FourSpace M ∞)
    {f : ℂ → M} {F : ℂ → FourSpace} (hF : ContDiff ℝ ∞ F)
    {z : ℂ} (hz : F z∈A.source)
    (he : (fun p => A (F p))=ᶠ[𝓝 z] f)
    (hi : Function.Injective (mfderiv 𝓘(ℝ,ℂ) I f z)) :
    Function.Injective (fderiv ℝ F z) := by
  intro u v huv
  apply hi
  rw [chart_coordinate_derivative A hF hz he u,chart_coordinate_derivative A hF hz he v,huv]

/-- Transversality is transported from the actual tangent spaces, not supplied
as a hypothesis on the newly extended Euclidean maps. -/
theorem disjoint_coordinate_derivative_ranges
    (A : PartialDiffeomorph 𝓘(ℝ,FourSpace) I FourSpace M ∞)
    {f g : ℂ → M} {F G : ℂ → FourSpace}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) {z q : ℂ}
    (hz : F z∈A.source) (hq : G q∈A.source) (heq : F z=G q)
    (he : (fun p => A (F p))=ᶠ[𝓝 z] f)
    (he' : (fun p => A (G p))=ᶠ[𝓝 q] g)
    (hd : Disjoint (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) I f z).toLinearMap)
      (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) I g q).toLinearMap)) :
    Disjoint (LinearMap.range (fderiv ℝ F z).toLinearMap)
      (LinearMap.range (fderiv ℝ G q).toLinearMap) := by
  apply Submodule.disjoint_def.mpr
  intro v hv hv'
  obtain ⟨u,hu⟩ := hv
  obtain ⟨u',hu'⟩ := hv'
  let L := mfderiv 𝓘(ℝ,FourSpace) I A (F z)
  have hzero : L v=0 := Submodule.disjoint_def.mp hd _
    ⟨u,by erw [chart_coordinate_derivative A hF hz he u];exact congrArg L hu⟩
    ⟨u',by erw [chart_coordinate_derivative A hG hq he' u',← heq];exact congrArg L hu'⟩
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) I ∞ A (F z) := ⟨A,hz,Set.eqOn_refl _ _⟩
  have hLi : Function.Injective L :=
    (hloc.mfderivToContinuousLinearEquiv (by simp)).injective
  exact hLi (by simpa only [map_zero] using hzero)

theorem not_mem_coordinate_derivative_range
    (A : PartialDiffeomorph 𝓘(ℝ,FourSpace) I FourSpace M ∞)
    {f g : ℂ → M} {F G : ℂ → FourSpace}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) {z q : ℂ}
    (hz : F z∈A.source) (hq : G q∈A.source) (heq : F z=G q)
    (he : (fun p => A (F p))=ᶠ[𝓝 z] f)
    (he' : (fun p => A (G p))=ᶠ[𝓝 q] g) (v : ℂ)
    (hd : mfderiv 𝓘(ℝ,ℂ) I g q v∉
      LinearMap.range (mfderiv 𝓘(ℝ,ℂ) I f z).toLinearMap) :
    fderiv ℝ G q v∉LinearMap.range (fderiv ℝ F z).toLinearMap := by
  rintro ⟨u,hu⟩
  apply hd
  refine ⟨u,?_⟩
  erw [chart_coordinate_derivative A hF hz he u,
    chart_coordinate_derivative A hG hq he' v,← heq,hu]

end Poincare4D.ManifoldArcRealization
