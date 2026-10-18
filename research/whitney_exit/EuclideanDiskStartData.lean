import ActualEndpointClearing
import WhitneyGeneralPosition

/-! Euclidean difference-transversality supplies actual start endpoint charts,
with the entire external source fibre retained in the uniqueness hypothesis. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.WhitneyExit
open Set Filter Metric Topology Function
open CoreReembedding CoreReembedding.ActualEndpointClearing
open CoreReembedding.FiniteActualDiskClearing CoreReembedding.WhitneyGeneralPosition
open scoped ContDiff Manifold

/-- The actual manifold tangent plane agrees with the Euclidean derivative
range for a Euclidean source and target. -/
theorem tangentPlane_eq_range (f : ℂ → WhitneyGeneralPosition.Ambient) (x : ℂ) :
    tangentPlane f x = LinearMap.range (fderiv ℝ f x).toLinearMap := by
  apply SetLike.coe_injective
  rw [tangentPlane_coe, mfderiv_eq_fderiv]
  ext v
  constructor
  · rintro ⟨w,⟨u,rfl⟩,rfl⟩
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) x) u,?_⟩
    simp
  · rintro ⟨u,rfl⟩
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm ((fderiv ℝ f x) u),?_,by simp⟩
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u,?_⟩
    simp

/-- Injectivity of the actual difference derivative excludes a common
nonzero vector in the two actual tangent planes. -/
theorem disjoint_tangent_of_difference_injective
    (d f : ℂ → WhitneyGeneralPosition.Ambient) (p x : ℂ)
    (hd : DifferentiableAt ℝ d p) (hf : DifferentiableAt ℝ f x)
    (htrans : Injective (fderiv ℝ (difference d f) (p,x))) :
    Disjoint (LinearMap.range (fderiv ℝ d p).toLinearMap) (tangentPlane f x) := by
  rw [tangentPlane_eq_range, Submodule.disjoint_def]
  intro v hv₁ hv₂
  obtain ⟨u,hu⟩ := hv₁
  obtain ⟨w,hw⟩ := hv₂
  change fderiv ℝ d p u = v at hu
  change fderiv ℝ f x w = v at hw
  have hd' : HasFDerivAt (fun z : ℂ × ℂ => d z.1)
      ((fderiv ℝ d p).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (p,x) :=
    hd.hasFDerivAt.comp (p,x) hasFDerivAt_fst
  have hf' : HasFDerivAt (fun z : ℂ × ℂ => f z.2)
      ((fderiv ℝ f x).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (p,x) :=
    hf.hasFDerivAt.comp (p,x) hasFDerivAt_snd
  have hderiv := hd'.sub hf' 
  have hzero : fderiv ℝ (difference d f) (p,x) (u,w) = 0 := by
    rw [show fderiv ℝ (difference d f) (p,x) =
      (fderiv ℝ d p).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) -
        (fderiv ℝ f x).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) from hderiv.fderiv]
    change fderiv ℝ d p u - fderiv ℝ f x w = 0
    rw [hu,hw,sub_self]
  have hup : (u,w) = (0,0) := htrans (hzero.trans (map_zero _).symm)
  have hu0 : u = 0 := congrArg Prod.fst hup
  simpa only [hu0,map_zero] using hu.symm

/-- All the literal start-chart data are constructed from ordinary external
fibres and the already proved difference derivative, rather than assumed. -/
theorem exists_euclidean_start_data
    (f d : ℂ → WhitneyGeneralPosition.Ambient)
    (hf : ContDiff ℝ ∞ f) (himm : ∀ x, Injective (fderiv ℝ f x))
    (p x : ℂ) (hd : DifferentiableAt ℝ d p) (hx : f x = d p)
    (hunique : ∀ y, f y = d p → y = x)
    (htrans : Injective (fderiv ℝ (difference d f) (p,x))) :
    Nonempty (StartData f d p) := by
  have hfi (z : ℂ) : IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,WhitneyGeneralPosition.Ambient) f z := by
    apply IsDiffImmersionAt.of_injective_of_finiteDimensional
    rw [mfderiv_eq_fderiv]
    intro u v huv
    have hh := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f z)) huv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hh
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).injective ((himm z) hh)
  obtain ⟨a,_,_⟩ := ActualEndpointClearing.exists_start_data f hf.contMDiff hfi d p x hx hunique
    (disjoint_tangent_of_difference_injective d f p x hd (hf.differentiable (by simp) x) htrans)
    univ isOpen_univ (mem_univ x)
  exact ⟨a⟩

end Poincare4D.WhitneyExit
