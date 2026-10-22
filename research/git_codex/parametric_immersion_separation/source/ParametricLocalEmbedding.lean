import ParametricSeparationTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ParametricImmersionSeparation
open ManifoldRelativeImmersion ManifoldRelativeCompletion

/-- Euclidean rank gives a true open injectivity neighborhood by applying
IFT to a continuous-linear left inverse, not by rank openness alone. -/
theorem exists_open_injOn_of_euclidean_rank
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (f : E→G) (x : E) (hf : ContDiffAt ℝ ∞ f x)
    (hi : Injective (fderiv ℝ f x)) :
    ∃ W : Set E, IsOpen W ∧ x∈W ∧ InjOn f W := by
  obtain ⟨L,hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  let g : E→E := L ∘ f
  have hg : ContDiffAt ℝ ∞ g x := L.contDiff.contDiffAt.comp x hf
  have hlinear : L.comp (fderiv ℝ f x)=ContinuousLinearMap.id ℝ E := by
    ext v
    exact hL v
  have hg' : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ E : E→L[ℝ] E) x := by
    change HasFDerivAt (L ∘ f) (ContinuousLinearMap.id ℝ E) x
    rw [←hlinear]
    exact L.hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt
  let e := hg.toOpenPartialHomeomorph g hg' (by simp)
  refine ⟨e.source,e.open_source,hg.mem_toOpenPartialHomeomorph_source hg' (by simp),?_⟩
  intro y hy z hz he
  apply e.injOn hy hz
  change L (f y)=L (f z)
  rw [he]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The parameter is retained as an actual output coordinate. IFT then gives
ONE product neighborhood on which every same-parameter source slice is injective. -/
theorem exists_parameter_source_injectivity_rectangle
    (β : F→ℂ→X) (x : ℂ)
    (hjoint : ContMDiffAt 𝓘(ℝ, F × ℂ) JFour ∞ (uncurry β) (0,x))
    (himm : Injective (mfderiv IPlane JFour (β 0) x))
    (hint : JFour.IsInteriorPoint (β 0 x)) :
    ∃ V : Set F, IsOpen V ∧ (0:F)∈V ∧ ∃ U : Set ℂ,IsOpen U ∧ x∈U ∧
      ∀v∈V,InjOn (β v) U := by
  let e := nativeInteriorChart (β 0 x)
  have hx : β 0 x∈e.source := mem_nativeInteriorChart_source (β 0 x) hint
  let c : F × ℂ→CoreReembedding.WhitneyGeneralPosition.Ambient := e ∘ uncurry β
  have hc : ContDiffAt ℝ ∞ c (0,x) :=
    ((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx)).comp (0,x) hjoint).contDiffAt
  let D := fderiv ℝ c (0,x)
  let j : ℂ→L[ℝ] F × ℂ := ContinuousLinearMap.inr ℝ F ℂ
  have hslice : D.comp j=fderiv ℝ (e ∘ β 0) x := by
    have hh := ((hc.differentiableAt (by simp)).hasFDerivAt.comp x j.hasFDerivAt).fderiv
    change fderiv ℝ (e ∘ β 0) x=D.comp j at hh
    exact hh.symm
  have hslicei : Injective (fderiv ℝ (e ∘ β 0) x) := chart_injective_derivative e (β 0) hx himm
  let G : F × ℂ→F × CoreReembedding.WhitneyGeneralPosition.Ambient := fun z=>(z.1,c z)
  have hG : ContDiffAt ℝ ∞ G (0,x) := contDiffAt_fst.prodMk hc
  have hGD : fderiv ℝ G (0,x)=(ContinuousLinearMap.fst ℝ F ℂ).prod D :=
    ((ContinuousLinearMap.fst ℝ F ℂ).hasFDerivAt.prodMk
      (hc.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hGi : Injective (fderiv ℝ G (0,x)) := by
    rw [hGD]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,z⟩ hz
    have hv : v=0 := congrArg Prod.fst hz
    subst v
    have hdz : fderiv ℝ (e ∘ β 0) x z=0 := by
      rw [←hslice]
      exact congrArg Prod.snd hz
    have hz0 : z=0 := hslicei (hdz.trans (map_zero _).symm)
    exact Prod.ext rfl hz0
  obtain ⟨W,hWo,hxW,hWi⟩ := exists_open_injOn_of_euclidean_rank G (0,x) hG hGi
  obtain ⟨V₀,hV₀,U₀,hU₀,hsub⟩ := mem_nhds_prod_iff.mp (hWo.mem_nhds hxW)
  obtain ⟨V,hVV,hVo,h0V⟩ := _root_.mem_nhds_iff.mp hV₀
  obtain ⟨U,hUU,hUo,hxU⟩ := _root_.mem_nhds_iff.mp hU₀
  refine ⟨V,hVo,h0V,U,hUo,hxU,?_⟩
  intro v hv y hy z hz he
  have hh := hWi (hsub ⟨hVV hv,hUU hy⟩) (hsub ⟨hVV hv,hUU hz⟩)
    (show G (v,y)=G (v,z) from Prod.ext rfl (congrArg e he))
  exact congrArg Prod.snd hh

end Poincare4D.ParametricImmersionSeparation
