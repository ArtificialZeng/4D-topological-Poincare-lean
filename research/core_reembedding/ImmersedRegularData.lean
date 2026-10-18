import DifferentialNormalComplement
import ChartImmersionMove

/-! A genuine smooth immersion and its full singleton fiber produce the
regular differential data consumed by the whole-image normal atlas. Source
and ambient charts are taken from the smooth manifold structures. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ImmersedRegularData
open Set Filter Topology
open Poincare4D.CoreNormalImmersionAtlas
open scoped ContDiff Manifold
abbrev Ambient := ℂ × ℂ

theorem fderiv_injective {F : ℂ → Ambient} {z : ℂ}
    (h : IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) F z) :
    Function.Injective (fderiv ℝ F z) := by
  have hi := h.mfderiv_injective
  rw [mfderiv_eq_fderiv] at hi
  intro u v huv
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.injective
  apply hi
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F z)).symm
      (fderiv ℝ F z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u))) =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F z)).symm
      (fderiv ℝ F z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)))
  simp only [ContinuousLinearEquiv.apply_symm_apply,huv]

variable {H H' N M : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H N] [TopologicalSpace M] [ChartedSpace H' M]
  {I : ModelWithCorners ℝ ℂ H} {J : ModelWithCorners ℝ Ambient H'}

theorem regular_data_of_actual_charts
    (a : PartialDiffeomorph I 𝓘(ℝ,ℂ) N ℂ ∞)
    (c : PartialDiffeomorph J 𝓘(ℝ,Ambient) M Ambient ∞)
    (f : C(N,M)) (x : N) (ha : x ∈ a.source) (hc : f x ∈ c.source)
    (hf : ContMDiffAt I J ∞ f x) (himm : IsDiffImmersionAt I J f x)
    (hfiber : ∀ y, f y = f x → y = x) :
    DifferentialNormalComplement.RegularDifferentialData f (f x) := by
  let p := a x
  let q := c (f x)
  let A := (Homeomorph.addLeft p).toOpenPartialHomeomorph.trans a.symm.toOpenPartialHomeomorph
  let C := (Homeomorph.addLeft q).toOpenPartialHomeomorph.trans c.symm.toOpenPartialHomeomorph
  let F : ℂ → Ambient := fun z => c (f (a.symm z))
  have hp : p ∈ a.target := a.map_source ha
  have hq : q ∈ c.target := c.map_source hc
  have hax : a.symm p = x := a.left_inv ha
  have hFsm : ContDiffAt ℝ ∞ F p := by
    have h₁ := a.symm.contMDiffOn.contMDiffAt (a.open_target.mem_nhds hp)
    have h₂ : ContMDiffAt I J ∞ f (a.symm p) := hax.symm ▸ hf
    have h₃ : ContMDiffAt J 𝓘(ℝ,Ambient) ∞ c (f (a.symm p)) := by
      rw [hax]
      exact c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hc)
    exact (h₃.comp p (h₂.comp p h₁)).contDiffAt
  have hFim : IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) F p := by
    have h₁ := (PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ,ℂ) I ∞ a.symm hp).isDiffImmersionAt (by simp)
    have h₂ : IsDiffImmersionAt I J f (a.symm p) := hax.symm ▸ himm
    have h₃ := PartialDiffeomorph.isLocalDiffeomorphAt J 𝓘(ℝ,Ambient) ∞ c (show f (a.symm p) ∈ c.source by rwa [hax])
    exact (h₂.comp h₁).comp_isLocalDiffeomorphAt_right h₃ (by simp)
  have hA0 : (0 : ℂ) ∈ A.source := by
    change 0 ∈ univ ∧ p+0 ∈ a.target
    exact ⟨mem_univ _,by simpa only [add_zero] using hp⟩
  have hC0 : (0 : Ambient) ∈ C.source := by
    change 0 ∈ univ ∧ q+0 ∈ c.target
    exact ⟨mem_univ _,by simpa only [add_zero] using hq⟩
  have hA : A 0 = x := by change a.symm (p+0)=x; rw [add_zero,hax]
  have hC : C 0 = f x := by change c.symm (q+0)=f x; rw [add_zero]; exact c.left_inv hc
  have hcoords : WholeDoubleChart.branchCoordinates f A C = (fun u : ℂ => F (p+u)-q) := by
    funext u
    change -q + c (f (a.symm (p+u))) = F (p+u)-q
    dsimp [F]
    abel
  have hderiv : fderiv ℝ (fun u : ℂ => F (p+u)-q) 0 = fderiv ℝ F p := by
    have hd := (hFsm.differentiableAt (by simp)).hasFDerivAt
    have harg : HasFDerivAt (fun u : ℂ => p+u) (ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id (0 : ℂ)).const_add p
    have hh := ((by simpa only [add_zero] using hd : HasFDerivAt F (fderiv ℝ F p) (p+0)).comp 0 harg).sub_const q
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using hh.fderiv
  refine ⟨A,C,hA0,hC0,by rw [hA],hC,?_,?_,?_⟩
  · intro y hy
    rw [hA]
    exact hfiber y hy
  · rw [hcoords]
    have harg : ContDiffAt ℝ ∞ (fun u : ℂ => p+u) 0 := contDiffAt_const.add contDiffAt_id
    have hsm : ContDiffAt ℝ ∞ (fun u : ℂ => F (p+u)-q) 0 :=
      ((show ContDiffAt ℝ ∞ F (p+0) by simpa only [add_zero] using hFsm).comp 0 harg).sub contDiffAt_const
    exact hsm.of_le (by simp)
  · rw [hcoords,hderiv]
    exact fderiv_injective hFim

section ManifoldCharts
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

def actualChart (x : X) : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) X E ∞ where
  toPartialEquiv := (chartAt E x).toPartialEquiv
  open_source := (chartAt E x).open_source
  open_target := (chartAt E x).open_target
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

end ManifoldCharts

section Boundaryless
variable {N' M' : Type*} [TopologicalSpace N'] [ChartedSpace ℂ N']
  [IsManifold 𝓘(ℝ,ℂ) ∞ N'] [TopologicalSpace M'] [ChartedSpace Ambient M']
  [IsManifold 𝓘(ℝ,Ambient) ∞ M']

/-- No coordinate data or normal form are input: the genuine manifold
charts and actual differential immersion supply the complete regular data. -/
theorem regular_data_of_immersion (f : C(N',M')) (x : N')
    (hf : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ f x)
    (himm : IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) f x)
    (hfiber : ∀ y, f y = f x → y = x) :
    DifferentialNormalComplement.RegularDifferentialData f (f x) :=
  regular_data_of_actual_charts (actualChart x) (actualChart (f x)) f x
    (mem_chart_source ℂ x) (mem_chart_source Ambient (f x)) hf himm hfiber

theorem whole_regular_chart_of_immersion (f : C(N',M')) (hclosed : IsClosedMap f) (x : N')
    (hf : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ f x)
    (himm : IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) f x)
    (hfiber : ∀ y, f y = f x → y = x) :
    ∃ (r : ℝ) (c : OpenPartialHomeomorph Ambient M'),
      0 < r ∧ Metric.ball (0 : Ambient) r ⊆ c.source ∧
      (∀ p ∈ Metric.ball (0 : Ambient) r, c p ∈ range f ↔ p.2 = 0) ∧
      f x ∈ c '' Metric.ball (0 : Ambient) r :=
  DifferentialNormalComplement.regular_chart_of_differential f hclosed
    (regular_data_of_immersion f x hf himm hfiber)

/-- The ordinary part of the whole normal atlas now follows from the actual
smooth immersion. Casson-created exceptional points use the actual double
data constructed in `StraightArcDoubleCharts`. -/
theorem whole_normal_atlas_of_immersion (f : C(N',M')) (hclosed : IsClosedMap f)
    (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) ∞ f)
    (himm : ∀ x, IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Ambient) f x)
    {D : Set N'} (hunique : ∀ x ∉ D, ∀ y, f y = f x → y = x)
    (hdouble : ∀ x ∈ D, DifferentialNormalComplement.DoubleDifferentialData f (f x)) :
    ∀ y ∈ range f, ∃ (c : OpenPartialHomeomorph Ambient M') (crossing : Bool),
      (0 : Ambient) ∈ c.source ∧ c 0 = y ∧
      ∀ p ∈ c.source, c p ∈ range f ↔
        p ∈ Poincare4D.ComplementMeridians.NormalChartBasis.sheets crossing :=
  DifferentialNormalComplement.whole_normal_atlas f hclosed
    (fun x hx => regular_data_of_immersion f x hf.contMDiffAt (himm x) (hunique x hx)) hdouble

end Boundaryless

end Poincare4D.CoreReembedding.ImmersedRegularData
