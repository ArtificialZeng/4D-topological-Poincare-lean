import RealCLMNormInstances
import DifferentialGeometry.Bundle.Hom
import DifferentialGeometry.Analysis.FiniteDimensional.Coercivity
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace Bundle.ContMDiffRiemannianMetric

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : ℕ∞ω}

private def pullbackCoefficients
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (f : E → M) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I f x
  let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner (f x)
  B.bilinearComp D D

private theorem source_mfderiv_contMDiffAt {f : E → M} {x : E}
    (hf : ContMDiffAt 𝓘(ℝ, E) I 3 f x) :
    ContMDiffAt 𝓘(ℝ, E) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun y => (⟨f y, mfderiv 𝓘(ℝ, E) I f y⟩ :
        TotalSpace (E →L[ℝ] E)
          (fun m => Bundle.Trivial M E m →L[ℝ] TangentSpace I m))) x := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨hf.of_le (by norm_num), ?_⟩
  have hd := hf.mfderiv_const (m := 2) (by norm_num)
  apply hd.congr_of_eventuallyEq
  filter_upwards [] with y
  ext v
  simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def]

private theorem contDiffOn_pullbackCoefficients
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hn : (2 : ℕ∞ω) ≤ n) {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 3 f U) :
    ContDiffOn ℝ 2 (pullbackCoefficients g f) U := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro x hx
  have hfx := (hf x hx).contMDiffAt (hU.mem_nhds hx)
  have hD := source_mfderiv_contMDiffAt hfx
  have hG := (g.contMDiff.of_le hn).contMDiffAt.comp x
    (hfx.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))
  have hB := hG.clm_bundle_bilinearComp
    (U₁ := TangentSpace I) (U₂ := TangentSpace I) (U₃ := Bundle.Trivial M ℝ)
    (U₄ := Bundle.Trivial M E) (U₅ := Bundle.Trivial M E) hD hD
  have h := (contMDiffAt_totalSpace.mp hB).2.contDiffAt
  refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [] with y
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply]
  rfl

private theorem pullbackCoefficients_symm
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (f : E → M) (x v w : E) :
    pullbackCoefficients g f x v w = pullbackCoefficients g f x w v :=
  g.symm (f x) _ _

private theorem isCoercive_pullbackCoefficients [FiniteDimensional ℝ E]
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    {f : E → M} {x : E} (hf : Function.Injective (mfderiv 𝓘(ℝ, E) I f x)) :
    IsCoercive (pullbackCoefficients g f x) := by
  apply ContinuousLinearMap.isCoercive_of_posDef
  intro v hv
  apply g.pos
  intro hzero
  apply hv
  apply hf
  exact hzero.trans (map_zero (mfderiv 𝓘(ℝ, E) I f x)).symm

private theorem isCoercive_chartCoefficients [FiniteDimensional ℝ E]
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (φ : PartialDiffeomorph 𝓘(ℝ, E) I E M 3) {y : E} (hy : y ∈ φ.source) :
    IsCoercive (pullbackCoefficients g φ y) := by
  exact isCoercive_pullbackCoefficients g
    ((φ.isLocalDiffeomorphAt _ _ _ hy).mfderivToContinuousLinearEquiv (by norm_num)).injective

private theorem chartCoefficients_transition
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (φ ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 3)
    {y : E} (hy : y ∈ (φ.trans ψ.symm).source) :
    pullbackCoefficients g φ y =
      (pullbackCoefficients g ψ ((φ.trans ψ.symm) y)).bilinearComp
        (fderiv ℝ (φ.trans ψ.symm) y) (fderiv ℝ (φ.trans ψ.symm) y) := by
  let T := φ.trans ψ.symm
  have hT : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) T y :=
    T.mdifferentiableAt (by norm_num) hy
  have hψ : MDifferentiableAt 𝓘(ℝ, E) I ψ (T y) :=
    ψ.mdifferentiableAt (by norm_num) (ψ.map_target hy.2)
  have heq : ψ ∘ T =ᶠ[𝓝 y] φ := by
    filter_upwards [T.open_source.mem_nhds hy] with z hz
    exact ψ.right_inv hz.2
  have hd : (mfderiv 𝓘(ℝ, E) I ψ (T y) : E →L[ℝ] E).comp (fderiv ℝ T y) =
      (mfderiv 𝓘(ℝ, E) I φ y : E →L[ℝ] E) := by
    have hc := (mfderiv_comp y hψ hT).symm.trans heq.mfderiv_eq
    rw [mfderiv_eq_fderiv] at hc
    ext v
    exact congrArg (fun L => L v) hc
  have hr : ψ (T y) = φ y := ψ.right_inv hy.2
  ext v w
  change (g.inner (φ y) : E →L[ℝ] E →L[ℝ] ℝ)
      (mfderiv 𝓘(ℝ, E) I φ y v) (mfderiv 𝓘(ℝ, E) I φ y w) =
    (g.inner (ψ (T y)) : E →L[ℝ] E →L[ℝ] ℝ)
      (((mfderiv 𝓘(ℝ, E) I ψ (T y) : E →L[ℝ] E).comp (fderiv ℝ T y)) v)
      (((mfderiv 𝓘(ℝ, E) I ψ (T y) : E →L[ℝ] E).comp (fderiv ℝ T y)) w)
  rw [hd, hr]
  rfl

omit [IsManifold I 1 M] in
private theorem chartDerivative_transition
    (e f : PartialDiffeomorph I 𝓘(ℝ, E) M E 3)
    {p : M} (he : p ∈ e.source) (hf : p ∈ f.source) :
    (fderiv ℝ (e.symm.trans f) (e p)).comp
        (mfderiv I 𝓘(ℝ, E) e p : E →L[ℝ] E) =
      (mfderiv I 𝓘(ℝ, E) f p : E →L[ℝ] E) := by
  let T := e.symm.trans f
  have hep : e p ∈ T.source := by
    refine ⟨e.map_source he, ?_⟩
    change e.symm (e p) ∈ f.source
    exact Eq.mpr (congrArg (fun q : M => q ∈ f.source) (e.left_inv he)) hf
  have heq : T ∘ e =ᶠ[𝓝 p] f := by
    filter_upwards [e.open_source.mem_nhds he] with q hq
    exact congrArg f (e.left_inv hq)
  have hc := (mfderiv_comp p (T.mdifferentiableAt (by norm_num) hep)
    (e.mdifferentiableAt (by norm_num) he)).symm.trans heq.mfderiv_eq
  rw [mfderiv_eq_fderiv] at hc
  ext v
  exact congrArg (fun L => L v) hc


end
end Bundle.ContMDiffRiemannianMetric
