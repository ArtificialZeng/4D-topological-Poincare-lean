import ArcExponentialThickening
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Actual derivative of the exponential arc thickening. The derivative is
read from the original curve on the zero section and from the true identity
derivative of the intrinsic exponential on each normal fiber. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set
open scoped ContDiff Manifold Topology
namespace Poincare4D.ManifoldArcRealization
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [T2Space (TangentBundle I M)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

def normalLinear (γ : ℝ → M) (V : Fin 3 → ∀ t, TangentSpace I (γ t))
    (t : ℝ) : (Fin 3 → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (show E from V i t)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M] [T2Space (TangentBundle I M)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
 theorem normalLinear_apply (γ : ℝ → M) (V : Fin 3 → ∀ t, TangentSpace I (γ t))
    (t : ℝ) (a : Fin 3 → ℝ) :
    normalLinear γ V t a = (show E from ∑ i, a i • V i t) := by
  simp [normalLinear]

omit [ConnectedSpace M] in
 theorem mfderiv_arcExponential_axis (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (V : Fin 3 → ∀ t, TangentSpace I (γ t)) {J : Set ℝ} (hJ : IsOpen J)
    (hV : ∀ i, ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (V i t) : TangentBundle I M)) J)
    (t : ℝ) (ht : t ∈ J) (v : ArcParameters) :
    mfderiv ArcModel I (arcExponential g hEnorm γ V) (t,0) v =
      v.1 • arcVelocity (I := I) γ t + ∑ i, v.2 i • V i t := by
  have hf := (contMDiffAt_arcExponential_axis g hEnorm hγ V hJ hV t ht).mdifferentiableAt (by simp)
  rw [mfderiv_prod_eq_add_apply hf]
  dsimp only [Prod.fst,Prod.snd]
  have hbase : (fun z : ℝ => arcExponential g hEnorm γ V (z,0)) = γ :=
    funext (arcExponential_axis g hEnorm γ V)
  erw [hbase]
  have hreal : mfderiv 𝓘(ℝ,ℝ) I γ t v.1 = v.1 • arcVelocity (I := I) γ t := by
    have hh := (mfderiv 𝓘(ℝ,ℝ) I γ t).map_smul v.1 (show TangentSpace 𝓘(ℝ,ℝ) t from (1:ℝ))
    change mfderiv 𝓘(ℝ,ℝ) I γ t (v.1 * (1:ℝ)) = v.1 • arcVelocity (I := I) γ t at hh
    simpa only [mul_one] using hh
  erw [hreal]
  congr 1
  let K := normalLinear γ V t
  let e : E → M := fun a => expMapIntrinsic (I := I) g hEnorm (γ t)
    (show TangentSpace I (γ t) from a)
  have hn : (fun z : Fin 3 → ℝ => arcExponential g hEnorm γ V (t,z)) = e ∘ K := by
    funext z
    rw [Function.comp_apply,normalLinear_apply]
    rfl
  have hKs : ContMDiff 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,E) ∞ K := K.contDiff.contMDiff
  have hKd : MDifferentiableAt 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,E) K 0 := hKs.mdifferentiable (by simp) 0
  have hed : MDifferentiableAt 𝓘(ℝ,E) I e (K 0) := by
    rw [map_zero]
    exact (intrinsicFiber_smooth (I := I) g hEnorm (γ t)).mdifferentiable (by simp) 0
  rw [hn,mfderiv_comp (I' := 𝓘(ℝ,E)) _ hed hKd,map_zero]
  rw [mfderiv_expMapIntrinsic_at_zero (I := I) g hEnorm (γ t)]
  rw [mfderiv_eq_fderiv,K.fderiv]
  exact normalLinear_apply γ V t v.2

end Poincare4D.ManifoldArcRealization
