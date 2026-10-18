import ArcExponentialDerivative
import DifferentialGeometry.Topology.Manifold.InverseFunction
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import Mathlib.Topology.MetricSpace.Thickening
import DifferentialGeometry.Bundle.FiberBundleHausdorff

/-! A genuine ambient partial diffeomorphism around a compact smooth regular
embedded arc in an arbitrary smooth four-manifold. The three normal columns,
the thickening, the invertible derivative, and the uniform source neighborhood
are all constructed from the actual arc and metric. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Function Metric Topology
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

omit [ConnectedSpace M] in
 theorem isLocalDiffeomorphAt_arcExponential_axis
    (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (V : Fin 3 → ∀ t, TangentSpace I (γ t)) {J : Set ℝ} (hJ : IsOpen J)
    (hV : ∀ i, ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (V i t) : TangentBundle I M)) J)
    (t : ℝ) (ht : t ∈ J)
    (hLI : LinearIndependent ℝ (Fin.cons (arcVelocity (I := I) γ t) (fun i => V i t))) :
    IsLocalDiffeomorphAt ArcModel I ∞ (arcExponential g hEnorm γ V) (t,0) := by
  let D : ArcParameters →L[ℝ] E := mfderiv ArcModel I (arcExponential g hEnorm γ V) (t,0)
  have hzero (p : ArcParameters) (hp : D p = 0) : p = 0 := by
    have hd := mfderiv_arcExponential_axis g hEnorm hγ V hJ hV t ht p
    have hc : ∑ i : Fin 4, (Fin.cons p.1 p.2 : Fin 4 → ℝ) i •
        (Fin.cons (arcVelocity (I := I) γ t) (fun j => V j t) :
          Fin 4 → TangentSpace I (γ t)) i = 0 := by
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      exact hd.symm.trans hp
    have hcoeff : (Fin.cons p.1 p.2 : Fin 4 → ℝ) = 0 :=
      hLI.fintypeLinearCombination_injective (by
        simpa only [Fintype.linearCombination_apply,Pi.zero_apply,zero_smul,Finset.sum_const_zero] using hc)
    apply Prod.ext
    · exact congrFun hcoeff 0
    · funext i
      exact congrFun hcoeff i.succ
  have hDi : Function.Injective D := by
    intro p q hpq
    exact sub_eq_zero.mp (hzero (p-q) (by rw [map_sub,hpq,sub_self]))
  have hDs : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [ArcParameters,Module.finrank_prod,hdim])).mp hDi
  let C : ArcParameters ≃L[ℝ] E :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hDi,hDs⟩).toContinuousLinearEquiv
  exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    (hJ.prod isOpen_univ) ⟨ht,mem_univ _⟩
    (contMDiffOn_arcExponential g hEnorm hγ V hJ hV) ⟨C,rfl⟩

omit [ConnectedSpace M] in
/-- The entire compact arc lies in one actual ambient chart, together with
a uniform closed three-dimensional normal box. No chart or frame is input. -/
theorem exists_whole_manifold_arc_chart
    (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (hreg : ∀ t ∈ Icc (0:ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ,ℝ) I γ t))
    (hinj : InjOn γ (Icc (0:ℝ) 1)) :
    ∃ D : PartialDiffeomorph ArcModel I ArcParameters M ∞,
      ∃ δ : ℝ, 0 < δ ∧
      (∀ t : ℝ, D (t,0) = γ t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ a : Fin 3 → ℝ, ‖a‖ ≤ δ → (t,a) ∈ D.source) := by
  obtain ⟨ε,hε,V,hV,hLI⟩ := exists_manifold_arc_normal_frame hdim g γ hγ hreg
  let F := arcExponential g hEnorm γ V
  let axis : ℝ → ArcParameters := fun t => (t,0)
  let K : Set ArcParameters := axis '' Icc (0:ℝ) 1
  have haxis : Continuous axis := continuous_id.prodMk continuous_const
  have hK : IsCompact K := isCompact_Icc.image haxis
  have hne : K.Nonempty := ⟨(0,0),0,by norm_num,rfl⟩
  have hcc : Icc (0:ℝ) 1 ⊆ Ioo (-ε) (1+ε) := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hlocal : IsLocalDiffeomorphOn ArcModel I ∞ F K := by
    rintro ⟨p,⟨t,ht,rfl⟩⟩
    exact isLocalDiffeomorphAt_arcExponential_axis hdim g hEnorm hγ V isOpen_Ioo hV t (hcc ht) (hLI t ht)
  have hKi : InjOn F K := by
    rintro p ⟨t,ht,rfl⟩ q ⟨s,hs,rfl⟩ he
    have heq : γ t = γ s := by simpa only [F,axis,arcExponential_axis] using he
    exact congrArg axis (hinj ht hs heq)
  obtain ⟨D,hKD,hD⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hlocal hK hne hKi
  obtain ⟨δ,hδ,hbox⟩ := hK.exists_cthickening_subset_open D.open_source hKD
  refine ⟨D,δ,hδ,?_,?_⟩
  · intro t
    rw [hD]
    exact arcExponential_axis g hEnorm γ V t
  · intro t ht a ha
    apply hbox
    apply mem_cthickening_of_dist_le (t,a) (axis t) δ K ⟨t,ht,rfl⟩
    simpa [axis,dist_eq_norm,Prod.norm_def] using ha

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [T2Space (TangentBundle I M)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- On a compact ambient manifold the complete metric data are constructed
from the given smooth metric. Only the actual arc hypotheses remain. -/
theorem exists_whole_compact_manifold_arc_chart [CompactSpace M]
    (hdim : Module.finrank ℝ E = 4) (g : SmoothRiemannianMetric I M)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (hreg : ∀ t ∈ Icc (0:ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ,ℝ) I γ t))
    (hinj : InjOn γ (Icc (0:ℝ) 1)) :
    ∃ D : PartialDiffeomorph ArcModel I ArcParameters M ∞,
      ∃ δ : ℝ, 0 < δ ∧
      (∀ t : ℝ, D (t,0) = γ t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ a : Fin 3 → ℝ, ‖a‖ ≤ δ → (t,a) ∈ D.source) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  have hEnorm : IsMetricNorm (I := I) (M := M) g := by
    intro x v
    rw [← ofReal_norm,norm_eq_sqrt_real_inner]
    rfl
  exact exists_whole_manifold_arc_chart hdim g hEnorm γ hγ hreg hinj

end Poincare4D.ManifoldArcRealization
