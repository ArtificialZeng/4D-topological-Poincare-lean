import ManifoldArcNormalFrame
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Velocity
import DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.IntrinsicDerivative

/-! The actual exponential thickening of the constructed tangent complement.
This source first establishes the true joint smooth germ on the entire arc;
invertible derivative and a whole-arc ambient chart are further conclusions
being developed, not assumptions in the definition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter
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

abbrev ArcParameters := ℝ × (Fin 3 → ℝ)

abbrev ArcModel := (𝓘(ℝ,ℝ)).prod 𝓘(ℝ,Fin 3 → ℝ)

def arcTangentLift (γ : ℝ → M) (V : Fin 3 → ∀ t, TangentSpace I (γ t))
    (p : ArcParameters) : TangentBundle I M :=
  TotalSpace.mk' E (γ p.1) (∑ i, p.2 i • V i p.1)

def arcExponential (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (γ : ℝ → M) (V : Fin 3 → ∀ t, TangentSpace I (γ t))
    (p : ArcParameters) : M :=
  expMapIntrinsic (I := I) g hEnorm (γ p.1) (∑ i, p.2 i • V i p.1)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [ConnectedSpace M] [T2Space (TangentBundle I M)]
  [NeZero (Module.finrank ℝ E)] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
 theorem contMDiffOn_arcTangentLift {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (V : Fin 3 → ∀ t, TangentSpace I (γ t)) {J : Set ℝ} (hJ : IsOpen J)
    (hV : ∀ i, ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (V i t) : TangentBundle I M)) J) :
    ContMDiffOn ArcModel I.tangent ∞
      (arcTangentLift (I := I) γ V) (J ×ˢ univ) := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_totalSpace]
  have hbase : ContMDiffAt ArcModel I ∞ (fun p : ArcParameters => γ p.1) p :=
    (hγ p.1).comp p contMDiffAt_fst
  refine ⟨hbase,?_⟩
  let e := trivializationAt E (TangentSpace I) (γ p.1)
  have hcol (i : Fin 3) : ContMDiffAt ArcModel 𝓘(ℝ,E) ∞
      (fun q => (e (TotalSpace.mk' E (γ q.1) (V i q.1))).2) p := by
    have hi := (hV i p.1 hp.1).contMDiffAt (hJ.mem_nhds hp.1)
    exact (Bundle.contMDiffAt_totalSpace.mp hi).2.comp p contMDiffAt_fst
  have hcoeff (i : Fin 3) : ContMDiffAt ArcModel 𝓘(ℝ,ℝ) ∞
      (fun q : ArcParameters => q.2 i) p :=
    (((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt).contMDiffAt).comp p
      contMDiffAt_snd
  have hs : ContMDiffAt ArcModel 𝓘(ℝ,E) ∞
      (fun q => ∑ i, q.2 i • (e (TotalSpace.mk' E (γ q.1) (V i q.1))).2) p := by
    exact ContMDiffAt.sum (fun i _ => (hcoeff i).smul (hcol i))
  apply hs.congr_of_eventuallyEq
  have he : ∀ᶠ q : ArcParameters in 𝓝 p, γ q.1 ∈ e.baseSet :=
    hbase.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) (γ p.1)))
  filter_upwards [he] with q hq
  have heval (v : TangentSpace I (γ q.1)) :
      e.linearMapAt ℝ (γ q.1) v = (e (TotalSpace.mk' E (γ q.1) v)).2 :=
    congrFun (e.coe_linearMapAt_of_mem hq) v
  change (e (TotalSpace.mk' E (γ q.1) (∑ i, q.2 i • V i q.1))).2 =
    ∑ i, q.2 i • (e (TotalSpace.mk' E (γ q.1) (V i q.1))).2
  simp only [←heval,map_sum,map_smul]

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
 theorem arcExponential_axis (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (γ : ℝ → M) (V : Fin 3 → ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    arcExponential g hEnorm γ V (t,0) = γ t := by
  change expMapIntrinsic (I := I) g hEnorm (γ t) (∑ i, (0 : Fin 3 → ℝ) i • V i t) = γ t
  simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero]
  exact expMapIntrinsic_zero (I := I) g hEnorm (γ t)

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
 theorem contMDiffOn_arcExponential (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (V : Fin 3 → ∀ t, TangentSpace I (γ t)) {J : Set ℝ} (hJ : IsOpen J)
    (hV : ∀ i, ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (V i t) : TangentBundle I M)) J) :
    ContMDiffOn ArcModel I ∞ (arcExponential g hEnorm γ V) (J ×ˢ univ) :=
  (intrinsicExp_smooth (I := I) g hEnorm).comp_contMDiffOn
    (contMDiffOn_arcTangentLift hγ V hJ hV)

omit [ConnectedSpace M] [T2Space (TangentBundle I M)] in
 theorem contMDiffAt_arcExponential_axis (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (V : Fin 3 → ∀ t, TangentSpace I (γ t)) {J : Set ℝ} (hJ : IsOpen J)
    (hV : ∀ i, ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (V i t) : TangentBundle I M)) J)
    (t : ℝ) (ht : t ∈ J) :
    ContMDiffAt ArcModel I ∞ (arcExponential g hEnorm γ V) (t,0) :=
  (contMDiffOn_arcExponential g hEnorm hγ V hJ hV (t,0) ⟨ht,mem_univ _⟩).contMDiffAt
    ((hJ.prod isOpen_univ).mem_nhds ⟨ht,mem_univ _⟩)

end Poincare4D.ManifoldArcRealization
