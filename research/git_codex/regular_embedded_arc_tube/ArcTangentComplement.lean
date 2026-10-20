import ActualFourDimensionalEmbeddedArc
import ManifoldArcNormalFrame
import DifferentialGeometry.Geometry.Metric.Construction.Existence

noncomputable section
set_option autoImplicit false
open Set Function Bundle
open scoped Manifold ContDiff

namespace Poincare4D.RegularEmbeddedArcTube
open ManifoldArcRealization DifferentialGeometry

variable {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (I4 : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H)
  [IsManifold I4 ∞ M] [T2Space M] [I4.Boundaryless]

/-- The actual nonzero one-dimensional arc velocity gives injectivity of
the full manifold differential, including both endpoints. -/
theorem arc_mfderiv_injective (γ : ℝ→M)
    (hreg : ∀t∈Icc (0:ℝ) 1,mfderiv 𝓘(ℝ,ℝ) I4 γ t (1:ℝ)≠0) :
    ∀t∈Icc (0:ℝ) 1,Injective (mfderiv 𝓘(ℝ,ℝ) I4 γ t) := by
  intro t ht
  let d : ℝ→L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv 𝓘(ℝ,ℝ) I4 γ t
  change Injective d
  intro x y hxy
  apply sub_eq_zero.mp
  have hz : d (x-y)=0 := by rw [map_sub,hxy,sub_self]
  have hs : d (x-y)=(x-y) • d (1:ℝ) := by
    simpa only [smul_eq_mul,mul_one] using d.map_smul (x-y) (1:ℝ)
  rw [hs] at hz
  exact (smul_eq_zero.mp hz).resolve_right (hreg t ht)

/-- Intermediate genuine smooth complement producer from the real arc and
an actual smooth metric. The final tube must supply that metric internally. -/
theorem exists_arc_tangent_complement_of_metric
    (g : SmoothRiemannianMetric I4 M) (γ : ℝ→M)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I4 ∞ γ)
    (hreg : ∀t∈Icc (0:ℝ) 1,mfderiv 𝓘(ℝ,ℝ) I4 γ t (1:ℝ)≠0) :
    ∃ε:ℝ,0<ε ∧ ∃V:Fin 3→∀t,TangentSpace I4 (γ t),
      (∀i,ContMDiffOn 𝓘(ℝ,ℝ) I4.tangent ∞
        (fun t=>(TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (γ t) (V i t):TangentBundle I4 M))
        (Ioo (-ε) (1+ε))) ∧
      ∀t∈Icc (0:ℝ) 1,
        LinearIndependent ℝ (Fin.cons (mfderiv 𝓘(ℝ,ℝ) I4 γ t (1:ℝ)) (fun i=>V i t)) := by
  exact exists_manifold_arc_normal_frame (by simp) g γ hγ
    (arc_mfderiv_injective I4 γ hreg)

/-- The genuine smooth normal complement on the whole compact arc, with
the metric internally constructed from sigma compactness. -/
theorem exists_arc_tangent_complement [SigmaCompactSpace M] (γ : ℝ→M)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I4 ∞ γ)
    (hreg : ∀t∈Icc (0:ℝ) 1,mfderiv 𝓘(ℝ,ℝ) I4 γ t (1:ℝ)≠0) :
    ∃ε:ℝ,0<ε ∧ ∃V:Fin 3→∀t,TangentSpace I4 (γ t),
      (∀i,ContMDiffOn 𝓘(ℝ,ℝ) I4.tangent ∞
        (fun t=>(TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (γ t) (V i t):TangentBundle I4 M))
        (Ioo (-ε) (1+ε))) ∧
      ∀t∈Icc (0:ℝ) 1,
        LinearIndependent ℝ (Fin.cons (mfderiv 𝓘(ℝ,ℝ) I4 γ t (1:ℝ)) (fun i=>V i t)) := by
  obtain ⟨g⟩ := Geometry.nonempty_smoothRiemannianMetric (I:=I4) (M:=M)
  exact exists_arc_tangent_complement_of_metric I4 g γ hγ hreg

end Poincare4D.RegularEmbeddedArcTube
