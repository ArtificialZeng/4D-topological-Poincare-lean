import DifferentialGeometry.Geometry.Connection.ParallelTransport.Frame
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-! Actual smooth tangent coordinates along a compact arc. The orthonormal
frame is constructed by the reference parallel-transport theorem; the inverse
coordinates are the literal metric inner products. Both inverse identities
and smoothness on an open time interval are proved. No desired ambient chart
or tangent trivialization is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set
open scoped ContDiff Manifold Topology
namespace Poincare4D.ManifoldArcRealization
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def frameCoordinates (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (F : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace I (γ t))
    (t : ℝ) : TangentSpace I (γ t) →ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) where
  toFun v i := g.inner (γ t) (F i t) v
  map_add' v w := by ext i; exact map_add _ _ _
  map_smul' r v := by ext i; exact map_smul _ _ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem contDiffOn_metric_pair (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ) {J : Set ℝ}
    {V W : ∀ t, TangentSpace I (γ t)}
    (hV : ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (V t) : TangentBundle I M)) J)
    (hW : ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (W t) : TangentBundle I M)) J) :
    ContDiffOn ℝ ∞ (fun t => g.inner (γ t) (V t) (W t)) J := by
  apply contMDiffOn_iff_contDiffOn.mp
  intro t ht
  have hs : ContMDiffWithinAt 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,ℝ)) ∞
      (fun t => (TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (γ t)
        (g.inner (γ t) (V t) (W t)))) J t := by
    apply ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
    · exact g.contMDiff.contMDiffAt.comp_contMDiffWithinAt t (hγ t).contMDiffWithinAt
    · exact hV t ht
    · exact hW t ht
  exact (Bundle.contMDiffWithinAt_totalSpace.mp hs).2

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The inverse coefficient map is the actual metric inner product; there
is no discontinuous choice of inverse matrices. The result is uniform on a
single open interval containing the entire compact arc. -/
theorem exists_smooth_arc_tangent_coordinates
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∃ F : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace I (γ t),
      (∀ i, ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
        (fun t => (TotalSpace.mk' E (γ t) (F i t) : TangentBundle I M))
        (Ioo (-ε) (1+ε))) ∧
      (∀ t ∈ Ioo (-ε) (1+ε), ∀ v : TangentSpace I (γ t),
        ∑ i, frameCoordinates g γ F t v i • F i t = v) ∧
      (∀ t ∈ Ioo (-ε) (1+ε), ∀ a : Fin (Module.finrank ℝ E) → ℝ,
        frameCoordinates g γ F t (∑ i, a i • F i t) = a) ∧
      (∀ W : ∀ t, TangentSpace I (γ t),
        ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
          (fun t => (TotalSpace.mk' E (γ t) (W t) : TangentBundle I M))
          (Ioo (-ε) (1+ε)) →
        ContDiffOn ℝ ∞ (fun t => frameCoordinates g γ F t (W t))
          (Ioo (-ε) (1+ε))) := by
  classical
  obtain ⟨ε,hε,F,hFs,_,_,hON⟩ :=
    exists_smooth_parallel_orthonormal_frame_on_Ioo (I := I) g γ hγ
      (a := 0) (b := 1) (by norm_num)
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x) := inferInstance
  have hort (t : ℝ) (ht : t ∈ Ioo (-ε) (1+ε)) :
      Orthonormal ℝ (fun i => F i t) := by
    rw [orthonormal_iff_ite]
    exact hON t (by simpa only [zero_sub] using ht)
  have hb (t : ℝ) (ht : t ∈ Ioo (-ε) (1+ε)) :
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (γ t)),
        ∀ i, b i = F i t := by
    have hs := (hort t ht).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp only [Fintype.card_fin]; rfl)
    exact ⟨OrthonormalBasis.mk (hort t ht) hs.ge,fun i => congrFun (OrthonormalBasis.coe_mk _ _) i⟩
  refine ⟨ε,hε,F,?_,?_,?_,?_⟩
  · intro i
    simpa only [zero_sub] using hFs i
  · intro t ht v
    obtain ⟨b,hb⟩ := hb t ht
    change (∑ i, g.inner (γ t) (F i t) v • F i t) = v
    have hh := b.sum_repr' v
    change (∑ i, g.inner (γ t) (b i) v • b i) = v at hh
    simpa only [hb] using hh
  · intro t ht a
    ext j
    change g.inner (γ t) (F j t) (∑ i, a i • F i t) = a j
    simp only [map_sum,map_smul,smul_eq_mul]
    simp only [hON t (by simpa only [zero_sub] using ht),mul_ite,mul_one,mul_zero]
    simp
  · intro W hW
    apply contMDiffOn_iff_contDiffOn.mp
    apply contMDiffOn_pi_module_iff.mpr
    intro i
    have hFi : ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
        (fun t => (TotalSpace.mk' E (γ t) (F i t) : TangentBundle I M))
        (Ioo (-ε) (1+ε)) := by simpa only [zero_sub] using hFs i
    exact (contDiffOn_metric_pair g γ hγ hFi hW).contMDiffOn

end Poincare4D.ManifoldArcRealization
