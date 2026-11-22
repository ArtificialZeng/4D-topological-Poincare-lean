import A9XChartLinear6
import DifferentialGeometry.Topology.LocalDegree.ChartParity
import DifferentialGeometry.Topology.LocalDegree.Determinant
import DifferentialGeometry.Topology.LocalDegree.OrthogonalDegree

noncomputable section
set_option autoImplicit false
open Set Topology Submodule
open scoped ContDiff
namespace Poincare4D.A9X
open DifferentialGeometry.LocalDegree

abbrev E4 := NativeEuclideanFour

theorem chartParity_eq_sign {M : Type*} [TopologicalSpace M]
    (X Y : OpenPartialHomeomorph M E4) (z : M) (hx : z ∈ X.source) (hy : z ∈ Y.source)
    (hd : DifferentiableAt ℝ (Y ∘ X.symm) (X z))
    (hn : LinearMap.det (fderiv ℝ (Y ∘ X.symm) (X z)).toLinearMap ≠ 0) :
    chartOrientationParity X Y z hx hy =
      if 0 < LinearMap.det (fderiv ℝ (Y ∘ X.symm) (X z)).toLinearMap then 0 else 1 := by
  let e := X.symm.trans Y
  let u := X z
  have hu : u ∈ e.source := by
    refine ⟨X.map_source hx,?_⟩
    change X.symm (X z) ∈ Y.source
    rwa [X.left_inv hx]
  let F := fun v => e v - e u
  have hF : HasFDerivAt F (fderiv ℝ (Y ∘ X.symm) u) u := hd.hasFDerivAt.sub_const _
  have hg := isolatedZero_sub_of_injOn e.open_source e.continuousOn e.injOn hu
  have hdet : LinearMap.det (fderiv ℝ F u).toLinearMap ≠ 0 := by
    rwa [hF.fderiv]
  have hdeg := euclideanLocalDegree_eq_sign_det_fderiv hg hF.differentiableAt hdet
  rw [hF.fderiv] at hdeg
  change embeddingOrientationParity e.open_source e.continuousOn e.injOn ⟨u,hu⟩ = _
  rcases lt_or_gt_of_ne hn with h | h
  · rw [ite_eq_right h.not_gt]
    apply (embeddingOrientationParity_eq_one_iff e.open_source e.continuousOn e.injOn ⟨u,hu⟩).mpr
    rw [hdeg,sign_neg h]
    rfl
  · rw [ite_eq_left h]
    apply (embeddingOrientationParity_eq_zero_iff e.open_source e.continuousOn e.injOn ⟨u,hu⟩).mpr
    rw [hdeg,sign_pos h]
    rfl

theorem postLinearChart_transition_det_conj
    {M E V : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X Y : OpenPartialHomeomorph M E) (L : E ≃L[ℝ] V)
    (z : M) (h : DifferentiableAt ℝ (Y ∘ X.symm) (X z)) :
    LinearMap.det (fderiv ℝ (postLinearChart Y L ∘ (postLinearChart X L).symm)
      (postLinearChart X L z)).toLinearMap =
    LinearMap.det (fderiv ℝ (Y ∘ X.symm) (X z)).toLinearMap := by
  rw [postLinearChart_transition_deriv X Y L L z h]
  exact LinearMap.det_conj _ L.toLinearEquiv

private def reflectionNormal : E4 := (EuclideanSpace.basisFun (Fin 4) ℝ) 0

private theorem reflectionNormal_ne_zero : reflectionNormal ≠ 0 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ne_zero 0

def euclideanReflect : E4 ≃L[ℝ] E4 :=
  (ℝ ∙ reflectionNormal)ᗮ.reflection.toContinuousLinearEquiv

theorem euclideanReflect_det : LinearMap.det euclideanReflect.toLinearEquiv.toLinearMap = -1 := by
  change LinearMap.det (ℝ ∙ reflectionNormal)ᗮ.reflection.toLinearMap = -1
  rw [Submodule.det_reflection,orthogonal_orthogonal,finrank_span_singleton reflectionNormal_ne_zero,pow_one]

theorem chartParity_post_euclidean {M : Type*} [TopologicalSpace M]
    (X : OpenPartialHomeomorph M E4) (L : E4 ≃L[ℝ] E4) (z : M) (hx : z ∈ X.source) :
    chartOrientationParity X (postLinearChart X L) z hx
      (by simpa only [postLinearChart_source] using hx) =
      if 0 < LinearMap.det L.toLinearEquiv.toLinearMap then 0 else 1 := by
  let Y := postLinearChart X L
  have he : Y ∘ X.symm =ᶠ[𝓝 (X z)] (L : E4 → E4) := by
    filter_upwards [X.open_target.mem_nhds (X.map_source hx)] with v hv
    change L (X (X.symm v)) = L v
    rw [X.right_inv hv]
  have hd : DifferentiableAt ℝ (Y ∘ X.symm) (X z) :=
    L.toContinuousLinearMap.differentiableAt.congr_of_eventuallyEq he
  have hdet : LinearMap.det (fderiv ℝ (Y ∘ X.symm) (X z)).toLinearMap =
      LinearMap.det L.toLinearEquiv.toLinearMap := by
    rw [he.fderiv_eq]
    change LinearMap.det (fderiv ℝ (L.toContinuousLinearMap : E4 → E4) (X z)).toLinearMap = _
    rw [L.toContinuousLinearMap.hasFDerivAt.fderiv]
    rfl
  have hn : LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0 :=
    fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr L.injective)
  rw [chartParity_eq_sign X Y z hx _ hd (by rwa [hdet]),hdet]

end Poincare4D.A9X
