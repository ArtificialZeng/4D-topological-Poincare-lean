import B2CProductDynamicsDataR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

theorem birth_transverse_norm_sqR3b (y : E5) :
    ‖(literalCoordinates y).2‖^2 = y 1^2 + y 2^2 + y 3^2 + y 4^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Real.norm_eq_abs, sq_abs]
  change y 1^2 + (y 2^2 + (y 3^2 + y 4^2)) = _
  ring

namespace B2CProductBornStateR3b
variable (B : B2CProductBornStateR3b)

theorem erase_in_box {y : E5} (hy : y ∈ B.box) {i : Fin 5} (hi : i ≠ 0) :
    Function.update y i 0 ∈ B.box := by
  refine ⟨?_,?_⟩
  · change Function.update y i 0 0 ∈ Icc (-2*B.r) (2*B.r)
    rw [Function.update_of_ne hi.symm]
    exact hy.1
  · have htarget : ‖(literalCoordinates (Function.update y i 0)).2‖^2 ≤
        ‖(literalCoordinates y).2‖^2 := by
      rw [birth_transverse_norm_sqR3b,birth_transverse_norm_sqR3b]
      fin_cases i <;> try exact (hi rfl).elim
      all_goals norm_num [Function.update] <;> positivity
    apply mem_closedBall.mpr
    have hnorm := (sq_le_sq.mp htarget)
    simp only [abs_of_nonneg (norm_nonneg _)] at hnorm
    have h := mem_closedBall.mp hy.2
    rw [dist_zero_right] at h ⊢
    exact hnorm.trans h

theorem box_convex : Convex ℝ B.box :=
  ((convex_Icc _ _).prod (convex_closedBall _ _)).linear_preimage literalCoordinates.toLinearMap

end B2CProductBornStateR3b

namespace B2CProductCubicStripR3b
variable {B : B2CProductBornStateR3b} (C : B2CProductCubicStripR3b B)

def fieldInChart (y : E5) : E5 := B.readV y (C.strip.V (B.e5 y))

theorem fieldInChart_smoothOn :
    ContDiffOn ℝ ∞ C.fieldInChart B.e5.source := by
  apply contMDiffOn_iff_contDiffOn.mp
  intro y hy
  have he := B.e5.contMDiffOn.contMDiffAt (B.e5.open_source.mem_nhds hy)
  have hInv := B.e5.symm.contMDiffOn.contMDiffAt
    (B.e5.open_target.mem_nhds (B.e5.map_source hy))
  have hsec := (C.strip.smooth (B.e5 y)).comp y he
  have hTan := (hInv.contMDiffAt_tangentMap (m := ∞) (by simp)).comp y hsec
  have hpr : ContMDiff 𝓘(ℝ,E5).tangent 𝓘(ℝ,E5) ∞
      (fun x : TangentBundle 𝓘(ℝ,E5) E5 => x.2) := by
    have hh : ContMDiff (𝓘(ℝ,E5).prod 𝓘(ℝ,E5)) 𝓘(ℝ,E5) ∞
        (fun x : ModelProd E5 E5 => x.2) := by
      rw [← modelWithCornersSelf_prod]
      exact (ContinuousLinearMap.snd ℝ E5 E5).contDiff.contMDiff
    exact hh.comp (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ,E5)))
  exact (hpr.contMDiffAt.comp y hTan).contMDiffWithinAt

theorem uniform_coord_bound :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ B.box, ∀ i : Fin 5, i ≠ 0 →
      ‖C.fieldInChart y i‖ ≤ L * ‖y i‖ := by
  have hf := C.fieldInChart_smoothOn
  have hfd := hf.continuousOn_fderiv_of_isOpen B.e5.open_source
    (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  obtain ⟨L,hL⟩ := B.box_compact.exists_bound_of_continuousOn (hfd.mono B.box_source5)
  refine ⟨max L 0,le_max_right _ _,?_⟩
  intro y hy i hi
  let z := Function.update y i 0
  have hz : z ∈ B.box := B.erase_in_box hy hi
  have hz0 : C.fieldInChart z i = 0 := by
    obtain ⟨k,_,h⟩ := (C.velocity z hz).2 i hi
    change C.fieldInChart z i = _ at h
    simpa [z] using h
  have hle := B.box_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun a ha => (hf.contDiffAt (B.e5.open_source.mem_nhds (B.box_source5 ha))).differentiableAt (by simp))
    (fun a ha => (hL a ha).trans (le_max_left L 0)) hz hy
  have hdist : ‖y - z‖ ≤ ‖y i‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    by_cases hh : j = i
    · subst j
      simp [z]
    · simp [z,Function.update_of_ne hh]
  have hc := norm_le_pi_norm (C.fieldInChart y - C.fieldInChart z) i
  change ‖C.fieldInChart y i - C.fieldInChart z i‖ ≤ _ at hc
  rw [hz0,sub_zero] at hc
  exact hc.trans (hle.trans (mul_le_mul_of_nonneg_left hdist (le_max_right _ _)))

end B2CProductCubicStripR3b
end Poincare4D.B2S
