import ProtectedCurveTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualProtectedCurveAvoidance
open ManifoldRelativeImmersion ActualFiniteSelfTransversality CoreReembedding.WhitneyGeneralPosition

theorem curve_patch_fixed_of_zero {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (d : ℂ → X)
    (ρ : ℂ → ℝ) (v : Ambient) (z : ℂ) (hρ : ρ z=0) : curvePatch e d ρ v z=d z := by
  exact e.patchMap_eq_self _ _ (by rw [hρ,zero_smul,sub_zero])

/-- Actual compact support germs and radial parameter homotopy for the
original single-bump chart patch. -/
theorem curve_patch_relative_replacement {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (d : ℂ → X)
    (ρ : ℂ → ℝ) (hcompact : HasCompactSupport ρ) (U : Set ℂ) (hU : tsupport ρ⊆U)
    (δ : ℝ) (hjoint : ContMDiffOn (ICoord.prod IPlane) JFour ∞
      (uncurry (curvePatch e d ρ)) (ball 0 δ ×ˢ univ))
    (v : Ambient) (hv : ‖v‖<δ) : RelativeReplacement d (curvePatch e d ρ v) U := by
  let F : Ambient × ℂ → X := uncurry (curvePatch e d ρ)
  have hmap (q : unitInterval × ℂ) : ((q.1:ℝ) • v,q.2)∈ball 0 δ ×ˢ (univ : Set ℂ) := by
    refine ⟨?_,mem_univ _⟩
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg q.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) q.1.property.2).trans_lt hv
  have hcont : Continuous (fun q : unitInterval × ℂ => F ((q.1:ℝ) • v,q.2)) :=
    hjoint.continuousOn.comp_continuous
      (((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk continuous_snd) hmap
  have hfixed (p : Ambient) (z : ℂ) (hz : z∉tsupport ρ) : curvePatch e d ρ p z=d z :=
    curve_patch_fixed_of_zero e d ρ p z (image_eq_zero_of_notMem_tsupport hz)
  refine ⟨hjoint.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun z=>⟨by simpa only [mem_ball,dist_zero_right] using hv,mem_univ z⟩),
    tsupport ρ,hcompact,hU,?_,⟨_,hcont⟩,?_,?_⟩
  · intro z hz
    filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hz] with t ht
    exact hfixed v t ht
  · intro z
    constructor
    · change curvePatch e d ρ ((0:ℝ) • v) z=d z
      apply e.patchMap_eq_self
      rw [zero_smul,smul_zero,sub_zero]
    · change curvePatch e d ρ ((1:ℝ) • v) z=curvePatch e d ρ v z
      rw [one_smul]
  · intro t z hz
    exact hfixed ((t:ℝ) • v) z (fun h=>hz (hU h))

end Poincare4D.ActualProtectedCurveAvoidance
