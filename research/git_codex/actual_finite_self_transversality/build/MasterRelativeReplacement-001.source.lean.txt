import OriginalMasterBall

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteSelfTransversality
open ManifoldRelativeImmersion
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- A true jointly smooth family on a convex parameter ball, fixed outside
an actual compact source set, supplies the actual original relative homotopy.
No family of homotopies or successful relative replacement is an input. -/
theorem family_relative_replacement
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : F → ℂ → X) (d : ℂ → X) (η : ℝ)
    (hj : ContMDiffOn 𝓘(ℝ,F × ℂ) JFour ∞ (uncurry f) (ball 0 η ×ˢ univ))
    (hzero : ∀ z, f 0 z=d z) (C U : Set ℂ) (hC : IsCompact C) (hCU : C⊆U)
    (hfixed : ∀ v z, z∉C → f v z=d z) (v : F) (hv : ‖v‖<η) :
    RelativeReplacement d (f v) U := by
  have hmap (q : unitInterval × ℂ) : ((q.1 : ℝ) • v,q.2)∈ball 0 η ×ˢ (univ : Set ℂ) := by
    refine ⟨?_,mem_univ _⟩
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg q.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) q.1.property.2).trans_lt hv
  have hcont : Continuous (fun q : unitInterval × ℂ => f ((q.1 : ℝ) • v) q.2) :=
    hj.continuousOn.comp_continuous
      (((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk continuous_snd) hmap
  let H : ContinuousMap (unitInterval × ℂ) X := ⟨_,hcont⟩
  have hf : Continuous (f v) := hj.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id)
    (fun z => ⟨by simpa only [mem_ball,dist_zero_right] using hv,mem_univ z⟩)
  refine ⟨hf,C,hC,hCU,?_,H,?_,?_⟩
  · intro z hz
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact hfixed v w hw
  · intro z
    constructor
    · change f ((0 : ℝ) • v) z=d z
      simpa only [zero_smul] using hzero z
    · change f ((1 : ℝ) • v) z=f v z
      rw [one_smul]
  · intro t z hz
    exact hfixed ((t : ℝ) • v) z (fun h=>hz (hCU h))
end Poincare4D.ActualFiniteSelfTransversality
