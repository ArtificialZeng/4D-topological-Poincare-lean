import UniformIntegerTarget

/-! Exact raw uniform fitting / insertion propositions. Frozen before proofs.
No successful room, fitted map, frame, orientation or Euler equation is an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerUniformFitting
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualOriginalDiskIsolation ActualIntegerGlobalInsertionSpec
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The circle phases sit inside this compact two-coordinate box. Allowing
independent sine/cosine coordinates only enlarges the common value container. -/
def phaseProfile (p : ActualBoundaryTwistStrip.Plane × (ℝ × ℝ)) : ActualBoundaryTwistStrip.Four :=
  let q := p.1
  let s := p.2.1
  let c := p.2.2
  let a := amplitude q.2
  ![q.1,a*s,q.2+a*(c-1),-a*s/2+q.2*a*(1-c)]

@[fun_prop] theorem phaseProfile_continuous : Continuous phaseProfile := by
  unfold phaseProfile
  fun_prop

def compactModelValues : Set ActualBoundaryTwistStrip.Four :=
  straightBaseline '' rectangle ∪
    phaseProfile '' (rectangle ×ˢ (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1))

theorem compactModelValues_compact : IsCompact compactModelValues := by
  exact ((isCompact_Icc.prod isCompact_Icc).image
    ActualNativeTwistFitting.baseline_smooth.continuous).union
    (((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod isCompact_Icc)).image phaseProfile_continuous)

theorem baseline_mem_compactModelValues {q : ActualBoundaryTwistStrip.Plane}
    (hq : q∈rectangle) : straightBaseline q∈compactModelValues :=
  Or.inl (mem_image_of_mem _ hq)

theorem multiPatch_mem_compactModelValues (m : ℤ) {q : ActualBoundaryTwistStrip.Plane}
    (hq : q∈rectangle) : multiPatch m q∈compactModelValues := by
  apply Or.inr
  refine ⟨(q,(Real.sin (angle_m m q.1),Real.cos (angle_m m q.1))),?_,rfl⟩
  exact ⟨hq,⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩,
    ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩⟩

/-- A genuine common bound for ALL integer frequencies, not a bound on their derivatives. -/
theorem all_integer_value_bound (τ : ℝ) :
    ∃ M : ℝ, ∀ x∈compactModelValues, ‖x-offset τ‖<M := by
  have hD : Continuous (fun x : ActualBoundaryTwistStrip.Four=>x-offset τ) := by fun_prop
  obtain ⟨M,hM⟩ := (compactModelValues_compact.image hD).isBounded.subset_ball
    (0:ActualBoundaryTwistStrip.Four)
  refine ⟨M,?_⟩
  intro x hx
  simpa [Metric.mem_ball,dist_eq_norm] using hM (mem_image_of_mem _ hx)

theorem uniformCompactFittingTarget_holds : uniformCompactFittingTarget := by
  intro τ H hH hc
  obtain ⟨M,hM⟩ := all_integer_value_bound τ
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hH.mem_nhds hc)
  let ε := d/(2*(|M|+1))
  have he : 0<ε := by dsimp [ε]; positivity
  have heq : ε*(|M|+1)=d/2 := by dsimp [ε]; field_simp
  have hfit : ∀ x∈compactModelValues, affine τ ε x∈H := by
    intro x hx
    have hn : ‖x-offset τ‖ < |M|+1 := by
      have := hM x hx
      linarith [le_abs_self M]
    apply hball
    rw [Metric.mem_ball,affine_eq,dist_eq_norm,add_sub_cancel_left,
      norm_smul,Real.norm_eq_abs,abs_of_pos he]
    have := mul_lt_mul_of_pos_left hn he
    linarith
  refine ⟨ε,he,?_⟩
  intro m
  let V : Set ActualBoundaryTwistStrip.Plane :=
    (affine τ ε ∘ straightBaseline) ⁻¹' H ∩ (affine τ ε ∘ multiPatch m) ⁻¹' H
  have hV : IsOpen V :=
    (hH.preimage ((affine_smooth τ ε).continuous.comp ActualNativeTwistFitting.baseline_smooth.continuous)).inter
      (hH.preimage ((affine_smooth τ ε).continuous.comp
        (integerFrequencyGeometryTarget_holds.2.2 m).1.continuous))
  refine ⟨V,hV,?_,?_⟩
  · intro q hq
    exact ⟨hfit _ (baseline_mem_compactModelValues hq),
      hfit _ (multiPatch_mem_compactModelValues m hq)⟩
  · intro q hq; exact hq

#print axioms all_integer_value_bound
#print axioms uniformCompactFittingTarget_holds
end Poincare4D.ActualIntegerUniformFitting
