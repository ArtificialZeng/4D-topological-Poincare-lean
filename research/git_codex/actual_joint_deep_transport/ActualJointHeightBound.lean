import JointParameterAffine

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualJointDeepTransport
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseHandleCharts ProperMorseSlabCrossing
open ProperMorseHandleAttachment
open AllStrataCommonCut ActualJointRoundingContract ActualThreeStratumJointPatch
open ActualJointGlobalRegularFamily ActualJointParameterDerivative
open ActualInteriorMorseCorrection ActualCappedLocalCorrection CappedEndRounding EndLocalRounding
open ActualEndRoundingPatch

/-- The actual smoothCap has a possible δ/2 rounding error; no false
nonpositivity assumption is made for the rounding correction. -/
theorem attached_le_baseline_add_error {n k : ℕ} (hk : k≤n)
    (c ε r δ : ℝ) (hδ : 0<δ) (y : MorseModel n) :
    modelAttachedFunction hk c ε r δ y ≤ morseNormalForm hk c y+ε+δ/2 := by
  have hcap := smoothCap_ge_sub_two_mul_eps (ε:=ε) (r:=r) (δ:=δ)
    (t:=‖negPart hk y‖^2) hδ
  rw [morseNormalForm_split]
  unfold modelAttachedFunction
  linarith

private theorem blend_le_baseline_add_error (a b δ σ : ℝ)
    (hδ : 0≤δ) (ha : a≤b+δ/2) (hσ : σ∈Icc (0:ℝ) 1) :
    a+(b-a)*σ ≤ b+δ/2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hσ.2),
    mul_nonneg (div_nonneg hδ (by norm_num : (0:ℝ)≤2)) hσ.1]

theorem modelRounded_le_baseline_add_error {n k : ℕ} (hk : k≤n)
    (c ε r δ R₀ R₁ : ℝ) (hδ : 0<δ) (y : MorseModel n) :
    modelRoundedFunction hk c ε r δ R₀ R₁ y ≤ morseNormalForm hk c y+ε+δ/2 := by
  exact blend_le_baseline_add_error _ _ δ _ hδ.le
    (attached_le_baseline_add_error hk c ε r δ hδ y)
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem endRounded_le_baseline_add_error {n k : ℕ} (hk : k≤n)
    (c ε r δ R₀ R₁ : ℝ) (hδ : 0<δ) (z : MorseModel n×ℝ) :
    endRounded hk c ε r δ R₀ R₁ z ≤ morseNormalForm hk c z.1+z.2+ε+δ/2 := by
  have h := blend_le_baseline_add_error _ _ δ
    (Real.smoothTransition ((morseNorm n z.1^2+2*z.2-R₀^2)/(R₁^2-R₀^2))) hδ.le
    (attached_le_baseline_add_error hk c ε r δ hδ z.1)
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  unfold endRounded
  linarith

/-- This estimate is valid on the literal original complete model and not
merely on its boundary. -/
theorem boxFamily_zero_le_baseline_add_error {n k : ℕ} {hk : k≤n}
    {c : ℝ} {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}
    (D : MorseChart n k hk c I f) (e : unitInterval)
    (ε r δ R₀ R₁ : ℝ) (hδ : 0<δ)
    (q : StandardHandle k (n-k)×unitInterval) :
    boxFamily D e ε r δ R₀ R₁ 0 q ≤
      f (closedHandle D q.1)+(e:ℝ)*(q.2:ℝ)/2-c+ε+δ/2 := by
  have h := endRounded_le_baseline_add_error hk c ε r δ R₀ R₁ hδ
    (modelHandleMap hk (handleHeight D) (handleRadius D) q.1,(e:ℝ)*(q.2:ℝ)/2)
  rw [box_model_original_value D] at h
  simp only [boxFamily,endFamily,sub_zero,zero_mul,one_mul,add_zero]
  linarith

end Poincare4D.ActualJointDeepTransport
