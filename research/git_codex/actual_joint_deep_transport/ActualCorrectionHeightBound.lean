import ActualJointHeightBound

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualJointDeepTransport
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseHandleCharts ProperMorseSlabCrossing
open ProperMorseHandleAttachment NativeCriticalAttachment
open AllStrataCommonCut ActualJointRoundingContract ActualThreeStratumJointPatch
open ActualJointGlobalRegularFamily ActualJointParameterDerivative
open ActualInteriorMorseCorrection ActualCappedLocalCorrection CappedEndRounding EndLocalRounding
open ActualEndRoundingPatch

/-- The literal original Morse rounding has only the actual δ/2 positive
error, including the chart's unchanged outside branch. -/
theorem morseRounded_le_baseline_add_error {m k : ℕ} {hk : k≤m+1} {c η : ℝ}
    {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel (m+1)) H} {f : X→ℝ}
    (D : MorseChart (m+1) k hk c I f) (q : RoundingData D η) (x : X) :
    morseRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ D x ≤ f x+q.ε+q.δ/2 := by
  by_cases hx : x ∈ D.χ '' {y : MorseModel (m+1) | morseNorm (m+1) y ≤ q.R₁}
  · rw [morseRoundedFunction_eq_model_of_mem_closedBall hk c _ _ _ _ _ D hx]
    obtain ⟨y,hy,rfl⟩ := hx
    have hyR : morseNorm (m+1) y ≤ D.R := hy.trans (q.R₁_R₂.le.trans q.R₂_le)
    rw [D.χ.left_inv (D.closedBall_subset_source y hyR),D.normalForm_on y hyR]
    exact modelRounded_le_baseline_add_error hk c _ _ _ _ _ q.δ_pos y
  · rw [morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c _ _ _ _ _ D hx]
    linarith [q.δ_pos]

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {g : CappedCylinder (U : Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {a b : ℝ} {N : Set (CappedCylinder (U : Set P))}

theorem bottomCorrection_zero_le_error (B : BottomFamily U g f₀ a b N) (p)
    (ε r δ R₀ R₁ : ℝ) (hδ : 0<δ) (x : CappedCylinder (U : Set P)) :
    bottomCorrection U B p ε r δ R₀ R₁ (x,0) ≤ δ/2 := by
  by_cases hx : x ∈ bottomBoxCore U (B.D p) (B.e p)
  · rw [bottomCorrection_on_core U B p ε r δ R₀ R₁ x hx 0]
    obtain ⟨q,rfl⟩ := bottomBoxCore_subset_original_box U (B.D p) (B.e p) (B.positive p) hx
    rw [bottom_native_box_value,B.value]
    have h := boxFamily_zero_le_baseline_add_error (B.D p) (B.e p) ε r δ R₀ R₁ hδ q
    simp only [mul_zero,sub_zero] at *
    linarith
  · simp only [bottomCorrection,hx,ite_false]
    positivity

theorem topCorrection_zero_le_error (T : TopFamily U g f₁ a b N) (p)
    (ε r δ R₀ R₁ : ℝ) (hδ : 0<δ) (x : CappedCylinder (U : Set P)) :
    topCorrection U T p ε r δ R₀ R₁ (x,0) ≤ δ/2 := by
  by_cases hx : x ∈ topBoxCore U (T.D p) (T.e p)
  · rw [topCorrection_on_core U T p ε r δ R₀ R₁ x hx 0]
    obtain ⟨q,rfl⟩ := topBoxCore_subset_original_box U (T.D p) (T.e p) (T.positive p) hx
    rw [top_native_box_value,T.value]
    have h := boxFamily_zero_le_baseline_add_error (T.D p) (T.e p) ε r δ R₀ R₁ hδ q
    simp only [mul_zero,sub_zero] at *
    linarith
  · simp only [topCorrection,hx,ite_false]
    positivity

variable {U} {u v c η : ℝ} {F : JointFamily U g f₀ f₁ u v N}

/-- Every original stratum has the same genuine b/40 error bound. -/
theorem correction_zero_le_error (A : JointRoundings F c η) (i : Index F c)
    (x : CappedCylinder (U : Set P)) : correction A i (x,0) ≤ A.b/40 := by
  rcases i with p | (p | p)
  · change interiorCorrection (D:=A.DI p) (q:=A.qI p) (x,0) ≤ A.b/40
    rw [interiorCorrection_eq]
    have h := morseRounded_le_baseline_add_error (A.DI p) (A.qI p) x
    rw [(A.ratiosI p).2.2.1] at h
    simp only [sub_zero,one_mul]
    rw [(A.ratiosI p).2.2.1]
    linarith
  · have h := bottomCorrection_zero_le_error U F.bottom p.val (A.qB p).ε (A.qB p).r
      (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁ (A.qB p).δ_pos x
    change bottomCorrection U F.bottom p.val (A.qB p).ε (A.qB p).r (A.qB p).δ
      (A.qB p).R₀ (A.qB p).R₁ (x,0) ≤ A.b/40
    rw [(A.ratiosB p).2.2.1] at h ⊢
    linarith
  · have h := topCorrection_zero_le_error U F.top p.val (A.qT p).ε (A.qT p).r
      (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁ (A.qT p).δ_pos x
    change topCorrection U F.top p.val (A.qT p).ε (A.qT p).r (A.qT p).δ
      (A.qT p).R₀ (A.qT p).R₁ (x,0) ≤ A.b/40
    rw [(A.ratiosT p).2.2.1] at h ⊢
    linarith

/-- Pairwise disjoint original kernels prevent the error from accumulating
with the number of critical points at the same value. -/
theorem jointFunction_zero_le_baseline [T2Space P] (A : JointRoundings F c η)
    (x : CappedCylinder (U : Set P)) : jointFunction A (x,0) ≤ g x+A.b/40 := by
  by_cases hx : x ∈ allKernels A
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [(jointFunction_eventually_selected_on_oldMap A i x
      (kernel_subset_oldMap A i hi)).self_of_nhds 0]
    linarith [correction_zero_le_error A i x]
  · rw [jointFunction_off_allKernels A x hx]
    linarith [A.positive]

/-- Uniform original-baseline control on the actual normalized family.
The b/40 error is genuine, rather than an assumed nonpositive correction. -/
theorem normalizedFamily_le_baseline [T2Space P] (A : JointRoundings F c η)
    (x : CappedCylinder (U : Set P)) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    normalizedFamily A (x,s) ≤ g x-c+11*A.b/40 := by
  have h0 := jointFunction_zero_le_baseline A x
  have hmul := mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hs.2)
  have hb := mul_nonneg (A.positive.le) hs.1
  unfold normalizedFamily
  rw [jointFunction_affine_baseline A x s]
  nlinarith

end Poincare4D.ActualJointDeepTransport
