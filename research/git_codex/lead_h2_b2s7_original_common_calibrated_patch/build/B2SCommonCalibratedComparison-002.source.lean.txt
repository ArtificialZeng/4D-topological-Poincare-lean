import B2SCommonCalibratedRates

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C} {B : OriginalCommonRegularTube X}
  {A : OriginalCommonBlendCutoffs B}

namespace OriginalCommonRegularTube

variable (B)

omit [T2Space P] in
/-- The actual native chart transition, obtained by composing the two
verified open partial homeomorphisms through the original W. -/
def pqTransition : OpenPartialHomeomorph (Fin 5 → ℝ) (Fin 5 → ℝ) :=
  B.lower.chart.symm.trans B.upper.chart

theorem transition_reads {x : W U} (hx : x ∈ B.domain) :
    B.pRead x ∈ B.pqTransition.source ∧ B.pqTransition (B.pRead x) = B.qRead x ∧
    B.qRead x ∈ B.pqTransition.target ∧ B.pqTransition.symm (B.qRead x) = B.pRead x := by
  have hp : x ∈ B.lower.chart.source := B.lower.chart_source.symm ▸ hx.1.1
  have hq : x ∈ B.upper.chart.source := B.upper.chart_source.symm ▸ hx.1.2
  have hP : B.pRead x = B.lower.chart x := by
    change lowerExtendedModelChart C B.cp x = B.lower.chart x
    rw [lowerExtendedModelChart_on_tube C B.lower.sectionData.radius_le
      (Ioo_subset_Icc_self B.lower.sectionData.cut_mem) B.lower.sectionData.cut_lower hx.1.1,
      B.lower.chart_forward]
  have hQ : B.qRead x = B.upper.chart x := by
    change upperExtendedModelChart C B.cq x = B.upper.chart x
    rw [upperExtendedModelChart_on_tube C B.upper.radius_le
      (Ioo_subset_Icc_self B.upper.cut_mem) B.upper.cut_lt hx.1.2, B.upper.chart_forward]
  have hs : B.pRead x ∈ B.pqTransition.source := by
    rw [pqTransition, OpenPartialHomeomorph.trans_source, hP]
    refine ⟨B.lower.chart.map_source hp, ?_⟩
    change B.lower.chart.symm (B.lower.chart x) ∈ B.upper.chart.source
    rwa [B.lower.chart.left_inv hp]
  have he : B.pqTransition (B.pRead x) = B.qRead x := by
    rw [pqTransition, OpenPartialHomeomorph.trans_apply,hP,B.lower.chart.left_inv hp,hQ]
  exact ⟨hs,he,he ▸ B.pqTransition.map_source hs, he ▸ B.pqTransition.left_inv hs⟩

theorem transition_preserves_height {x : W U} (hx : x ∈ B.domain) :
    morseNormalForm (upperNativeChart C).hk (S.f C.q) (B.pqTransition (B.pRead x)) =
      morseNormalForm (lowerChart C).hk (S.f C.p) (B.pRead x) := by
  rw [(B.transition_reads hx).2.1, (B.both_reads_height hx).1, (B.both_reads_height hx).2]

end OriginalCommonRegularTube

omit [T2Space P] in
private theorem normSq_axial_decomposition {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (v e : F) (he : ‖e‖ = 1) :
    ‖v‖ ^ 2 = ‖v - ⟪v,e⟫ • e‖ ^ 2 + ⟪v,e⟫ ^ 2 := by
  let t : ℝ := ⟪v,e⟫
  have horth : ⟪v - t • e, e⟫ = 0 := by simp [t, inner_sub_left, inner_smul_left,he]
  calc
    ‖v‖ ^ 2 = ‖v - t • e + t • e‖ ^ 2 := by rw [sub_add_cancel]
    _ = ‖v - t • e‖ ^ 2 + t ^ 2 := by
      rw [norm_add_sq_real,inner_smul_right,horth,norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs]
      ring

namespace OriginalCommonCalibratedPatch

variable (R : OriginalCommonCalibratedPatch A)

omit [T2Space P] in
theorem pAxial_sq {x : W U} (hx : x ∈ R.room) :
    (B.pAxial x) ^ 2 =
      2 * (S.f x - S.f C.p) + ‖negPart (lowerChart C).hk (B.pRead x)‖ ^ 2 -
        ‖lowerPerp X B.lower.tail.T (B.pRead x)‖ ^ 2 := by
  have h := (B.both_reads_height hx.1).1
  rw [morseNormalForm_split] at h
  have hd := normSq_axial_decomposition (posPart (lowerChart C).hk (B.pRead x))
    (lowerDirection X B.lower.tail.T) B.lower.tail.direction_unit
  change ‖posPart (lowerChart C).hk (B.pRead x)‖ ^ 2 =
    ‖lowerPerp X B.lower.tail.T (B.pRead x)‖ ^ 2 + (B.pAxial x) ^ 2 at hd
  linarith

omit [T2Space P] in
theorem qCalibrated_sqrt {x : W U} (hx : x ∈ R.room) :
    B.qCalibrated x = Real.sqrt (qProfileSqSum C - (B.qAxial x) ^ 2) :=
  UpperProfile.profile_sqrt_branch (qProfileCutoff_pos B.upper) (R.q_above_cutoff hx).le

theorem qCalibrated_sq {x : W U} (hx : x ∈ R.room) :
    (B.qCalibrated x) ^ 2 =
      2 * (S.f x - S.f C.p) +
        ‖qPerp (upperNativeChart C).hk (upperSectionDirection B.upper) (B.qRead x)‖ ^ 2 -
        ‖posPart (upperNativeChart C).hk (B.qRead x)‖ ^ 2 := by
  have h := (B.both_reads_height hx.1).2
  rw [morseNormalForm_split] at h
  have hd := normSq_axial_decomposition (negPart (upperNativeChart C).hk (B.qRead x))
    (upperSectionDirection B.upper) (upperSectionDirection_norm B.upper)
  change ‖negPart (upperNativeChart C).hk (B.qRead x)‖ ^ 2 =
    ‖qPerp (upperNativeChart C).hk (upperSectionDirection B.upper) (B.qRead x)‖ ^ 2 + (B.qAxial x) ^ 2 at hd
  have hr : (B.qAxial x) ^ 2 < qProfileSqSum C := (R.admitted hx).2.2.1.2.2
  rw [R.qCalibrated_sqrt hx,Real.sq_sqrt (sub_nonneg.mpr hr.le),qProfileSqSum]
  linarith

private theorem abs_difference_le_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a-b| ≤ a+b := abs_le.mpr ⟨by linarith, by linarith⟩

theorem branch_value_rate_bounds {x : W U} (hx : x ∈ R.room) {η : ℝ} (hη : 0 < η) :
    2 * ModelField.theta (lowerChart C).r₀ (B.pRead x) * |B.pQuadratic η x| ≤
      dfV fiveModel (B.pQuadratic η) C.strip.V x ∧
    2 * ModelField.theta (upperNativeChart C).r₀ (B.qRead x) * |B.qQuadratic η x| ≤
      dfV fiveModel (B.qQuadratic η) C.strip.V x := by
  rw [R.pQuadratic_rate hx η,R.qQuadratic_rate hx η,lowerQuadRate]
  constructor
  · change 2 * ModelField.theta (lowerChart C).r₀ (B.pRead x) * |lowerQuad X B.lower.tail.T η (B.pRead x)| ≤ _
    rw [lowerQuad]
    have h := mul_le_mul_of_nonneg_left
      (abs_difference_le_sum (sq_nonneg ‖negPart (lowerChart C).hk (B.pRead x)‖)
        (mul_nonneg hη.le (sq_nonneg ‖lowerPerp X B.lower.tail.T (B.pRead x)‖)))
      (show 0 ≤ 2 * ModelField.theta (lowerChart C).r₀ (B.pRead x) from
        mul_nonneg (by norm_num) (ModelField.theta_pos (lowerChart C).hr₀ _).le)
    convert h using 1
    ring
  · change 2 * ModelField.theta (upperNativeChart C).r₀ (B.qRead x) *
      |qQuad (upperNativeChart C).hk (upperSectionDirection B.upper) η (B.qRead x)| ≤ _
    rw [qQuad]
    have h := mul_le_mul_of_nonneg_left
      (abs_difference_le_sum
        (mul_nonneg hη.le (sq_nonneg ‖qPerp (upperNativeChart C).hk (upperSectionDirection B.upper) (B.qRead x)‖))
        (sq_nonneg ‖posPart (upperNativeChart C).hk (B.qRead x)‖))
      (show 0 ≤ 2 * ModelField.theta (upperNativeChart C).r₀ (B.qRead x) from
        mul_nonneg (by norm_num) (ModelField.theta_pos (upperNativeChart C).hr₀ _).le)
    convert h using 1
    ring

/-- At coefficient one, both actual branch values are their own axial
square minus the same original lower critical-height gap. -/
theorem branch_one_values {x : W U} (hx : x ∈ R.room) :
    B.pQuadratic 1 x = (B.pAxial x) ^ 2 - 2 * (S.f x - S.f C.p) ∧
    B.qQuadratic 1 x = (B.qCalibrated x) ^ 2 - 2 * (S.f x - S.f C.p) := by
  constructor
  · change lowerQuad X B.lower.tail.T 1 (B.pRead x) = _
    rw [lowerQuad,R.pAxial_sq hx]
    ring
  · change qQuad (upperNativeChart C).hk (upperSectionDirection B.upper) 1 (B.qRead x) = _
    rw [qQuad,R.qCalibrated_sq hx]
    ring

/-- At coefficient one the actual value comparison is precisely the
comparison of the two positive calibrated axial reads. -/
theorem branch_one_compare_iff {x : W U} (hx : x ∈ R.room) :
    B.pQuadratic 1 x ≤ B.qQuadratic 1 x ↔ B.pAxial x ≤ B.qCalibrated x := by
  obtain ⟨hp,hq⟩ := R.branch_one_values hx
  have hpPos := R.p_positive hx
  have hqPos : 0 < B.qCalibrated x := by
    rw [R.qCalibrated_sqrt hx]
    exact Real.sqrt_pos.2 (sub_pos.mpr (R.admitted hx).2.2.1.2.2)
  rw [hp,hq,sub_le_sub_iff_right]
  constructor
  · intro h
    by_contra! h'
    exact (not_lt_of_ge h) (pow_lt_pow_left₀ h' hqPos.le (by decide : 2 ≠ 0))
  · intro h
    exact pow_le_pow_left₀ hpPos.le h 2

private theorem axial_error_le {u h m G : ℝ} (hm : 0 < m) (hmh : m ≤ h)
    (hu : 0 ≤ u) (hG : G = u ^ 2 - h) :
    |u - Real.sqrt h| ≤ |G| / Real.sqrt m := by
  have hh : 0 ≤ h := hm.le.trans hmh
  have hsum : 0 ≤ u + Real.sqrt h := add_nonneg hu (Real.sqrt_nonneg h)
  apply (le_div_iff₀ (Real.sqrt_pos.2 hm)).2
  calc
    |u - Real.sqrt h| * Real.sqrt m ≤ |u - Real.sqrt h| * (u + Real.sqrt h) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_le_sqrt hmh]) (abs_nonneg _)
    _ = |(u - Real.sqrt h) * (u + Real.sqrt h)| := by
      rw [abs_mul, abs_of_nonneg hsum]
    _ = |G| := by
      congr 1
      calc
        (u - Real.sqrt h) * (u + Real.sqrt h) = u ^ 2 - (Real.sqrt h) ^ 2 := by ring
        _ = G := by rw [Real.sq_sqrt hh, hG]

/-- Separate bounds on each positive axial read relative to the original
orbit's positive axial value at the same height. -/
theorem branch_one_axial_error_bounds {x : W U} (hx : x ∈ R.room) :
    |B.pAxial x - Real.sqrt (2 * (S.f x - S.f C.p))| ≤
      |B.pQuadratic 1 x| / Real.sqrt (2 * (B.cp - S.f C.p)) ∧
    |B.qCalibrated x - Real.sqrt (2 * (S.f x - S.f C.p))| ≤
      |B.qQuadratic 1 x| / Real.sqrt (2 * (B.cp - S.f C.p)) := by
  have hcut : S.f C.p < B.cp := B.lower.sectionData.cut_lower
  have hh : B.cp < S.f x := R.order.1.trans_lt hx.2.1.1
  obtain ⟨hp,hq⟩ := R.branch_one_values hx
  have hpos : 0 < 2 * (B.cp - S.f C.p) := by linarith
  have hle : 2 * (B.cp - S.f C.p) ≤ 2 * (S.f x - S.f C.p) := by linarith
  have hqPos : 0 ≤ B.qCalibrated x := by
    rw [R.qCalibrated_sqrt hx]
    exact Real.sqrt_nonneg _
  exact ⟨axial_error_le hpos hle (R.p_positive hx).le hp, axial_error_le hpos hle hqPos hq⟩

end OriginalCommonCalibratedPatch
end Poincare4D.B2S
