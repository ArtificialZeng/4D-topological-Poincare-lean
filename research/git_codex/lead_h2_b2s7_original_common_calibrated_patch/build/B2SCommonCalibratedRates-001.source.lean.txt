import B2SCommonCalibratedAxis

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

namespace OriginalCommonCalibratedPatch

variable (R : OriginalCommonCalibratedPatch A)

omit [T2Space P] in
theorem weights_exact {x : W U} (hx : x ∈ R.room) :
    A.weightP x = 1 - commonHeightWeight A.lo A.hi (S.f x) ∧
    A.weightQ x = commonHeightWeight A.lo A.hi (S.f x) := by
  have hχ : A.χ x = (1 : ℝ) := A.χ_one (R.admitted hx).1
  simp only [OriginalCommonBlendCutoffs.weightP, OriginalCommonBlendCutoffs.weightQ, hχ, one_mul, and_self]

omit [T2Space P] in
theorem weights_nonneg_sum {x : W U} (hx : x ∈ R.room) :
    0 ≤ A.weightP x ∧ 0 ≤ A.weightQ x ∧ A.weightP x + A.weightQ x = 1 := by
  obtain ⟨hp,hq⟩ := R.weights_exact hx
  rw [hp,hq]
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), Real.smoothTransition.nonneg _, by ring⟩

omit [T2Space P] in
theorem weights_pos_iff {x : W U} (hx : x ∈ R.room) :
    (0 < A.weightP x ↔ S.f x < A.hi) ∧ (0 < A.weightQ x ↔ A.lo < S.f x) := by
  obtain ⟨hp,hq⟩ := R.weights_exact hx
  have hgap : 0 < A.hi - A.lo := sub_pos.mpr A.order.2.2.1
  rw [hp,hq,commonHeightWeight]
  constructor
  · constructor
    · intro h
      by_contra! hn
      rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hgap).mpr (by linarith)),sub_self] at h
      exact (lt_irrefl _ h)
    · intro h
      exact sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one ((div_lt_one hgap).mpr (by linarith)))
  · constructor
    · intro h
      by_contra! hn
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hgap.le)] at h
      exact (lt_irrefl _ h)
    · intro h
      exact Real.smoothTransition.pos_of_pos (div_pos (sub_pos.mpr h) hgap)

omit [T2Space P] in
private theorem pAxial_mdifferentiableAt {x : W U} (hx : x ∈ R.room) :
    MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) B.pAxial x := by
  have h := B.both_reads_smooth.1.contMDiffAt (B.open_tube.mem_nhds hx.1)
  have hs : ContDiffAt ℝ ∞ (lowerArc X B.lower.tail.T) (B.pRead x) := B.pArc_smooth.contDiffAt
  exact (hs.contMDiffAt.comp x h).mdifferentiableAt (by simp)

private theorem qCalibrated_mdifferentiableAt {x : W U} (hx : x ∈ R.room) :
    MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) B.qCalibrated x :=
  ((qHeightCoordinate_smooth B.upper).contMDiffAt
    ((isOpen_qProfileDomain B.upper).mem_nhds (R.admitted hx).2.2.1)).mdifferentiableAt (by simp)

omit [T2Space P] in
private theorem pQuadratic_mdifferentiableAt {x : W U} (hx : x ∈ R.room) (η : ℝ) :
    MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) (B.pQuadratic η) x := by
  have h := B.both_reads_smooth.1.contMDiffAt (B.open_tube.mem_nhds hx.1)
  have hs : ContDiffAt ℝ ∞ (lowerQuad X B.lower.tail.T η) (B.pRead x) :=
    (lowerQuad_contDiff X B.lower.tail.T η).contDiffAt
  exact (hs.contMDiffAt.comp x h).mdifferentiableAt (by simp)

private theorem qQuadratic_mdifferentiableAt {x : W U} (hx : x ∈ R.room) (η : ℝ) :
    MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) (B.qQuadratic η) x :=
  ((upperTransversePotential_smooth B.upper η).contMDiffAt
    ((isOpen_upperExtendedModelDomain C B.upper.radius_le).mem_nhds (Or.inr hx.1.1.2))).mdifferentiableAt (by simp)

theorem pAxial_rate {x : W U} (hx : x ∈ R.room) :
    dfV fiveModel B.pAxial C.strip.V x =
      -(ModelField.theta (lowerChart C).r₀ (B.pRead x) * B.pAxial x) := by
  have hp := (B.pArc_smooth.differentiable (by simp) (B.pRead x)).hasFDerivAt
  have hmd := (B.both_reads_smooth.1.contMDiffAt (B.open_tube.mem_nhds hx.1)).mdifferentiableAt (by simp)
  have h := (hp.hasMFDerivAt.comp x hmd.hasMFDerivAt).mfderiv
  change (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) (lowerArc X B.lower.tail.T ∘ B.pRead) x (C.strip.V x)) = _
  rw [h]
  change fderiv ℝ (lowerArc X B.lower.tail.T) (B.pRead x)
    (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) B.pRead x (C.strip.V x)) = _
  rw [(B.both_reads_field hx.1).1]
  exact lowerArc_model_deriv X B.lower.tail.T (B.pRead x)

theorem qCalibrated_rate {x : W U} (hx : x ∈ R.room) :
    dfV fiveModel B.qCalibrated C.strip.V x =
      ModelField.theta (upperNativeChart C).r₀ (B.qRead x) *
        (deriv (qHeightProfile B.upper) (B.qAxial x) * B.qAxial x) := by
  have hsize := B.upper_read_above_radius hx.1
  exact qHeightCoordinate_field B.upper (R.admitted hx).2.2.1 (fun _ => by
    linarith [(upperNativeChart C).hr₀])

theorem axial_rates_neg {x : W U} (hx : x ∈ R.room) :
    dfV fiveModel B.pAxial C.strip.V x < 0 ∧
    dfV fiveModel B.qCalibrated C.strip.V x < 0 := by
  refine ⟨?_,?_⟩
  · rw [R.pAxial_rate hx]
    exact neg_neg_of_pos (mul_pos (ModelField.theta_pos (lowerChart C).hr₀ _) (R.p_positive hx))
  · have hd : x ∈ qProfileDomain B.upper := (R.admitted hx).2.2.1
    have hs := (qHeightProfile_spec B.upper hd.2.1.le hd.2.2).2.2
    rw [R.qCalibrated_rate hx]
    exact mul_neg_of_pos_of_neg (ModelField.theta_pos (upperNativeChart C).hr₀ _)
      (mul_neg_of_neg_of_pos hs (R.q_positive hx))

theorem weighted_axial_contractions {x : W U} (hx : x ∈ R.room) :
    0 ≤ A.weightP x * (-dfV fiveModel B.pAxial C.strip.V x) ∧
    0 ≤ A.weightQ x * (-dfV fiveModel B.qCalibrated C.strip.V x) ∧
    (0 < A.weightP x * (-dfV fiveModel B.pAxial C.strip.V x) ↔ S.f x < A.hi) ∧
    (0 < A.weightQ x * (-dfV fiveModel B.qCalibrated C.strip.V x) ↔ A.lo < S.f x) := by
  obtain ⟨hp,hq,_⟩ := R.weights_nonneg_sum hx
  obtain ⟨hP,hQ⟩ := R.axial_rates_neg hx
  refine ⟨mul_nonneg hp (neg_nonneg.mpr hP.le),mul_nonneg hq (neg_nonneg.mpr hQ.le),?_,?_⟩
  · rw [mul_pos_iff_of_pos_right (neg_pos.mpr hP)]
    exact (R.weights_pos_iff hx).1
  · rw [mul_pos_iff_of_pos_right (neg_pos.mpr hQ)]
    exact (R.weights_pos_iff hx).2

omit [T2Space P] in
theorem pQuadratic_rate {x : W U} (hx : x ∈ R.room) (η : ℝ) :
    dfV fiveModel (B.pQuadratic η) C.strip.V x =
      lowerQuadRate X B.lower.tail.T η (B.pRead x) :=
  B.lower.potential_rate η x (Or.inr hx.1.1.1)

theorem qQuadratic_rate {x : W U} (hx : x ∈ R.room) (η : ℝ) :
    dfV fiveModel (B.qQuadratic η) C.strip.V x =
      ModelField.theta (upperNativeChart C).r₀ (B.qRead x) *
        (2 * η * ‖qPerp (upperNativeChart C).hk (upperSectionDirection B.upper) (B.qRead x)‖ ^ 2 +
          2 * ‖posPart (upperNativeChart C).hk (B.qRead x)‖ ^ 2) := by
  have hsize := B.upper_read_above_radius hx.1
  exact upperTransversePotential_field B.upper (Or.inr hx.1.1.2) (fun _ => by
    linarith [(upperNativeChart C).hr₀]) η

theorem quadratic_rates_nonneg {x : W U} (hx : x ∈ R.room) {η : ℝ} (hη : 0 < η) :
    0 ≤ dfV fiveModel (B.pQuadratic η) C.strip.V x ∧
    0 ≤ dfV fiveModel (B.qQuadratic η) C.strip.V x := by
  rw [R.pQuadratic_rate hx η,R.qQuadratic_rate hx η,lowerQuadRate]
  have hp := (ModelField.theta_pos (lowerChart C).hr₀ (B.pRead x)).le
  have hq := (ModelField.theta_pos (upperNativeChart C).hr₀ (B.qRead x)).le
  exact ⟨by positivity,by positivity⟩

theorem quadratic_rates_zero_iff {x : W U} (hx : x ∈ R.room) {η : ℝ} (hη : 0 < η) :
    (dfV fiveModel (B.pQuadratic η) C.strip.V x = 0 ↔ x ∈ range X.gamma) ∧
    (dfV fiveModel (B.qQuadratic η) C.strip.V x = 0 ↔ x ∈ range X.gamma) := by
  have hsize := B.upper_read_above_radius hx.1
  refine ⟨?_, upperTube_potential_field_zero_iff_crossing B.upper hx.1.1.2
    (fun _ => by linarith [(upperNativeChart C).hr₀]) (R.q_positive hx).le hη⟩
  rw [R.pQuadratic_rate hx η, ← R.p_zero_iff hx]
  constructor
  · intro h
    by_cases hn : negPart (lowerChart C).hk (B.pRead x) = 0
    · refine ⟨hn,?_⟩
      by_contra hp
      exact (lowerQuad_rate_pos X B.lower.tail.T hη (Or.inr hp)).ne' h
    · exact False.elim ((lowerQuad_rate_pos X B.lower.tail.T hη (Or.inl hn)).ne' h)
  · rintro ⟨hp,hq⟩
    rw [lowerQuadRate,hp,hq]
    simp

theorem weighted_quadratic_rates {x : W U} (hx : x ∈ R.room) {η : ℝ} (hη : 0 < η) :
    0 ≤ A.weightP x * dfV fiveModel (B.pQuadratic η) C.strip.V x ∧
    0 ≤ A.weightQ x * dfV fiveModel (B.qQuadratic η) C.strip.V x ∧
    (0 < A.weightP x * dfV fiveModel (B.pQuadratic η) C.strip.V x ↔
      S.f x < A.hi ∧ x ∉ range X.gamma) ∧
    (0 < A.weightQ x * dfV fiveModel (B.qQuadratic η) C.strip.V x ↔
      A.lo < S.f x ∧ x ∉ range X.gamma) := by
  obtain ⟨hwP,hwQ,_⟩ := R.weights_nonneg_sum hx
  obtain ⟨hrP,hrQ⟩ := R.quadratic_rates_nonneg hx hη
  obtain ⟨hzP,hzQ⟩ := R.quadratic_rates_zero_iff hx hη
  have hmul {u v : ℝ} (hu : 0 ≤ u) : 0 < u * v ↔ 0 < u ∧ 0 < v := by
    rw [mul_pos_iff, or_iff_left (fun h => (not_lt_of_ge hu) h.1)]
  have hp : 0 < dfV fiveModel (B.pQuadratic η) C.strip.V x ↔ x ∉ range X.gamma :=
    ⟨fun h hΓ => h.ne' (hzP.mpr hΓ), fun hΓ => lt_of_le_of_ne hrP (fun h => hΓ (hzP.mp h.symm))⟩
  have hq : 0 < dfV fiveModel (B.qQuadratic η) C.strip.V x ↔ x ∉ range X.gamma :=
    ⟨fun h hΓ => h.ne' (hzQ.mpr hΓ), fun hΓ => lt_of_le_of_ne hrQ (fun h => hΓ (hzQ.mp h.symm))⟩
  refine ⟨mul_nonneg hwP hrP,mul_nonneg hwQ hrQ,?_ ,?_⟩
  · rw [hmul hwP, (R.weights_pos_iff hx).1, hp]
  · rw [hmul hwQ, (R.weights_pos_iff hx).2, hq]

theorem weighted_quadratic_sum_pos_iff {x : W U} (hx : x ∈ R.room) {η : ℝ} (hη : 0 < η) :
    0 < A.weightP x * dfV fiveModel (B.pQuadratic η) C.strip.V x +
      A.weightQ x * dfV fiveModel (B.qQuadratic η) C.strip.V x ↔ x ∉ range X.gamma := by
  obtain ⟨hp,hq,hp',hq'⟩ := R.weighted_quadratic_rates hx hη
  obtain ⟨hzP,hzQ⟩ := R.quadratic_rates_zero_iff hx hη
  constructor
  · intro hpos hΓ
    rw [hzP.mpr hΓ,hzQ.mpr hΓ,mul_zero,mul_zero,add_zero] at hpos
    exact (lt_irrefl _ hpos)
  · intro hΓ
    by_cases hheight : S.f x < A.hi
    · exact add_pos_of_pos_of_nonneg (hp'.mpr ⟨hheight,hΓ⟩) hq
    · have ht := A.order.2.2.1.trans_le (le_of_not_gt hheight)
      exact add_pos_of_nonneg_of_pos hp (hq'.mpr ⟨ht,hΓ⟩)

/-- Exact unit-speed blend on the original plateau, with both literal
weights and the difference term retained. -/
theorem quadratic_blend_rate {x : W U} (hx : x ∈ R.room) (η : ℝ) :
    dfV fiveModel (A.blend (B.pQuadratic η) (B.qQuadratic η)) C.strip.V x =
      A.weightP x * dfV fiveModel (B.pQuadratic η) C.strip.V x +
      A.weightQ x * dfV fiveModel (B.qQuadratic η) C.strip.V x +
      deriv (commonHeightWeight A.lo A.hi) (S.f x) * (B.pQuadratic η x - B.qQuadratic η x) := by
  rw [A.blend_rate (R.admitted hx).1 (R.pQuadratic_mdifferentiableAt hx η)
    (R.qQuadratic_mdifferentiableAt hx η), (R.weights_exact hx).1,(R.weights_exact hx).2]

theorem quadratic_blend_zero_on_crossing {x : W U} (hx : x ∈ R.room)
    (hΓ : x ∈ range X.gamma) {η : ℝ} (hη : 0 < η) :
    dfV fiveModel (A.blend (B.pQuadratic η) (B.qQuadratic η)) C.strip.V x = 0 := by
  obtain ⟨hp,hq,_,_⟩ := R.coincidence_on_crossing hx hΓ η 0
  obtain ⟨hrP,hrQ⟩ := R.quadratic_rates_zero_iff hx hη
  rw [R.quadratic_blend_rate hx η, hp,hq,hrP.mpr hΓ,hrQ.mpr hΓ]
  simp

theorem axial_blend_rate_on_crossing {x : W U} (hx : x ∈ R.room) (hΓ : x ∈ range X.gamma) :
    dfV fiveModel (A.blend B.pAxial B.qCalibrated) C.strip.V x =
      A.weightP x * dfV fiveModel B.pAxial C.strip.V x +
      A.weightQ x * dfV fiveModel B.qCalibrated C.strip.V x := by
  rw [A.blend_rate (R.admitted hx).1 (R.pAxial_mdifferentiableAt hx)
    (R.qCalibrated_mdifferentiableAt hx), (R.weights_exact hx).1,(R.weights_exact hx).2,
    (R.coincidence_on_crossing hx hΓ 0 0).2.2.1, sub_self,mul_zero,add_zero]

theorem axial_blend_neg_on_crossing {x : W U} (hx : x ∈ R.room) (hΓ : x ∈ range X.gamma) :
    dfV fiveModel (A.blend B.pAxial B.qCalibrated) C.strip.V x < 0 := by
  rw [R.axial_blend_rate_on_crossing hx hΓ]
  obtain ⟨hP,hQ,hsum⟩ := R.weights_nonneg_sum hx
  obtain ⟨hp,hq⟩ := R.axial_rates_neg hx
  rcases hP.eq_or_lt with hz | hz
  · rw [← hz,zero_mul,zero_add]
    exact mul_neg_of_pos_of_neg (by linarith [hz,hsum]) hq
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hz hp)
      (mul_nonpos_of_nonneg_of_nonpos hQ hq.le)

end OriginalCommonCalibratedPatch
end Poincare4D.B2S
