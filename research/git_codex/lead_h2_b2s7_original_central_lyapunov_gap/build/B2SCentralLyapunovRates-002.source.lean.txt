import B2SCentralLyapunovTarget
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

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

namespace OriginalCommonBlendCutoffs

variable (A : OriginalCommonBlendCutoffs B)

omit [T2Space P] in
theorem blend_support_le_cutoff (g h : W U → ℝ) :
    tsupport (A.blend g h) ⊆ tsupport A.χ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hbad
  have hχ : A.χ x = 0 := image_eq_zero_of_notMem_tsupport hbad
  apply hx
  simp only [blend, weightP, weightQ, hχ, zero_mul, add_zero]

omit [T2Space P] in
theorem blend_reuses_support (g h : W U → ℝ) :
    HasCompactSupport (A.blend g h) ∧
      tsupport (A.blend g h) ⊆ tsupport A.χ ∧ EqOn (A.blend g h) 0 (tsupport A.χ)ᶜ := by
  have h := A.blend_support_le_cutoff g h
  exact ⟨A.χ_compact.of_isClosed_subset (isClosed_tsupport _) h, h, fun _ hx =>
    image_eq_zero_of_notMem_tsupport (fun hy => hx (h hy))⟩

end OriginalCommonBlendCutoffs

namespace OriginalCommonCalibratedPatch

variable {A : OriginalCommonBlendCutoffs B} (R : OriginalCommonCalibratedPatch A)

private theorem axial_branches_smooth :
    ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ B.pAxial R.room ∧
      ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ B.qCalibrated R.room := by
  refine ⟨(B.pArc_smooth.contMDiff.comp_contMDiffOn B.both_reads_smooth.1).mono inter_subset_left, ?_⟩
  exact (qHeightCoordinate_smooth B.upper).mono fun _ hx => (R.admitted hx).2.2.1

theorem centralAxial_smooth :
    ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ A.centralAxial R.room := by
  obtain ⟨hp,hq⟩ := R.axial_branches_smooth
  exact (A.weights_smooth.1.contMDiffOn.mul hp).add (A.weights_smooth.2.contMDiffOn.mul hq)

omit [T2Space P] in
theorem centralQuadratic_smooth (η : ℝ) :
    ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (A.centralQuadratic η) R.room := by
  have hp : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (B.pQuadratic η) R.room :=
    ((lowerQuad_contDiff X B.lower.tail.T η).contMDiff.comp_contMDiffOn B.both_reads_smooth.1).mono
      inter_subset_left
  have hq : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (B.qQuadratic η) R.room :=
    ((contDiff_qQuad (upperNativeChart C).hk (upperSectionDirection B.upper) η).contMDiff.comp_contMDiffOn
      B.both_reads_smooth.2).mono inter_subset_left
  exact (A.weights_smooth.1.contMDiffOn.mul hp).add (A.weights_smooth.2.contMDiffOn.mul hq)

/-- Exact old-field axial derivative throughout the calibrated room,
including the height-switch correction away from the orbit. -/
theorem centralAxial_rate {x : W U} (hx : x ∈ R.room) :
    dfV fiveModel A.centralAxial C.strip.V x =
      A.weightP x * dfV fiveModel B.pAxial C.strip.V x +
      A.weightQ x * dfV fiveModel B.qCalibrated C.strip.V x +
      deriv (commonHeightWeight A.lo A.hi) (S.f x) * (B.pAxial x - B.qCalibrated x) := by
  have hp := (R.axial_branches_smooth.1.contMDiffAt (R.open_room.mem_nhds hx)).mdifferentiableAt (by simp)
  have hq := (R.axial_branches_smooth.2.contMDiffAt (R.open_room.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [A.blend_rate (R.admitted hx).1 hp hq, (R.weights_exact hx).1, (R.weights_exact hx).2]

/-- Continuity of the actual old-field rate follows from the exact
smooth branch formulas on the calibrated room. -/
theorem centralAxial_rate_continuous :
    ContinuousOn (dfV fiveModel A.centralAxial C.strip.V) R.room := by
  have hpRd := B.both_reads_smooth.1.continuousOn.mono (show R.room ⊆ B.domain from inter_subset_left)
  have hqRd := B.both_reads_smooth.2.continuousOn.mono (show R.room ⊆ B.domain from inter_subset_left)
  have hpθ := (ModelField.continuous_theta (lowerChart C).hr₀).comp_continuousOn hpRd
  have hqθ := (ModelField.continuous_theta (upperNativeChart C).hr₀).comp_continuousOn hqRd
  have hσ : ContinuousOn B.qAxial R.room := B.qArc_smooth.continuous.comp_continuousOn hqRd
  let J : Set ℝ := {σ | -(qProfileRadius C) < σ ∧ σ ^ 2 < qProfileSqSum C}
  have hJ : IsOpen J :=
    (isOpen_lt continuous_const continuous_id).inter (isOpen_lt (continuous_pow 2) continuous_const)
  have hqS : ContDiffOn ℝ ∞ (qHeightProfile B.upper) J := fun σ hσ' =>
    ((qHeightProfile_spec B.upper hσ'.1.le hσ'.2).1).contDiffWithinAt
  have hqD : ContinuousOn (fun x => deriv (qHeightProfile B.upper) (B.qAxial x)) R.room :=
    (hqS.continuousOn_deriv_of_isOpen hJ (by simp)).comp hσ fun _ hx => (R.admitted hx).2.2.1.2
  obtain ⟨hp,hq⟩ := R.axial_branches_smooth
  have hp' : ContinuousOn (dfV fiveModel B.pAxial C.strip.V) R.room :=
    (hpθ.mul hp.continuousOn).neg.congr (fun _ hx => R.pAxial_rate hx)
  have hq' : ContinuousOn (dfV fiveModel B.qCalibrated C.strip.V) R.room :=
    (hqθ.mul (hqD.mul hσ)).congr (fun _ hx => R.qCalibrated_rate hx)
  have hκ := ((commonHeightWeight_smooth A.lo A.hi).continuous_deriv (by simp)).comp S.smooth.continuous
  have h := ((A.weights_smooth.1.continuous.continuousOn.mul hp').add
      (A.weights_smooth.2.continuous.continuousOn.mul hq')).add
      (hκ.continuousOn.mul (hp.continuousOn.sub hq.continuousOn))
  exact h.congr fun _ hx => R.centralAxial_rate hx

/-- The exact two weighted branch rates and the positive correction
from the quantitative value gap. -/
theorem centralQuadratic_rate_lower_bound {x : W U} (hx : x ∈ R.room) (η : ℝ)
    (hgap : B.qQuadratic η x ≤ B.pQuadratic η x - commonMixedNormSq B x / 2) :
    A.weightP x * dfV fiveModel (B.pQuadratic η) C.strip.V x +
      A.weightQ x * dfV fiveModel (B.qQuadratic η) C.strip.V x +
      deriv (commonHeightWeight A.lo A.hi) (S.f x) * (commonMixedNormSq B x / 2) ≤
        dfV fiveModel (A.centralQuadratic η) C.strip.V x := by
  rw [R.quadratic_blend_rate hx η]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (A.switch_deriv_nonneg _))

theorem centralQuadratic_rate_pos_iff {x : W U} (hx : x ∈ R.room) {η : ℝ} (hη : 0 < η)
    (hgap : B.qQuadratic η x ≤ B.pQuadratic η x - commonMixedNormSq B x / 2) :
    0 < dfV fiveModel (A.centralQuadratic η) C.strip.V x ↔ x ∉ range X.gamma := by
  refine ⟨fun h hγ => h.ne' (R.quadratic_blend_zero_on_crossing hx hγ hη), ?_⟩
  intro hγ
  have hpos := (R.weighted_quadratic_sum_pos_iff hx hη).mpr hγ
  have hM : 0 ≤ commonMixedNormSq B x := by unfold commonMixedNormSq; positivity
  have hnonneg := mul_nonneg (A.switch_deriv_nonneg (S.f x)) (div_nonneg hM (by norm_num : (0 : ℝ) ≤ 2))
  exact (add_pos_of_pos_of_nonneg hpos hnonneg).trans_le
    (R.centralQuadratic_rate_lower_bound hx η hgap)

end OriginalCommonCalibratedPatch
end Poincare4D.B2S
