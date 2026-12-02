import B2SCommonCalibratedRoom

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperTransverse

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

def pTransverseZero (x : W U) : Prop :=
  negPart (lowerChart C).hk (B.pRead x) = 0 ∧ lowerPerp X B.lower.tail.T (B.pRead x) = 0

def qTransverseZero (x : W U) : Prop :=
  qPerp (upperNativeChart C).hk (upperSectionDirection B.upper) (B.qRead x) = 0 ∧
    posPart (upperNativeChart C).hk (B.qRead x) = 0

def pBranch (η μ : ℝ) (x : W U) : ℝ := B.pQuadratic η x + μ * B.pAxial x

def qBranch (η μ : ℝ) (x : W U) : ℝ := qProfilePotential B.upper η μ x

theorem p_zero_on_crossing {x : W U} (hx : x ∈ B.domain) (hxΓ : x ∈ range X.gamma) :
    B.pTransverseZero x := by
  have hP := lowerExtended_coord_on_crossing B.lower (Or.inr hx.1.1) hxΓ
  have hA := lowerExtended_pArc_on_crossing B.lower (Or.inr hx.1.1) hxΓ
  change B.pRead x = _ at hP
  change lowerArc X B.lower.tail.T (B.pRead x) = _ at hA
  change _ = 0 ∧ lowerPerp X B.lower.tail.T (B.pRead x) = 0
  constructor
  · rw [hP, negPart_recombine]
  · rw [lowerPerp, hA, hP, posPart_recombine, sub_self]

theorem q_zero_on_crossing {x : W U} (hx : x ∈ B.domain) (hxΓ : x ∈ range X.gamma) :
    B.qTransverseZero x :=
  let h := (upperTube_axial_iff_crossing B.upper hx.1.2).mpr hxΓ
  ⟨h.1,h.2.1⟩

end OriginalCommonRegularTube

omit [T2Space P] in
private theorem lower_section_coordinate_at_ray {α : ℝ} (ha : 0 < α) :
    lowerModelSectionCoord C B.cp
      (recombine (lowerChart C).hk 0 (α • lowerDirection X B.lower.tail.T)) =
      lowerCoordinates X B.lower.sectionData.τ := by
  let d := lowerChart C
  let e := lowerDirection X B.lower.tail.T
  let r := B.lower.sectionData.r
  have hs : S.f C.p < B.cp := B.lower.sectionData.cut_lower
  have hr : 0 < r := d.hr₀.trans B.lower.sectionData.ring_lower
  have hscale : LowerModel.liftScale (S.f C.p) B.cp 0 = r := by
    unfold LowerModel.liftScale
    rw [add_zero, Real.sqrt_sq (sub_nonneg.mpr hs.le)]
    have hh : B.cp - S.f C.p + (B.cp - S.f C.p) = r ^ 2 := by
      change B.lower.sectionData.cp - S.f C.p + (B.lower.sectionData.cp - S.f C.p) =
        B.lower.sectionData.r ^ 2
      rw [B.lower.anchor_height]
      ring
    rw [hh, Real.sqrt_sq hr.le]
  rw [B.lower.anchor_ray]
  change LowerModel.modelLift d.hk (S.f C.p) B.cp (recombine d.hk 0 (α • e)) = recombine d.hk 0 (r • e)
  unfold LowerModel.modelLift
  simp only [negPart_recombine, posPart_recombine, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, hscale, smul_zero, norm_smul, Real.norm_of_nonneg ha.le,
    show ‖e‖ = 1 from B.lower.tail.direction_unit, mul_one, smul_smul]
  congr 2
  field_simp

theorem lower_axis_iff_crossing {x : W U} (hx : x ∈ B.domain) (ha : 0 < B.pAxial x) :
    B.pTransverseZero x ↔ x ∈ range X.gamma := by
  constructor
  · rintro ⟨hn,hp⟩
    let d := lowerChart C
    let e := lowerDirection X B.lower.tail.T
    have hvec : posPart d.hk (B.pRead x) = B.pAxial x • e := sub_eq_zero.mp hp
    have hcoord : B.pRead x = recombine d.hk 0 (B.pAxial x • e) := by
      conv_lhs => rw [← recombine_decompose d.hk (B.pRead x)]
      rw [hn,hvec]
    have hct : B.cp ∈ Icc C.a C.b := Ioo_subset_Icc_self B.lower.sectionData.cut_mem
    have hBack : lowerModelInverse C B.cp (B.pRead x) = x := by
      change lowerModelInverse C B.cp (lowerExtendedModelChart C B.cp x) = x
      rw [lowerExtendedModelChart_on_tube C B.lower.sectionData.radius_le hct B.lower.sectionData.cut_lower hx.1.1]
      exact (lowerModelTubeChart C B.lower.sectionData.radius_le hct B.lower.sectionData.cut_lower).left_inv hx.1.1
    have hcut : d.χ (lowerCoordinates X B.lower.sectionData.τ) = X.gamma B.lower.sectionData.τ := by
      apply d.symm_image_eq
      obtain ⟨y,hy,he⟩ := B.lower.sectionData.section_in_chart
      exact ⟨y,d.mem_ball_of_le (hy.1.le.trans B.lower.sectionData.radius_le),he⟩
    have hsect : lowerModelSectionCoord C B.cp (B.pRead x) = lowerCoordinates X B.lower.sectionData.τ := by
      rw [hcoord, lower_section_coordinate_at_ray ha]
    have hh : lowerModelHeight C (B.pRead x) = S.f x := (B.both_reads_height hx).1
    unfold lowerModelInverse at hBack
    rw [hh,hsect,hcut,← X.orbit] at hBack
    exact ⟨_,hBack⟩
  · exact B.p_zero_on_crossing hx

namespace OriginalCommonCalibratedPatch

variable (R : OriginalCommonCalibratedPatch A)

omit [T2Space P] in
theorem p_positive {x : W U} (hx : x ∈ R.room) : 0 < B.pAxial x :=
  (R.admitted hx).2.2.2.2.1

omit [T2Space P] in
theorem q_above_cutoff {x : W U} (hx : x ∈ R.room) : qProfileCutoff B.upper < B.qAxial x :=
  (R.admitted hx).2.2.2.2.2

omit [T2Space P] in
theorem q_positive {x : W U} (hx : x ∈ R.room) : 0 < B.qAxial x :=
  (qProfileCutoff_pos B.upper).trans (R.q_above_cutoff hx)

theorem p_zero_iff {x : W U} (hx : x ∈ R.room) :
    B.pTransverseZero x ↔ x ∈ range X.gamma :=
  lower_axis_iff_crossing hx.1 (R.p_positive hx)

theorem q_zero_iff {x : W U} (hx : x ∈ R.room) :
    B.qTransverseZero x ↔ x ∈ range X.gamma := by
  constructor
  · rintro ⟨h₁,h₂⟩
    exact (upperTube_axial_iff_crossing B.upper hx.1.1.2).mp ⟨h₁,h₂,(R.q_positive hx).le⟩
  · exact B.q_zero_on_crossing hx.1

theorem coincidence_on_crossing {x : W U} (hx : x ∈ R.room) (hΓ : x ∈ range X.gamma)
    (η μ : ℝ) :
    B.pQuadratic η x = 0 ∧ B.qQuadratic η x = 0 ∧
    B.qCalibrated x = B.pAxial x ∧ B.pBranch η μ x = B.qBranch η μ x := by
  obtain ⟨hn,hp⟩ := B.p_zero_on_crossing hx.1 hΓ
  obtain ⟨hq,hv⟩ := B.q_zero_on_crossing hx.1 hΓ
  have hP : B.pQuadratic η x = 0 := by
    change lowerQuad X B.lower.tail.T η (B.pRead x) = 0
    rw [lowerQuad,hn,hp]
    simp
  have hQ : B.qQuadratic η x = 0 := by
    change qQuad (upperNativeChart C).hk (upperSectionDirection B.upper) η (B.qRead x) = 0
    rw [qQuad,hq,hv]
    simp
  have hA : B.qCalibrated x = B.pAxial x :=
    qHeightCoordinate_eq_lowerArc B.lower B.upper hx.1.1.2 (Or.inr hx.1.1.1) hΓ
  exact ⟨hP,hQ,hA,by
    change B.pQuadratic η x + μ * B.pAxial x = B.qQuadratic η x + μ * B.qCalibrated x
    rw [hP,hQ,hA]⟩

end OriginalCommonCalibratedPatch
end Poincare4D.B2S
