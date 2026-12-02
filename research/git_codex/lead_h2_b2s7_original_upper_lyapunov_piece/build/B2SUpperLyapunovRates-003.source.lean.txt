import B2SUpperLyapunovCore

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

variable (B) {A : OriginalCommonBlendCutoffs B}

local notation "dq" => upperNativeChart C
local notation "dir" => upperSectionDirection B.upper

private theorem upperLyapunov_field_bound {x : W U} (hx : x ∈ upperLyapunovRoom B A) :
    x ∉ upperNativeCore C → (dq).r₀ / 2 ≤ morseNorm 5 (B.qRead x) := by
  intro h
  have hD := hx.2.2.2.resolve_right (fun hp => h hp.1)
  linarith [B.upper_read_above_radius hD, (dq).hr₀]

theorem upperLyapunov_rates {x : W U} (hx : x ∈ upperLyapunovRoom B A) (η : ℝ) :
    dfV fiveModel (B.qQuadratic η) C.strip.V x =
      ModelField.theta (dq).r₀ (B.qRead x) *
        (2 * η * ‖qPerp (dq).hk dir (B.qRead x)‖ ^ 2 + 2 * ‖posPart (dq).hk (B.qRead x)‖ ^ 2) ∧
    dfV fiveModel B.qCalibrated C.strip.V x =
      ModelField.theta (dq).r₀ (B.qRead x) *
        (deriv (qHeightProfile B.upper) (B.qAxial x) * B.qAxial x) := by
  have hy : x ∈ qProfileDomain B.upper := hx.2.2.1
  exact ⟨upperTransversePotential_field B.upper hy.1 (upperLyapunov_field_bound B hx) η,
    qHeightCoordinate_field B.upper hy (upperLyapunov_field_bound B hx)⟩

private theorem quadratic_rate_zero_iff {x : W U} (hx : x ∈ upperLyapunovRoom B A)
    {η : ℝ} (hη : 0 < η) :
    dfV fiveModel (B.qQuadratic η) C.strip.V x = 0 ↔
      posPart (dq).hk (B.qRead x) = 0 ∧ qPerp (dq).hk dir (B.qRead x) = 0 := by
  rw [(upperLyapunov_rates B hx η).1]
  have hθ := (ModelField.theta_pos (dq).hr₀ (B.qRead x)).ne'
  rw [mul_eq_zero, or_iff_right hθ]
  have hu := norm_nonneg (qPerp (dq).hk dir (B.qRead x))
  have hv := norm_nonneg (posPart (dq).hk (B.qRead x))
  constructor
  · intro h
    have hp : ‖posPart (dq).hk (B.qRead x)‖ = 0 := by
      nlinarith [mul_nonneg hη.le (sq_nonneg ‖qPerp (dq).hk dir (B.qRead x)‖)]
    have hq : ‖qPerp (dq).hk dir (B.qRead x)‖ = 0 := by
      rw [hp] at h
      have he : η * ‖qPerp (dq).hk dir (B.qRead x)‖ ^ 2 = 0 := by linarith
      exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp he).resolve_left hη.ne')
    exact ⟨norm_eq_zero.mp hp,norm_eq_zero.mp hq⟩
  · rintro ⟨h1,h2⟩
    simp only [h1,h2,norm_zero,zero_pow two_ne_zero,mul_zero,add_zero]

private theorem upperLyapunov_axis_of_arc {x : W U} (hx : x ∈ upperLyapunovRoom B A)
    (hγ : x ∈ closure (range X.gamma)) :
    posPart (dq).hk (B.qRead x) = 0 ∧ qPerp (dq).hk dir (B.qRead x) = 0 ∧
      0 ≤ B.qAxial x ∧ (x ≠ C.q → 0 < B.qAxial x) := by
  have hγ' := hγ
  rw [crossing_closure_range X] at hγ'
  rcases hγ' with ⟨t,rfl⟩ | hep
  · have hRead : B.qRead (X.gamma t) =
        recombine (dq).hk (Real.sqrt (2 * (S.f C.q - S.f (X.gamma t))) • dir) 0 := by
      rcases hx.2.2.2 with hD | hc
      · exact upperTube_coord_on_crossing B.upper hD.1.2 (mem_range_self _)
      · have ht : t ≤ B.upper.δ / 2 + B.upper.τ := by
          by_contra! hbad
          exact (not_lt_of_ge ((crossing_height_strictAnti X).antitone hbad.le)) hc.2
        exact (upperNative_tail_ray B ht).2
    have hAx : B.qAxial (X.gamma t) = Real.sqrt (2 * (S.f C.q - S.f (X.gamma t))) := by
      change qArc _ _ (B.qRead (X.gamma t)) = _
      rw [hRead,qArc_recombine _ _ (upperSectionDirection_norm B.upper)]
    have hpos : 0 < B.qAxial (X.gamma t) := by
      rw [hAx]
      exact Real.sqrt_pos.2 (by linarith [(originalOrbit_strict_heights X t).2])
    refine ⟨by rw [hRead,ModelField.posPart_recombine],?_,hpos.le,fun _ => hpos⟩
    unfold qPerp
    rw [hRead,qArc_recombine _ _ (upperSectionDirection_norm B.upper),
      ModelField.negPart_recombine,sub_self]
  · rcases (by simpa using hep : x = C.p ∨ x = C.q) with rfl | rfl
    · have hcp : S.f C.p < A.hi := B.lower.sectionData.cut_lower.trans
          (A.order.1.trans (A.order.2.1.trans A.order.2.2.1))
      exact False.elim (lt_asymm hcp hx.2.1)
    · have hRead := upper_endpoint_read B
      have ha : B.qAxial C.q = 0 := by
        change qArc _ _ (B.qRead C.q) = 0
        rw [hRead,← qArcL_apply]
        exact map_zero _
      refine ⟨?_,?_,ha.ge,fun h => (h rfl).elim⟩
      · rw [hRead,← ModelField.posPartL_apply]
        exact map_zero _
      · rw [hRead,← qPerpL_apply]
        exact map_zero _

/-- The original complete field has the q Lyapunov signs on the
endpoint piece. The negative ray is genuinely off the closed crossing. -/
theorem upperLyapunov_signs {x : W U} (hx : x ∈ upperLyapunovRoom B A) {η : ℝ} (hη : 0 < η) :
    0 ≤ dfV fiveModel (B.qQuadratic η) C.strip.V x ∧
    (x ∉ closure (range X.gamma) →
      0 < dfV fiveModel (B.qQuadratic η) C.strip.V x ∨
        (dfV fiveModel (B.qQuadratic η) C.strip.V x = 0 ∧
          0 < dfV fiveModel B.qCalibrated C.strip.V x)) ∧
    (x ∈ closure (range X.gamma) →
      dfV fiveModel (B.qQuadratic η) C.strip.V x = 0 ∧
        (x ≠ C.q → dfV fiveModel B.qCalibrated C.strip.V x < 0)) := by
  have hθ := ModelField.theta_pos (dq).hr₀ (B.qRead x)
  have hσ : deriv (qHeightProfile B.upper) (B.qAxial x) < 0 :=
    (qHeightProfile_spec B.upper hx.2.2.1.2.1.le hx.2.2.1.2.2).2.2
  have hn : 0 ≤ dfV fiveModel (B.qQuadratic η) C.strip.V x := by
    rw [(upperLyapunov_rates B hx η).1]
    positivity
  have he := quadratic_rate_zero_iff B hx hη
  refine ⟨hn,?_,?_⟩
  · intro hγ
    rcases hn.eq_or_lt with hz | hz
    · obtain ⟨hp,hq⟩ := he.mp hz.symm
      have hs : B.qAxial x < 0 := by
        by_contra! hn'
        apply hγ
        rcases hx.2.2.2 with hD | hB
        · exact subset_closure ((upperTube_axial_iff_crossing B.upper hD.1.2).mp ⟨hq,hp,hn'⟩)
        · exact upperNative_axis_mem_crossing B hB.1 hB.2 hp hq hn'
      refine Or.inr ⟨hz.symm,?_⟩
      rw [(upperLyapunov_rates B hx η).2]
      exact mul_pos hθ (mul_pos_of_neg_of_neg hσ hs)
    · exact Or.inl hz
  · intro hγ
    obtain ⟨hp,hq,_,hpos⟩ := upperLyapunov_axis_of_arc B hx hγ
    refine ⟨he.mpr ⟨hp,hq⟩,fun hne => ?_⟩
    rw [(upperLyapunov_rates B hx η).2]
    exact mul_neg_of_pos_of_neg hθ (mul_neg_of_neg_of_pos hσ (hpos hne))

theorem upper_endpoint_rates (hx : C.q ∈ upperLyapunovRoom B A) (η : ℝ) :
    dfV fiveModel (B.qQuadratic η) C.strip.V C.q = 0 ∧
      dfV fiveModel B.qCalibrated C.strip.V C.q = 0 := by
  obtain ⟨hp,hq⟩ := upperLyapunov_rates B hx η
  have hs := upper_endpoint_read B
  have ha : B.qAxial C.q = 0 := by
    change qArc _ _ (B.qRead C.q) = 0
    rw [hs,← qArcL_apply]
    exact map_zero _
  rw [hs,← qPerpL_apply,← ModelField.posPartL_apply] at hp
  exact ⟨by simpa only [map_zero,norm_zero,zero_pow two_ne_zero,mul_zero,add_zero] using hp,
    by simpa only [ha,mul_zero] using hq⟩

end Poincare4D.B2S
