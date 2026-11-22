import B2SOriginalLowerModelTube
import B2SProfileUpperRay

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C}

omit [T2Space P] in
private theorem lowerAnchor_mem_model (B : OriginalLowerModelTube X) :
    X.gamma B.sectionData.τ ∈ lowerNativeModelBall C := by
  let d := lowerChart C
  have hxB : X.gamma B.sectionData.τ ∈ d.χ '' Metric.ball 0 d.R' := by
    obtain ⟨z, hz, he⟩ := B.sectionData.section_in_chart
    exact ⟨z, d.mem_ball_of_le (hz.1.le.trans B.sectionData.radius_le), he⟩
  refine ⟨lowerCoordinates X B.sectionData.τ, ?_, d.symm_image_eq hxB⟩
  change morseNorm 5 (lowerCoordinates X B.sectionData.τ) < C.strip.rm C.p (lower_mem C)
  rw [B.sectionData.section_radius]
  linarith [B.sectionData.ring_upper, C.strip.rm_pos C.p (lower_mem C)]

private theorem lowerSegment_stays {a b : ℝ} (hab : a ≤ b)
    (ha : X.gamma a ∈ lowerNativeModelBall C) :
    ∀ t ∈ Icc 0 (b - a), C.flow.flow t (X.gamma a) ∈ lowerNativeModelBall C := by
  apply lowerChart_flow_stays C ha (sub_nonneg.mpr hab)
  intro s _
  rw [← X.orbit]
  exact (originalOrbit_strict_heights X (s + a)).1.le

/-- The native model confinements put the chosen cuts in their original order. -/
theorem originalProfile_cuts_ordered (B : OriginalLowerModelTube X) (T : OriginalUpperModelTube X) :
    B.sectionData.cp < T.cq := by
  have hlt : T.τ < B.sectionData.τ := by
    by_contra! h
    have hp := lowerSegment_stays h (lowerAnchor_mem_model B)
      (T.τ - B.sectionData.τ) (right_mem_Icc.mpr (sub_nonneg.mpr h))
    rw [← X.orbit, show T.τ - B.sectionData.τ + B.sectionData.τ = T.τ by ring] at hp
    have hq := upperOrbit_confined_to_cut T T.τ le_rfl
    let hq' : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
    exact Set.disjoint_left.mp (C.strip.disjoint C.p (lower_mem C) C.q hq' C.distinct)
      (C.strip.modelBall_subset_image_ball C.p (lower_mem C) hp)
      (C.strip.modelBall_subset_image_ball C.q hq' hq)
  rw [← B.sectionData.section_height, ← T.section_height]
  exact crossing_height_strictAnti X hlt

private theorem lowerOrbit_scale {a b : ℝ} (hab : a ≤ b)
    (ha : X.gamma a ∈ lowerNativeModelBall C) :
    ∃ l : ℝ, 0 < l ∧ lowerCoordinates X b =
      recombine (lowerChart C).hk (l • negPart (lowerChart C).hk (lowerCoordinates X a))
        (l⁻¹ • posPart (lowerChart C).hk (lowerCoordinates X a)) := by
  obtain ⟨l, hl, he⟩ := lowerChart_flow_scaling C (sub_nonneg.mpr hab) (lowerSegment_stays hab ha)
  refine ⟨l, hl, ?_⟩
  simpa only [lowerCoordinates, ← X.orbit, show b - a + a = b by ring] using he

private theorem lowerOrbit_on_model_ray (B : OriginalLowerModelTube X) {t : ℝ}
    (ht : X.gamma t ∈ lowerNativeModelBall C) :
    ∃ α : ℝ, 0 < α ∧ lowerCoordinates X t =
      recombine (lowerChart C).hk 0 (α • lowerDirection X B.tail.T) := by
  let d := lowerChart C
  let e := lowerDirection X B.tail.T
  let z := lowerCoordinates X t
  let r := B.sectionData.r
  have hr : 0 < r := d.hr₀.trans B.sectionData.ring_lower
  rcases le_or_gt B.sectionData.τ t with h | h
  · obtain ⟨l, hl, he⟩ := lowerOrbit_scale h (lowerAnchor_mem_model B)
    change z = _ at he
    rw [B.anchor_ray, negPart_recombine, posPart_recombine, smul_zero, smul_smul] at he
    exact ⟨l⁻¹ * r, mul_pos (inv_pos.mpr hl) hr, he⟩
  · obtain ⟨l, hl, he⟩ := lowerOrbit_scale h.le ht
    have hn := congrArg (negPart d.hk) (B.anchor_ray.symm.trans he)
    rw [negPart_recombine, negPart_recombine, eq_comm] at hn
    have hzero : negPart d.hk z = 0 := (smul_eq_zero.mp hn).resolve_left hl.ne'
    have hp := congrArg (posPart d.hk) (B.anchor_ray.symm.trans he)
    rw [posPart_recombine, posPart_recombine] at hp
    have hpos : (l * r) • e = posPart d.hk z := by
      simpa only [smul_smul, mul_inv_cancel₀ hl.ne', one_smul] using
        congrArg (fun v : EuclideanSpace ℝ (Fin (5 - d.k)) => l • v) hp
    refine ⟨l * r, mul_pos hl hr, ?_⟩
    change z = recombine d.hk 0 ((l * r) • e)
    rw [hpos, ← hzero, recombine_decompose]

omit [T2Space P] in
private theorem lowerModelLift_on_ray {n k : ℕ} (hk : k ≤ n) {e : EuclideanSpace ℝ (Fin (n-k))}
    (he : ‖e‖ = 1) {r p s : ℝ} (hr : 0 < r) (hs : p < s) :
    LowerModel.modelLift hk p s (recombine hk 0 (r • e)) =
      recombine hk 0 (Real.sqrt (2 * (s-p)) • e) := by
  have hscale : LowerModel.liftScale p s 0 = Real.sqrt (2 * (s-p)) := by
    unfold LowerModel.liftScale
    rw [add_zero, Real.sqrt_sq (sub_nonneg.mpr hs.le)]
    congr 1
    ring
  unfold LowerModel.modelLift
  simp only [negPart_recombine, posPart_recombine, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, hscale, smul_zero, norm_smul, Real.norm_of_nonneg hr.le, he, mul_one, smul_smul]
  congr 2
  field_simp

/-- The actual lower chart at an admitted point of the same crossing. -/
theorem lowerExtended_coord_on_crossing (B : OriginalLowerModelTube X) {x : W U}
    (hx : x ∈ lowerExtendedModelDomain C B.sectionData.cp B.sectionData.ρ) (hcross : x ∈ range X.gamma) :
    lowerExtendedModelChart C B.sectionData.cp x =
      recombine (lowerChart C).hk 0 (Real.sqrt (2 * (S.f x - S.f C.p)) • lowerDirection X B.tail.T) := by
  obtain ⟨t,rfl⟩ := hcross
  let d := lowerChart C
  let e := lowerDirection X B.tail.T
  have he : ‖e‖ = 1 := B.tail.direction_unit
  by_cases hm : X.gamma t ∈ lowerNativeModelBall C
  · obtain ⟨r, hr, hray⟩ := lowerOrbit_on_model_ray B hm
    have hh := B.extension_height (X.gamma t) hx
    rw [lowerExtendedModelChart, ite_eq_left hm] at hh ⊢
    change morseNormalForm d.hk (S.f C.p) (lowerCoordinates X t) = _ at hh
    rw [hray, morseNormalForm_split, negPart_recombine, posPart_recombine, norm_zero,
      norm_smul, Real.norm_of_nonneg hr.le, he, mul_one] at hh
    have hs : 2 * (S.f (X.gamma t) - S.f C.p) = r ^ 2 := by linarith
    rw [hs, Real.sqrt_sq hr.le]
    exact hray
  · have ht : X.gamma t ∈ lowerModelDomain C B.sectionData.cp B.sectionData.ρ := hx.resolve_left hm
    let cp := B.sectionData.cp
    let u := S.f (X.gamma t) - cp
    have hπ : C.flow.π cp (X.gamma t) = X.gamma (u + t) := (X.orbit u t).symm
    have hc : cp ∈ Icc C.a C.b := Ioo_subset_Icc_self B.sectionData.cut_mem
    have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
      fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
    have h := C.flow.f_π hf hc ht.1.2
    rw [hπ] at h
    have hb := (crossing_height_strictAnti X).injective (h.trans B.sectionData.section_height.symm)
    rw [lowerExtendedModelChart_on_tube C B.sectionData.radius_le hc B.sectionData.cut_lower ht,
      lowerModelLift, hπ, hb]
    change LowerModel.modelLift d.hk (S.f C.p) (S.f (X.gamma t)) (lowerCoordinates X B.sectionData.τ) = _
    rw [B.anchor_ray]
    exact lowerModelLift_on_ray d.hk he (d.hr₀.trans B.sectionData.ring_lower)
      (originalOrbit_strict_heights X t).1

theorem lowerExtended_pArc_on_crossing (B : OriginalLowerModelTube X) {x : W U}
    (hx : x ∈ lowerExtendedModelDomain C B.sectionData.cp B.sectionData.ρ) (hcross : x ∈ range X.gamma) :
    lowerArc X B.tail.T (lowerExtendedModelChart C B.sectionData.cp x) =
      Real.sqrt (2 * (S.f x - S.f C.p)) := by
  rw [lowerExtended_coord_on_crossing B hx hcross, lowerArc, posPart_recombine, inner_smul_left,
    real_inner_self_eq_norm_sq, B.tail.direction_unit]
  simp

end Poincare4D.B2S
