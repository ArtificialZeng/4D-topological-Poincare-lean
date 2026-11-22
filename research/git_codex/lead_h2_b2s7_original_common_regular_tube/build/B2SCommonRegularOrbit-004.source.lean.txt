import B2SCommonRegularTarget
noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S} {X : OneCrossing C}

omit [T2Space P] in
/-- The norm cannot increase in signed time when the corresponding height
stays on the contracting side of the critical value. -/
private theorem signedRadius_antitone (C : NativePair S)
    {p : W U} (hp : p ∈ ({C.p,C.q} : Finset (W U))) {x : W U} {σ t : ℝ}
    (hm : ∀ s ∈ Icc 0 t, C.flow.flow (σ * s) x ∈
      (C.strip.chart p hp).χ '' {z | morseNorm 5 z < C.strip.rm p hp})
    (hh : ∀ s ∈ Icc 0 t, 0 ≤ σ * (S.f (C.flow.flow (σ * s) x) - S.f p)) :
    AntitoneOn (fun s => morseNorm 5 ((C.strip.chart p hp).χ.symm (C.flow.flow (σ * s) x)) ^ 2)
      (Icc 0 t) := by
  let d := C.strip.chart p hp
  let y := fun s => d.χ.symm (C.flow.flow s x)
  let A := fun s => 2 * ModelField.theta d.r₀ (y s) * ‖negPart d.hk (y s)‖ ^ 2
  let B := fun s => -(2 * ModelField.theta d.r₀ (y s) * ‖posPart d.hk (y s)‖ ^ 2)
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun v => morseNorm 5 (y (σ * v)) ^ 2) ((A (σ * s) + B (σ * s)) * σ) s := by
    have ho := C.flow.hasDerivAt_symm_flow hp (hm s hs)
    have ho' (u : ℝ) (hu : u ∈ Icc (σ * s) (σ * s)) :
        HasDerivAt y (ModelField.modelField d.k d.r₀ (y u)) u := by
      rw [Icc_self, mem_singleton_iff] at hu
      subst u
      exact ho
    have h₁ := ModelField.hasDerivAt_normSq_negPart_curve d.hk ho' ⟨le_rfl, le_rfl⟩
    have h₂ := ModelField.hasDerivAt_normSq_posPart_curve d.hk ho' ⟨le_rfl, le_rfl⟩
    have he : (fun v => morseNorm 5 (y v) ^ 2) =
        (fun v => ‖negPart d.hk (y v)‖ ^ 2 + ‖posPart d.hk (y v)‖ ^ 2) :=
      funext fun v => morseNorm_sq_eq_negPart_add_posPart d.hk (y v)
    have hd' : HasDerivAt (fun v => morseNorm 5 (y v) ^ 2) (A (σ * s) + B (σ * s)) (σ * s) := by
      rw [he]
      exact h₁.add h₂
    have hlin : HasDerivAt (fun v : ℝ => σ * v) σ s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul σ
    exact hd'.comp s hlin
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) (HasDerivAt.continuousOn hd)
    (fun s hs => by
      rw [interior_Icc] at hs
      exact (hd s (Ioo_subset_Icc_self hs)).hasDerivWithinAt) ?_
  intro s hs
  rw [interior_Icc] at hs
  have hs' : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
  have hn := d.f_eq_nf_symm (C.strip.modelBall_subset_image_le p hp (hm s hs'))
  rw [morseNormalForm_split] at hn
  have he : (A (σ * s) + B (σ * s)) * σ =
      -4 * ModelField.theta d.r₀ (y (σ * s)) * (σ * (S.f (C.flow.flow (σ * s) x) - S.f p)) := by
    rw [hn]
    dsimp [A, B, y]
    ring
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (ModelField.theta_pos d.hr₀ _).le) (hh s hs')

/-- A closed original small ball cannot be left in the contracting
direction while the height stays on that same side. -/
private theorem signed_smallBall_retained (C : NativePair S)
    {p : W U} (hp : p ∈ ({C.p,C.q} : Finset (W U))) {x : W U} {σ t : ℝ}
    (hx : x ∈ C.strip.closedSmallBall p hp)
    (hh : ∀ s ∈ Icc 0 t, 0 ≤ σ * (S.f (C.flow.flow (σ * s) x) - S.f p)) :
    ∀ s ∈ Icc 0 t, C.flow.flow (σ * s) x ∈ C.strip.closedSmallBall p hp := by
  let d := C.strip.chart p hp
  let M := d.χ '' {y | morseNorm 5 y < C.strip.rm p hp}
  let G := fun s : ℝ => C.flow.flow (σ * s) x
  let Q := G ⁻¹' C.strip.closedSmallBall p hp
  have hG : Continuous G := (C.flow.integral x).continuous.comp (continuous_const.mul continuous_id)
  have hQ : IsClosed Q := (C.strip.isCompact_closedSmallBall p hp).isClosed.preimage hG
  have hM : IsOpen M := C.strip.isOpen_modelBall p hp
  have hr : d.r₀ < C.strip.rm p hp := C.strip.r₀_lt_rm p hp
  have hsub : C.strip.closedSmallBall p hp ⊆ M := image_mono fun y hy =>
    show morseNorm 5 y < C.strip.rm p hp from lt_of_le_of_lt hy hr
  have h0 : 0 ∈ Q := by
    change C.flow.flow (σ * 0) x ∈ C.strip.closedSmallBall p hp
    rwa [mul_zero, C.flow.flow_zero]
  have hy : morseNorm 5 (d.χ.symm x) ≤ d.r₀ := by
    obtain ⟨z, hz, he⟩ := hx
    rw [← he, d.χ.left_inv (d.hsrc z ((show morseNorm 5 z ≤ d.r₀ from hz).trans
      (C.strip.r₀_lt_R p hp).le))]
    exact hz
  have hQ' : Icc 0 t ⊆ Q := by
    refine Icc_subset_of_isClosed_of_step hQ h0 ?_
    intro u hu hknown
    have huM : G u ∈ M := hsub (hknown (right_mem_Icc.mpr hu.1))
    have hev : ∀ᶠ s in 𝓝 u, G s ∈ M := hG.continuousAt (hM.mem_nhds huM)
    obtain ⟨δ, hδ, hδM⟩ := Metric.eventually_nhds_iff.mp hev
    refine mem_nhdsGT_iff_exists_Ioc_subset.mpr
      ⟨min (u + δ / 2) t, lt_min (by linarith) hu.2, fun v hv => ?_⟩
    have hv0 : 0 ≤ v := hu.1.trans hv.1.le
    have hm (s : ℝ) (hs : s ∈ Icc 0 v) : G s ∈ M := by
      by_cases hsu : s ≤ u
      · exact hsub (hknown ⟨hs.1, hsu⟩)
      · apply hδM
        rw [Real.dist_eq, abs_lt]
        have hsu' := hs.2.trans (hv.2.trans (min_le_left _ _))
        constructor <;> linarith
    have hn := signedRadius_antitone C hp hm
      (fun s hs => hh s ⟨hs.1, hs.2.trans (hv.2.trans (min_le_right _ _))⟩)
      (left_mem_Icc.mpr hv0) (right_mem_Icc.mpr hv0) hv0
    change morseNorm 5 (d.χ.symm (G v)) ^ 2 ≤ morseNorm 5 (d.χ.symm (C.flow.flow (σ * 0) x)) ^ 2 at hn
    rw [mul_zero, C.flow.flow_zero] at hn
    change G v ∈ C.strip.closedSmallBall p hp
    refine d.mem_image_of_symm_mem (C.strip.modelBall_subset_image_ball p hp
      (hm v (right_mem_Icc.mpr hv0))) ?_
    exact ((pow_le_pow_iff_left₀ (ModelField.morseNorm_nonneg _) (ModelField.morseNorm_nonneg _)
      two_ne_zero).mp hn).trans hy
  exact fun s hs => hQ' hs

omit [T2Space P] in
private theorem lowerCut_in_model (L : OriginalLowerModelTube X) :
    X.gamma L.sectionData.τ ∈ lowerNativeModelBall C := by
  let d := lowerChart C
  let B := L.sectionData
  have h := B.section_in_chart
  obtain ⟨y, hy, he⟩ := h
  have hb : X.gamma B.τ ∈ d.χ '' Metric.ball 0 d.R' :=
    ⟨y, d.mem_ball_of_le (hy.1.le.trans B.radius_le), he⟩
  refine d.mem_image_of_symm_mem hb ?_
  change morseNorm 5 (lowerCoordinates X B.τ) < C.strip.rm C.p (lower_mem C)
  rw [B.section_radius]
  linarith [B.ring_upper, C.strip.rm_pos C.p (lower_mem C)]

/-- Independent cut witnesses are ordered because each belongs to its own
original chart and the lower model ball retains the forward crossing. -/
theorem originalCommonCut_order (L : OriginalLowerModelTube X) (H : OriginalUpperModelTube X) :
    H.τ < L.sectionData.τ ∧ L.sectionData.cp < H.cq := by
  have ht : H.τ < L.sectionData.τ := by
    by_contra! h
    let t := H.τ - L.sectionData.τ
    have ht : 0 ≤ t := sub_nonneg.mpr h
    have hm := lowerChart_flow_stays C (lowerCut_in_model L) ht
      (fun s _ => by
        rw [← X.orbit]
        exact (originalOrbit_strict_heights X _).1.le) t (right_mem_Icc.mpr ht)
    rw [← X.orbit, sub_add_cancel] at hm
    have hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
    have hH : X.gamma H.τ ∈ (upperNativeChart C).χ '' Metric.ball 0 (upperNativeChart C).R' := by
      obtain ⟨y, hy, he⟩ := H.section_in_chart
      exact ⟨y, (upperNativeChart C).mem_ball_of_le (hy.1.le.trans H.radius_le), he⟩
    exact Set.disjoint_left.mp (C.strip.disjoint C.p (lower_mem C) C.q hq C.distinct)
      (C.strip.modelBall_subset_image_ball C.p (lower_mem C) hm) hH
  refine ⟨ht, ?_⟩
  have hh := (crossing_height_strictAnti X) ht
  simpa only [Function.comp_apply, L.sectionData.section_height, H.section_height] using hh

omit [T2Space P] in
private theorem section_avoids {c : ℝ} {x : W U} (hx : x ∈ C.flow.regularFlowDomain c) :
    x ∉ C.strip.closedSmallBalls := by
  apply C.strip.notMem_closedSmallBalls_iff.mpr
  intro p hp
  have h := hx.2 0 left_mem_uIcc p hp
  rwa [C.flow.flow_zero] at h

theorem originalMiddle_avoids (L : OriginalLowerModelTube X) (H : OriginalUpperModelTube X)
    {s : ℝ} (hs : s ∈ Icc H.τ L.sectionData.τ) :
    X.gamma s ∉ C.strip.closedSmallBalls := by
  apply C.strip.notMem_closedSmallBalls_iff.mpr
  intro p hp hx
  have hc : p = C.p ∨ p = C.q := by simpa using hp
  rcases hc with rfl | rfl
  · let t := L.sectionData.τ - s
    have ht : 0 ≤ t := sub_nonneg.mpr hs.2
    have h := signed_smallBall_retained C hp (σ := 1) (t := t) hx
      (fun u _ => by
        rw [one_mul, ← X.orbit]
        simp only [one_mul, sub_nonneg]
        exact (originalOrbit_strict_heights X _).1.le) t (right_mem_Icc.mpr ht)
    rw [one_mul, ← X.orbit, sub_add_cancel] at h
    exact (C.strip.notMem_closedSmallBalls_iff.mp (section_avoids L.sectionData.section_regular)) C.p hp h
  · let t := s - H.τ
    have ht : 0 ≤ t := sub_nonneg.mpr hs.1
    have h := signed_smallBall_retained C hp (σ := -1) (t := t) hx
      (fun u _ => by
        rw [← X.orbit]
        have h := (originalOrbit_strict_heights X ((-1 : ℝ) * u + s)).2.le
        linarith) t (right_mem_Icc.mpr ht)
    rw [← X.orbit, show (-1 : ℝ) * t + s = H.τ by dsimp [t]; ring] at h
    exact (C.strip.notMem_closedSmallBalls_iff.mp (section_avoids H.section_regular)) C.q hp h

theorem originalMiddle_time_gap (L : OriginalLowerModelTube X) (H : OriginalUpperModelTube X) :
    L.sectionData.τ - H.τ = H.cq - L.sectionData.cp := by
  have h := originalCommonCut_order L H
  let t := L.sectionData.τ - H.τ
  have ht : 0 ≤ t := sub_nonneg.mpr h.1.le
  have hv : S.f (C.flow.flow t (X.gamma H.τ)) = L.sectionData.cp := by
    rw [← X.orbit, sub_add_cancel, L.sectionData.section_height]
  have he := C.flow.f_flow_eq_sub_of_avoid_uIcc' (original_height_smooth_five S)
    (x := X.gamma H.τ) (s := t)
    (by rw [H.section_height]; exact Ioo_subset_Icc_self H.cut_mem)
    (by rw [hv]; exact Ioo_subset_Icc_self L.sectionData.cut_mem)
    (fun u hu p hp hm => by
      rw [uIcc_of_le ht] at hu
      rw [← X.orbit] at hm
      have havoid := originalMiddle_avoids L H (s := u + H.τ)
        ⟨by linarith [hu.1], by dsimp [t] at hu; linarith [hu.2]⟩
      exact (C.strip.notMem_closedSmallBalls_iff.mp havoid) p hp (C.strip.smallBall_subset_closedSmallBall p hp hm))
    t right_mem_uIcc
  rw [hv, H.section_height] at he
  linarith

end Poincare4D.B2S
