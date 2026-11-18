import B2SUpperLyapunovTarget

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

variable (B)

local notation "d" => upperNativeChart C
local notation "e" => upperSectionDirection B.upper

omit [T2Space P] in
theorem upper_core_read {x : W U} (hx : x ∈ upperNativeCore C) :
    B.qRead x = (d).χ.symm x := by
  simp only [OriginalCommonRegularTube.qRead, upperExtendedModelChart, ite_eq_left hx]

omit [T2Space P] in
private theorem upperCore_read_back {x : W U} (hx : x ∈ upperNativeCore C) :
    (d).χ (B.qRead x) = x := by
  obtain ⟨z,hz,he⟩ := hx
  let hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
  have hR : morseNorm 5 z ≤ (d).R := hz.le.trans
    ((half_le_self (C.strip.rm_pos C.q hq).le).trans (C.strip.hrm C.q hq).2)
  rw [upper_core_read B ⟨z,hz,he⟩, ← he, (d).χ.left_inv ((d).hsrc z hR)]

private theorem q_ray_norm {r : ℝ} (hr : 0 ≤ r) :
    morseNorm 5 (recombine (d).hk (r • e) 0) = r := by
  have hn : ‖r • e‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr, upperSectionDirection_norm B.upper, mul_one]
  have h := morseNorm_sq_eq_negPart_add_posPart (d).hk (recombine (d).hk (r • e) 0)
  rw [ModelField.negPart_recombine, ModelField.posPart_recombine, hn, norm_zero, zero_pow two_ne_zero, add_zero] at h
  apply le_antisymm
  · exact (pow_le_pow_iff_left₀ (ModelField.morseNorm_nonneg _) hr two_ne_zero).mp h.le
  · exact (pow_le_pow_iff_left₀ hr (ModelField.morseNorm_nonneg _) two_ne_zero).mp h.ge

private theorem upperBeforeCut_mem_core {t : ℝ} (ht : t ≤ B.upper.τ) :
    X.gamma t ∈ upperNativeCore C := by
  let hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
  obtain ⟨y,hy,he⟩ := upperOrbit_confined_to_cut B.upper t ht
  obtain ⟨z,hz,hze⟩ := upperCut_mem_core B.upper
  have hyR : morseNorm 5 y ≤ (d).R := hy.le.trans (C.strip.hrm C.q hq).2
  have hzR : morseNorm 5 z ≤ (d).R := hz.le.trans
    ((half_le_self (C.strip.rm_pos C.q hq).le).trans (C.strip.hrm C.q hq).2)
  have hyc : upperOrbitCoord X t = y := by
    unfold upperOrbitCoord
    rw [← he, (d).χ.left_inv ((d).hsrc y hyR)]
  have hzc : upperOrbitCoord X B.upper.τ = z := by
    unfold upperOrbitCoord
    rw [← hze, (d).χ.left_inv ((d).hsrc z hzR)]
  have ht' : S.f (X.gamma B.upper.τ) ≤ S.f (X.gamma t) :=
    (crossing_height_strictAnti X).antitone ht
  have hle : morseNorm 5 y ≤ morseNorm 5 z := by
    rw [← hyc, ← hzc, upperOrbitCoord_radial B.upper ht, upperOrbitCoord_radial B.upper le_rfl,
      q_ray_norm B (Real.sqrt_nonneg _), q_ray_norm B (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  exact ⟨y, hle.trans_lt hz, he⟩

theorem upperNativeEndHeight_lt_cut : upperNativeEndHeight B < B.cq := by
  have hδ := B.upper.time_pos
  have h := (crossing_height_strictAnti X) (show B.upper.τ < B.upper.δ / 2 + B.upper.τ by linarith)
  change S.f (X.gamma (B.upper.δ / 2 + B.upper.τ)) < S.f (X.gamma B.upper.τ) at h
  rwa [B.upper.section_height] at h

/-- The genuine q ray, through the supplied overlap interval and all
the way up the native tail. -/
theorem upperNative_tail_ray {t : ℝ} (ht : t ≤ B.upper.δ / 2 + B.upper.τ) :
    X.gamma t ∈ upperNativeCore C ∧
      B.qRead (X.gamma t) = recombine (d).hk (Real.sqrt (2 * (S.f C.q - S.f (X.gamma t))) • e) 0 := by
  by_cases h : t ≤ B.upper.τ
  · have hc := upperBeforeCut_mem_core B h
    exact ⟨hc,(upper_core_read B hc).trans (upperOrbitCoord_radial B.upper h)⟩
  · have hδ := B.upper.time_pos
    have hs : t - B.upper.τ ∈ Ioo 0 B.upper.δ := ⟨by linarith [lt_of_not_ge h],by linarith [ht]⟩
    have H := B.upper.orbit (t - B.upper.τ) hs
    rw [sub_add_cancel] at H
    exact ⟨H.2.1, upperTube_coord_on_crossing B.upper H.1 (mem_range_self _)⟩

omit [T2Space P] in
theorem upper_endpoint_core : C.q ∈ upperNativeCore C :=
  ⟨0, by change morseNorm 5 0 < _; rw [morseNorm_zero]; exact half_pos (C.strip.rm_pos C.q (by simp)),
    (d).hχ0⟩

omit [T2Space P] in
theorem upper_endpoint_read : B.qRead C.q = 0 := by
  calc
    B.qRead C.q = (d).χ.symm C.q := upper_core_read B (upper_endpoint_core (C := C))
    _ = (d).χ.symm ((d).χ 0) := congrArg (fun x : W U => (d).χ.symm x) (d).hχ0.symm
    _ = 0 := (d).χ.left_inv ((d).hsrc 0 (by rw [morseNorm_zero]; exact (d).R_pos.le))

/-- A nonnegative axial zero inside the admitted native cap is on the
actual closed crossing, including the literal endpoint at radius zero. -/
theorem upperNative_axis_mem_crossing {x : W U} (hc : x ∈ upperNativeCore C)
    (hh : upperNativeEndHeight B < S.f x)
    (hp : posPart (d).hk (B.qRead x) = 0) (hn : qPerp (d).hk e (B.qRead x) = 0)
    (hσ : 0 ≤ B.qAxial x) : x ∈ closure (range X.gamma) := by
  let σ := B.qAxial x
  have hz : B.qRead x = recombine (d).hk (σ • e) 0 := by
    conv_lhs => rw [← recombine_decompose (d).hk (B.qRead x)]
    rw [hp, sub_eq_zero.mp hn]
    rfl
  by_cases h0 : σ = 0
  · have hx : x = C.q := by
      rw [← upperCore_read_back B hc,hz,h0,zero_smul]
      have hzz : recombine (d).hk 0 0 = 0 := by
        have h := recombine_decompose (d).hk (0 : Fin 5 → ℝ)
        simpa only [← ModelField.negPartL_apply, ← ModelField.posPartL_apply, map_zero] using h
      rw [hzz, (d).hχ0]
    rw [hx, crossing_closure_range X]
    exact Or.inr (by simp)
  have hσ' : 0 < σ := lt_of_le_of_ne hσ (Ne.symm h0)
  have hf := B.upper.extension_height x (Or.inl hc)
  change morseNormalForm (d).hk (S.f C.q) (B.qRead x) = S.f x at hf
  rw [hz,morseNormalForm_split,ModelField.negPart_recombine,ModelField.posPart_recombine,
    norm_zero,norm_smul,Real.norm_of_nonneg hσ,upperSectionDirection_norm B.upper,mul_one] at hf
  have hlt : S.f x < S.f C.q := by nlinarith [sq_pos_of_pos hσ']
  let b := B.upper.δ / 2 + B.upper.τ
  have hlim : Tendsto (S.f ∘ X.gamma) atBot (𝓝 (S.f C.q)) :=
    S.smooth.continuous.continuousAt.tendsto.comp X.upper_limit
  have hEv : ∀ᶠ t in atBot, S.f x < S.f (X.gamma t) := hlim (Ioi_mem_nhds hlt)
  obtain ⟨a,ha,hab⟩ := (hEv.and (eventually_le_atBot b)).exists
  have hcont : Continuous (S.f ∘ X.gamma) :=
    S.smooth.continuous.comp ((C.flow.integral (X.gamma 0)).continuous.congr
      (fun t => by simpa using (X.orbit t 0).symm))
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc' hab hcont.continuousOn ⟨hh.le,ha.le⟩
  have hγ := upperNative_tail_ray B ht.2
  have hr : Real.sqrt (2 * (S.f C.q - S.f x)) = σ := by
    rw [show 2 * (S.f C.q - S.f x) = σ ^ 2 by linarith,Real.sqrt_sq hσ]
  have he : B.qRead (X.gamma t) = B.qRead x := by
    rw [hγ.2, show S.f (X.gamma t) = S.f x from heq, hr, hz]
  exact subset_closure ⟨t, by rw [← upperCore_read_back B hγ.1, he, upperCore_read_back B hc]⟩

end Poincare4D.B2S
