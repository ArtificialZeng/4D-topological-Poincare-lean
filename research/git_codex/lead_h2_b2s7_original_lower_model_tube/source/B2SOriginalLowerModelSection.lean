import B2SOriginalLowerModelOverlap

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

private theorem lowerSection_gamma_sphere (X : OneCrossing C) {r : ℝ}
    (hr : 0 < r) (hrR : r ≤ (lowerChart C).R) :
    ∃ (τ : ℝ) (y : Fin 5 → ℝ), morseNorm 5 y = r ∧ (lowerChart C).χ y = X.gamma τ := by
  let d := lowerChart C
  let O := d.χ '' {y | morseNorm 5 y < r}
  let K := d.χ '' {y | morseNorm 5 y ≤ r}
  have hO : IsOpen O := d.isOpen_image_of_lt (hrR.trans d.hRR'.le)
  have hK : IsClosed K := (d.isCompact_image_le (hrR.trans_lt d.hRR')).isClosed
  have hpO : C.p ∈ O := d.p_mem_image_lt hr
  have hqK : C.q ∉ K := by
    intro h
    have hq : C.q ∈ ({C.p, C.q} : Finset (W U)) := by simp
    exact Set.disjoint_left.mp (C.strip.disjoint C.p (lower_mem C) C.q hq C.distinct)
      (image_mono (d.le_subset_ball (hrR.trans_lt d.hRR')) h)
      (C.strip.chart C.q hq).p_mem_image_ball
  obtain ⟨tq, htq⟩ := (X.lower_limit.eventually (hO.mem_nhds hpO)).exists
  obtain ⟨tp, htp⟩ := (X.upper_limit.eventually (hK.isOpen_compl.mem_nhds hqK)).exists
  have hconn : IsPreconnected (range X.gamma) := isPreconnected_range (crossing_gamma_continuous X)
  by_contra! h
  have hcover : range X.gamma ⊆ O ∪ Kᶜ := by
    rintro _ ⟨t, rfl⟩
    by_cases ht : X.gamma t ∈ K
    · obtain ⟨y, hy, he⟩ := ht
      exact Or.inl ⟨y, lt_of_le_of_ne hy (fun he' => h t y he' he), he⟩
    · exact Or.inr ht
  have hdis : Disjoint O Kᶜ :=
    disjoint_compl_right_iff_subset.mpr (image_mono fun _ hy => (show morseNorm 5 _ < r from hy).le)
  obtain hleft | hright := hconn.subset_or_subset hO hK.isOpen_compl hdis hcover
  · exact Set.disjoint_left.mp hdis (hleft (mem_range_self tp)) htp
  · exact Set.disjoint_left.mp hdis htq (hright (mem_range_self tq))

theorem originalOrbit_strict_heights (X : OneCrossing C) (t : ℝ) :
    S.f C.p < S.f (X.gamma t) ∧ S.f (X.gamma t) < S.f C.q := by
  have hanti := crossing_height_strictAnti X
  have hf := S.smooth.continuous
  have hl := hf.continuousAt.tendsto.comp X.lower_limit
  have hu := hf.continuousAt.tendsto.comp X.upper_limit
  have hp : S.f C.p ≤ S.f (X.gamma (t + 1)) :=
    le_of_tendsto hl ((eventually_ge_atTop (t + 1)).mono fun _ h => hanti.antitone h)
  have hq : S.f (X.gamma (t - 1)) ≤ S.f C.q :=
    ge_of_tendsto hu ((eventually_le_atBot (t - 1)).mono fun _ h => hanti.antitone h)
  exact ⟨hp.trans_lt (hanti (by linarith : t < t + 1)),
    (hanti (by linarith : t - 1 < t)).trans_le hq⟩

/-- A literal section of the same crossing beyond its complete small ball. -/
theorem exists_originalLowerModelSection (X : OneCrossing C) :
    Nonempty (OriginalLowerModelSection X) := by
  let hp := lower_mem C
  let d := lowerChart C
  let ρ := C.strip.rm C.p hp
  let r := (d.r₀ + ρ / 2) / 2
  have hρR : ρ ≤ d.R := (C.strip.hrm C.p hp).2
  have hρmin : 2 * d.r₀ < ρ := (C.strip.hrm C.p hp).1
  have hρ : 0 < ρ := by linarith [d.hr₀]
  have h₀r : d.r₀ < r := by dsimp [r]; linarith
  have hrhalf : r < ρ / 2 := by dsimp [r]; linarith
  have hrρ : r < ρ := by linarith
  obtain ⟨τ, y, hyr, hyx⟩ := lowerSection_gamma_sphere X (d.hr₀.trans h₀r) (hrρ.le.trans hρR)
  let x := X.gamma τ
  let cp := S.f x
  have hyR : morseNorm 5 y ≤ d.R := by rw [hyr]; exact hrρ.le.trans hρR
  have hxB : x ∈ d.χ '' Metric.ball 0 d.R' := ⟨y, d.mem_ball_of_le hyR, hyx⟩
  have hc : cp ∈ Ioo C.a C.b := C.strip.inStrip C.p hp hxB
  have hxavoid : ∀ p hp, x ∉ C.strip.closedSmallBall p hp := by
    intro p hp hx
    by_cases hpq : p = C.p
    · subst p
      obtain ⟨z, hz, hzχ⟩ := hx
      have hzR : morseNorm 5 z ≤ d.R :=
        (show morseNorm 5 z ≤ d.r₀ from hz).trans (C.strip.r₀_lt_R C.p hp).le
      have hyz : y = z := d.χ.injOn (d.hsrc y hyR) (d.hsrc z hzR) (hyx.trans hzχ.symm)
      have hle : r ≤ d.r₀ := by rw [← hyr, hyz]; exact hz
      exact h₀r.not_ge hle
    · exact Set.disjoint_left.mp (C.strip.disjoint C.p (lower_mem C) p hp (Ne.symm hpq)) hxB
        (C.strip.closedSmallBall_subset_image_ball p hp hx)
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  let B : Set (W U) := d.χ '' {y | morseNorm 5 y < ρ / 2}
  let O : Set (W U) := S.f ⁻¹' Ioo C.a C.b ∩ C.strip.closedSmallBallsᶜ ∩ B
  have hB : IsOpen B := d.isOpen_image_of_lt (by linarith [d.hRR'])
  have hO : IsOpen O :=
    ((isOpen_Ioo.preimage hf.continuous).inter C.strip.isClosed_closedSmallBalls.isOpen_compl).inter hB
  have hxO : x ∈ O :=
    ⟨⟨hc, C.strip.notMem_closedSmallBalls_iff.mpr hxavoid⟩, ⟨y, by change morseNorm 5 y < ρ / 2; rwa [hyr], hyx⟩⟩
  have hpath : Continuous (fun t => C.flow.flow t x) := (C.flow.integral x).continuous
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), C.flow.flow t x ∈ O :=
    hpath.continuousAt (hO.mem_nhds (by rwa [C.flow.flow_zero]))
  obtain ⟨δ, hδ, hδmem⟩ := Metric.eventually_nhds_iff.mp hev
  have hstay {t : ℝ} (ht : |t| < δ) : ∀ s ∈ uIcc 0 t, C.flow.flow s x ∈ O := by
    intro s hs
    apply hδmem
    rw [Real.dist_eq, sub_zero, abs_lt]
    rw [mem_uIcc] at hs
    rw [abs_lt] at ht
    rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hav {t : ℝ} (ht : |t| < δ) :
      ∀ s ∈ uIcc 0 t, ∀ p hp, C.flow.flow s x ∉ C.strip.closedSmallBall p hp :=
    fun s hs => C.strip.notMem_closedSmallBalls_iff.mp (hstay ht s hs).1.2
  have hlev {t : ℝ} (ht : |t| < δ) : S.f (C.flow.flow t x) = cp - t := by
    have hft : S.f (C.flow.flow t x) ∈ Ioo C.a C.b := (hstay ht t right_mem_uIcc).1.1
    exact C.flow.f_flow_eq_sub_of_avoid_uIcc' hf ⟨hc.1.le, hc.2.le⟩ ⟨hft.1.le, hft.2.le⟩
      (fun s hs p hp hm => hav ht s hs p hp (C.strip.smallBall_subset_closedSmallBall p hp hm))
      t right_mem_uIcc
  have hpc : S.f C.p < cp := (originalOrbit_strict_heights X τ).1
  have hcq : cp < S.f C.q := (originalOrbit_strict_heights X τ).2
  have hypos : posPart d.hk y ≠ 0 := by
    intro hn
    have h := d.hnorm y hyR
    rw [hyx, morseNormalForm_split, hn, norm_zero] at h
    change cp = _ at h
    nlinarith [sq_nonneg ‖negPart d.hk y‖]
  have hsec : x ∈ C.flow.regularFlowDomain cp := by
    refine ⟨hc, fun s hs p hp => ?_⟩
    change s ∈ uIcc 0 (cp - cp) at hs
    rw [sub_self, uIcc_self, mem_singleton_iff] at hs
    rw [hs, C.flow.flow_zero]
    exact hxavoid p hp
  have hxPatch : x ∈ d.χ '' lowerModelPatch C ρ :=
    ⟨y, ⟨by rw [hyr]; exact hrρ, hypos⟩, hyx⟩
  have hyr' : morseNorm 5 (lowerCoordinates X τ) = r := by
    unfold lowerCoordinates
    rw [← hyx, d.χ.left_inv (d.hsrc y hyR)]
    exact hyr
  refine ⟨⟨cp, ρ, r, τ, δ, hpc, hcq, hc, hρR, h₀r, hrhalf, hδ, rfl,
    hyr', hsec, hxPatch, ?_⟩⟩
  intro t ht
  have ha : |t| < δ := by rw [abs_of_neg ht.2]; linarith [ht.1]
  rw [X.orbit]
  change C.flow.flow t x ∈ lowerModelDomain C cp ρ ∧
    C.flow.flow t x ∈ lowerNativeModelBall C ∧ C.flow.π cp (C.flow.flow t x) = x
  have hπ : C.flow.π cp (C.flow.flow t x) = x := by
    unfold RelativeGradientFlow.π
    rw [hlev ha, C.flow.add, show t + (cp - t - cp) = 0 by ring, C.flow.flow_zero]
  have ht' := hstay ha t right_mem_uIcc
  have habove : cp < S.f (C.flow.flow t x) := by rw [hlev ha]; linarith [ht.2]
  have hreg := C.flow.flow_mem_regularFlowDomain hf hsec ht'.1.1 (hav ha)
  have himg : C.flow.π cp (C.flow.flow t x) ∈ d.χ '' lowerModelPatch C ρ := by rw [hπ]; exact hxPatch
  have hbelow : ρ / 2 < ρ := by linarith
  exact ⟨⟨⟨habove, hreg⟩, himg⟩,
    image_mono (fun z hz => show morseNorm 5 z < ρ from lt_trans hz hbelow) ht'.2, hπ⟩

end Poincare4D.B2S
