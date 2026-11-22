import B2SOriginalUpperModelLift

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

omit [T2Space P] in
private theorem upperSection_gammaContinuous (X : OneCrossing C) : Continuous X.gamma :=
  (C.flow.integral (X.gamma 0)).continuous.congr fun t => by simpa using (X.orbit t 0).symm

private theorem upperSection_gamma_sphere (X : OneCrossing C) {r : ℝ}
    (hr : 0 < r) (hrR : r ≤ (upperNativeChart C).R) :
    ∃ (τ : ℝ) (y : Fin 5 → ℝ), morseNorm 5 y = r ∧ (upperNativeChart C).χ y = X.gamma τ := by
  let d := upperNativeChart C
  let O := d.χ '' {y | morseNorm 5 y < r}
  let K := d.χ '' {y | morseNorm 5 y ≤ r}
  have hO : IsOpen O := d.isOpen_image_of_lt (hrR.trans d.hRR'.le)
  have hK : IsClosed K := (d.isCompact_image_le (hrR.trans_lt d.hRR')).isClosed
  have hqO : C.q ∈ O := d.p_mem_image_lt hr
  have hpK : C.p ∉ K := by
    intro h
    have hp : C.p ∈ ({C.p, C.q} : Finset (W U)) := by simp
    have hq : C.q ∈ ({C.p, C.q} : Finset (W U)) := by simp
    exact Set.disjoint_left.mp (C.strip.disjoint C.q hq C.p hp C.distinct.symm)
      (image_mono (d.le_subset_ball (hrR.trans_lt d.hRR')) h)
      (C.strip.chart C.p hp).p_mem_image_ball
  obtain ⟨tq, htq⟩ := (X.upper_limit.eventually (hO.mem_nhds hqO)).exists
  obtain ⟨tp, htp⟩ := (X.lower_limit.eventually (hK.isOpen_compl.mem_nhds hpK)).exists
  have hconn : IsPreconnected (range X.gamma) := isPreconnected_range (upperSection_gammaContinuous X)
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

/-- A section of the actual crossing in the original upper model annulus.
The positive orbit segment lies in the open upper lift domain and projects
back to the very same section point. -/
theorem exists_originalUpperModelSection (X : OneCrossing C) :
    ∃ (cq ρ τ δ : ℝ),
      cq ∈ Ioo C.a C.b ∧ cq < S.f C.q ∧
      0 < ρ ∧ ρ ≤ (upperNativeChart C).R ∧ 0 < δ ∧
      S.f (X.gamma τ) = cq ∧
      X.gamma τ ∈ C.flow.regularFlowDomain cq ∧
      X.gamma τ ∈ (upperNativeChart C).χ '' upperModelPatch C ρ ∧
      (∀ t ∈ Ioo 0 δ, X.gamma (t + τ) ∈ upperModelDomain C cq ρ ∧
        X.gamma (t + τ) ∈ (upperNativeChart C).χ ''
          {y | morseNorm 5 y < C.strip.rm C.q (by simp) / 2} ∧
        C.flow.π cq (X.gamma (t + τ)) = X.gamma τ) := by
  let hq : C.q ∈ ({C.p, C.q} : Finset (W U)) := by simp
  let d := upperNativeChart C
  let ρ := C.strip.rm C.q hq
  let r := (d.r₀ + ρ / 2) / 2
  have hρR : ρ ≤ d.R := (C.strip.hrm C.q hq).2
  have hρmin : 2 * d.r₀ < ρ := (C.strip.hrm C.q hq).1
  have hρ : 0 < ρ := by linarith [d.hr₀]
  have h₀r : d.r₀ < r := by dsimp [r]; linarith
  have hrhalf : r < ρ / 2 := by dsimp [r]; linarith
  have hrρ : r < ρ := by linarith
  obtain ⟨τ, y, hyr, hyx⟩ := upperSection_gamma_sphere X (d.hr₀.trans h₀r) (hrρ.le.trans hρR)
  let x := X.gamma τ
  let cq := S.f x
  have hyR : morseNorm 5 y ≤ d.R := by rw [hyr]; exact hrρ.le.trans hρR
  have hxB : x ∈ d.χ '' Metric.ball 0 d.R' := ⟨y, d.mem_ball_of_le hyR, hyx⟩
  have hc : cq ∈ Ioo C.a C.b := C.strip.inStrip C.q hq hxB
  have hxavoid : ∀ p hp, x ∉ C.strip.closedSmallBall p hp := by
    intro p hp hx
    by_cases hpq : p = C.q
    · subst p
      obtain ⟨z, hz, hzχ⟩ := hx
      have hzR : morseNorm 5 z ≤ d.R :=
        (show morseNorm 5 z ≤ d.r₀ from hz).trans (C.strip.r₀_lt_R C.q hq).le
      have hyz : y = z := d.χ.injOn (d.hsrc y hyR) (d.hsrc z hzR) (hyx.trans hzχ.symm)
      have hle : r ≤ d.r₀ := by rw [← hyr, hyz]; exact hz
      exact h₀r.not_ge hle
    · exact Set.disjoint_left.mp (C.strip.disjoint C.q hq p hp (Ne.symm hpq)) hxB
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
  have hlev {t : ℝ} (ht : |t| < δ) : S.f (C.flow.flow t x) = cq - t := by
    have hft : S.f (C.flow.flow t x) ∈ Ioo C.a C.b := (hstay ht t right_mem_uIcc).1.1
    exact C.flow.f_flow_eq_sub_of_avoid_uIcc' hf ⟨hc.1.le, hc.2.le⟩ ⟨hft.1.le, hft.2.le⟩
      (fun s hs p hp hm => hav ht s hs p hp (C.strip.smallBall_subset_closedSmallBall p hp hm))
      t right_mem_uIcc
  have hanti : Antitone (S.f ∘ X.gamma) := by
    intro a b hab
    change S.f (X.gamma b) ≤ S.f (X.gamma a)
    rw [← show b - a + a = b by ring, X.orbit]
    exact C.flow.f_flow_le hf _ (sub_nonneg.mpr hab)
  have hleq (t : ℝ) : S.f (X.gamma t) ≤ S.f C.q :=
    ge_of_tendsto (hf.continuous.continuousAt.tendsto.comp X.upper_limit)
      ((eventually_le_atBot t).mono fun s hs => hanti hs)
  have hcq : cq < S.f C.q := by
    have hhalf : |-(δ / 2)| < δ := by rw [abs_neg, abs_of_pos (by positivity)]; linarith
    have h := hleq (-(δ / 2) + τ)
    rw [X.orbit, ← show x = X.gamma τ from rfl, hlev hhalf] at h
    linarith
  have hyneg : negPart d.hk y ≠ 0 := by
    intro hn
    have h := d.hnorm y hyR
    rw [hyx, morseNormalForm_split, hn, norm_zero] at h
    change cq = _ at h
    nlinarith [sq_nonneg ‖posPart d.hk y‖]
  have hsec : x ∈ C.flow.regularFlowDomain cq := by
    refine ⟨hc, fun s hs p hp => ?_⟩
    change s ∈ uIcc 0 (cq - cq) at hs
    rw [sub_self, uIcc_self, mem_singleton_iff] at hs
    rw [hs, C.flow.flow_zero]
    exact hxavoid p hp
  have hxPatch : x ∈ d.χ '' upperModelPatch C ρ :=
    ⟨y, ⟨by rw [hyr]; exact hrρ, hyneg⟩, hyx⟩
  refine ⟨cq, ρ, τ, δ, hc, hcq, hρ, hρR, hδ, rfl, hsec, hxPatch, ?_⟩
  intro t ht
  have ha : |t| < δ := by simpa only [abs_of_pos ht.1] using ht.2
  rw [X.orbit]
  change C.flow.flow t x ∈ upperModelDomain C cq ρ ∧ C.flow.flow t x ∈ B ∧
    C.flow.π cq (C.flow.flow t x) = x
  have hπ : C.flow.π cq (C.flow.flow t x) = x := by
    unfold RelativeGradientFlow.π
    rw [hlev ha, C.flow.add, show t + (cq - t - cq) = 0 by ring, C.flow.flow_zero]
  have ht' := hstay ha t right_mem_uIcc
  have hbelow : S.f (C.flow.flow t x) < cq := by rw [hlev ha]; linarith [ht.1]
  have hreg := C.flow.flow_mem_regularFlowDomain hf hsec ht'.1.1 (hav ha)
  have himg : C.flow.π cq (C.flow.flow t x) ∈ d.χ '' upperModelPatch C ρ := by rw [hπ]; exact hxPatch
  exact ⟨⟨⟨hbelow, hreg⟩, himg⟩, ht'.2, hπ⟩

end Poincare4D.B2S
