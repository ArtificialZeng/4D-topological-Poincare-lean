import B2SCrossingEscapeTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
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

/-- The exact native time maps, bundled for the topological omega-limit API. -/
def originalEscapeFlow (C : NativePair S) : Flow ℝ (W U) where
  toFun := C.flow.flow
  cont' := originalFlow_joint_continuous C
  map_add' s t x := by simpa only [add_comm] using (C.flow.add x t s).symm
  map_zero' := C.flow.initial

omit [T2Space P] in
theorem originalBand_compact (C : NativePair S) :
    IsCompact (S.f ⁻¹' Icc C.a C.b) :=
  NativeCompactGradientSlab.isCompact_heightSlab C.strip
    (original_height_smooth_five S) le_rfl le_rfl

section Cluster

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- Every cluster of a trapped half-orbit is stationary and has strictly
lower potential than its regular starting point. -/
private theorem trapped_halfOrbit
    (Φ : Flow ℝ M) {K : Set M} (hK : IsCompact K) {L : M → ℝ} (hL : Continuous L)
    {p q x : M} (hx : x ∉ ({p,q} : Set M)) {d : ℝ}
    (hbound : ∀ y ∈ K, d ≤ L y)
    (hanti : ∀ y, Antitone (fun t => L (Φ t y)))
    (hstrict : ∀ y ∈ K, y ∉ ({p,q} : Set M) → ∃ t : ℝ, 0 < t ∧ L (Φ t y) < L y)
    (hstay : ∀ t : ℝ, 0 ≤ t → Φ t x ∈ K) :
    let Ω := omegaLimit atTop (⇑Φ) {x}
    Ω.Nonempty ∧ ∀ z ∈ Ω, z ∈ ({p,q} : Set M) ∧ L z < L x := by
  let g : ℝ → ℝ := fun t => L (Φ (max t 0) x)
  have hg : Antitone g := fun _ _ hst => hanti x (max_le_max hst le_rfl)
  have hb : BddBelow (range g) := ⟨d, by
    rintro _ ⟨t, rfl⟩
    exact hbound _ (hstay _ (le_max_right _ _))⟩
  let ℓ := ⨅ t, g t
  have hlim : Tendsto (fun t => L (Φ t x)) atTop (𝓝 ℓ) :=
    (tendsto_atTop_ciInf hg hb).congr' ((eventually_ge_atTop (0 : ℝ)).mono
      fun t ht => by simp [g, max_eq_left ht])
  let Ω := omegaLimit atTop (⇑Φ) {x}
  have himage : closure (image2 (⇑Φ) (Ici 0) {x}) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    rintro _ ⟨t, ht, y, hy, rfl⟩
    obtain rfl := mem_singleton_iff.mp hy
    exact hstay t ht
  have hΩK : Ω ⊆ K :=
    (omegaLimit_subset_closure_image2 atTop (⇑Φ) {x} (Ici_mem_atTop 0)).trans himage
  have hne : Ω.Nonempty :=
    nonempty_omegaLimit_of_isCompact_absorbing atTop (⇑Φ) {x} hK
      ⟨Ici 0, Ici_mem_atTop 0, himage⟩ (singleton_nonempty x)
  have hinv : ∀ t, MapsTo (Φ t) Ω Ω :=
    Flow.isInvariant_omegaLimit atTop Φ {x} FlowCompactLyapunov.tendsto_add_atTop
  have hval : ∀ z ∈ Ω, L z = ℓ := by
    intro z hz
    have hc := (mem_omegaLimit_singleton_iff_mapClusterPt atTop (⇑Φ) x z).mp hz
    have hc' : ClusterPt (L z) (map (fun t => L (Φ t x)) atTop) :=
      (hc.tendsto_comp hL.continuousAt.tendsto).clusterPt
    have := hc'.neBot
    exact tendsto_nhds_unique (tendsto_id.mono_left inf_le_left)
      (tendsto_id.mono_left (inf_le_right.trans hlim))
  obtain ⟨t, ht, hdrop⟩ := hstrict x (by simpa only [Φ.map_zero_apply] using hstay 0 le_rfl) hx
  have hℓx : ℓ < L x := (ciInf_le hb t).trans_lt (by simpa [g, max_eq_left ht.le] using hdrop)
  refine ⟨hne, fun z hz => ⟨?_, hval z hz ▸ hℓx⟩⟩
  by_contra hzc
  obtain ⟨r, _, hr⟩ := hstrict z (hΩK hz) hzc
  rw [hval _ (hinv r hz), hval z hz] at hr
  exact lt_irrefl _ hr

end Cluster

omit [T2Space P] in
private theorem original_strict_steps (C : NativePair S) {y : W U}
    (hy : S.f y ∈ Icc C.a C.b) (hn : y ∉ ({C.p,C.q} : Set (W U))) :
    (∃ t : ℝ, 0 < t ∧ S.f (C.flow.flow t y) < S.f y) ∧
    (∃ t : ℝ, 0 < t ∧ S.f y < S.f (C.flow.flow (-t) y)) := by
  have hc : y ∉ ({C.p,C.q} : Finset (W U)) := by simpa using hn
  have hneg : dfV fiveModel S.f C.strip.V y < 0 := C.strip.neg y hy hc
  have hd : HasDerivAt (fun t => S.f (C.flow.flow t y))
      (dfV fiveModel S.f C.strip.V y) 0 := by
    simpa only [C.flow.initial] using
      C.flow.hasDerivAt_f_flow (original_height_smooth_five S) y 0
  constructor
  · obtain ⟨t, ht, h⟩ := FlowCompactLyapunov.exists_pos_gt_of_hasDerivAt_neg hneg hd
    exact ⟨t, ht, by simpa only [C.flow.initial] using h⟩
  · have hr := hd.comp_of_eq (0 : ℝ) (hasDerivAt_neg' (x := (0 : ℝ))) (neg_zero.symm)
    have hrev : HasDerivAt (fun t => S.f (C.flow.flow (-t) y))
        (-dfV fiveModel S.f C.strip.V y) 0 := by
      simpa only [Function.comp_def, C.flow.initial, mul_neg_one] using hr
    obtain ⟨t, ht, h⟩ := FlowCompactLyapunov.exists_pos_lt_of_hasDerivAt_pos (neg_pos.mpr hneg) hrev
    exact ⟨t, ht, by simpa only [neg_zero, C.flow.initial] using h⟩

/-- Trapping in both time directions forces convergence to the two
original endpoints, in their prescribed order. -/
theorem original_trapped_limits (C : NativePair S) {x : W U}
    (hn : x ∉ ({C.p,C.q} : Set (W U)))
    (hstay : ∀ t : ℝ, S.f (C.flow.flow t x) ∈ Icc C.a C.b) :
    Tendsto (fun t => C.flow.flow t x) atTop (𝓝 C.p) ∧
    Tendsto (fun t => C.flow.flow t x) atBot (𝓝 C.q) := by
  let Φ := originalEscapeFlow C
  let K := S.f ⁻¹' Icc C.a C.b
  have hK : IsCompact K := originalBand_compact C
  have hf := original_height_smooth_five S
  have hmono (y : W U) : Antitone (fun t => S.f (Φ t y)) := C.flow.f_flow_antitone hf y
  have hfwd (t : ℝ) (_ : 0 ≤ t) : Φ t x ∈ K := hstay t
  have hbwd (t : ℝ) (_ : 0 ≤ t) : Φ.reverse t x ∈ K := hstay (-t)
  have hforward := trapped_halfOrbit Φ hK S.smooth.continuous hn
    (d := C.a) (fun y hy => hy.1) hmono
    (fun y hy hny => (original_strict_steps C hy hny).1) hfwd
  have hreverse := trapped_halfOrbit Φ.reverse hK S.smooth.continuous.neg hn
    (d := -C.b) (fun y hy => neg_le_neg hy.2)
    (fun y s t hst => neg_le_neg (hmono y (neg_le_neg hst)))
    (fun y hy hny => by
      obtain ⟨t, ht, h⟩ := (original_strict_steps C hy hny).2
      exact ⟨t, ht, neg_lt_neg h⟩) hbwd
  obtain ⟨u, hu⟩ := hforward.1
  obtain ⟨v, hv⟩ := hreverse.1
  obtain ⟨huc, hul⟩ := hforward.2 u hu
  obtain ⟨hvc, hvl⟩ := hreverse.2 v hv
  have hpq := C.window.2.2.1
  have hu_cases : u = C.p ∨ u = C.q := by simpa using huc
  have hv_cases : v = C.p ∨ v = C.q := by simpa using hvc
  have hbetween : S.f C.p < S.f x ∧ S.f x < S.f C.q := by
    constructor
    · rcases hu_cases with rfl | rfl
      · exact hul
      · exact hpq.trans hul
    · have hv' : S.f x < S.f v := neg_lt_neg_iff.mp hvl
      rcases hv_cases with rfl | rfl
      · exact hv'.trans hpq
      · exact hv'
  constructor
  · refine hK.tendsto_nhds_of_unique_mapClusterPt
      ((eventually_ge_atTop (0 : ℝ)).mono hfwd) ?_
    intro z _ hz
    obtain ⟨hc, hlt⟩ := hforward.2 z
      ((mem_omegaLimit_singleton_iff_mapClusterPt atTop (⇑Φ) x z).mpr hz)
    have he : z = C.p ∨ z = C.q := by simpa using hc
    exact he.resolve_right fun h => (h ▸ hlt).not_ge hbetween.2.le
  · have hlim : Tendsto (fun t => Φ.reverse t x) atTop (𝓝 C.q) := by
      refine hK.tendsto_nhds_of_unique_mapClusterPt
        ((eventually_ge_atTop (0 : ℝ)).mono hbwd) ?_
      intro z _ hz
      obtain ⟨hc, hlt⟩ := hreverse.2 z
        ((mem_omegaLimit_singleton_iff_mapClusterPt atTop (⇑Φ.reverse) x z).mpr hz)
      have he : z = C.p ∨ z = C.q := by simpa using hc
      exact he.resolve_left fun h => (neg_lt_neg_iff.mp (h ▸ hlt)).not_ge hbetween.1.le
    change Tendsto (fun t => Φ t x) atBot (𝓝 C.q)
    simpa only [Function.comp_def, Flow.reverse_apply, neg_neg] using
      hlim.comp tendsto_neg_atBot_atTop

/-- Off the closed orbit, one strict finite exit is forced by the original
complete flow. The two stationary endpoints are part of the closed orbit. -/
theorem originalCrossingEscape_holds (X : OneCrossing C) :
    OriginalCrossingEscape X := by
  intro x hx hxA
  by_contra h
  push Not at h
  have hmono := C.flow.f_flow_antitone (original_height_smooth_five S) x
  have h0 : S.f (C.flow.flow 0 x) = S.f x := by rw [C.flow.initial]
  have htrap (t : ℝ) : S.f (C.flow.flow t x) ∈ Icc C.a C.b := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact ⟨hx.1.trans (by simpa only [C.flow.initial] using hmono ht.le), h.2 t ht⟩
    · rwa [h0]
    · exact ⟨h.1 t ht, (show S.f (C.flow.flow t x) ≤ S.f x by
        simpa only [C.flow.initial] using hmono ht.le).trans hx.2⟩
  have hn : x ∉ ({C.p,C.q} : Set (W U)) := by
    intro hc
    exact hxA (by rw [crossing_closure_range X]; exact Or.inr hc)
  obtain ⟨hp, hq⟩ := original_trapped_limits C hn htrap
  obtain ⟨t, rfl⟩ := X.unique x hp hq
  exact hxA (subset_closure (mem_range_self t))

end Poincare4D.B2S
