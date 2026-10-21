import NativeMiddleNewFlowEscapeTarget
import Mathlib.Dynamics.OmegaLimit

/-! Compact Lyapunov-pair consumer. Proof ported, with explicit credit, from
DifferentialGeometry/Topology/Morse/Cancellation/Flow/CancelFlow.lean:20–88 and 494–643.
Here the input is an actual topological Flow; no manifold or boundaryless input. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace Poincare4D.NativeRelativeCriticalSwap.FlowCompactLyapunov
variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
theorem frequently_of_clusterPt_within {C : Set X} {F : Filter X} {z : X} (hz : ClusterPt z F)
    (hF : F ≤ 𝓟 C) {P : X → Prop} (hP : ∀ᶠ y in 𝓝[C] z, P y) : ∃ᶠ y in F, P y := by
  have hne := hz.neBot
  have h1 : 𝓝 z ⊓ F ≤ 𝓝[C] z := le_inf inf_le_left (inf_le_right.trans hF)
  exact (Eventually.frequently (h1 hP)).filter_mono inf_le_right

theorem exists_pos_lt_of_hasDerivAt_pos {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : HasDerivAt g r 0) : ∃ t₀ : ℝ, 0 < t₀ ∧ g 0 < g t₀ := by
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hg)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope g 0 t :=
    ((tendsto_order.1 (hslope.mono_left (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne'))).1
      0 hr)
  obtain ⟨t₀, ht₀, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht₀' : (0 : ℝ) < t₀ := hpos
  rw [slope_def_field, sub_zero] at ht₀
  refine ⟨t₀, ht₀', ?_⟩
  have := (div_pos_iff_of_pos_right ht₀').1 ht₀
  linarith

theorem exists_pos_gt_of_hasDerivAt_neg {g : ℝ → ℝ} {r : ℝ} (hr : r < 0)
    (hg : HasDerivAt g r 0) : ∃ t₀ : ℝ, 0 < t₀ ∧ g t₀ < g 0 := by
  obtain ⟨t₀, ht₀, h⟩ := exists_pos_lt_of_hasDerivAt_pos (g := fun t => -g t) (r := -r)
    (by linarith) hg.neg
  exact ⟨t₀, ht₀, by simpa using h⟩

variable (Φ : Flow ℝ X)

omit [T2Space X] in
theorem hasDerivAt_comp_flow_shift {L : X → ℝ} {x : X} {t r : ℝ}
    (h : HasDerivAt (fun s => L (Φ s (Φ t x))) r 0) :
    HasDerivAt (fun s => L (Φ s x)) r t := by
  have h2 : HasDerivAt (fun s => L (Φ (t + s) x)) r 0 := by
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change L (Φ (t + s) x) = L (Φ s (Φ t x))
    rw [← Φ.map_add, add_comm]
  have h2' : HasDerivAt (fun s => L (Φ (t + s) x)) r (t - t) := by rwa [sub_self]
  have h3 := h2'.comp_sub_const t t
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change L (Φ s x) = L (Φ (t + (s - t)) x)
  rw [add_sub_cancel]

theorem tendsto_add_atTop (t : ℝ) : Tendsto (t + ·) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨b - t, fun s hs => by linarith⟩

theorem exists_omegaLimit_subset {C : Set X} (hC : IsCompact C) {L₁ : X → ℝ}
    (hL₁ : ContinuousOn L₁ C) {Z : Set X}
    (hd₁ : ∀ x ∈ C, ∃ r : ℝ, r ≤ 0 ∧ HasDerivAt (fun s => L₁ (Φ s x)) r 0 ∧ (r = 0 → x ∈ Z))
    {x : X} (hcon : ∀ t, 0 ≤ t → Φ t x ∈ C) :
    ∃ Ω : Set X, Ω.Nonempty ∧ IsCompact Ω ∧ Ω ⊆ C ∩ Z ∧ ∀ t, MapsTo (Φ t) Ω Ω := by
  set g : ℝ → ℝ := fun t => L₁ (Φ t x) with hg
  have hder : ∀ t, 0 ≤ t → ∃ r : ℝ, r ≤ 0 ∧ HasDerivAt g r t := by
    intro t ht
    obtain ⟨r, hr, hd', -⟩ := hd₁ _ (hcon t ht)
    exact ⟨r, hr, hasDerivAt_comp_flow_shift Φ hd'⟩
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro t ht
      obtain ⟨r, -, h⟩ := hder t ht
      exact h.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨r, -, h⟩ := hder t ht.le
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨r, hr, h⟩ := hder t ht.le
      rw [h.deriv]; exact hr
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hL₁
  set G : ℝ → ℝ := fun t => g (max t 0) with hG
  have hGanti : Antitone G := fun a b hab =>
    hanti (by simp) (by simp) (max_le_max hab le_rfl)
  have hGbdd : BddBelow (range G) := ⟨-B, by
    rintro _ ⟨m, rfl⟩
    have h1 := hB _ (hcon (max m 0) (le_max_right _ _))
    rw [Real.norm_eq_abs] at h1
    have := neg_abs_le (L₁ (Φ (max m 0) x))
    change -B ≤ L₁ (Φ (max m 0) x)
    linarith⟩
  set ℓ := ⨅ m, G m with hℓ
  have hGℓ : Tendsto G atTop (𝓝 ℓ) := tendsto_atTop_ciInf hGanti hGbdd
  have hGle : ∀ m, ℓ ≤ G m := fun m => ciInf_le hGbdd m
  have hGeq : ∀ t, 0 ≤ t → G t = L₁ (Φ t x) := fun t ht => by
    simp only [hG, hg, max_eq_left ht]
  set Ω := omegaLimit atTop (⇑Φ) {x} with hΩ
  have himage : closure (image2 (⇑Φ) (Ici 0) {x}) ⊆ C := by
    refine closure_minimal ?_ hC.isClosed
    rintro _ ⟨t, ht, y, hy, rfl⟩
    rw [mem_singleton_iff] at hy
    subst hy
    exact hcon t ht
  have hΩC : Ω ⊆ C :=
    (omegaLimit_subset_closure_image2 atTop (⇑Φ) {x} (Ici_mem_atTop (0 : ℝ))).trans
      himage
  have hΩne : Ω.Nonempty :=
    nonempty_omegaLimit_of_isCompact_absorbing atTop (⇑Φ) {x} hC
      ⟨Ici 0, Ici_mem_atTop 0, himage⟩ (singleton_nonempty x)
  have hΩc : IsCompact Ω := hC.of_isClosed_subset (isClosed_omegaLimit _ _ _) hΩC
  have hinv : ∀ t, MapsTo (Φ t) Ω Ω :=
    Flow.isInvariant_omegaLimit atTop Φ {x} fun t => tendsto_add_atTop t
  set u : ℝ → X := fun t => Φ t x with hu
  set F : Filter X := map u atTop with hF
  have hFC : F ≤ 𝓟 C := by
    rw [hF, le_principal_iff, mem_map]
    exact eventually_atTop.2 ⟨0, fun t ht => hcon t ht⟩
  have hΩZ : ∀ z ∈ Ω, z ∈ Z := by
    intro z hz
    have hzC : z ∈ C := hΩC hz
    obtain ⟨r, hr0, hdz, hrZ⟩ := hd₁ z hzC
    by_contra hzZ
    have hrneg : r < 0 := lt_of_le_of_ne hr0 fun h => hzZ (hrZ h)
    have hzF : ClusterPt z F :=
      ((mem_omegaLimit_singleton_iff_mapClusterPt atTop (⇑Φ) x z).1 hz).clusterPt
    have hLz : L₁ z = ℓ := by
      by_contra hne
      set ε := |L₁ z - ℓ| / 2 with hε
      have hε0 : 0 < ε := by
        have : 0 < |L₁ z - ℓ| := abs_pos.2 (sub_ne_zero.2 hne)
        positivity
      have h1 : ∀ᶠ y in 𝓝[C] z, |L₁ y - L₁ z| < ε :=
        (hL₁ z hzC).tendsto (Metric.ball_mem_nhds (L₁ z) hε0)
      have h2 : ∀ᶠ y in F, |L₁ y - ℓ| < ε := by
        rw [hF, eventually_map]
        filter_upwards [hGℓ (Metric.ball_mem_nhds ℓ hε0), eventually_ge_atTop 0] with t ht ht0
        rw [← hGeq t ht0]; exact ht
      obtain ⟨y, hy1, hy2⟩ :=
        ((frequently_of_clusterPt_within hzF hFC h1).and_eventually h2).exists
      have := abs_sub_le (L₁ z) (L₁ y) ℓ
      rw [abs_sub_comm (L₁ z) (L₁ y)] at this
      linarith
    obtain ⟨t₀, ht₀, hlt⟩ := exists_pos_gt_of_hasDerivAt_neg hrneg hdz
    rw [Φ.map_zero_apply, hLz] at hlt
    set F' : Filter X := map (Φ t₀) F with hF'
    have hF'C : F' ≤ 𝓟 C := by
      rw [hF', hF, map_map, le_principal_iff, mem_map]
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      change Φ t₀ (Φ t x) ∈ C
      rw [← Φ.map_add, add_comm]; exact hcon _ (by positivity)
    have hzF' : ClusterPt (Φ t₀ z) F' :=
      hzF.map (Φ.continuous_toFun t₀).continuousAt tendsto_map
    have hzC' : Φ t₀ z ∈ C := by
      rw [← hC.isClosed.closure_eq, mem_closure_iff_clusterPt]
      exact hzF'.mono hF'C
    have h1 : ∀ᶠ y in 𝓝[C] (Φ t₀ z), L₁ y < ℓ := (hL₁ _ hzC').tendsto (Iio_mem_nhds hlt)
    have h2 : ∀ᶠ y in F', ℓ ≤ L₁ y := by
      rw [hF', hF, map_map, eventually_map]
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      change ℓ ≤ L₁ (Φ t₀ (Φ t x))
      rw [← Φ.map_add, ← hGeq _ (by positivity)]
      exact hGle _
    obtain ⟨y, hy1, hy2⟩ :=
      ((frequently_of_clusterPt_within hzF' hF'C h1).and_eventually h2).exists
    linarith
  exact ⟨Ω, hΩne, hΩc, fun z hz => ⟨hΩC hz, hΩZ z hz⟩, hinv⟩

theorem exists_exit_of_lyapunov_pair {C : Set X} (hC : IsCompact C) {L₁ L₂ : X → ℝ}
    (hL₁ : ContinuousOn L₁ C) (hL₂ : ContinuousOn L₂ C) {Z : Set X}
    (hd₁ : ∀ x ∈ C, ∃ r : ℝ, r ≤ 0 ∧ HasDerivAt (fun s => L₁ (Φ s x)) r 0 ∧ (r = 0 → x ∈ Z))
    (hd₂ : ∀ x ∈ C ∩ Z, ∃ r : ℝ, 0 < r ∧ HasDerivAt (fun s => L₂ (Φ s x)) r 0) :
    ∀ x ∈ C, ∃ t, 0 ≤ t ∧ Φ t x ∉ C := by
  intro x _
  by_contra hcon
  push Not at hcon
  obtain ⟨Ω, hΩne, hΩc, hΩCZ, hinv⟩ := exists_omegaLimit_subset Φ hC hL₁ hd₁ hcon
  obtain ⟨w, hwΩ, hwmax⟩ := hΩc.exists_isMaxOn hΩne (hL₂.mono fun z hz => (hΩCZ hz).1)
  obtain ⟨r, hr, hdw⟩ := hd₂ w (hΩCZ hwΩ)
  obtain ⟨t₀, -, hgt⟩ := exists_pos_lt_of_hasDerivAt_pos hr hdw
  have h1 : L₂ (Φ 0 w) < L₂ (Φ t₀ w) := hgt
  rw [Φ.map_zero_apply] at h1
  have h2 : L₂ (Φ t₀ w) ≤ L₂ w := hwmax (hinv t₀ hwΩ)
  linarith


end Poincare4D.NativeRelativeCriticalSwap.FlowCompactLyapunov
