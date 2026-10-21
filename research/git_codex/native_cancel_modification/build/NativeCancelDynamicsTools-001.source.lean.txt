import NativeCancelModificationTarget
import NativeGradientFlowLaws
noncomputable section
set_option autoImplicit false
open Set Filter DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology
namespace Poincare4D.NativeCancelDynamicsTools
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H}
theorem eventually_gt_of_hasDerivAt_pos {g : ℝ → ℝ} {r t : ℝ} (hr : 0 < r)
    (hg : HasDerivAt g r t) : ∀ᶠ s in 𝓝[>] t, g t < g s := by
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hg)
  have hev : ∀ᶠ s in 𝓝[>] t, 0 < slope g t s :=
    ((tendsto_order.1 (hslope.mono_left (nhdsWithin_mono _ fun s (hs : t < s) => hs.ne'))).1
      0 hr)
  filter_upwards [hev, self_mem_nhdsWithin] with s hs hts
  have hts' : t < s := hts
  rw [slope_def_field] at hs
  have := (div_pos_iff_of_pos_right (by linarith)).1 hs
  linarith

theorem eventually_lt_of_hasDerivAt_neg {g : ℝ → ℝ} {r t : ℝ} (hr : r < 0)
    (hg : HasDerivAt g r t) : ∀ᶠ s in 𝓝[>] t, g s < g t := by
  have := eventually_gt_of_hasDerivAt_pos (g := fun s => -g s) (r := -r) (by linarith) hg.neg
  filter_upwards [this] with s hs
  linarith

theorem antitoneOn_Icc_of_hasDerivAt_nonpos' {g g' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hle : ∀ t ∈ Ioo a b, g' t ≤ 0) :
    AntitoneOn g (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
  · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]; exact hle t ht

theorem monotoneOn_Icc_of_hasDerivAt_nonneg' {g g' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hle : ∀ t ∈ Ioo a b, 0 ≤ g' t) :
    MonotoneOn g (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
  · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
  · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]; exact hle t ht

theorem nonpos_of_deriv_le_mul {h h' : ℝ → ℝ} {K a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt h (h' t) t) (h0 : h a ≤ 0)
    (hK : ∀ t ∈ Icc a b, 0 ≤ h t → h' t ≤ K * h t) : ∀ t ∈ Icc a b, h t ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, hpos⟩ := hcon
  have hcont : ContinuousOn h (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  set S : Set ℝ := Icc a t₁ ∩ h ⁻¹' Iic 0 with hS
  have hScl : IsClosed S :=
    (hcont.mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset hScl inter_subset_left
  have haS : a ∈ S := ⟨left_mem_Icc.2 ht₁.1, h0⟩
  obtain ⟨hts, hts0⟩ := hSc.sSup_mem ⟨a, haS⟩
  set ts := sSup S with hts_def
  have hts0' : h ts ≤ 0 := hts0
  have hts1 : ts < t₁ := lt_of_le_of_ne hts.2 (fun h => by rw [h] at hts0'; linarith)
  have hgt : ∀ t ∈ Ioc ts t₁, 0 < h t := by
    intro t ht
    by_contra hle
    push Not at hle
    have hmem : t ∈ S := ⟨⟨hts.1.trans ht.1.le, ht.2⟩, hle⟩
    have := le_csSup hSc.bddAbove hmem
    linarith [ht.1]
  set φ : ℝ → ℝ := fun t => Real.exp (-K * t) * h t with hφ
  have hφd : ∀ t ∈ Icc ts t₁, HasDerivAt φ (Real.exp (-K * t) * (h' t - K * h t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => Real.exp (-K * t)) (Real.exp (-K * t) * (-K)) t := by
      have h0 : HasDerivAt (fun t : ℝ => -K * t) (-K) t := by
        simpa using (hasDerivAt_id t).const_mul (-K)
      exact (Real.hasDerivAt_exp (-K * t)).comp t h0
    have h2 := h1.mul (hd t ⟨hts.1.trans ht.1, ht.2.trans ht₁.2⟩)
    convert h2 using 1; ring
  have hanti : AntitoneOn φ (Icc ts t₁) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos' hφd fun t ht => ?_
    have hpos' := hgt t ⟨ht.1, ht.2.le⟩
    have := hK t ⟨hts.1.trans ht.1.le, ht.2.le.trans ht₁.2⟩ hpos'.le
    have : 0 < Real.exp (-K * t) := Real.exp_pos _
    nlinarith
  have hle := hanti (left_mem_Icc.2 hts1.le) (right_mem_Icc.2 hts1.le) hts1.le
  simp only [hφ] at hle
  have e1 : 0 < Real.exp (-K * t₁) := Real.exp_pos _
  have e2 : 0 < Real.exp (-K * ts) := Real.exp_pos _
  nlinarith [mul_pos e1 hpos, mul_nonpos_iff.2 (Or.inl ⟨e2.le, hts0'⟩)]


variable [IsManifold I ∞ M] [T2Space M]
theorem integralCurve_eq_on_Icc_of_agree {V₁ V₂ : (x : M) → TangentSpace I x}
    (hV₁ : ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) 1 (fun x => (⟨x, V₁ x⟩ : TangentBundle I M)))
    {U : Set M} (hU : IsOpen U) (hV : ∀ x ∈ U, V₁ x = V₂ x) {γ₁ γ₂ : ℝ → M}
    (hγ₁ : IsMIntegralCurve γ₁ V₁) (hγ₂ : IsMIntegralCurve γ₂ V₂) (h0 : γ₁ 0 = γ₂ 0) {T : ℝ}
    (hmem : ∀ s ∈ Ico 0 T, γ₁ s ∈ U) : ∀ s ∈ Icc 0 T, γ₂ s = γ₁ s := by
  have hQ : IsClosed {s : ℝ | γ₂ s = γ₁ s} := isClosed_eq hγ₂.continuous hγ₁.continuous
  refine Icc_subset_of_isClosed_of_step hQ (by simp [h0]) fun t ht hIcc => ?_
  have hxt : γ₂ t = γ₁ t := hIcc (right_mem_Icc.2 ht.1)
  have hc₁ : IsMIntegralCurveAt γ₁ V₁ t := hγ₁.isMIntegralCurveAt t
  have hc₂ : IsMIntegralCurveAt γ₂ V₁ t := by
    have hev : ∀ᶠ s in 𝓝 t, γ₂ s ∈ U :=
      hγ₂.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (hxt ▸ hmem t ht))
    filter_upwards [hev] with s hs
    have := hγ₂ s
    rwa [← hV _ hs] at this
  have heq := NativeFlow.integralCurveAt_eventuallyEq
    hV₁.contMDiffAt hc₁ hc₂ hxt.symm
  exact nhdsWithin_le_nhds (heq.mono fun s hs => hs.symm)

theorem integralCurve_eq_on_Icc_neg_of_agree {V₁ V₂ : (x : M) → TangentSpace I x}
    (hV₁ : ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) 1 (fun x => (⟨x, V₁ x⟩ : TangentBundle I M)))
    {U : Set M} (hU : IsOpen U) (hV : ∀ x ∈ U, V₁ x = V₂ x) {γ₁ γ₂ : ℝ → M}
    (hγ₁ : IsMIntegralCurve γ₁ V₁) (hγ₂ : IsMIntegralCurve γ₂ V₂) (h0 : γ₁ 0 = γ₂ 0) {T : ℝ}
    (hmem : ∀ s ∈ Ioc (-T) 0, γ₁ s ∈ U) : ∀ s ∈ Icc (-T) 0, γ₂ s = γ₁ s := by
  have hV₁' : ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) 1
      (fun x => (⟨x, -V₁ x⟩ : TangentBundle I M)) := hV₁.neg_section
  have hr₁ : IsMIntegralCurve (fun s => γ₁ (-s)) (-V₁) := by
    have hc := hγ₁.comp_mul (-1)
    have e : (γ₁ ∘ fun s : ℝ => s * (-1)) = fun s => γ₁ (-s) := by
      funext s; simp [Function.comp]
    have e' : (-1 : ℝ) • V₁ = -V₁ := by funext y; exact neg_one_smul ℝ (V₁ y)
    rwa [e, e'] at hc
  have hr₂ : IsMIntegralCurve (fun s => γ₂ (-s)) (-V₂) := by
    have hc := hγ₂.comp_mul (-1)
    have e : (γ₂ ∘ fun s : ℝ => s * (-1)) = fun s => γ₂ (-s) := by
      funext s; simp [Function.comp]
    have e' : (-1 : ℝ) • V₂ = -V₂ := by funext y; exact neg_one_smul ℝ (V₂ y)
    rwa [e, e'] at hc
  have h := integralCurve_eq_on_Icc_of_agree (V₁ := -V₁) (V₂ := -V₂) hV₁' hU
    (fun x hx => by simp only [Pi.neg_apply, hV x hx]) hr₁ hr₂ (by simpa using h0) (T := T)
    (fun s hs => hmem (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  intro s hs
  have := h (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa using this

end Poincare4D.NativeCancelDynamicsTools
