import NativeCancelInterpolation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Filter DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology
namespace Poincare4D.NativeCancelTimeCalculus
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open GradientLikeStrip NativeCancelInterpolation
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H}
  [IsManifold I ∞ M] [T2Space M] {f : M → ℝ} {a' b' : ℝ}
structure SourceData (I : ModelWithCorners ℝ (Fin n → ℝ) H)
    (f : M → ℝ) (a' b' : ℝ) where
  hfs : ContMDiff I 𝓘(ℝ,ℝ) ∞ f
  lt : a'<b'
  compact : IsCompact (f ⁻¹' Icc a' b')
  regular : ∀ x, f x=a' ∨ f x=b' → ¬ Morse.IsCriticalPointAt I f x
  η₀ : ℝ
  η₀_pos : 0<η₀
  two_η₀_lt : 2*η₀<b'-a'
structure Transit (c : SourceData I f a' b') where
  cancellationField : (x:M) → TangentSpace I x
  cancellationFlow : Flow ℝ M
  isMIntegralCurve_cancellationFlow : ∀ x, IsMIntegralCurve (fun t=>cancellationFlow t x) cancellationField
  smoothTime : ∀ t, ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x=>f (cancellationFlow t x))
  f_cancellationFlow_le_b' : ∀ {x}, f x≤b' → ∀ {t}, 0≤ t → f (cancellationFlow t x)≤b'
  f_cancellationFlow_neg_ge_a' : ∀ {x}, a'≤f x → ∀ {t}, 0≤ t → a'≤f (cancellationFlow (-t) x)
  lower_bounds : ∀ {x}, f x<a'+c.η₀ → ∀ {t}, 0≤ t →
    f (cancellationFlow t x)≤f x ∧ f x-t≤f (cancellationFlow t x)
  upper_bounds : ∀ {x}, b'-c.η₀<f x → ∀ {t}, 0≤ t →
    f x≤f (cancellationFlow (-t) x) ∧ f (cancellationFlow (-t) x)≤f x+t
  f_cancellationFlow_lower_collar : ∀ {x t}, 0≤ t →
    (∀ s∈Icc 0 t, a'≤f (cancellationFlow s x) ∧ f (cancellationFlow s x)<a'+c.η₀) →
    f (cancellationFlow t x)=f x-t
  f_cancellationFlow_upper_collar : ∀ {x t}, 0≤ t →
    (∀ s∈Icc 0 t, b'-c.η₀<f (cancellationFlow s x) ∧ f (cancellationFlow s x)≤b') →
    f (cancellationFlow t x)=f x-t
  f_cancellationFlow_lt_of_le_a' : ∀ {x t₀ s}, f (cancellationFlow t₀ x)≤a' → t₀<s → f (cancellationFlow s x)<a'
  b'_lt_f_cancellationFlow_of_le : ∀ {x t₀ s}, b'≤f (cancellationFlow t₀ x) → s<t₀ → b'<f (cancellationFlow s x)
  reaches_bottom : ∀ {x}, f x∈Icc a' b' →
    ∃ t, 0≤ t ∧ f (cancellationFlow t x)=a' ∧ ∀ s∈Ico 0 t, a'<f (cancellationFlow s x)
  reaches_top : ∀ {x}, f x∈Icc a' b' →
    ∃ t, 0≤ t ∧ f (cancellationFlow (-t) x)=b' ∧ ∀ s∈Ico 0 t, f (cancellationFlow (-s) x)<b'
variable {c : SourceData I f a' b'} (k : Transit c)
namespace Transit
theorem cancellationFlow_zero (x:M) : k.cancellationFlow 0 x=x := k.cancellationFlow.map_zero_apply x
theorem cancellationFlow_cancellationFlow (t s : ℝ) (x:M) :
    k.cancellationFlow t (k.cancellationFlow s x)=k.cancellationFlow (s+t) x := by
  rw [add_comm]; exact (k.cancellationFlow.map_add t s x).symm
theorem cancellationFlow_cancellationFlow_neg (t : ℝ) (x:M) :
    k.cancellationFlow t (k.cancellationFlow (-t) x)=x := by
  rw [k.cancellationFlow_cancellationFlow,neg_add_cancel,k.cancellationFlow_zero]
theorem cancellationFlow_neg_cancellationFlow (t : ℝ) (x:M) :
    k.cancellationFlow (-t) (k.cancellationFlow t x)=x := by
  rw [k.cancellationFlow_cancellationFlow,add_neg_cancel,k.cancellationFlow_zero]
theorem continuous_cancellationFlow_joint : Continuous (fun z:ℝ×M=>k.cancellationFlow z.1 z.2) := k.cancellationFlow.cont'
theorem continuous_cancellationFlow (t:ℝ) : Continuous (k.cancellationFlow t) := k.cancellationFlow.continuous_toFun t
theorem continuous_cancellationFlow_curve (x:M) : Continuous (fun t=>k.cancellationFlow t x) :=
  k.cancellationFlow.cont'.comp (continuous_id.prodMk continuous_const)
theorem continuous_cancellationFlow_neg_curve (x:M) : Continuous (fun t=>k.cancellationFlow (-t) x) :=
  (k.continuous_cancellationFlow_curve x).comp continuous_neg
open scoped Classical in
def τ₀ (x : M) : ℝ :=
  if h : f x ∈ Icc a' b' then Classical.choose (k.reaches_bottom h) else f x - a'

open scoped Classical in
def τ₁ (x : M) : ℝ :=
  if h : f x ∈ Icc a' b' then Classical.choose (k.reaches_top h) else b' - f x

theorem τ₀_spec {x : M} (hx : f x ∈ Icc a' b') :
    0 ≤ k.τ₀ x ∧ f (k.cancellationFlow (k.τ₀ x) x) = a' ∧ ∀ s ∈ Ico 0 (k.τ₀ x), a' < f (k.cancellationFlow s x) := by
  have := Classical.choose_spec (k.reaches_bottom hx)
  unfold τ₀
  rw [dite_eq_left hx]
  exact this

theorem τ₁_spec {x : M} (hx : f x ∈ Icc a' b') :
    0 ≤ k.τ₁ x ∧ f (k.cancellationFlow (-k.τ₁ x) x) = b' ∧
      ∀ s ∈ Ico 0 (k.τ₁ x), f (k.cancellationFlow (-s) x) < b' := by
  have := Classical.choose_spec (k.reaches_top hx)
  unfold τ₁
  rw [dite_eq_left hx]
  exact this

theorem τ₀_unique {x : M} (hx : f x ∈ Icc a' b') {t : ℝ} (ht : 0 ≤ t) (hf : f (k.cancellationFlow t x) = a')
    (hlt : ∀ s ∈ Ico 0 t, a' < f (k.cancellationFlow s x)) : t = k.τ₀ x := by
  obtain ⟨h0, h1, h2⟩ := k.τ₀_spec hx
  rcases lt_trichotomy t (k.τ₀ x) with h | h | h
  · exact absurd hf (h2 t ⟨ht, h⟩).ne'
  · exact h
  · exact absurd h1 (hlt _ ⟨h0, h⟩).ne'

theorem τ₁_unique {x : M} (hx : f x ∈ Icc a' b') {t : ℝ} (ht : 0 ≤ t)
    (hf : f (k.cancellationFlow (-t) x) = b') (hlt : ∀ s ∈ Ico 0 t, f (k.cancellationFlow (-s) x) < b') : t = k.τ₁ x := by
  obtain ⟨h0, h1, h2⟩ := k.τ₁_spec hx
  rcases lt_trichotomy t (k.τ₁ x) with h | h | h
  · exact absurd hf (h2 t ⟨ht, h⟩).ne
  · exact h
  · exact absurd h1 (hlt _ ⟨h0, h⟩).ne

theorem τ₀_pos {x : M} (hx : f x ∈ Icc a' b') (h : a' < f x) : 0 < k.τ₀ x := by
  obtain ⟨h0, h1, -⟩ := k.τ₀_spec hx
  refine lt_of_le_of_ne h0 fun heq => ?_
  rw [← heq, k.cancellationFlow_zero] at h1
  exact h.ne' h1

theorem τ₁_pos {x : M} (hx : f x ∈ Icc a' b') (h : f x < b') : 0 < k.τ₁ x := by
  obtain ⟨h0, h1, -⟩ := k.τ₁_spec hx
  refine lt_of_le_of_ne h0 fun heq => ?_
  rw [← heq, neg_zero, k.cancellationFlow_zero] at h1
  exact h.ne h1

theorem τ₀_add {x : M} (hx : f x ∈ Icc a' b') {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hlt : ∀ s ∈ Icc 0 t₁, a' < f (k.cancellationFlow s x)) : k.τ₀ x = t₁ + k.τ₀ (k.cancellationFlow t₁ x) := by
  have hy : f (k.cancellationFlow t₁ x) ∈ Icc a' b' :=
    ⟨(hlt t₁ (right_mem_Icc.2 ht₁)).le, k.f_cancellationFlow_le_b' hx.2 ht₁⟩
  obtain ⟨h0, h1, h2⟩ := k.τ₀_spec hy
  symm
  apply k.τ₀_unique hx (by linarith)
  · rw [← k.cancellationFlow_cancellationFlow]; exact h1
  · intro s hs
    rcases le_or_gt s t₁ with h | h
    · exact hlt s ⟨hs.1, h⟩
    · have := h2 (s - t₁) ⟨by linarith, by linarith [hs.2]⟩
      rwa [k.cancellationFlow_cancellationFlow, add_sub_cancel] at this

theorem τ₁_add {x : M} (hx : f x ∈ Icc a' b') {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hlt : ∀ s ∈ Icc 0 t₁, f (k.cancellationFlow (-s) x) < b') :
    k.τ₁ x = t₁ + k.τ₁ (k.cancellationFlow (-t₁) x) := by
  have hy : f (k.cancellationFlow (-t₁) x) ∈ Icc a' b' :=
    ⟨k.f_cancellationFlow_neg_ge_a' hx.1 ht₁, (hlt t₁ (right_mem_Icc.2 ht₁)).le⟩
  obtain ⟨h0, h1, h2⟩ := k.τ₁_spec hy
  symm
  apply k.τ₁_unique hx (by linarith)
  · rw [k.cancellationFlow_cancellationFlow] at h1; rwa [neg_add]
  · intro s hs
    rcases le_or_gt s t₁ with h | h
    · exact hlt s ⟨hs.1, h⟩
    · have := h2 (s - t₁) ⟨by linarith, by linarith [hs.2]⟩
      rwa [k.cancellationFlow_cancellationFlow, show -t₁ + -(s - t₁) = -s by ring] at this

theorem τ₀_collar {x : M} (h1 : a' ≤ f x) (h2 : f x < a' + c.η₀) :
    k.τ₀ x = f x - a' := by
  have hx : f x ∈ Icc a' b' := ⟨h1, by linarith [c.η₀_pos, c.two_η₀_lt]⟩
  have hup : ∀ s, 0≤ s → f (k.cancellationFlow s x)≤f x := fun s hs => (k.lower_bounds h2 hs).1
  have hlow : ∀ s, 0≤ s → f x-s≤f (k.cancellationFlow s x) := fun s hs => (k.lower_bounds h2 hs).2
  symm
  apply k.τ₀_unique hx (by linarith)
  · rw [k.f_cancellationFlow_lower_collar (by linarith) (fun s hs =>
      ⟨by linarith [hlow s hs.1, hs.2], by linarith [hup s hs.1]⟩)]
    ring
  · intro s hs
    linarith [hlow s hs.1, hs.2]

theorem τ₁_collar {x : M} (h1 : b' - c.η₀ < f x) (h2 : f x ≤ b') :
    k.τ₁ x = b' - f x := by
  have hx : f x ∈ Icc a' b' := ⟨by linarith [c.η₀_pos, c.two_η₀_lt], h2⟩
  have hup : ∀ s, 0≤ s → f (k.cancellationFlow (-s) x)≤f x+s := fun s hs => (k.upper_bounds h1 hs).2
  have hlow : ∀ s, 0≤ s → f x≤f (k.cancellationFlow (-s) x) := fun s hs => (k.upper_bounds h1 hs).1
  have hcol : ∀ s ∈ Icc 0 (b' - f x),
      b' - c.η₀ < f (k.cancellationFlow (-s) x) ∧ f (k.cancellationFlow (-s) x) ≤ b' := fun s hs =>
    ⟨by linarith [hlow s hs.1], by linarith [hup s hs.1, hs.2]⟩
  symm
  apply k.τ₁_unique hx (by linarith)
  · have := k.f_cancellationFlow_upper_collar (x := k.cancellationFlow (-(b' - f x)) x) (t := b' - f x) (by linarith)
      (fun u hu => by
        rw [k.cancellationFlow_cancellationFlow, show -(b' - f x) + u = -(b' - f x - u) by ring]
        exact hcol (b' - f x - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    rw [k.cancellationFlow_cancellationFlow_neg] at this
    linarith
  · intro s hs
    linarith [hup s hs.1, hs.2]

theorem f_eq_add_τ₀_of_lt {x : M} (hx : f x ∈ Icc a' b') (h : k.τ₀ x < c.η₀) :
    f x = a' + k.τ₀ x := by
  obtain ⟨h0, h1, h2⟩ := k.τ₀_spec hx
  obtain ⟨t, ht⟩ : ∃ t, k.τ₀ x = t := ⟨_, rfl⟩
  rw [ht] at h0 h1 h2 h ⊢
  have hge : ∀ s ∈ Icc 0 t, a' ≤ f (k.cancellationFlow s x) := fun s hs => by
    rcases hs.2.eq_or_lt with h | h
    · rw [h, h1]
    · exact (h2 s ⟨hs.1, h⟩).le
  have hlt : ∀ s ∈ Icc 0 t, f (k.cancellationFlow s x) < a' + c.η₀ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₀, hs₀, hs₀f⟩ := hcon
    have hBc : IsCompact {s | s ∈ Icc 0 t ∧ a' + c.η₀ ≤ f (k.cancellationFlow s x)} :=
      isCompact_Icc.inter_right
        (isClosed_Ici.preimage (c.hfs.continuous.comp (k.continuous_cancellationFlow_curve x)))
    obtain ⟨s₁, ⟨hs₁I, hs₁f⟩, hmax⟩ := hBc.exists_isGreatest ⟨s₀, hs₀, hs₀f⟩
    have hs₁t : s₁ < t := lt_of_le_of_ne hs₁I.2 fun h => by
      rw [h, h1] at hs₁f; linarith [c.η₀_pos]
    have hcol : ∀ s ∈ Ioc s₁ t, a' ≤ f (k.cancellationFlow s x) ∧ f (k.cancellationFlow s x) < a' + c.η₀ := fun s hs => by
      refine ⟨hge s ⟨by linarith [hs.1, hs₁I.1], hs.2⟩, ?_⟩
      by_contra hc
      have := hmax ⟨⟨by linarith [hs.1, hs₁I.1], hs.2⟩, not_lt.1 hc⟩
      linarith [hs.1]
    have hval : ∀ s ∈ Ioc s₁ t, f (k.cancellationFlow s x) = a' + t - s := fun s hs => by
      have := k.f_cancellationFlow_lower_collar (x := k.cancellationFlow s x) (t := t - s) (by linarith [hs.2]) (fun u hu => by
        rw [k.cancellationFlow_cancellationFlow]; exact hcol (s + u) ⟨by linarith [hu.1, hs.1], by linarith [hu.2]⟩)
      rw [k.cancellationFlow_cancellationFlow, add_sub_cancel, h1] at this
      linarith
    have hcont : Tendsto (fun s => f (k.cancellationFlow s x)) (𝓝[>] s₁) (𝓝 (f (k.cancellationFlow s₁ x))) :=
      ((c.hfs.continuous.comp (k.continuous_cancellationFlow_curve x)).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    have hlin : Tendsto (fun s => f (k.cancellationFlow s x)) (𝓝[>] s₁) (𝓝 (a' + t - s₁)) := by
      have : Tendsto (fun s : ℝ => a' + t - s) (𝓝[>] s₁) (𝓝 (a' + t - s₁)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine this.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hs₁t] with s hs
      exact (hval s ⟨hs.1, hs.2.le⟩).symm
    have heq := tendsto_nhds_unique hcont hlin
    linarith [hs₁I.1]
  rw [k.f_cancellationFlow_lower_collar h0 (fun s hs => ⟨hge s hs, hlt s hs⟩)] at h1
  linarith

theorem f_eq_sub_τ₁_of_lt {x : M} (hx : f x ∈ Icc a' b') (h : k.τ₁ x < c.η₀) :
    f x = b' - k.τ₁ x := by
  obtain ⟨h0, h1, h2⟩ := k.τ₁_spec hx
  obtain ⟨t, ht⟩ : ∃ t, k.τ₁ x = t := ⟨_, rfl⟩
  rw [ht] at h0 h1 h2 h ⊢
  have hle : ∀ s ∈ Icc 0 t, f (k.cancellationFlow (-s) x) ≤ b' := fun s hs => by
    rcases hs.2.eq_or_lt with h | h
    · rw [h, h1]
    · exact (h2 s ⟨hs.1, h⟩).le
  have hgt : ∀ s ∈ Icc 0 t, b' - c.η₀ < f (k.cancellationFlow (-s) x) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₀, hs₀, hs₀f⟩ := hcon
    have hBc : IsCompact {s | s ∈ Icc 0 t ∧ f (k.cancellationFlow (-s) x) ≤ b' - c.η₀} :=
      isCompact_Icc.inter_right
        (isClosed_Iic.preimage (c.hfs.continuous.comp (k.continuous_cancellationFlow_neg_curve x)))
    obtain ⟨s₁, ⟨hs₁I, hs₁f⟩, hmax⟩ := hBc.exists_isGreatest ⟨s₀, hs₀, hs₀f⟩
    have hs₁t : s₁ < t := lt_of_le_of_ne hs₁I.2 fun h => by
      rw [h, h1] at hs₁f; linarith [c.η₀_pos]
    have hcol : ∀ s ∈ Ioc s₁ t, b' - c.η₀ < f (k.cancellationFlow (-s) x) ∧ f (k.cancellationFlow (-s) x) ≤ b' :=
      fun s hs => by
      refine ⟨?_, hle s ⟨by linarith [hs.1, hs₁I.1], hs.2⟩⟩
      by_contra hc
      have := hmax ⟨⟨by linarith [hs.1, hs₁I.1], hs.2⟩, not_lt.1 hc⟩
      linarith [hs.1]
    have hval : ∀ s ∈ Ioc s₁ t, f (k.cancellationFlow (-s) x) = b' - t + s := fun s hs => by
      have := k.f_cancellationFlow_upper_collar (x := k.cancellationFlow (-t) x) (t := t - s) (by linarith [hs.2])
        (fun u hu => by
          rw [k.cancellationFlow_cancellationFlow, show -t + u = -(t - u) by ring]
          exact hcol (t - u) ⟨by linarith [hu.2, hs.1], by linarith [hu.1]⟩)
      rw [k.cancellationFlow_cancellationFlow, show -t + (t - s) = -s by ring, h1] at this
      linarith
    have hcont : Tendsto (fun s => f (k.cancellationFlow (-s) x)) (𝓝[>] s₁) (𝓝 (f (k.cancellationFlow (-s₁) x))) :=
      ((c.hfs.continuous.comp (k.continuous_cancellationFlow_neg_curve x)).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    have hlin : Tendsto (fun s => f (k.cancellationFlow (-s) x)) (𝓝[>] s₁) (𝓝 (b' - t + s₁)) := by
      have : Tendsto (fun s : ℝ => b' - t + s) (𝓝[>] s₁) (𝓝 (b' - t + s₁)) :=
        (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine this.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hs₁t] with s hs
      exact (hval s ⟨hs.1, hs.2.le⟩).symm
    have heq := tendsto_nhds_unique hcont hlin
    linarith [hs₁I.1]
  have := k.f_cancellationFlow_upper_collar (x := k.cancellationFlow (-t) x) (t := t) h0 (fun u hu => by
    rw [k.cancellationFlow_cancellationFlow, show -t + u = -(t - u) by ring]
    exact ⟨hgt (t - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩,
      hle (t - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩)
  rw [k.cancellationFlow_cancellationFlow_neg, h1] at this
  linarith

theorem η₀_le_τ₀_of_le {x : M} (hx : f x ∈ Icc a' b') (h : a' + c.η₀ ≤ f x) :
    c.η₀ ≤ k.τ₀ x := by
  by_contra hc
  have := k.f_eq_add_τ₀_of_lt hx (not_le.1 hc)
  linarith

theorem η₀_le_τ₁_of_le {x : M} (hx : f x ∈ Icc a' b') (h : f x ≤ b' - c.η₀) :
    c.η₀ ≤ k.τ₁ x := by
  by_contra hc
  have := k.f_eq_sub_τ₁_of_lt hx (not_le.1 hc)
  linarith

theorem η₀_le_τ₁_or_τ₀ {x : M} (hx : f x ∈ Icc a' b') :
    c.η₀ ≤ k.τ₁ x ∨ c.η₀ ≤ k.τ₀ x := by
  rcases le_or_gt (f x) (b' - c.η₀) with h | h
  · exact Or.inl (k.η₀_le_τ₁_of_le hx h)
  · exact Or.inr (k.η₀_le_τ₀_of_le hx (by linarith [c.two_η₀_lt]))

theorem exists_shift_τ₀ {x₀ : M} (hx₀ : f x₀ ∈ Ioo a' b') :
    ∃ t₁, 0 ≤ t₁ ∧ ∀ᶠ x in 𝓝 x₀, k.τ₀ x = t₁ + (f (k.cancellationFlow t₁ x) - a') := by
  have hx₀' : f x₀ ∈ Icc a' b' := Ioo_subset_Icc_self hx₀
  obtain ⟨-, h1, h2⟩ := k.τ₀_spec hx₀'
  have hTpos : 0 < k.τ₀ x₀ := k.τ₀_pos hx₀' hx₀.1
  have hev : ∀ᶠ s in 𝓝[<] k.τ₀ x₀, f (k.cancellationFlow s x₀) < a' + c.η₀ := by
    have hc : ContinuousAt (fun s => f (k.cancellationFlow s x₀)) (k.τ₀ x₀) :=
      (c.hfs.continuous.comp (k.continuous_cancellationFlow_curve x₀)).continuousAt
    exact (hc.eventually_lt continuousAt_const (by rw [h1]; linarith [c.η₀_pos])).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t₁, ht₁f, ht₁⟩ := (hev.and (Ioo_mem_nhdsLT hTpos)).exists
  refine ⟨t₁, ht₁.1.le, ?_⟩
  have hU₁ : ∀ᶠ x in 𝓝 x₀, ∀ s ∈ Icc 0 t₁, a' < f (k.cancellationFlow s x) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hcont : Continuous (fun z : M × ℝ => f (k.cancellationFlow z.2 z.1)) :=
      c.hfs.continuous.comp (k.continuous_cancellationFlow_joint.comp (continuous_snd.prodMk continuous_fst))
    exact continuousAt_const.eventually_lt hcont.continuousAt
      (h2 s ⟨hs.1, by linarith [hs.2, ht₁.2]⟩)
  have hU₂ : ∀ᶠ x in 𝓝 x₀, a' < f (k.cancellationFlow t₁ x) ∧ f (k.cancellationFlow t₁ x) < a' + c.η₀ := by
    have hc : ContinuousAt (fun x => f (k.cancellationFlow t₁ x)) x₀ :=
      (c.hfs.continuous.comp (k.continuous_cancellationFlow t₁)).continuousAt
    exact (continuousAt_const.eventually_lt hc (h2 t₁ ⟨ht₁.1.le, ht₁.2⟩)).and
      (hc.eventually_lt continuousAt_const ht₁f)
  have hU₃ : ∀ᶠ x in 𝓝 x₀, f x ∈ Ioo a' b' :=
    c.hfs.continuous.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hx₀)
  filter_upwards [hU₁, hU₂, hU₃] with x h1x h2x h3x
  rw [k.τ₀_add (Ioo_subset_Icc_self h3x) ht₁.1.le h1x, k.τ₀_collar h2x.1.le h2x.2]

theorem exists_shift_τ₁ {x₀ : M} (hx₀ : f x₀ ∈ Ioo a' b') :
    ∃ t₁, 0 ≤ t₁ ∧ ∀ᶠ x in 𝓝 x₀, k.τ₁ x = t₁ + (b' - f (k.cancellationFlow (-t₁) x)) := by
  have hx₀' : f x₀ ∈ Icc a' b' := Ioo_subset_Icc_self hx₀
  obtain ⟨-, h1, h2⟩ := k.τ₁_spec hx₀'
  have hTpos : 0 < k.τ₁ x₀ := k.τ₁_pos hx₀' hx₀.2
  have hev : ∀ᶠ s in 𝓝[<] k.τ₁ x₀, b' - c.η₀ < f (k.cancellationFlow (-s) x₀) := by
    have hc : ContinuousAt (fun s => f (k.cancellationFlow (-s) x₀)) (k.τ₁ x₀) :=
      (c.hfs.continuous.comp (k.continuous_cancellationFlow_neg_curve x₀)).continuousAt
    exact (continuousAt_const.eventually_lt hc (by rw [h1]; linarith [c.η₀_pos])).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t₁, ht₁f, ht₁⟩ := (hev.and (Ioo_mem_nhdsLT hTpos)).exists
  refine ⟨t₁, ht₁.1.le, ?_⟩
  have hU₁ : ∀ᶠ x in 𝓝 x₀, ∀ s ∈ Icc 0 t₁, f (k.cancellationFlow (-s) x) < b' := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hcont : Continuous (fun z : M × ℝ => f (k.cancellationFlow (-z.2) z.1)) :=
      c.hfs.continuous.comp
        (k.continuous_cancellationFlow_joint.comp (continuous_snd.neg.prodMk continuous_fst))
    exact hcont.continuousAt.eventually_lt continuousAt_const
      (h2 s ⟨hs.1, by linarith [hs.2, ht₁.2]⟩)
  have hU₂ : ∀ᶠ x in 𝓝 x₀, b' - c.η₀ < f (k.cancellationFlow (-t₁) x) := by
    have hc : ContinuousAt (fun x => f (k.cancellationFlow (-t₁) x)) x₀ :=
      (c.hfs.continuous.comp (k.continuous_cancellationFlow (-t₁))).continuousAt
    exact continuousAt_const.eventually_lt hc ht₁f
  have hU₃ : ∀ᶠ x in 𝓝 x₀, f x ∈ Ioo a' b' :=
    c.hfs.continuous.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hx₀)
  filter_upwards [hU₁, hU₂, hU₃] with x h1x h2x h3x
  rw [k.τ₁_add (Ioo_subset_Icc_self h3x) ht₁.1.le h1x,
    k.τ₁_collar h2x (h1x t₁ (right_mem_Icc.2 ht₁.1.le)).le]

theorem contMDiffAt_τ₀ {x₀ : M} (hx₀ : f x₀ ∈ Ioo a' b') :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (k.τ₀) x₀ := by
  obtain ⟨t₁, -, hev⟩ := k.exists_shift_τ₀ hx₀
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => t₁ + (f (k.cancellationFlow t₁ x) - a')) x₀ :=
    contMDiffAt_const.add
      (((k.smoothTime t₁).contMDiffAt).sub contMDiffAt_const)
  exact hs.congr_of_eventuallyEq hev

theorem contMDiffAt_τ₁ {x₀ : M} (hx₀ : f x₀ ∈ Ioo a' b') :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (k.τ₁) x₀ := by
  obtain ⟨t₁, -, hev⟩ := k.exists_shift_τ₁ hx₀
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => t₁ + (b' - f (k.cancellationFlow (-t₁) x))) x₀ :=
    contMDiffAt_const.add
      (contMDiffAt_const.sub ((k.smoothTime (-t₁)).contMDiffAt))
  exact hs.congr_of_eventuallyEq hev

theorem contMDiffOn_τ₀ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (k.τ₀) (f ⁻¹' Ioo a' b') :=
  fun _ hx => (k.contMDiffAt_τ₀ hx).contMDiffWithinAt

theorem contMDiffOn_τ₁ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (k.τ₁) (f ⁻¹' Ioo a' b') :=
  fun _ hx => (k.contMDiffAt_τ₁ hx).contMDiffWithinAt

theorem eventually_τ_cancellationFlow {x : M} (hx : f x ∈ Ioo a' b') :
    ∀ᶠ r in 𝓝 (0 : ℝ), f (k.cancellationFlow r x) ∈ Ioo a' b' ∧ k.τ₀ (k.cancellationFlow r x) = k.τ₀ x - r ∧
      k.τ₁ (k.cancellationFlow r x) = k.τ₁ x + r := by
  have hx' : f x ∈ Icc a' b' := Ioo_subset_Icc_self hx
  obtain ⟨-, -, h2⟩ := k.τ₀_spec hx'
  obtain ⟨-, -, h2'⟩ := k.τ₁_spec hx'
  have hτ₀ : 0 < k.τ₀ x := k.τ₀_pos hx' hx.1
  have hτ₁ : 0 < k.τ₁ x := k.τ₁_pos hx' hx.2
  have hfwd : ∀ u, 0 ≤ u → f (k.cancellationFlow u x) < b' := fun u hu => by
    rcases hu.eq_or_lt with h | h
    · rw [← h, k.cancellationFlow_zero]; exact hx.2
    · by_contra hc
      have := k.b'_lt_f_cancellationFlow_of_le (not_lt.1 hc) h
      rw [k.cancellationFlow_zero] at this
      linarith [hx.2]
  have hbwd : ∀ u, 0 ≤ u → a' < f (k.cancellationFlow (-u) x) := fun u hu => by
    rcases hu.eq_or_lt with h | h
    · rw [← h, neg_zero, k.cancellationFlow_zero]; exact hx.1
    · by_contra hc
      have := k.f_cancellationFlow_lt_of_le_a' (not_lt.1 hc) (by linarith : -u < 0)
      rw [k.cancellationFlow_zero] at this
      linarith [hx.1]
  filter_upwards [Ioo_mem_nhds (by linarith : -k.τ₁ x < 0) hτ₀] with r hr
  rcases le_or_gt 0 r with hr0 | hr0
  · have hfr : f (k.cancellationFlow r x) ∈ Ioo a' b' := ⟨h2 r ⟨hr0, hr.2⟩, hfwd r hr0⟩
    refine ⟨hfr, ?_, ?_⟩
    · have := k.τ₀_add hx' hr0 (fun s hs => h2 s ⟨hs.1, by linarith [hs.2, hr.2]⟩)
      linarith
    · have := k.τ₁_add (Ioo_subset_Icc_self hfr) hr0 (fun s hs => by
        rw [k.cancellationFlow_cancellationFlow]; exact hfwd (r + -s) (by linarith [hs.2]))
      rw [k.cancellationFlow_neg_cancellationFlow] at this
      linarith
  · obtain ⟨v, hv, rfl⟩ : ∃ v, 0 < v ∧ r = -v := ⟨-r, by linarith, by ring⟩
    have hfr : f (k.cancellationFlow (-v) x) ∈ Ioo a' b' := ⟨hbwd v hv.le, h2' v ⟨hv.le, by linarith [hr.1]⟩⟩
    refine ⟨hfr, ?_, ?_⟩
    · have := k.τ₀_add (Ioo_subset_Icc_self hfr) hv.le (fun s hs => by
        rw [k.cancellationFlow_cancellationFlow, show -v + s = -(v - s) by ring]; exact hbwd (v - s) (by linarith [hs.2]))
      rw [k.cancellationFlow_cancellationFlow_neg] at this
      linarith
    · have := k.τ₁_add hx' hv.le (fun s hs => h2' s ⟨hs.1, by linarith [hs.2, hr.1]⟩)
      linarith

open scoped Classical in
def g (x : M) : ℝ :=
  if f x ∈ Ioo a' b' then
    a' + Interp.interpolation (b' - a') c.η₀ (k.τ₁ x) (k.τ₀ x)
  else f x

theorem g_of_mem {x : M} (hx : f x ∈ Ioo a' b') :
    k.g x = a' + Interp.interpolation (b' - a') c.η₀ (k.τ₁ x) (k.τ₀ x) := by
  unfold g; rw [ite_eq_left hx]

theorem g_of_notMem {x : M} (hx : f x ∉ Ioo a' b') : k.g x = f x := by
  unfold g; rw [ite_eq_right hx]

theorem g_eq_f_of_le {x : M} (hx : f x ≤ a' + c.η₀ / 2) : k.g x = f x := by
  by_cases h : f x ∈ Ioo a' b'
  · rw [k.g_of_mem h, k.τ₀_collar h.1.le (by linarith [c.η₀_pos]),
      Interp.interpolation_of_le_half c.η₀_pos (by linarith)]
    ring
  · exact k.g_of_notMem h

theorem g_eq_f_of_ge {x : M} (hx : b' - c.η₀ / 2 ≤ f x) : k.g x = f x := by
  by_cases h : f x ∈ Ioo a' b'
  · have hτ₀ : c.η₀ ≤ k.τ₀ x :=
      k.η₀_le_τ₀_of_le (Ioo_subset_Icc_self h) (by linarith [c.two_η₀_lt, c.η₀_pos])
    rw [k.g_of_mem h, k.τ₁_collar (by linarith [c.η₀_pos]) h.2.le,
      Interp.interpolation_of_le_half_left c.η₀_pos (by linarith) hτ₀]
    ring
  · exact k.g_of_notMem h

theorem g_mem_Ioo {x : M} (hx : f x ∈ Ioo a' b') : k.g x ∈ Ioo a' b' := by
  have hx' := Ioo_subset_Icc_self hx
  rw [k.g_of_mem hx]
  have h1 := Interp.interpolation_pos c.η₀_pos c.two_η₀_lt (k.τ₁_pos hx' hx.2)
    (k.τ₀_pos hx' hx.1)
  have h2 := Interp.interpolation_lt c.η₀_pos c.two_η₀_lt (k.τ₁_pos hx' hx.2)
    (k.τ₀_pos hx' hx.1)
  constructor <;> linarith

theorem modifiedWithin_g : ModifiedWithin f a' b' (k.g) :=
  ⟨fun _ hx => k.g_of_notMem hx, fun _ hx => k.g_mem_Ioo hx⟩

theorem contMDiff_g : ContMDiff I 𝓘(ℝ, ℝ) ∞ (k.g) := by
  intro x
  rcases lt_trichotomy (f x) a' with hlt | heq | hgt
  · have hev : k.g =ᶠ[𝓝 x] f := by
      filter_upwards [c.hfs.continuous.continuousAt.eventually_lt continuousAt_const
        (show f x < a' + c.η₀ / 2 by linarith [c.η₀_pos])] with y hy
      exact k.g_eq_f_of_le hy.le
    exact (c.hfs x).congr_of_eventuallyEq hev
  · have hev : k.g =ᶠ[𝓝 x] f := by
      filter_upwards [c.hfs.continuous.continuousAt.eventually_lt continuousAt_const
        (show f x < a' + c.η₀ / 2 by linarith [c.η₀_pos])] with y hy
      exact k.g_eq_f_of_le hy.le
    exact (c.hfs x).congr_of_eventuallyEq hev
  rcases lt_trichotomy (f x) b' with hlt' | heq' | hgt'
  · have hx : f x ∈ Ioo a' b' := ⟨hgt, hlt'⟩
    have hx' := Ioo_subset_Icc_self hx
    have hev : k.g =ᶠ[𝓝 x]
        fun y => a' + Interp.interpolation (b' - a') c.η₀ (k.τ₁ y) (k.τ₀ y) := by
      filter_upwards [c.hfs.continuous.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hx)]
        with y hy
      exact k.g_of_mem hy
    have hne : k.τ₁ x + k.τ₀ x ≠ 0 := by
      have := k.τ₁_pos hx' hx.2
      have := k.τ₀_pos hx' hx.1
      linarith
    have hpair : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ (fun y => (k.τ₁ y, k.τ₀ y)) x :=
      (k.contMDiffAt_τ₁ hx).prodMk_space (k.contMDiffAt_τ₀ hx)
    have hS := ContDiffAt.comp_contMDiffAt (I := I) (f := fun y => (k.τ₁ y, k.τ₀ y))
      (x := x) (Interp.contDiffAt_interpolation_pair (b' - a') c.η₀
        (p := (k.τ₁ x, k.τ₀ x)) hne) hpair
    have hS' : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y => a' + Interp.interpolation (b' - a') c.η₀ (k.τ₁ y) (k.τ₀ y)) x :=
      contMDiffAt_const.add hS
    exact hS'.congr_of_eventuallyEq hev
  · have hev : k.g =ᶠ[𝓝 x] f := by
      filter_upwards [continuousAt_const.eventually_lt c.hfs.continuous.continuousAt
        (show b' - c.η₀ / 2 < f x by linarith [c.η₀_pos])] with y hy
      exact k.g_eq_f_of_ge hy.le
    exact (c.hfs x).congr_of_eventuallyEq hev
  · have hev : k.g =ᶠ[𝓝 x] f := by
      filter_upwards [continuousAt_const.eventually_lt c.hfs.continuous.continuousAt
        (show b' - c.η₀ / 2 < f x by linarith [c.η₀_pos])] with y hy
      exact k.g_eq_f_of_ge hy.le
    exact (c.hfs x).congr_of_eventuallyEq hev

theorem hasDerivAt_g_cancellationFlow {x : M} (hx : f x ∈ Ioo a' b') :
    HasDerivAt (fun r => k.g (k.cancellationFlow r x))
      (Interp.interpolationLineDeriv (b' - a') c.η₀ (k.τ₁ x) (k.τ₀ x)) 0 := by
  have h := (Interp.hasDerivAt_interpolation_line (b' - a') c.η₀ (k.τ₁ x) (k.τ₀ x)).const_add a'
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [k.eventually_τ_cancellationFlow hx] with r hr
  rw [k.g_of_mem hr.1, hr.2.1, hr.2.2]

theorem interpolationLineDeriv_g_neg {x : M} (hx : f x ∈ Ioo a' b') :
    Interp.interpolationLineDeriv (b' - a') c.η₀ (k.τ₁ x) (k.τ₀ x) < 0 :=
  Interp.interpolationLineDeriv_neg c.η₀_pos c.two_η₀_lt (k.τ₁_pos (Ioo_subset_Icc_self hx) hx.2)
    (k.τ₀_pos (Ioo_subset_Icc_self hx) hx.1) (k.η₀_le_τ₁_or_τ₀ (Ioo_subset_Icc_self hx))

theorem not_isCriticalPointAt_g {x : M} (hx : k.g x ∈ Ioo a' b') : ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I (k.g) x := by
  have hfx : f x ∈ Ioo a' b' := by
    by_contra h
    rw [k.g_of_notMem h] at hx
    exact h hx
  intro hcrit
  have h1 := hasDerivAt_df_comp_integralCurve (k.g) (k.contMDiff_g) k.cancellationField
    (k.isMIntegralCurve_cancellationFlow x) 0
  have h2 := k.hasDerivAt_g_cancellationFlow hfx
  have hD := k.interpolationLineDeriv_g_neg hfx
  unfold DifferentialGeometry.Topology.Morse.IsCriticalPointAt at hcrit
  have h1' : HasDerivAt (fun r => k.g (k.cancellationFlow r x))
      ((mfderiv I 𝓘(ℝ, ℝ) (k.g) (k.cancellationFlow 0 x)) (k.cancellationField (k.cancellationFlow 0 x))) 0 := h1
  rw [k.cancellationFlow_zero, hcrit] at h1'
  have := h1'.unique h2
  rw [zero_apply] at this
  exact hD.ne this.symm

theorem morseStrip_g : MorseStrip I (k.g) a' b' := by
  refine ⟨k.contMDiff_g, c.lt, ?_, ?_, ?_⟩
  · rw [(k.modifiedWithin_g).preimage_Icc]; exact c.compact
  · intro x hx
    have hnot : f x ∉ Ioo a' b' := fun h => by
      have := k.g_mem_Ioo h
      rcases hx with hx | hx <;> rw [hx] at this <;> simp at this
    have hfx : f x = a' ∨ f x = b' := by rwa [k.g_of_notMem hnot] at hx
    have hev : k.g =ᶠ[𝓝 x] f := by
      rcases hfx with hfx | hfx
      · filter_upwards [c.hfs.continuous.continuousAt.eventually_lt continuousAt_const
          (show f x < a' + c.η₀ / 2 by linarith [c.η₀_pos])] with y hy
        exact k.g_eq_f_of_le hy.le
      · filter_upwards [continuousAt_const.eventually_lt c.hfs.continuous.continuousAt
          (show b' - c.η₀ / 2 < f x by linarith [c.η₀_pos])] with y hy
        exact k.g_eq_f_of_ge hy.le
    rw [MonotoneShift.isCriticalPointAt_congr_nhds hev]
    exact c.regular x hfx
  · intro x hx hc
    exact absurd hc (k.not_isCriticalPointAt_g hx)

include k in
theorem exists_modification :
    ∃ g : M → ℝ, ModifiedWithin f a' b' g ∧ MorseStrip I g a' b' ∧
      ∀ x, g x ∈ Ioo a' b' → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I g x :=
  ⟨k.g, k.modifiedWithin_g, k.morseStrip_g, fun _ hx => k.not_isCriticalPointAt_g hx⟩

end Transit
end Poincare4D.NativeCancelTimeCalculus
