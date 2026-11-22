import H2FBirthLocalityR3

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Metric Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.H2F
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap B2S

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P] {U : Opens P}
  {Z : RelTriad U} {D : BoundaryData Z}

private theorem regular_of_empty (S : MorseState D) (hEmpty : Crit S = ∅)
    {x : W U} (hx : x ∈ Z.carrier) : ¬ IsCriticalPointAt nativeModel S.f x := by
  intro hc
  have h : x ∈ Crit S := ⟨hx,hc⟩
  rw [hEmpty] at h
  exact h

private theorem height_fixed_at_old_critical {S : MorseState D}
    {e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞} {a h₀ b : ℝ}
    (B : NativeBirthHeight S e a h₀ b) {x : W U} (hx : x ∈ Crit S) : B.f x = S.f x := by
  apply EventuallyEq.eq_of_nhds
  apply B.germ_off
  intro hmem
  exact (disjoint_left.mp B.ball_regular) (image_mono B.localBirth.inside hmem) hx

/-- Insert a second, narrower birth between the two values of the first.
The reference points are distinct and share one regular level. The first
chart avoids the second point and the second chart avoids the first
closed critical chart regions. The resulting state is ordered by index. -/
theorem ordered_two_births_R3 (S : MorseState D) (hEmpty : Crit S = ∅)
    (x y : W U) (hne : x ≠ y) (hlevel : S.f x = S.f y)
    (ix : nativeModel.IsInteriorPoint x) (iy : nativeModel.IsInteriorPoint y)
    (wx : x ∈ interior Z.carrier \ closure D.N) (wy : y ∈ interior Z.carrier \ closure D.N)
    {a b : ℝ} (ha : 0 ≤ a) (hab : S.f x ∈ Ioo a b) (hb : b ≤ 1) :
    ∃ (T : MorseState D) (p r s q : Crit T),
      Crit T = {p.val,r.val,s.val,q.val} ∧
      Index T p = 2 ∧ Index T r = 2 ∧ Index T s = 3 ∧ Index T q = 3 ∧
      T.f p < T.f r ∧ T.f r < T.f s ∧ T.f s < T.f q ∧
      Allowed T {2,3} ∧ Ordered T ∧ a < T.f p ∧ T.f q < b := by
  have reg := regular_of_empty S hEmpty (interior_subset wx.1)
  obtain ⟨e,he,hcenter,hle⟩ := exists_native_regular_height_chart S x ix reg
  let G : Set (W U) := {y}ᶜ
  have hG : IsOpen G := isClosed_singleton.isOpen_compl
  let η := (e.toOpenPartialHomeomorph.symm.restrOpen G hG).symm
  let e₁ : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞ := {
    toPartialEquiv := η.toPartialEquiv
    open_source := η.open_source
    open_target := η.open_target
    contMDiffOn_toFun := e.contMDiffOn.mono (fun _ hx => hx.1)
    contMDiffOn_invFun := e.symm.contMDiffOn.mono (fun _ hx => hx.1) }
  have e₁zero : (0 : E5) ∈ e₁.source :=
    ⟨he,show e 0 ≠ y from hcenter.trans_ne hne⟩
  have e₁target : e₁.target ⊆ G := fun _ hx => hx.2
  have e₁center : e₁ 0 = x := hcenter
  obtain ⟨B₁⟩ := exists_native_birth_height S e₁ e₁zero (e₁center.symm ▸ wx)
    (e₁center.symm ▸ reg) ha hab.1 hab.2 hb (fun t ht => hle t ht.1)
  obtain ⟨T₁,hf₁,hregions⟩ := native_birth_chart_regions_R3 hEmpty B₁
  have hoff_y : y ∉ e₁ '' ball (0 : E5) B₁.δ := by
    rintro ⟨t,ht,hyt⟩
    exact (e₁target (e₁.map_source (B₁.ball_source ht))) hyt
  have hyf : T₁.f y = S.f x := by
    rw [hf₁,(B₁.germ_off y (fun hh => hoff_y (image_mono B₁.localBirth.inside hh))).eq_of_nhds]
    exact hlevel.symm
  let p₀ := e₁ (axis B₁.localBirth.r)
  let q₀ := e₁ (axis (-B₁.localBirth.r))
  have hcrit₁ : Crit T₁ = {p₀,q₀} := by
    change {z | z ∈ Z.carrier ∧ IsCriticalPointAt nativeModel T₁.f z} = _
    rw [hf₁,B₁.critical_exact,hEmpty,empty_union]
  have p₀crit : p₀ ∈ Crit T₁ := by rw [hcrit₁]; simp
  have q₀crit : q₀ ∈ Crit T₁ := by rw [hcrit₁]; simp
  have rp : 0 < B₁.localBirth.r ^ 3 := pow_pos B₁.localBirth.positive _
  have hp₀ : T₁.f p₀ = S.f x - 2 * B₁.localBirth.r ^ 3 := hf₁.symm ▸ B₁.low_value
  have hq₀ : T₁.f q₀ = S.f x + 2 * B₁.localBirth.r ^ 3 := hf₁.symm ▸ B₁.high_value
  have reg_y : ¬ IsCriticalPointAt nativeModel T₁.f y := by
    intro hc
    have hycrit : y ∈ Crit T₁ := ⟨interior_subset wy.1,hc⟩
    rw [hcrit₁,mem_insert_iff,mem_singleton_iff] at hycrit
    rcases hycrit with he' | he'
    · rw [he',hp₀] at hyf
      linarith
    · rw [he',hq₀] at hyf
      linarith
  have hlow : 0 ≤ T₁.f p₀ := (T₁.range _ p₀crit.1).1
  have hhigh : T₁.f q₀ ≤ 1 := (T₁.range _ q₀crit.1).2
  obtain ⟨e₂,_,B₂,_,T,hf₂,_,_⟩ := exists_native_birth_state_at_clear_point T₁ y iy wy reg_y
    (fun hc => hoff_y (hregions hc)) hlow (by rw [hyf,hp₀,hq₀]; constructor <;> linarith) hhigh
  let r₀ := e₂ (axis B₂.localBirth.r)
  let s₀ := e₂ (axis (-B₂.localBirth.r))
  have hcrit : Crit T = {p₀,r₀,s₀,q₀} := by
    change {z | z ∈ Z.carrier ∧ IsCriticalPointAt nativeModel T.f z} = _
    rw [hf₂,B₂.critical_exact,hcrit₁]
    ext z
    simp only [mem_union,mem_insert_iff,mem_singleton_iff]
    tauto
  have pcrit : p₀ ∈ Crit T := by rw [hcrit]; simp
  have rcrit : r₀ ∈ Crit T := by rw [hcrit]; simp
  have scrit : s₀ ∈ Crit T := by rw [hcrit]; simp
  have qcrit : q₀ ∈ Crit T := by rw [hcrit]; simp
  have hip : Index T p₀ = 2 := by
    change morseIndex nativeModel T.f p₀ = 2
    rw [hf₂,B₂.old_index p₀ p₀crit]
    change morseIndex nativeModel T₁.f p₀ = 2
    rw [hf₁]
    exact B₁.low_index
  have hiq : Index T q₀ = 3 := by
    change morseIndex nativeModel T.f q₀ = 3
    rw [hf₂,B₂.old_index q₀ q₀crit]
    change morseIndex nativeModel T₁.f q₀ = 3
    rw [hf₁]
    exact B₁.high_index
  have hir : Index T r₀ = 2 := by
    change morseIndex nativeModel T.f r₀ = 2
    rw [hf₂]
    exact B₂.low_index
  have his : Index T s₀ = 3 := by
    change morseIndex nativeModel T.f s₀ = 3
    rw [hf₂]
    exact B₂.high_index
  have hpr : T.f p₀ < T.f r₀ := by
    rw [hf₂,height_fixed_at_old_critical B₂ p₀crit]
    obtain ⟨v,hv,he'⟩ := B₂.low_in_support
    change e₂ v = r₀ at he'
    rw [← he']
    exact (B₂.new_band v (B₂.localBirth.inside hv)).1
  have hsq : T.f s₀ < T.f q₀ := by
    rw [hf₂,height_fixed_at_old_critical B₂ q₀crit]
    obtain ⟨v,hv,he'⟩ := B₂.high_in_support
    change e₂ v = s₀ at he'
    rw [← he']
    exact (B₂.new_band v (B₂.localBirth.inside hv)).2
  have hrs : T.f r₀ < T.f s₀ := by
    change T.f (e₂ (axis B₂.localBirth.r)) < T.f (e₂ (axis (-B₂.localBirth.r)))
    rw [hf₂,B₂.low_value,B₂.high_value]
    linarith [pow_pos B₂.localBirth.positive 3]
  have hp_band : a < T.f p₀ := by
    rw [hf₂,height_fixed_at_old_critical B₂ p₀crit,hf₁]
    obtain ⟨v,hv,he'⟩ := B₁.low_in_support
    change e₁ v = p₀ at he'
    rw [← he']
    exact (B₁.new_band v (B₁.localBirth.inside hv)).1
  have hq_band : T.f q₀ < b := by
    rw [hf₂,height_fixed_at_old_critical B₂ q₀crit,hf₁]
    obtain ⟨v,hv,he'⟩ := B₁.high_in_support
    change e₁ v = q₀ at he'
    rw [← he']
    exact (B₁.new_band v (B₁.localBirth.inside hv)).2
  refine ⟨T,⟨p₀,pcrit⟩,⟨r₀,rcrit⟩,⟨s₀,scrit⟩,⟨q₀,qcrit⟩,hcrit,
    hip,hir,his,hiq,hpr,hrs,hsq,?_,?_,hp_band,hq_band⟩
  · intro z hz
    rw [hcrit,mem_insert_iff,mem_insert_iff,mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [hip,hir,his,hiq]
  · intro u hu v hv huv
    rw [hcrit,mem_insert_iff,mem_insert_iff,mem_insert_iff,mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl <;>
      simp only [hip,hir,his,hiq] at huv <;>
      first | exact hpr.trans hrs | exact hpr.trans (hrs.trans hsq) | exact hrs |
        exact hrs.trans hsq | omega

end Poincare4D.H2F
