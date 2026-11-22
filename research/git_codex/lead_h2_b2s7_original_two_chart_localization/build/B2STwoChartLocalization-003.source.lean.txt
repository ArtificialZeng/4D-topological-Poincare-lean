import B2STwoChartFlow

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

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
private theorem exists_chart_radius_in_open {f : W U → ℝ} {p : W U}
    (d : MorseNormalChart fiveModel f p) {O : Set (W U)} (hO : IsOpen O) (hpO : p ∈ O)
    {bound : ℝ} (hb : 0 < bound) :
    ∃ r : ℝ, 0 < r ∧ r < bound ∧ r ≤ d.r₀ ∧
      d.χ '' {y | morseNorm 5 y ≤ r} ⊆ O := by
  have hc : ContinuousAt d.χ (0 : Fin 5 → ℝ) :=
    d.χ.continuousAt (d.hball d.zero_mem_ball)
  have hpre : d.χ ⁻¹' O ∈ 𝓝 (0 : Fin 5 → ℝ) :=
    hc.preimage_mem_nhds (hO.mem_nhds (by rw [d.hχ0]; exact hpO))
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hpre
  let r := min bound (min d.r₀ ε) / 2
  have hmin : 0 < min bound (min d.r₀ ε) := lt_min hb (lt_min d.hr₀ hε)
  have hr : 0 < r := half_pos hmin
  have hrl : r < min bound (min d.r₀ ε) := half_lt_self hmin
  refine ⟨r, hr, hrl.trans_le (min_le_left _ _),
    (hrl.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact he (mem_ball_of_morseNorm_lt
    (lt_of_le_of_lt hy (hrl.trans_le ((min_le_right _ _).trans (min_le_right _ _)))))

omit [T2Space P] in
private theorem build_localized_crossing
    (X : OneCrossing C) {E : GradientLikeStrip fiveModel S.f C.a C.b {C.p,C.q}}
    (F : RelativeGradientFlow E)
    (hre : ∀ x, ∃ τ : ℝ → ℝ, StrictMono τ ∧ τ 0 = 0 ∧ Surjective τ ∧
      ∀ t, F.flow t x = C.flow.flow (τ t) x) :
    ∃ X' : OneCrossing (localizedPair C E F),
      range X'.gamma = range X.gamma ∧ X'.gamma 0 = X.gamma 0 ∧
      X'.u = X.u ∧ X'.v = X.v := by
  let γ := fun t => F.flow t (X.gamma 0)
  have hz : γ 0 = X.gamma 0 := F.initial _
  obtain ⟨τ, hτ, _, hs, he⟩ := hre (X.gamma 0)
  have hγ (t : ℝ) : γ t = X.gamma (τ t) :=
    (he t).trans (by simpa only [add_zero] using (X.orbit (τ t) 0).symm)
  have hrange : range γ = range X.gamma := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨τ t, (hγ t).symm⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨u, rfl⟩ := hs t
      exact ⟨u, hγ u⟩
  have hl (x y : W U) :
      (Tendsto (fun t => F.flow t x) atTop (𝓝 y) ↔
        Tendsto (fun t => C.flow.flow t x) atTop (𝓝 y)) ∧
      (Tendsto (fun t => F.flow t x) atBot (𝓝 y) ↔
        Tendsto (fun t => C.flow.flow t x) atBot (𝓝 y)) := by
    obtain ⟨s, hm, _, huv, h⟩ := hre x
    exact reparam_flow_limits C.flow F x y hm huv h
  have hlow : Tendsto γ atTop (𝓝 C.p) := by
    apply (hl _ _).1.mpr
    rw [← crossing_gamma_eq_flow X]
    exact X.lower_limit
  have hupp : Tendsto γ atBot (𝓝 C.q) := by
    apply (hl _ _).2.mpr
    rw [← crossing_gamma_eq_flow X]
    exact X.upper_limit
  let X' : OneCrossing (localizedPair C E F) :=
    { gamma := γ
      orbit := fun t a => by simpa only [localizedPair, γ, add_comm] using
        (F.add (X.gamma 0) a t).symm
      lower_limit := hlow
      upper_limit := hupp
      in_tube := hrange ▸ X.in_tube
      unique := fun x h₁ h₂ => by
        obtain ⟨t, ht⟩ := X.unique x ((hl x C.p).1.mp h₁) ((hl x C.q).2.mp h₂)
        obtain ⟨s, hst⟩ := hs t
        exact ⟨s, ht.trans (hst ▸ hγ s).symm⟩
      critical_exact := X.critical_exact
      u := X.u
      v := X.v
      u_smooth := X.u_smooth
      v_smooth := X.v_smooth
      u_zero := X.u_zero.trans hz.symm
      v_zero := X.v_zero.trans hz.symm
      u_level := fun z h => (X.u_level z h).trans (congrArg S.f hz.symm)
      v_level := fun z h => (X.v_level z h).trans (congrArg S.f hz.symm)
      u_limit := fun z h => (hl (X.u z) C.q).2.mpr (X.u_limit z h)
      v_limit := fun z h => (hl (X.v z) C.p).1.mpr (X.v_limit z h)
      u_immersion := X.u_immersion
      v_immersion := X.v_immersion
      transverse := hz ▸ X.transverse }
  exact ⟨X', hrange, hz, rfl, rfl⟩

/-- Localize both original Morse balls and retain the entire original
crossing on the new native flow, including its transverse level witnesses. -/
theorem originalTwoChartLocalization_holds (X : OneCrossing C)
    {O : Set (W U)} (hO : IsOpen O) (hAO : closure (range X.gamma) ⊆ O)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D)
    {bp bq : ℝ} (hbp : 0 < bp) (hbq : 0 < bq) :
    OriginalTwoChartLocalization X O bp bq := by
  let hp : C.p ∈ ({C.p,C.q} : Finset (W U)) := by simp
  let hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
  have hpO : C.p ∈ O := hAO (by rw [crossing_closure_range X]; simp)
  have hqO : C.q ∈ O := hAO (by rw [crossing_closure_range X]; simp)
  obtain ⟨rp, hrp, hrpb, hrp₀, hpball⟩ :=
    exists_chart_radius_in_open (C.strip.chart C.p hp) hO hpO hbp
  obtain ⟨rq, hrq, hrqb, hrq₀, hqball⟩ :=
    exists_chart_radius_in_open (C.strip.chart C.q hq) hO hqO hbq
  let hf := original_height_smooth_five S
  let E := shrink₂ (D := C.strip) hf hp hq C.distinct.symm hrp hrp₀ hrq hrq₀
  have hφ := (shrinkScalar_continuous C.strip C.q hq hrq hrq₀).mul
    (shrinkScalar_continuous C.strip C.p hp hrp hrp₀)
  obtain ⟨m, M, hm, hbounds⟩ := shrink₂_scalar_bounds C.strip C.p hp hq hrp hrp₀ hrq hrq₀
  obtain ⟨F, hre⟩ := exists_original_reparam_flow (E := E) C.flow hφ hm hbounds
    (shrink₂_field_eq_scalar C.strip C.p hp hq C.distinct.symm hf hrp hrp₀ hrq hrq₀)
  obtain ⟨X', hrange, hz, hu, hv⟩ := build_localized_crossing X F hre
  have hradiusp : (E.chart C.p hp).r₀ = rp := shrink₂_r₀_p hf hp hq C.distinct.symm hrp hrp₀ hrq hrq₀
  have hradiusq : (E.chart C.q hq).r₀ = rq := shrink₂_r₀_q hf hp hq C.distinct.symm hrp hrp₀ hrq hrq₀
  have hsweep := exists_stripWidth_sweptRoom X' (by rw [hrange]; exact hclear)
  refine ⟨rp, rq, hrp, hrq, hrp₀, hrq₀, F, X', hrpb, hrqb, hradiusp, hradiusq,
    (fun _ _ => ⟨rfl, rfl⟩), ?_, ?_, ?_, hre, ?_, hrange, hz, hu, hv, hsweep⟩
  · change E.closedSmallBall C.p hp ⊆ O
    simpa only [closedSmallBall, hradiusp, E, shrink₂_chart_χ, shrink₂_r₀_p] using hpball
  · change E.closedSmallBall C.q hq ⊆ O
    simpa only [closedSmallBall, hradiusq, E, shrink₂_chart_χ, shrink₂_r₀_q] using hqball
  · intro x hx₁ hx₂
    exact shrink₂_V_of_notMem_half hf hp hq C.distinct.symm hrp hrp₀ hrq hrq₀ hx₁ hx₂
  · intro x
    obtain ⟨t, ht, ht₀, htS, h⟩ := hre x
    exact reparam_flow_rays C.flow F x ht ht₀ htS h

end Poincare4D.B2S
