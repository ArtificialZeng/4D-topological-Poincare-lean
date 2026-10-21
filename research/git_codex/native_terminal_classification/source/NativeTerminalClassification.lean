import NativeTerminalRadii
import NativeBasinCaptured
import NativeThickFlowRegions

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

namespace RelativeGradientFlow
variable {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)

omit [T2Space P] in
private theorem eventually_f_flow_lt_at_unit
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {x : CappedCylinder (U:Set P)} (hx : dfV fiveModel g D.V x = -1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), g (F.flow t x) < g x := by
  have hd : HasDerivAt (fun s => g (F.flow s x)) (-1) 0 := by
    have := F.hasDerivAt_f_flow hg x 0
    rwa [F.flow_zero,hx] at this
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have h1 : ∀ᶠ t in 𝓝[≠] (0:ℝ), slope (fun s => g (F.flow s x)) 0 t < 0 :=
    (tendsto_order.mp hd).2 0 (by norm_num)
  have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), slope (fun s => g (F.flow s x)) 0 t < 0 :=
    h1.filter_mono (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne')
  filter_upwards [h2,self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0:ℝ) < t := ht0
  rw [slope_def_field,sub_zero,F.flow_zero] at ht
  have := (div_lt_iff₀ ht0').mp ht
  linarith

/-- Actual terminal classification for the SAME original end-preserving
flow. Every closed-strip point descends below the original lower level or
enters an actual original stable slice. Chartwise thresholds are produced
internally from D.hrm; there is no uniform-epsilon or terminal certificate
input, and the original D/F are never changed. -/
theorem terminal_classification (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {x : CappedCylinder (U:Set P)} (hx : g x ∈ Icc a b) :
    x ∈ F.bottom ∨ ∃ p hp, x ∈ F.nativeCaptured p hp := by
  classical
  let ε := terminalEpsilon D
  have hε : ∀ p (_hp : p ∈ crit), 0 < ε p := fun p hp => (terminal_epsilon_bounds D p hp).1
  have hεr : ∀ p hp, (D.chart p hp).r₀ ^ 2 < 2 * ε p ∧
      8 * ε p < D.rm p hp ^ 2 := fun p hp => (terminal_epsilon_bounds D p hp).2
  have hab : a ≤ b := hx.1.trans hx.2
  have hMB (p : CappedCylinder (U:Set P)) (hp : p ∈ crit) :
      (D.chart p hp).χ '' {y | morseNorm 5 y < D.rm p hp} ⊆ g ⁻¹' Ioo a b :=
    (D.modelBall_subset_image_ball p hp).trans (D.inStrip p hp)
  have key : ∀ N : ℕ, ∀ y : CappedCylinder (U:Set P), g y ∈ Ioo a b →
      (crit.filter (fun r => g r - ε r < g y)).card = N →
      y ∈ F.bottom ∨ ∃ p hp, y ∈ F.nativeCaptured p hp := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro y hy hN
    have hradius : ∀ p (hp : p ∈ crit), (D.chart p hp).r₀ < Real.sqrt (2 * ε p) :=
      fun p hp => (Real.lt_sqrt (D.chart p hp).hr₀.le).mpr (hεr p hp).1
    rcases F.mem_regularFlowDomain_or_exists_throughBall (c:=a)
        (fun p _ => Real.sqrt (2*ε p)) hradius hy with hΩ | ⟨r,hr,hthr⟩
    · left
      have hvalue := F.f_flow_eq_sub_of_mem_regularFlowDomain hg (left_mem_Icc.mpr hab)
        hΩ _ right_mem_uIcc
      have hb : F.flow (g y-a) y ∈ F.bottom := F.mem_bottom_of_le hg hab (by
        rw [hvalue]; linarith)
      exact (F.flow_mem_bottom_iff hg _).mp hb
    · obtain ⟨_,s,hs,hmem⟩ := hthr
      rw [uIcc_of_le (by linarith [hy.1])] at hs
      obtain ⟨z,hz,hzy⟩ := hmem
      let d := D.chart r hr
      have hε0 : 0 < ε r := hε r hr
      have hz' : morseNorm 5 z < Real.sqrt (2*ε r) := hz
      have hzsq : morseNorm 5 z ^ 2 < 2*ε r :=
        (Real.lt_sqrt (ModelField.morseNorm_nonneg z)).mp hz'
      have hsq := morseNorm_sq_eq_negPart_add_posPart d.hk z
      have hrm0 := D.rm_pos r hr
      have hrm8 := (hεr r hr).2
      have hzrm : morseNorm 5 z < D.rm r hr := by
        apply lt_of_pow_lt_pow_left₀ 2 hrm0.le
        linarith
      have hzR : morseNorm 5 z ≤ d.R := hzrm.le.trans (D.hrm r hr).2
      by_cases hn : negPart d.hk z = 0
      · right
        refine ⟨r,hr,?_⟩
        change ∃ T : ℝ, F.flow T y ∈ d.χ ''
          {w | morseNorm 5 w < D.rm r hr ∧ negPart d.hk w = 0}
        exact ⟨s,z,⟨hzrm,hn⟩,hzy⟩
      · have hball : 2*ε r + 2*‖posPart d.hk z‖ ^ 2 < D.rm r hr ^ 2 := by
          nlinarith [sq_nonneg ‖negPart d.hk z‖]
        have hnf : g r - ε r < morseNormalForm d.hk (g r) z := by
          rw [morseNormalForm_split]
          nlinarith [sq_nonneg ‖posPart d.hk z‖]
        obtain ⟨t,ht,hft,hstay,_⟩ := F.exists_exit_desc hg hr (hε r hr) hball hn hnf.le
        rw [hzy] at hft hstay
        have hys : g (F.flow s y) = morseNormalForm d.hk (g r) z := by
          rw [← hzy]
          exact d.hnorm z hzR
        have hthreshold : g r - ε r < g y :=
          hnf.trans_le (hys ▸ F.f_flow_le hg y hs.1)
        have hst : 0 ≤ s+t := add_nonneg hs.1 ht
        have hflow : F.flow t (F.flow s y) = F.flow (s+t) y := F.add y s t
        rw [hflow] at hft
        have hy' : g (F.flow (s+t) y) ∈ Ioo a b := by
          have hlast := hstay t (right_mem_Icc.mpr ht)
          rw [hflow] at hlast
          refine hMB r hr (image_mono (fun w hw => ?_) hlast)
          exact lt_of_pow_lt_pow_left₀ 2 hrm0.le (lt_of_le_of_lt hw hball)
        have hsub : crit.filter (fun q => g q - ε q < g (F.flow (s+t) y)) ⊆
            crit.filter (fun q => g q - ε q < g y) := by
          intro q
          simp only [Finset.mem_filter]
          rintro ⟨hq,hqvalue⟩
          exact ⟨hq,hqvalue.trans_le (F.f_flow_le hg y hst)⟩
        have hstrict : crit.filter (fun q => g q - ε q < g (F.flow (s+t) y)) ⊂
            crit.filter (fun q => g q - ε q < g y) := by
          rw [Finset.ssubset_iff_of_subset hsub]
          refine ⟨r,?_,?_⟩
          · simp only [Finset.mem_filter]
            exact ⟨hr,hthreshold⟩
          · simp only [Finset.mem_filter,not_and,not_lt]
            intro _
            rw [hft]
        have hcard := Finset.card_lt_card hstrict
        rw [hN] at hcard
        rcases ih _ hcard _ hy' rfl with hb | ⟨p,hp,hc⟩
        · exact Or.inl ((F.flow_mem_bottom_iff hg _).mp hb)
        · exact Or.inr ⟨p,hp,(F.flow_mem_nativeCaptured_iff y (s+t)).mp hc⟩
  rcases hx.1.lt_or_eq with hlo | heq
  · rcases hx.2.lt_or_eq with hhi | heq'
    · exact key _ x ⟨hlo,hhi⟩ rfl
    · have hunit : dfV fiveModel g D.V x = -1 :=
        D.unit x hx fun p hp hmem =>
          (D.inStrip p hp (D.smallBall_subset_image_ball p hp hmem)).2.ne heq'
      obtain ⟨t,ht,ht0⟩ := ((F.eventually_f_flow_lt_at_unit hg hunit).and
        (Ioo_mem_nhdsGT (sub_pos.mpr hlo))).exists
      have hx' : g (F.flow t x) ∈ Ioo a b :=
        ⟨by linarith [F.sub_le_f_flow hg x ht0.1.le,ht0.2],ht.trans_eq heq'⟩
      rcases key _ _ hx' rfl with hb | ⟨p,hp,hc⟩
      · exact Or.inl ((F.flow_mem_bottom_iff hg _).mp hb)
      · exact Or.inr ⟨p,hp,(F.flow_mem_nativeCaptured_iff x t).mp hc⟩
  · exact Or.inl (F.mem_bottom_of_le hg hab heq.ge)

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
