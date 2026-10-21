import NativeIndexZeroBasinTube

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

/-- The actual native bottom class of the bridge: real nonnegative-time
descent strictly below the original lower height a. -/
def bottom : Set (CappedCylinder (U:Set P)) :=
  {x | ∃ t, 0 ≤ t ∧ g (F.flow t x) < a}

omit [T2Space P] in
theorem isOpen_bottom (hg : Continuous g) : IsOpen F.bottom := by
  have heq : F.bottom = ⋃ t ∈ Ici (0:ℝ), F.flow t ⁻¹' (g ⁻¹' Iio a) := by
    ext x
    simp only [bottom, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_Ici, mem_Iio,
      exists_prop]
  rw [heq]
  exact isOpen_biUnion fun t _ => (isOpen_Iio.preimage hg).preimage (F.continuous_flow t)

omit [T2Space P] in
theorem flow_mem_bottom_iff (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {x : CappedCylinder (U:Set P)} (t : ℝ) :
    F.flow t x ∈ F.bottom ↔ x ∈ F.bottom := by
  have hforward : ∀ {y : CappedCylinder (U:Set P)}, y ∈ F.bottom →
      ∀ s : ℝ, F.flow s y ∈ F.bottom := by
    rintro y ⟨u,hu,huy⟩ s
    rcases le_or_gt s u with hsu | hsu
    · refine ⟨u-s,sub_nonneg.mpr hsu,?_⟩
      have heq : F.flow (u-s) (F.flow s y) = F.flow u y := by
        rw [F.add]; congr 1; ring
      rwa [heq]
    · refine ⟨0,le_rfl,?_⟩
      rw [F.flow_zero]
      exact (F.f_flow_antitone hg y hsu.le).trans_lt huy
  refine ⟨fun hx => ?_,fun hx => hforward hx t⟩
  have := hforward hx (-t)
  simpa only [F.flow_neg_flow] using this

/-- A genuine index-zero entry gives a critical-value barrier for every
real time on the SAME actual orbit. No no-return or barrier certificate is
assumed: negative-part zero, the model ODE and native flow monotonicity prove it. -/
theorem critical_le_flow_of_mem_indexZeroBasin
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {p : CappedCylinder (U:Set P)} {hp : p ∈ crit} (hk : (D.chart p hp).k = 0)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ F.indexZeroBasin p hp) (t : ℝ) :
    g p ≤ g (F.flow t x) := by
  obtain ⟨s,hs,y,hy,hyx⟩ := hx
  have hn : negPart (D.chart p hp).hk y = 0 := by
    ext i
    have := i.isLt
    omega
  have hentry : g p ≤ g (F.flow s x) := by
    have h := F.f_p_le_f_flow_of_negPart_eq_zero hp hy hn (t:=0) le_rfl
    simpa only [F.flow_zero,hyx] using h
  rcases le_total t s with hts | hst
  · exact hentry.trans (F.f_flow_antitone hg x hts)
  · have h := F.f_p_le_f_flow_of_negPart_eq_zero hp hy hn (t:=t-s) (sub_nonneg.mpr hst)
    have heq : F.flow (t-s) ((D.chart p hp).χ y) = F.flow t x := by
      rw [hyx,F.add]; congr 1; ring
    rwa [heq] at h

/-- The true original bottom and an index-zero basin are disjoint. The
critical value lies strictly above a by the actual GradientLikeStrip data. -/
theorem disjoint_bottom_basin (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {p : CappedCylinder (U:Set P)} {hp : p ∈ crit} (hk : (D.chart p hp).k = 0) :
    Disjoint F.bottom (F.indexZeroBasin p hp) := by
  rw [Set.disjoint_left]
  rintro x ⟨t,ht,hlt⟩ hx
  have hbarrier := F.critical_le_flow_of_mem_indexZeroBasin hg hk hx t
  linarith [(D.f_mem_Ioo p hp).1]

/-- The literal closed lower sublevel, including the original a-level,
cannot meet the basin of an actual zero-index critical point. -/
theorem disjoint_lower_sublevel_basin (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {p : CappedCylinder (U:Set P)} {hp : p ∈ crit} (hk : (D.chart p hp).k = 0) :
    Disjoint (g ⁻¹' Iic a) (F.indexZeroBasin p hp) := by
  rw [Set.disjoint_left]
  intro x hx hb
  have hbarrier := F.critical_le_flow_of_mem_indexZeroBasin hg hk hb 0
  rw [F.flow_zero] at hbarrier
  exact (not_le_of_gt (D.f_mem_Ioo p hp).1) (hbarrier.trans hx)

private theorem eventually_f_flow_lt (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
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

/-- The original lower closed sublevel really belongs to the native bottom
class. At equality g=a, actual unit speed gives strict positive-time descent;
this does not assume that the flow avoids returning above a. -/
theorem mem_bottom_of_le (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hab : a ≤ b)
    {x : CappedCylinder (U:Set P)} (hx : g x ≤ a) : x ∈ F.bottom := by
  rcases hx.lt_or_eq with hlt | heq
  · exact ⟨0,le_rfl,by simpa only [F.flow_zero] using hlt⟩
  have hunit : dfV fiveModel g D.V x = -1 :=
    D.unit x ⟨heq.ge,heq.le.trans hab⟩ fun p hp hmem =>
      (D.inStrip p hp (D.smallBall_subset_image_ball p hp hmem)).1.ne' heq
  obtain ⟨t,ht,ht0⟩ := ((F.eventually_f_flow_lt hg hunit).and self_mem_nhdsWithin).exists
  exact ⟨t,le_of_lt ht0,ht.trans_eq heq⟩

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
