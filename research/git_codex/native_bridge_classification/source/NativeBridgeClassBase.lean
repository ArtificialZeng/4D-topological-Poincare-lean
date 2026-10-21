import NativeBridgeArmGeometry
import NativeCapturedEventuallySmall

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

/-- The actual stable-slice saturation imposes the critical-height barrier
at every real orbit time, by the original model ODE and native monotonicity. -/
theorem critical_le_flow_of_mem_nativeCaptured
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {r : CappedCylinder (U:Set P)} {hr : r ∈ crit}
    {x : CappedCylinder (U:Set P)} (hx : x ∈ F.nativeCaptured r hr) (t : ℝ) :
    g r ≤ g (F.flow t x) := by
  obtain ⟨T,z,⟨hz,hu⟩,hzT⟩ := hx
  have hfz : g r ≤ g (F.flow T x) := by
    have h := F.f_p_le_f_flow_of_negPart_eq_zero hr hz hu (t:=0) le_rfl
    simpa only [F.flow_zero,hzT] using h
  rcases le_total t T with ht | ht
  · exact hfz.trans (F.f_flow_antitone hg x ht)
  · have h := F.f_p_le_f_flow_of_negPart_eq_zero hr hz hu (t:=t-T) (sub_nonneg.mpr ht)
    have heq : F.flow (t-T) ((D.chart r hr).χ z) = F.flow t x := by
      rw [hzT,F.add]; congr 1; ring
    rwa [heq] at h

theorem notMem_nativeCaptured_of_f_flow_lt
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {r : CappedCylinder (U:Set P)} {hr : r ∈ crit}
    {x : CappedCylinder (U:Set P)} {t : ℝ} (h : g (F.flow t x) < g r) :
    x ∉ F.nativeCaptured r hr :=
  fun hx => (not_le_of_gt h) (F.critical_le_flow_of_mem_nativeCaptured hg hx t)

theorem nativeCaptured_index_zero_eq_basin
    {p : CappedCylinder (U:Set P)} {hp : p ∈ crit} (hk : (D.chart p hp).k=0) :
    F.nativeCaptured p hp = F.indexZeroBasin p hp := by
  ext x
  constructor
  · intro hx
    obtain ⟨T,hT⟩ := F.nativeCaptured_eventually_small hx (D.rm_pos p hp)
    obtain ⟨z,hz,heq⟩ := hT (max T 0) (le_max_left _ _)
    exact ⟨max T 0,le_max_right _ _,z,hz.1,heq⟩
  · rintro ⟨T,hT,z,hz,heq⟩
    refine ⟨T,z,⟨hz,?_⟩,heq⟩
    ext i
    have := i.isLt
    omega

theorem disjoint_bottom_nativeCaptured
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (r : CappedCylinder (U:Set P)) (hr : r ∈ crit) :
    Disjoint F.bottom (F.nativeCaptured r hr) := by
  rw [Set.disjoint_left]
  rintro x ⟨t,ht,hlt⟩ hx
  have := F.critical_le_flow_of_mem_nativeCaptured hg hx t
  linarith [(D.f_mem_Ioo r hr).1]

theorem disjoint_indexZeroBasin_indexZeroBasin
    {p r : CappedCylinder (U:Set P)} {hp : p ∈ crit} {hr : r ∈ crit}
    (hkp : (D.chart p hp).k=0) (hkr : (D.chart r hr).k=0) (hpr : p≠r) :
    Disjoint (F.indexZeroBasin p hp) (F.indexZeroBasin r hr) := by
  rw [← F.nativeCaptured_index_zero_eq_basin hkr]
  exact F.disjoint_indexZeroBasin_nativeCaptured hkp hpr

/-- The original chart left sphere lies strictly below its critical value;
the native terminal theorem therefore captures only lower critical points. -/
theorem leftSphere_terminal (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ε : ℝ} (hε : 0<ε) {r : CappedCylinder (U:Set P)} (hr : r∈crit)
    (hεr : 8*ε < D.rm r hr^2)
    {w : CappedCylinder (U:Set P)}
    (hw : w∈(D.chart r hr).χ '' (D.chart r hr).leftModelSphere ε) :
    w∈F.bottom ∨ ∃ r' hr', r'≠r ∧ g r'<g r ∧ w∈F.nativeCaptured r' hr' := by
  obtain ⟨y,hy,rfl⟩ := hw
  have hnorm := (D.chart r hr).morseNorm_sq_of_mem_leftModelSphere hy
  have hyrm : morseNorm 5 y < D.rm r hr := by
    nlinarith [D.rm_pos r hr,ModelField.morseNorm_nonneg y]
  have hyR : morseNorm 5 y ≤ (D.chart r hr).R := hyrm.le.trans (D.hrm r hr).2
  have hfx : g ((D.chart r hr).χ y)=g r-ε :=
    (D.chart r hr).f_chart_of_mem_leftModelSphere (by
      have := pow_le_pow_left₀ (D.rm_pos r hr).le (D.hrm r hr).2 2
      nlinarith [sq_nonneg (D.rm r hr)]) hy
  have hx : g ((D.chart r hr).χ y)∈Icc a b := by
    have := (D.modelBall_subset_image_ball r hr).trans (D.inStrip r hr) ⟨y,hyrm,rfl⟩
    exact ⟨this.1.le,this.2.le⟩
  rcases F.terminal_classification hg hx with hb | ⟨r',hr',hc⟩
  · exact Or.inl hb
  · have hbar := F.critical_le_flow_of_mem_nativeCaptured hg hc 0
    rw [F.flow_zero,hfx] at hbar
    have hlt : g r'<g r := by linarith
    exact Or.inr ⟨r',hr',fun h => by subst h; exact lt_irrefl _ hlt,hlt,hc⟩

/-- Original four bridge-classifier fields for the SAME native end-preserving
flow. Local constancy is asserted on the actual finite induction domain. -/
structure IsClassFun (cls : CappedCylinder (U:Set P) → Option (CappedCylinder (U:Set P)))
    (c : ℝ) : Prop where
  bottom_eq : ∀ x∈F.bottom, cls x=none
  basin_eq : ∀ p hp, (D.chart p hp).k=0 → ∀ x∈F.indexZeroBasin p hp,cls x=some p
  flow_eq : ∀ x t,cls (F.flow t x)=cls x
  locallyConstant : ∀ x,
    (x∈F.bottom ∨ (∃ p hp,(D.chart p hp).k=0 ∧ x∈F.indexZeroBasin p hp) ∨
      ∃ r hr,1≤(D.chart r hr).k ∧ g r<c ∧ x∈F.nativeCaptured r hr) →
    ∀ᶠ y in 𝓝 x,cls y=cls x

/-- Exact two-arm geometric agreement at each original index-one point.
This is a genuine remaining geometric input, not a classifier certificate. -/
def nativeArmsAgree : Prop :=
  ∀ q hq (hk : (D.chart q hq).k=1),
    (∀ i, (D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hk
      (terminalEpsilon D q) i)∈F.bottom) ∨
    ∃ p hp,(D.chart p hp).k=0 ∧
      ∀ i,(D.chart q hq).χ (NativeBridgeArmGeometry.armPt (D.chart q hq) hk
        (terminalEpsilon D q) i)∈F.indexZeroBasin p hp

theorem exists_isClassFun_base (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {c : ℝ}
    (hc : ∀ r hr, 1 ≤ (D.chart r hr).k → ¬ g r < c) : ∃ cls, IsClassFun F cls c := by
  classical
  set cls : CappedCylinder (U:Set P) → Option (CappedCylinder (U:Set P)) := fun x =>
    if x ∈ F.bottom then none
    else if h : ∃ p, ∃ hp : p ∈ crit, (D.chart p hp).k = 0 ∧ x ∈ F.indexZeroBasin p hp then some h.choose
    else none with hcls
  have hbot : ∀ x ∈ F.bottom, cls x = none := fun x hx => by
    simp only [hcls, ite_eq_left hx]
  have hbas : ∀ p hp, (D.chart p hp).k = 0 → ∀ x ∈ F.indexZeroBasin p hp, cls x = some p := by
    intro p hp hk x hx
    have hxb : x ∉ F.bottom := fun h => Set.disjoint_left.1 (F.disjoint_bottom_basin hg hk) h hx
    have hex : ∃ p, ∃ hp : p ∈ crit, (D.chart p hp).k = 0 ∧ x ∈ F.indexZeroBasin p hp := ⟨p, hp, hk, hx⟩
    simp only [hcls, ite_eq_right hxb, dite_eq_left hex]
    obtain ⟨hp', hk', hx'⟩ := hex.choose_spec
    congr 1
    by_contra hne
    exact Set.disjoint_left.1 (F.disjoint_indexZeroBasin_indexZeroBasin hk' hk hne) hx' hx
  have hnone : ∀ x, x ∉ F.bottom → (∀ p hp, (D.chart p hp).k = 0 → x ∉ F.indexZeroBasin p hp) →
      cls x = none := by
    intro x hxb hxp
    have hex : ¬ ∃ p, ∃ hp : p ∈ crit, (D.chart p hp).k = 0 ∧ x ∈ F.indexZeroBasin p hp :=
      fun ⟨p, hp, hk, hx⟩ => hxp p hp hk hx
    simp only [hcls, ite_eq_right hxb, dite_eq_right hex]
  refine ⟨cls, hbot, hbas, ?_, ?_⟩
  · intro x t
    by_cases hxb : x ∈ F.bottom
    · rw [hbot _ hxb, hbot _ ((F.flow_mem_bottom_iff hg t).2 hxb)]
    · by_cases hxp : ∃ p, ∃ hp : p ∈ crit, (D.chart p hp).k = 0 ∧ x ∈ F.indexZeroBasin p hp
      · obtain ⟨p, hp, hk, hx⟩ := hxp
        rw [hbas p hp hk x hx, hbas p hp hk _ ((F.flow_mem_indexZeroBasin_iff hk t).2 hx)]
      · push Not at hxp
        rw [hnone x hxb hxp, hnone (F.flow t x) (fun h => hxb ((F.flow_mem_bottom_iff hg t).1 h))
          (fun p hp hk h => hxp p hp hk ((F.flow_mem_indexZeroBasin_iff hk t).1 h))]
  · intro x hx
    rcases hx with hb | ⟨p, hp, hk, hbas'⟩ | ⟨r, hr, hk, hlt, -⟩
    · filter_upwards [(F.isOpen_bottom hg.continuous).eventually_mem hb] with y hy
      rw [hbot y hy, hbot x hb]
    · filter_upwards [(F.isOpen_indexZeroBasin p hp).eventually_mem hbas'] with y hy
      rw [hbas p hp hk y hy, hbas p hp hk x hbas']
    · exact absurd hlt (hc r hr hk)

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
