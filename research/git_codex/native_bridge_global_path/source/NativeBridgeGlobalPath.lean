import NativeBridgeExistence
import ActualOriginalBoundedPaths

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

/-- The real open bottom fills the part below a; the original classifier's
ambient local constancy on the closed strip supplies the remaining points.
No connectedness of the whole compact strip or sublevel is assumed. -/
private theorem locallyConstant_classifier_sublevel
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hab : a≤b)
    {cls : CappedCylinder (U:Set P)→Option (CappedCylinder (U:Set P))}
    (hbot : ∀x∈F.bottom,cls x=none)
    (hstrip : ∀x,g x∈Icc a b → ∀ᶠ y in 𝓝 x,cls y=cls x) :
    IsLocallyConstant (fun z : (g ⁻¹' Iic b) => cls z) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  have hloc : ∀ᶠ y in 𝓝 (z : CappedCylinder (U:Set P)),cls y=cls z := by
    by_cases hza : g z≤a
    · have hb := F.mem_bottom_of_le hg hab hza
      filter_upwards [(F.isOpen_bottom hg.continuous).eventually_mem hb] with y hy
      rw [hbot y hy,hbot z hb]
    · exact hstrip z ⟨(lt_of_not_ge hza).le,z.2⟩
  exact continuousAt_subtype_val.eventually hloc

/-- A single actual path to a genuine lower-sublevel resident suffices for
the bridge. The path stays below the already chosen upper cut, but can pass
below a; no whole compactstrip connectedness is an input. -/
theorem exists_bridge_of_bounded_path (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ρ : ℝ} (hρ : 0<ρ)
    (hidx : ∀ p hp q hq,(D.chart p hp).k<(D.chart q hq).k → g p<g q)
    (harm : ∀ p hp q hq,(D.chart p hp).k=1 → (D.chart q hq).k=1 → g p<g q →
      ∀ x∈(D.chart q hq).χ '' (D.chart q hq).leftModelSphere (terminalEpsilon D q),
      ∀ t,0≤t → F.flow t x∉(D.chart p hp).χ '' {y | morseNorm 5 y<ρ})
    (hinj : InjOn g (crit:Set (CappedCylinder (U:Set P))))
    {p₀ q : CappedCylinder (U:Set P)} (hp₀ : p₀∈crit) (hk₀ : (D.chart p₀ hp₀).k=0)
    (hq : g q≤a) (γ : Path p₀ q) (hγ : ∀t,g (γ t)≤b) :
    ∃ p q hp hq,F.nativeGoodPair p q hp hq := by
  by_contra hnb
  push Not at hnb
  have harms := F.nativeArmsAgree_of_not_goodPair hg hρ hidx harm hnb
  obtain ⟨cls,hbot,hbas,hflow,hstrip⟩ := F.exists_cls hg hinj harms
  have hab : a≤b := (D.f_mem_Ioo p₀ hp₀).1.le.trans (D.f_mem_Ioo p₀ hp₀).2.le
  have hlc := F.locallyConstant_classifier_sublevel hg hab hbot hstrip
  let γb : unitInterval → (g ⁻¹' Iic b) := fun t => ⟨γ t,hγ t⟩
  have hc : Continuous γb := γ.continuous.subtype_mk _
  have hpath := hlc.comp_continuous hc
  have heq := hpath.apply_eq_of_preconnectedSpace 0 1
  change cls (γ 0)=cls (γ 1) at heq
  rw [γ.source,γ.target] at heq
  have h1 : cls p₀=some p₀ := hbas p₀ hp₀ hk₀ p₀ ⟨0,le_rfl,by
    rw [F.flow_zero]
    exact (D.chart p₀ hp₀).p_mem_image_lt (D.rm_pos p₀ hp₀)⟩
  have h2 : cls q=none := hbot q (F.mem_bottom_of_le hg hab hq)
  rw [h1,h2] at heq
  exact Option.some_ne_none _ heq

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
