import NativeFiniteRelativeCancel

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeFiniteCriticalCore
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeFiniteDisjointCancelTargets NativeFiniteDisjointCancelCore
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

private theorem endpoint_of_closed_not_open {t c d : ℝ}
    (hc : t∈Icc c d) (ho : t∉Ioo c d) : t=c ∨ t=d := by
  rcases hc.1.eq_or_lt with h | h
  · exact Or.inl h.symm
  rcases hc.2.eq_or_lt with h' | h'
  · exact Or.inr h'
  exact absurd ⟨h,h'⟩ ho

/-- Actual original endpoint regularity, derived from chart placement and
strict descent of D. No endpoint-regularity certificate is supplied. -/
theorem original_endpoint_regular {c d : ℝ} (data : RawCancelPair (U:=U) g c d)
    (x : CappedCylinder (U:Set P)) (hx : g x=c ∨ g x=d) :
    ¬ IsCriticalPointAt fiveModel g x := by
  have hp := data.D.inStrip data.p data.hp (data.D.chart data.p data.hp).p_mem_image_ball
  have hcd : c<d := hp.1.trans hp.2
  have hxc : g x∈Icc c d := by
    rcases hx with hx | hx
    · rw [hx]; exact ⟨le_rfl,hcd.le⟩
    · rw [hx]; exact ⟨hcd.le,le_rfl⟩
  have hn : x∉({data.p,data.q}:Finset (CappedCylinder (U:Set P))) := by
    intro hc
    have hin := data.D.inStrip x hc (data.D.chart x hc).p_mem_image_ball
    change g x∈Ioo c d at hin
    rcases hx with hx | hx
    · rw [hx] at hin
      exact (lt_irrefl c) hin.1
    · rw [hx] at hin
      exact (lt_irrefl d) hin.2
  have hneg := data.D.neg x hxc hn
  intro hc
  change mfderiv fiveModel 𝓘(ℝ,ℝ) g x=0 at hc
  simp [hc] at hneg

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι→ℝ}
  {f : ι→CappedCylinder (U:Set P)→ℝ}

/-- Local equality follows outside ALL CLOSED original windows. This uses
the existing finite assembler and its pointwise off-window equality. -/
theorem assemble_eventually_eq_off_closed (hg : Continuous g)
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (x : CappedCylinder (U:Set P)) (hx : ∀ i, g x∉Icc (a i) (b i)) :
    assemble g f =ᶠ[𝓝 x] g := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ i, g y∉Ioo (a i) (b i) := by
    apply Filter.eventually_all.mpr
    intro i
    have hopen : IsOpen ((g ⁻¹' Icc (a i) (b i))ᶜ) :=
      (isClosed_Icc.preimage hg).isOpen_compl
    filter_upwards [hopen.mem_nhds (hx i)] with y hy
    exact fun h => hy (Ioo_subset_Icc_self h)
  filter_upwards [hall] with y hy
  exact assemble_eq_off hm y hy

theorem original_critical_avoids_closed
    (data : ∀ i, RawCancelPair (U:=U) g (a i) (b i))
    (x : CappedCylinder (U:Set P)) (hc : IsCriticalPointAt fiveModel g x)
    (hout : g x∉(⋃ i, Ioo (a i) (b i))) : ∀ i, g x∉Icc (a i) (b i) := by
  intro i hi
  have ho : g x∉Ioo (a i) (b i) := fun h => hout (mem_iUnion.mpr ⟨i,h⟩)
  exact original_endpoint_regular (data i) x (endpoint_of_closed_not_open hi ho) hc

/-- Precise actual criticality and index. At endpoints, use derived OLD
regularity and the NEW MorseStrip regularity; neighborhood equality is only
used after excluding every closed window. -/
theorem assemble_critical_set_and_index
    (data : ∀ i, RawCancelPair (U:=U) g (a i) (b i)) (hg : Continuous g)
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (hb : BatchConclusion (g:=g) a b (assemble g f)) :
    (∀ x, IsCriticalPointAt fiveModel (assemble g f) x ↔
      IsCriticalPointAt fiveModel g x ∧ g x∉(⋃ i, Ioo (a i) (b i))) ∧
    ∀ x, IsCriticalPointAt fiveModel g x → g x∉(⋃ i, Ioo (a i) (b i)) →
      morseIndex fiveModel (assemble g f) x=morseIndex fiveModel g x := by
  constructor
  · intro x
    constructor
    · intro hc
      have hout : g x∉(⋃ i, Ioo (a i) (b i)) := by
        intro hin
        obtain ⟨i,hi⟩ := mem_iUnion.mp hin
        have hnew : assemble g f x∈Ioo (a i) (b i) := by
          change x∈assemble g f ⁻¹' Ioo (a i) (b i)
          rw [(hb.2.2.1 i).1]
          exact hi
        exact hb.2.2.2.2 x (mem_iUnion.mpr ⟨i,hnew⟩) hc
      have hclosed : ∀ i, g x∉Icc (a i) (b i) := by
        intro i hi
        have ho : g x∉Ioo (a i) (b i) := fun h => hout (mem_iUnion.mpr ⟨i,h⟩)
        have he := endpoint_of_closed_not_open hi ho
        have heq : assemble g f x=g x := hb.2.1 hout
        have hnew : assemble g f x=a i ∨ assemble g f x=b i := by rwa [heq]
        exact (hb.2.2.2.1 i).regular x hnew hc
      have hev := assemble_eventually_eq_off_closed hg hm x hclosed
      exact ⟨(MonotoneShift.isCriticalPointAt_congr_nhds hev).mp hc,hout⟩
    · rintro ⟨hc,hout⟩
      have hev := assemble_eventually_eq_off_closed hg hm x
        (original_critical_avoids_closed data x hc hout)
      exact (MonotoneShift.isCriticalPointAt_congr_nhds hev).mpr hc
  · intro x hc hout
    exact MonotoneShift.morseIndex_congr_nhds
      (assemble_eventually_eq_off_closed hg hm x (original_critical_avoids_closed data x hc hout))

end Poincare4D.NativeRelativeCriticalSwap.NativeFiniteCriticalCore
