import B2SCollarCrossingOrbit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm)
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} (X : OneCrossing C)

/-- Every original neighborhood of the lower endpoint contains a regular
point off the closed orbit, in the interior of the original carrier. -/
theorem lower_mem_closure_regular_off_orbit :
    C.p ∈ closure (interior Z.carrier ∩ (closure (range X.gamma) ∪ Crit S)ᶜ) := by
  refine mem_closure_iff.mpr ?_
  intro O hO hpO
  let V := O ∩ interior Z.carrier ∩ (Crit S \ {C.p})ᶜ
  have hV : IsOpen V := (hO.inter isOpen_interior).inter
    (S.critical.subset sdiff_subset).isClosed.isOpen_compl
  have hpV : C.p ∈ V :=
    ⟨⟨hpO, (S.critical_interior C.p C.pcrit.1 C.pcrit.2).1⟩, fun h => h.2 (by simp)⟩
  let d := S.chart C.p C.pcrit.1 C.pcrit.2
  let e : Fin 5 → ℝ := fun _ => 1
  have hsmall (v : Fin 5 → ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ),
      morseNorm 5 (t • v) < d.R ∧ d.χ (t • v) ∈ V := by
    have hline : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    have hzero : morseNorm 5 ((0 : ℝ) • v) < d.R := by
      simpa only [zero_smul, morseNorm_zero] using d.R_pos
    have hsrc := d.hsrc _ hzero.le
    have hχ := (d.χ.continuousAt hsrc).comp_of_eq hline.continuousAt rfl
    have hval : d.χ ((0 : ℝ) • v) ∈ V := by simpa only [zero_smul, d.hχ0] using hpV
    have hn : ∀ᶠ t in 𝓝 (0 : ℝ), morseNorm 5 (t • v) < d.R :=
      (continuous_morseNorm.comp hline).continuousAt.preimage_mem_nhds (Iio_mem_nhds hzero)
    have hv : ∀ᶠ t in 𝓝 (0 : ℝ), d.χ (t • v) ∈ V :=
      hχ.preimage_mem_nhds (hV.mem_nhds hval)
    exact hn.and hv
  have hpositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ⟨hm, hx⟩, ⟨hn, hy⟩⟩ :=
    (hpositive.and (((hsmall e).and (hsmall (-e))).filter_mono nhdsWithin_le_nhds)).exists
  let u := t • e
  let v := t • (-e)
  have hu : d.χ u ≠ C.p := by
    intro he
    have hz := d.χ.injOn (d.hsrc _ hm.le) (d.hball d.zero_mem_ball) (he.trans d.hχ0.symm)
    have ha := congrFun hz (0 : Fin 5)
    simp [e] at ha
    linarith
  have hv : d.χ v ≠ C.p := by
    intro he
    have hz := d.χ.injOn (d.hsrc _ hn.le) (d.hball d.zero_mem_ball) (he.trans d.hχ0.symm)
    have ha := congrFun hz (0 : Fin 5)
    simp [e] at ha
    linarith
  have huv : d.χ u ≠ d.χ v := by
    intro he
    have hz := d.χ.injOn (d.hsrc _ hm.le) (d.hsrc _ hn.le) he
    have ha := congrFun hz (0 : Fin 5)
    simp [e] at ha
    linarith
  have hregular {x : W U} (hxV : x ∈ V) (hne : x ≠ C.p) : x ∉ Crit S :=
    fun hc => hxV.2 ⟨hc, hne⟩
  have hregu := hregular hx hu
  have hregv := hregular hy hv
  have hsame : S.f (d.χ u) = S.f (d.χ v) := by
    rw [d.hnorm u hm.le, d.hnorm v hn.le]
    simp [morseNormalForm, u, v, smul_neg]
  have horbit {x : W U} (hx : x ∈ closure (range X.gamma)) (hc : x ∉ Crit S) :
      x ∈ range X.gamma := by
    rw [crossing_closure_range X] at hx
    refine hx.resolve_right ?_
    intro hs
    rcases (show x = C.p ∨ x = C.q by simpa only [mem_insert_iff, mem_singleton_iff] using hs) with he | he
    · exact hc (he ▸ C.pcrit)
    · exact hc (he ▸ C.qcrit)
  by_cases hcu : d.χ u ∈ closure (range X.gamma)
  · have hcv : d.χ v ∉ closure (range X.gamma) := by
      intro hcv
      obtain ⟨a, ha⟩ := horbit hcu hregu
      obtain ⟨b, hb⟩ := horbit hcv hregv
      have ht' : a = b := (crossing_height_strictAnti X).injective
        ((congrArg S.f ha).trans (hsame.trans (congrArg S.f hb).symm))
      exact huv (ha.symm.trans (ht' ▸ hb))
    exact ⟨d.χ v, hy.1.1, hy.1.2, fun h => h.elim hcv hregv⟩
  · exact ⟨d.χ u, hx.1.1, hx.1.2, fun h => h.elim hcu hregu⟩

end Poincare4D.B2S
