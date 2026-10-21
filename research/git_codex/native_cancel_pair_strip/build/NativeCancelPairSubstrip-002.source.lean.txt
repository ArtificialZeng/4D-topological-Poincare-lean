import NativeCancelPairStripCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairSubstrip
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeCancelModificationTargets NativeCancelPairStripTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Boundary-valid local equality outside a closed inner strip. -/
private theorem eventuallyEq_off_closed {g' : CappedCylinder (U:Set P)→ℝ} {a' b' : ℝ}
    (hm : ModifiedWithin g a' b' g') (hc : Continuous g)
    {x : CappedCylinder (U:Set P)} (hx : g x∉Icc a' b') : g'=ᶠ[𝓝 x] g := by
  have hopen : IsOpen ((g ⁻¹' Icc a' b')ᶜ) := (isClosed_Icc.preimage hc).isOpen_compl
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact hm.eqOn fun hy' => hy (Ioo_subset_Icc_self hy')

/-- The boundary-independent portion of reference Strip/Substrip.lean,
specialized to the actual W. Ported locally because its cached module is absent. -/
private theorem transfer_substrip {g' : CappedCylinder (U:Set P)→ℝ} {a' b' : ℝ}
    (hf : MorseStrip fiveModel g a b) (ha : a≤a') (hb : b'≤b)
    (hreg : ∀ x, g x=a' ∨ g x=b' → ¬ IsCriticalPointAt fiveModel g x)
    (hm : ModifiedWithin g a' b' g') (hs : MorseStrip fiveModel g' a' b') :
    MorseStrip fiveModel g' a b ∧
      ∀ x, g x∉Ioo a' b' → g' x=g x ∧
        (IsCriticalPointAt fiveModel g' x ↔ IsCriticalPointAt fiveModel g x) ∧
        (IsCriticalPointAt fiveModel g x →
          (IsNondegenerateCriticalPointAt fiveModel g' x ↔ IsNondegenerateCriticalPointAt fiveModel g x) ∧
          morseIndex fiveModel g' x=morseIndex fiveModel g x) := by
  have hmOuter : ModifiedWithin g a b g' := hm.mono ha hb
  have hoff : ∀ x, g x∉Ioo a' b' → g' x=g x ∧
      (IsCriticalPointAt fiveModel g' x ↔ IsCriticalPointAt fiveModel g x) ∧
      (IsCriticalPointAt fiveModel g x →
        (IsNondegenerateCriticalPointAt fiveModel g' x ↔ IsNondegenerateCriticalPointAt fiveModel g x) ∧
        morseIndex fiveModel g' x=morseIndex fiveModel g x) := by
    intro x hx
    refine ⟨hm.eqOn hx, ?_⟩
    by_cases hxI : g x∈Icc a' b'
    · have he : g x=a' ∨ g x=b' := by
        rcases hxI with ⟨h1,h2⟩
        rcases h1.eq_or_lt with h | h
        · exact Or.inl h.symm
        rcases h2.eq_or_lt with h' | h'
        · exact Or.inr h'
        exact absurd ⟨h,h'⟩ hx
      have hnf := hreg x he
      have hng := hs.regular x (by rwa [hm.eqOn hx])
      exact ⟨iff_of_false hng hnf, fun h => absurd h hnf⟩
    · have hev := eventuallyEq_off_closed hm hf.smooth.continuous hxI
      exact ⟨MonotoneShift.isCriticalPointAt_congr_nhds hev, fun _ =>
        ⟨MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds hev,
          MonotoneShift.morseIndex_congr_nhds hev⟩⟩
  refine ⟨⟨hs.smooth,hf.lt,?_,fun x hx => ?_,fun x hx hxc => ?_⟩,hoff⟩
  · rw [hmOuter.preimage_Icc]
    exact hf.compact
  · have hfx : g x=a ∨ g x=b := by
      rcases hx with hx | hx
      · left
        have : x∈g' ⁻¹' {a} := hx
        rwa [hmOuter.preimage_singleton_left] at this
      · right
        have : x∈g' ⁻¹' {b} := hx
        rwa [hmOuter.preimage_singleton_right] at this
    have hx' : g x∉Ioo a' b' := by
      rcases hfx with h | h
      · rw [h]; exact fun h' => absurd (ha.trans_lt h'.1) (lt_irrefl a)
      · rw [h]; exact fun h' => absurd (h'.2.trans_le hb) (lt_irrefl b)
    rw [(hoff x hx').2.1]
    exact hf.regular x hfx
  · by_cases hx' : g x∈Ioo a' b'
    · exact hs.nondegenerate x (hm.mapsTo hx') hxc
    · have hfx : g x∈Ioo a b := by
        have : x∈g' ⁻¹' Ioo a b := hx
        rwa [hmOuter.preimage_Ioo] at this
      have hcf := ((hoff x hx').2.1).1 hxc
      exact ((hoff x hx').2.2 hcf).1.2 (hf.nondegenerate x hfx hcf)

/-- Native counterpart of `exists_cancel_pair_strip`: a cancellation in an
inner strip preserves the outer Morse strip and the original critical data
off that inner strip. The generic substrip lemma has no boundaryless premise. -/
theorem exists_cancel_pair_substrip
    (hf : MorseStrip fiveModel g a b) {a' b' : ℝ} (ha : a≤a') (hb : b'≤b)
    (hreg : ∀ x, g x=a' ∨ g x=b' → ¬ IsCriticalPointAt fiveModel g x)
    (Hmod : nativeCancelModificationTarget (P:=P) (U:=U) (g:=g) (a:=a') (b:=b'))
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a' b' {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε) (hgood : F.nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) :
    ∃ g' : CappedCylinder (U:Set P)→ℝ,
      ModifiedWithin g a' b' g' ∧ ModifiedWithin g a b g' ∧ MorseStrip fiveModel g' a b ∧
      (∀ x, g x∉Ioo a' b' → g' x=g x ∧
        (IsCriticalPointAt fiveModel g' x ↔ IsCriticalPointAt fiveModel g x) ∧
        (IsCriticalPointAt fiveModel g x → morseIndex fiveModel g' x=morseIndex fiveModel g x)) ∧
      ∀ x, g' x∈Ioo a' b' → ¬ IsCriticalPointAt fiveModel g' x := by
  obtain ⟨g', hm, hs, _, _, hno⟩ :=
    NativeCancelPairStripCore.nativeCancelPairStripTarget_of_modification Hmod
      D F hf.smooth hp hq hε hgood hchart hlt
  obtain ⟨hsOuter, hoff⟩ := transfer_substrip hf ha hb hreg hm hs
  exact ⟨g', hm, hm.mono ha hb, hsOuter, fun x hx =>
    ⟨(hoff x hx).1, (hoff x hx).2.1, fun hc => ((hoff x hx).2.2 hc).2⟩, hno⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairSubstrip
