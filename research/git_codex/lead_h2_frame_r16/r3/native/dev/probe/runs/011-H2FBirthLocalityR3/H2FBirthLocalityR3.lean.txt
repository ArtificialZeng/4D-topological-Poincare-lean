import B2SNativeBirthState
import B2CProductSeedR2

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Bundle TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.H2F
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap B2S

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞} {a h₀ b : ℝ}

private theorem oldRegions_empty (h : Crit S = ∅) : oldMorseChartRegions S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨p,_⟩ := mem_iUnion.mp hx
  exact (show p.val ∈ (∅ : Set (W U)) by rw [← h]; exact p.property)

private theorem chart_regions_in_ball {f : W U → ℝ} {p : W U} (c : MorseNormalChart fiveModel f p) :
    c.χ '' {y | morseNorm 5 y ≤ c.R} ∪ c.χ '' closedBall (0 : E5) c.r₀ ⊆
      c.χ '' ball (0 : E5) c.R' := by
  apply union_subset <;> apply image_mono
  · intro y hy
    rw [mem_ball,dist_zero_right]
    exact ((morseNorm_piNorm_le y).trans hy).trans_lt c.hRR'
  · exact closedBall_subset_ball (by linarith [c.hr₀,c.hr₀R,c.hRR'])

private theorem transported_model_data {f g : W U → ℝ} (h : f = g) {p : W U}
    (c : MorseNormalChart fiveModel f p) (V : (x : W U) → TangentSpace fiveModel x)
    (hm : ∀ y : E5, ‖y‖ < c.r₀ →
      mfderiv fiveModel 𝓘(ℝ,E5) c.χ.symm (c.χ y) (V (c.χ y)) =
        ModelField.modelField c.k c.r₀ y) (K : Set (W U))
    (hi : c.χ '' ball 0 c.R' ⊆ K) :
    let d : MorseNormalChart fiveModel g p := h ▸ c
    (∀ y : E5, ‖y‖ < d.r₀ →
      mfderiv fiveModel 𝓘(ℝ,E5) d.χ.symm (d.χ y) (V (d.χ y)) =
        ModelField.modelField d.k d.r₀ y) ∧ d.χ '' ball 0 d.R' ⊆ K := by
  cases h
  exact ⟨hm,hi⟩

/-- First actual birth on a critical-free input. Reuse the accepted state
construction and select its exact born charts as the chart representatives.
This retains localization of *all* resulting closed chart regions and
makes a subsequent birth in a different height band possible. -/
theorem native_birth_chart_regions_R3 (hEmpty : Crit S = ∅)
    (B : NativeBirthHeight S e a h₀ b) :
    ∃ T : MorseState D, T.f = B.f ∧ oldMorseChartRegions T ⊆ e '' ball (0 : E5) B.δ := by
  classical
  have hclear : Disjoint (e '' B.localBirth.K) (oldMorseChartRegions S) := by
    rw [oldRegions_empty hEmpty]
    exact disjoint_empty _
  obtain ⟨F,T,hf,hV,_⟩ := exists_native_birth_state B hclear
  let p := e (axis B.localBirth.r)
  let q := e (axis (-B.localBirth.r))
  have hcrit : Crit T = {p,q} := by
    change {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel T.f x} = _
    rw [hf,B.critical_exact,hEmpty,empty_union]
  have hcases (x : W U) (hx : x ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel T.f x) :
      x = p ∨ x = q := by
    have hm : x ∈ Crit T := ⟨hx,hc⟩
    rwa [hcrit,mem_insert_iff,mem_singleton_iff] at hm
  let low : MorseNormalChart fiveModel T.f p := hf.symm ▸ F.low
  let high : MorseNormalChart fiveModel T.f q := hf.symm ▸ F.high
  let chart (x : W U) (hx : x ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel T.f x) :
      MorseNormalChart fiveModel T.f x :=
    if hp : x = p then hp.symm ▸ low else ((hcases x hx hc).resolve_left hp).symm ▸ high
  have hlow := transported_model_data hf.symm F.low F.V F.low_model F.K F.low_in
  have hhigh := transported_model_data hf.symm F.high F.V F.high_model F.K F.high_in
  have hqp : q ≠ p := B.distinct.symm
  have chart_low (hx : p ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel T.f p) :
      chart p hx hc = low := by simp [chart]
  have chart_high (hx : q ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel T.f q) :
      chart q hx hc = high := by simp [chart,hqp]
  have hModel (x : W U) (hx : x ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel T.f x)
      (y : E5) (hy : ‖y‖ < (chart x hx hc).r₀) :
      mfderiv fiveModel 𝓘(ℝ,E5) (chart x hx hc).χ.symm ((chart x hx hc).χ y)
        (T.V ((chart x hx hc).χ y)) =
        ModelField.modelField (chart x hx hc).k (chart x hx hc).r₀ y := by
    rcases hcases x hx hc with hp | hq
    · subst x
      rw [chart_low hx hc] at hy ⊢
      rw [hV]
      exact hlow.1 y hy
    · subst x
      rw [chart_high hx hc] at hy ⊢
      rw [hV]
      exact hhigh.1 y hy
  let T' : MorseState D := {T with chart := chart, model := hModel}
  refine ⟨T',hf,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := mem_iUnion.mp hx
  have hK : x ∈ F.K := by
    obtain ⟨z,hz'⟩ := z
    change z ∈ Crit T at hz'
    change x ∈ (chart z hz'.1 hz'.2).χ '' {y | morseNorm 5 y ≤ (chart z hz'.1 hz'.2).R} ∪
      (chart z hz'.1 hz'.2).χ '' closedBall 0 (chart z hz'.1 hz'.2).r₀ at hz
    rcases hcases z hz'.1 hz'.2 with hp | hq
    · subst z
      rw [chart_low hz'.1 hz'.2] at hz
      exact hlow.2 (chart_regions_in_ball low hz)
    · subst z
      rw [chart_high hz'.1 hz'.2] at hz
      exact hhigh.2 (chart_regions_in_ball high hz)
  exact (F.support_in hK).1

theorem native_birth_localized_of_crit_empty_R3 (hEmpty : Crit S = ∅)
    (B : NativeBirthHeight S e a h₀ b) :
    ∃ T : MorseState D, T.f = B.f ∧ oldMorseChartRegions T ⊆ S.f ⁻¹' Ioo a b := by
  obtain ⟨T,hf,hregions⟩ := native_birth_chart_regions_R3 hEmpty B
  refine ⟨T,hf,fun x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := hregions hx
  exact B.old_band y hy

end Poincare4D.H2F
