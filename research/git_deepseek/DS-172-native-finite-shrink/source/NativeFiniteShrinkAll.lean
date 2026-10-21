import NativeNoCommonTrajectories

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

/-!
# DS-172: finite uniform critical-chart radius production

This file ports the finite shrinking induction of the reference
`EqualIndexPosition.exists_shrinkAll` to the actual native five-dimensional
setting.  The port uses only the already compiled, boundary-independent
`GradientLikeStrip.shrinkAt` and `shrunkV_of_notMem_image`.

The new part is the actual physical-end consumer: for an arbitrary positive
requested bound `lambda` we choose a uniform `rho` internally, shrink every
critical chart to `rho / 2`, and keep the native field identical on the two
actual ends.  The latter uses the full-chart interiority hint of the native
general-position bank.  No whole-window end regularity, all-pairs bridge,
cancellation, or original-theorem conclusion is claimed.
-/

namespace Poincare4D.NativeFiniteShrinkAll

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open Poincare4D.ProperCobordism
open Poincare4D.NativeComparisonTransport
open Poincare4D.ProperMorseHandleCharts
open Poincare4D.NativeRelativeCriticalSwap

/-! ## CP0: faithful finite uniform reference port -/

section FiniteUniformShrink

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M]
  [T2Space M] {f : M → ℝ} {a b : ℝ} {crit : Finset M}

/-- Finite uniform shrinking on an arbitrary smooth model with corners.

This is the reference induction of `EqualIndexPosition.exists_shrinkAll`,
ported to the already compiled boundary-independent `shrinkAt`.  The charts,
indices and outer radii are retained; every new critical radius is `rho / 2`;
every model radius `rm` is retained; the field is unchanged outside all the
original closed half-balls of radius `r₀ / 2`. -/
theorem exists_shrinkAll_uniform (D : GradientLikeStrip I f a b crit)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {rho : ℝ} (hrho : 0 < rho)
    (hle : ∀ p hp, rho ≤ (D.chart p hp).r₀) :
    ∃ E : GradientLikeStrip I f a b crit,
      (∀ p hp, (E.chart p hp).χ = (D.chart p hp).χ ∧
        (E.chart p hp).k = (D.chart p hp).k ∧
        (E.chart p hp).R = (D.chart p hp).R ∧
        (E.chart p hp).R' = (D.chart p hp).R') ∧
      (∀ p hp, (E.chart p hp).r₀ = rho / 2) ∧
      (∀ p hp, E.rm p hp = D.rm p hp) ∧
      ∀ x, (∀ p hp, x ∉ (D.chart p hp).χ '' {y | morseNorm n y ≤ (D.chart p hp).r₀ / 2}) →
        E.V x = D.V x := by
  classical
  have key : ∀ S : Finset M, S ⊆ crit → ∃ E : GradientLikeStrip I f a b crit,
      (∀ p hp, (E.chart p hp).χ = (D.chart p hp).χ ∧
        (E.chart p hp).k = (D.chart p hp).k ∧
        (E.chart p hp).R = (D.chart p hp).R ∧
        (E.chart p hp).R' = (D.chart p hp).R') ∧
      (∀ p hp, p ∈ S → (E.chart p hp).r₀ = rho / 2) ∧
      (∀ p hp, p ∉ S → (E.chart p hp).r₀ = (D.chart p hp).r₀) ∧
      (∀ p hp, E.rm p hp = D.rm p hp) ∧
      ∀ x, (∀ p hp, p ∈ S →
        x ∉ (D.chart p hp).χ '' {y | morseNorm n y ≤ (D.chart p hp).r₀ / 2}) →
        E.V x = D.V x := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨D, fun p hp => ⟨rfl, rfl, rfl, rfl⟩, fun p hp h => absurd h (Finset.notMem_empty p),
        fun p hp _ => rfl, fun p hp => rfl, fun x _ => rfl⟩
    | insert q S hqS ih =>
      intro hsub
      have hq : q ∈ crit := hsub (Finset.mem_insert_self q S)
      obtain ⟨E, hE1, hE2, hE3, hE4, hE5⟩ := ih ((Finset.subset_insert q S).trans hsub)
      have hr₀' : 0 < rho / 2 := by positivity
      have hleq : rho / 2 ≤ (E.chart q hq).r₀ := by
        rw [hE3 q hq hqS]; linarith [hle q hq]
      refine ⟨shrinkAt (D := E) hf hr₀' hleq, fun p hp => ?_, fun p hp hpS => ?_,
        fun p hp hpS => ?_, fun p hp => ?_, fun x hx => ?_⟩
      · rw [shrinkAt_chart_χ, shrinkAt_chart_k, shrinkAt_chart_R, shrinkAt_chart_R']
        exact hE1 p hp
      · by_cases h : p = q
        · subst h; exact shrinkAt_chart_r₀_self hf hr₀' hleq
        · rw [shrinkAt_chart_r₀_of_ne hf hr₀' hleq hp h]
          exact hE2 p hp (Finset.mem_of_mem_insert_of_ne hpS h)
      · have h : p ≠ q := fun h => hpS (h ▸ Finset.mem_insert_self q S)
        rw [shrinkAt_chart_r₀_of_ne hf hr₀' hleq hp h]
        exact hE3 p hp fun h' => hpS (Finset.mem_insert_of_mem h')
      · rw [shrinkAt_rm]; exact hE4 p hp
      · rw [shrinkAt_V, shrunkV_of_notMem_image hr₀' hleq ?_]
        · exact hE5 x fun p hp hpS => hx p hp (Finset.mem_insert_of_mem hpS)
        · rw [(hE1 q hq).1, hE3 q hq hqS]
          exact hx q hq (Finset.mem_insert_self q S)
  obtain ⟨E, hE1, hE2, -, hE4, hE5⟩ := key crit le_rfl
  exact ⟨E, hE1, fun p hp => hE2 p hp hp, hE4, fun x hx => hE5 x fun p hp _ => hx p hp⟩

end FiniteUniformShrink

/-! ## CP1: actual five-dimensional physical-end specialization -/

section ActualFiveDimensional

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U : Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U : Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Actual five-dimensional finite uniform shrink with physical-end control.

For every positive bound `lambda` a uniform `rho > 0` is chosen internally,
with `rho` below every original critical radius and `rho ^ 2 < lambda` (the
empty critical set is included).  The finite reference induction produces `E`
with all charts, indices and outer radii retained, all new critical radii
`rho / 2`, all `rm` retained, and the field unchanged outside all original
closed half-balls.  Since boundary points avoid every full original chart by
the native interiority hint, the native fields agree on both actual ends, so
end tangency transfers and a genuine `RelativeGradientFlow E` is produced. -/
theorem exists_uniform_shrink_native (D : GradientLikeStrip fiveModel g a b crit)
    (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    (htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ p hp x, x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' →
      nativeModel.IsInteriorPoint x)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    ∃ (rho : ℝ) (E : GradientLikeStrip fiveModel g a b crit)
      (FE : RelativeGradientFlow E),
      0 < rho ∧
      (∀ p hp, rho ≤ (D.chart p hp).r₀) ∧
      rho ^ 2 < lambda ∧
      (∀ p hp, (E.chart p hp).χ = (D.chart p hp).χ ∧
        (E.chart p hp).k = (D.chart p hp).k ∧
        (E.chart p hp).R = (D.chart p hp).R ∧
        (E.chart p hp).R' = (D.chart p hp).R') ∧
      (∀ p hp, (E.chart p hp).r₀ = rho / 2) ∧
      (∀ p hp, (E.chart p hp).r₀ ^ 2 < lambda) ∧
      (∀ p hp, E.rm p hp = D.rm p hp) ∧
      (∀ x, (∀ p hp, x ∉ (D.chart p hp).χ '' {y | morseNorm 5 y ≤ (D.chart p hp).r₀ / 2}) →
        E.V x = D.V x) ∧
      NativeFlow.TangentToEnds U (toNativeField E.V) ∧
      (∀ x, FE.flow 0 x = x) ∧
      (∀ x ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)),
        toNativeField E.V x = toNativeField D.V x) := by
  classical
  -- Internally choose a uniform positive radius below every original r₀ and
  -- with square below the requested bound.  The empty critical set is allowed.
  have key : ∀ S : Finset (CappedCylinder (U : Set P)), S ⊆ crit → ∃ rho : ℝ,
      0 < rho ∧ (∀ p hp, p ∈ S → rho ≤ (D.chart p hp).r₀) ∧ rho ^ 2 < lambda := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨Real.sqrt lambda / 2, by positivity, ?_, ?_⟩
      · intro p hp hpS
        exact absurd hpS (Finset.notMem_empty p)
      · have hsq : (Real.sqrt lambda / 2) ^ 2 = lambda / 4 := by
          rw [div_pow, Real.sq_sqrt hlambda.le]; ring
        rw [hsq]; linarith
    | insert q S hqS ih =>
      intro hsub
      have hq : q ∈ crit := hsub (Finset.mem_insert_self q S)
      obtain ⟨rho, hrho, hleS, hsq⟩ := ih ((Finset.subset_insert q S).trans hsub)
      refine ⟨min rho (D.chart q hq).r₀, lt_min hrho (D.chart q hq).hr₀, ?_, ?_⟩
      · intro p hp hpS
        rcases Finset.mem_insert.mp hpS with rfl | hpS'
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hleS p hp hpS')
      · have hminpos : 0 < min rho (D.chart q hq).r₀ := lt_min hrho (D.chart q hq).hr₀
        have hle' : min rho (D.chart q hq).r₀ ≤ rho := min_le_left _ _
        have hsq' : (min rho (D.chart q hq).r₀) ^ 2 ≤ rho ^ 2 :=
          pow_le_pow_left₀ hminpos.le hle' 2
        linarith
  obtain ⟨rho, hrho, hleS, hsq⟩ := key crit le_rfl
  have hle : ∀ p hp, rho ≤ (D.chart p hp).r₀ := fun p hp => hleS p hp hp
  obtain ⟨E, hEchart, hEr₀, hErm, hEV⟩ := exists_shrinkAll_uniform D hg hrho hle
  have hEr₀_sq : ∀ p hp, (E.chart p hp).r₀ ^ 2 < lambda := by
    intro p hp
    rw [hEr₀ p hp]
    nlinarith [hsq, hrho]
  -- Boundary points are outside every full original chart, hence outside every
  -- original closed half-ball, hence the field is unchanged there.
  have hendV : ∀ x ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)),
      E.V x = D.V x := by
    intro x hx
    apply hEV x
    intro p hp hxhalf
    have hxfull : x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' :=
      image_mono (GradientLikeStrip.half_r₀_ball_subset (D := D) (p := p) (hp := hp)) hxhalf
    have hbdy : x ∈ nativeModel.boundary (CappedCylinder (U : Set P)) := by
      rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
      exact hx
    exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp
      (hint p hp x hxfull) hbdy
  have hto : ∀ x ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)),
      toNativeField E.V x = toNativeField D.V x := by
    intro x hx
    change mfderiv fiveModel nativeModel (modelChange U).symm x (E.V x) =
      mfderiv fiveModel nativeModel (modelChange U).symm x (D.V x)
    rw [hendV x hx]
  have htanE : NativeFlow.TangentToEnds U (toNativeField E.V) := by
    intro x hx
    rw [hto x hx]
    exact htan x hx
  obtain ⟨FE⟩ := exists_relative_gradient_flow E htanE
  exact ⟨rho, E, FE, hrho, hle, hsq, hEchart, hEr₀, hEr₀_sq, hErm, hEV, htanE, FE.initial, hto⟩

end ActualFiveDimensional

end Poincare4D.NativeFiniteShrinkAll
