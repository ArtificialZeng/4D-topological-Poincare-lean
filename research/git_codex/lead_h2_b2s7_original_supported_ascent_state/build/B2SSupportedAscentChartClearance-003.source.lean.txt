import B2SSupportedAscentHeightCore

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

omit [T2Space P] in
/-- The existing original strip rules out surviving critical centers even
at its closed endpoints, by its actual derivative inequality. -/
theorem original_surviving_critical_center_outside_closed_strip {p : W U}
    (hp : p ∈ Crit S \ {C.p,C.q}) : S.f p < C.a ∨ C.b < S.f p := by
  have hi : p ∉ ({C.p,C.q} : Finset (W U)) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,mem_insert_iff,mem_singleton_iff] using hp.2
  have hnot : S.f p ∉ Icc C.a C.b := by
    intro h
    have hneg := C.strip.neg p h hi
    have hc := (isCriticalPointAt_transContinuousLinearEquiv_iff
      nativeModel fiveCoordinates S.f p).mpr hp.1.2
    change mfderiv fiveModel 𝓘(ℝ,ℝ) S.f p = 0 at hc
    simp [hc] at hneg
  by_cases ha : S.f p < C.a
  · exact Or.inl ha
  · exact Or.inr (lt_of_not_ge (fun hb => hnot ⟨le_of_not_gt ha,hb⟩))

omit [T2Space P] in
/-- Exact height displacement on the ball where the original chart gives
its Morse normal form. -/
theorem original_stateChart_height_bounds {p : W U} (hp : p ∈ Crit S) {y : Fin 5 → ℝ}
    (hy : morseNorm 5 y ≤ (S.chart p hp.1 hp.2).R) :
    let d := S.chart p hp.1 hp.2
    S.f (d.χ y) ∈ Icc (S.f p-d.R^2) (S.f p+d.R^2) := by
  let d := S.chart p hp.1 hp.2
  have hR : morseNorm 5 y ≤ d.R := hy
  have hhn := d.hnorm y hR
  rw [morseNormalForm_split] at hhn
  have hsum := morseNorm_sq_eq_negPart_add_posPart d.hk y
  have hs : morseNorm 5 y ^ 2 ≤ d.R ^ 2 :=
    pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hR 2
  exact ⟨by nlinarith only [hhn,hs,hsum,sq_nonneg ‖posPart d.hk y‖],
    by nlinarith only [hhn,hs,hsum,sq_nonneg ‖negPart d.hk y‖]⟩

omit [T2Space P] in
/-- The larger closed coordinate ball used by the existing conservative
footprint has actual attained height bounds, using the literal old chart. -/
theorem original_stateChart_height_extrema {p : W U} (hp : p ∈ Crit S) :
    let d := S.chart p hp.1 hp.2
    ∃ lo hi : Fin 5 → ℝ, ‖lo‖ ≤ d.R ∧ ‖hi‖ ≤ d.R ∧
      ∀ y : Fin 5 → ℝ, ‖y‖ ≤ d.R →
        S.f (d.χ y) ∈ Icc (S.f (d.χ lo)) (S.f (d.χ hi)) := by
  let d := S.chart p hp.1 hp.2
  let E := Metric.closedBall (0 : Fin 5 → ℝ) d.R
  have hne : E.Nonempty := ⟨0,Metric.mem_closedBall_self d.R_pos.le⟩
  have hc : ContinuousOn (S.f ∘ d.χ) E := S.smooth.continuous.comp_continuousOn
    (d.χ.continuousOn.mono ((Metric.closedBall_subset_ball d.hRR').trans d.hball))
  obtain ⟨lo,hlo,hmin⟩ := (isCompact_closedBall (0 : Fin 5 → ℝ) d.R).exists_isMinOn hne hc
  obtain ⟨hi,hhi,hmax⟩ := (isCompact_closedBall (0 : Fin 5 → ℝ) d.R).exists_isMaxOn hne hc
  refine ⟨lo,hi,by simpa only [Metric.mem_closedBall,dist_zero_right] using hlo,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using hhi,?_⟩
  intro y hy
  have hyE : y ∈ E := by simpa only [E,Metric.mem_closedBall,dist_zero_right] using hy
  exact ⟨hmin hyE,hmax hyE⟩

omit [T2Space P] in
/-- Sided height bounds on the actual old full chart balls imply literal
surviving footprint clearance without changing those charts. -/
theorem original_surviving_chartFootprint_avoids_open_strip
    (hR : ∀ p (hp : p ∈ Crit S \ {C.p,C.q}),
       let d := S.chart p hp.1.1 hp.1.2
       (∀ y : Fin 5 → ℝ, ‖y‖ ≤ d.R → S.f (d.χ y) ≤ C.a) ∨
       (∀ y : Fin 5 → ℝ, ‖y‖ ≤ d.R → C.b ≤ S.f (d.χ y))) :
    Disjoint (S.f ⁻¹' Ioo C.a C.b)
      (originalStateChartFootprint S (Crit S \ {C.p,C.q})) := by
  apply Set.disjoint_left.mpr
  intro x hx hF
  rcases mem_iUnion.mp hF with ⟨p,y,hy,rfl⟩
  have hnorm : ‖y‖ ≤ (S.chart p.1 p.2.2.1 p.2.2.2).R := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hy
  rcases hR p.1 p.2.1 with hl | hu
  · exact hx.1.not_ge (hl y hnorm)
  · exact hx.2.not_ge (hu y hnorm)

end Poincare4D.B2S
