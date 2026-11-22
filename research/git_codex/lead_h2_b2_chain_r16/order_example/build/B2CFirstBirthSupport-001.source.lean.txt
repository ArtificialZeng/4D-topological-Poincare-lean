import B2SNativeBirthState

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞} {a h₀ b : ℝ}

private theorem chart_regions_in_ball {g : W U → ℝ} {p : W U}
    (d : MorseNormalChart fiveModel g p) :
    d.χ '' {y | morseNorm 5 y ≤ d.R} ∪ d.χ '' closedBall (0 : E5) d.r₀ ⊆
      d.χ '' ball 0 d.R' := by
  rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
  · exact mem_image_of_mem _ (by
      rw [mem_ball, dist_zero_right]
      exact ((morseNorm_piNorm_le y).trans hy).trans_lt d.hRR')
  · refine mem_image_of_mem _ (closedBall_subset_ball ?_ hy)
    linarith [d.hr₀, d.hr₀R, d.hRR']

/-- The first birth in a regular seed can retain both normalized charts inside
the same admitted birth band. This exposes the old chart footprint for the
next disjoint birth. -/
theorem exists_first_birth_with_chart_support (B : NativeBirthHeight S e a h₀ b)
    (hS : Crit S = ∅) :
    ∃ T : MorseState D, T.f = B.f ∧ Changes S T ∧
      oldMorseChartRegions T ⊆ e '' ball (0 : E5) B.δ := by
  obtain ⟨F⟩ := exists_native_birth_field B
  let p := e (axis B.localBirth.r)
  let q := e (axis (-B.localBirth.r))
  have hCrit :
      {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel B.f x} = {p,q} := by
    rw [B.critical_exact, hS, empty_union]
  have hCases (x : W U) (hx : x ∈ Z.carrier) (h : IsCriticalPointAt nativeModel B.f x) :
      x = p ∨ x = q := by
    have he : x ∈ {y | y ∈ Z.carrier ∧ IsCriticalPointAt nativeModel B.f y} := ⟨hx,h⟩
    rw [hCrit] at he
    exact he
  let chart (x : W U) (hx : x ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel B.f x) :
      MorseNormalChart fiveModel B.f x :=
    if h : x = p then h.symm ▸ F.low
    else ((hCases x hx hc).resolve_left h).symm ▸ F.high
  have hInterior : InteriorSupport Z D F.K :=
    ⟨F.compact, fun x hx => ⟨(F.interior_support hx).1,
      fun h => (F.interior_support hx).2 (subset_closure h)⟩⟩
  have hOff (x : W U) (hx : x ∉ F.K) : B.f x = S.f x :=
    (B.germ_off x (fun h => hx (F.contains_height_support h))).eq_of_nhds
  let T : MorseState D := {
    f := B.f
    smooth := B.smooth
    fixed := B.fixed
    range := B.range
    critical := by rw [hCrit]; exact (finite_singleton q).insert p
    nondegenerate := B.nondegenerate
    critical_interior := by
      intro x hx hc
      rcases hCases x hx hc with rfl | rfl
      · exact hInterior.2 (F.contains_height_support B.low_in_support)
      · exact hInterior.2 (F.contains_height_support B.high_in_support)
    support := B.support_from_base
    V := F.V
    V_smooth := F.smooth
    V_fixed := fun x hx =>
      (F.eq_off x (fun h => (hInterior.2 h).2 hx)).trans (S.V_fixed x hx)
    negative := F.negative
    chart := chart
    model := by
      intro x hx hc y hy
      rcases hCases x hx hc with rfl | rfl
      · have he : chart p hx hc = F.low := by simp [chart]
        rw [he] at hy ⊢
        exact F.low_model y hy
      · have hpq : q ≠ p := B.distinct.symm
        have he : chart q hx hc = F.high := by simp [chart, hpq]
        rw [he] at hy ⊢
        exact F.high_model y hy
    joint_support := by
      obtain ⟨K, hK, hf, hV⟩ := S.joint_support
      refine ⟨F.K ∪ K, ⟨F.compact.union hK.1, union_subset hInterior.2 hK.2⟩, ?_, ?_⟩
      · intro x hx
        exact (hOff x (fun h => hx (Or.inl h))).trans (hf (fun h => hx (Or.inr h)))
      · intro x hx
        exact (F.eq_off x (fun h => hx (Or.inl h))).trans (hV x (fun h => hx (Or.inr h))) }
  refine ⟨T, rfl, ⟨F.K, hInterior, hOff, F.eq_off⟩, ?_⟩
  intro x hx
  obtain ⟨z, hz⟩ := mem_iUnion.mp hx
  have hRegion : ∀ z (hz₁ : z ∈ Z.carrier) (hz₂ : IsCriticalPointAt nativeModel B.f z),
      (chart z hz₁ hz₂).χ '' {y | morseNorm 5 y ≤ (chart z hz₁ hz₂).R} ∪
        (chart z hz₁ hz₂).χ '' closedBall (0 : E5) (chart z hz₁ hz₂).r₀ ⊆ F.K := by
    intro z h₁ h₂
    rcases hCases z h₁ h₂ with rfl | rfl
    · have he : chart p h₁ h₂ = F.low := by simp [chart]
      rw [he]
      exact (chart_regions_in_ball F.low).trans F.low_in
    · have hpq : q ≠ p := B.distinct.symm
      have he : chart q h₁ h₂ = F.high := by simp [chart, hpq]
      rw [he]
      exact (chart_regions_in_ball F.high).trans F.high_in
  exact F.support_in (hRegion z.val z.property.1 z.property.2 hz)

end Poincare4D.B2S
