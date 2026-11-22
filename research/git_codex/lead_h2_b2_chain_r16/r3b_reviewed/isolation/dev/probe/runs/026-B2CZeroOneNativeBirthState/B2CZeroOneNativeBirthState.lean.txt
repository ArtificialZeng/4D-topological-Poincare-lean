import B2CZeroOneNativeBirthField
import B2SNativeBirthState

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Bundle TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.B2S.ZeroOne
open Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 (W U) ∞} {a h₀ b : ℝ}

/-- The complete frozen Morse state on the exact selected birth. Clearance
from the old regions gives the original charts with their original radii. -/
theorem exists_native_birth_state (B : NativeBirthHeight S e a h₀ b)
    (hclear : Disjoint (e '' B.localBirth.K) (oldMorseChartRegions S)) :
    ∃ (F : NativeBirthField B ((e '' ball (0 : E5) B.δ) \ oldMorseChartRegions S))
      (T : MorseState D), T.f = B.f ∧ T.V = F.V ∧ Changes S T := by
  classical
  let Ω := e '' ball (0 : E5) B.δ
  let O := Ω \ oldMorseChartRegions S
  have hΩ : IsOpen Ω := e.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball B.ball_source
  have hO : IsOpen O := hΩ.sdiff (isCompact_oldMorseChartRegions S).isClosed
  have hKO : e '' B.localBirth.K ⊆ O := fun _ hx =>
    ⟨image_mono B.localBirth.inside hx, Set.disjoint_left.mp hclear hx⟩
  obtain ⟨F⟩ := exists_native_birth_field_in B O hO hKO sdiff_subset
  let p := e (axis B.localBirth.r)
  let q := e (axis (-B.localBirth.r))
  have hFsupport : InteriorSupport Z D F.K :=
    ⟨F.compact, fun x hx =>
      ⟨(F.interior_support hx).1, fun hn => (F.interior_support hx).2 (subset_closure hn)⟩⟩
  have hHeightOff (x : W U) (hx : x ∉ F.K) : B.f x = S.f x :=
    (B.germ_off x (fun h => hx (F.contains_height_support h))).eq_of_nhds
  have hprotected (x : W U) (hx : x ∈ oldMorseChartRegions S) : x ∉ F.K :=
    fun h => (F.support_in h).2 hx
  have hNormProtected (x : W U) (hx : x ∈ Crit S) (y : E5)
      (hy : morseNorm 5 y ≤ (S.chart x hx.1 hx.2).R) :
      (S.chart x hx.1 hx.2).χ y ∈ oldMorseChartRegions S :=
    mem_iUnion.mpr ⟨⟨x,hx⟩, Or.inl (mem_image_of_mem _ hy)⟩
  have hCoreProtected (x : W U) (hx : x ∈ Crit S) (y : E5)
      (hy : ‖y‖ < (S.chart x hx.1 hx.2).r₀) :
      (S.chart x hx.1 hx.2).χ y ∈ oldMorseChartRegions S := by
    apply mem_iUnion.mpr
    refine ⟨⟨x,hx⟩, Or.inr (mem_image_of_mem _ ?_)⟩
    rw [mem_closedBall, dist_zero_right]
    exact hy.le
  have hOldPoint (x : W U) (hx : x ∈ Crit S) : x ∈ oldMorseChartRegions S := by
    let d := S.chart x hx.1 hx.2
    have h := hNormProtected x hx 0 (by simpa only [morseNorm_zero] using d.R_pos.le)
    exact d.hχ0 ▸ h
  let oldChart (x : W U) (hx : x ∈ Crit S) : MorseNormalChart fiveModel B.f x :=
    let d := S.chart x hx.1 hx.2
    { d with
      hkidx := (MonotoneShift.morseIndex_congr_nhds
        (B.germ_off x (fun hk => hprotected x (hOldPoint x hx) (F.contains_height_support hk)))).trans d.hkidx
      hnorm := by
        intro y hy
        rw [hHeightOff _ (hprotected _ (hNormProtected x hx y hy)),
          hHeightOff _ (hprotected _ (hOldPoint x hx))]
        exact d.hnorm y hy }
  have honly (x : W U) (hx : x ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel B.f x) :
      x ∈ Crit S ∨ x = p ∨ x = q := by
    have h : x ∈ {z | z ∈ Z.carrier ∧ IsCriticalPointAt nativeModel B.f z} := ⟨hx,hc⟩
    rw [B.critical_exact] at h
    exact h
  have hSameOld (x : W U) (hx : x ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel B.f x)
      (hp : x ≠ p) (hq : x ≠ q) : x ∈ Crit S :=
    (honly x hx hc).resolve_right (fun h => h.elim hp hq)
  let chart (x : W U) (hx : x ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel B.f x) :
      MorseNormalChart fiveModel B.f x :=
    if hp : x = p then hp.symm ▸ F.low
    else if hq : x = q then hq.symm ▸ F.high
    else oldChart x (hSameOld x hx hc hp hq)
  have hModel (x : W U) (hx : x ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel B.f x)
      (y : E5) (hy : ‖y‖ < (chart x hx hc).r₀) :
      mfderiv fiveModel 𝓘(ℝ,E5) (chart x hx hc).χ.symm ((chart x hx hc).χ y)
        (F.V ((chart x hx hc).χ y)) =
        ModelField.modelField (chart x hx hc).k (chart x hx hc).r₀ y := by
    by_cases hp : x = p
    · subst x
      have hchart : chart p hx hc = F.low := by simp [chart]
      rw [hchart] at hy ⊢
      exact F.low_model y hy
    by_cases hq : x = q
    · subst x
      have hchart : chart q hx hc = F.high := by simp [chart, hp]
      rw [hchart] at hy ⊢
      exact F.high_model y hy
    let hs := hSameOld x hx hc hp hq
    have hchart : chart x hx hc = oldChart x hs := by simp [chart, hp, hq]
    rw [hchart] at hy ⊢
    change mfderiv fiveModel 𝓘(ℝ,E5) (S.chart x hs.1 hs.2).χ.symm
      ((S.chart x hs.1 hs.2).χ y) (F.V ((S.chart x hs.1 hs.2).χ y)) =
        ModelField.modelField (S.chart x hs.1 hs.2).k (S.chart x hs.1 hs.2).r₀ y
    rw [F.eq_off _ (hprotected _ (hCoreProtected x hs y hy))]
    exact S.model x hs.1 hs.2 y hy
  let T : MorseState D := {
    f := B.f
    smooth := B.smooth
    fixed := B.fixed
    range := B.range
    critical := by
      rw [B.critical_exact]
      exact S.critical.union ((Set.finite_singleton q).insert p)
    nondegenerate := B.nondegenerate
    critical_interior := by
      intro x hx hc
      rcases honly x hx hc with h | h | h
      · exact S.critical_interior x h.1 h.2
      · exact h ▸ hFsupport.2 (F.contains_height_support B.low_in_support)
      · exact h ▸ hFsupport.2 (F.contains_height_support B.high_in_support)
    support := B.support_from_base
    V := F.V
    V_smooth := F.smooth
    V_fixed := fun x hx =>
      (F.eq_off x (fun hk => (hFsupport.2 hk).2 hx)).trans (S.V_fixed x hx)
    negative := F.negative
    chart := chart
    model := hModel
    joint_support := by
      obtain ⟨K, hK, hfK, hVK⟩ := S.joint_support
      refine ⟨F.K ∪ K, ⟨F.compact.union hK.1, union_subset hFsupport.2 hK.2⟩, ?_, ?_⟩
      · intro x hx
        exact (hHeightOff x (fun h => hx (Or.inl h))).trans (hfK (fun h => hx (Or.inr h)))
      · intro x hx
        exact (F.eq_off x (fun h => hx (Or.inl h))).trans (hVK x (fun h => hx (Or.inr h))) }
  exact ⟨F, T, rfl, rfl, ⟨F.K, hFsupport, hHeightOff, F.eq_off⟩⟩

end Poincare4D.B2S.ZeroOne
