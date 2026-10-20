import OriginalBoundarySeparatedFramedRealization
import ActualIsolatedCriticalValueGap

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.SameOriginalSingletonDynamics
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition ActualIsolatedCriticalValueGap
open BoundarySeparatedOriginalRealization

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- A genuinely produced window for the SAME original R and selected native
critical point. There is no new function or Morse-data field. -/
structure SameCriticalWindow (R : OriginalRealization U)
    (p : CappedCylinder (U:Set P)) (a b : ℝ) where
  critical : IsCriticalPointAt nativeModel R.function p
  lower : ℝ
  upper : ℝ
  point_in_window : R.function p∈Ioo lower upper
  window_in_band : Icc lower upper⊆Ioo a b
  only_critical : ∀x,R.function x∈Icc lower upper→
    IsCriticalPointAt nativeModel R.function x→x=p
  lower_regular : RegularAt (g:=R.function) (f₀:=R.bottom_function)
    (f₁:=R.top_function) lower
  upper_regular : RegularAt (g:=R.function) (f₀:=R.bottom_function)
    (f₁:=R.top_function) upper
  bottom_regular : ∀x:P,R.bottom_function x∈Icc lower upper→
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function x
  top_regular : ∀x:U,R.top_function x∈Icc lower upper→
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function x

/-- Actual isolation without changing g: the consumer hypotheses are exactly
properties already PRODUCED on Rgood, not an external gap/window or flow. -/
theorem exists_same_original_critical_window (R : OriginalRealization U)
    (hinj : InjOn R.function {x | IsCriticalPointAt nativeModel R.function x})
    (p : CappedCylinder (U:Set P))
    (hpcrit : IsCriticalPointAt nativeModel R.function p)
    (hphysical : (∀y:P,R.bottom_function y=R.function p →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function y) ∧
      (∀y:U,R.top_function y=R.function p →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function y))
    {a b : ℝ} (hp : R.function p∈Ioo a b) :
    Nonempty (SameCriticalWindow R p a b) := by
  let c := R.function p
  have hca : 0<c-a := sub_pos.mpr hp.1
  have hbc : 0<b-c := sub_pos.mpr hp.2
  obtain ⟨δ,hδ,_hδone,hgap⟩ := exists_original_morse_punctured_gap R.data c
  let r : ℝ := min δ (min (c-a) (b-c))/2
  have hr : 0<r := by dsimp [r]; positivity
  have hrδ : r<δ := by
    have h := min_le_left δ (min (c-a) (b-c))
    dsimp [r]; linarith
  have hra : r<c-a := by
    have h := (min_le_right δ (min (c-a) (b-c))).trans (min_le_left (c-a) (b-c))
    dsimp [r]; linarith
  have hrb : r<b-c := by
    have h := (min_le_right δ (min (c-a) (b-c))).trans (min_le_right (c-a) (b-c))
    dsimp [r]; linarith
  have hdist (t:ℝ) (ht:t∈Icc (c-r) (c+r)) : |t-c|<δ := by
    rw [abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have hbottom (x:P) (hx:R.bottom_function x∈Icc (c-r) (c+r)) :
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function x := by
    by_cases he : R.bottom_function x=c
    · exact hphysical.1 x he
    · exact (hgap (R.bottom_function x) (hdist _ hx) he).2.1 x rfl
  have htop (x:U) (hx:R.top_function x∈Icc (c-r) (c+r)) :
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function x := by
    by_cases he : R.top_function x=c
    · exact hphysical.2 x he
    · exact (hgap (R.top_function x) (hdist _ hx) he).2.2 x rfl
  refine ⟨{
    critical:=hpcrit,lower:=c-r,upper:=c+r,
    point_in_window:=by change c-r<c ∧ c<c+r; constructor <;> linarith
    window_in_band:=?_,only_critical:=?_,lower_regular:=?_,upper_regular:=?_,
    bottom_regular:=hbottom,top_regular:=htop}⟩
  · intro t ht
    constructor <;> linarith [ht.1,ht.2]
  · intro x hx hcx
    by_cases he : R.function x=c
    · exact hinj hcx hpcrit he
    · exact False.elim ((hgap (R.function x) (hdist _ hx) he).1 x rfl hcx)
  · exact hgap (c-r) (hdist _ ⟨le_rfl,by linarith⟩) (by linarith)
  · exact hgap (c+r) (hdist _ ⟨by linarith,le_rfl⟩) (by linarith)

end Poincare4D.SameOriginalSingletonDynamics
