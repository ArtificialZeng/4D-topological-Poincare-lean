import ActualSingleCriticalValueSeparation
import ActualIsolatedCriticalValueGap

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeBoundaryValueAvoidance
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ActualFiniteCriticalValueSeparation ActualIsolatedCriticalValueGap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- OUTPUT of a genuine modification of the original function. Both physical
functions are unchanged. The closed window is regular on the WHOLE physical
ends, and contains precisely the selected native critical point. This is not
an ordering or a move across physical-boundary critical values. -/
structure IsolatedNativeShift (D₀ : OriginalMorseData U g f₀ f₁)
    (p : CappedCylinder (U:Set P)) (a b : ℝ) where
  function : CappedCylinder (U:Set P)→ℝ
  data : OriginalMorseData U function f₀ f₁
  support : Set (CappedCylinder (U:Set P))
  compact : IsCompact support
  support_in_band : support⊆g ⁻¹' Ioo a b
  support_interior : ∀x∈support,nativeModel.IsInteriorPoint x
  outside : EqOn function g supportᶜ
  modified : ModifiedWithin g a b function
  critical : ∀x, IsCriticalPointAt nativeModel function x ↔ IsCriticalPointAt nativeModel g x
  index : ∀x, IsCriticalPointAt nativeModel g x →
    morseIndex nativeModel function x=morseIndex nativeModel g x
  other_critical_values : ∀x,IsCriticalPointAt nativeModel g x→x≠p→function x=g x
  moved : function p≠g p
  lower : ℝ
  upper : ℝ
  point_in_window : function p∈Ioo lower upper
  window_in_band : Icc lower upper⊆Ioo a b
  only_critical : ∀x,function x∈Icc lower upper→IsCriticalPointAt nativeModel function x→x=p
  lower_regular : RegularAt (g:=function) (f₀:=f₀) (f₁:=f₁) lower
  upper_regular : RegularAt (g:=function) (f₀:=f₀) (f₁:=f₁) upper
  bottom_regular : ∀x:P,f₀ x∈Icc lower upper→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x
  top_regular : ∀x:U,f₁ x∈Icc lower upper→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x
  neighborhood : data.neighborhood=D₀.neighborhood
  bottom_neighborhood : data.bottom_neighborhood=D₀.bottom_neighborhood\support
  top_neighborhood : data.top_neighborhood=D₀.top_neighborhood\support

/-- A selected original native critical point can actually be moved off ALL
original three-stratum critical values in its band. A new genuine isolated
closed window, including its center, is then boundary regular. All desired
functions, supports, windows and regularity assertions are outputs. -/
theorem exists_isolated_native_critical_shift
    (D₀ : OriginalMorseData U g f₀ f₁)
    (p : CappedCylinder (U:Set P)) (hpcrit : IsCriticalPointAt nativeModel g p)
    {a b : ℝ} (hp : g p∈Ioo a b) :
    Nonempty (IsolatedNativeShift D₀ p a b) := by
  have hfinite := badValues_locally_finite U g f₀ f₁ D₀.proper D₀.finite
    D₀.bottom_smooth D₀.bottom_proper D₀.bottom_morse
    D₀.top_smooth D₀.top_proper D₀.top_morse a b
  obtain ⟨g',D',K,hK,hband,hInt,heq,hm,hcrit,hindex,hothers,havoid,hN,hBN,hTN⟩ :=
    exists_actual_shift_avoiding_finite_with_support D₀ p hpcrit hp hfinite
  let c := g' p
  have hc : c∈Ioo a b := hm.mapsTo hp
  have hca : 0<c-a := sub_pos.mpr hc.1
  have hbc : 0<b-c := sub_pos.mpr hc.2
  have hcreg : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) c := by
    apply (regularAt_iff_not_bad c).mpr
    intro hbad
    exact havoid ⟨hbad,Ioo_subset_Icc_self hc⟩
  have honly (x:CappedCylinder (U:Set P))
      (hx:IsCriticalPointAt nativeModel g' x) (hvalue:g' x=c) : x=p := by
    by_contra hxp
    have hxold := (hcrit x).mp hx
    have hkeep := hothers x hxold hxp
    exact hcreg.1 x (hkeep.symm.trans hvalue) hxold
  have hmoved : c≠g p := by
    intro h
    exact hcreg.1 p h.symm hpcrit
  obtain ⟨δ,hδ,_hδone,hgap⟩ := exists_original_morse_punctured_gap D' c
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
  have hbottom (x:P) (hx:f₀ x∈Icc (c-r) (c+r)) :
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x := by
    by_cases he : f₀ x=c
    · exact hcreg.2.1 x he
    · exact (hgap (f₀ x) (hdist _ hx) he).2.1 x rfl
  have htop (x:U) (hx:f₁ x∈Icc (c-r) (c+r)) :
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x := by
    by_cases he : f₁ x=c
    · exact hcreg.2.2 x he
    · exact (hgap (f₁ x) (hdist _ hx) he).2.2 x rfl
  refine ⟨{
    function:=g',data:=D',support:=K,compact:=hK,support_in_band:=hband,
    support_interior:=hInt,outside:=heq,modified:=hm,critical:=hcrit,index:=hindex,
    other_critical_values:=hothers,moved:=hmoved,lower:=c-r,upper:=c+r,
    point_in_window:=by change c-r<c ∧ c<c+r; constructor <;> linarith
    window_in_band:=?_,only_critical:=?_,lower_regular:=?_,upper_regular:=?_,
    bottom_regular:=hbottom,top_regular:=htop,neighborhood:=hN,
    bottom_neighborhood:=hBN,top_neighborhood:=hTN }⟩
  · intro t ht
    constructor <;> linarith [ht.1,ht.2]
  · intro x hx hcx
    by_cases he : g' x=c
    · exact honly x hcx he
    · exact False.elim ((hgap (g' x) (hdist _ hx) he).1 x rfl hcx)
  · exact hgap (c-r) (hdist _ ⟨le_rfl,by linarith⟩) (by linarith)
  · exact hgap (c+r) (hdist _ ⟨by linarith,le_rfl⟩) (by linarith)

end Poincare4D.NativeBoundaryValueAvoidance
