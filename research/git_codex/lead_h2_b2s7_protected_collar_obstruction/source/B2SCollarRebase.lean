import B2SFixedCollar
import B2SCollarApproach

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U} {D : BoundaryData Z}

/-- Add all regular carrier-interior points outside the chosen closed set. -/
def expandedProtected (S : MorseState D) (A : Set (W U)) : Set (W U) :=
  D.N ∪ (interior Z.carrier ∩ (A ∪ Crit S)ᶜ)

omit [T2Space P] in
theorem expandedProtected_regular (S : MorseState D) (A : Set (W U))
    {x : W U} (hx : x ∈ expandedProtected S A ∩ Z.carrier) :
    ¬ IsCriticalPointAt nativeModel S.f x := by
  intro hc
  rcases hx.1 with hN | hnew
  · exact (S.critical_interior x hx.2 hc).2 hN
  · exact hnew.2 (Or.inr ⟨hx.2, hc⟩)

/-- Rebase the reference height and field to the original current state.
The old side tangency remains available on the entire side. -/
def expandedBoundary (S : MorseState D) (A : Set (W U)) (hA : IsClosed A) :
    BoundaryData Z := by
  have hfaces : Z.lower ∪ Z.side ∪ Z.upper ⊆ D.N := by
    rw [← Z.boundary_eq]
    exact D.faces_in
  have hside : Z.side ⊆ D.N := fun _ hx => hfaces (Or.inl (Or.inr hx))
  exact {
    base := S.f
    smooth := S.smooth
    N := expandedProtected S A
    open_N := D.open_N.union (isOpen_interior.inter
      (hA.union S.critical.isClosed).isOpen_compl)
    faces_in := D.faces_in.trans subset_union_left
    lower := fun x hx => (S.fixed (hfaces (Or.inl (Or.inl hx)))).trans (D.lower x hx)
    upper := fun x hx => (S.fixed (hfaces (Or.inr hx))).trans (D.upper x hx)
    side := fun x => (S.fixed (hside x.property)).trans (D.side x)
    regular := fun _ hx => expandedProtected_regular S A hx
    range := S.range
    Vref := S.V
    Vref_smooth := S.V_smooth
    Vref_negative := fun x hx => S.negative x hx.2 (expandedProtected_regular S A hx)
    side_tangent := by
      intro x hx
      obtain ⟨c, hc, h0, hside', he⟩ := D.side_tangent x hx
      exact ⟨c, hc, h0, hside', he.trans (S.V_fixed x (hside hx.1)).symm⟩ }

/-- The same height, field, charts and model, with empty support relative to
their own extended prescription. -/
def rebasedMorseState (S : MorseState D) (A : Set (W U)) (hA : IsClosed A) :
    MorseState (expandedBoundary S A hA) where
  f := S.f
  smooth := S.smooth
  fixed := fun _ _ => rfl
  range := S.range
  critical := S.critical
  nondegenerate := S.nondegenerate
  critical_interior := by
    intro x hx hc
    exact ⟨(S.critical_interior x hx hc).1,
      fun hn => expandedProtected_regular S A ⟨hn, hx⟩ hc⟩
  support := ⟨∅, ⟨isCompact_empty, empty_subset _⟩, fun _ _ => rfl⟩
  V := S.V
  V_smooth := S.V_smooth
  V_fixed := fun _ _ => rfl
  negative := S.negative
  chart := S.chart
  model := S.model
  joint_support := ⟨∅, ⟨isCompact_empty, empty_subset _⟩, fun _ _ => rfl, fun _ _ => rfl⟩

variable {S : MorseState D} {C : NativePair S}

/-- Keep the original strip and flow. The smaller compact witness is the
closure of the exact original trajectory. -/
def rebasedNativePair (X : OneCrossing C) :
    NativePair (rebasedMorseState S (closure (range X.gamma)) isClosed_closure) where
  p := C.p
  q := C.q
  distinct := C.distinct
  pcrit := C.pcrit
  qcrit := C.qcrit
  adjacent := C.adjacent
  a := C.a
  b := C.b
  window := C.window
  strip := C.strip
  flow := C.flow
  tube := closure (range X.gamma)
  tube_compact := crossing_closure_compact X
  tube_in := by
    intro x hx
    have hold := C.tube_in (crossing_closure_subset_tube X hx)
    refine ⟨hold.1, ?_⟩
    rintro (hN | hnew)
    · exact hold.2 hN
    · exact hnew.2 (Or.inl hx)

/-- The original transverse crossing data survive the change of collar. -/
def rebasedOneCrossing (X : OneCrossing C) : OneCrossing (rebasedNativePair X) where
  gamma := X.gamma
  orbit := X.orbit
  lower_limit := X.lower_limit
  upper_limit := X.upper_limit
  in_tube := subset_closure
  unique := X.unique
  critical_exact := X.critical_exact
  u := X.u
  v := X.v
  u_smooth := X.u_smooth
  v_smooth := X.v_smooth
  u_zero := X.u_zero
  v_zero := X.v_zero
  u_level := X.u_level
  v_level := X.v_level
  u_limit := X.u_limit
  v_limit := X.v_limit
  u_immersion := X.u_immersion
  v_immersion := X.v_immersion
  transverse := X.transverse

/-- Every supplied original crossing yields an expanded prescription
for which the frozen B2S7 output fails at that same crossing. -/
theorem expandedCollarCounterexample_holds (X : OneCrossing C) :
    ExpandedCollarCounterexample X := by
  let A := closure (range X.gamma)
  let D' := expandedBoundary S A isClosed_closure
  let S' := rebasedMorseState S A isClosed_closure
  let C' := rebasedNativePair X
  let X' := rebasedOneCrossing X
  have hp : C.p ∈ closure D'.N :=
    closure_mono (show interior Z.carrier ∩ (A ∪ Crit S)ᶜ ⊆ D'.N from subset_union_right)
      (lower_mem_closure_regular_off_orbit X)
  have hno : ¬ B2S7 D' := not_b2s7_of_protected_crossing C' X' (Or.inl hp)
  exact ⟨D', S', C', X', rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, rfl,
    rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl, rfl, rfl, hp, hno⟩

end Poincare4D.B2S
