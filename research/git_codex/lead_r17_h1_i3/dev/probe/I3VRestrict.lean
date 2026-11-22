import I3VAttack

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3V

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Dropping redundant disks from a linked state

A step of the route proposed in HANDOFF.md: after the same-mode interior move, the auxiliary
disk of the intermediate state is dropped, because its mark is spanned by the remaining marks.
The retained implication of the restricted geometry comes from the link alone. -/

/-- The sub-presentation on the indices `e`, when those marks still span. -/
def restrictPresentation {X : Set (W U)} (A : Presentation X) {m : ℕ} (e : Fin m → Fin A.count)
    (hSpan : ∀ (s : Side) (p q : SidePart s X) (γ : Path (intoTail s X p) (intoTail s X q)),
      RelativeWord (fun k => A.mark (e k)) s γ) : Presentation X where
  count := m
  mark k := A.mark (e k)
  spans := hSpan

/-- The geometry keeping only the disks indexed by an injective `e`. -/
def restrictGeometry {B X : Set (W U)} {N : NeatFrontier U X} (E : ExchangeGeometry B N)
    (hLink : ExchangeGeometry.MarkedReads E) {m : ℕ} (e : Fin m → Fin E.presentation.count)
    (he : Injective e)
    (hSpan : ∀ (s : Side) (p q : SidePart s X) (γ : Path (intoTail s X p) (intoTail s X q)),
      RelativeWord (fun k => E.presentation.mark (e k)) s γ) : ExchangeGeometry B N where
  presentation := restrictPresentation E.presentation e hSpan
  V k := E.V (e k)
  openV k := E.openV (e k)
  inV k := E.inV (e k)
  input k := E.input (e k)
  disk k := E.disk (e k)
  disjoint k k' hk := E.disjoint (fun h => hk (he h))
  boundary k := E.boundary (e k)
  retained hAll k := by
    obtain ⟨C⟩ := hLink (e k)
    obtain ⟨δ, hδ⟩ := retained_marked_read_relation C (E.boundary (e k))
      (E.disk (e k)).smooth.continuousOn (hAll k)
    exact ⟨δ, hδ⟩

theorem restrictGeometry_markedReads {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (hLink : ExchangeGeometry.MarkedReads E) {m : ℕ}
    (e : Fin m → Fin E.presentation.count) (he : Injective e)
    (hSpan : ∀ (s : Side) (p q : SidePart s X) (γ : Path (intoTail s X p) (intoTail s X q)),
      RelativeWord (fun k => E.presentation.mark (e k)) s γ) :
    ExchangeGeometry.MarkedReads (restrictGeometry E hLink e he hSpan) := by
  intro k
  obtain ⟨C⟩ := hLink (e k)
  refine ⟨?_⟩
  exact
    { p := C.p
      q := C.q
      left := C.left
      right := C.right
      left_mem := C.left_mem
      right_mem := C.right_mem
      lower := C.lower
      read_lower := C.read_lower
      compare := C.compare
      compare_mem := C.compare_mem }

/-- The component map of the restriction into the original components. -/
def restrictComponents {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (hLink : ExchangeGeometry.MarkedReads E) {m : ℕ}
    (e : Fin m → Fin E.presentation.count) (he : Injective e)
    (hSpan : ∀ (s : Side) (p q : SidePart s X) (γ : Path (intoTail s X p) (intoTail s X q)),
      RelativeWord (fun k => E.presentation.mark (e k)) s γ) :
    (restrictGeometry E hLink e he hSpan).Components → E.Components :=
  fun c => ⟨e c.1, c.2⟩

theorem restrictComponents_injective {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (hLink : ExchangeGeometry.MarkedReads E) {m : ℕ}
    (e : Fin m → Fin E.presentation.count) (he : Injective e)
    (hSpan : ∀ (s : Side) (p q : SidePart s X) (γ : Path (intoTail s X p) (intoTail s X q)),
      RelativeWord (fun k => E.presentation.mark (e k)) s γ) :
    Injective (restrictComponents E hLink e he hSpan) := by
  rintro ⟨k, c⟩ ⟨k', c'⟩ h
  have h1 : e k = e k' := congrArg Sigma.fst h
  have hk : k = k' := he h1
  subst hk
  have h2 := (Sigma.mk.inj_iff.mp h).2
  have h3 : c = c' := eq_of_heq h2
  rw [h3]

/-- Dropping every disk outside the range of `e` gives a linked state; if a dropped
disk crosses the frontier, the complexity strictly decreases. -/
theorem linked_state_restrict {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (hLink : ExchangeGeometry.MarkedReads S.geometry) {m : ℕ}
    (e : Fin m → Fin S.geometry.presentation.count) (he : Injective e)
    (hSpan : ∀ (s : Side) (p q : SidePart s X) (γ : Path (intoTail s X p) (intoTail s X q)),
      RelativeWord (fun k => S.geometry.presentation.mark (e k)) s γ) :
    ∃ S' : ExchangeState B n N, S'.complexity ≤ S.complexity ∧
      ExchangeGeometry.MarkedReads S'.geometry ∧
      (∀ j, j ∉ range e → (diskFrontierPreimage N (S.geometry.disk j).read).Nonempty →
        S'.complexity < S.complexity) := by
  let F := restrictComponents S.geometry hLink e he hSpan
  have hF : Injective F := restrictComponents_injective S.geometry hLink e he hSpan
  have : Finite S.geometry.Components := S.finite_contours
  have hFin : Finite (restrictGeometry S.geometry hLink e he hSpan).Components :=
    Finite.of_injective F hF
  let S' : ExchangeState B n N :=
    { inv := S.inv, geometry := restrictGeometry S.geometry hLink e he hSpan,
      finite_contours := hFin }
  refine ⟨S', ?_, restrictGeometry_markedReads S.geometry hLink e he hSpan, ?_⟩
  · exact Nat.card_le_card_of_injective F hF
  · rintro j hj ⟨z, hz⟩
    let _ := Fintype.ofFinite S.geometry.Components
    let _ := Fintype.ofFinite (restrictGeometry S.geometry hLink e he hSpan).Components
    change Nat.card (restrictGeometry S.geometry hLink e he hSpan).Components <
      Nat.card S.geometry.Components
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Fintype.card_lt_of_injective_not_surjective F hF ?_
    intro hSurj
    obtain ⟨c, hc⟩ := hSurj ⟨j, ⟨_, z, hz, rfl⟩⟩
    exact hj ⟨c.1, congrArg Sigma.fst hc⟩

end Poincare4D.H1.Handle.I3V
