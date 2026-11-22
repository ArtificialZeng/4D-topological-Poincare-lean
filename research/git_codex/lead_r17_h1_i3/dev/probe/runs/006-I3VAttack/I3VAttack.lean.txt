import I3CConclusion6
import I3USettledSide
import I3UHalfIsolation
import I3UHalfUpdate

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

/-! ## Attack on `I3U.LinkedHalfCutUpdateLeaf`: compiled facts (TRUTH.md) -/

/-- Test 1. A boundary cut forces positive complexity, so the leaf never has
to produce a state of complexity below zero. -/
theorem boundaryCut_complexity_pos {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (C : BoundaryCut S.geometry) : 0 < S.complexity :=
  boundary_cut_forces_positive_complexity S C

/-- Test 3. A boundary cut has no endpoint at an end of the parameter interval,
and `C.a = C.d` is excluded by `C.ordered`. -/
theorem boundaryCut_endpoints_interior {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCut E) : 0 < C.a ∧ C.a < C.d ∧ C.d < 1 :=
  ⟨(boundary_cut_strictly_between_tips C).1, C.ordered, (boundary_cut_strictly_between_tips C).2⟩

/-- The count-zero presentation of a tail all of whose relative paths have
side representatives. -/
def emptyPresentation {Y : Set (W U)} (h : SideRepresentatives Y) : Presentation Y where
  count := 0
  mark := Fin.elim0
  spans s p q γ := by
    obtain ⟨δ, hδ⟩ := h s p q γ
    exact RelativeWord.hom (RelativeWord.ofSide δ) hδ.symm

/-- The exchange geometry with no disks on such a tail. -/
def emptyGeometry (B : Set (W U)) {Y : Set (W U)} (NY : NeatFrontier U Y)
    (h : SideRepresentatives Y) : ExchangeGeometry B NY where
  presentation := emptyPresentation h
  V i := Fin.elim0 i
  openV i := Fin.elim0 i
  inV i := Fin.elim0 i
  input i := Fin.elim0 i
  disk i := Fin.elim0 i
  disjoint i := Fin.elim0 i
  boundary i := Fin.elim0 i
  retained _ i := Fin.elim0 i

instance emptyGeometry_components_isEmpty (B : Set (W U)) {Y : Set (W U)}
    (NY : NeatFrontier U Y) (h : SideRepresentatives Y) :
    IsEmpty (emptyGeometry B NY h).Components :=
  ⟨fun x => Fin.elim0 x.1⟩

/-- The exchange state with no disks. -/
def emptyState (B : Set (W U)) (n : ℕ) {Y : Set (W U)} (NY : NeatFrontier U Y)
    (hInv : InvUpTo 2 n Y) (h : SideRepresentatives Y) : ExchangeState B n NY where
  inv := hInv
  geometry := emptyGeometry B NY h
  finite_contours := inferInstance

theorem emptyState_complexity (B : Set (W U)) (n : ℕ) {Y : Set (W U)} (NY : NeatFrontier U Y)
    (hInv : InvUpTo 2 n Y) (h : SideRepresentatives Y) :
    (emptyState B n NY hInv h).complexity = 0 := by
  unfold ExchangeState.complexity
  exact @Nat.card_of_isEmpty _ (emptyGeometry_components_isEmpty B NY h)

theorem emptyState_markedReads (B : Set (W U)) (n : ℕ) {Y : Set (W U)} (NY : NeatFrontier U Y)
    (hInv : InvUpTo 2 n Y) (h : SideRepresentatives Y) :
    ExchangeGeometry.MarkedReads (emptyState B n NY hInv h).geometry :=
  fun i => Fin.elim0 i

/-- A tail carries a linked exchange state of complexity zero exactly when it
is settled. -/
theorem settled_iff_zero_linked_state (B : Set (W U)) (n : ℕ) {Y : Set (W U)}
    (NY : NeatFrontier U Y) :
    SettledExchange n Y ↔
      ∃ S : ExchangeState B n NY, S.complexity = 0 ∧ ExchangeGeometry.MarkedReads S.geometry := by
  constructor
  · intro h
    exact ⟨emptyState B n NY h.1 (settled_exchange_supplies_side_representatives h),
      emptyState_complexity _ _ _ _ _, emptyState_markedReads _ _ _ _ _⟩
  · rintro ⟨S, hS, _⟩
    exact exchange_state_settled_of_zero S hS

/-- Test 4 (usefulness). Every half exchange of the band has a result with
`InvUpTo 2`; it is supplied by `handleNeatTargetR2_holds` and the I4
preservation theorem. -/
theorem half_exchange_has_admissible_result (R : OriginalRealization U) (m b n : ℕ)
    {X : Set (W U)} {N : NeatFrontier U X} (hInv : InvUpTo 2 n X)
    (M : HalfExchange (H1.band R m b) N) : ∃ r : M.Result, InvUpTo 2 n r.tail := by
  obtain ⟨r⟩ := M.result_nonempty
  exact ⟨r, M.invUpTo_two R m b n r hInv⟩

theorem interior_exchange_has_admissible_result (R : OriginalRealization U) (m b n : ℕ)
    {X : Set (W U)} {N : NeatFrontier U X} (hInv : InvUpTo 2 n X)
    (M : InteriorExchange (H1.band R m b) N) : ∃ r : M.Result, InvUpTo 2 n r.tail := by
  obtain ⟨r⟩ := M.result_nonempty
  exact ⟨r, M.invUpTo_two R m b n r hInv⟩

/-- Test 4. The leaf is not satisfied by empty result quantifiers: on every
input it yields an actual linked state of strictly smaller complexity. -/
theorem linked_half_update_yields_state (R : OriginalRealization U)
    (h : LinkedHalfCutUpdateLeaf R) (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N) (hLink : ExchangeGeometry.MarkedReads S.geometry)
    (C : BoundaryCut S.geometry) :
    ∃ (Y : Set (W U)) (NY : NeatFrontier U Y) (S' : ExchangeState (H1.band R m b) n NY),
      S'.complexity < S.complexity ∧ ExchangeGeometry.MarkedReads S'.geometry := by
  obtain ⟨M, _, _, hM⟩ := h m b n X N S hLink C
  obtain ⟨r, hr⟩ := half_exchange_has_admissible_result R m b n S.inv M
  obtain ⟨E', i, D, M', _, _, hM'⟩ := hM r hr
  obtain ⟨r', hr'⟩ := interior_exchange_has_admissible_result R m b n hr M'
  obtain ⟨S', h1, h2⟩ := hM' r' hr'
  exact ⟨_, _, S', h1, h2⟩

/-- Test 1/2. At complexity one the leaf's instance is EQUIVALENT to the purely
topological statement that every two-move result is settled. -/
theorem linked_update_at_one_iff (R : OriginalRealization U) (m b n : ℕ)
    (X : Set (W U)) (N : NeatFrontier U X) (S : ExchangeState (H1.band R m b) n N)
    (hOne : S.complexity = 1) (C : BoundaryCut S.geometry) :
    (∃ M : HalfExchange (H1.band R m b) N,
        M.side = (S.geometry.presentation.mark C.i).side ∧
        M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d ∧
        ∀ r : M.Result, InvUpTo 2 n r.tail →
          ∃ (E' : ExchangeGeometry (H1.band R m b) r.neat) (i : Fin E'.presentation.count)
            (D : InteriorCutCircle r.neat (E'.disk i).read)
            (M' : InteriorExchange (H1.band R m b) r.neat),
            M'.mode = M.mode ∧ M'.site.disk = (E'.disk i).read '' D.closedCut ∧
            ∀ r' : M'.Result, InvUpTo 2 n r'.tail →
              ∃ S' : ExchangeState (H1.band R m b) n r'.neat, S'.complexity < S.complexity ∧
                ExchangeGeometry.MarkedReads S'.geometry) ↔
    (∃ M : HalfExchange (H1.band R m b) N,
        M.side = (S.geometry.presentation.mark C.i).side ∧
        M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d ∧
        ∀ r : M.Result, InvUpTo 2 n r.tail →
          ∃ (E' : ExchangeGeometry (H1.band R m b) r.neat) (i : Fin E'.presentation.count)
            (D : InteriorCutCircle r.neat (E'.disk i).read)
            (M' : InteriorExchange (H1.band R m b) r.neat),
            M'.mode = M.mode ∧ M'.site.disk = (E'.disk i).read '' D.closedCut ∧
            ∀ r' : M'.Result, InvUpTo 2 n r'.tail → SettledExchange n r'.tail) := by
  constructor
  · rintro ⟨M, h1, h2, hM⟩
    refine ⟨M, h1, h2, fun r hr => ?_⟩
    obtain ⟨E', i, D, M', h3, h4, hM'⟩ := hM r hr
    refine ⟨E', i, D, M', h3, h4, fun r' hr' => ?_⟩
    obtain ⟨S', hLT, _⟩ := hM' r' hr'
    exact strictly_smaller_than_one_is_settled S S' hOne hLT
  · rintro ⟨M, h1, h2, hM⟩
    refine ⟨M, h1, h2, fun r hr => ?_⟩
    obtain ⟨E', i, D, M', h3, h4, hM'⟩ := hM r hr
    refine ⟨E', i, D, M', h3, h4, fun r' hr' => ?_⟩
    obtain ⟨S', hS', hL⟩ := (settled_iff_zero_linked_state (H1.band R m b) n r'.neat).mp (hM' r' hr')
    exact ⟨S', by omega, hL⟩

end Poincare4D.H1.Handle.I3V
