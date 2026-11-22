import I3VBoundaryCutR2
import I3UActualLinkedInitial
import I3CConclusion6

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

/-! ## Selection of `BoundaryCutR2`, repaired leaf `LinkedHalfCutUpdateLeafR2`,
non-vacuity on the actual initial state, and re-proved reduction to `i3GeometryW`. -/

private theorem contours_are_disjoint_R2 {X : Set (W U)} {N : NeatFrontier U X}
    {f : Disk 2 → W U} :
    Pairwise (fun C D : contourComponents N f => Disjoint C.val D.val) := by
  intro C D hCD
  obtain ⟨x, _, hC⟩ := C.property
  obtain ⟨y, _, hD⟩ := D.property
  rw [disjoint_left, hC, hD]
  intro z hzx hzy
  apply hCD
  apply Subtype.ext
  rw [hC, hD]
  exact (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm

/-- Select a genuine `BoundaryCutR2` from a disk with at least one contour and no
contour contained wholly in the open disk. -/
theorem actual_crosscut_selection_R2 {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (i : Fin S.geometry.presentation.count)
    (hZ : (diskFrontierPreimage N (S.geometry.disk i).read).Nonempty)
    (hBoundary : ∀ C : contourComponents N (S.geometry.disk i).read, ¬ C.val ⊆ cutBall) :
    Nonempty (BoundaryCutR2 S.geometry) := by
  classical
  let E := S.geometry
  let L := diskFrontierPreimage N (E.disk i).read
  let T := contourComponents N (E.disk i).read
  have : Finite E.Components := S.finite_contours
  have : Finite T := Finite.of_injective (fun C : T => (⟨i, C⟩ : E.Components))
    (fun _ _ h => by cases h; rfl)
  let : Fintype T := Fintype.ofFinite T
  have hArcs (C : T) : ∃ A : UpperCutArc actualUpperEdge, range A.curve = C.val := by
    obtain ⟨p, hp, hC⟩ := C.property
    obtain ⟨z, hzC, hzB⟩ := Set.not_subset.mp (hBoundary C)
    have hzComp : z ∈ connectedComponentIn L p := hC ▸ hzC
    have hz := connectedComponentIn_subset L p hzComp
    have hzS : z ∈ cutCircle := by
      apply mem_sphere_zero_iff_norm.mpr
      exact le_antisymm (mem_closedBall_zero_iff.mp hz.1)
        (le_of_not_gt fun h => hzB (mem_ball_zero_iff.mpr h))
    obtain ⟨α, hα, hαR, hα0, hα1, hαI⟩ :=
      actual_contour_component_arc (E.disk i) (E.boundary i) hz hzS
    have hRange : range α = C.val := hαR.trans ((connectedComponentIn_eq hzComp).symm.trans hC.symm)
    obtain ⟨A, hA⟩ := order_actual_contour_arc (E.boundary i) hα
      (hRange.symm ▸ (hC.symm ▸ connectedComponentIn_subset L p)) hα0 hα1 hαI
    exact ⟨A, hA.trans hRange⟩
  choose A hA using hArcs
  let e := Fintype.equivFin T
  let C (j : Fin (Fintype.card T)) := A (e.symm j)
  obtain ⟨p, hp⟩ := hZ
  let t₀ : T := ⟨_, p, hp, rfl⟩
  have hk : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨t₀⟩
  apply boundaryCutR2_of_complete_arcs E i hk C
  · intro j l h
    change Disjoint (range (A (e.symm j)).curve) (range (A (e.symm l)).curve)
    rw [hA, hA]
    exact contours_are_disjoint_R2 (fun he => h (e.symm.injective he))
  · apply Subset.antisymm
    · intro z hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      change z ∈ range (A (e.symm j)).curve at hj
      rw [hA] at hj
      obtain ⟨x, _, h⟩ := (e.symm j).property
      exact connectedComponentIn_subset L x (h ▸ hj)
    · intro z hz
      let t : T := ⟨_, z, hz, rfl⟩
      refine mem_iUnion.mpr ⟨e t, ?_⟩
      change z ∈ range (A (e.symm (e t))).curve
      rw [e.symm_apply_apply, hA]
      exact mem_connectedComponentIn hz

/-- Every positive-complexity exchange state carries either an `InteriorCutCircle`
or a genuine innermost `BoundaryCutR2`. -/
theorem innermost_cut_or_boundaryCutR2 {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (hPos : 0 < S.complexity) :
    (∃ i : Fin S.geometry.presentation.count,
      Nonempty (InteriorCutCircle N (S.geometry.disk i).read)) ∨
      Nonempty (BoundaryCutR2 S.geometry) := by
  classical
  by_cases hC : ∃ (i : Fin S.geometry.presentation.count)
      (C : contourComponents N (S.geometry.disk i).read), C.val ⊆ cutBall
  · obtain ⟨i, C, hCi⟩ := hC
    have : Finite S.geometry.Components := S.finite_contours
    have : Finite (contourComponents N (S.geometry.disk i).read) :=
      Finite.of_injective (fun D => (⟨i, D⟩ : S.geometry.Components)) (fun _ _ h => by cases h; rfl)
    exact Or.inl ⟨i, innermost_circle_when_some_component_is_interior (S.geometry.disk i) ⟨C, hCi⟩⟩
  · have hNE : Nonempty S.geometry.Components := (Nat.card_pos_iff.mp hPos).1
    obtain ⟨⟨i, C⟩⟩ := hNE
    obtain ⟨p, hp, _⟩ := C.property
    exact Or.inr (actual_crosscut_selection_R2 S i ⟨p, hp⟩ (fun D e => hC ⟨i, D, e⟩))

/-- Repaired two-move half-cut update leaf (revision 2): quantifies over genuine
innermost `BoundaryCutR2` cuts whose carrier is the closed Jordan cap of
`range edge ∪ range curved`, excluding degenerate carriers whose open Jordan
interior encloses additional contours. -/
def LinkedHalfCutUpdateLeafR2 (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), ExchangeGeometry.MarkedReads S.geometry →
    ∀ C : BoundaryCutR2 S.geometry,
      ∃ M : HalfExchange (H1.band R m b) N,
        M.side = (S.geometry.presentation.mark C.i).side ∧
        M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d ∧
        ∀ r : M.Result, InvUpTo 2 n r.tail →
          ∃ (E' : ExchangeGeometry (H1.band R m b) r.neat) (i : Fin E'.presentation.count)
            (D : InteriorCutCircle r.neat (E'.disk i).read)
            (M' : InteriorExchange (H1.band R m b) r.neat),
            M'.mode = M.mode ∧ M'.site.disk = (E'.disk i).read '' D.closedCut ∧
            ∀ r' : M'.Result, InvUpTo 2 n r'.tail →
              ∃ S' : ExchangeState (H1.band R m b) n r'.neat, S'.complexity < S.complexity ∧
                ExchangeGeometry.MarkedReads S'.geometry

theorem linkedHalfCutUpdateR2_of_old (R : OriginalRealization U)
    (h : I3U.LinkedHalfCutUpdateLeaf R) : LinkedHalfCutUpdateLeafR2 R :=
  fun m b n X N S hLink C => h m b n X N S hLink C.toBoundaryCut

/-- Re-proved terminal routing consuming `LinkedHalfCutUpdateLeafR2` directly through
the existing frozen scheduler `schedule_decreasing_exchanges`. -/
theorem terminalRouting_of_linked_half_cut_updateR2 (R : OriginalRealization U)
    (hHalf : LinkedHalfCutUpdateLeafR2 R) : TerminalRouting R := by
  intro m n h b₀ hn hh X N hX hInv hDeep hHigh A hOrig
  have hCollars := disjoint_anchored_collars_of_disjoint_boundaries
    (disjoint_anchored_boundaries_of_extension R (anchoredBoundaryExtensionLeaf_holds R))
  obtain ⟨b, hb, k, hStart⟩ := linked_initial_of_anchored_collars_and_finite_contours R hCollars
    (anchoredContourFinitenessLeaf_holds R) m n b₀ hInv A hOrig
  let State := LinkedExchangeStateAt (H1.band R m b) n
  have hI : ∀ Y NY j, State Y NY j → InvUpTo 2 n Y := by
    rintro _ _ _ ⟨S, _, _⟩
    exact S.inv
  have h0 : ∀ Y NY, State Y NY 0 → SettledExchange n Y := by
    rintro _ _ ⟨S, hS, _⟩
    exact exchange_state_settled_of_zero S hS
  have hNext : ∀ Y NY j, State Y NY (j + 1) →
      SettledExchange n Y ∨
      InteriorExchangeProgress (B := H1.band R m b) (N := NY) State n (j + 1) ∨
      HalfExchangeProgress (B := H1.band R m b) (N := NY) State n (j + 1) := by
    rintro Y NY j ⟨S, hS, hLink⟩
    have hp : 0 < S.complexity := by omega
    rcases innermost_cut_or_boundaryCutR2 S hp with ⟨i, ⟨C⟩⟩ | hBound
    · obtain ⟨mode, Q, hDisk, _⟩ := interior_request_of_actual_circle_cut (S.geometry.disk i)
        (exchange_band_open R m b) (fun _ hz => (S.geometry.inV i hz).2) C
      obtain ⟨M, _, _, hM⟩ := linkedInteriorCutUpdateLeaf_holds R m b n Y NY S hLink i C mode Q hDisk
      refine Or.inr (Or.inl ⟨M, fun r hr => ?_⟩)
      obtain ⟨T, hDec, hT⟩ := hM r hr
      exact ⟨T.complexity, hS ▸ hDec, T, rfl, hT⟩
    · obtain ⟨C⟩ := hBound
      obtain ⟨M, _, _, hM⟩ := hHalf m b n Y NY S hLink C
      refine Or.inr (Or.inr ⟨M, fun r hr => ?_⟩)
      obtain ⟨_, _, _, M', hm, _, hM'⟩ := hM r hr
      refine ⟨M', hm, fun r' hr' => ?_⟩
      obtain ⟨T, hDec, hT⟩ := hM' r' hr'
      exact ⟨T.complexity, hS ▸ hDec, T, rfl, hT⟩
  have hRun := schedule_decreasing_exchanges R m b n State hI h0 hNext k X N hStart
  refine ⟨b, hb, 2 * k, ?_⟩
  simpa only [Nat.add_zero] using iter_exchange_continue (l := 0)
    (fun _ _ h => settled_exchange_terminal h) (2 * k) X N hRun

/-- Consuming reduction re-proved on `LinkedHalfCutUpdateLeafR2` (T2b item 3):
the frozen `i3GeometryW` follows directly from `LinkedHalfCutUpdateLeafR2`. -/
theorem i3GeometryW_of_linked_half_cut_updateR2 (R : OriginalRealization U)
    (hHalf : LinkedHalfCutUpdateLeafR2 R) : i3GeometryW R :=
  i3GeometryW_of_terminalRouting R
    (finitePresentation_of_loopPresentation R (finiteLoopPresentationLeaf_holds R))
    (terminalRouting_of_linked_half_cut_updateR2 R hHalf)
    interiorTwoBatchEffectLeaf_holds

/-- Non-vacuity on the actual initial singleton linked state (`original_singleton_produces_initial_linked_state`):
any positive-complexity initial linked state without purely interior contours supplies an
actual `BoundaryCutR2` input to `LinkedHalfCutUpdateLeafR2`. -/
theorem actual_initial_singleton_supplies_cutR2 {R : OriginalRealization U}
    {m b n : ℕ} {X : Set (W U)} {N : NeatFrontier U X} {A : Presentation X}
    (hA : OriginalDisks R m b A) (hOne : A.count = 1) (hInv : InvUpTo 2 n X) :
    ∃ S : ExchangeState (H1.band R m b) n N,
      S.geometry.presentation = A ∧ S.geometry.presentation.count = 1 ∧
      ExchangeGeometry.MarkedReads S.geometry ∧
      (0 < S.complexity →
        (∃ i : Fin S.geometry.presentation.count,
          Nonempty (InteriorCutCircle N (S.geometry.disk i).read)) ∨
        Nonempty (BoundaryCutR2 S.geometry)) ∧
      (0 < S.complexity →
        (∀ i (C : contourComponents N (S.geometry.disk i).read), ¬ C.val ⊆ cutBall) →
        Nonempty (BoundaryCutR2 S.geometry)) := by
  obtain ⟨S, hP, hC, hL⟩ := original_singleton_produces_initial_linked_state hA hOne hInv
  refine ⟨S, hP, hC, hL, fun hp => innermost_cut_or_boundaryCutR2 S hp, fun hp hNo => ?_⟩
  have hNE : Nonempty S.geometry.Components := (Nat.card_pos_iff.mp hp).1
  obtain ⟨⟨i, C⟩⟩ := hNE
  obtain ⟨p, hp', _⟩ := C.property
  exact actual_crosscut_selection_R2 S i ⟨p, hp'⟩ (hNo i)

/-- Non-vacuity of the quantifiers in `LinkedHalfCutUpdateLeafR2`: on every linked state
with a `BoundaryCutR2`, the leaf yields an actual two-move admissible outcome with strictly
smaller complexity. -/
theorem linked_half_updateR2_yields_state (R : OriginalRealization U)
    (h : LinkedHalfCutUpdateLeafR2 R) (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N) (hLink : ExchangeGeometry.MarkedReads S.geometry)
    (C : BoundaryCutR2 S.geometry) :
    ∃ (Y : Set (W U)) (NY : NeatFrontier U Y) (S' : ExchangeState (H1.band R m b) n NY),
      S'.complexity < S.complexity ∧ ExchangeGeometry.MarkedReads S'.geometry := by
  obtain ⟨M, _, _, hM⟩ := h m b n X N S hLink C
  obtain ⟨r, hr⟩ := half_exchange_has_admissible_result R m b n S.inv M
  obtain ⟨_, _, _, M', _, _, hM'⟩ := hM r hr
  obtain ⟨r', hr'⟩ := interior_exchange_has_admissible_result R m b n hr M'
  obtain ⟨S', h1, h2⟩ := hM' r' hr'
  exact ⟨_, _, S', h1, h2⟩

end Poincare4D.H1.Handle.I3V
