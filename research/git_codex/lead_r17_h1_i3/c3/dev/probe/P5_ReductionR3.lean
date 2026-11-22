import I3WCocoreRetract
import I3VReductionR2
import I3UInteriorRebase

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U I3V

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Repaired leaf `LinkedHalfCutUpdateLeafR3` (READY FOR ADOPTION, rule 3.5) -/

/-- Repaired two-move half-cut update leaf (revision 3):
1. Drops the unused intermediate `E' : ExchangeGeometry (H1.band R m b) r.neat` whose
   demands refuted `I3V.LinkedHalfCutUpdateLeafR2` at complexity 1 (`I3WAttackR2`).
2. Carries the band-containment invariant `frontier X ⊆ H1.band R m b` (supplied by
   `TerminalRouting` / `i3GeometryW` and preserved by every move with `closure window ⊆ band`),
   which guarantees `trace M.mode X r.tail ⊆ H1.band R m b` for every opaque `r : M.Result`. -/
def LinkedHalfCutUpdateLeafR3 (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), ExchangeGeometry.MarkedReads S.geometry →
    frontier X ⊆ H1.band R m b →
    ∀ C : BoundaryCutR2 S.geometry,
      ∃ M : HalfExchange (H1.band R m b) N,
        M.side = (S.geometry.presentation.mark C.i).side ∧
        M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d ∧
        closure M.window ⊆ H1.band R m b ∧
        ∀ r : M.Result, InvUpTo 2 n r.tail →
          ∃ M' : InteriorExchange (H1.band R m b) r.neat,
            M'.mode = M.mode ∧
            closure M'.window ⊆ H1.band R m b ∧
            ∀ r' : M'.Result, InvUpTo 2 n r'.tail →
              ∃ S' : ExchangeState (H1.band R m b) n r'.neat, S'.complexity < S.complexity ∧
                ExchangeGeometry.MarkedReads S'.geometry

theorem frontier_subset_band_of_levels (R : OriginalRealization U) {m h b : ℕ}
    (hb : h < b) {X : Set (W U)} (hX : IsClosed X)
    (hDeep : X ⊆ {x | R.inputs.level (m + 1) < R.function x})
    (hHigh : {x | R.inputs.level h ≤ R.function x} ⊆ X) :
    frontier X ⊆ H1.band R m b := by
  have hMono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ fun k => (R.inputs.lower k).trans (R.inputs.upper k)
  intro x hx
  have hxX : x ∈ X := hX.frontier_subset hx
  have hLo : R.inputs.level m < R.function x :=
    (hMono (Nat.lt_succ_self m)).trans (hDeep hxX)
  have hHi : R.function x < R.inputs.level b := by
    have hOpen : IsOpen {y : W U | R.inputs.level h < R.function y} :=
      isOpen_lt continuous_const R.data.smooth.continuous
    have hSub : {y : W U | R.inputs.level h < R.function y} ⊆ interior X :=
      interior_maximal (fun _ hy => hHigh (show R.inputs.level h ≤ _ from le_of_lt hy)) hOpen
    have hLe : R.function x ≤ R.inputs.level h := not_lt.mp fun hlt => hx.2 (hSub hlt)
    exact hLe.trans_lt (hMono hb)
  exact ⟨hLo, hHi⟩

private theorem interior_step_preserves_frontier_band (R : OriginalRealization U)
    (m b n : ℕ) {Y : Set (W U)} {NY : NeatFrontier U Y}
    (S : ExchangeState (H1.band R m b) n NY) (hLink : ExchangeGeometry.MarkedReads S.geometry)
    (hFY : frontier Y ⊆ H1.band R m b)
    (i : Fin S.geometry.presentation.count) (C : InteriorCutCircle NY (S.geometry.disk i).read) :
    ∃ M : InteriorExchange (H1.band R m b) NY,
      ∀ r : M.Result, InvUpTo 2 n r.tail →
        ∃ T : ExchangeState (H1.band R m b) n r.neat,
          T.complexity < S.complexity ∧ ExchangeGeometry.MarkedReads T.geometry ∧
          frontier r.tail ⊆ H1.band R m b := by
  have hB := I5X.isOpen_band R m b
  obtain ⟨mode, Q, hDisk, _⟩ := interior_request_of_actual_circle_cut (S.geometry.disk i)
    (exchange_band_open R m b) (fun _ hz => (S.geometry.inV i hz).2) C
  obtain ⟨M, _, hSite, hPhys, hBoundary, hSafe, hFront⟩ :=
    isolated_signed_interior_exchange S.geometry hB i C mode Q hDisk
  have hComp : IsCompact M.site.disk := by
    rw [hSite]; exact (isCompact_closedBall (0 : Disk 2) 1).image Q.continuous
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let _ : LocallyCompactSpace (W U) := (CappedBoundary.cappedOpen U).isOpen.locallyCompactSpace
  obtain ⟨O, hO, hDO, hOM, _⟩ := exists_open_between_and_isCompact_closure hComp M.open_window M.disk_in
  let M₁ : InteriorExchange (H1.band R m b) NY :=
    { M with window := O, open_window := hO, disk_in := hDO
             band_in := subset_closure.trans (hOM.trans M.band_in) }
  have hClB : closure M₁.window ⊆ H1.band R m b := hOM.trans M.band_in
  have hClSub : closure M₁.window ⊆ closure M.window := hOM.trans subset_closure
  refine ⟨M₁, fun r hr => ?_⟩
  let rW : M.Result := widenHandleResult (subset_closure.trans hOM) r
  have hCore : M₁.site.disk = (S.geometry.disk i).read '' C.closedCut := hSite.trans hDisk
  obtain ⟨A⟩ := rebase_marked_reads_after_interior S.geometry hLink M₁ r
    (hClSub.trans hPhys) (hBoundary.mono_right hClSub)
  obtain ⟨T, hLt, hT⟩ := interior_state_of_rebased_marked_disks S hB i C M₁ r hr hCore
    (hBoundary.mono_right hClSub)
    (fun _ hx => hSafe ⟨hx.1, hClSub hx.2⟩) (hFront rW) A
  exact ⟨T, hLt, hT, frontier_subset_band_of_outside r.outside hClB hFY⟩

/-- Re-proved terminal routing consuming `LinkedHalfCutUpdateLeafR3` directly through
the existing frozen scheduler `schedule_decreasing_exchanges`. -/
theorem terminalRouting_of_linked_half_cut_updateR3 (R : OriginalRealization U)
    (hHalf : LinkedHalfCutUpdateLeafR3 R) : TerminalRouting R := by
  intro m n h b₀ hn hh X N hX hInv hDeep hHigh A hOrig
  have hCollars := disjoint_anchored_collars_of_disjoint_boundaries
    (disjoint_anchored_boundaries_of_extension R (anchoredBoundaryExtensionLeaf_holds R))
  obtain ⟨b, hb1, k, hStart0⟩ := linked_initial_of_anchored_collars_and_finite_contours R hCollars
    (anchoredContourFinitenessLeaf_holds R) m n (b₀ + 1) hInv A
    (original_disks_widen_upper_band R m b₀ (b₀ + 1) (Nat.le_succ b₀) hOrig)
  have hb : b₀ ≤ b := (Nat.le_succ b₀).trans hb1
  have hFX : frontier X ⊆ H1.band R m b :=
    frontier_subset_band_of_levels R (lt_of_le_of_lt hh (Nat.lt_of_succ_le hb1)) hX hDeep hHigh
  let State (Y : Set (W U)) (NY : NeatFrontier U Y) (j : ℕ) : Prop :=
    LinkedExchangeStateAt (H1.band R m b) n Y NY j ∧ frontier Y ⊆ H1.band R m b
  have hI : ∀ Y NY j, State Y NY j → InvUpTo 2 n Y := by
    rintro _ _ _ ⟨⟨S, _, _⟩, _⟩; exact S.inv
  have h0 : ∀ Y NY, State Y NY 0 → SettledExchange n Y := by
    rintro _ _ ⟨⟨S, hS, _⟩, _⟩; exact exchange_state_settled_of_zero S hS
  have hNext : ∀ Y NY j, State Y NY (j + 1) →
      SettledExchange n Y ∨
      InteriorExchangeProgress (B := H1.band R m b) (N := NY) State n (j + 1) ∨
      HalfExchangeProgress (B := H1.band R m b) (N := NY) State n (j + 1) := by
    rintro Y NY j ⟨⟨S, hS, hLink⟩, hFY⟩
    have hp : 0 < S.complexity := by omega
    rcases innermost_cut_or_boundaryCutR2 S hp with ⟨i, ⟨C⟩⟩ | hBound
    · obtain ⟨M, hM⟩ := interior_step_preserves_frontier_band R m b n S hLink hFY i C
      refine Or.inr (Or.inl ⟨M, fun r hr => ?_⟩)
      obtain ⟨T, hDec, hT, hFr⟩ := hM r hr
      exact ⟨T.complexity, hS ▸ hDec, ⟨T, rfl, hT⟩, hFr⟩
    · obtain ⟨C⟩ := hBound
      obtain ⟨M, _, _, hMCl, hM⟩ := hHalf m b n Y NY S hLink hFY C
      refine Or.inr (Or.inr ⟨M, fun r hr => ?_⟩)
      obtain ⟨M', hm, hM'Cl, hM'⟩ := hM r hr
      refine ⟨M', hm, fun r' hr' => ?_⟩
      obtain ⟨T, hDec, hT⟩ := hM' r' hr'
      have hFr1 : frontier r.tail ⊆ H1.band R m b := frontier_subset_band_of_outside r.outside hMCl hFY
      have hFr2 : frontier r'.tail ⊆ H1.band R m b := frontier_subset_band_of_outside r'.outside hM'Cl hFr1
      exact ⟨T.complexity, hS ▸ hDec, ⟨T, rfl, hT⟩, hFr2⟩
  have hRun := schedule_decreasing_exchanges R m b n State hI h0 hNext k X N ⟨hStart0, hFX⟩
  refine ⟨b, hb, 2 * k, ?_⟩
  simpa only [Nat.add_zero] using iter_exchange_continue (l := 0)
    (fun _ _ h => settled_exchange_terminal h) (2 * k) X N hRun

/-- Consuming reduction re-proved on `LinkedHalfCutUpdateLeafR3` (rule 3.5(b)):
exact frozen `i3GeometryW R`. -/
theorem i3GeometryW_of_linked_half_cut_updateR3 (R : OriginalRealization U)
    (hHalf : LinkedHalfCutUpdateLeafR3 R) : i3GeometryW R :=
  i3GeometryW_of_terminalRouting R
    (finitePresentation_of_loopPresentation R (finiteLoopPresentationLeaf_holds R))
    (terminalRouting_of_linked_half_cut_updateR3 R hHalf)
    interiorTwoBatchEffectLeaf_holds

/-- Non-vacuity on the actual initial singleton linked state (rule 3.5(a)):
supplies `frontier X ⊆ H1.band R m b` together with a genuine `BoundaryCutR2`. -/
theorem actual_initial_singleton_supplies_cutR3 {R : OriginalRealization U}
    {m h b n : ℕ} (hb : h < b) {X : Set (W U)} {N : NeatFrontier U X} {A : Presentation X}
    (hX : IsClosed X) (hDeep : X ⊆ {x | R.inputs.level (m + 1) < R.function x})
    (hHigh : {x | R.inputs.level h ≤ R.function x} ⊆ X)
    (hA : OriginalDisks R m b A) (hOne : A.count = 1) (hInv : InvUpTo 2 n X) :
    ∃ S : ExchangeState (H1.band R m b) n N,
      S.geometry.presentation = A ∧ S.geometry.presentation.count = 1 ∧
      ExchangeGeometry.MarkedReads S.geometry ∧ frontier X ⊆ H1.band R m b ∧
      (0 < S.complexity →
        (∀ i (C : contourComponents N (S.geometry.disk i).read), ¬ C.val ⊆ cutBall) →
        Nonempty (BoundaryCutR2 S.geometry)) := by
  obtain ⟨S, hP, hC, hL, _, hCut⟩ := actual_initial_singleton_supplies_cutR2 hA hOne hInv
  exact ⟨S, hP, hC, hL, frontier_subset_band_of_levels R hb hX hDeep hHigh, hCut⟩

/-- Non-vacuity of the quantifiers in `LinkedHalfCutUpdateLeafR3`: every input yields
an actual two-move admissible outcome with strictly smaller complexity and frontier in band. -/
theorem linked_half_updateR3_yields_state (R : OriginalRealization U)
    (h : LinkedHalfCutUpdateLeafR3 R) (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N) (hLink : ExchangeGeometry.MarkedReads S.geometry)
    (hFX : frontier X ⊆ H1.band R m b) (C : BoundaryCutR2 S.geometry) :
    ∃ (Y : Set (W U)) (NY : NeatFrontier U Y) (S' : ExchangeState (H1.band R m b) n NY),
      S'.complexity < S.complexity ∧ ExchangeGeometry.MarkedReads S'.geometry ∧
      frontier Y ⊆ H1.band R m b := by
  obtain ⟨M, _, _, hMCl, hM⟩ := h m b n X N S hLink hFX C
  obtain ⟨r, hr⟩ := half_exchange_has_admissible_result R m b n S.inv M
  obtain ⟨M', _, hM'Cl, hM'⟩ := hM r hr
  obtain ⟨r', hr'⟩ := interior_exchange_has_admissible_result R m b n hr M'
  obtain ⟨S', h1, h2⟩ := hM' r' hr'
  have hFr1 := frontier_subset_band_of_outside r.outside hMCl hFX
  have hFr2 := frontier_subset_band_of_outside r'.outside hM'Cl hFr1
  exact ⟨_, _, S', h1, h2, hFr2⟩

end Poincare4D.H1.Handle.I3W
