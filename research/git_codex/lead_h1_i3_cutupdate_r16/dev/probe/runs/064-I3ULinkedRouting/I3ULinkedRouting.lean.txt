import I3UHalfUpdate
import I3ULinkedInitial

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem terminalRouting_of_linked_cut_updates (R : OriginalRealization U)
    (hCollars : DisjointAnchoredCollarsLeaf R)
    (hFinite : AnchoredContourFinitenessLeaf R) (hSelect : InnermostExchangeSelectionLeaf R)
    (hInterior : LinkedInteriorCutUpdateLeaf R) (hHalf : LinkedHalfCutUpdateLeaf R) :
    TerminalRouting R := by
  intro m n h b₀ hn hh X N hX hInv hDeep hHigh A hOrig
  obtain ⟨b,hb,k,hStart⟩ :=
    linked_initial_of_anchored_collars_and_finite_contours R hCollars hFinite m n b₀ hInv A hOrig
  let State := LinkedExchangeStateAt (H1.band R m b) n
  have hI : ∀ Y NY j, State Y NY j → InvUpTo 2 n Y := by
    rintro _ _ _ ⟨S,_,_⟩
    exact S.inv
  have h0 : ∀ Y NY, State Y NY 0 → SettledExchange n Y := by
    rintro _ _ ⟨S,hS,_⟩
    exact exchange_state_settled_of_zero S hS
  have hNext : ∀ Y NY j, State Y NY (j + 1) →
      SettledExchange n Y ∨
      InteriorExchangeProgress (B := H1.band R m b) (N := NY) State n (j + 1) ∨
      HalfExchangeProgress (B := H1.band R m b) (N := NY) State n (j + 1) := by
    rintro Y NY j ⟨S,hS,hLink⟩
    have hp : 0 < S.complexity := by omega
    rcases hSelect m b n Y NY S hp with hDone | ⟨i,⟨C⟩⟩ | hCut
    · exact Or.inl hDone
    · obtain ⟨mode,Q,hDisk,_⟩ := interior_request_of_actual_circle_cut (S.geometry.disk i)
        (exchange_band_open R m b) (fun _ hz => (S.geometry.inV i hz).2) C
      obtain ⟨M,_,_,hM⟩ := hInterior m b n Y NY S hLink i C mode Q hDisk
      refine Or.inr (Or.inl ⟨M,fun r hr => ?_⟩)
      obtain ⟨T,hDec,hT⟩ := hM r hr
      exact ⟨T.complexity,hS ▸ hDec,T,rfl,hT⟩
    · obtain ⟨C⟩ := hCut
      obtain ⟨M,_,_,hM⟩ := hHalf m b n Y NY S hLink C
      refine Or.inr (Or.inr ⟨M,fun r hr => ?_⟩)
      obtain ⟨_,_,_,M',hm,_,hM'⟩ := hM r hr
      refine ⟨M',hm,fun r' hr' => ?_⟩
      obtain ⟨T,hDec,hT⟩ := hM' r' hr'
      exact ⟨T.complexity,hS ▸ hDec,T,rfl,hT⟩
  have hRun := schedule_decreasing_exchanges R m b n State hI h0 hNext k X N hStart
  refine ⟨b,hb,2*k,?_⟩
  simpa only [Nat.add_zero] using iter_exchange_continue (l := 0)
    (fun _ _ h => settled_exchange_terminal h) (2*k) X N hRun

end Poincare4D.H1.Handle.I3U
