import I3CExchangeState

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

def DGPInitialExchangeStateLeaf (R : OriginalRealization U) : Prop :=
  DGP.DiskGeneralPosition U →
  ∀ (m n h b₀ : ℕ) (_ : 0 < n) (_ : h ≤ b₀)
    (X : Set (W U)) (N : NeatFrontier U X), IsClosed X → InvUpTo 2 n X →
    X ⊆ {x | R.inputs.level (m + 1) < R.function x} →
    {x | R.inputs.level h ≤ R.function x} ⊆ X →
    ∀ A : Presentation X, OriginalDisks R m b₀ A →
      ∃ b ≥ b₀, Nonempty (ExchangeState (H1.band R m b) n N)

def DecreasingExchangeMovesLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), 0 < S.complexity →
    SettledExchange n X ∨
    InteriorExchangeProgress (B := H1.band R m b) (N := N)
      (ExchangeStateAt (H1.band R m b) n) n S.complexity ∨
    HalfExchangeProgress (B := H1.band R m b) (N := N)
      (ExchangeStateAt (H1.band R m b) n) n S.complexity

def DGPExchangeRoutingLeaf (R : OriginalRealization U) : Prop :=
  DGP.DiskGeneralPosition U → TerminalRouting R

theorem dgp_exchange_routing_of_initial_state_and_moves (R : OriginalRealization U)
    (hStart : DGPInitialExchangeStateLeaf R) (hMove : DecreasingExchangeMovesLeaf R) :
    DGPExchangeRoutingLeaf R := by
  intro hGP m n h b₀ hn hh X N hX hInv hDeep hHigh A hOrig
  obtain ⟨b,hb,⟨S⟩⟩ := hStart hGP m n h b₀ hn hh X N hX hInv hDeep hHigh A hOrig
  let State := ExchangeStateAt (H1.band R m b) n
  have hI : ∀ Y NY k, State Y NY k → InvUpTo 2 n Y := by
    rintro _ _ _ ⟨S',_⟩
    exact S'.inv
  have h0 : ∀ Y NY, State Y NY 0 → SettledExchange n Y := by
    rintro _ _ ⟨S',hs⟩
    exact exchange_state_settled_of_zero S' hs
  have hNext : ∀ Y NY k, State Y NY (k+1) →
      SettledExchange n Y ∨
      InteriorExchangeProgress (B := H1.band R m b) (N := NY) State n (k+1) ∨
      HalfExchangeProgress (B := H1.band R m b) (N := NY) State n (k+1) := by
    rintro Y NY k ⟨T,hT⟩
    have hp : 0 < T.complexity := by omega
    simpa only [hT] using hMove m b n Y NY T hp
  have hRun := schedule_decreasing_exchanges R m b n State hI h0 hNext S.complexity X N ⟨S,rfl⟩
  refine ⟨b,hb,2*S.complexity,?_⟩
  simpa only [Nat.add_zero] using iter_exchange_continue (l := 0)
    (fun _ _ h => settled_exchange_terminal h) (2*S.complexity) X N hRun

theorem admitted_exchange_routing_of_dgp (R : OriginalRealization U)
    (h : DGPExchangeRoutingLeaf R) : AdmittedExchangeRoutingLeaf R :=
  fun _ _ _ => h DGP.diskGeneralPosition_holds

theorem i3GeometryW_of_initial_exchange_state_and_decreasing_moves (R : OriginalRealization U)
    (hStart : DGPInitialExchangeStateLeaf R) (hMove : DecreasingExchangeMovesLeaf R) :
    i3GeometryW R :=
  i3GeometryW_of_terminalRouting R
    (finitePresentation_of_loopPresentation R (finiteLoopPresentationLeaf_holds R))
    (dgp_exchange_routing_of_initial_state_and_moves R hStart hMove DGP.diskGeneralPosition_holds)
    interiorTwoBatchEffectLeaf_holds

end Poincare4D.H1.Handle.I3C
