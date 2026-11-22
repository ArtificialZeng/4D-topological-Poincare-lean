import I3CExchangeMoves

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

def SettledExchange (n : ℕ) (X : Set (W U)) : Prop :=
  InvUpTo 2 n X ∧ ∃ A : Presentation X, MarkedRelations (Subset.rfl : X ⊆ X) A

theorem settled_exchange_terminal {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (h : SettledExchange n X) : InvUpTo 2 n X ∧ TerminalSites B X N := by
  obtain ⟨hi,A,hA⟩ := h
  exact ⟨hi,terminalSites_of_old_relations A hA⟩

/-- An empty window makes the set literally equal even when the weak
result chooses new neat data. This is enough for the settled condition. -/
theorem settled_exchange_idle {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (h : SettledExchange n X) :
    stepW i3Allowed B X N (fun Y _ => SettledExchange n Y) := by
  refine ⟨.attach,0,(fun i => Fin.elim0 i),(fun i => Fin.elim0 i),
    (fun i => Fin.elim0 i),∅,isOpen_empty,(fun i => Fin.elim0 i),empty_subset _,?_⟩
  intro res
  have he : res.tail = X := by simpa using res.outside
  exact he.symm ▸ h

theorem iter_exchange_continue {B : Set (W U)}
    {Q Q' : ∀ Y : Set (W U), NeatFrontier U Y → Prop} {l : ℕ}
    (hQ : ∀ Y NY, Q Y NY → iterProg (stepW i3Allowed) l B Y NY Q') :
    ∀ j (X : Set (W U)) (N : NeatFrontier U X),
      iterProg (stepW i3Allowed) j B X N Q →
      iterProg (stepW i3Allowed) (j+l) B X N Q' := by
  intro j
  induction j with
  | zero =>
    intro Y NY h
    simpa only [zero_add] using hQ Y NY h
  | succ j ih =>
    intro Y NY h
    rw [Nat.succ_add]
    change stepW i3Allowed B Y NY
      (fun Z NZ => iterProg (stepW i3Allowed) (j+l) B Z NZ Q')
    obtain ⟨mode,k,S,hA,hD,O,hO,hIn,hB,hRes⟩ := h
    exact ⟨mode,k,S,hA,hD,O,hO,hIn,hB,fun res => ih res.tail res.neat (hRes res)⟩

private theorem settled_exchange_idle_iter {B X : Set (W U)} {N : NeatFrontier U X}
    {n : ℕ} (h : SettledExchange n X) (j : ℕ) :
    iterProg (stepW i3Allowed) j B X N (fun Y _ => SettledExchange n Y) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    suffices ih' : iterProg (stepW i3Allowed) (j+1) B X N (fun Y _ => SettledExchange n Y) from ih'
    exact iter_exchange_continue (l := 1) (fun _ _ h => settled_exchange_idle h) j X N ih

theorem iter_settled_exchange_pad {B X : Set (W U)} {N : NeatFrontier U X} {n j k : ℕ}
    (hjk : j ≤ k) (h : iterProg (stepW i3Allowed) j B X N (fun Y _ => SettledExchange n Y)) :
    iterProg (stepW i3Allowed) k B X N (fun Y _ => SettledExchange n Y) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hjk
  exact iter_exchange_continue (l := l) (fun _ _ h => settled_exchange_idle_iter h l) j X N h

def InteriorExchangeProgress {B X : Set (W U)} {N : NeatFrontier U X}
    (S : ∀ Y : Set (W U), NeatFrontier U Y → ℕ → Prop) (n k : ℕ) : Prop :=
  ∃ M : InteriorExchange B N, ∀ r : M.Result, InvUpTo 2 n r.tail →
    ∃ j < k, S r.tail r.neat j

def HalfExchangeProgress {B X : Set (W U)} {N : NeatFrontier U X}
    (S : ∀ Y : Set (W U), NeatFrontier U Y → ℕ → Prop) (n k : ℕ) : Prop :=
  ∃ M : HalfExchange B N, ∀ r : M.Result, InvUpTo 2 n r.tail →
    ∃ M' : InteriorExchange B r.neat, M'.mode = M.mode ∧
      ∀ r' : M'.Result, InvUpTo 2 n r'.tail → ∃ j < k, S r'.tail r'.neat j

/-- Fix a uniform bound before observing any result. Each interior cut takes
one move and each boundary cut takes the prescribed adaptive pair. -/
theorem schedule_decreasing_exchanges (R : OriginalRealization U) (m b n : ℕ)
    (S : ∀ Y : Set (W U), NeatFrontier U Y → ℕ → Prop)
    (hInv : ∀ Y NY k, S Y NY k → InvUpTo 2 n Y)
    (hZero : ∀ Y NY, S Y NY 0 → SettledExchange n Y)
    (hProgress : ∀ Y NY k, S Y NY (k+1) →
      SettledExchange n Y ∨
      InteriorExchangeProgress (B := H1.band R m b) (N := NY) S n (k+1) ∨
      HalfExchangeProgress (B := H1.band R m b) (N := NY) S n (k+1)) :
    ∀ k Y NY, S Y NY k →
      iterProg (stepW i3Allowed) (2*k) (H1.band R m b) Y NY
        (fun Z _ => SettledExchange n Z) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Y NY hS
    cases k with
    | zero => exact hZero Y NY hS
    | succ k =>
      obtain hDone | hInterior | hHalf := hProgress Y NY k hS
      · exact settled_exchange_idle_iter hDone (2*(k+1))
      · obtain ⟨M,hM⟩ := hInterior
        rw [show 2*(k+1) = (2*k+1)+1 by omega]
        apply M.step
        intro r
        obtain ⟨j,hj,hJ⟩ := hM r (M.invUpTo_two R m b n r (hInv Y NY (k+1) hS))
        exact iter_settled_exchange_pad (by omega) (ih j hj r.tail r.neat hJ)
      · obtain ⟨M,hM⟩ := hHalf
        rw [show 2*(k+1) = 2*k+2 by omega]
        have h := half_then_interior_step R m b n M (hInv Y NY (k+1) hS)
          (Q := fun Z NZ => iterProg (stepW i3Allowed) (2*k) (H1.band R m b) Z NZ
            (fun V _ => SettledExchange n V)) (by
              intro r hr
              obtain ⟨M',hm,h⟩ := hM r hr
              refine ⟨M',hm,?_⟩
              intro r' hr'
              obtain ⟨j,hj,hJ⟩ := h r' hr'
              exact iter_settled_exchange_pad (by omega) (ih j hj r'.tail r'.neat hJ))
        change stepW i3Allowed (H1.band R m b) Y NY
          (fun Z NZ => stepW i3Allowed (H1.band R m b) Z NZ
            (fun V NV => iterProg (stepW i3Allowed) (2*k) (H1.band R m b) V NV
              (fun V _ => SettledExchange n V)))
        exact h

end Poincare4D.H1.Handle.I3C
