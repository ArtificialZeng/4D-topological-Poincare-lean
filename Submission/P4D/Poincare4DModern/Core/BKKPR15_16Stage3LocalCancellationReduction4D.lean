import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CassonReduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ControlEnvelopes4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Monotone mixed-intersection cleanup: the only scheduled pairs are the
originally nonclean disc/sphere pairs. The initial active-pair support
family is locally finite. A local move rule preserving pair-cleanliness
then gives the full progressive invariant and exact stabilization. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Every mixed coincidence is the distinguished diagonal point. -/
def Stage2BalancedDETData.pairClean (S : Stage2BalancedDETData P δ) (i j : ι) : Prop :=
  ∀ (x : ClosedD2) (u : SphereS2), (S.F₁ i).core x = (S.G₁ j).core u →
    i = j ∧ (x,u) = (S.diag_dual_pt i).1

/-- The original active pairs. Clean pairs never have to be scheduled. -/
abbrev Stage3ActivePair (S : Stage2BalancedDETData P δ) :=
  {p : ι × ι // ¬ S.pairClean p.1 p.2}

abbrev Stage3InitialCarrier (S : Stage2BalancedDETData P δ) (i : ι) : Set M :=
  Set.range (S.F₁ i).framing ∪ Set.range (S.G₁ i).framing

abbrev Stage3PairCarrier (S : Stage2BalancedDETData P δ) (p : Stage3ActivePair S) : Set M :=
  Stage3InitialCarrier S p.1.1 ∪ Stage3InitialCarrier S p.1.2

theorem Stage2BalancedDETData.activePair_meets (S : Stage2BalancedDETData P δ)
    (p : Stage3ActivePair S) :
    (Stage3InitialCarrier S p.1.1 ∩ Stage3InitialCarrier S p.1.2).Nonempty := by
  classical
  have hn : ∃ x u, (S.F₁ p.1.1).core x = (S.G₁ p.1.2).core u := by
    by_contra h
    push Not at h
    exact p.2 (fun x u hEq => False.elim (h x u hEq))
  obtain ⟨x,u,heq⟩ := hn
  exact ⟨(S.F₁ p.1.1).core x, Or.inl ((S.F₁ p.1.1).range_core_subset ⟨x,rfl⟩),
    Or.inr ((S.G₁ p.1.2).range_core_subset ⟨u,heq.symm⟩)⟩

set_option maxHeartbeats 800000 in
/-- There are finitely many active partners of any initial sheet. -/
theorem Stage2BalancedDETData.activePair_finite_fibers (S : Stage2BalancedDETData P δ) :
    (∀ i : ι, {p : Stage3ActivePair S | p.1.1 = i}.Finite) ∧
    (∀ j : ι, {p : Stage3ActivePair S | p.1.2 = j}.Finite) := by
  classical
  let J (i : ι) : Set ι := {j | (Stage3InitialCarrier S j ∩ Stage3InitialCarrier S i).Nonempty}
  have hJ (i : ι) : (J i).Finite :=
    S.FG_lf.finite_nonempty_inter_compact
      ((isCompact_range (S.F₁ i).framing.continuous).union
        (isCompact_range (S.G₁ i).framing.continuous))
  constructor
  · intro i
    have hI : ({i} ×ˢ J i).Finite := (Set.finite_singleton i).prod (hJ i)
    refine (hI.preimage (Set.injOn_of_injective Subtype.val_injective)).subset ?_
    intro p hp
    change p.1.1 = i at hp
    have hm := S.activePair_meets p
    refine ⟨Set.mem_singleton_iff.mpr hp, ?_⟩
    change (Stage3InitialCarrier S p.1.2 ∩ Stage3InitialCarrier S i).Nonempty
    rw [← hp, Set.inter_comm]
    exact hm
  · intro j
    have hI : (J j ×ˢ {j}).Finite := (hJ j).prod (Set.finite_singleton j)
    refine (hI.preimage (Set.injOn_of_injective Subtype.val_injective)).subset ?_
    intro p hp
    change p.1.2 = j at hp
    have hm := S.activePair_meets p
    refine ⟨?_, Set.mem_singleton_iff.mpr hp⟩
    change (Stage3InitialCarrier S p.1.1 ∩ Stage3InitialCarrier S j).Nonempty
    rw [← hp]
    exact hm

set_option maxHeartbeats 800000 in
/-- The support anchor of every active pair is the union of its two original
sheet carriers; this family is locally finite even if the index set is infinite. -/
theorem Stage2BalancedDETData.activePair_carriers_lf (S : Stage2BalancedDETData P δ) :
    LocallyFinite (Stage3PairCarrier S) := by
  intro x
  obtain ⟨V,hV,hfin⟩ := S.FG_lf x
  obtain ⟨hd,hs⟩ := S.activePair_finite_fibers
  refine ⟨V,hV, ?_⟩
  refine ((hfin.biUnion fun i _ => (hd i).union (hs i))).subset ?_
  intro p hp
  obtain ⟨y,hy,hyV⟩ := hp
  rcases hy with hy | hy
  · exact Set.mem_iUnion₂.mpr ⟨p.1.1, ⟨y,hy,hyV⟩, Or.inl rfl⟩
  · exact Set.mem_iUnion₂.mpr ⟨p.1.2, ⟨y,hy,hyV⟩, Or.inr rfl⟩

/-- Geometric local rule for the actual initial active mixed pairs. No
progress threshold or global iteration schedule is assumed. The invariant
is on the prepared states reachable through the selected local rule. -/
structure Stage3LocalMixedCleanup (S₀ : Stage2BalancedDETData P δ) where
  E : ι → Set M
  E_cpt : ∀ i, IsCompact (E i)
  E_lf : LocallyFinite E
  U : Stage3ActivePair S₀ → Set M
  U_track : ∀ p x, x ∈ U p → ∃ y ∈ Stage3PairCarrier S₀ p,
    dist (r x) (r y) ≤ δ (r x)
  good : Stage2BalancedDETData P δ → Prop
  initial : good S₀
  carrier_sub : ∀ S, good S → ∀ i, Stage3InitialCarrier S i ⊆ E i
  cancel : ∀ (p : Stage3ActivePair S₀) S, good S →
    ∃ T : Stage2BalancedDETData P δ, good T ∧ T.pairClean p.1.1 p.1.2 ∧
      (∀ i j, S.pairClean i j → T.pairClean i j) ∧
      (∀ i, Disjoint (U p) (E i) → T.F₁ i = S.F₁ i ∧ T.G₁ i = S.G₁ i)

/-- A locally controlled support for each of the active pairs is locally
finite. The local rule need not certify this independently. -/
theorem Stage3LocalMixedCleanup.supports_lf {S₀ : Stage2BalancedDETData P δ}
    (Q : Stage3LocalMixedCleanup S₀) : LocallyFinite Q.U := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r
    S₀.activePair_carriers_lf ?_
  intro R
  obtain ⟨B, _, hB⟩ := exists_bound_controlRadius_on_Iic δ R
  refine ⟨R+B, fun p x hx hxr => ?_⟩
  obtain ⟨y,hy,hd⟩ := Q.U_track p x hx
  have hdist : |(r x).1 - (r y).1| ≤ B := by
    have := hd.trans (hB (r x) hxr)
    simpa [Subtype.dist_eq, Real.dist_eq] using this
  exact ⟨y,hy, by linarith [(abs_le.mp hdist).1]⟩

/-- A chosen local monotone cancellation rule produces the entire
countable progress plan. It schedules the initially nonclean pairs only. -/
theorem stage3_iteration_plan_of_local_mixed_cleanup
    {S₀ : Stage2BalancedDETData P δ} (Q : Stage3LocalMixedCleanup S₀) :
    Nonempty (Stage3CassonIterationPlan S₀) := by
  classical
  letI : Countable ι := P.countable_index
  obtain ⟨e, he⟩ := exists_injective_nat (α := Stage3ActivePair S₀)
  let U : ℕ → Set M := fun n =>
    if h : ∃ p, e p = n then Q.U h.choose else ∅
  have hU_lf : LocallyFinite U := by
    intro x
    obtain ⟨V,hV,hfin⟩ := Q.supports_lf x
    refine ⟨V,hV,(hfin.image e).subset ?_⟩
    intro n hn
    change (U n ∩ V).Nonempty at hn
    by_cases h : ∃ p, e p = n
    · have hn' : (Q.U h.choose ∩ V).Nonempty := by simpa only [U, dite_eq_left h] using hn
      exact ⟨h.choose,hn',h.choose_spec⟩
    · simp only [U, dite_eq_right h, Set.empty_inter, Set.not_nonempty_empty] at hn
  let ready : ℕ → Stage2BalancedDETData P δ → Prop := fun n S =>
    Q.good S ∧ (∀ i j, S₀.pairClean i j → S.pairClean i j) ∧
      ∀ p : Stage3ActivePair S₀, e p < n → S.pairClean p.1.1 p.1.2
  have done (i j : ι) : ∃ b : ℕ, ∀ n, b ≤ n → ∀ S, ready n S → S.pairClean i j := by
    by_cases hc : S₀.pairClean i j
    · exact ⟨0, fun n _ S h => h.2.1 i j hc⟩
    · let p : Stage3ActivePair S₀ := ⟨(i,j),hc⟩
      exact ⟨e p+1, fun n hn S h => h.2.2 p (by omega)⟩
  refine ⟨{
    U := U, E := Q.E, U_lf := hU_lf, E_cpt := Q.E_cpt, E_lf := Q.E_lf,
    ready := ready, initial := ⟨Q.initial, fun _ _ h => h, fun p h => (Nat.not_lt_zero (e p) h).elim⟩,
    carrier_sub := fun n S h i => Q.carrier_sub S h.1 i,
    local_step := ?_,
    diag_done := ?_,
    off_done := ?_ }⟩
  · intro n S hS
    by_cases h : ∃ p, e p = n
    · let p := h.choose
      have hp : e p = n := h.choose_spec
      obtain ⟨T,hT,hclean,hpres,hfix⟩ := Q.cancel p S hS.1
      refine ⟨T,⟨hT, fun i j hij => hpres i j (hS.2.1 i j hij), ?_⟩, ?_⟩
      · intro q hq
        by_cases hqn : e q < n
        · exact hpres _ _ (hS.2.2 q hqn)
        · have hqp : q = p := he (by omega)
          exact hqp ▸ hclean
      · intro i hi
        exact hfix i (by simpa only [U, dite_eq_left h, p] using hi)
    · refine ⟨S, ⟨hS.1,hS.2.1,?_⟩,fun _ _ => ⟨rfl,rfl⟩⟩
      intro p hp
      have hp' : e p < n := by
        by_contra hn
        exact h ⟨p, by omega⟩
      exact hS.2.2 p hp'
  · intro i
    obtain ⟨b,hb⟩ := done i i
    exact ⟨b, fun n hn S hS x₁ x₂ u₁ u₂ h1 h2 =>
      Prod.ext_iff.mp ((hb n hn S hS x₁ u₁ h1).2.trans (hb n hn S hS x₂ u₂ h2).2.symm)⟩
  · intro i j hij
    obtain ⟨b,hb⟩ := done i j
    refine ⟨b, fun n hn S hS => Set.disjoint_left.mpr ?_⟩
    rintro x ⟨u,rfl⟩ ⟨v,hv⟩
    exact hij (hb n hn S hS u v hv.symm).1

/-- The remaining local cancellation geometry, before the proved global
scheduling theorem. Constructions must preserve the controlled good-state
invariant and never spoil a mixed pair that is already clean. -/
def P1ACassonLocalCancellationHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι)
    (S2 : Stage2BalancedDETData P (p1aBalancedRadius η_fill)),
    Nonempty (Stage3LocalMixedCleanup
      (S2.weakenForCasson (p1aBalancedRadius_le_casson η_fill)))

theorem p1a_casson_iteration_of_local_cancellation
    (h : P1ACassonLocalCancellationHyp) : P1ACassonIterationHyp := by
  intro η_fill M _ _ _ _ r K ι P S2
  obtain ⟨Q⟩ := h η_fill P S2
  exact stage3_iteration_plan_of_local_mixed_cleanup Q

#print axioms Stage2BalancedDETData.activePair_carriers_lf
#print axioms Stage3LocalMixedCleanup.supports_lf
#print axioms stage3_iteration_plan_of_local_mixed_cleanup
#print axioms p1a_casson_iteration_of_local_cancellation
end Poincare4DModern.Core
