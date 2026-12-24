import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LocalCancellationReduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Cancellation of one excess pair and the finite inner iteration.
The local rule no longer has to remove all excess crossings of a given
disc-sphere pair in one geometric operation. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Excess crossings exclude precisely the distinguished diagonal hit,
and retain all crossings of distinct indices. -/
def Stage2BalancedDETData.excessMixed (S : Stage2BalancedDETData P δ) (i j : ι) :
    Set (ClosedD2 × SphereS2) :=
  {p | (S.F₁ i).core p.1 = (S.G₁ j).core p.2 ∧
    (i = j → p ≠ (S.diag_dual_pt i).1)}

lemma Stage2BalancedDETData.excessMixed_finite (S : Stage2BalancedDETData P δ) (i j : ι) :
    (S.excessMixed i j).Finite := by
  by_cases hij : i = j
  · subst j
    have heq : S.excessMixed i i =
        {p : ClosedD2 × SphereS2 | (S.F₁ i).core p.1 = (S.G₁ i).core p.2} \
          {(S.diag_dual_pt i).1} := by
      ext p
      simp [Stage2BalancedDETData.excessMixed]
    rw [heq]
    exact (S.diag_rest_balanced i).1
  · simpa [Stage2BalancedDETData.excessMixed, hij] using (S.off_diag_balanced i j hij).1

lemma Stage2BalancedDETData.pairClean_iff_excessMixed_empty
    (S : Stage2BalancedDETData P δ) (i j : ι) :
    S.pairClean i j ↔ S.excessMixed i j = ∅ := by
  classical
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have h' := h p.1 p.2 hp.1
    exact hp.2 h'.1 h'.2
  · intro h x u heq
    by_contra h'
    have hm : (x,u) ∈ S.excessMixed i j :=
      ⟨heq, fun hij hp => h' ⟨hij,hp⟩⟩
    simpa [h] using hm

lemma Stage2BalancedDETData.pairClean_iff_excessMixed_ncard_zero
    (S : Stage2BalancedDETData P δ) (i j : ι) :
    S.pairClean i j ↔ (S.excessMixed i j).ncard = 0 := by
  rw [S.pairClean_iff_excessMixed_empty]
  exact (Set.ncard_eq_zero (S.excessMixed_finite i j)).symm

/-- A chosen cancellation rule removes at least one mixed excess crossing
at each invocation. Other already-clean pairs and the carrier envelope
are preserved, and modifications stay in the chosen active-pair support.
The rule is only applied on its prepared good states. -/
structure Stage3SingleMixedCancellation (S₀ : Stage2BalancedDETData P δ) where
  E : ι → Set M
  E_cpt : ∀ i, IsCompact (E i)
  E_lf : LocallyFinite E
  U : Stage3ActivePair S₀ → Set M
  U_track : ∀ p x, x ∈ U p → ∃ y ∈ Stage3PairCarrier S₀ p,
    dist (r x) (r y) ≤ δ (r x)
  good : Stage2BalancedDETData P δ → Prop
  initial : good S₀
  carrier_sub : ∀ S, good S → ∀ i, Stage3InitialCarrier S i ⊆ E i
  cancelOne : ∀ (p : Stage3ActivePair S₀) S, good S →
    ¬ S.pairClean p.1.1 p.1.2 →
    ∃ T : Stage2BalancedDETData P δ, good T ∧
      (T.excessMixed p.1.1 p.1.2).ncard < (S.excessMixed p.1.1 p.1.2).ncard ∧
      (∀ i j, S.pairClean i j → T.pairClean i j) ∧
      (∀ i, Disjoint (U p) (E i) → T.F₁ i = S.F₁ i ∧ T.G₁ i = S.G₁ i)

/-- Finite inner descent on the actual mixed coincidence set. Every
localized one-step rule gives whole-pair cleanliness without any
assumption on a bound for the number of moves. -/
theorem Stage3SingleMixedCancellation.cancelPair
    {S₀ : Stage2BalancedDETData P δ} (Q : Stage3SingleMixedCancellation S₀)
    (p : Stage3ActivePair S₀) (S : Stage2BalancedDETData P δ) (hS : Q.good S) :
    ∃ T : Stage2BalancedDETData P δ, Q.good T ∧ T.pairClean p.1.1 p.1.2 ∧
      (∀ i j, S.pairClean i j → T.pairClean i j) ∧
      (∀ i, Disjoint (Q.U p) (Q.E i) → T.F₁ i = S.F₁ i ∧ T.G₁ i = S.G₁ i) := by
  let μ (S : Stage2BalancedDETData P δ) := (S.excessMixed p.1.1 p.1.2).ncard
  generalize heq : μ S = n
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hclean : S.pairClean p.1.1 p.1.2
    · exact ⟨S, hS,hclean,fun _ _ h => h,fun _ _ => ⟨rfl,rfl⟩⟩
    obtain ⟨T,hT,hlt,hpres,hfix⟩ := Q.cancelOne p S hS hclean
    have hlt' : μ T < n := by
      rw [← heq]
      exact hlt
    obtain ⟨V,hV,hVclean,hVpres,hVfix⟩ := ih (μ T) hlt' T hT rfl
    refine ⟨V,hV,hVclean,fun i j hij => hVpres i j (hpres i j hij),?_⟩
    intro i hi
    exact ⟨(hVfix i hi).1.trans (hfix i hi).1,(hVfix i hi).2.trans (hfix i hi).2⟩

def Stage3SingleMixedCancellation.toLocalCleanup
    {S₀ : Stage2BalancedDETData P δ} (Q : Stage3SingleMixedCancellation S₀) :
    Stage3LocalMixedCleanup S₀ where
  E := Q.E
  E_cpt := Q.E_cpt
  E_lf := Q.E_lf
  U := Q.U
  U_track := Q.U_track
  good := Q.good
  initial := Q.initial
  carrier_sub := Q.carrier_sub
  cancel := Q.cancelPair

theorem stage3_iteration_plan_of_single_mixed_cancellation
    {S₀ : Stage2BalancedDETData P δ} (Q : Stage3SingleMixedCancellation S₀) :
    Nonempty (Stage3CassonIterationPlan S₀) :=
  stage3_iteration_plan_of_local_mixed_cleanup Q.toLocalCleanup

#print axioms Stage3SingleMixedCancellation.cancelPair
#print axioms stage3_iteration_plan_of_single_mixed_cancellation
end Poincare4DModern.Core
