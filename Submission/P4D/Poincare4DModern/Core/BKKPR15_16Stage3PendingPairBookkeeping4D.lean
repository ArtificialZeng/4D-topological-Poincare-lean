import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PreparedLocalCancellation4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SupportedSignedEdits4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact source-labelled pending Whitney pairs. Removing one whole original
opposite-sign pair does not require a new pairing of the remaining mixed
points. The locally finite cancellation rule follows from an operation on
one specified pending Whitney label, with its actual two-point deletion. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

/-- Enlarging a control radius does not change any mixed source label. -/
lemma Stage2BalancedDETData.excessMixed_weakenForCasson
    {δ' : ControlRadius} (V : Stage2BalancedDETData P δ)
    (h : ∀ t : HalfLine, δ t ≤ δ' t) (i j : ι) :
    (V.weakenForCasson h).excessMixed i j = V.excessMixed i j := by
  unfold Stage2BalancedDETData.excessMixed Stage2BalancedDETData.weakenForCasson
  rfl

def Stage3MixedWhitneyArcs.labelPoints (k : D.κ) : Set (ClosedD2 × SphereS2) :=
  Set.range (fun s : Bool => ((D.pair k).discPoint s,(D.pair k).spherePoint s))

def Stage3MixedWhitneyArcs.pendingMixed (L : Set D.κ) (i j : ι) :
    Set (ClosedD2 × SphereS2) :=
  {p | ∃ k ∈ L, (D.pair k).disc = i ∧ (D.pair k).sphere = j ∧ p ∈ D.labelPoints k}

lemma Stage3MixedWhitneyArcs.labelPoints_nonempty (k : D.κ) :
    (D.labelPoints k).Nonempty :=
  ⟨_,false,rfl⟩

theorem Stage3MixedWhitneyArcs.labelPoints_disjoint
    {k l : D.κ} (hne : k ≠ l)
    (hi : (D.pair k).disc = (D.pair l).disc) :
    Disjoint (D.labelPoints k) (D.labelPoints l) := by
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  have heq : (D.pair k).discPoint s = (D.pair l).discPoint t :=
    congrArg Prod.fst (hs.trans ht.symm)
  rw [← D.α_end k s,← D.α_end l t] at heq
  exact hne (D.α_tagged_inj hi heq).1

/-- The original paired source labels exhaust exactly the actual excess
mixed set. In particular there is no hidden distinguished-diagonal point. -/
theorem Stage3MixedWhitneyArcs.pendingMixed_univ (i j : ι) :
    D.pendingMixed Set.univ i j = S.excessMixed i j := by
  ext p
  constructor
  · rintro ⟨k,_,hi,hj,⟨b,rfl⟩⟩
    refine ⟨?_,?_⟩
    · rw [← hi,← hj]
      exact (D.pair k).same_image b
    · intro hij hEq
      have h := (D.pair k).disc_away_diag b
      apply h
      have he := congrArg Prod.fst hEq
      rw [hi]; exact he
  · intro hp
    obtain ⟨k,s,hd,hg⟩ := D.covers i j p.1 p.2 hp.1 hp.2
    exact ⟨k,Set.mem_univ _,congrArg Prod.fst hd,congrArg Prod.fst hg,
      ⟨s,show ((D.pair k).discPoint s,(D.pair k).spherePoint s) = p from
        Prod.ext (congrArg (fun t : ι × ClosedD2 => t.2) hd)
          (congrArg (fun t : ι × SphereS2 => t.2) hg)⟩⟩

/-- Removing a label removes both and only both of its original endpoints
from the corresponding mixed coincidence set. -/
theorem Stage3MixedWhitneyArcs.pendingMixed_remove
    (L : Set D.κ) (k : D.κ) (i j : ι) :
    D.pendingMixed (L \ {k}) i j =
      @ite _ ((D.pair k).disc = i ∧ (D.pair k).sphere = j) (Classical.propDecidable _)
        (D.pendingMixed L i j \ D.labelPoints k) (D.pendingMixed L i j) := by
  classical
  split_ifs with h
  · ext p
    constructor
    · rintro ⟨l,hl,hli,hlj,hp⟩
      refine ⟨⟨l,hl.1,hli,hlj,hp⟩,?_⟩
      intro hpk
      exact Set.disjoint_left.mp (D.labelPoints_disjoint
        (fun e => hl.2 (Set.mem_singleton_iff.mpr e)) (hli.trans h.1.symm)) hp hpk
    · rintro ⟨⟨l,hl,hli,hlj,hp⟩,hn⟩
      refine ⟨l,⟨hl,?_⟩,hli,hlj,hp⟩
      intro he
      have heq : l = k := Set.mem_singleton_iff.mp he
      exact hn (heq ▸ hp)
  · ext p
    constructor
    · rintro ⟨l,hl,hli,hlj,hp⟩
      exact ⟨l,hl.1,hli,hlj,hp⟩
    · rintro ⟨l,hl,hli,hlj,hp⟩
      refine ⟨l,⟨hl,?_⟩,hli,hlj,hp⟩
      intro he
      have heq : l = k := Set.mem_singleton_iff.mp he
      subst l
      exact h ⟨hli,hlj⟩

theorem Stage3MixedWhitneyArcs.pendingMixed_contains_label
    (L : Set D.κ) {k : D.κ} (hk : k ∈ L) :
    D.labelPoints k ⊆ D.pendingMixed L (D.pair k).disc (D.pair k).sphere :=
  fun _ hp => ⟨k,hk,rfl,rfl,hp⟩

end

section FixedSelected
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
  {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
  {D : Stage3MixedWhitneyArcs S}
  (T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η))

/-- A genuine one-label local move: on the actual pending Whitney disc,
delete precisely its two labelled F/G crossings and introduce no other
mixed crossings. The auxiliary readiness is local geometric readiness
of pending Whitney discs and may track actual sheet germs and their
transversality to the pending discs. The global proof of cancellation,
clean-pair preservation and iteration is not a hypothesis. -/
def Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule : Prop := by
  classical
  exact
  let S₀ := p1aPreparedInitialState (η := η) (S := S)
  let E := stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier
  ∃ ready : Stage2BalancedDETData P (p1aPreparedCassonRadius η) → Set D.κ → Prop,
    ready S₀ Set.univ ∧
    (∀ V L, ready V L → ∀ i, Stage3InitialCarrier V i ⊆ E i) ∧
    ∀ (V : Stage2BalancedDETData P (p1aPreparedCassonRadius η)) (L : Set D.κ) (k : D.κ),
      ready V L → k ∈ L →
      (∀ i j, V.excessMixed i j = D.pendingMixed L i j) →
      ∃ V' : Stage2BalancedDETData P (p1aPreparedCassonRadius η),
        ready V' (L \ {k}) ∧
        (∀ i j, V'.excessMixed i j =
          if (D.pair k).disc = i ∧ (D.pair k).sphere = j then
            V.excessMixed i j \ D.labelPoints k
          else V.excessMixed i j) ∧
        (∀ i, Disjoint (T.carrier k) (E i) → V'.F₁ i = V.F₁ i ∧ V'.G₁ i = V.G₁ i)

set_option maxHeartbeats 2000000 in
/-- Proving one exact local cancellation for specified original labels
suffices for the actual finite descent within each original active pair,
including all other already-clean pairs. -/
theorem Stage3SelectedMixedWhitneyFamily.singleCancellation_of_pending
    (h : T.PendingLabelCancellationRule) : T.SingleCancellationRule := by
  classical
  obtain ⟨ready,hInitial,hCarrier,hMove⟩ := h
  let good (V : Stage2BalancedDETData P (p1aPreparedCassonRadius η)) : Prop :=
    ∃ L : Set D.κ, ready V L ∧ ∀ i j, V.excessMixed i j = D.pendingMixed L i j
  refine ⟨good,?_,?_,?_⟩
  · refine ⟨Set.univ,hInitial,?_⟩
    intro i j
    have hEq := S.excessMixed_weakenForCasson (p1aPreparedBalancedRadius_le_casson η) i j
    exact hEq.trans (D.pendingMixed_univ i j).symm
  · intro V hV
    obtain ⟨L,hL,_⟩ := hV
    exact hCarrier V L hL
  · intro p V hV hn
    obtain ⟨L,hL,hExact⟩ := hV
    have hne : V.excessMixed p.1.1 p.1.2 ≠ ∅ :=
      fun h => hn ((V.pairClean_iff_excessMixed_empty _ _).2 h)
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    rw [hExact] at hx
    obtain ⟨k,hk,hki,hkj,hxk⟩ := hx
    obtain ⟨V',hV',hRemove,hFix⟩ := hMove V L k hL hk hExact
    have hExact' (i j : ι) : V'.excessMixed i j = D.pendingMixed (L \ {k}) i j := by
      rw [hRemove,D.pendingMixed_remove,hExact]
      split_ifs <;> rfl
    refine ⟨V',⟨L \ {k},hV',hExact'⟩,?_,?_,?_⟩
    · rw [hRemove,if_pos ⟨hki,hkj⟩]
      have hxV : x ∈ V.excessMixed p.1.1 p.1.2 := by
        rw [hExact]
        exact ⟨k,hk,hki,hkj,hxk⟩
      have hsub : (V.excessMixed p.1.1 p.1.2 \ D.labelPoints k) ⊆
        (V.excessMixed p.1.1 p.1.2 \ {x}) := by
        intro z hz
        exact ⟨hz.1,fun hz' => hz.2 ((Set.mem_singleton_iff.mp hz').symm ▸ hxk)⟩
      exact (Set.ncard_le_ncard hsub (V.excessMixed_finite _ _).diff).trans_lt
        (Set.ncard_sdiff_singleton_lt_of_mem hxV (V.excessMixed_finite _ _))
    · intro i j hclean
      apply (V'.pairClean_iff_excessMixed_empty i j).2
      rw [hRemove,(V.pairClean_iff_excessMixed_empty i j).1 hclean]
      split_ifs <;> simp
    · intro i hdisj
      apply hFix
      apply hdisj.mono_left
      intro z hz
      exact Set.mem_iUnion₂.mpr ⟨k,⟨hki,hkj⟩,hz⟩

end FixedSelected

#print axioms Stage3MixedWhitneyArcs.pendingMixed_remove
#print axioms Stage3SelectedMixedWhitneyFamily.singleCancellation_of_pending
end Poincare4DModern.Core
