import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_51_CompactBBCount4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_03_V14WitnessChainBridge4D

/-! Finite B-B descent on complete legal separated witnesses. A
geometric repair may change sep as well as its generic family; the
ambient B-B point set is comparable even when the dependent index
types differ. The descent requires a strict reduction with no new B-B
points anywhere and an initially finite burden. Neither condition is
inferred from a single two-sheet piping move. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section AbstractDescent
variable {A T : Type} (hits : T → Set A)

/-- The complete-state descent needs no finiteness assumption on the
space of available legal states. Finiteness of the initial burden
alone suffices if each repair removes a point without adding another. -/
theorem cdxUltra25B_finite_state_descent (D₀ : T)
    (hFin : (hits D₀).Finite)
    (hStep : ∀ D : T, hits D ⊆ hits D₀ → (hits D).Nonempty →
      ∃ D' : T, hits D' ⊂ hits D) :
    ∃ D : T, hits D = ∅ := by
  have hMain (n : ℕ) : ∀ D : T, hits D ⊆ hits D₀ →
      (hits D).ncard = n → ∃ D' : T, hits D' = ∅ := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro D hSub hn
      by_cases hEmpty : hits D = ∅
      · exact ⟨D,hEmpty⟩
      · obtain ⟨D',hStrict⟩ := hStep D hSub (Set.nonempty_iff_ne_empty.mpr hEmpty)
        have hLt : (hits D').ncard < n := by
          rw [← hn]
          exact Set.ncard_lt_ncard hStrict (hFin.subset hSub)
        exact ih _ hLt D' (hStrict.subset.trans hSub) rfl
  exact hMain _ D₀ subset_rfl rfl
end AbstractDescent

section FixedStage
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}

local notation "Sep" => Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1
local notation "State" => (Σ sep : Sep, Cdx25p1CorridorGenericFamily sep)

/-- Ambient B-B points are comparable across different legal
separation and generic-family witnesses. -/
def cdxUltra25B_repairHits (D : State) : Set M :=
  cdxUltra25B_doublePointSet D.2 (fun x => x.2.1.isRight)

theorem cdxUltra25B_repairHits_empty_caseA (D : State)
    (hEmpty : cdxUltra25B_repairHits D = ∅) :
    CdxUltra25BSelectedCaseA D.1 := by
  obtain ⟨Sel,hSel⟩ := (cdxUltra25_sub25_caseA_targets_iff D.2).mpr (by
    intro x y u v hx hy he
    by_contra hne
    have hm : (D.2.C x).disc.core u ∈ cdxUltra25B_repairHits D :=
      ⟨x,y,u,v,hx,hy,hne,rfl,he.symm⟩
    rw [hEmpty] at hm
    exact hm)
  exact ⟨D.2,Sel,fun p => hSel p.1 p.2⟩

theorem cdxUltra25B_repairHits_finite_of_compact (D : State)
    {L : Set M} (hL : IsCompact L) (hSub : cdxUltra25B_repairHits D ⊆ L) :
    (cdxUltra25B_repairHits D).Finite := by
  exact (cdxUltra25B_localized_BBPointSet_finite
    (G := D.2) (fun x => x.2.1.isRight) hL).subset
      (fun _ hm => ⟨hSub hm,hm⟩)

theorem cdxUltra25B_caseA_of_finite_reselection_descent (D₀ : State)
    (hFin : (cdxUltra25B_repairHits D₀).Finite)
    (hStep : ∀ D : State, cdxUltra25B_repairHits D ⊆ cdxUltra25B_repairHits D₀ →
      (cdxUltra25B_repairHits D).Nonempty →
      ∃ D' : State, cdxUltra25B_repairHits D' ⊂ cdxUltra25B_repairHits D) :
    ∃ sep : Sep, CdxUltra25BSelectedCaseA sep := by
  obtain ⟨D,hD⟩ := cdxUltra25B_finite_state_descent cdxUltra25B_repairHits D₀ hFin hStep
  exact ⟨D.1,cdxUltra25B_repairHits_empty_caseA D hD⟩

end FixedStage

#print axioms cdxUltra25B_finite_state_descent
#print axioms cdxUltra25B_repairHits
#print axioms cdxUltra25B_repairHits_empty_caseA
#print axioms cdxUltra25B_repairHits_finite_of_compact
#print axioms cdxUltra25B_caseA_of_finite_reselection_descent
end Poincare4DModern.Core
