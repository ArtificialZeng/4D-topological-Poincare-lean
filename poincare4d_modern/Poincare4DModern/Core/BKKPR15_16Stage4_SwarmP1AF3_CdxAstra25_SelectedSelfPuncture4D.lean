import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedSelfHit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_CaseAGenericFromBCores4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_52_PositiveActualChildAAndMeridianEndpoints4D

/-! A kink on a specified parallel handle supplies a selected puncture with its
unselected partner on that same handle, and hence a branch targeting itself. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
  {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P}
  {L : SwarmCliffordModelLiftEq_v5 Q} {oc : Sub24OutwardCaps Q L}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q L}
  {sep : Extra05Round1SeparatedCapsV2 η Q L oc S1}

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- The A side of one given parallel torus on the selected separator. -/
def cdxAstra25_parallel_A_branch (sep : Extra05Round1SeparatedCapsV2 η Q L oc S1)
    {k : Q.Q.S.κ} {j : Fin (S1.C k).g} (hp : S1.isParTorus k j) :
    SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq :=
  ⟨k,Sum.inl (j.cast (sep.hG_eq k).symm),by simpa using hp⟩

/-- Construct the generic family and the real puncture directly from embedded
initial B cores. Both preimages of the transverse A self-hit belong to the
specified A branch. The separator and all its obstacles are fixed. -/
theorem cdxAstra25_selected_self_puncture_of_initial_B
    (hF : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η) P Q L)
    (hB : ∀ (x y : I) (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
      (s2bInitCap sep x).disc.core u = (s2bInitCap sep y).disc.core v → (x,u) = (y,v))
    {k : Q.Q.S.κ} {j : Fin (S1.C k).g} (hp : S1.isParTorus k j) :
    ∃ (G : Cdx25p1CorridorGenericFamily sep) (S : Extra05EPunctureSelection G) (p : S2BPuncIdx S),
      p.1 = cdxAstra25_parallel_A_branch sep hp ∧ (S.partner p.1 p.2).1 = p.1 ∧
      (s2bZcore sep p.1).Nonempty ∧
      (∀ q : S2BPuncIdx S, (S.partner q.1 q.2).1.2.1.isRight = false) := by
  let a := cdxAstra25_parallel_A_branch sep hp
  obtain ⟨G,S₀,hS₀⟩ := cdxUltra25_exists_generic_caseA_of_initial_B_cores (sep := sep) hF hB
  have old := (cdxUltra25_preferred_puncture_selection_iff G (fun x => x.2.1.isRight)).1 ⟨S₀,hS₀⟩
  obtain ⟨H,u,v,hOther,_,_,_,hPair⟩ := cdxAstra25_insert_forced_selected_self_pair hF G a
  obtain ⟨S,hS⟩ := (cdxUltra25_preferred_puncture_selection_iff H (fun x => x.2.1.isRight)).2 (by
    intro x y s t hx hy eqn
    have away (z : I) (hz : z.2.1.isRight = true) : z ≠ a := by
      intro e
      rw [e] at hz
      exact Bool.false_ne_true hz
    rw [hOther x (away x hx),hOther y (away y hy)] at eqn
    exact old x y s t hx hy eqn)
  have package (s t : ClosedD2) (hs : s ∈ S.P a) (he : S.partner a ⟨s,hs⟩ = (a,t)) :
      ∃ p : S2BPuncIdx S, p.1 = a ∧ (S.partner p.1 p.2).1 = p.1 :=
    ⟨⟨a,s,hs⟩,rfl,congrArg Prod.fst he⟩
  have result : ∃ p : S2BPuncIdx S, p.1 = a ∧ (S.partner p.1 p.2).1 = p.1 := by
    rcases hPair S with ⟨hs,he,_⟩ | ⟨hs,he,_⟩
    · exact package u v hs he
    · exact package v u hs he
  obtain ⟨p,ha,ht⟩ := result
  exact ⟨H,S,p,ha,ht,gpt32_actual_core_obstacle_nonempty sep p.1,fun q => hS q.1 q.2⟩

/-- The chosen handle has a positive-genus wide branch whose marked basis
pair targets itself. The ChildA collar specification and all its core-entry
caps hold on this same body. -/
theorem cdxAstra25_positive_self_target_wide_body
    (hF : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η) P Q L)
    (hB : ∀ (x y : I) (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
      (s2bInitCap sep x).disc.core u = (s2bInitCap sep y).disc.core v → (x,u) = (y,v))
    {k : Q.Q.S.κ} {j : Fin (S1.C k).g} (hp : S1.isParTorus k j)
    (probe : Sub24ForeignBaseProbe Q L) {ε : SwarmV5.SwarmV4CapLabel Q → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1/4)
    (hεA : ∀ l, ε ⟨l,extra05_capAIdx Q l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
    (clear : V0Stage1ClearV3_ClosedLoc ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Q) S1) :
    ∃ (G : Cdx25p1CorridorGenericFamily sep) (S : Extra05EPunctureSelection G) (p : S2BPuncIdx S)
      (D : CdxUltra25SelectedWideBodyData S) (n : Fin (D.Body.branch p.1).genus)
      (CA : Extra05ESub25ChildAData D.Body),
      p.1 = cdxAstra25_parallel_A_branch sep hp ∧ (S.partner p.1 p.2).1 = p.1 ∧
      (∀ q : S2BPuncIdx S, (S.partner q.1 q.2).1.2.1.isRight = false) ∧
      cdx25p1_selectedPunc D p.1 n = p ∧ (D.Body.branch p.1).target n = p.1 ∧
      0 < (D.B.branch p.1).g ∧ Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧
      (∀ x (l : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA l)) ∧
      IsClosed (cdx25p1_actualChildAFullUnion D CA) ∧
      ∀ i : Cdx25p1SelectedBodyPuncIdx D,
        Disjoint (cdx25p1_meridianSeam D (cdx25p1_selectedPunc D i.1 i.2))
          (cdx25p1_actualChildAFullUnion D CA) := by
  obtain ⟨G,S,p,hp₁,ht,_,hS⟩ := cdxAstra25_selected_self_puncture_of_initial_B hF hB hp
  obtain ⟨D,spec,⟨CA⟩⟩ := childALead_03_exists_selectedWide_caseA_body_and_childA
    Q L hF oc probe hε hεA S1 clear sep G S hS
  obtain ⟨n,hn⟩ := cdx25p1_selectedWide_realizes_puncture D p
  have target := (D.hSelected p.1 n).2.2.1
  let partner (q : S2BPuncIdx S) := (S.partner q.1 q.2).1
  have eqn := congrArg partner hn
  exact ⟨G,S,p,D,n,CA,hp₁,ht,hS,hn,target.trans (eqn.trans ht),Nat.zero_lt_of_lt (D.f p.1 n).2,
    spec,cdx25p1_selected_childA_coreEntry D CA,cdx25p1_actualChildAFull_closed_clear_meridianSeams D CA⟩

#print axioms cdxAstra25_selected_self_puncture_of_initial_B
#print axioms cdxAstra25_positive_self_target_wide_body
end Poincare4DModern.Core
