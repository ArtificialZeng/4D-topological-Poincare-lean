import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_01_RichStep1Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04A_Prop181Step0_CleanRooms4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

set_option maxHeartbeats 800000 in
/-- Step 1 P2: compact retagged plus cap cores have locally finite open
control rooms avoiding the entire clean-sphere family, foreign bases, and
ambient obstacles. The bound on the original cap core is unchanged. -/
theorem cdxUltra3A_rich_cap_core_rooms
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet),
      P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (hScap : ∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier (range (P1.cap7_pos l t).disc.disc.core))
    (hSmix : ∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    ∃ V : A → Set M,
      (∀ a, IsOpen (V a)) ∧ LocallyFinite V ∧
      (∀ a, range (P1.cap7_pos a.1 a.2).disc.disc.core ⊆ V a) ∧
      (∀ a, Disjoint (V a) OG.obstacleWExt) ∧
      (∀ a l i₁, Disjoint (V a) (S_clean l i₁).closedCarrier) ∧
      (∀ a l, a.1 ≠ l → Disjoint (V a) (P1.T6₁ l).baseCarrier) ∧
      (∀ a x, x ∈ V a →
        P1BStep3MixedChain r ε 1 1 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  classical
  intro A
  let B := Σ k, (P1.dec₁ k).r₁.Outlet
  let Z_clean : Set M := ⋃ a : B, (S_clean a.1 a.2).closedCarrier
  have hS_lf : LocallyFinite (fun a : B => (S_clean a.1 a.2).closedCarrier) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 4) (m_del := 6)
      (by omega) (by omega) _ hSmix
  have hS_cl : IsClosed Z_clean :=
    hS_lf.isClosed_iUnion fun a => (S_clean a.1 a.2).isCompact_closedCarrier.isClosed
  let A_for (k l : OG.κ) : Set M := if l = k then ∅ else (P1.T6₁ l).baseCarrier
  let Z_for (k : OG.κ) : Set M := ⋃ l, A_for k l
  have hZfor_cl (k : OG.κ) : IsClosed (Z_for k) := by
    have hlf := p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (A_for k) fun l x hx => by
        dsimp only [A_for] at hx
        split_ifs at hx
        · exact hx.elim
        · exact p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx
    exact hlf.isClosed_iUnion fun l => by
      dsimp only [A_for]; split_ifs
      · exact isClosed_empty
      · exact (P1.T6₁ l).isCompact_baseCarrier.isClosed
  have hCap_core_eq (a : A) : range (P1.cap7_pos a.1 a.2).disc.disc.core =
      range (S0.cap7_gp a.1 (P1.ePlusTerm a.1 a.2).1).disc.disc.core := by
    ext x; simp only [mem_range, P1.hcap7_pos_core]
  let V (a : A) : Set M := {x | P1BStep3MixedChain r ε 1 1 x
    ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)} \
    (OG.obstacleWExt ∪ Z_clean ∪ Z_for a.1)
  have hV_mix (a : A) (x : M) (hx : x ∈ V a) :
      P1BStep3MixedChain r ε 1 1 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt) := hx.1
  refine ⟨V, fun a => (p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by omega)) _).sdiff
    ((OG.isClosed_obstacleWExt.union hS_cl).union (hZfor_cl a.1)), ?_, ?_, ?_, ?_, ?_, hV_mix⟩
  · exact p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 1) (m_del := 1)
      (by omega) (by omega) (fun k t => V ⟨k,t⟩) (fun k t => hV_mix ⟨k,t⟩)
  · intro a x hx
    refine ⟨?_, ?_⟩
    · rw [P1.hCol_eq]
      exact routeB_cap7_gp_mixedChain_1_1 S0 a.1 (P1.ePlusTerm a.1 a.2).1 (hCap_core_eq a ▸ hx)
    · rintro ((hobs | hs) | hf)
      · exact disjoint_left.mp (P1.cap7_pos a.1 a.2).disc.disc.disjoint_K
          ((P1.cap7_pos a.1 a.2).disc.disc.range_core_subset hx) hobs
      · rcases mem_iUnion.mp hs with ⟨b, hb⟩
        exact disjoint_left.mp (hScap b.1 b.2 a.1 a.2) hb hx
      · rcases mem_iUnion.mp hf with ⟨l, hl⟩
        dsimp only [A_for] at hl; split_ifs at hl with he
        · exact hl
        · have h0 := S0.cap7_foreign_base a.1 (P1.ePlusTerm a.1 a.2).1 l (Ne.symm he)
          have hxx : x ∈ range (S0.cap7_gp a.1 (P1.ePlusTerm a.1 a.2).1).disc.disc.framing :=
            (S0.cap7_gp a.1 (P1.ePlusTerm a.1 a.2).1).disc.disc.range_core_subset (hCap_core_eq a ▸ hx)
          rcases P1.hbase_sub l hl with hb | hb
          · exact disjoint_left.mp h0 hxx hb
          · rcases mem_iUnion.mp hb with ⟨i, hi⟩
            exact disjoint_left.mp (P0.U_clean_disj_for_cap7 l i a.1 he (P1.ePlusTerm a.1 a.2).1)
              (subset_closure hi) (hCap_core_eq a ▸ hx)
  · intro a; exact disjoint_left.mpr fun _ hx hK => hx.2 (Or.inl (Or.inl hK))
  · intro a l i₁; exact disjoint_left.mpr fun _ hx hS => hx.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l,i₁⟩, hS⟩)))
  · intro a l hne; exact disjoint_left.mpr fun x hx hb =>
      hx.2 (Or.inr (mem_iUnion.mpr ⟨l, by
        dsimp only [A_for]; rw [ite_eq_right (Ne.symm hne)]; exact hb⟩))

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_rich_cap_core_rooms
