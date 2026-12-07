import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_23_RebaseRichP1_4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_45_GuardedDirectEndgame4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_13_CloseRichP3_4D

/-!
# Literal arbitrary-input Piece-1 endgame

The fresh-witness proof of Step 1 and the literal rich Piece 1 have
different obligations. The latter must retain the supplied P0 raw
carrier. This reduction accepts carrier-monotone guarded thinning,
then assembles the original rich target without replacing its premise.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- Exactly the local source guard, retaining the arbitrary original
Step-0 packet by carrier monotonicity. -/
def CdxS1GuardedParentThinning : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0),
    ∃ Q : P1BStep3Prop181Step0Data C1 S0,
      Q.U_clean = P0.U_clean ∧
      (∀ k i, (Q.S_raw k i).closedCarrier ⊆ (P0.S_raw k i).closedCarrier) ∧
      (∀ k i, (Q.S_raw k i).mvfClosedCarrier ⊆ (P0.S_raw k i).mvfClosedCarrier) ∧
      (∀ k j, Disjoint (S0.D_parent k j '' zeroSlice (ball (0 : ℂ) 1))
        (cdxS1_protectedDomain Q k))

theorem cdxS1_piece1Rich_of_guarded_kernels
    (hThin : CdxS1GuardedParentThinning) (hEnv : CdxUltra3AGraftEnvOfReady) :
    P1BStep3P181S3_S1_Piece1Rich := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0
  obtain ⟨Q,hU,hC,hM,hParent⟩ := hThin ε P OG D H5 C1 S0 P0
  obtain ⟨L⟩ := cdxUltra3A_graftReadyLifts hCol Q hParent
  obtain ⟨base,⟨env⟩⟩ := hEnv ε P OG D H5 C1 hCol S0 Q L
  let eH := p181s3_s1_03_toOrigHdl base
  have heH_inj : Injective eH := p181s3_s1_03_toOrigHdl_injective base
  let W (h : P181S3PlusHdl (fun k => (base k).T6) (fun k => (base k).dec)) : Set M :=
    L.Q.R.U_room (eH h) \ cdxUltra3A_Zraw L.Q.P0_thin
  obtain ⟨R⟩ := p1bStep3_p181s3_s1_03_piece1Rich_of_graftedBase_and_envs hCol Q L.Q.P0_thin
    L.Q.hC L.Q.hM L.Q.hU base W
    (fun h => (L.Q.R.hRoom_open (eH h)).sdiff L.Q.H.hZ_cl)
    (fun h => sdiff_subset.trans (subset_closure.trans (L.Q.R.hRoom_sub (eH h))))
    (fun _ _ hne => (L.Q.R.hRoom_pw (heH_inj.ne hne)).mono
      (sdiff_subset.trans subset_closure) (sdiff_subset.trans subset_closure))
    (fun _ l j => disjoint_left.mpr fun _ hx hs => hx.2 (mem_iUnion.mpr ⟨⟨l,j⟩,hs⟩))
    (fun h l t => by
      have he : range ((base l).cap7_pos t).disc.disc.core =
          cdxUltra3A_capCore S0 ⟨l,(base l).ePlusTerm t⟩ := by
        ext y; simp [cdxUltra3A_capCore, (base l).hcap7_pos_core]
      rw [he]
      exact (L.Q.R.hRoom_cap (eH h) ⟨l,(base l).ePlusTerm t⟩).mono_left
        (sdiff_subset.trans subset_closure))
    (fun h j hn => by
      rw [(base j.1).hPlus_h2_img_eq j.2.1 j.2.2.1 j.2.2.2]
      exact (L.Q.R.hRoom_other (eH h) (eH j) (heH_inj.ne hn)).mono_left
        (sdiff_subset.trans subset_closure))
    env
  exact ⟨cdxS1_rebase_rich_piece1 R hU hC hM⟩

theorem cdxS1_step1_of_guarded_kernels
    (hThin : CdxS1GuardedParentThinning) (hEnv : CdxUltra3AGraftEnvOfReady)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  cdxS1_step1_of_two_rich_pieces (cdxS1_piece1Rich_of_guarded_kernels hThin hEnv) hP2

theorem cdxS1_hP1B_v3_of_guarded_kernels
    (hThin : CdxS1GuardedParentThinning) (hEnv : CdxUltra3AGraftEnvOfReady)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    Poincare4DModern.Core.hP1B_v3 :=
  cdxS1_hP1B_v3_of_two_rich_pieces (cdxS1_piece1Rich_of_guarded_kernels hThin hEnv) hP2

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_piece1Rich_of_guarded_kernels
#print axioms Poincare4DModern.Core.cdxS1_step1_of_guarded_kernels
#print axioms Poincare4DModern.Core.cdxS1_hP1B_v3_of_guarded_kernels
