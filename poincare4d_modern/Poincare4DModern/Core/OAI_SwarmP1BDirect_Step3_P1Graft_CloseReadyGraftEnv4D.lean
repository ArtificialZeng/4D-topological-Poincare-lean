import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P1Graft_03_PostGraftEnvTransport4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_43_ResolvedOutlets4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_45_GuardedDirectEndgame4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_46_ResolvedGraftInputs4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_43_CloseRichPiece2_4D

/-!
# Pillar 1B Direct V2 Step 3 — `P1Graft` Closure:
# Unconditional Closure of `CdxUltra3AGraftEnvOfReady`
(`OAI_SwarmP1BDirect_Step3_P1Graft_CloseReadyGraftEnv4D`)

Closes **`CdxUltra3AGraftEnvOfReady`** unconditionally by:
1. Resolving every guarded Stage-2 base lift in `L : CdxUltra3AGraftReadyLifts P0` via
   `p1Graft_resolve_single_handle`,
2. Performing simultaneous localized `(-)`-side Stage-6 grafting retaining every exterior
   meridian carrier via `cdxUltra3A_graft_of_resolvedLocal`, and
3. Transporting every pre-graft exterior height-3 dual across the graft via
   `p1Graft_transport_resolvedHandle_to_env` into `P1BStep3UniDualHandleEnv` on
   `L.Q.R.U_room (p181s3_s1_03_toOrigHdl base h) \ cdxUltra3A_Zraw L.Q.P0_thin`.

Unconditionally exports:
- **`Poincare4DModern.Core.p1Graft_graftEnvOfReady_uncond : CdxUltra3AGraftEnvOfReady`**
- **`Poincare4DModern.Core.p1Graft_step1_of_piece2Rich_only`**
- **`Poincare4DModern.Core.p1Graft_hP1B_3A_of_piece2Rich_only`**
- **`Poincare4DModern.Core.p1Graft_hP1B_v3_of_piece2Rich_only`**

Standard Lean dependencies only.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section P1GraftCloseReadyGraftEnv

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}
  {P0 : P1BStep3Prop181Step0Data C1 S0}

abbrev P1GraftReadyHandle (L : CdxUltra3AGraftReadyLifts P0) (h : CdxUltra3AHandleIdx S0) :=
  P1GraftResolvedHandlePkg (C1.T6 h.1) (S0.dec h.1) h.2.1 h.2.2.1
    (L.Q.R.U_room h) (cdxUltra3A_minusRoom L.Q.R h) (cdxUltra3A_Krest h)
    (cdxUltra3A_Zraw L.Q.P0_thin) (cdxUltra3A_localUpriv L h) (L.G h.1).K_priv

set_option maxHeartbeats 1800000 in
/-- Simultaneous single-handle resolution over all positive handles of a graft-ready lift packet. -/
theorem p1Graft_resolve_ready_handles (L : CdxUltra3AGraftReadyLifts P0) :
    Nonempty (∀ h : CdxUltra3AHandleIdx S0, P1GraftReadyHandle L h) := by
  classical
  have hEach (h : CdxUltra3AHandleIdx S0) : Nonempty (P1GraftReadyHandle L h) := by
    refine p1Graft_resolve_single_handle (L.B h) (L.Q.R.hRoom_open h)
      (disjoint_left.mpr fun _ hy hObs => H5.U_sub_ext h.1 (L.Q.R.hRoom_sub h (subset_closure hy)) hObs)
      (L.Q.H.hUminus_sub h) (L.Q.H.hUminus_h2d h) (L.Q.H.hKrest_cl h)
      (L.Q.H.hKtor_disj_Uminus h) L.Q.H.hZ_cl (L.Q.H.hZ_disj_Uminus h)
      (L.Q.H.hZ_disj_r3 h) (L.G h.1).hK_cpt (L.G h.1).hK_W
      (cdxUltra3A_localUpriv L h) (fun i₃ i₄ i₅ => (L.G h.1).hU_open _)
      (fun i₃ i₄ i₅ => cdxUltra3A_localUpriv_r45 L h ⟨i₃, i₄, i₅⟩) ?_
      (cdxUltra3A_localDparent h) (fun _ _ _ => S0.D_parent_dif h.1 _)
      (fun _ _ _ => S0.D_parent_germ h.1 _) (fun _ _ _ => (L.G h.1).hParent _)
    intro i₃ q q' hne
    exact cdxUltra3A_localUpriv_pw L h (fun he => hne (eq_of_heq (Sigma.mk.inj he).2))
  exact ⟨fun h => Classical.choice (hEach h)⟩

/-- Convert a resolved handle into the local graft packet retaining `range D_ext.disc.framing`. -/
def p1Graft_resolvedGraftLocal_of_handle
    (L : CdxUltra3AGraftReadyLifts P0) (k : OG.κ)
    (a : CdxS1PosHandle (S0.dec k))
    (R : P1GraftReadyHandle L ⟨k, a.1, a.2⟩) :
    CdxUltra3AResolvedGraftLocal L k a := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let At (q : CdxUltra3AResolvedTail k a) :
      CdxS1GraftAt L.Q.P0_thin k (cdxS1_posHandleStage5Equiv (S0.dec k) ⟨a, q⟩) := {
    U_priv := (L.G k).U (cdxS1_posHandleStage5Equiv (S0.dec k) ⟨a, q⟩)
    hU_open := (L.G k).hU_open _
    hU_sub := (L.G k).hU_sub _
    hU_extra := L.hProtected k _
    V_priv := R.V_priv q
    hV_open := R.hVpriv_open q
    hV_sub := cdxUltra3A_resolvedV_clean L k a (R.hVpriv_sub_Uminus q)
    hV_keep := cdxUltra3A_resolvedV_keep L k a (R.hVpriv_sub_Uminus q)
      (R.hVpriv_disj_r2 q) (R.hVpriv_disj_r3 q) (R.hVpriv_disj_r345 q)
    stage_new := R.stage_new q
    W_new := R.W_new q
    Φ_new := R.Φ_new q
    D_st := R.D_st q
    hW_open := R.hWn_open q
    hStage_W := R.hSn_sub_W q
    hStage_U := R.hSn_int_U q
    hΦ_cd := R.hΦn_cd q
    hΦ_inj := R.hΦn_inj q
    hΦ_bij := R.hΦn_bij q
    hΦ_clean := cdxUltra3A_resolvedV_clean L k a (R.hΦn_Uminus q)
    hΦ_int := R.hΦn_int_V q
    hΦ_germ := R.hΦn_germ q
    hStage_germ := R.hSn_germ q
    hD_dif := R.hDst_dif q
    hD_germ := R.hDst_germ q
    hD_U := R.hDst_in_U q
    hD_avoid := R.hDst_avoid q
    hD_pw := R.hDst_pw q }
  exact {
    atTail := At
    hUeq := fun _ => rfl
    hVroom := fun q => (R.hVpriv_sub_Uminus q).trans (L.Q.H.hUminus_sub ⟨k, a.1, a.2⟩)
    hVpw := R.hVpriv_pw
    A_ext := Set.range R.D_ext.disc.framing
    hAcpt := isCompact_range R.D_ext.disc.framing.continuous
    hAroom := R.hDext_clean.trans (sdiff_subset.trans (inter_subset_right.trans subset_closure))
    hAguard := R.hDext_disj_Kpriv
    hV_A := fun q => (R.hVpriv_disj_TM q).mono_right subset_union_right }

set_option maxHeartbeats 2400000 in
/-- Perform simultaneous grafting on one tower `k` and transport every exterior dual into
a live post-graft `P1BStep3UniDualHandleEnv` on `U_room \ Zraw`. -/
theorem p1Graft_tower_graft_and_envs
    (hCol : P1BStep3CollarAndLShrunk C1)
    (L : CdxUltra3AGraftReadyLifts P0)
    (res : ∀ h : CdxUltra3AHandleIdx S0, P1GraftReadyHandle L h)
    (k : OG.κ) :
    ∃ B : CdxS1GraftedBase L.Q.P0_thin k,
      Nonempty (∀ (i₁ : B.dec.r₁.Outlet) (i₂ : {o : (B.dec.r₂ i₁).Outlet // B.dec.isPlus2 o = true}),
        P1BStep3UniDualHandleEnv B.T6 B.dec i₁ i₂.1
          (L.Q.R.U_room ⟨k, B.hr1_eq ▸ i₁, ⟨B.hr2_eq i₁ ▸ i₂.1, by
            have hcast : ∀ {r₂ r₂' : TowerStage .uncapped} (e : r₂ = r₂') (o : r₂.Outlet),
                (e ▸ o : r₂'.Outlet).1.2 = o.1.2 := fun e _ => by subst e; rfl
            simpa only [SixLevelTowerDecomp.isPlus2, hcast (B.hr2_eq i₁) i₂.1] using i₂.2⟩⟩ \
            cdxUltra3A_Zraw L.Q.P0_thin)) := by
  classical
  let dec := S0.dec k
  let loc : ∀ a : CdxS1PosHandle dec, CdxUltra3AResolvedGraftLocal L k a :=
    fun a => p1Graft_resolvedGraftLocal_of_handle L k a (res ⟨k, a.1, a.2⟩)
  let G_in := cdxUltra3A_resolvedGraftInput L k loc
  obtain ⟨B, hTow, hDec, hA_in_BW, hΦ_eq, _, hΦ_new⟩ := cdxUltra3A_graft_of_resolvedLocal L k loc
  refine ⟨B, ⟨fun i₁ i₂ => ?_⟩⟩
  let i₁₀ := B.hr1_eq ▸ i₁
  let i₂₀ := B.hr2_eq i₁ ▸ i₂.1
  have hp₀ : dec.isPlus2 i₂₀ = true :=
    p1Graft_rebuilt_isPlus2_eq dec _ hTow B.dec hDec B.hr1_eq B.hr2_eq i₁ i₂.1 ▸ i₂.2
  let a₀ : CdxS1PosHandle dec := ⟨i₁₀, ⟨i₂₀, hp₀⟩⟩
  let h₀ : CdxUltra3AHandleIdx S0 := ⟨k, i₁₀, ⟨i₂₀, hp₀⟩⟩
  exact p1Graft_transport_resolvedHandle_to_env hCol G_in B hTow hDec
    (hΦ_eq.mono subset_union_left) hΦ_new i₁ i₂.1 i₂.2
    ((L.Q.R.hRoom_open h₀).sdiff L.Q.H.hZ_cl)
    (disjoint_left.mpr fun _ hy hObs => H5.U_sub_ext k (L.Q.R.hRoom_sub h₀ (subset_closure hy.1)) hObs)
    (res h₀)
    (fun q => cdxUltra3A_resolvedGraftInput_stage_eq L k loc a₀ q)
    (fun q => cdxUltra3A_resolvedGraftInput_Φ_eq L k loc a₀ q)
    (hA_in_BW a₀)
    (fun jm hne => by
      obtain ⟨⟨a', q'⟩, rfl⟩ := (cdxS1_posHandleStage5Equiv dec).surjective jm
      have hVeq : G_in.V_priv (cdxS1_posHandleStage5Equiv dec ⟨a', q'⟩) = ((loc a').atTail q').V_priv := by
        change (cdxUltra3A_resolvedGraftAtAll L k loc _).V_priv = _
        rw [cdxUltra3A_resolvedGraftAtAll_apply]
      rw [hVeq]
      have ha_ne : a₀ ≠ a' := by
        intro haEq; subst haEq; exact hne rfl
      exact (cdxUltra3A_resolvedRooms_pairwise L k ha_ne).mono subset_closure
        (((loc a').hVroom q').trans subset_closure))

/-- **Unconditional Closure of `CdxUltra3AGraftEnvOfReady`** (`p1Graft_graftEnvOfReady_uncond`):
For every already-constructed guarded lift packet `L : CdxUltra3AGraftReadyLifts P0`, constructs
the localized Stage-6 grafted tower family `base` together with live per-handle
`P1BStep3UniDualHandleEnv` inside `L.Q.R.U_room (p181s3_s1_03_toOrigHdl base h) \ cdxUltra3A_Zraw L.Q.P0_thin`. -/
theorem p1Graft_graftEnvOfReady_uncond : CdxUltra3AGraftEnvOfReady := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 L
  obtain ⟨res⟩ := p1Graft_resolve_ready_handles L
  choose base hEnv_k using fun k => p1Graft_tower_graft_and_envs hCol L res k
  exact ⟨base, ⟨fun h => (Classical.choice (hEnv_k h.1)) h.2.1 h.2.2⟩⟩

/-- Frozen Prop. 18.1 Step 1 reduced solely to `P1BStep3P181S3_S1_Piece2Rich`. -/
theorem p1Graft_step1_of_piece2Rich_only
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  cdxUltra3A_step1_of_ready_graft_env_and_piece2 p1Graft_graftEnvOfReady_uncond hP2

/-- Frozen `Step3Sub1` reduced solely to `P1BStep3P181S3_S1_Piece2Rich`. -/
theorem p1Graft_hP1B_3A_of_piece2Rich_only
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  cdxUltra3A_hP1B_3A_of_ready_graft_env_and_piece2 p1Graft_graftEnvOfReady_uncond hP2

/-- **Frozen `Poincare4DModern.Core.hP1B_v3` Reduced Solely to `P1BStep3P181S3_S1_Piece2Rich`**! -/
theorem p1Graft_hP1B_v3_of_piece2Rich_only
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    Poincare4DModern.Core.hP1B_v3 :=
  cdxUltra3A_hP1B_v3_of_ready_graft_env_and_piece2 p1Graft_graftEnvOfReady_uncond hP2

/-- **Unconditional Closure of Frozen Prop. 18.1 Step 1**! -/
theorem p1Graft_step1_uncond : P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  p1Graft_step1_of_piece2Rich_only cdxS2P2_step1_piece2Rich_uncond

/-- **Unconditional Closure of Frozen `Step3Sub1`**! -/
theorem p1Graft_hP1B_3A_uncond :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1Graft_hP1B_3A_of_piece2Rich_only cdxS2P2_step1_piece2Rich_uncond

/-- **Unconditional Closure of Frozen Pillar B (`Poincare4DModern.Core.hP1B_v3`)**! -/
theorem p1Graft_hP1B_v3_uncond : Poincare4DModern.Core.hP1B_v3 :=
  p1Graft_hP1B_v3_of_piece2Rich_only cdxS2P2_step1_piece2Rich_uncond

end P1GraftCloseReadyGraftEnv

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1Graft_resolve_ready_handles
#print axioms Poincare4DModern.Core.p1Graft_tower_graft_and_envs
#print axioms Poincare4DModern.Core.p1Graft_graftEnvOfReady_uncond
#print axioms Poincare4DModern.Core.p1Graft_step1_of_piece2Rich_only
#print axioms Poincare4DModern.Core.p1Graft_hP1B_3A_of_piece2Rich_only
#print axioms Poincare4DModern.Core.p1Graft_hP1B_v3_of_piece2Rich_only
#print axioms Poincare4DModern.Core.p1Graft_step1_uncond
#print axioms Poincare4DModern.Core.p1Graft_hP1B_3A_uncond
#print axioms Poincare4DModern.Core.p1Graft_hP1B_v3_uncond
