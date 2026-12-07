import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_12_ThinPrecontractData4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_02_GraftAndRetag4D

/-!
# Assembly of rich Piece 1 from clean exterior-handle packets

The normal-thinned precontract data can be the input to a local
handle splitter while the conclusion is indexed by the original Step-0
data. All actual clean carrier and room witnesses are transported.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Assembly

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

/-- Geometric output of a local exterior-handle split. The two
base clearance statements and transverse-sign transfer are derived
rather than supplied as extra fields. -/
structure CdxUltra3A_CleanSplitData
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (W : Set M)
    (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W) where
  S_A2 : P1BStep3UniDualHandleSlot env
  U_A1 : Set M
  V_ext : Set M
  O_F : Set M
  b_A1 : FramedDiskBoundary M OG.obstacleWExt
  T_A1 : SmoothModelGrope4D b_A1 3
  D_A1 : SmoothCap4D b_A1
  b_F : FramedDiskBoundary M OG.obstacleWExt
  F_patch : CInfFramedDisc b_F
  z_patch : ClosedD2 → ℂ
  r_g : ℝ
  hUA1_open : IsOpen U_A1
  hUA1_cpt : IsCompact (closure U_A1)
  hUA1_cl_sub : closure U_A1 ⊆ W \ T6.baseCarrier
  hVext_open : IsOpen V_ext
  hVext_sub : V_ext ⊆ W
  hOF_open : IsOpen O_F
  hOF_sub : O_F ⊆ W
  hUA1_disj_OF : Disjoint U_A1 O_F
  hTA1_sub_UA1 : T_A1.carrier ⊆ U_A1
  hDA1_sub_Vext : range D_A1.disc.framing ⊆ V_ext
  hTA1_inter_D : T_A1.bodyCarrier ∩ range D_A1.disc.framing = range b_A1.map
  hTA1_open_disj_D : Disjoint T_A1.openCapsCarrier (range D_A1.disc.framing)
  hDA1_inj : Set.InjOn D_A1.disc.framing univ
  hF_inj : Function.Injective F_patch.framing
  hF_bij : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p))
  hF_sub_OF : range F_patch.framing ⊆ O_F
  hz_cont : Continuous z_patch
  hz_inj : Function.Injective z_patch
  hz_props : ∀ x : ClosedD2,
    z_patch x ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2) ∧
    F_patch.core x = T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization
      ((dec.r₃ i₁ i₂).surface.sites.planeInclusion (z_patch x)))
  hHit₀ : D_A1.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
    F_patch.extMap (euc2ProdToEuc4 (0, 0))
  hUniq₀ : ∀ x : ClosedD2, D_A1.disc.core x ∈ range F_patch.core →
    x = ⟨0, mem_closedBall_self zero_le_one⟩
  hTr₀ : IsManifoldTransverseAt 4 (discCoreMap4D D_A1.disc)
    (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0 0
  hBall_rg_sub : closedBall (z_patch ⟨0, mem_closedBall_self zero_le_one⟩) r_g ⊆
    z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
  hDA1_r3_in_rg : range D_A1.disc.framing ∩ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
    T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization ''
      ((dec.r₃ i₁ i₂).surface.sites.planeInclusion ''
        ball (z_patch ⟨0, mem_closedBall_self zero_le_one⟩) r_g))
  hSA2_disj_A1 : Disjoint S_A2.closedCarrier (closure U_A1 ∪ range D_A1.disc.framing ∪ range F_patch.framing)
  hDA1_disj_base_nonR3 : Disjoint (range D_A1.disc.framing)
    (T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image)

set_option maxHeartbeats 2200000 in
/-- Clean split geometry relative to the normal-thinned data suffices
for rich Piece 1 indexed by the original Step-0 input. -/
theorem cdxUltra3A_piece1Rich_of_cleanSplit
    (P0 P0' : P1BStep3Prop181Step0Data C1 S0)
    (hC : ∀ k i₁, (P0'.S_raw k i₁).closedCarrier ⊆ (P0.S_raw k i₁).closedCarrier)
    (hM : ∀ k i₁, (P0'.S_raw k i₁).mvfClosedCarrier ⊆ (P0.S_raw k i₁).mvfClosedCarrier)
    (hU : P0'.U_clean = P0.U_clean)
    (base : ∀ k, CdxS1GraftedBase P0' k)
    (W : P181S3PlusHdl (fun k => (base k).T6) (fun k => (base k).dec) → Set M)
    (env : ∀ h, P1BStep3UniDualHandleEnv (base h.1).T6 (base h.1).dec h.2.1 h.2.2.1 (W h))
    (sp : ∀ h, CdxUltra3A_CleanSplitData (base h.1).T6 (base h.1).dec h.2.1 h.2.2.1 (W h) (env h))
    (hW_open : ∀ h, IsOpen (W h))
    (hW_sub : ∀ h, W h ⊆ H5.U h.1)
    (hW_pw : Pairwise fun h₁ h₂ => Disjoint (W h₁) (W h₂))
    (hW_S : ∀ h l j₁, Disjoint (W h) (P0'.S_raw l j₁).closedCarrier)
    (hW_C : ∀ h l t, Disjoint (W h) (range ((base l).cap7_pos t).disc.disc.core))
    (hW_H : ∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (W h₁)
        ((base h₂.1).T6.Φ '' ((base h₂.1).dec.h₂ h₂.2.1 h₂.2.2.1).support)) :
    Nonempty (P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) := by
  classical
  let T6₁ := fun k => (base k).T6
  let dec₁ := fun k => (base k).dec
  let H := P181S3PlusHdl T6₁ dec₁
  have hDclear (h : H) :
      Disjoint (range (sp h).D_A1.disc.framing)
        ((T6₁ h.1).baseCarrier \ range (sp h).F_patch.core) ∧
      (∀ x : ClosedD2, (sp h).D_A1.disc.core x ∈ (T6₁ h.1).baseCarrier →
        x = ⟨0, mem_closedBall_self zero_le_one⟩) :=
    cdxUltra3A_patch_clearance (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1
      (sp h).F_patch (sp h).D_A1 (sp h).z_patch (fun x => ((sp h).hz_props x).2)
      (sp h).hBall_rg_sub (sp h).hDA1_r3_in_rg
      (sp h).hDA1_disj_base_nonR3 (sp h).hUniq₀
  exact ⟨{
    T6₁ := T6₁
    dec₁ := dec₁
    hL_img_sub := fun k => (base k).hL_img_sub
    hΦ_eqOn_r1r2 := fun k => (base k).hΦ_eqOn_r1r2
    hCol_eq := fun k => (base k).hCol_eq
    hr1_eq := fun k => (base k).hr1_eq
    hr2_eq := fun k i₁ => (base k).hr2_eq i₁
    h1_sub := fun k i₁ => by simpa only [hU] using (base k).h1_sub i₁
    hbase_sub := fun k => by simpa only [hU] using (base k).hbase_sub
    hminus_term_sub := fun k t => by simpa only [hU] using (base k).hminus_term_sub t
    hPlus_h2_img_eq := fun k i₁ i₂ h => (base k).hPlus_h2_img_eq i₁ i₂ h
    ePlusTerm := fun k => (base k).ePlusTerm
    cap7_pos := fun k t => (base k).cap7_pos t
    hcap7_pos_core := fun k t u => (base k).hcap7_pos_core t u
    hcap7_pos_fr := fun k t => (base k).hcap7_pos_fr t
    S_raw_thin := P0'.S_raw
    hSraw_thin_car := hC
    hSraw_thin_mvf := hM
    hSraw_thin_in_W := fun k i₁ => (base k).hSR_in_W i₁
    W_h := W
    U_A1 := fun h => (sp h).U_A1
    V_ext := fun h => (sp h).V_ext
    O_F := fun h => (sp h).O_F
    hWh_open := fun h => hW_open h
    hWh_sub_H5U := hW_sub
    hWh_pw := hW_pw
    hWh_disj_Sraw := fun h l j₁ => hW_S h l j₁
    hWh_disj_cap7 := fun h l t => hW_C h l t
    hWh_disj_other_h2 := hW_H
    hUA1_open := fun h => (sp h).hUA1_open
    hUA1_cpt := fun h => (sp h).hUA1_cpt
    hUA1_cl_sub := fun h => (sp h).hUA1_cl_sub
    hVext_open := fun h => (sp h).hVext_open
    hVext_sub_W := fun h => (sp h).hVext_sub
    hOF_open := fun h => (sp h).hOF_open
    hOF_sub_W := fun h => (sp h).hOF_sub
    hUA1_disj_OF := fun h => (sp h).hUA1_disj_OF
    b_F := fun h => (sp h).b_F
    F_patch := fun h => (sp h).F_patch
    z_patch := fun h => (sp h).z_patch
    hF_inj := fun h => (sp h).hF_inj
    hF_bij := fun h => (sp h).hF_bij
    hF_sub_OF := fun h => (sp h).hF_sub_OF
    hz_cont := fun h => (sp h).hz_cont
    hz_inj := fun h => (sp h).hz_inj
    hz_props := fun h => (sp h).hz_props
    hF_transv_of_plane := fun h =>
      cdxUltra3A_patch_transv_of_plane (T6₁ h.1) (dec₁ h.1) h.2.1 h.2.2.1
        (sp h).F_patch (sp h).hF_bij (sp h).z_patch (sp h).hz_cont (sp h).hz_props
    b_pos3 := fun h => (sp h).b_A1
    F_pos3 := fun h => (sp h).T_A1
    D_pos3 := fun h => (sp h).D_A1
    u₀ := fun _ => 0
    hu₀_open := fun _ => mem_ball_self zero_lt_one
    hFpos3_sub := fun h => (sp h).hTA1_sub_UA1
    hDpos3_sub_Vext := fun h => (sp h).hDA1_sub_Vext
    hFpos3_inter_D := fun h => (sp h).hTA1_inter_D
    hFpos3_open_disj_D := fun h => (sp h).hTA1_open_disj_D
    hDpos3_inj := fun h => (sp h).hDA1_inj
    hDpos3_hit0 := fun h => (sp h).hHit₀
    hDpos3_uniq0 := fun h => (sp h).hUniq₀
    hDpos3_tr0 := fun h => (sp h).hTr₀
    hDpos3_core_inter_base := fun h => (hDclear h).2
    hDpos3_fr_disj_otherBase := fun h => (hDclear h).1
    env_r3 := fun h => env h
    slot_r3 := fun h => (sp h).S_A2
    hSlot_disj_UA1 := fun h => (sp h).hSA2_disj_A1.mono_right
      (subset_union_left.trans subset_union_left)
    hSlot_disj_Dpos3 := fun h => (sp h).hSA2_disj_A1.mono_right
      ((sp h).D_A1.disc.range_core_subset.trans
        (subset_union_right.trans subset_union_left)) }⟩

end Assembly
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_piece1Rich_of_cleanSplit
