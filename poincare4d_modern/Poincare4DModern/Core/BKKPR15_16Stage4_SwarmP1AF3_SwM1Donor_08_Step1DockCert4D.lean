/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_ChainDAGToHP1Av34D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1DockAndBends4D

/-!
# Step 1 Dock & Bend Certificate from Compiled Docks (`SwM1Donor_08_Step1DockCert4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_08_Step1DockCert4D`)

Survival-gate verification (`CLAUDE-CMD-43` `#571`/`#572`/`#581`/`#588`) of the `15:15` revised
`SwFinal_99B_ChainDAGToHP1Av34D.SwFinal99BStep1InstAPack` dock & quarter-bend contract (`≤ 8 KB`):
combines compiled `SwFinal_99B_Step1Docks4D.swFinal99B_step1_upgraded_AB_docks` (upgraded from
`SwFinal_GroupA6.swFinalGroupA6_simultaneous_AB_docks_in_baseRooms`) with compiled
`SwFinal_99B_Step1Bends4D.swFinal99B_step1_allSlots_bends_of_flankDocks` and `SwFinal99BStep0Env`
to derive ALL 5 dock/bend fields (`hDock_A4`, `hRim_bend`, `hBend_outerRim`, `hBend_geom`,
`hBase_dockStripClear`) and assemble verbatim `SwFinal99BStep1InstAPack` for any base-cap family
satisfying `SwFinal98BInstAPack`, `hBase_clear_Zout`, and the `SwFinal_GroupA0B` `s = 1` rim-match
and `17/16` kept-base bounds.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Step1DockCert

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- **Main survival-gate certificate (`swFinal99B_step1_dockCert_of_compiledDocks`)**:
Combines compiled `swFinal99B_step1_upgraded_AB_docks` (from `SwFinal_GroupA6`) with compiled
`swFinal99B_step1_allSlots_bends_of_flankDocks` and `SwFinal99BStep0Env`, deriving ALL 5 dock/bend
fields (`hDock_A4`, `hRim_bend`, `hBend_outerRim`, `hBend_geom`, `hBase_dockStripClear`) and
assembling verbatim `SwFinal99BStep1InstAPack` for any base-cap family satisfying
`SwFinal98BInstAPack`, `hBase_clear_Zout`, and the `SwFinal_GroupA0B` `s = 1` rim-match and
`17/16` kept-base bounds. -/
theorem swFinal99B_step1_dockCert_of_compiledDocks
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : SwFinal99BThinCap R false} {CB_ext : SwFinal99BThinCap R true}
    {r_unell δ_far b_clif : Qv.Q.S.κ → ℝ}
    {x₀ : Qv.Q.S.κ → ClosedD2} {δ₀ ρ_graph : Qv.Q.S.κ → ℝ}
    {a_k : Qv.Q.S.κ → Euc 2 → Euc 2} {φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2}
    {r_u ε_post : Qv.Q.S.κ → ℝ} {Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4}
    {d_thin r_exp ρ_cap : Bool × S2BPuncIdx Sel → ℝ}
    {K_out_slot K_out_env : Bool × S2BPuncIdx Sel → Set M} {Z_out_env : Set M}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (hEnv : SwFinal99BStep0Env R CA_ext CB_ext r_res r_unell δ_far b_clif x₀ δ₀ ρ_graph
      a_k φ_cut r_u ε_post Φ_l d_thin r_exp ρ_cap K_out_slot K_out_env Z_out_env)
    (t_p lam : S2BPuncIdx Sel → ℝ) (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q →
      (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 → lam p / 4 + lam q / 4 < |t_p p - t_p q|)
    (σ_n : S2BPuncIdx Sel → Bool) (scale dv_fac : S2BPuncIdx Sel → ℝ)
    (hscale0 : ∀ p, 0 < scale p) (hscale_le : ∀ p, scale p ≤ 1 / 8192)
    (hdvf0 : ∀ p, 0 < dv_fac p) (hdvf_le : ∀ p, dv_fac p ≤ 1) :
    ∃ (W_cross : S2BPuncIdx Sel → Set M) (c_tot : S2BPuncIdx Sel → ℝ)
      (Φ_sub : S2BPuncIdx Sel → Euc4 → M) (U_entry : S2BPuncIdx Sel → Set M)
      (Z_flank : Set M) (A_bend : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M),
      (∀ p, IsOpen (W_cross p) ∧ W_cross p ⊆ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env p) ∧
      (∀ p, IsOpen (U_entry p) ∧ U_entry p ⊆ Φ_sub p '' swFinalGroupA4Usub) ∧
      (IsClosed Z_flank ∧ (∀ z, Disjoint (Set.range (G.C z).disc.core) Z_flank)) ∧
      (∀ i : Bool × S2BPuncIdx Sel, ∀ w ∈ swFinalGroupA4Usub,
        3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 < ‖euc4SndCLM w‖ →
        Φ_sub i.2 w ∈ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i ∧
        Φ_sub i.2 w ∉ swFinalE1ThinDonorUnion R ∪ Z_out_env) ∧
      ∀ (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
        (R_src : SwFinalGroupFPosIdx Sel → ℝ) (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
        (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ),
        SwFinal98BInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p →
        (∀ x, Disjoint (swFinalBasePunc C u δ x) Z_out_env) →
        (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
          let i := swFinalGroupF_slot Sel x j
          let s_sig : ℝ := if σ_n i.2 then 1 else -1
          let δ_r : ℝ := dv_fac i.2 * (scale i.2 / 9)
          (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
            Φ_sub i.2 (if i.1 then
              WithLp.toLp 2 ![scale i.2 * q.1.2.1 0, 1 / 2 + s_sig * δ_r * q.1.2.1 1,
                (17 / 16) * q.1.1.1 0, (17 / 16) * q.1.1.1 1]
            else
              WithLp.toLp 2 ![scale i.2 * q.1.2.1 0, -(1 / 2) - s_sig * δ_r * q.1.2.1 1,
                -((17 / 16) * q.1.1.1 0), (17 / 16) * q.1.1.1 1])) →
        (∀ p x (w : Euc4), w ∈ swFinalGroupA4Usub → 3 / 8 < |w 1| → |w 1| < 5 / 8 →
          1 < ‖euc4SndCLM w‖ → Φ_sub p w ∈ swFinalBasePunc C u δ x → (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖) →
        SwFinal99BStep1InstAPack R CA_ext CB_ext Z_out_env C R_src u δ ε_p
          t_p lam c_tot scale dv_fac σ_n Φ_sub A_bend := by
  obtain ⟨W_cross, c_tot, Φ_sub, U_entry, Z_flank, hW_open, hW_base, _, _, hct, hcd, hbij, hinj,
      hΦW, hpw, hlf, hMod, hWall, _, _, hEval, hUent, _, _, hZflank, hFlankCores, hFlankSlot⟩ :=
    swFinal99B_step1_upgraded_AB_docks hFull h04A hEnv.hClosed
      (fun k j => (hEnv.hStage1Tori k j).symm) t_p lam hlam htp hsep
  obtain ⟨A_bend, hBend_in, hBend_out, hBend_pw, hBend_lf, hBend_slot, hBend_disj, hBend_geom⟩ :=
    swFinal99B_step1_allSlots_bends_of_flankDocks (sep := sep) hcd hbij hinj hpw hlf hFlankSlot
      σ_n scale dv_fac hscale0 hscale_le hdvf0 hdvf_le
  refine ⟨W_cross, c_tot, Φ_sub, U_entry, Z_flank, A_bend,
    fun p => ⟨hW_open p, hW_base p⟩, hUent, ⟨hZflank.1, hZflank.2.1⟩, hFlankSlot, ?_⟩
  intro C R_src u δ ε_p hInstA hBase_Z hRim_A0B hKept_A0B
  have hDock_subN (p : S2BPuncIdx Sel) : Φ_sub p '' swFinalGroupA4Usub ⊆
      swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel (true, p)) :=
    (hΦW p).trans ((hW_base p).trans Set.inter_subset_left)
  have hDock_disj (p : S2BPuncIdx Sel) : Disjoint (Φ_sub p '' swFinalGroupA4Usub)
      (swFinalTopAll CA_ext CB_ext ∪ swFinalE1ThinDonorUnion R ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_out_env) := by
    rw [Set.disjoint_left]; intro y hy hObs
    have hBR : y ∈ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env p := hW_base p (hΦW p hy)
    have hZ : y ∉ swFinalGroupA6ZDockFull sep G Sel R CA_ext CB_ext Z_out_env p := hBR.2
    rcases hObs with ((hT | hD) | hW) | hZout
    · exact hZ (Or.inl (Or.inl (Or.inl (Or.inl hT))))
    · exact hZ (Or.inl (Or.inl (Or.inl (Or.inr hD))))
    · exact hZ (Or.inl (Or.inl (Or.inr (Or.inr hW))))
    · exact hZ (Or.inl (Or.inl (Or.inr (Or.inl hZout))))
  exact
    { hInstA := hInstA
      hBase_clear_Zout := hBase_Z
      hDock_A4 :=
        ⟨fun p => ⟨(hlam p).1, (hlam p).2, (hct p).1, (hct p).2, hscale0 p, hscale_le p, hdvf0 p, hdvf_le p⟩,
         htp, hcd, hbij, hinj, hpw, hlf, hDock_subN, hDock_disj,
         fun p w hw hlo hhi hgt1 _ => (hFlankCores p w hw hlo.le hhi.le hgt1.le).2.1,
         fun i w hw hlo hhi hgt1 => (hFlankSlot i w hw hlo hhi hgt1).1,
         hMod, hWall, hEval⟩
      hRim_bend := fun x j q => by
        have hr := hRim_A0B x j q
        rcases hslot : swFinalGroupF_slot Sel x j with ⟨b, p⟩
        simp only [hslot] at hr ⊢
        cases b
        · exact (hBend_in p q).2.trans (by simpa using hr.symm)
        · exact (hBend_in p q).1.trans (by simpa using hr.symm)
      hBend_outerRim := hBend_out
      hBend_geom := ⟨hBend_pw, hBend_lf, hBend_slot, hBend_disj, hBend_geom⟩
      hBase_dockStripClear := fun p x w hw hlo hhi hgt1 hlt17 hmem =>
        not_le.mpr hlt17 (hKept_A0B p x w hw hlo hhi hgt1 hmem) }

end Step1DockCert

#print axioms Poincare4DModern.Core.swFinal99B_step1_dockCert_of_compiledDocks

end Poincare4DModern.Core
