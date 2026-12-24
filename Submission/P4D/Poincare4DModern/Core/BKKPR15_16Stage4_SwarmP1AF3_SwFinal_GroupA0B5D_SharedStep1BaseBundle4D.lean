/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5C_DualGateWallAlignToInstA4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0B5D: Shared `rfl`-Aligned Step-1 / R1-D Base-Wall Spec & `hParBdry` Collar Pre-Shrink -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SharedStep1BaseBundle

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

/-- **Single Shared Concrete Base-Cap & Dock Spec (`SwFinalStep1BaseWallSpec`)**:
Pure-`Prop` contract shared by `SwFinal_GroupA0B5_ConcreteNeckCap4D.swFinalInstA_v3bBaseWall_concrete`
and `SwFinal_99B_Step1OfV3BBaseWall4D.swFinal99B_step1_of_v3bBaseWall` so `C`, `R_src`, `u`, `δ`,
`ε_p`, `t_p`, `lam`, `c_tot`, `scale`, `dv_fac`, `σ_n`, and `Φ_sub` match by `rfl` with zero glue
and zero `SwFinal_99B` import. -/
structure SwFinalStep1BaseWallSpec
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (Z_out_env : Set M)
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (R_src : SwFinalGroupFPosIdx Sel → ℝ)
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    (t_p lam c_tot scale dv_fac : S2BPuncIdx Sel → ℝ) (σ_n : S2BPuncIdx Sel → Bool)
    (W_cross : S2BPuncIdx Sel → Set M) (Φ_sub : S2BPuncIdx Sel → Euc4 → M) : Prop where
  hWall98B : SwFinal98BV3BBaseWall sep Sel C R_src u δ ε_p
  hInstA98B : SwFinal98BInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p
  hBase_clear_Zout : ∀ x, Disjoint (swFinalBasePunc C u δ x) Z_out_env
  hParams : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4 ∧ 0 < c_tot p ∧ c_tot p ≤ 1 / 16 ∧
    0 < scale p ∧ scale p ≤ 1 / 8192 ∧ 0 < dv_fac p ∧ dv_fac p ≤ 1
  htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
      -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4)
    else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)
  hW_base : ∀ p, W_cross p ⊆ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env p
  hΦW : ∀ p, Φ_sub p '' swFinalGroupA4Usub ⊆ W_cross p
  hcd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub
  hbij : ∀ p, ∀ z ∈ swFinalGroupA4Usub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)
  hinj : ∀ p, Set.InjOn (Φ_sub p) swFinalGroupA4Usub
  hpw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub)
  hlf : LocallyFinite (fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub)
  hFlankZero : ∀ p, ∀ w ∈ swFinalGroupA4Usub, 3 / 8 < |w 1| → |w 1| < 5 / 8 →
    1 < ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ < 17 / 16 → Φ_sub p w ∉ swFinalZeroCores G Sel
  hFlankSlot : ∀ i : Bool × S2BPuncIdx Sel, ∀ w ∈ swFinalGroupA4Usub,
    3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 < ‖euc4SndCLM w‖ →
    Φ_sub i.2 w ∈ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i ∧
    Φ_sub i.2 w ∉ swFinalE1ThinDonorUnion R ∪ Z_out_env
  hMod : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
    Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔
      ‖euc4SndCLM z‖ ≤ 1
  hWall : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
    ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) → Φ_sub p z ∉ v6StepDKbB Qv
  hEval : ∀ p (s₁ s₂ r_v : ℝ) (u_d : Euc 2), 3 / 4 ≤ r_v → ‖u_d‖ = 1 →
    (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
        (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u_d))) ∧
    (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
        (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
        ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u_d)))
  hRim_A0B : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
    let i := swFinalGroupF_slot Sel x j
    let s_sig : ℝ := if σ_n i.2 then 1 else -1
    let δ_r : ℝ := dv_fac i.2 * (scale i.2 / 9)
    (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
      Φ_sub i.2 (if i.1 then
        WithLp.toLp 2 ![scale i.2 * q.1.2.1 0, 1 / 2 + s_sig * δ_r * q.1.2.1 1,
          (17 / 16) * q.1.1.1 0, (17 / 16) * q.1.1.1 1]
      else
        WithLp.toLp 2 ![scale i.2 * q.1.2.1 0, -(1 / 2) - s_sig * δ_r * q.1.2.1 1,
          -((17 / 16) * q.1.1.1 0), (17 / 16) * q.1.1.1 1])
  hBase_dockStripClear : ∀ p x (w : Euc4), w ∈ swFinalGroupA4Usub → 3 / 8 < |w 1| → |w 1| < 5 / 8 →
    1 < ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ < 17 / 16 → Φ_sub p w ∉ swFinalBasePunc C u δ x

/-- **Boundary-to-Collar `Z_out_env` Pre-Shrink (`swFinalGroupA0B5D_collar_clear_Zout_of_parBdry`)**:
From `SwFinal99BStep0Env`'s exact `Z_out_env` hypotheses (`hClosed`, `hAllCores`, `hParBdry`),
shrinks fibers strictly outside `P_keep` on `[G.r_col x.1, r₁ x]` so `D'` clears `Z_out_env`
across the ENTIRE native collar `G.r_col x.1 ≤ ‖p.1‖ ≤ 1` while preserving `core`, `P_keep`,
`hD_inj`, `hD_col_fib`, and `swFinalBasePunc` containment. -/
theorem swFinalGroupA0B5D_collar_clear_Zout_of_parBdry
    {Sel : Extra05EPunctureSelection G} {Z_out_env : Set M}
    (hZout_cl : IsClosed Z_out_env)
    (hZout_parBdry : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint Z_out_env (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map))
    (D : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2} {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hR_rcol : ∀ x, R_src x < G.r_col x.1)
    (hD_inj : ∀ x, Set.InjOn (D x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hD_col_fib : ∀ x (p : StandardHandle), G.r_col x.1 ≤ ‖p.1.1‖ →
      ∃ v' : ClosedD2, (D x).disc.framing p = (G.C x.1).disc.framing (p.1, v'))
    (hCore_not_Zout : ∀ x (u' : ClosedD2), (∀ j, δ x j ≤ ‖u'.1 - u x j‖) → (D x).disc.core u' ∉ Z_out_env)
    (hKeep_not_Zout : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (p_h : StandardHandle),
      p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) →
      (∀ l, δ x l ≤ ‖p_h.1.1 - u x l‖) → (D x).disc.framing p_h ∉ Z_out_env) :
    ∃ D' : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1),
      (∀ x (u' : ClosedD2), (D' x).disc.core u' = (D x).disc.core u') ∧
      (∀ x (p_h : StandardHandle), (∃ j, p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)) →
        (D' x).disc.framing p_h = (D x).disc.framing p_h) ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        (D' x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
          (D x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      (∀ x, Set.InjOn (D' x).disc.extMap
        (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})) ∧
      (∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ →
        ∃ v' : ClosedD2, (D' x).disc.framing p_h = (G.C x.1).disc.framing (p_h.1, v')) ∧
      (∀ x (p_h : StandardHandle), G.r_col x.1 ≤ ‖p_h.1.1‖ → (D' x).disc.framing p_h ∉ Z_out_env) ∧
      (∀ x, swFinalBasePunc D' u δ x ⊆ swFinalBasePunc D u δ x) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hOne (x : SwFinalGroupFPosIdx Sel) :
      ∃ D' : SmoothCap4D (extra05E_sub25_parBdry x.1),
        (∀ u' : ClosedD2, D'.disc.core u' = (D x).disc.core u') ∧
        (∀ p_h : StandardHandle, (∃ j, p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)) →
          D'.disc.framing p_h = (D x).disc.framing p_h) ∧
        (∀ (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
          D'.disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
            (D x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
        Set.InjOn D'.disc.extMap
          (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}) ∧
        (∀ p_h : StandardHandle, G.r_col x.1 ≤ ‖p_h.1.1‖ →
          ∃ v' : ClosedD2, D'.disc.framing p_h = (G.C x.1).disc.framing (p_h.1, v')) ∧
        (∀ p_h : StandardHandle, G.r_col x.1 ≤ ‖p_h.1.1‖ → D'.disc.framing p_h ∉ Z_out_env) ∧
        D'.disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} ⊆
          (D x).disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} := by
    have hr1Ex : ∃ r₁ : ℝ, G.r_col x.1 ≤ r₁ ∧ r₁ < 1 ∧
        ∀ p_h : StandardHandle, r₁ ≤ ‖p_h.1.1‖ → (D x).disc.framing p_h ∉ Z_out_env := by
      let S_bad : Set StandardHandle := (D x).disc.framing ⁻¹' Z_out_env
      have hS_cl : IsClosed S_bad := hZout_cl.preimage (D x).disc.framing.continuous
      by_cases hne : S_bad.Nonempty
      · have hf_cont : Continuous (fun p_h : StandardHandle => 1 - ‖p_h.1.1‖) :=
          continuous_const.sub (continuous_subtype_val.comp continuous_fst).norm
        obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hS_cl.isCompact.exists_isMinOn hne hf_cont.continuousOn
        have hlt1 : ‖p₀.1.1‖ < 1 := by
          rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp p₀.1.2) with h | h
          · exact h
          · exfalso
            have hp_att : p₀ ∈ attachingRegion := mem_sphere_zero_iff_norm.mpr h
            have hbd : (D x).disc.framing p₀ = (extra05E_sub25_parBdry x.1).map ⟨p₀, hp_att⟩ :=
              (D x).disc.agrees_boundary ⟨p₀, hp_att⟩
            exact Set.disjoint_left.mp (hZout_parBdry x.1) hp₀_mem ⟨⟨p₀, hp_att⟩, hbd.symm⟩
        refine ⟨max (G.r_col x.1) ((1 + ‖p₀.1.1‖) / 2), le_max_left _ _,
          max_lt (G.hr_col x.1).2 (by linarith), fun p_h hge hZ => ?_⟩
        have hle : 1 - ‖p₀.1.1‖ ≤ 1 - ‖p_h.1.1‖ := hp₀_min hZ
        have h2 : (1 + ‖p₀.1.1‖) / 2 ≤ ‖p_h.1.1‖ := (le_max_right _ _).trans hge
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨G.r_col x.1, le_rfl, (G.hr_col x.1).2, fun p_h _ hZ => by
          have : p_h ∈ S_bad := hZ; rw [hne] at this; exact this⟩
    obtain ⟨r₁, hr1_ge, hr1_lt1, hr1_clear⟩ := hr1Ex
    let E_punc : Set (Euc 2) := {u' : Euc 2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖}
    let P_keep : Set (Euc 2) := ⋃ j : Fin (swFinalGroupF_g Sel x), Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)
    have hE_cl : IsClosed E_punc := by
      rw [show E_punc = ⋂ j, {u' : Euc 2 | δ x j ≤ ‖u' - u x j‖} by ext; simp [E_punc]]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hP_cl : IsClosed P_keep := isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
    obtain ⟨D', σ, _, hσ_bd, _, hD'_ext, hD'_core, hD'_fr, _, hD'_cl⟩ :=
      swP1LinkB02_selective_exterior_same_native_collar_gen (D x) hZout_cl hE_cl hP_cl hr1_lt1
        (fun u' hu _ => hCore_not_Zout x u' hu)
        (fun p_h hpP hpE _ => by rcases Set.mem_iUnion.mp hpP with ⟨j, hj⟩; exact hKeep_not_Zout x j p_h hj hpE)
        (fun p_h hlo _ => hr1_clear p_h hlo)
    have hScale_pt (p_h : StandardHandle) :
        ∃ v' : ClosedD2, v'.1 = σ p_h.1.1 • p_h.2.1 ∧ D'.disc.framing p_h = (D x).disc.framing (p_h.1, v') := by
      have hv_le : ‖σ p_h.1.1 • p_h.2.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (hσ_bd p_h.1.1).1.le]
        exact (mul_le_of_le_one_right (hσ_bd p_h.1.1).1.le (mem_closedBall_zero_iff.mp p_h.2.2)).trans (hσ_bd p_h.1.1).2
      refine ⟨⟨σ p_h.1.1 • p_h.2.1, mem_closedBall_zero_iff.mpr hv_le⟩, rfl, ?_⟩
      rw [← D'.disc.extMap_eq, hD'_ext, ← (D x).disc.extMap_eq]
      congr 1; unfold swP1LinkB02Scale4 handleToEuc4
      have hf : euc4FstCLM (euc2ProdToEuc4 (p_h.1.1, p_h.2.1)) = p_h.1.1 := by ext k; fin_cases k <;> rfl
      have hs : euc4SndCLM (euc2ProdToEuc4 (p_h.1.1, p_h.2.1)) = p_h.2.1 := by ext k; fin_cases k <;> rfl
      rw [hf, hs]
    refine ⟨D', hD'_core, fun p_h hp => hD'_fr p_h (Or.inl (Set.mem_iUnion.mpr hp)), ?_, ?_, ?_, ?_, ?_⟩
    · intro j q
      have hu_in : u x j + δ x j • q.1.1.1 ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff]
        have htri := norm_add_le (u x j) (δ x j • q.1.1.1)
        rw [norm_smul, Real.norm_of_nonneg (hCollar.hδ0 x j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one] at htri
        nlinarith [hCollar.hu_col_in x j, hCollar.hRsrc1 x, hCollar.hδ0 x j, hCollar.hε0 x j]
      let pH : StandardHandle := (⟨u x j + δ x j • q.1.1.1, hu_in⟩, q.1.2)
      change D'.disc.extMap (handleToEuc4 pH) = (D x).disc.extMap (handleToEuc4 pH)
      rw [D'.disc.extMap_eq, (D x).disc.extMap_eq]
      refine hD'_fr pH (Or.inl (Set.mem_iUnion.mpr ⟨j, Metric.mem_closedBall.mpr ?_⟩))
      rw [dist_eq_norm]; change ‖u x j + δ x j • q.1.1.1 - u x j‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hCollar.hδ0 x j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
      nlinarith [hCollar.hδ0 x j, hCollar.hε0 x j]
    · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
      obtain ⟨v₁, hv₁, hF₁⟩ := hScale_pt p₁; obtain ⟨v₂, hv₂, hF₂⟩ := hScale_pt p₂
      rw [D'.disc.extMap_eq, D'.disc.extMap_eq, hF₁, hF₂, ← (D x).disc.extMap_eq, ← (D x).disc.extMap_eq] at hEq
      have hH := hD_inj x ⟨(p₁.1, v₁), hp₁, rfl⟩ ⟨(p₂.1, v₂), hp₂, rfl⟩ hEq
      have hp1_eq : p₁.1 = p₂.1 := Subtype.ext (by
        have := congrArg euc4FstCLM hH; simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this)
      have hv_eq : σ p₁.1.1 • p₁.2.1 = σ p₂.1.1 • p₂.2.1 := by
        have := congrArg euc4SndCLM hH; simpa [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, hv₁, hv₂] using this
      rw [hp1_eq] at hv_eq
      have hp2_eq : p₁.2 = p₂.2 := Subtype.ext (smul_right_injective (Euc 2) (hσ_bd p₂.1.1).1.ne' hv_eq)
      simp [handleToEuc4, hp1_eq, hp2_eq]
    · intro p_h hlo
      obtain ⟨v1, _, hsc⟩ := hScale_pt p_h
      obtain ⟨v', hv'⟩ := hD_col_fib x (p_h.1, v1) hlo
      exact ⟨v', hsc.trans hv'⟩
    · intro p_h hlo
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp p_h.1.2) with hlt1 | heq1
      · have hE : p_h.1.1 ∈ E_punc := fun j => by
          have htri := norm_add_le (p_h.1.1 - u x j) (u x j); rw [sub_add_cancel] at htri
          nlinarith [hCollar.hu_col_in x j, hCollar.hδ0 x j, hCollar.hε0 x j, hlo, hR_rcol x]
        rw [← D'.disc.extMap_eq]; exact hD'_cl p_h.1.1 hE hlt1 p_h.2
      · rw [hD'_fr p_h (Or.inr (by linarith))]; exact hr1_clear p_h (by linarith)
    · rintro _ ⟨p_h, hp, rfl⟩; obtain ⟨v', _, hF⟩ := hScale_pt p_h; exact ⟨(p_h.1, v'), hp, hF.symm⟩
  choose D' h1 h2 h3 h4 h5 h6 h7 using hOne
  exact ⟨D', h1, h2, h3, h4, h5, h6, h7⟩

end SharedStep1BaseBundle

#print axioms Poincare4DModern.Core.swFinalGroupA0B5D_collar_clear_Zout_of_parBdry

end Poincare4DModern.Core
