/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1DocksA4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_R1D_02_ForbiddenBandWallClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Slice A2: Upgraded Flank-Clear & 5-Region A/B Docks (`SwFinal_99B_Step1Docks4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1Docks4D`)

Compact (`≤ 26 KB`, does NOT import `SwFinal_99B`) Step 1 dock engine:
- `swFinal99B_step1_upgraded_AB_docks`: applies a single radial `c_tot` squeeze
  (`swAlphaBody07_radialSqueeze2D`) to `SwFinal_GroupA6` + `SwFinal_GroupA4`, delivering:
  1. ALL `SwFinal_GroupA6` guarantees (`W_cross ⊆ BaseRoom`, `hW_wedge`, `hΦ_cd/bij/inj/pw/lf/mod/wall/Awall/eval`,
     `U_entry`, exterior `UbaseExact` bridge),
  2. full **5-region** B-partner wall clearance (`SwFPatch_R1D_02`, covering `[69/200, 3/8]`),
  3. closed locally-finite flank-strip envelope `Z_flank` (`∀ z, Disjoint (range (G.C z).disc.core) Z_flank`,
     `∀ z q, G.r_col z ≤ ‖q.1‖ → (G.C z).disc.framing q ∉ Z_flank`, containing every `Φ_sub p w` on
     `3/8 ≤ |w 1| ≤ 5/8 ∧ 1 ≤ ‖snd4 w‖` — ready to pass as `Z_out_env ∪ Z_flank` to `InstA_03C`!),
  4. flank-strip clearance of ALL `Set.range (G.C z).disc.core`, `swFinalZeroCores G Sel`, and ALL native
     outer collars `G.r_col z ≤ ‖q.1‖ ≤ 1`,
  5. exterior flank-strip (`3/8 ≤ |w 1| ≤ 5/8 ∧ 1 < ‖snd4 w‖`) direct membership in
     `swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i` and clearance of
     `swFinalE1ThinDonorUnion R ∪ Z_extra` (matching `SwFinal_99B_Step1Bends4D` verbatim).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Step1Docks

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

private abbrev S1DCap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

/-- **Master Dock Theorem (`swFinal99B_step1_upgraded_AB_docks`)**:
Upgrades `SwFinal_GroupA6` via a single radial `c_tot` squeeze, simultaneously delivering all
`SwFinal_GroupA6` guarantees, 5-region B-wall clearance, closed core/collar-free flank envelope
`Z_flank`, flank-strip all-core / `swFinalZeroCores` / native-collar clearance, and exterior flank
`swFinalRoom01_U_slot_req` membership. -/
theorem swFinal99B_step1_upgraded_AB_docks
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, S1DCap R false i} {CB_ext : ∀ i, S1DCap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_extra)
    (t_p lam : S2BPuncIdx Sel → ℝ) (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q →
      (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 → lam p / 4 + lam q / 4 < |t_p p - t_p q|) :
    ∃ (W_cross : S2BPuncIdx Sel → Set M) (c_tot : S2BPuncIdx Sel → ℝ)
      (Φ_sub : S2BPuncIdx Sel → Euc4 → M) (U_entry : S2BPuncIdx Sel → Set M) (Z_flank : Set M),
      (∀ p, IsOpen (W_cross p)) ∧ (∀ p, W_cross p ⊆ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_extra p) ∧
      Pairwise (Disjoint on W_cross) ∧ LocallyFinite W_cross ∧
      (∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)) ∧
      (∀ p, Set.InjOn (Φ_sub p) swFinalGroupA4Usub) ∧ (∀ p, Φ_sub p '' swFinalGroupA4Usub ⊆ W_cross p) ∧
      Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub) ∧
      LocallyFinite (fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub,
        Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub, ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) → Φ_sub p z ∉ v6StepDKbB Qv) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub, 1 < ‖euc4SndCLM z‖ →
        (z 1 ≤ -(3 / 8) ∨ 69 / 200 ≤ z 1 ∨ z 2 ≤ 0 ∨ |z 3| ≤ 1 / 2 ∨ |z 2| < |z 3|) → Φ_sub p z ∉ v6StepDKbB Qv) ∧
      (∀ p, swFinalGroupA4IsB Sel p = false → Disjoint (Φ_sub p '' swFinalGroupA4Usub) (v6StepDKbB Qv)) ∧
      (∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
        (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) ∧
        (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
            (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
            ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u)))) ∧
      (∀ p, IsOpen (U_entry p) ∧ U_entry p ⊆ Φ_sub p '' swFinalGroupA4Usub) ∧
      (∀ p, (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner p.1 p.2).1).map
        ⟨(⟨rotAngle2D (t_p p) torusBaseE0, by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1; rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩ ∈ U_entry p) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub, 1 < ‖euc4SndCLM z‖ →
        (∀ l : Qv.Q.S.κ, Φ_sub p z ∉ (S1.T l).stage.toThickened.thickening) ∧
        (Φ_sub p z ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
          Φ_sub p z ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_extra (swFinalGroupF_owner Sel (true, p)))) ∧
      (IsClosed Z_flank ∧ (∀ z, Disjoint (Set.range (G.C z).disc.core) Z_flank) ∧
        (∀ z (q : StandardHandle), G.r_col z ≤ ‖(q.1 : Euc 2)‖ → (G.C z).disc.framing q ∉ Z_flank) ∧
        (∀ p, ∀ w ∈ swFinalGroupA4Usub, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 ≤ ‖euc4SndCLM w‖ → Φ_sub p w ∈ Z_flank)) ∧
      (∀ p, ∀ w ∈ swFinalGroupA4Usub, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 ≤ ‖euc4SndCLM w‖ →
        (∀ z, Φ_sub p w ∉ Set.range (G.C z).disc.core) ∧ Φ_sub p w ∉ swFinalZeroCores G Sel ∧
        ∀ z (q : StandardHandle), G.r_col z ≤ ‖(q.1 : Euc 2)‖ → Φ_sub p w ≠ (G.C z).disc.framing q) ∧
      (∀ i : Bool × S2BPuncIdx Sel, ∀ w ∈ swFinalGroupA4Usub, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 < ‖euc4SndCLM w‖ →
        Φ_sub i.2 w ∈ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i ∧
        Φ_sub i.2 w ∉ swFinalE1ThinDonorUnion R ∪ Z_extra) := by
  classical
  obtain ⟨W_cross, hW_open, hW_wedge, hW_base, hW_pw, hW_lf⟩ :=
    swFinalGroupA6_simultaneous_pwDisj_AB_baseRooms hFull h04A hZ_cl hZ_tori t_p lam hlam htp hsep
  obtain ⟨c₀, Φ₀, U₀, hc₀, hcd₀, hbij₀, hinj₀, hΦW₀, hpw₀, hlf₀, hmod₀, hwall₀, hAwall₀, hform₀, hU₀, hmem₀⟩ :=
    swFinalGroupA4_unified_AB_docks hFull h04A t_p lam hlam htp hsep W_cross hW_open hW_wedge
  have hExt₀ (p : S2BPuncIdx Sel) (z : Euc4) (hz : z ∈ swFinalGroupA4Usub) (hgt1 : 1 < ‖euc4SndCLM z‖) :
      (∀ l : Qv.Q.S.κ, Φ₀ p z ∉ (S1.T l).stage.toThickened.thickening) ∧
      (Φ₀ p z ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
        Φ₀ p z ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_extra (swFinalGroupF_owner Sel (true, p))) :=
    (swFinalGroupA6_baseRoom_open_and_Ubase_bridge hFull h04A hZ_cl p).2.2.2.2.2.2.2.2.2
      (Φ₀ p z) (hW_base p (hΦW₀ p ⟨z, hz, rfl⟩)) (by rw [hmod₀ p z hz]; exact not_le.mpr hgt1)
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hεEx (p : S2BPuncIdx Sel) : ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (θ φ : BoundaryS1) (v : Euc 2), (θ, φ) ∈ torusPunctured2D → ‖v‖ ≤ 1 + 2 * ε₀ →
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap θ.1 φ.1 v) ∈ v6StepDKbB Qv →
          θ ∈ s31cParTorusBadThetaCl ∧
          (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 ∧
          v 0 = s31cParTorusStripG (v 1) := by
    have hpar : S1.isParTorus (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 :=
      (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.2
    cases hk : S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 with
    | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
    | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      obtain ⟨ε₀, hε0, _, hNec⟩ := s31c_stage1_parTorus_hit_bB_necessity Qv hLift
        hFull.cornerChart_imgBall_pairwise_disjoint S1 h04A.hClear.1.1.2.2.1 h04A.hClear.1.2.1
        (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 l sgn α ρ hα hρ0 hρ hA hB hk
      exact ⟨ε₀, hε0, (hNec ε₀ hε0 le_rfl).2.2⟩
  choose ε₀ hε₀0 hNec using hεEx
  choose δ_core hδcore0 hTube using fun p =>
    swFinal99B_step1_flank_tube_clear hFull h04A p (hlam p) (htp p) (hW_open p) (hW_wedge p)
  let s_fac (p : S2BPuncIdx Sel) : ℝ := min (min (1 / 2) (ε₀ p / c₀ p)) (δ_core p / c₀ p)
  have hs_pos (p : S2BPuncIdx Sel) : 0 < s_fac p :=
    lt_min (lt_min (by norm_num) (div_pos (hε₀0 p) (hc₀ p).1)) (div_pos (hδcore0 p) (hc₀ p).1)
  have hs_lt1 (p : S2BPuncIdx Sel) : s_fac p < 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  choose ρ_sh _ _ hρ_lin hρ_le1 hρ_lt2 using fun p => swAlphaBody07_radialSqueeze2D (hs_pos p) (hs_lt1 p)
  let Ψ (p : S2BPuncIdx Sel) : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, (ρ_sh p).toEquiv (euc4SndCLM z))
  let Φ_sub (p : S2BPuncIdx Sel) : Euc4 → M := Φ₀ p ∘ Ψ p
  let c_tot (p : S2BPuncIdx Sel) : ℝ := c₀ p * s_fac p
  let U_entry (p : S2BPuncIdx Sel) : Set M := U₀ p ∩ Φ_sub p '' swFinalGroupA4Usub
  have hct_pos (p : S2BPuncIdx Sel) : 0 < c_tot p := mul_pos (hc₀ p).1 (hs_pos p)
  have hct_le (p : S2BPuncIdx Sel) : c_tot p ≤ 1 / 16 ∧ c_tot p ≤ ε₀ p ∧ c_tot p ≤ δ_core p := by
    refine ⟨?_, ?_, ?_⟩
    · have : s_fac p ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
      dsimp only [c_tot]; nlinarith [(hc₀ p).1, (hc₀ p).2]
    · have hle : s_fac p ≤ ε₀ p / c₀ p := (min_le_left _ _).trans (min_le_right _ _)
      dsimp only [c_tot]; exact (mul_le_mul_of_nonneg_left hle (hc₀ p).1.le).trans_eq (mul_div_cancel₀ _ (hc₀ p).1.ne')
    · have hle : s_fac p ≤ δ_core p / c₀ p := min_le_right _ _
      dsimp only [c_tot]; exact (mul_le_mul_of_nonneg_left hle (hc₀ p).1.le).trans_eq (mul_div_cancel₀ _ (hc₀ p).1.ne')
  choose K_flank hKf_cpt hKf_subW hKf_cores hKf_col hKf_mem using fun p => hTube p (c_tot p) (hct_pos p) (hct_le p).2.2
  let Z_flank : Set M := ⋃ p : S2BPuncIdx Sel, K_flank p
  have hZf_cl : IsClosed Z_flank := (hW_lf.subset hKf_subW).isClosed_iUnion fun p => (hKf_cpt p).isClosed
  have hΨ_cd (p : S2BPuncIdx Sel) : ContDiff ℝ ∞ (Ψ p) :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk ((ρ_sh p).contDiff_toFun.comp euc4SndCLM.contDiff))
  have hΨ_bij (p : S2BPuncIdx Sel) (z : Euc4) : Function.Bijective (fderiv ℝ (Ψ p) z) := by
    let Ψi : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (euc4FstCLM w, (ρ_sh p).toEquiv.symm (euc4SndCLM w))
    have hΨi_cd : ContDiff ℝ ∞ Ψi :=
      euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk ((ρ_sh p).contDiff_invFun.comp euc4SndCLM.contDiff))
    have hL : Ψi ∘ Ψ p = id := by funext x; simp [Ψ, Ψi, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcomp := fderiv_comp z (hΨi_cd.differentiable (by simp) (Ψ p z)) ((hΨ_cd p).differentiable (by simp) z)
    rw [hL, fderiv_id] at hcomp
    have hinj : Function.Injective (fderiv ℝ (Ψ p) z) := Function.LeftInverse.injective fun v => by
      have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp; simpa using this.symm
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hΨ_inj (p : S2BPuncIdx Sel) : Function.Injective (Ψ p) := fun x y hxy => by
    have hf : euc4FstCLM x = euc4FstCLM y := by
      have := congrArg euc4FstCLM hxy; simpa [Ψ, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    have hs : euc4SndCLM x = euc4SndCLM y := (ρ_sh p).toEquiv.injective (by
      have := congrArg euc4SndCLM hxy; simpa [Ψ, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this)
    ext i; fin_cases i
    · exact congrArg (fun v : Euc 2 => v 0) hf
    · exact congrArg (fun v : Euc 2 => v 1) hf
    · exact congrArg (fun v : Euc 2 => v 0) hs
    · exact congrArg (fun v : Euc 2 => v 1) hs
  have hΨ_sub (p : S2BPuncIdx Sel) : MapsTo (Ψ p) swFinalGroupA4Usub swFinalGroupA4Usub := fun z hz => by
    have hEq : euc4SndCLM (Ψ p z) = (ρ_sh p).toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
    exact ⟨hz.1, hz.2.1, by rw [hEq]; linarith [hρ_lt2 p _ hz.2.2, hs_lt1 p]⟩
  have hImg_sub (p : S2BPuncIdx Sel) : Φ_sub p '' swFinalGroupA4Usub ⊆ Φ₀ p '' swFinalGroupA4Usub := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨Ψ p z, hΨ_sub p hz, rfl⟩
  have hcd (p : S2BPuncIdx Sel) : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub :=
    (hcd₀ p).comp (hΨ_cd p).contMDiff.contMDiffOn (hΨ_sub p)
  have hbij (p : S2BPuncIdx Sel) (z : Euc4) (hz : z ∈ swFinalGroupA4Usub) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z) := by
    let ch := chartAt Euc4 (Φ_sub p z)
    have hD1 : DifferentiableAt ℝ (ch ∘ Φ₀ p) (Ψ p z) := by
      have hch_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch ch.source :=
        contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Φ_sub p z))
      have h1 := (hch_cd.contMDiffAt (ch.open_source.mem_nhds (mem_chart_source Euc4 (Φ_sub p z)))).comp (Ψ p z)
        ((hcd₀ p).contMDiffAt (hU_open.mem_nhds (hΨ_sub p hz)))
      exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((ch ∘ Φ₀ p) ∘ Ψ p) z)
    rw [fderiv_comp z hD1 ((hΨ_cd p).differentiable (by simp) z)]
    exact (hbij₀ p (Ψ p z) (hΨ_sub p hz)).comp (hΨ_bij p z)
  have hEval (p : S2BPuncIdx Sel) (s₁ s₂ r_v : ℝ) (u : Euc 2) (hr : 3 / 4 ≤ r_v) (hu : ‖u‖ = 1) :
      (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) ∧
      (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u))) := by
    have hΨe : Ψ p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], (1 + s_fac p * (r_v - 1)) • u) := by
      dsimp only [Ψ]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) = WithLp.toLp 2 ![s₁, s₂] := by ext i; fin_cases i <;> rfl
      have h2 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) = r_v • u := by ext i; fin_cases i <;> rfl
      rw [h1, h2, hρ_lin p r_v u hr hu]
    have hf := hform₀ p s₁ s₂ (1 + s_fac p * (r_v - 1)) u (by nlinarith [hs_pos p, hs_lt1 p]) hu
    constructor <;> intro hS
    · change Φ₀ p (Ψ p _) = _; rw [hΨe, hf.1 hS]; congr 3; congr 1; dsimp only [c_tot]; ring
    · change Φ₀ p (Ψ p _) = _; rw [hΨe, hf.2 hS]; congr 3; congr 1; dsimp only [c_tot]; ring
  have hWall5 (p : S2BPuncIdx Sel) (z : Euc4) (hz : z ∈ swFinalGroupA4Usub) (hgt1 : 1 < ‖euc4SndCLM z‖)
      (h5 : z 1 ≤ -(3 / 8) ∨ 69 / 200 ≤ z 1 ∨ z 2 ≤ 0 ∨ |z 3| ≤ 1 / 2 ∨ |z 2| < |z 3|) : Φ_sub p z ∉ v6StepDKbB Qv := by
    by_cases hB : swFinalGroupA4IsB Sel p = true
    · set r_v := ‖euc4SndCLM z‖; set u := r_v⁻¹ • euc4SndCLM z
      have hu_n : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), inv_mul_cancel₀ (by linarith)]
      have hz_eq : z = euc2ProdToEuc4 (WithLp.toLp 2 ![z 0, z 1], r_v • u) := by
        have hvec : r_v • u = euc4SndCLM z := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
        rw [hvec]; ext i; fin_cases i <;> rfl
      rw [hz_eq, (hEval p (z 0) (z 1) r_v u (by linarith) hu_n).2 hB]
      have hR : ((Sel.partner p.1 p.2).1).2.1.isLeft = false := by
        cases h : ((Sel.partner p.1 p.2).1).2.1 <;> simp [swFinalGroupA4IsB, h] at hB ⊢
      have htpB : -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4) := by simpa [hR] using htp p
      exact swFPatchR1D_parB_5region_wallClear (hNec p) (hct_pos p) (hct_le p).1 (hct_le p).2.1
        htpB.1 htpB.2 (hlam p).1 (hlam p).2 hz hgt1 h5
    · exact Set.disjoint_left.mp (hAwall₀ p (Bool.eq_false_iff.mpr hB)) (hImg_sub p ⟨z, hz, rfl⟩)
  have hFlankInZ (p : S2BPuncIdx Sel) (w : Euc4) (hw : w ∈ swFinalGroupA4Usub)
      (hlo : 3 / 8 ≤ |w 1|) (hhi : |w 1| ≤ 5 / 8) (hr1 : 1 ≤ ‖euc4SndCLM w‖) : Φ_sub p w ∈ Z_flank := by
    set r_v := ‖euc4SndCLM w‖; set u := r_v⁻¹ • euc4SndCLM w
    have hu_n : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), inv_mul_cancel₀ (by linarith)]
    have hw_eq : w = euc2ProdToEuc4 (WithLp.toLp 2 ![w 0, w 1], r_v • u) := by
      have hvec : r_v • u = euc4SndCLM w := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
      rw [hvec]; ext i; fin_cases i <;> rfl
    have hbd : 0 ≤ c_tot p * (r_v - 1) ∧ c_tot p * (r_v - 1) ≤ c_tot p :=
      ⟨mul_nonneg (hct_pos p).le (by linarith), by have hr2 : r_v < 2 := hw.2.2; nlinarith [hct_pos p]⟩
    have hmem := hKf_mem p (w 0) (w 1) (c_tot p * (r_v - 1)) ⟨u, mem_sphere_zero_iff_norm.mpr hu_n⟩
      hw.1.le hlo hhi hbd.1 hbd.2
    refine Set.mem_iUnion.mpr ⟨p, ?_⟩
    rw [hw_eq]
    cases hB : swFinalGroupA4IsB Sel p
    · rw [(hEval p (w 0) (w 1) r_v u (by linarith) hu_n).1 hB]; simpa [hB] using hmem
    · rw [(hEval p (w 0) (w 1) r_v u (by linarith) hu_n).2 hB]; simpa [hB] using hmem
  have hZf_cores (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Disjoint (Set.range (G.C z).disc.core) Z_flank :=
    Set.disjoint_iUnion_right.mpr fun p => hKf_cores p z
  have hZf_col (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (q : StandardHandle) (hq : G.r_col z ≤ ‖(q.1 : Euc 2)‖) :
      (G.C z).disc.framing q ∉ Z_flank := fun h => by
    rcases Set.mem_iUnion.mp h with ⟨p, hp⟩; exact hKf_col p z q hq hp
  have hFlankClear (p : S2BPuncIdx Sel) (w : Euc4) (hw : w ∈ swFinalGroupA4Usub)
      (hlo : 3 / 8 ≤ |w 1|) (hhi : |w 1| ≤ 5 / 8) (hr1 : 1 ≤ ‖euc4SndCLM w‖) :
      (∀ z, Φ_sub p w ∉ Set.range (G.C z).disc.core) ∧ Φ_sub p w ∉ swFinalZeroCores G Sel ∧
      ∀ z (q : StandardHandle), G.r_col z ≤ ‖(q.1 : Euc 2)‖ → Φ_sub p w ≠ (G.C z).disc.framing q := by
    have hZ := hFlankInZ p w hw hlo hhi hr1
    have hAll : ∀ z, Φ_sub p w ∉ Set.range (G.C z).disc.core := fun z hC => Set.disjoint_left.mp (hZf_cores z) hC hZ
    exact ⟨hAll, fun h0 => by rcases Set.mem_iUnion.mp h0 with ⟨⟨z, _⟩, hz⟩; exact hAll z hz,
      fun z q hq hEq => hZf_col z q hq (hEq ▸ hZ)⟩
  have hFlankSlot (i : Bool × S2BPuncIdx Sel) (w : Euc4) (hw : w ∈ swFinalGroupA4Usub)
      (hlo : 3 / 8 ≤ |w 1|) (hhi : |w 1| ≤ 5 / 8) (hgt1 : 1 < ‖euc4SndCLM w‖) :
      Φ_sub i.2 w ∈ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i ∧
      Φ_sub i.2 w ∉ swFinalE1ThinDonorUnion R ∪ Z_extra := by
    have hΨgt1 : 1 < ‖euc4SndCLM (Ψ i.2 w)‖ := by
      have hEq : euc4SndCLM (Ψ i.2 w) = (ρ_sh i.2).toEquiv (euc4SndCLM w) := by ext k; fin_cases k <;> rfl
      rw [hEq]; exact not_le.mp ((hρ_le1 i.2 (euc4SndCLM w)).not.mpr (not_le.mpr hgt1))
    have hExt := hExt₀ i.2 (Ψ i.2 w) (hΨ_sub i.2 hw) hΨgt1
    have hUb : Φ_sub i.2 w ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_extra (swFinalGroupF_owner Sel i) := by
      have hown : swFinalGroupF_owner Sel (true, i.2) = swFinalGroupF_owner Sel i := rfl
      rw [← hown]; exact hExt.2 ((hFlankClear i.2 w hw hlo hhi hgt1.le).1 _)
    have hBR := swFinalGroupA6_baseRoom_open_and_Ubase_bridge hFull h04A hZ_cl i.2
    have hmBR : Φ_sub i.2 w ∈ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_extra i.2 :=
      hW_base i.2 (hΦW₀ i.2 (hImg_sub i.2 ⟨w, hw, rfl⟩))
    refine ⟨⟨⟨⟨hUb.1.1.1.1.1, ?_⟩, hUb.1.1.1.2⟩, hUb.1.1.2⟩, fun hDZ => hDZ.elim hUb.1.2 hUb.2⟩
    rintro (((hP1 | hS1) | hK) | hV6)
    · exact hUb.1.1.1.1.2 hP1
    · exact hExt.1 _ hS1
    · exact Set.disjoint_left.mp hBR.2.2.2.2.2.2.1 hmBR hK
    · have h5 : w 1 ≤ -(3 / 8) ∨ 69 / 200 ≤ w 1 := by
        rcases le_or_gt 0 (w 1) with hnn | hneg
        · rw [abs_of_nonneg hnn] at hlo; exact Or.inr (by linarith)
        · rw [abs_of_neg hneg] at hlo; exact Or.inl (by linarith)
      exact hWall5 i.2 w hw hgt1 (h5.elim Or.inl (fun h => Or.inr (Or.inl h))) hV6
  refine ⟨W_cross, c_tot, Φ_sub, U_entry, Z_flank, hW_open, hW_base, hW_pw, hW_lf,
    fun p => ⟨hct_pos p, (hct_le p).1⟩, hcd, hbij,
    fun p x hx y hy hxy => hΨ_inj p (hinj₀ p (hΨ_sub p hx) (hΨ_sub p hy) hxy),
    fun p => (hImg_sub p).trans (hΦW₀ p),
    fun p q hpq => (hpw₀ hpq).mono (hImg_sub p) (hImg_sub q),
    fun m => by
      obtain ⟨V, hV, hF⟩ := hlf₀ m
      exact ⟨V, hV, hF.subset fun p ⟨y, hy1, hy2⟩ => ⟨y, hImg_sub p hy1, hy2⟩⟩,
    fun p z hz => by
      change Φ₀ p (Ψ p z) ∈ _ ↔ _; rw [hmod₀ p (Ψ p z) (hΨ_sub p hz)]
      have hEq : euc4SndCLM (Ψ p z) = (ρ_sh p).toEquiv (euc4SndCLM z) := by ext k; fin_cases k <;> rfl
      rw [hEq]; exact hρ_le1 p (euc4SndCLM z),
    fun p z hz hc => by
      rcases hc with ⟨h1, h2⟩ | ⟨hgt, h3⟩
      · exact hwall₀ p (Ψ p z) (hΨ_sub p hz) (Or.inl ⟨h1, h2⟩)
      · exact hWall5 p z hz hgt (Or.inr (Or.inr (Or.inr (Or.inl h3)))),
    hWall5, fun p hA => (hAwall₀ p hA).mono_left (hImg_sub p), hEval,
    fun p => ⟨(hU₀ p).1.inter (r2b_open_image_of_local_diffeo hU_open hU_open subset_rfl (hcd p) (hbij p)),
      Set.inter_subset_right⟩,
    fun p => ?_,
    fun p z hz hgt1 => by
      have hΨgt1 : 1 < ‖euc4SndCLM (Ψ p z)‖ := by
        have hEq : euc4SndCLM (Ψ p z) = (ρ_sh p).toEquiv (euc4SndCLM z) := by ext k; fin_cases k <;> rfl
        rw [hEq]; exact not_le.mp ((hρ_le1 p (euc4SndCLM z)).not.mpr (not_le.mpr hgt1))
      exact hExt₀ p (Ψ p z) (hΨ_sub p hz) hΨgt1,
    ⟨hZf_cl, hZf_cores, hZf_col, hFlankInZ⟩, hFlankClear, hFlankSlot⟩
  refine ⟨hmem₀ p, ?_⟩
  obtain ⟨z, hz, hzEq⟩ := (hU₀ p).2 (hmem₀ p)
  let q_att : attachingRegion :=
    ⟨(⟨rotAngle2D (t_p p) torusBaseE0, by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩),
      by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1
         rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
  have hmemT : (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner p.1 p.2).1).map q_att ∈
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D := by
    have hEqB := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) (Sel.partner p.1 p.2).1 q_att
    have hanti_dist : (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [torusAntiE0, torusBaseE0, Real.norm_eq_abs, sq_abs]; norm_num
    let u_att : BoundaryS1 := ⟨rotAngle2D (t_p p) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let e_anti : BoundaryS1 := ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
    by_cases hB : swFinalGroupA4IsB Sel p = true
    · rw [hEqB.2 hB]
      refine ⟨torusBasisBMap q_att, ⟨((e_anti, u_att), ⟨torusAntiE0, mem_closedBall_zero_iff.mpr norm_torusAntiE0.le⟩),
        ⟨by change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖u_att.1 - torusBaseE0‖], Set.mem_univ _⟩, ?_⟩, rfl⟩
      unfold torusBasisBMap; simp [q_att, e_anti, u_att, rotAngle2D_zero]
    · rw [hEqB.1 (Bool.eq_false_iff.mpr hB)]
      refine ⟨torusBasisAMap q_att, ⟨((u_att, e_anti), ⟨torusBaseE0, mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩),
        ⟨by change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖u_att.1 - torusBaseE0‖], Set.mem_univ _⟩, ?_⟩, rfl⟩
      unfold torusBasisAMap; simp [q_att, e_anti, u_att, rotAngle2D_zero]
  have hz_le1 : ‖euc4SndCLM z‖ ≤ 1 := (hmod₀ p z hz).mp (hzEq ▸ hmemT)
  let z' : Euc4 := euc2ProdToEuc4 (euc4FstCLM z, (ρ_sh p).toEquiv.symm (euc4SndCLM z))
  have hz'_snd : ‖euc4SndCLM z'‖ ≤ 1 := by
    have h1 : euc4SndCLM z' = (ρ_sh p).toEquiv.symm (euc4SndCLM z) := by ext k; fin_cases k <;> rfl
    rw [h1, ← hρ_le1 p, Equiv.apply_symm_apply]; exact hz_le1
  refine ⟨z', ⟨hz.1, hz.2.1, hz'_snd.trans_lt (by norm_num)⟩, ?_⟩
  have hΨz' : Ψ p z' = z := by
    have h1 : euc4FstCLM z' = euc4FstCLM z := by ext k; fin_cases k <;> rfl
    have h2 : euc4SndCLM z' = (ρ_sh p).toEquiv.symm (euc4SndCLM z) := by ext k; fin_cases k <;> rfl
    dsimp only [Ψ]; rw [h1, h2, Equiv.apply_symm_apply]; ext k; fin_cases k <;> rfl
  change Φ₀ p (Ψ p z') = _; rw [hΨz', hzEq]

end Step1Docks

#print axioms Poincare4DModern.Core.swFinal99B_step1_upgraded_AB_docks

end Poincare4DModern.Core
