/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03B3_SingleOpenTorW1234D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03_ShellToExtTubeDirectSplice4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Global Simultaneous `W1/W2/W3` Exit-Rim → Donor-Pole Direct Splice (`SwP1Wire_03B`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03B_GeneralizedExitRimAndSeamReady4D`)

Compact (`≤ 30 KB`) global simultaneous upgrade of `SwP1Wire_03` delivering all three `#463`
upgrades (`W1/W2/W3`) for Group A/B (`SwFinal_GroupB`, `SwMultiGlue_06`):
- **`W1` (Open-Torus Clearance)**: `Z_glob` / `Z_user` and `W_room i` only need to clear / cover
  `swP1Wire03BRetHalf S1 k` and `swP1Wire03BOpenTor S1 t` (avoiding `torusBasisAMap ∪ torusBasisBMap`),
  allowing `G.C y` framings & route caps directly into `Z_user`.
- **`W2` (General Exit Angles)**: Replaces `|s₂_exit| ≤ 3/4` with arbitrary `(θ_exit i, φ_exit i)`
  satisfying `-π + 3/8 ≤ θ_exit i ≤ 7/16`, `|φ_exit i| < π - 1/4`, `1/2 ≤ |θ_exit i| ∨ 1/2 ≤ |φ_exit i|`
  (handling BOTH A-partner `isB = false` and real B-partner `SwV3BGlue_06/07`).
- **`W3` (Sharp Entrance Separation + Open Seam Room `V_ent`)**: Exports per-index open rooms
  `V_ent i ⊆ W_room i` containing `(A_full i).F '' cdx25B_annulus`, pairwise disjoint from every
  other `(A_full j).F '' cdx25B_annulus` (`j ≠ i`), and clearing every static, outer-collar,
  donor, top-cap, crescent, and `Z_user` obstacle — PLUS all 3 sharp entrance-side radial/angular
  separation bounds across the torus exterior so `cdx25B2_join_annuli` closes `hDisj` in 1 line.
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

section GlobalW123Splice

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Inner retained base half-disc `‖u‖ < 1 / 2` (same set as `SwP1Wire_03`). -/
def swP1Wire03BRetHalf
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) : Set M :=
  (S1.B.base k).F (S1.ρ k) '' (euc2ProdToEuc4 ''
    ({u : Euc 2 | ‖u‖ < 1 / 2 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} ×ˢ ClosedD2))

/-- Open punctured torus excluding the `1/8`-wide `torusBasisAMap ∪ torusBasisBMap` bands (`W1`). -/
def swP1Wire03BOpenTor
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M :=
  (S1.t t.1).torusMap t.2.1 ''
    (modelPuncturedTorus4D \ (Set.range torusBasisAMap ∪ Set.range torusBasisBMap))

private lemma swP1Wire03B_retHalf_subset_retBase
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    swP1Wire03BRetHalf S1 k ⊆ S1.B.swarmRetainedBase S1.ρ k := by
  rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨huHalf, huRet⟩, hv⟩, rfl⟩, rfl⟩
  let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (huHalf.le.trans (by norm_num))⟩, ⟨v, hv⟩)
  exact ⟨handleToEuc4 p, ⟨p, huRet, rfl⟩, rfl⟩

private lemma swP1Wire03B_retHalf_subset_stage1
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    swP1Wire03BRetHalf S1 k ⊆ (S1.T k).stage.toThickened.thickening :=
  (swP1Wire03B_retHalf_subset_retBase S1 k).trans
    (by rw [S1.stage1_thickening_eq]; exact subset_union_left)

private lemma swP1Wire03B_retHalf_clear_localFillGrope
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    Disjoint (swP1Wire03BRetHalf S1 k) (s2bLocalFillGropeUnion S1) := by
  rw [Set.disjoint_left]; rintro y hy hyLoc
  rcases mem_iUnion.mp hyLoc with ⟨⟨k₂, j₂⟩, hy₂⟩
  cases hk2 : S1.kind k₂ j₂ with
  | parallelTorus => simp [hk2] at hy₂
  | localFill _ fill _ hdisj_ret _ _ _ _ =>
    simp only [hk2] at hy₂
    have hyLB : y ∈ (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2}) :=
      (union_subset fill.hGA_sub fill.hGB_sub) hy₂
    by_cases hkk : k₂ = k
    · subst hkk; exact Set.disjoint_left.mp hdisj_ret hyLB (swP1Wire03B_retHalf_subset_retBase S1 k₂ hy)
    · have hfor := S1.localFill_disj_foreign_stage1 k₂ k hkk j₂
      rw [hk2] at hfor
      have hyRet := swP1Wire03B_retHalf_subset_stage1 S1 k hy
      rw [S1.stage1_thickening_eq] at hyRet
      exact Set.disjoint_left.mp hfor hyLB hyRet

private lemma swP1Wire03B_retHalf_clear_outerCollarClosedHalf
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    Disjoint (swP1Wire03BRetHalf S1 k)
      (⋃ m : Qv.Q.S.κ, (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) := by
  refine disjoint_iUnion_right.mpr fun m => ?_
  rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨huHalf, _⟩, hv⟩, rfl⟩, rfl⟩ hm
  let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (huHalf.le.trans (by norm_num))⟩, ⟨v, hv⟩)
  have hcol := (S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2
  by_cases hmk : m = k
  · subst hmk; exact hcol.1 p (huHalf.trans (by norm_num)) hm
  · exact hcol.2 m (Ne.symm hmk) p (Set.image_subset_range _ _ hm)

private lemma swP1Wire03B_tor_clear_outerCollarClosedHalf
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
    Disjoint ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D)
      (⋃ m : Qv.Q.S.κ, (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) := by
  refine disjoint_iUnion_right.mpr fun m => ?_
  by_cases hmt : m = t.1
  · subst hmt; exact S1.torus_own_collar t.1 t.2.1
  · exact (S1.torus_foreign_collar t.1 m (Ne.symm hmt) t.2.1).mono_right (Set.image_subset_range _ _)

/-- **Global Simultaneous `W1/W2/W3` Exit-Rim → Donor-Pole Direct Splice
(`swP1Wire03B_simultaneous_exitRim_to_pole_tubes`)**:
Produces globally `Pairwise` disjoint, `LocallyFinite` regular 4D annuli `A_full : J → Cdx25B2RegularAnnulus M`
and open entrance rooms `V_ent : J → Set M` with general exit angles (`W2`), open-torus `Z_glob`/`W_room`
relaxation (`W1`), and sharp entrance-side separation (`W3`). -/
theorem swP1Wire03B_simultaneous_exitRim_to_pole_tubes
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (isB sgn flipW : Bool × S2BPuncIdx Sel → Bool)
    (θ_exit φ_exit : Bool × S2BPuncIdx Sel → ℝ)
    (hθ_lo : ∀ i, -Real.pi + 3 / 8 ≤ θ_exit i)
    (hθ_hi : ∀ i, θ_exit i ≤ 7 / 16)
    (hφ_lt : ∀ i, |φ_exit i| < Real.pi - 1 / 4)
    (hout : ∀ i, (1 / 2 : ℝ) ≤ |θ_exit i| ∨ (1 / 2 : ℝ) ≤ |φ_exit i|)
    (z_p : Bool × S2BPuncIdx Sel → ClosedD2)
    (hz_half : ∀ i, ‖(z_p i).1‖ < 1 / 2)
    (hz_ret : ∀ i (m : Fin (S1.C (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1).g),
      (S1.δ (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1).1 m <
        ‖(z_p i).1 - (S1.C (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1).u m‖)
    (ρ_cap R_hi_cap : Bool × S2BPuncIdx Sel → ℝ)
    (hρcap : ∀ i, 0 < ρ_cap i) (hRhicap : ∀ i, 1 < R_hi_cap i)
    (W_room : Bool × S2BPuncIdx Sel → Set M)
    (hW_open : ∀ i, IsOpen (W_room i))
    (hW_retHalf : ∀ i, swP1Wire03BRetHalf S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1 ⊆ W_room i)
    (hW_torOpen : ∀ i, swP1Wire03BOpenTor S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1) ⊆ W_room i)
    {Z_glob : Set M} (hZglob_cl : IsClosed Z_glob)
    (hZglob_retHalf : ∀ k : Qv.Q.S.κ, Disjoint (swP1Wire03BRetHalf S1 k) Z_glob)
    (hZglob_torOpen : ∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1,
      Disjoint (swP1Wire03BOpenTor S1 t) Z_glob) :
    let J := Bool × S2BPuncIdx Sel
    let torOf (i : J) : SwarmV5.SwarmStage1ParPunctureIdx S1 :=
      s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
    let Z_full : Set M :=
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
          Set.range (sep.M_B1 m).disc.core) ∪
        v6StepDKbB Qv ∪
        s2bLocalFillGropeUnion S1 ∪
        (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪
        Z_glob
    ∃ (A_full : J → Cdx25B2RegularAnnulus M) (b_pole : J → Bool)
      (R_v δ_eff q_eff ρ_eff R_hi : J → ℝ) (V_ent : J → Set M),
      Pairwise (Disjoint on fun i : J => (A_full i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i : J => (A_full i).F '' cdx25B_annulus) ∧
      ∀ i : J,
        let t := torOf i
        let Φ_B := (S1.B.base t.1).F (S1.ρ t.1)
        let s_dir : ℝ := if sgn i then 1 else -1
        let exitAng : ℝ := if isB i then θ_exit i else φ_exit i
        1 < R_v i - δ_eff i ∧ R_v i + 2 * δ_eff i < 9 / 8 ∧ 0 < δ_eff i ∧ 0 < q_eff i ∧
        0 < ρ_eff i ∧ ρ_eff i ≤ ρ_cap i ∧ 1 < R_hi i ∧ R_hi i < min (9 / 8) (R_hi_cap i) ∧
        IsOpen (V_ent i) ∧ (A_full i).F '' cdx25B_annulus ⊆ V_ent i ∧ V_ent i ⊆ W_room i ∧
        (∀ j : J, j ≠ i → Disjoint (V_ent i) ((A_full j).F '' cdx25B_annulus)) ∧
        Disjoint (V_ent i) Z_full ∧
        (∀ q : attachingRegion,
          (A_full i).F (handleToEuc4 q.1) =
            (S1.t t.1).torusMap t.2.1
              (if isB i then
                torusThickMap (rotAngle2D (θ_exit i) torusBaseE0)
                  (rotAngle2D (q_eff i * q.1.2.1 0) (rotAngle2D (φ_exit i) torusBaseE0))
                  ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1)
              else
                torusThickMap (rotAngle2D (q_eff i * q.1.2.1 0) (rotAngle2D (θ_exit i) torusBaseE0))
                  (rotAngle2D (φ_exit i) torusBaseE0)
                  ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1))) ∧
        (∀ q : attachingRegion,
          (A_full i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            Φ_B (euc2ProdToEuc4 ((z_p i).1 + ρ_eff i • tgReflY2D (flipW i) (tgReflX2D (b_pole i) q.1.2.1),
              R_hi i • q.1.1.1))) ∧
        Disjoint ((A_full i).F '' cdx25B_annulus) Z_full ∧
        (∀ a v : Euc 2, |a 0| < Real.pi → |a 1| < Real.pi →
          (1 / 16 : ℝ) ≤ ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
            ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
          1 < ‖v‖ →
          (‖v‖ < R_v i - δ_eff i →
            (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉
              (A_full i).F '' cdx25B_annulus) ∧
          (‖v‖ < R_v i + 2 * δ_eff i →
            s_dir * ((if isB i then a 0 else a 1) - exitAng) < 0 →
            (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉
              (A_full i).F '' cdx25B_annulus) ∧
          (‖v‖ < R_v i + 2 * δ_eff i →
            s_dir * ((if isB i then a 0 else a 1) - exitAng) ≤ 0 →
            ∀ z ∈ cdx25B_annulus, 1 < ‖(euc4ToEuc2Prod z).1‖ →
              (A_full i).F z ≠
                (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))))) := by
  classical
  intro J torOf Z_full
  -- 1. Locally finite open envelopes `Env t := U_tor t ∪ U_ret t.1`:
  let K_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M :=
    (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D
  have hTorFib (k : Qv.Q.S.κ) : {t : SwarmV5.SwarmStage1ParPunctureIdx S1 | t.1 = k}.Finite := by
    let g : {t : SwarmV5.SwarmStage1ParPunctureIdx S1 // t.1 = k} → Fin (S1.C k).g := fun t => t.2 ▸ t.1.2.1
    have hg_inj : Function.Injective g := by
      rintro ⟨⟨k₁, j₁, hp₁⟩, hk₁⟩ ⟨⟨k₂, j₂, hp₂⟩, hk₂⟩ hEq
      dsimp only at hk₁ hk₂; subst hk₁; subst hk₂
      have hj : j₁ = j₂ := hEq; subst hj; rfl
    exact Set.finite_coe_iff.mp (Finite.of_injective g hg_inj)
  have hKtor_lf : LocallyFinite K_tor := fun x => by
    obtain ⟨U, hU, hfin⟩ := extra05E_stage1_thickening_lf S1 x
    refine ⟨U, hU, (hfin.biUnion fun k _ => hTorFib k).subset ?_⟩
    rintro t ⟨y, hyK, hyU⟩
    refine mem_biUnion (x := t.1) ⟨y, ?_, hyU⟩ rfl
    dsimp only; rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨t.2.1, hyK⟩)
  have hRet_lf : LocallyFinite (fun k : Qv.Q.S.κ => S1.B.swarmRetainedBase S1.ρ k) :=
    (extra05E_stage1_thickening_lf S1).subset fun k => by rw [S1.stage1_thickening_eq]; exact subset_union_left
  let U_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M :=
    ⋃ x ∈ K_tor t, r ⁻¹' Metric.ball (r x) 1
  let U_ret (k : Qv.Q.S.κ) : Set M :=
    ⋃ x ∈ S1.B.swarmRetainedBase S1.ρ k, r ⁻¹' Metric.ball (r x) 1
  let Env (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M := U_tor t ∪ U_ret t.1
  have hEnv_open (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : IsOpen (Env t) :=
    (isOpen_biUnion fun _ _ => Metric.isOpen_ball.preimage P.continuous_r).union
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball.preimage P.continuous_r)
  have hOpenTor_sub_Env (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : swP1Wire03BOpenTor S1 t ⊆ Env t :=
    fun x hx => Or.inl (mem_biUnion (image_mono sdiff_subset hx) (Metric.mem_ball_self zero_lt_one))
  have hRetHalf_sub_Env (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : swP1Wire03BRetHalf S1 t.1 ⊆ Env t :=
    fun x hx => Or.inr (mem_biUnion (swP1Wire03B_retHalf_subset_retBase S1 t.1 hx) (Metric.mem_ball_self zero_lt_one))
  have hUtor_lf : LocallyFinite U_tor := by
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r hKtor_lf fun R_b => ⟨R_b + 1, fun t y hy hR => ?_⟩
    rcases mem_iUnion₂.mp hy with ⟨x, hxK, hball_r⟩
    have hd : |(r y).1 - (r x).1| < 1 := by simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hball_r
    exact ⟨x, hxK, by linarith [(abs_lt.mp hd).1]⟩
  have hUret_lf : LocallyFinite U_ret := by
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r hRet_lf fun R_b => ⟨R_b + 1, fun k y hy hR => ?_⟩
    rcases mem_iUnion₂.mp hy with ⟨x, hxR, hball_r⟩
    have hd : |(r y).1 - (r x).1| < 1 := by simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hball_r
    exact ⟨x, hxR, by linarith [(abs_lt.mp hd).1]⟩
  have hFib_fin (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : {i : J | torOf i = t}.Finite :=
    ((Set.finite_univ : (Set.univ : Set Bool).Finite).prod (s2b_inTor_finite Sel t)).subset
      fun ⟨_, _⟩ hp => ⟨Set.mem_univ _, hp⟩
  have hEnv_lf_J : LocallyFinite (fun i : J => Env (torOf i)) := fun x => by
    obtain ⟨N₁, hN₁, hfin₁⟩ := hUtor_lf x
    obtain ⟨N₂, hN₂, hfin₂⟩ := hUret_lf x
    have hTfin : {t : SwarmV5.SwarmStage1ParPunctureIdx S1 | (Env t ∩ (N₁ ∩ N₂)).Nonempty}.Finite :=
      (hfin₁.union (hfin₂.biUnion fun k _ => hTorFib k)).subset fun t ⟨y, hyE, hy1, hy2⟩ => by
        rcases hyE with hyT | hyR
        · exact Or.inl ⟨y, hyT, hy1⟩
        · exact Or.inr (mem_biUnion (x := t.1) ⟨y, hyR, hy2⟩ rfl)
    refine ⟨N₁ ∩ N₂, Filter.inter_mem hN₁ hN₂, (hTfin.biUnion fun t _ => hFib_fin t).subset ?_⟩
    rintro i ⟨y, hyE, hyN⟩; exact mem_biUnion (x := torOf i) ⟨y, hyE, hyN⟩ rfl
  -- 2. Countable enumeration `e : J → ℕ`:
  have : Countable Qv.Q.S.κ :=
    swarmW09B_countable_of_locallyFinite_nonempty Qv.Q.S.whitney_lf fun k =>
      ⟨(Qv.Q.S.whitney k).core ⟨0, mem_closedBall_self zero_le_one⟩,
        (Qv.Q.S.whitney k).range_core_subset ⟨⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩⟩
  have : Countable (SwarmV5.SwarmStage1ParPunctureIdx S1) := inferInstance
  have (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Countable {i : J // torOf i = t} :=
    (hFib_fin t).countable.to_subtype
  have : Countable J :=
    Function.Injective.countable (f := fun i : J => (⟨torOf i, ⟨i, rfl⟩⟩ :
      Σ t : SwarmV5.SwarmStage1ParPunctureIdx S1, {i : J // torOf i = t}))
      fun _ _ h => congrArg (fun p => p.2.1) h
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat J
  -- 3. Closed static obstacle `Z_base` + `Z_stat`:
  let Z_col : Set M := ⋃ m : Qv.Q.S.κ, (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf
  have hZcol_cl : IsClosed Z_col :=
    (Qv.Q.S.outerCollar_lf.subset fun _ => Set.image_subset_range _ _).isClosed_iUnion fun m =>
      (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed
  let Z_base : Set M := s2bLocalFillGropeUnion S1 ∪ Z_col ∪ Z_glob
  have hZbase_cl : IsClosed Z_base := ((s2bLocalFillGropeUnion_isClosed S1).union hZcol_cl).union hZglob_cl
  have hZbase_retHalf (k : Qv.Q.S.κ) : Disjoint (swP1Wire03BRetHalf S1 k) Z_base :=
    ((swP1Wire03B_retHalf_clear_localFillGrope S1 k).union_right
      (swP1Wire03B_retHalf_clear_outerCollarClosedHalf S1 k)).union_right (hZglob_retHalf k)
  have hZbase_torOpen (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Disjoint (swP1Wire03BOpenTor S1 t) Z_base :=
    (((s2b_stage1ParTorus_clear_localFillGrope S1 t.2.2).union_right
      (swP1Wire03B_tor_clear_outerCollarClosedHalf S1 t)).mono_left (image_mono sdiff_subset)).union_right
        (hZglob_torOpen t)
  let Z_stat : Set M :=
    (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
      stage3WhitneyObstacle P Qv.Q.S.F' ∪
      (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
        Set.range (sep.M_B1 m).disc.core) ∪
      v6StepDKbB Qv ∪ Z_base
  have hZM1_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    rw [Set.iUnion_union_distrib]
    exact (((extra05E_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed).union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  have hZstat_cl : IsClosed Z_stat :=
    ((((extra05E_stage1_thickening_lf S1).isClosed_iUnion fun m =>
        (S1.T m).stage.toThickened.isCompact_thickening.isClosed).union
      Qv.Q.S.isClosed_obstacleW).union hZM1_cl).union (bdyV2_v6StepDKbB_isClosed Qv) |>.union hZbase_cl
  have hZfull_sub_Zstat : Z_full ⊆ Z_stat := by
    intro y hbad
    rcases hbad with ((((((hS1 | hW) | hM1) | hKbB) | hLoc) | hCol) | hZg)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hS1)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hW)))
    · exact Or.inl (Or.inl (Or.inr hM1))
    · exact Or.inl (Or.inr hKbB)
    · exact Or.inr (Or.inl (Or.inl hLoc))
    · rcases mem_iUnion.mp hCol with ⟨m, hm⟩
      rcases s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 m hm with hHalf | hRet
      · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, hHalf⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨m, S1.stage1_thickening_eq m ▸ Or.inl hRet⟩))))
    · exact Or.inr (Or.inr hZg)
  -- 4. Well-founded sequential selection via `stage3_exists_ordered_compatible_family`:
  let Pkg (i : J) : Type :=
    {d : Cdx25B2RegularAnnulus M × Bool × ℝ × ℝ × ℝ × ℝ × ℝ //
      let t := torOf i
      let Φ_B := (S1.B.base t.1).F (S1.ρ t.1)
      let s_dir : ℝ := if sgn i then 1 else -1
      let exitAng : ℝ := if isB i then θ_exit i else φ_exit i
      let A := d.1; let b_p := d.2.1; let Rv := d.2.2.1; let δe := d.2.2.2.1
      let qe := d.2.2.2.2.1; let ρe := d.2.2.2.2.2.1; let Rhi := d.2.2.2.2.2.2
      1 < Rv - δe ∧ Rv + 2 * δe < 9 / 8 ∧ 0 < δe ∧ 0 < qe ∧
      0 < ρe ∧ ρe ≤ ρ_cap i ∧ 1 < Rhi ∧ Rhi < min (9 / 8) (R_hi_cap i) ∧
      A.F '' cdx25B_annulus ⊆ Env t ∩ W_room i ∧
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          (S1.t t.1).torusMap t.2.1
            (if isB i then
              torusThickMap (rotAngle2D (θ_exit i) torusBaseE0)
                (rotAngle2D (qe * q.1.2.1 0) (rotAngle2D (φ_exit i) torusBaseE0))
                ((Rv + δe * q.1.2.1 1) • q.1.1.1)
            else
              torusThickMap (rotAngle2D (qe * q.1.2.1 0) (rotAngle2D (θ_exit i) torusBaseE0))
                (rotAngle2D (φ_exit i) torusBaseE0)
                ((Rv + δe * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          Φ_B (euc2ProdToEuc4 ((z_p i).1 + ρe • tgReflY2D (flipW i) (tgReflX2D b_p q.1.2.1), Rhi • q.1.1.1))) ∧
      Disjoint (A.F '' cdx25B_annulus) Z_stat ∧
      (∀ a v : Euc 2, |a 0| < Real.pi → |a 1| < Real.pi →
        (1 / 16 : ℝ) ≤ ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
        1 < ‖v‖ →
        (‖v‖ < Rv - δe →
          (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉
            A.F '' cdx25B_annulus) ∧
        (‖v‖ < Rv + 2 * δe →
          s_dir * ((if isB i then a 0 else a 1) - exitAng) < 0 →
          (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉
            A.F '' cdx25B_annulus) ∧
        (‖v‖ < Rv + 2 * δe →
          s_dir * ((if isB i then a 0 else a 1) - exitAng) ≤ 0 →
          ∀ z ∈ cdx25B_annulus, 1 < ‖(euc4ToEuc2Prod z).1‖ →
            A.F z ≠ (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)))))}
  have hMk (i : J) (Z_add : Set M) (hZa_cl : IsClosed Z_add)
      (hZa_ret : Disjoint (swP1Wire03BRetHalf S1 (torOf i).1) Z_add)
      (hZa_tor : Disjoint (swP1Wire03BOpenTor S1 (torOf i)) Z_add) :
      ∃ a : Pkg i, Disjoint (a.1.1.F '' cdx25B_annulus) Z_add := by
    let t := torOf i
    let Z_i : Set M := Z_base ∪ (Env t ∩ W_room i)ᶜ ∪ Z_add
    have hZi_cl : IsClosed Z_i := (hZbase_cl.union ((hEnv_open t).inter (hW_open i)).isClosed_compl).union hZa_cl
    have hZi_ret : Disjoint (swP1Wire03BRetHalf S1 t.1) Z_i :=
      ((hZbase_retHalf t.1).union_right (disjoint_compl_right.mono_left
        (subset_inter (hRetHalf_sub_Env t) (hW_retHalf i)))).union_right hZa_ret
    have hZi_tor : Disjoint (swP1Wire03BOpenTor S1 t) Z_i :=
      ((hZbase_torOpen t).union_right (disjoint_compl_right.mono_left
        (subset_inter (hOpenTor_sub_Env t) (hW_torOpen i)))).union_right hZa_tor
    obtain ⟨A, b_p, Rv, δe, qe, ρe, Rhi, _, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, hIn, hOut, hDisj, hW3⟩ :=
      swP1Wire03B3_single_exitRim_to_pole_tube (sep := sep) hFull hCar hClear H t.1 t.2.1 t.2.2
        (isB i) (sgn i) (flipW i) (hθ_lo i) (hθ_hi i) (hφ_lt i) (hout i)
        (z_p i) (hz_half i) (hz_ret i) (hρcap i) (hRhicap i) hZi_cl hZi_ret hZi_tor
    have hSub_EW : A.F '' cdx25B_annulus ⊆ Env t ∩ W_room i := fun y hy =>
      by_contra fun hnot => Set.disjoint_left.mp hDisj hy (Or.inr (Or.inl (Or.inr hnot)))
    refine ⟨⟨(A, b_p, Rv, δe, qe, ρe, Rhi), h1, h2, h3, h4, h5, h6, h7, h8, hSub_EW, hIn, hOut,
      hDisj.mono_right (Set.union_subset_union_right _ (subset_union_left.trans subset_union_left)), hW3⟩,
      hDisj.mono_right (subset_union_right.trans subset_union_right)⟩
  have hSeed (i : J) : Nonempty (Pkg i) := by
    obtain ⟨a, _⟩ := hMk i ∅ isClosed_empty (disjoint_empty _) (disjoint_empty _)
    exact ⟨a⟩
  have hStep (i : J) (prev : ∀ l, e l < e i → Pkg l)
      (_ : ∀ l j (hl : e l < e i) (hj : e j < e i), e j < e l →
        Disjoint ((prev l hl).1.1.F '' cdx25B_annulus) ((prev j hj).1.1.F '' cdx25B_annulus)) :
      ∃ a : Pkg i,
        (∀ l (hl : e l < e i), Disjoint (a.1.1.F '' cdx25B_annulus) ((prev l hl).1.1.F '' cdx25B_annulus)) ∧
        (∀ l j (hl : e l < e i) (hj : e j < e i), e j < e l → True) := by
    have : Finite {l : J // e l < e i} :=
      Finite.of_injective (fun l : {l : J // e l < e i} => (⟨e l.1, l.2⟩ : Fin (e i)))
        fun _ _ h => Subtype.ext (he_inj (congrArg Fin.val h))
    let Z_prev : Set M := ⋃ l : {l : J // e l < e i}, (prev l.1 l.2).1.1.F '' cdx25B_annulus
    have hZp_cl : IsClosed Z_prev := isClosed_iUnion_of_finite fun l =>
      (cdx25B_annulus_compact.image_of_continuousOn
        ((prev l.1 l.2).1.1.hcd.continuousOn.mono (prev l.1 l.2).1.1.hSub)).isClosed
    have hPrev_clear_S1 (l : {l : J // e l < e i}) (k : Qv.Q.S.κ) :
        Disjoint ((S1.T k).stage.toThickened.thickening) ((prev l.1 l.2).1.1.F '' cdx25B_annulus) :=
      ((prev l.1 l.2).2.2.2.2.2.2.2.2.2.2.2.2.1.mono_right
        ((Set.subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k).trans
          (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))).symm
    have hZp_ret : Disjoint (swP1Wire03BRetHalf S1 (torOf i).1) Z_prev :=
      disjoint_iUnion_right.mpr fun l =>
        (hPrev_clear_S1 l (torOf i).1).mono_left (swP1Wire03B_retHalf_subset_stage1 S1 (torOf i).1)
    have hZp_tor : Disjoint (swP1Wire03BOpenTor S1 (torOf i)) Z_prev :=
      disjoint_iUnion_right.mpr fun l =>
        (hPrev_clear_S1 l (torOf i).1).mono_left (fun _ hy =>
          S1.stage1_thickening_eq (torOf i).1 ▸ Or.inr (mem_iUnion.mpr ⟨(torOf i).2.1, image_mono sdiff_subset hy⟩))
    obtain ⟨a, ha_disj⟩ := hMk i Z_prev hZp_cl hZp_ret hZp_tor
    exact ⟨a, fun l hl => ha_disj.mono_right (Set.subset_iUnion (fun l' : {l' : J // e l' < e i} =>
      (prev l'.1 l'.2).1.1.F '' cdx25B_annulus) ⟨l, hl⟩), fun _ _ _ _ _ => trivial⟩
  obtain ⟨f, hR, _⟩ := stage3_exists_ordered_compatible_family e
    (R := fun _ _ a b => Disjoint (a.1.1.F '' cdx25B_annulus) (b.1.1.F '' cdx25B_annulus))
    (R3 := fun _ _ _ _ _ _ => True) hSeed hStep
  have hPw : Pairwise (Disjoint on fun i : J => (f i).1.1.F '' cdx25B_annulus) := fun i j hne => by
    rcases lt_or_gt_of_ne (fun h => hne (he_inj h)) with hlt | hgt
    · exact (hR j i hlt).symm
    · exact hR i j hgt
  have hLf : LocallyFinite (fun i : J => (f i).1.1.F '' cdx25B_annulus) :=
    hEnv_lf_J.subset fun i => (f i).2.2.2.2.2.2.2.2.2.1.trans inter_subset_left
  -- 5. Construct per-index open seam rooms `V_ent i` clearing `Z_stat` and all other `A_full j`:
  let Z_other (i : J) : Set M := ⋃ j : {j : J // j ≠ i}, (f j.1).1.1.F '' cdx25B_annulus
  have hZother_cl (i : J) : IsClosed (Z_other i) :=
    (hLf.comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
      (cdx25B_annulus_compact.image_of_continuousOn
        ((f j.1).1.1.hcd.continuousOn.mono (f j.1).1.1.hSub)).isClosed
  let V_ent (i : J) : Set M := (Z_stat ∪ Z_other i)ᶜ ∩ W_room i
  refine ⟨fun i => (f i).1.1, fun i => (f i).1.2.1, fun i => (f i).1.2.2.1,
    fun i => (f i).1.2.2.2.1, fun i => (f i).1.2.2.2.2.1, fun i => (f i).1.2.2.2.2.2.1,
    fun i => (f i).1.2.2.2.2.2.2, V_ent, hPw, hLf, fun i => ?_⟩
  rcases (f i).2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hSubEW, hIn, hOut, hDisj, hW3⟩
  have hSubV : (f i).1.1.F '' cdx25B_annulus ⊆ V_ent i := fun y hy => by
    refine ⟨?_, (hSubEW hy).2⟩
    rintro (hSt | hOth)
    · exact Set.disjoint_left.mp hDisj hy hSt
    · rcases mem_iUnion.mp hOth with ⟨⟨j, hjne⟩, hyj⟩
      exact Set.disjoint_left.mp (hPw hjne.symm) hy hyj
  have hV_disj_full : Disjoint (V_ent i) Z_full :=
    (disjoint_compl_left.mono_left inter_subset_left).mono_right (hZfull_sub_Zstat.trans subset_union_left)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    (hZstat_cl.union (hZother_cl i)).isOpen_compl.inter (hW_open i), hSubV, inter_subset_right,
    fun j hjne => (disjoint_compl_left.mono_left inter_subset_left).mono_right
      ((Set.subset_iUnion (fun l : {l : J // l ≠ i} => (f l.1).1.1.F '' cdx25B_annulus) ⟨j, hjne⟩).trans subset_union_right),
    hV_disj_full, hIn, hOut, hV_disj_full.mono_left hSubV, hW3⟩

/-- **1-Call Canonical `SwV3BSub32Canonical04AGood` Specialization (`swP1Wire03B_canonical04A_exitRim_to_pole_tubes`)**:
Extracts donor poles `z_p i`, automatically clears `TopAll`, `D_thin_all`, `extra05E_crescentUnion Qv`,
all static & full outer-collar obstacles, and any closed `Z_user` avoiding ONLY `swP1Wire03BRetHalf` and
`swP1Wire03BOpenTor` (`W1`), with general exit angles (`W2`) and sharp entrance separation + `V_ent` (`W3`). -/
theorem swP1Wire03B_canonical04A_exitRim_to_pole_tubes
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (isB sgn flipW : Bool × S2BPuncIdx Sel → Bool)
    (θ_exit φ_exit : Bool × S2BPuncIdx Sel → ℝ)
    (hθ_lo : ∀ i, -Real.pi + 3 / 8 ≤ θ_exit i)
    (hθ_hi : ∀ i, θ_exit i ≤ 7 / 16)
    (hφ_lt : ∀ i, |φ_exit i| < Real.pi - 1 / 4)
    (hout : ∀ i, (1 / 2 : ℝ) ≤ |θ_exit i| ∨ (1 / 2 : ℝ) ≤ |φ_exit i|)
    (ρ_cap R_hi_cap : Bool × S2BPuncIdx Sel → ℝ)
    (hρcap : ∀ i, 0 < ρ_cap i) (hRhicap : ∀ i, 1 < R_hi_cap i)
    (W_room : Bool × S2BPuncIdx Sel → Set M)
    (hW_open : ∀ i, IsOpen (W_room i))
    (hW_retHalf : ∀ i, swP1Wire03BRetHalf S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1 ⊆ W_room i)
    (hW_torOpen : ∀ i, swP1Wire03BOpenTor S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1) ⊆ W_room i)
    {Z_user : Set M} (hZuser_cl : IsClosed Z_user)
    (hZuser_retHalf : ∀ k : Qv.Q.S.κ, Disjoint (swP1Wire03BRetHalf S1 k) Z_user)
    (hZuser_torOpen : ∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1,
      Disjoint (swP1Wire03BOpenTor S1 t) Z_user) :
    let J := Bool × S2BPuncIdx Sel
    let torOf (i : J) : SwarmV5.SwarmStage1ParPunctureIdx S1 :=
      s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
    let TopAll : Set M :=
      ⋃ j : J, Set.range (CA_ext j).disc.framing ∪ Set.range (CB_ext j).disc.framing
    let D_thin_all : Set M :=
      ⋃ j : J, (((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
    let Z_canon : Set M :=
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
          Set.range (sep.M_B1 m).disc.core) ∪
        v6StepDKbB Qv ∪
        s2bLocalFillGropeUnion S1 ∪
        (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪
        TopAll ∪ D_thin_all ∪ extra05E_crescentUnion Qv ∪ Z_user
    ∃ (z_p : J → ClosedD2) (A_full : J → Cdx25B2RegularAnnulus M) (b_pole : J → Bool)
      (R_v δ_eff q_eff ρ_eff R_hi : J → ℝ) (V_ent : J → Set M),
      Pairwise (Disjoint on fun i : J => (A_full i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i : J => (A_full i).F '' cdx25B_annulus) ∧
      ∀ i : J,
        let t := torOf i
        let Φ_B := (S1.B.base t.1).F (S1.ρ t.1)
        let s_dir : ℝ := if sgn i then 1 else -1
        let exitAng : ℝ := if isB i then θ_exit i else φ_exit i
        ‖(z_p i).1‖ < Qv.Q.bandStart t.1 ∧
        (Qv.Q.S.whitney t.1).core (z_p i) = ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
        (∀ m : Fin (S1.C t.1).g, (S1.δ t.1).1 m < ‖(z_p i).1 - (S1.C t.1).u m‖) ∧
        1 < R_v i - δ_eff i ∧ R_v i + 2 * δ_eff i < 9 / 8 ∧ 0 < δ_eff i ∧ 0 < q_eff i ∧
        0 < ρ_eff i ∧ ρ_eff i ≤ ρ_cap i ∧ 1 < R_hi i ∧ R_hi i < min (9 / 8) (R_hi_cap i) ∧
        IsOpen (V_ent i) ∧ (A_full i).F '' cdx25B_annulus ⊆ V_ent i ∧ V_ent i ⊆ W_room i ∧
        (∀ j : J, j ≠ i → Disjoint (V_ent i) ((A_full j).F '' cdx25B_annulus)) ∧
        Disjoint (V_ent i) Z_canon ∧
        (∀ q : attachingRegion,
          (A_full i).F (handleToEuc4 q.1) =
            (S1.t t.1).torusMap t.2.1
              (if isB i then
                torusThickMap (rotAngle2D (θ_exit i) torusBaseE0)
                  (rotAngle2D (q_eff i * q.1.2.1 0) (rotAngle2D (φ_exit i) torusBaseE0))
                  ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1)
              else
                torusThickMap (rotAngle2D (q_eff i * q.1.2.1 0) (rotAngle2D (θ_exit i) torusBaseE0))
                  (rotAngle2D (φ_exit i) torusBaseE0)
                  ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1))) ∧
        (∀ q : attachingRegion,
          (A_full i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            Φ_B (euc2ProdToEuc4 ((z_p i).1 + ρ_eff i • tgReflY2D (flipW i) (tgReflX2D (b_pole i) q.1.2.1),
              R_hi i • q.1.1.1))) ∧
        Disjoint ((A_full i).F '' cdx25B_annulus) Z_canon ∧
        (∀ a v : Euc 2, |a 0| < Real.pi → |a 1| < Real.pi →
          (1 / 16 : ℝ) ≤ ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
            ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
          1 < ‖v‖ →
          (‖v‖ < R_v i - δ_eff i →
            (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉
              (A_full i).F '' cdx25B_annulus) ∧
          (‖v‖ < R_v i + 2 * δ_eff i →
            s_dir * ((if isB i then a 0 else a 1) - exitAng) < 0 →
            (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉
              (A_full i).F '' cdx25B_annulus) ∧
          (‖v‖ < R_v i + 2 * δ_eff i →
            s_dir * ((if isB i then a 0 else a 1) - exitAng) ≤ 0 →
            ∀ z ∈ cdx25B_annulus, 1 < ‖(euc4ToEuc2Prod z).1‖ →
              (A_full i).F z ≠
                (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))))) := by
  classical
  intro J torOf TopAll D_thin_all Z_canon
  have hBaseEq (i : J) : cdxAstra25_partnerBase Sel i.2 = (torOf i).1 := by
    dsimp only [cdxAstra25_partnerBase, torOf]
    rcases (Sel.partner i.2.1 i.2.2).1 with ⟨k, ⟨j | j, h⟩⟩ <;> rfl
  choose z_p hz_band hz_hit hz_strict _ using fun i : J => (R i.1).properties.2.2.2.2.2 i.2
  have hz_band' (i : J) : ‖(z_p i).1‖ < Qv.Q.bandStart (torOf i).1 := hBaseEq i ▸ hz_band i
  have hz_hit' (i : J) :
      (Qv.Q.S.whitney (torOf i).1).core (z_p i) = ((R i.1).torus i.2).torusMap (torusChordMap 0) :=
    hBaseEq i ▸ hz_hit i
  have hz_strict' (i : J) :
      ∀ m : Fin (S1.C (torOf i).1).g, (S1.δ (torOf i).1).1 m < ‖(z_p i).1 - (S1.C (torOf i).1).u m‖ :=
    hBaseEq i ▸ hz_strict i
  have hz_half (i : J) : ‖(z_p i).1‖ < 1 / 2 := (hz_band' i).trans (Qv.Q.bandStart_lt_half _)
  obtain ⟨hTop_cl, hTop_disj⟩ := swV3BSub32_04B_topAll_isClosed_and_clear h04A
  have hTop_S1 (k : Qv.Q.S.κ) : Disjoint (S1.T k).stage.toThickened.thickening TopAll :=
    (hTop_disj.mono_right (subset_union_left.trans'
      ((Set.subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k).trans
        (subset_union_left.trans subset_union_left)))).symm
  have hDthin_sub_full (j : J) :
      (((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆
        ((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨θ, φ, v, hθ, hφ, hv, rfl⟩ := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz
    refine ⟨torusThickMap θ φ ((1 / 2 : ℝ) • v),
      ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ,
        by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith, rfl⟩, ?_⟩
    change _ = ((R j.1).torus j.2).torusMap (torusNormalScale (1 / 2) (torusThickMap θ φ v))
    rw [torusNormalScale_torusThickMap hθ hφ hv]
  have hDthin_cl : IsClosed D_thin_all :=
    (h04A.hR_lf.subset hDthin_sub_full).isClosed_iUnion fun j => by
      have hcd : ContinuousOn (((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) modelPuncturedTorus4D :=
        ((R j.1).torus j.2).htor_cd.continuousOn.comp
          ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono fun z hz =>
            (swarmFullThickTorus4D_subset_openDom (modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz)).1)
          fun z hz => ((R j.1).torus j.2).htor_dom_full (by
            obtain ⟨θ, φ, v, hθ, hφ, hv, rfl⟩ := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz
            rw [torusNormalScale_torusThickMap hθ hφ hv]
            exact ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ,
              by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith, rfl⟩)
      exact (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn hcd).isClosed
  have hDthin_S1 (k : Qv.Q.S.κ) : Disjoint (S1.T k).stage.toThickened.thickening D_thin_all :=
    disjoint_iUnion_right.mpr fun j =>
      ((h04A.hDon j).2.2.2.2.2.1.mono_right
        ((Set.subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k).trans
          (subset_union_left.trans subset_union_left))).symm
  have hCres_cl : IsClosed (extra05E_crescentUnion Qv) := extra05E_crescentUnion_isClosed Qv hLift hFull
  have hCr_sub : extra05E_crescentUnion Qv ⊆
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res :=
    subset_union_right.trans subset_union_left
  have hCres_retHalf (k : Qv.Q.S.κ) : Disjoint (swP1Wire03BRetHalf S1 k) (extra05E_crescentUnion Qv) :=
    ((h04A.hClear.1.1.2.2.2.2.1 k).mono_right hCr_sub).mono_left (swP1Wire03B_retHalf_subset_retBase S1 k)
  have hCres_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      Disjoint ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) (extra05E_crescentUnion Qv) :=
    s2b_stage1ParTorus_clear_crescent Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
      hCr_sub h04A.hClear.1.1 t.2.2
  let Z_glob : Set M := TopAll ∪ D_thin_all ∪ extra05E_crescentUnion Qv ∪ Z_user
  have hZglob_cl : IsClosed Z_glob := ((hTop_cl.union hDthin_cl).union hCres_cl).union hZuser_cl
  have hZglob_retHalf (k : Qv.Q.S.κ) : Disjoint (swP1Wire03BRetHalf S1 k) Z_glob :=
    ((((hTop_S1 k).mono_left (swP1Wire03B_retHalf_subset_stage1 S1 k)).union_right
      ((hDthin_S1 k).mono_left (swP1Wire03B_retHalf_subset_stage1 S1 k))).union_right
        (hCres_retHalf k)).union_right (hZuser_retHalf k)
  have hZglob_torOpen (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      Disjoint (swP1Wire03BOpenTor S1 t) Z_glob := by
    have hSubT : swP1Wire03BOpenTor S1 t ⊆ (S1.T t.1).stage.toThickened.thickening :=
      fun _ hy => S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, image_mono sdiff_subset hy⟩)
    exact ((((hTop_S1 t.1).mono_left hSubT).union_right ((hDthin_S1 t.1).mono_left hSubT)).union_right
      ((hCres_tor t).mono_left (image_mono sdiff_subset))).union_right (hZuser_torOpen t)
  have hCar : oc.toF3S2.clean.carrierUnion ⊆
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res :=
    (subset_union_left.trans subset_union_left).trans subset_union_left
  obtain ⟨A_full, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, V_ent, hPw, hLf, hEach⟩ :=
    swP1Wire03B_simultaneous_exitRim_to_pole_tubes (sep := sep) Sel hFull hCar h04A.hClear h04A.hHalf
      isB sgn flipW θ_exit φ_exit hθ_lo hθ_hi hφ_lt hout
      z_p hz_half hz_strict' ρ_cap R_hi_cap hρcap hRhicap W_room hW_open hW_retHalf hW_torOpen
      hZglob_cl hZglob_retHalf hZglob_torOpen
  have hCanon_sub : Z_canon ⊆
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
          Set.range (sep.M_B1 m).disc.core) ∪
        v6StepDKbB Qv ∪ s2bLocalFillGropeUnion S1 ∪
        (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪ Z_glob := by
    intro y hbad
    rcases hbad with (((((((((hS1 | hWh) | hM1) | hKbB) | hLoc) | hCol) | hTop) | hD) | hCr) | hZu)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hS1)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hWh)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hM1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hKbB)))
    · exact Or.inl (Or.inl (Or.inr hLoc))
    · exact Or.inl (Or.inr hCol)
    · exact Or.inr (Or.inl (Or.inl (Or.inl hTop)))
    · exact Or.inr (Or.inl (Or.inl (Or.inr hD)))
    · exact Or.inr (Or.inl (Or.inr hCr))
    · exact Or.inr (Or.inr hZu)
  refine ⟨z_p, A_full, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, V_ent, hPw, hLf, fun i => ?_⟩
  rcases hEach i with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hVo, hSubV, hVW, hVoth, hVdisj, hIn, hOut, hDisj, hW3⟩
  exact ⟨hz_band' i, hz_hit' i, hz_strict' i, h1, h2, h3, h4, h5, h6, h7, h8,
    hVo, hSubV, hVW, hVoth, hVdisj.mono_right hCanon_sub, hIn, hOut, hDisj.mono_right hCanon_sub, hW3⟩

end GlobalW123Splice

#print axioms swP1Wire03B_simultaneous_exitRim_to_pole_tubes
#print axioms swP1Wire03B_canonical04A_exitRim_to_pole_tubes

end Poincare4DModern.Core
