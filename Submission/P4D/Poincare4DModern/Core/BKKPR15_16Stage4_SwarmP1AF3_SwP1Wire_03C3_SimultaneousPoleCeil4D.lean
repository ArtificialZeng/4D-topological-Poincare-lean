/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C2_SingleTubePoleCeil4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Global Simultaneous Straightened Pole-Ceiling & `Z_adapt` Tubes (`SwP1Wire_03C3`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C3_SimultaneousPoleCeil4D`)

`SwP1Wire_03C3`: global simultaneous induction over `SwP1Wire_03C2` producing pairwise disjoint, locally finite `A_full` and `V_ent`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
local notation "p2e" => euc2ProdToEuc4
local notation "e2p" => euc4ToEuc2Prod
local notation "Ann" => cdx25B_annulus

section SimultaneousPoleCeil03C3

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Global Simultaneous Straightened Pole-Ceiling & `Z_adapt` Tubes (`swP1Wire03C3_simultaneous_exitRim_to_pole_tubes`)**. -/
theorem swP1Wire03C3_simultaneous_exitRim_to_pole_tubes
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
    (Φ_str : Qv.Q.S.κ → SmoothEucDiffeo 4) (u_fix : Qv.Q.S.κ → Euc 2) (r_fix : Qv.Q.S.κ → ℝ)
    (hufix_half : ∀ k, ‖u_fix k‖ + r_fix k < 1 / 2)
    (hufix_punc : ∀ k (m : Fin (S1.C k).g), (S1.δ k).1 m + r_fix k < ‖u_fix k - (S1.C k).u m‖)
    (hΦ_snd : ∀ k (z : Euc4), euc4SndCLM ((Φ_str k).toEquiv z) = euc4SndCLM z)
    (hΦ_out : ∀ k (u v : Euc 2), ¬ (u ∈ Metric.ball (u_fix k) (r_fix k) ∧ ‖v‖ < 7 / 4) →
      (Φ_str k).toEquiv (p2e (u, v)) = p2e (u, v))
    (n_av : Bool × S2BPuncIdx Sel → ℕ)
    (u_av : ∀ i : Bool × S2BPuncIdx Sel, Fin (n_av i) → Euc 2)
    (r_av : ∀ i : Bool × S2BPuncIdx Sel, Fin (n_av i) → ℝ)
    (hrav0 : ∀ i a, 0 < r_av i a)
    (huav_half : ∀ i a, ‖u_av i a‖ + r_av i a < 1 / 2)
    (huav_pw : ∀ i, Pairwise fun a b : Fin (n_av i) => r_av i a + r_av i b < ‖u_av i a - u_av i b‖)
    (huav_punc : ∀ i (m : Fin (S1.C (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1).g) (a : Fin (n_av i)),
      (S1.δ (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1).1 m + r_av i a <
        ‖(S1.C (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1).u m - u_av i a‖)
    (isB sgn flipW : Bool × S2BPuncIdx Sel → Bool)
    (θ_exit φ_exit : Bool × S2BPuncIdx Sel → ℝ)
    (hθ_lo : ∀ i, -Real.pi + 3 / 8 ≤ θ_exit i) (hθ_hi : ∀ i, θ_exit i ≤ 7 / 16)
    (hφ_lt : ∀ i, |φ_exit i| < Real.pi - 1 / 4)
    (hNoBack : ∀ i,
      (isB i = false → (sgn i = true → φ_exit i ≤ -(3 / 4)) ∧ (sgn i = false → (3 / 4) ≤ φ_exit i)) ∧
      (isB i = true → (sgn i = true → θ_exit i ≤ -(3 / 4)) ∧ (sgn i = false → -(1 / 2) ≤ θ_exit i ∧ (3 / 4) ≤ |φ_exit i|)))
    (z_p : Bool × S2BPuncIdx Sel → ClosedD2)
    (r_u_req ρ_cap R_hi_cap R_v_cap r_turn_cap : Bool × S2BPuncIdx Sel → ℝ)
    (hru0 : ∀ i, 0 < r_u_req i)
    (hru_ret : ∀ i, ∀ u ∈ Metric.closedBall (z_p i).1 (r_u_req i),
      let k := (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1
      ‖u‖ < 1 / 2 ∧ (∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖u - (S1.C k).u m‖) ∧ (∀ a : Fin (n_av i), r_av i a < ‖u - u_av i a‖))
    (hρcap : ∀ i, 0 < ρ_cap i) (hRhicap : ∀ i, 1 < R_hi_cap i) (hRvcap : ∀ i, 1 < R_v_cap i) (hrturn0 : ∀ i, 0 < r_turn_cap i)
    (W_room : Bool × S2BPuncIdx Sel → Set M) (hW_open : ∀ i, IsOpen (W_room i))
    (hW_retAvoid : ∀ i, let k := (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1
      swP1Wire03C0RetHalfAvoid (Φ_str k) S1 k (u_av i) (r_av i) ⊆ W_room i)
    (hW_torOpen : ∀ i, swP1Wire03BOpenTor S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1) ⊆ W_room i)
    (Z_ind : Bool × S2BPuncIdx Sel → Set M) (hZind_cl : ∀ i, IsClosed (Z_ind i))
    (hZind_retAvoid : ∀ i, let k := (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1
      Disjoint (swP1Wire03C0RetHalfAvoid (Φ_str k) S1 k (u_av i) (r_av i)) (Z_ind i))
    (hZind_cor : ∀ i, let t := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
      ∀ a ∈ swP1Wire03C2A0Corridor (isB i) (sgn i) (θ_exit i) (φ_exit i),
        |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
        (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
        ∀ v : Euc 2, ‖v‖ ≤ 1 → (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (p2e (a, v))) ∉ Z_ind i)
    (K_hi : Bool × S2BPuncIdx Sel → ℝ → Set M)
    (hKhi_cl : ∀ i (ε_c : ℝ), 0 < ε_c → IsClosed (K_hi i ε_c))
    (hKhi_ret : ∀ i (ε_c : ℝ), 0 < ε_c →
      Disjoint (S1.B.swarmRetainedBase S1.ρ (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1) (K_hi i ε_c))
    (hKhi_tor : ∀ i (ε_c : ℝ), 0 < ε_c → let t := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
      Disjoint ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) (K_hi i ε_c))
    (Z_adapt : Bool × S2BPuncIdx Sel → Set M) (hZadapt_cl : ∀ i, IsClosed (Z_adapt i))
    (hZadapt_retAvoid : ∀ i, let k := (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1
      Disjoint (swP1Wire03C0RetHalfAvoid (Φ_str k) S1 k (u_av i) (r_av i)) (Z_adapt i))
    (hZadapt_torFar : ∀ i,
      let t := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
      let s_dir : ℝ := if sgn i then 1 else -1
      let exitAng : ℝ := if isB i then θ_exit i else φ_exit i
      let otherAng : ℝ := if isB i then φ_exit i else θ_exit i
      ∀ a v : Euc 2, |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
        (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
        (0 < s_dir * ((if isB i then a 0 else a 1) - exitAng) ∨
          (1 / 16 : ℝ) < |(if isB i then a 1 else a 0) - otherAng|) →
        ‖v‖ ≤ 1 →
        (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (p2e (a, v))) ∉ Z_adapt i) :
    let J := Bool × S2BPuncIdx Sel
    let torOf (i : J) : SwarmV5.SwarmStage1ParPunctureIdx S1 := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
    let Z_full (i : J) : Set M :=
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) ∪
        v6StepDKbB Qv ∪ s2bLocalFillGropeUnion S1 ∪
        (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪ Z_ind i
    ∃ (A_full : J → Cdx25B2RegularAnnulus M) (b_pole : J → Bool)
      (R_v δ_eff q_eff ρ_eff R_hi δ_ceil ε_hi_cut : J → ℝ) (V_ent : J → Set M),
      Pairwise (Disjoint on fun i : J => (A_full i).F '' Ann) ∧
      LocallyFinite (fun i : J => (A_full i).F '' Ann) ∧
      ∀ i : J,
        let t := torOf i
        let Φ_eff : Euc4 → M := (S1.B.base t.1).F (S1.ρ t.1) ∘ (Φ_str t.1).toEquiv
        let a_start : Euc 2 := WithLp.toLp 2 ![θ_exit i, φ_exit i]
        let s_dir : ℝ := if sgn i then 1 else -1
        let exitAng : ℝ := if isB i then θ_exit i else φ_exit i
        1 < R_v i - δ_eff i ∧ R_v i + 2 * δ_eff i < min (9 / 8) (R_v_cap i) ∧ 0 < δ_eff i ∧ 0 < q_eff i ∧
        0 < ρ_eff i ∧ ρ_eff i ≤ min (r_u_req i) (ρ_cap i) ∧ 1 < R_hi i ∧ R_hi i < min (9 / 8) (R_hi_cap i) ∧ 0 < δ_ceil i ∧
        0 < ε_hi_cut i ∧ 1 + ε_hi_cut i ≤ R_hi i + δ_ceil i ∧ Disjoint ((A_full i).F '' Ann) (K_hi i (ε_hi_cut i)) ∧
        IsOpen (V_ent i) ∧ (A_full i).F '' Ann ⊆ V_ent i ∧ V_ent i ⊆ W_room i ∧
        (∀ j : J, j ≠ i → Disjoint (V_ent i) ((A_full j).F '' Ann)) ∧
        Disjoint (V_ent i) (Z_full i) ∧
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
            Φ_eff (euc2ProdToEuc4 ((z_p i).1 + ρ_eff i • tgReflY2D (flipW i) (tgReflX2D (b_pole i) q.1.2.1),
              R_hi i • q.1.1.1))) ∧
        Disjoint ((A_full i).F '' cdx25B_annulus) (Z_full i) ∧
        (∀ u ∈ Metric.closedBall (z_p i).1 (r_u_req i), ∀ v : Euc 2, R_hi i < ‖v‖ → ‖v‖ ≤ R_hi i + δ_ceil i →
          Φ_eff (euc2ProdToEuc4 (u, v)) ∉ (A_full i).F '' cdx25B_annulus) ∧
        (∀ a v : Euc 2, |a 0| < Real.pi → |a 1| < Real.pi →
          (1 / 16 : ℝ) ≤ ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
            ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
          1 < ‖v‖ →
          (‖v‖ < R_v i - δ_eff i →
            (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ (A_full i).F '' cdx25B_annulus) ∧
          (‖v‖ < R_v i + 2 * δ_eff i →
            s_dir * ((if isB i then a 0 else a 1) - exitAng) < 0 →
            (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ (A_full i).F '' cdx25B_annulus) ∧
          (‖v‖ < R_v i + 2 * δ_eff i →
            s_dir * ((if isB i then a 0 else a 1) - exitAng) ≤ 0 →
            ∀ z ∈ cdx25B_annulus, 1 < ‖(euc4ToEuc2Prod z).1‖ →
              (A_full i).F z ≠ (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))))) ∧
        (∀ z ∈ cdx25B_annulus,
          (A_full i).F z ∉ Z_adapt i ∨
            ∃ a v : Euc 2, ‖a - a_start‖ < r_turn_cap i ∧ R_v i - δ_eff i ≤ ‖v‖ ∧ ‖v‖ < R_v_cap i ∧
              0 ≤ s_dir * ((if isB i then a 0 else a 1) - exitAng) ∧
              (1 < ‖(euc4ToEuc2Prod z).1‖ → 0 < s_dir * ((if isB i then a 0 else a 1) - exitAng)) ∧
              (A_full i).F z = (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)))) := by
  classical
  intro J torOf Z_full
  let K_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M := (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D
  have hTorFib (k : Qv.Q.S.κ) : {t : SwarmV5.SwarmStage1ParPunctureIdx S1 | t.1 = k}.Finite := by
    let g : ↑{t : SwarmV5.SwarmStage1ParPunctureIdx S1 | t.1 = k} → Fin (S1.C k).g :=
      fun t => ⟨t.1.2.1.val, by rcases t with ⟨⟨k', j, _⟩, hk⟩; change k' = k at hk; subst hk; exact j.isLt⟩
    exact Set.finite_coe_iff.mp (Finite.of_injective g fun ⟨⟨k₁, j₁, _⟩, hk₁⟩ ⟨⟨k₂, j₂, _⟩, hk₂⟩ hEq => by
      have h1 : k₁ = k := hk₁; have h2 : k₂ = k := hk₂
      have hv : j₁.val = j₂.val := congrArg Fin.val hEq
      subst h1; subst h2; cases Fin.ext hv; rfl)
  have hKtor_lf : LocallyFinite K_tor := fun x => by
    obtain ⟨U, hU, hfin⟩ := extra05E_stage1_thickening_lf S1 x
    refine ⟨U, hU, (hfin.biUnion fun k _ => hTorFib k).subset fun t ⟨y, hyK, hyU⟩ =>
      mem_biUnion (x := t.1) ⟨y, by dsimp only; rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨t.2.1, hyK⟩), hyU⟩ rfl⟩
  have hRet_lf : LocallyFinite (fun k : Qv.Q.S.κ => S1.B.swarmRetainedBase S1.ρ k) :=
    (extra05E_stage1_thickening_lf S1).subset fun k => by rw [S1.stage1_thickening_eq]; exact subset_union_left
  let U_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M := ⋃ x ∈ K_tor t, r ⁻¹' Metric.ball (r x) 1
  let U_ret (k : Qv.Q.S.κ) : Set M := ⋃ x ∈ S1.B.swarmRetainedBase S1.ρ k, r ⁻¹' Metric.ball (r x) 1
  let Env (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M := U_tor t ∪ U_ret t.1
  have hEnv_open (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : IsOpen (Env t) :=
    (isOpen_biUnion fun _ _ => Metric.isOpen_ball.preimage P.continuous_r).union
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball.preimage P.continuous_r)
  have hOpenTor_sub_Env (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : swP1Wire03BOpenTor S1 t ⊆ Env t :=
    fun _ hx => Or.inl (mem_biUnion (image_mono sdiff_subset hx) (Metric.mem_ball_self zero_lt_one))
  have hRetAvoid_sub_Env (i : J) :
      swP1Wire03C0RetHalfAvoid (Φ_str (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i) ⊆ Env (torOf i) :=
    fun _ hx => Or.inr (mem_biUnion (swP1Wire03C3_retHalfAvoid_subset_retBase (Φ_str (torOf i).1) S1 (torOf i).1
      (u_av i) (r_av i) (u_fix (torOf i).1) (hufix_half _) (hufix_punc _) (hΦ_snd _) (hΦ_out _) hx) (Metric.mem_ball_self zero_lt_one))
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
    ((Set.finite_univ : (Set.univ : Set Bool).Finite).prod (s2b_inTor_finite Sel t)).subset fun ⟨_, _⟩ hp => ⟨Set.mem_univ _, hp⟩
  have hEnv_lf_J : LocallyFinite (fun i : J => Env (torOf i)) := fun x => by
    obtain ⟨N₁, hN₁, hfin₁⟩ := hUtor_lf x; obtain ⟨N₂, hN₂, hfin₂⟩ := hUret_lf x
    have hTfin : {t : SwarmV5.SwarmStage1ParPunctureIdx S1 | (Env t ∩ (N₁ ∩ N₂)).Nonempty}.Finite :=
      (hfin₁.union (hfin₂.biUnion fun k _ => hTorFib k)).subset fun t ⟨y, hyE, hy1, hy2⟩ => by
        rcases hyE with hyT | hyR; exact Or.inl ⟨y, hyT, hy1⟩; exact Or.inr (mem_biUnion (x := t.1) ⟨y, hyR, hy2⟩ rfl)
    exact ⟨N₁ ∩ N₂, Filter.inter_mem hN₁ hN₂, (hTfin.biUnion fun t _ => hFib_fin t).subset fun i ⟨y, hyE, hyN⟩ =>
      mem_biUnion (x := torOf i) ⟨y, hyE, hyN⟩ rfl⟩
  have : Countable Qv.Q.S.κ := swarmW09B_countable_of_locallyFinite_nonempty Qv.Q.S.whitney_lf fun k =>
    ⟨(Qv.Q.S.whitney k).core ⟨0, mem_closedBall_self zero_le_one⟩, (Qv.Q.S.whitney k).range_core_subset ⟨_, rfl⟩⟩
  have : Countable (SwarmV5.SwarmStage1ParPunctureIdx S1) := inferInstance
  have (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Countable {i : J // torOf i = t} := (hFib_fin t).countable.to_subtype
  have : Countable J := Function.Injective.countable (f := fun i : J => (⟨torOf i, ⟨i, rfl⟩⟩ :
    Σ t : SwarmV5.SwarmStage1ParPunctureIdx S1, {i : J // torOf i = t})) fun _ _ h => congrArg (fun p => p.2.1) h
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat J
  obtain ⟨hZst0_cl, hZst0_ret, hZst0_tor⟩ := swP1Wire03C3_static_clear_retAvoid_and_openTor S1
  let Z_col : Set M := ⋃ m : Qv.Q.S.κ, (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf
  let Z_base (i : J) : Set M := (s2bLocalFillGropeUnion S1 ∪ Z_col) ∪ Z_ind i
  have hZbase_cl (i : J) : IsClosed (Z_base i) := hZst0_cl.union (hZind_cl i)
  have hZbase_retAvoid (i : J) : Disjoint (swP1Wire03C0RetHalfAvoid (Φ_str (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i)) (Z_base i) :=
    ((hZst0_ret (torOf i).1).mono_left (swP1Wire03C0_retHalfAvoid_subset_retHalf _ S1 _ _ _ _
      (hufix_half _) (hufix_punc _) (hΦ_snd _) (hΦ_out _))).union_right (hZind_retAvoid i)
  have hZbase_cor (i : J) : ∀ a ∈ swP1Wire03C2A0Corridor (isB i) (sgn i) (θ_exit i) (φ_exit i),
      |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
      ∀ v : Euc 2, ‖v‖ ≤ 1 → (S1.t (torOf i).1).torusMap (torOf i).2.1 (sub24Prot_torAngleChart (p2e (a, v))) ∉ Z_base i :=
    fun a hcor ha0 ha1 hq v hv hmem => hmem.elim
      (swP1Wire03C2_corridor_of_torOpen S1 (torOf i).1 (torOf i).2.1 (hZst0_tor (torOf i)) a v ha0 ha1 hq hv)
      (hZind_cor i a hcor ha0 ha1 hq v hv)
  let Z_stat (i : J) : Set M :=
    (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪ stage3WhitneyObstacle P Qv.Q.S.F' ∪
      (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) ∪
      v6StepDKbB Qv ∪ Z_base i
  have hZstat_cl (i : J) : IsClosed (Z_stat i) := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hZM1_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) := by
      rw [Set.iUnion_union_distrib]
      exact (((extra05E_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
          fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed).union
        (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
          fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
    exact ((((extra05E_stage1_thickening_lf S1).isClosed_iUnion fun m =>
        (S1.T m).stage.toThickened.isCompact_thickening.isClosed).union
      Qv.Q.S.isClosed_obstacleW).union hZM1_cl).union (bdyV2_v6StepDKbB_isClosed Qv) |>.union (hZbase_cl i)
  have hZfull_sub_Zstat (i : J) : Z_full i ⊆ Z_stat i := fun y hbad => by
    rcases hbad with ((((((hS1 | hW) | hM1) | hKbB) | hLoc) | hCol) | hZi)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hS1)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hW)))
    · exact Or.inl (Or.inl (Or.inr hM1))
    · exact Or.inl (Or.inr hKbB)
    · exact Or.inr (Or.inl (Or.inl hLoc))
    · rcases mem_iUnion.mp hCol with ⟨m, hm⟩
      rcases s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 m hm with hHalf | hRet
      · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, hHalf⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨m, S1.stage1_thickening_eq m ▸ Or.inl hRet⟩))))
    · exact Or.inr (Or.inr hZi)
  let Pkg (i : J) : Type :=
    {d : Cdx25B2RegularAnnulus M × Bool × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ //
      let t := torOf i; let Φ_eff : Euc4 → M := (S1.B.base t.1).F (S1.ρ t.1) ∘ (Φ_str t.1).toEquiv
      let a_start : Euc 2 := WithLp.toLp 2 ![θ_exit i, φ_exit i]
      let s_dir : ℝ := if sgn i then 1 else -1; let exitAng : ℝ := if isB i then θ_exit i else φ_exit i
      let A := d.1; let b_p := d.2.1; let Rv := d.2.2.1; let δe := d.2.2.2.1
      let qe := d.2.2.2.2.1; let ρe := d.2.2.2.2.2.1; let Rhi := d.2.2.2.2.2.2.1
      let δc := d.2.2.2.2.2.2.2.1; let εc := d.2.2.2.2.2.2.2.2
      1 < Rv - δe ∧ Rv + 2 * δe < min (9 / 8) (R_v_cap i) ∧ 0 < δe ∧ 0 < qe ∧
      0 < ρe ∧ ρe ≤ min (r_u_req i) (ρ_cap i) ∧ 1 < Rhi ∧ Rhi < min (9 / 8) (R_hi_cap i) ∧ 0 < δc ∧
      0 < εc ∧ 1 + εc ≤ Rhi + δc ∧ Disjoint (A.F '' Ann) (K_hi i εc) ∧
      A.F '' Ann ⊆ Env t ∩ W_room i ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = (S1.t t.1).torusMap t.2.1
        (if isB i then torusThickMap (rotAngle2D (θ_exit i) torusBaseE0)
            (rotAngle2D (qe * q.1.2.1 0) (rotAngle2D (φ_exit i) torusBaseE0)) ((Rv + δe * q.1.2.1 1) • q.1.1.1)
          else torusThickMap (rotAngle2D (qe * q.1.2.1 0) (rotAngle2D (θ_exit i) torusBaseE0))
            (rotAngle2D (φ_exit i) torusBaseE0) ((Rv + δe * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ q : attachingRegion, A.F (p2e ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        Φ_eff (p2e ((z_p i).1 + ρe • tgReflY2D (flipW i) (tgReflX2D b_p q.1.2.1), Rhi • q.1.1.1))) ∧
      Disjoint (A.F '' Ann) (Z_stat i) ∧
      (∀ u ∈ Metric.closedBall (z_p i).1 (r_u_req i), ∀ v : Euc 2, Rhi < ‖v‖ → ‖v‖ ≤ Rhi + δc →
        Φ_eff (p2e (u, v)) ∉ A.F '' Ann) ∧
      (∀ a v : Euc 2, |a 0| < Real.pi → |a 1| < Real.pi →
        (1 / 16 : ℝ) ≤ ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 → 1 < ‖v‖ →
        (‖v‖ < Rv - δe → (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (p2e (a, v))) ∉ A.F '' Ann) ∧
        (‖v‖ < Rv + 2 * δe → s_dir * ((if isB i then a 0 else a 1) - exitAng) < 0 →
          (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (p2e (a, v))) ∉ A.F '' Ann) ∧
        (‖v‖ < Rv + 2 * δe → s_dir * ((if isB i then a 0 else a 1) - exitAng) ≤ 0 →
          ∀ z ∈ Ann, 1 < ‖(e2p z).1‖ → A.F z ≠ (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (p2e (a, v))))) ∧
      (∀ z ∈ Ann, A.F z ∉ Z_adapt i ∨
        ∃ a v : Euc 2, ‖a - a_start‖ < r_turn_cap i ∧ Rv - δe ≤ ‖v‖ ∧ ‖v‖ < R_v_cap i ∧
          0 ≤ s_dir * ((if isB i then a 0 else a 1) - exitAng) ∧
          (1 < ‖(e2p z).1‖ → 0 < s_dir * ((if isB i then a 0 else a 1) - exitAng)) ∧
          A.F z = (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (p2e (a, v))))}
  have hMk (i : J) (Z_add : Set M) (hZa_cl : IsClosed Z_add)
      (hZa_ret : Disjoint (swP1Wire03C0RetHalfAvoid (Φ_str (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i)) Z_add)
      (hZa_tor : Disjoint (swP1Wire03BOpenTor S1 (torOf i)) Z_add) :
      ∃ a : Pkg i, Disjoint (a.1.1.F '' Ann) Z_add := by
    let t := torOf i
    let Z_i : Set M := Z_base i ∪ (Env t ∩ W_room i)ᶜ ∪ Z_add
    have hZi_cl : IsClosed Z_i := ((hZbase_cl i).union ((hEnv_open t).inter (hW_open i)).isClosed_compl).union hZa_cl
    have hZi_ret : Disjoint (swP1Wire03C0RetHalfAvoid (Φ_str t.1) S1 t.1 (u_av i) (r_av i)) Z_i :=
      ((hZbase_retAvoid i).union_right (disjoint_compl_right.mono_left (subset_inter (hRetAvoid_sub_Env i) (hW_retAvoid i)))).union_right hZa_ret
    have hZi_cor : ∀ a ∈ swP1Wire03C2A0Corridor (isB i) (sgn i) (θ_exit i) (φ_exit i),
        |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
        (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
        ∀ v : Euc 2, ‖v‖ ≤ 1 → (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (p2e (a, v))) ∉ Z_i :=
      fun a hcor ha0 ha1 hq v hv hmem => by
        rcases hmem with (hb | hcomp) | hza
        · exact hZbase_cor i a hcor ha0 ha1 hq v hv hb
        · exact swP1Wire03C2_corridor_of_torOpen S1 t.1 t.2.1
            (disjoint_compl_right.mono_left (subset_inter (hOpenTor_sub_Env t) (hW_torOpen i))) a v ha0 ha1 hq hv hcomp
        · exact swP1Wire03C2_corridor_of_torOpen S1 t.1 t.2.1 hZa_tor a v ha0 ha1 hq hv hza
    obtain ⟨A, b_p, Rv, δe, qe, ρe, Rhi, δc, εc, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, hεc0, hεc_le, hKhi_disj, _, _, _,
      hIn, hOut, hDisj, hCeil, hW3, hAd⟩ :=
      swP1Wire03C2_single_exitRim_to_pole_tube (sep := sep) hFull hCar hClear H t.1 t.2.1 t.2.2
        (isB i) (sgn i) (flipW i) (Φ_str t.1) (u_fix t.1) (hufix_half t.1) (hufix_punc t.1) (hΦ_snd t.1) (hΦ_out t.1)
        (u_av i) (r_av i) (hrav0 i) (huav_half i) (huav_pw i) (huav_punc i)
        (hθ_lo i) (hθ_hi i) (hφ_lt i) (hNoBack i) (z_p i) (hru0 i) (hru_ret i) (hρcap i) (hRhicap i) (hRvcap i) (hrturn0 i)
        hZi_cl hZi_ret hZi_cor (K_hi i) (hKhi_cl i) (hKhi_ret i) (hKhi_tor i) (hZadapt_cl i) (hZadapt_retAvoid i) (hZadapt_torFar i)
    have hSub_EW : A.F '' Ann ⊆ Env t ∩ W_room i := fun _ hy =>
      by_contra fun hnot => Set.disjoint_left.mp hDisj hy (Or.inr (Or.inl (Or.inr hnot)))
    exact ⟨⟨(A, b_p, Rv, δe, qe, ρe, Rhi, δc, εc), h1, h2, h3, h4, h5, h6, h7, h8, h9, hεc0, hεc_le, hKhi_disj, hSub_EW, hIn, hOut,
      hDisj.mono_right (Set.union_subset_union_right _ (subset_union_left.trans subset_union_left)), hCeil, hW3, hAd⟩,
      hDisj.mono_right (subset_union_right.trans subset_union_right)⟩
  have hSeed (i : J) : Nonempty (Pkg i) := by
    obtain ⟨a, _⟩ := hMk i ∅ isClosed_empty (Set.disjoint_empty _) (Set.disjoint_empty _); exact ⟨a⟩
  have hStep (i : J) (prev : ∀ l, e l < e i → Pkg l)
      (_ : ∀ l j (hl : e l < e i) (hj : e j < e i), e j < e l →
        Disjoint ((prev l hl).1.1.F '' cdx25B_annulus) ((prev j hj).1.1.F '' cdx25B_annulus)) :
      ∃ a : Pkg i,
        (∀ l (hl : e l < e i), Disjoint (a.1.1.F '' cdx25B_annulus) ((prev l hl).1.1.F '' cdx25B_annulus)) ∧
        (∀ l j (hl : e l < e i) (hj : e j < e i), e j < e l → True) := by
    have : Finite {l : J // e l < e i} := Finite.of_injective (fun l : {l : J // e l < e i} => (⟨e l.1, l.2⟩ : Fin (e i)))
      fun _ _ h => Subtype.ext (he_inj (congrArg Fin.val h))
    let Z_prev : Set M := ⋃ l : {l : J // e l < e i}, (prev l.1 l.2).1.1.F '' cdx25B_annulus
    have hZp_cl : IsClosed Z_prev := isClosed_iUnion_of_finite fun l =>
      (cdx25B_annulus_compact.image_of_continuousOn ((prev l.1 l.2).1.1.hcd.continuousOn.mono (prev l.1 l.2).1.1.hSub)).isClosed
    have hPrev_clear_S1 (l : {l : J // e l < e i}) (k : Qv.Q.S.κ) :
        Disjoint ((S1.T k).stage.toThickened.thickening) ((prev l.1 l.2).1.1.F '' Ann) :=
      ((prev l.1 l.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mono_right
        ((Set.subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k).trans
          (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))).symm
    have hZp_ret : Disjoint (swP1Wire03C0RetHalfAvoid (Φ_str (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i)) Z_prev :=
      disjoint_iUnion_right.mpr fun l => (hPrev_clear_S1 l (torOf i).1).mono_left
        ((swP1Wire03C3_retHalfAvoid_subset_retBase _ S1 _ _ _ _ (hufix_half _) (hufix_punc _) (hΦ_snd _) (hΦ_out _)).trans
          (by rw [S1.stage1_thickening_eq]; exact subset_union_left))
    have hZp_tor : Disjoint (swP1Wire03BOpenTor S1 (torOf i)) Z_prev :=
      disjoint_iUnion_right.mpr fun l => (hPrev_clear_S1 l (torOf i).1).mono_left
        (fun _ hy => S1.stage1_thickening_eq (torOf i).1 ▸ Or.inr (mem_iUnion.mpr ⟨(torOf i).2.1, image_mono sdiff_subset hy⟩))
    obtain ⟨a, ha_disj⟩ := hMk i Z_prev hZp_cl hZp_ret hZp_tor
    exact ⟨a, fun l hl => ha_disj.mono_right (Set.subset_iUnion (fun l' : {l' : J // e l' < e i} =>
      (prev l'.1 l'.2).1.1.F '' cdx25B_annulus) ⟨l, hl⟩), fun _ _ _ _ _ => trivial⟩
  obtain ⟨f, hR, _⟩ := stage3_exists_ordered_compatible_family e
    (R := fun _ _ a b => Disjoint (a.1.1.F '' cdx25B_annulus) (b.1.1.F '' cdx25B_annulus))
    (R3 := fun _ _ _ _ _ _ => True) hSeed hStep
  have hPw : Pairwise (Disjoint on fun i : J => (f i).1.1.F '' cdx25B_annulus) := fun i j hne => by
    rcases lt_or_gt_of_ne (fun h => hne (he_inj h)) with hlt | hgt; exact (hR j i hlt).symm; exact hR i j hgt
  have hLf : LocallyFinite (fun i : J => (f i).1.1.F '' Ann) :=
    hEnv_lf_J.subset fun i => (f i).2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans inter_subset_left
  let Z_other (i : J) : Set M := ⋃ j : {j : J // j ≠ i}, (f j.1).1.1.F '' Ann
  have hZother_cl (i : J) : IsClosed (Z_other i) :=
    (hLf.comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
      (cdx25B_annulus_compact.image_of_continuousOn ((f j.1).1.1.hcd.continuousOn.mono (f j.1).1.1.hSub)).isClosed
  let V_ent (i : J) : Set M := (Z_stat i ∪ Z_other i)ᶜ ∩ W_room i
  refine ⟨fun i => (f i).1.1, fun i => (f i).1.2.1, fun i => (f i).1.2.2.1, fun i => (f i).1.2.2.2.1,
    fun i => (f i).1.2.2.2.2.1, fun i => (f i).1.2.2.2.2.2.1, fun i => (f i).1.2.2.2.2.2.2.1,
    fun i => (f i).1.2.2.2.2.2.2.2.1, fun i => (f i).1.2.2.2.2.2.2.2.2, V_ent, hPw, hLf, fun i => ?_⟩
  rcases (f i).2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hεc0, hεc_le, hKhi_disj, hSubEW, hIn, hOut, hDisj, hCeil, hW3, hAd⟩
  have hSubV : (f i).1.1.F '' Ann ⊆ V_ent i := fun y hy => by
    refine ⟨?_, (hSubEW hy).2⟩; rintro (hSt | hOth)
    · exact Set.disjoint_left.mp hDisj hy hSt
    · rcases mem_iUnion.mp hOth with ⟨⟨j, hjne⟩, hyj⟩; exact Set.disjoint_left.mp (hPw hjne.symm) hy hyj
  have hV_disj_full : Disjoint (V_ent i) (Z_full i) :=
    (disjoint_compl_left.mono_left inter_subset_left).mono_right ((hZfull_sub_Zstat i).trans subset_union_left)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hεc0, hεc_le, hKhi_disj,
    ((hZstat_cl i).union (hZother_cl i)).isOpen_compl.inter (hW_open i),
    hSubV, inter_subset_right,
    fun j hjne => (disjoint_compl_left.mono_left inter_subset_left).mono_right
      ((Set.subset_iUnion (fun l : {l : J // l ≠ i} => (f l.1).1.1.F '' Ann) ⟨j, hjne⟩).trans subset_union_right),
    hV_disj_full, hIn, hOut, hV_disj_full.mono_left hSubV, hCeil, hW3, hAd⟩

end SimultaneousPoleCeil03C3

#print axioms swP1Wire03C3_simultaneous_exitRim_to_pole_tubes

end Poincare4DModern.Core
