/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA6_SimultaneousABBaseRooms4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstA_03C_CorePreservingRouting4D

/-!
# Endgame Concrete Group A Backbone (`SwFinal_InstA`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstA_ConcreteBaseCap4D`)

Wall-assumption-free concrete Group A geometric engine (`≤ 30 KB`, 100% compatible with
`SwFinal_GroupA6`, `SwFinal_98B`, `SwFinal_OutEnv`, `SwFinal_GroupA0B`, and `SwFinal_GroupA0C`!):

- **`swFinalInstA_unified_docks_and_corePreserving_routes`**:
  1-call concrete Group A master pack combining:
  1. `SwFinal_InstA_02.swFinalInstA_crossingBalls_and_coreInj` (`R_src, a` with self-hit separation,
     `hCore_inj_half`, `hCore_inj_in`, `hCore_pw_half`, `hCore_zero_half`),
  2. `SwFinal_GroupA6.swFinalGroupA6_simultaneous_AB_docks_in_baseRooms` (unified A+B regular docks
     `(W_cross, c_tot, Φ_sub, U_entry)` inside pairwise-disjoint locally-finite open rooms
     `W_cross p ⊆ swFinalGroupA6BaseRoom ... Z_user p` with exact `torusThickMap` evaluation `hΦ_eval`,
     `hΦ_mod`, `hΦ_wall`, `hΦ_Awall`, and automatic `1 < ‖snd z‖ → ∉ S1.T l ∧ ∈ swFinalGroupA6UbaseExact`),
  3. `SwFinal_InstA_03B.swFinalInstA_corePreserving_spiralRouting` (`S_partner`-invariant simultaneous
     spiral routing `(r_dock, S_route, Φ_route, δ_loc)` with built-in `hAnn`, non-partner core
     avoidance, and flat normal-disk arrival in `U_entry p`)
  over ANY closed `Z_user` clearing `AllCores` and all Stage-1 tori (`SwFinal_OutEnv.Z_out_env`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ConcreteBaseCapEngine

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

/-- **Master Theorem (`swFinalInstA_unified_docks_and_corePreserving_routes`)**:
1-call concrete Group A master pack combining `SwFinal_InstA_02` + `SwFinal_GroupA6` +
`SwFinal_InstA_03B` over ANY closed `Z_user` clearing `AllCores` and all Stage-1 tori
(`SwFinal_OutEnv.Z_out_env`), 100% wall-assumption-free (ready for `GroupA0B` + `GroupA0C` +
`SwFinal_98B`!). -/
theorem swFinalInstA_unified_docks_and_corePreserving_routes
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_user : Set M} (hZ_cl : IsClosed Z_user)
    (hZ_cores : ∀ i, Disjoint (Set.range (G.C i).disc.core) Z_user)
    (hZ_tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_user) :
    let y := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).1
    let v₀ := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).2
    ∃ (R_src : SwFinalGroupFPosIdx Sel → ℝ)
      (a t_p lam : S2BPuncIdx Sel → ℝ)
      (W_cross : S2BPuncIdx Sel → Set M)
      (c_tot : S2BPuncIdx Sel → ℝ) (Φ_sub : S2BPuncIdx Sel → Euc4 → M) (U_entry : S2BPuncIdx Sel → Set M)
      (r_dock : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
      (S_route : S2BPuncIdx Sel → Set M) (Φ_route : S2BPuncIdx Sel → SmoothDiffeo4D M)
      (δ_loc : S2BPuncIdx Sel → ℝ),
      -- 1. Crossing balls & 2D-core injectivity / separation (`SwFinal_InstA_02`)
      (∀ x, 0 < R_src x ∧ R_src x < G.r_col x.1 ∧ R_src x < 1) ∧
      (∀ p, 0 < a p) ∧
      (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1 = p.1 →
        2 * a p < ‖p.2.1.1 - (Sel.partner p.1 p.2).2.1‖) ∧
      (∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)),
        ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ < R_src x) ∧
      (∀ x : SwFinalGroupFPosIdx Sel, Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
        Disjoint
          (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩))
          (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a ⟨x.1, swFinalGroupF_puncEquiv Sel x j⟩))) ∧
      (∀ x : SwFinalGroupFPosIdx Sel, Set.InjOn (G.C x.1).disc.core
        {u : ClosedD2 | ∀ i : Fin (swFinalGroupF_n Sel x),
          a ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ / 2 ≤ ‖u.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖}) ∧
      (∀ (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)), Set.InjOn (G.C x.1).disc.core
        {u : ClosedD2 | ‖u.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤
          a ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩}) ∧
      Pairwise (Disjoint on fun x : SwFinalGroupFPosIdx Sel =>
        (G.C x.1).disc.core '' {u : ClosedD2 | ∀ i : Fin (swFinalGroupF_n Sel x),
          a ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ / 2 ≤ ‖u.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖}) ∧
      (∀ x : SwFinalGroupFPosIdx Sel, Disjoint
        ((G.C x.1).disc.core '' {u : ClosedD2 | ∀ i : Fin (swFinalGroupF_n Sel x),
          a ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ / 2 ≤ ‖u.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖})
        (swFinalZeroCores G Sel)) ∧
      -- 2. Unified A/B regular docks inside `SwFinal_GroupA6` pairwise-disjoint base rooms
      (∀ p, 0 < lam p ∧ lam p ≤ 1 / 4) ∧
      (∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
          -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4)
        else
          -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)) ∧
      (∀ p, IsOpen (W_cross p)) ∧
      (∀ p, W_cross p ⊆ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_user p) ∧
      Pairwise (Disjoint on W_cross) ∧
      LocallyFinite W_cross ∧
      (∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)) ∧
      (∀ p, Set.InjOn (Φ_sub p) swFinalGroupA4Usub) ∧
      (∀ p, Φ_sub p '' swFinalGroupA4Usub ⊆ W_cross p) ∧
      Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub) ∧
      LocallyFinite (fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub,
        Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔
          ‖euc4SndCLM z‖ ≤ 1) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub,
        ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) →
        Φ_sub p z ∉ v6StepDKbB Qv) ∧
      (∀ p, swFinalGroupA4IsB Sel p = false → Disjoint (Φ_sub p '' swFinalGroupA4Usub) (v6StepDKbB Qv)) ∧
      (∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
        (swFinalGroupA4IsB Sel p = false →
          Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
            (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
              (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0)
              ((1 + c_tot p * (r_v - 1)) • u))) ∧
        (swFinalGroupA4IsB Sel p = true →
          Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
            (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
              (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
              (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
              ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u)))) ∧
      (∀ p, IsOpen (U_entry p) ∧ U_entry p ⊆ Φ_sub p '' swFinalGroupA4Usub) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub, 1 < ‖euc4SndCLM z‖ →
        (∀ l : Qv.Q.S.κ, Φ_sub p z ∉ (S1.T l).stage.toThickened.thickening) ∧
        (Φ_sub p z ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
          Φ_sub p z ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_user
            (swFinalGroupF_owner Sel (true, p)))) ∧
      -- 3. Core-preserving simultaneous spiral routing (`S_partner`-invariant + built-in `hAnn`)
      (∀ i, G.r_col i < r_dock i ∧ r_dock i < 1) ∧
      (∀ p, IsCompact (S_route p)) ∧
      Pairwise (Disjoint on S_route) ∧
      LocallyFinite S_route ∧
      (∀ p, S_route p ⊆ Set.range (G.C (y p)).disc.framing) ∧
      (∀ p, S_route p ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel (true, p))) ∧
      (∀ p, Disjoint (S_route p)
        (s2bZopen Qv S1 ∪ s2bZcore sep (y p) ∪ swFinalTopAll CA_ext CB_ext ∪
          swFinalRoom01_fullDonorUnion R ∪ Z_user)) ∧
      (∀ p (u : ClosedD2), a p / 2 ≤ ‖u.1 - p.2.1.1‖ → ‖u.1 - p.2.1.1‖ ≤ a p →
        (G.C p.1).disc.core u ∉ S_route p) ∧
      (∀ p z, z ≠ y p → z ≠ p.1 → Disjoint (S_route p) (Set.range (G.C z).disc.core)) ∧
      (∀ p (x : M), x ∉ S_route p → Φ_route p x = x) ∧
      (∀ p, MapsTo (Φ_route p) (S_route p) (S_route p)) ∧
      (∀ p (x : M),
        Φ_route p x ∈ ((G.C (y p)).disc.core ''
          {v : ClosedD2 | ∀ q : Sel.P (y p), a ⟨y p, q⟩ / 2 ≤ ‖v.1 - q.1.1‖}) ↔
        x ∈ ((G.C (y p)).disc.core ''
          {v : ClosedD2 | ∀ q : Sel.P (y p), a ⟨y p, q⟩ / 2 ≤ ‖v.1 - q.1.1‖})) ∧
      (∀ p, 0 < δ_loc p) ∧
      (∀ p (w : Euc 2), ‖w‖ ≤ δ_loc p →
        Φ_route p ((G.C (y p)).disc.extMap (euc2ProdToEuc4 ((v₀ p).1, w))) =
          (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r_dock (y p) • rotAngle2D (t_p p) torusBaseE0, w)) ∧
        Φ_route p ((G.C (y p)).disc.extMap (euc2ProdToEuc4 ((v₀ p).1, w))) ∈ U_entry p) := by
  classical
  intro y v₀
  -- Step 1: Separated monotone A+B chords & angles FIRST (independent of `a`!).
  obtain ⟨d, t_max, ε_t, _, Ψ_aff, s_ring, α_ring, t_p, lam,
      hd, ht0, hε0, _, haxis, hinj, hpw, _, _, _, hs_ring, hα_ring, hlam, htp, hsep_full⟩ :=
    sub24Seal10_simultaneous_monotone_dockAngles hFull G Sel (fun _ => 1) (fun _ => 1)
      (fun _ => zero_lt_one) (fun _ => zero_lt_one)
  let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
  let Φ_tube : S2BPuncIdx Sel → Euc4 → M := fun p => (G.C (y p)).disc.extMap ∘ (Ψ_aff p).toEquiv
  let U_tube : S2BPuncIdx Sel → Set Euc4 := fun p => Metric.thickening (ε_t p) K_seg
  have hChMissP (p : S2BPuncIdx Sel) (q : Sel.P (y p)) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (s_ring p)) :
      q.1.1 ≠ (v₀ p).1 + (s * t_max p) • d (y p) := by
    intro hEq
    have hch_lt1 : ‖(v₀ p).1 + (s * t_max p) • d (y p)‖ ≤ G.r_col (y p) := by
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · exact ((hs_ring p).2.2.2 s ⟨hs.1, hlt⟩).le
      · exact (hs_ring p).2.2.1.le
    let chP : ClosedD2 := ⟨(v₀ p).1 + (s * t_max p) • d (y p),
      mem_closedBall_zero_iff.mpr (hch_lt1.trans (G.hr_col (y p)).2.le)⟩
    have hq_eq : q.1 = chP := Subtype.ext hEq
    let qp : S2BPuncIdx Sel := ⟨y p, q⟩
    have hInP : (G.C (y p)).disc.core chP ∈ Φ_tube p '' U_tube p := by
      refine ⟨WithLp.toLp 2 ![s, 0, 0, 0],
        Metric.self_subset_thickening (hε0 p) K_seg ⟨⟨hs.1, hs.2.trans (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩, ?_⟩
      dsimp only [Φ_tube, Function.comp_def]; rw [haxis p s]
      exact (G.C (y p)).disc.extMap_eq (chP, ⟨0, mem_closedBall_self zero_le_one⟩)
    by_cases hqp : qp = p
    · have hEqT : Φ_tube p (WithLp.toLp 2 ![s, 0, 0, 0]) = Φ_tube p (WithLp.toLp 2 ![0, 0, 0, 0]) := by
        dsimp only [Φ_tube, Function.comp_def]; rw [haxis p s, haxis p 0, zero_mul, zero_smul, add_zero]
        change (G.C (y p)).disc.extMap (handleToEuc4 (chP, ⟨0, mem_closedBall_self zero_le_one⟩)) =
          (G.C (y p)).disc.extMap (handleToEuc4 (v₀ p, ⟨0, mem_closedBall_self zero_le_one⟩))
        rw [(G.C (y p)).disc.extMap_eq, (G.C (y p)).disc.extMap_eq]
        change (G.C (y p)).disc.core chP = (G.C (y p)).disc.core (v₀ p)
        rw [← hq_eq]
        have h1 : (G.C qp.1).disc.core qp.2.1 = (G.C (y p)).disc.core (v₀ p) := by
          rw [hqp]; exact Sel.partner_hit p.1 p.2
        exact h1
      have h0 := congrArg (fun z : Euc4 => z 0) (hinj p
        (Metric.self_subset_thickening (hε0 p) K_seg ⟨⟨hs.1, hs.2.trans (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩)
        (Metric.self_subset_thickening (hε0 p) K_seg ⟨⟨le_rfl, zero_le_one⟩, rfl, rfl, rfl⟩) hEqT)
      change s = 0 at h0; subst h0
      have hv0_eq : chP = v₀ p := by ext k; simp [chP]
      have hq_v0 : q.1 = v₀ p := hq_eq.trans hv0_eq
      have hmemP : v₀ p ∈ Sel.P (y p) := hq_v0 ▸ q.2
      exact Sel.partner_not_P p.1 p.2 hmemP
    · have hInQ : (G.C (y p)).disc.core chP ∈ Φ_tube qp '' U_tube qp := by
        refine ⟨WithLp.toLp 2 ![0, 0, 0, 0],
          Metric.self_subset_thickening (hε0 qp) K_seg ⟨⟨le_rfl, zero_le_one⟩, rfl, rfl, rfl⟩, ?_⟩
        dsimp only [Φ_tube, Function.comp_def]; rw [haxis qp 0, zero_mul, zero_smul, add_zero]
        change (G.C (y qp)).disc.extMap (handleToEuc4 (v₀ qp, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
        rw [(G.C (y qp)).disc.extMap_eq, ← hq_eq]; exact (Sel.partner_hit qp.1 qp.2).symm
      exact Set.disjoint_left.mp (hpw (Ne.symm hqp)) hInP hInQ
  -- Step 2: Chord-clearance upper bound `a_cap q` → crossing balls `(R_src, a)`.
  have ha_cap_ex : ∀ q : S2BPuncIdx Sel, ∃ c : ℝ, 0 < c ∧
      ∀ (p : S2BPuncIdx Sel) (hp : y p = q.1) (s : ℝ), s ∈ Set.Icc (0 : ℝ) (s_ring p) →
        c < ‖q.2.1.1 - ((v₀ p).1 + (s * t_max p) • d (y p))‖ := by
    intro q
    let F_q : Set (S2BPuncIdx Sel) := {p | y p = q.1}
    have hFq_fin : F_q.Finite := by
      have hSub : (fun p : S2BPuncIdx Sel => Sel.partner p.1 p.2) '' F_q ⊆
          ({q.1} : Set _) ×ˢ {v : ClosedD2 | ∃ x u, Sel.partner x u = (q.1, v)} := by
        rintro _ ⟨p, hp, rfl⟩; exact ⟨hp, p.1, p.2, Prod.ext hp rfl⟩
      exact (((Set.finite_singleton q.1).prod (Sel.partner_set_fin q.1)).subset hSub).of_finite_image
        (swAlphaBody06_partner_injective Sel).injOn
    have hPer (p : S2BPuncIdx Sel) (hp : y p = q.1) : ∃ c_p : ℝ, 0 < c_p ∧
        ∀ s ∈ Set.Icc (0 : ℝ) (s_ring p), c_p < ‖q.2.1.1 - ((v₀ p).1 + (s * t_max p) • d (y p))‖ := by
      let g_p : ℝ → ℝ := fun s => ‖q.2.1.1 - ((v₀ p).1 + (s * t_max p) • d (y p))‖
      have hg_cont : Continuous g_p :=
        (continuous_const.sub (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))).norm
      obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr (hs_ring p).1.le) hg_cont.continuousOn
      have hq_mem : q.2.1 ∈ Sel.P (y p) := hp.symm ▸ q.2.2
      have hpos : 0 < g_p s₀ := norm_pos_iff.mpr (sub_ne_zero.mpr (hChMissP p ⟨q.2.1, hq_mem⟩ s₀ hs₀))
      exact ⟨g_p s₀ / 2, half_pos hpos, fun s hs => lt_of_lt_of_le (half_lt_self hpos) (hmin hs)⟩
    choose c_p hcp0 hcp_lt using hPer
    by_cases hne : F_q.Nonempty
    · let c_min : ℝ := hFq_fin.toFinset.inf' (by simpa [Set.Finite.toFinset_nonempty] using hne)
        (fun p => if hp : y p = q.1 then c_p p hp else 1)
      refine ⟨c_min, (Finset.lt_inf'_iff _).mpr fun p hp => ?_, fun p hp s hs => ?_⟩
      · have hpy : y p = q.1 := by simpa [F_q] using hp
        simp only [hpy, ↓reduceDIte]; exact hcp0 p hpy
      · have hle := Finset.inf'_le (f := fun p => if hp : y p = q.1 then c_p p hp else 1)
          (show p ∈ hFq_fin.toFinset by simpa [F_q] using hp)
        simp only [hp, ↓reduceDIte] at hle
        exact lt_of_le_of_lt hle (hcp_lt p hp s hs)
    · exact ⟨1, zero_lt_one, fun p hp => (hne ⟨p, hp⟩).elim⟩
  choose a_cap ha_cap0 ha_cap_ch using ha_cap_ex
  obtain ⟨R_src, a, hR, ha_bd, ha_R, ha_sep_pos, hSelf, _, hInjHalf, hInjIn, hPwHalf, hZeroHalf⟩ :=
    swFinalInstA_crossingBalls_and_coreInj Sel a_cap ha_cap0
  have ha_in_all (p : S2BPuncIdx Sel) : ‖p.2.1.1‖ + 2 * a p < G.r_col p.1 := by
    let x : SwFinalGroupFPosIdx Sel := ⟨p.1, Finset.Nonempty.ne_empty ⟨p.2.1, p.2.2⟩⟩
    let i := (swFinalGroupF_puncEquiv Sel x).symm p.2
    have hi := ha_R x i
    have hEqP : (⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ : S2BPuncIdx Sel) = p := by
      rcases p with ⟨px, qp⟩; ext <;> simp [x, i]
    rw [hEqP] at hi
    have hEqU : (swFinalGroupF_puncEquiv Sel x i).1 = p.2.1 := by simp [i]
    rw [hEqU] at hi; exact hi.trans (hR x).2.1
  have ha_sep_all (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (q₁ q₂ : Sel.P x) (hne : q₁ ≠ q₂) :
      Disjoint (Metric.ball q₁.1.1 (2 * a ⟨x, q₁⟩)) (Metric.ball q₂.1.1 (2 * a ⟨x, q₂⟩)) := by
    let xp : SwFinalGroupFPosIdx Sel := ⟨x, Finset.Nonempty.ne_empty ⟨q₁.1, q₁.2⟩⟩
    let i₁ := (swFinalGroupF_puncEquiv Sel xp).symm q₁
    let i₂ := (swFinalGroupF_puncEquiv Sel xp).symm q₂
    have hi_ne : i₁ ≠ i₂ := fun h => hne ((swFinalGroupF_puncEquiv Sel xp).symm.injective h)
    have h := ha_sep_pos xp hi_ne
    have h1 : swFinalGroupF_puncEquiv Sel xp i₁ = q₁ := by simp [i₁]
    have h2 : swFinalGroupF_puncEquiv Sel xp i₂ = q₂ := by simp [i₂]
    simpa [h1, h2] using h
  -- Step 3: Unified A/B docks inside `SwFinal_GroupA6` pairwise-disjoint base rooms!
  have hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q → y p = y q → lam p / 4 + lam q / 4 < |t_p p - t_p q| :=
    fun p q hpq hy => (hsep_full p q hpq hy).2.2
  obtain ⟨W_cross, c_tot, Φ_sub, U_entry, hW_open, hW_base, hW_pw, hW_lf,
      hc_tot, hΦ_cd, hΦ_bij, hΦ_inj, hΦ_W, hΦ_pw, hΦ_lf,
      hΦ_mod, hΦ_wall, hΦ_Awall, hΦ_eval, hUent, hUent_mem, hΦ_ext⟩ :=
    swFinalGroupA6_simultaneous_AB_docks_in_baseRooms hFull h04A hZ_cl hZ_tori t_p lam hlam htp hsep
  -- Step 4: Core-preserving simultaneous spiral routing into `U_entry` (`SwFinal_InstA_03B`)!
  obtain ⟨hTop_cl, hTop_disj⟩ := swV3BSub32_04B_topAll_isClosed_and_clear h04A
  obtain ⟨hFullD_cl, _, _, _, _, _, hFullD_cores, _, _⟩ := swFinalE1_donorUnions_closed_and_clear h04A
  let Z_route_extra : Set M := swFinalTopAll CA_ext CB_ext ∪ swFinalRoom01_fullDonorUnion R ∪ Z_user
  have hZroute_cl : IsClosed Z_route_extra := (hTop_cl.union hFullD_cl).union hZ_cl
  have hZroute_cores (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      Disjoint (Set.range (G.C i).disc.core) Z_route_extra :=
    (((hTop_disj.mono_right Set.subset_union_right).symm.mono_left
        (Set.subset_iUnion (fun x => Set.range (G.C x).disc.core) i)).union_right
      (hFullD_cores.symm.mono_left (Set.subset_iUnion (fun x => Set.range (G.C x).disc.core) i))).union_right
      (hZ_cores i)
  have hmono : ∀ p q : S2BPuncIdx Sel, p ≠ q → y p = y q →
      α_ring p ≠ α_ring q ∧ (α_ring p < α_ring q ↔ t_p p < t_p q) ∧ |t_p p - t_p q| < 2 * Real.pi := by
    intro p q hpq hy
    obtain ⟨h1, h2, _⟩ := hsep_full p q hpq hy
    refine ⟨h1, h2, ?_⟩
    have hpi := Real.pi_gt_three
    have hb (b : S2BPuncIdx Sel) : -(5 / 4 : ℝ) ≤ t_p b ∧ t_p b ≤ -(1 / 4 : ℝ) := by
      have ha := htp b; split_ifs at ha <;> exact ⟨by linarith [(hlam b).1], by linarith [(hlam b).1]⟩
    rw [abs_lt]; constructor <;> linarith [(hb p).1, (hb p).2, (hb q).1, (hb q).2]
  obtain ⟨r_dock, S_route, Φ_route, δ_loc, hrd, hS_cpt, hS_pw, hS_lf, hS_fr, hS_disj,
      hS_ann, hS_other, hΦr_fix, hΦr_map, hΦr_pres, hδ0, hΦr_act⟩ :=
    swFinalInstA_corePreserving_spiralRouting hFull G Sel a (fun p => (ha_bd p).1) ha_in_all ha_sep_all
      hd ht0 hε0 haxis hinj hpw hs_ring hα_ring
      (fun p q s hs => lt_of_le_of_lt (ha_bd ⟨y p, q⟩).2 (ha_cap_ch ⟨y p, q⟩ p rfl s hs))
      hmono hZroute_cl hZroute_cores U_entry (fun p => (hUent p).1) hUent_mem
  have hS_N (p : S2BPuncIdx Sel) : S_route p ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel (true, p)) :=
    (hS_fr p).trans ((swFinalRoom01_N_br_props Sel R).2.2.2.2.1 (swFinalGroupF_owner Sel (true, p)) p.2)
  exact ⟨R_src, a, t_p, lam, W_cross, c_tot, Φ_sub, U_entry, r_dock, S_route, Φ_route, δ_loc,
    hR, fun p => (ha_bd p).1, hSelf, ha_R, ha_sep_pos, hInjHalf, hInjIn, hPwHalf, hZeroHalf,
    hlam, htp, hW_open, hW_base, hW_pw, hW_lf, hc_tot, hΦ_cd, hΦ_bij, hΦ_inj, hΦ_W, hΦ_pw, hΦ_lf,
    hΦ_mod, hΦ_wall, hΦ_Awall, hΦ_eval, hUent, hΦ_ext,
    hrd, hS_cpt, hS_pw, hS_lf, hS_fr, hS_N,
    fun p => by
      have h := hS_disj p
      refine Set.disjoint_left.mpr fun z hz hZ => Set.disjoint_left.mp h hz ?_
      rcases hZ with (((h1 | h2) | h3) | h4) | h5
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl (Or.inl h3))
      · exact Or.inr (Or.inl (Or.inr h4))
      · exact Or.inr (Or.inr h5),
    hS_ann, hS_other, hΦr_fix, hΦr_map, hΦr_pres, hδ0, hΦr_act⟩

end ConcreteBaseCapEngine

#print axioms Poincare4DModern.Core.swFinalInstA_unified_docks_and_corePreserving_routes

end Poincare4DModern.Core
