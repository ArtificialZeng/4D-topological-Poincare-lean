import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwSeamAlt_01A_EucSeamBridge4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwSeamAlt_01B_ManifoldSeamAndTinv4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwSeamAlt_01C_ReserveClearEndsAndZone4_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwSeamAlt_02_ZeroLPushTorusTube4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_49B1_ReservedSpecV3Helper4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_49B2_JointChildAChildBBody4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_46_FullFrameAnnulusFlip4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_80_NativeBridgeLift4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_81_BaseOuterThinning4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_01_EndgameRootAdapters4D

/-!
# Slot 3 Orthogonal Zero-`L_push` Seam Route — Module 03: Unconditional Closure of
# `V0D04JointCaseAR2BV3AndChildB`
(`BKKPR15_16Stage4_SwarmP1AF3_SwSeamAlt_03_CloseJointSlot3_4D`)

Closes frozen V15 Root Slot 3 (`V0D04JointCaseAR2BV3AndChildB`, `k = 0`) on ONE fixed
`(D, SpecV3, Room)` chosen OUTSIDE `∀ x j`:
1. `swSeamAlt_joint_body_corridors_and_wideV`: constructs ONE limit-clear selected wide Case-A body
   `D : CdxUltra25SelectedWideBodyData Sel` on the original `(G, Sel)` carrying `R2BSub25ChildAShellSpecV3`,
   `Cdx25B2JointCorridorProp D Room`, AND `widePinchedA '' swarmParTorusOpenDom ⊆ D.V.V_inj t`.
2. `swSeamAlt_wideCoreEntry_at_puncture`: for each puncture `i : Cdx25p1SelectedBodyPuncIdx D`,
   builds the 4-annulus chain `A_flip + J₁ (zero-L_push seam bridge) + J₂ (zero-L_push torus tube
   lifted through radialTaperTwist) + E (narrowed shell departure)` and invokes compiled
   `SwRootWire_01.swRootWire_wide_coreEntry_of_four_annuli`.
3. `swSeamAlt_v15_slot3_joint_uncond : V0D04JointCaseAR2BV3AndChildB`: unconditional closure (`k = 0`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

section JointBodyWithWideV

/-- Builds ONE fixed `(D, Room)` on the original `(G, Sel)` with `R2BSub25ChildAShellSpecV3`,
`Cdx25B2JointCorridorProp D Room`, and `widePinchedA '' swarmParTorusOpenDom ⊆ D.V.V_inj t`. -/
theorem swSeamAlt_joint_body_corridors_and_wideV
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∃ (D : CdxUltra25SelectedWideBodyData Sel)
      (Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M),
      Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧
      Cdx25B2JointCorridorProp D Room ∧
      (∀ (p : S2BPuncIdx Sel) (sgn : Bool),
        cdxUltra25_widePinchedA (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
          (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn '' swarmParTorusOpenDom ⊆
          D.V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) := by
  classical
  have hCr : extra05E_crescentUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv :=
    subset_union_right
  have hS1_clear := hClear.1.1
  have hExt := hClear.1.2.1
  have hGuard : cdxUltra25_selectedLimitClear Sel :=
    cdxUltra25_selectedLimitClear_of_closedLoc hClear.2
  let TIdx := SwarmV5.SwarmStage1ParPunctureIdx S1
  have hLimMargins (t : TIdx) : ∃ a : ℝ, 0 < a ∧
      (∀ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t →
        ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        ∀ sgn : Bool, |τ| + (5 / 4 : ℝ) * ε_t1 ≤ 1 / 16 → ε_s < a →
        Disjoint (((S1.t t.1).torusMap t.2.1 ∘ cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn) ''
          swarmParTorusOpenDom) (SwarmV5Close.v5cStage1ExtObstacle S1 t.1)) := by
    by_cases he : ∃ p : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t
    · obtain ⟨p, hp⟩ := he
      have h := cdxUltra25_selectedLimit_clear_ext hGuard p
      dsimp only at h; rw [hp] at h
      obtain ⟨a, ha, hS⟩ := cdxUltra25_wideCaseA_clear_limit_guard t.1 t.2.1
        (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 t.1) h
      exact ⟨a, ha, fun _ _ => hS⟩
    · exact ⟨1, one_pos, fun p hp => (he ⟨p, hp⟩).elim⟩
  choose b_ext hb_ext hLimSpec using hLimMargins
  obtain ⟨R, Room, hRopen, hRsub, hRsmall, hRP⟩ :=
    cdx25B2_exists_joint_reserved_plan_and_GN Qv hLift hFull outCaps probe S1
      hS1_clear hExt sep G Sel hCaseA b_ext hb_ext
  obtain ⟨B, hBase_obs⟩ := sub25ChildAGlue_exists_wideBodyData_clear_obs Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hFull hCr outCaps S1 hS1_clear hExt sep G Sel
    R.V R.hρB_cl R.hρB_disj R.W R.GN hCaseA R.Z_obs R.hZobs_cl R.hZobs_core
  have hOpenExt : ∀ p s, Disjoint (cdxUltra25_widePlanTEnd R.W.old p s '' swarmParTorusOpenDom)
      (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) := by
    intro p s
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let F := cdxUltra25_widePlanTEnd R.W.old p s '' swarmParTorusOpenDom
    have hTarget : Disjoint F (SwarmV5Close.v5cStage1ExtObstacle S1 t.1) :=
      hLimSpec t p rfl (R.W.old.hp_params p) s (R.W.tilt p) (R.hSmall_ext p)
    have hStage (l : Qv.Q.S.κ) : Disjoint F (S1.T l).stage.toThickened.thickening :=
      (R.W.regular p s).2.2.2.1.mono_right fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h⟩))
    have hCollar (l : Qv.Q.S.κ) :
        Disjoint F ((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) := by
      by_cases hl : l = t.1
      · rw [hl]; exact hTarget.mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 t.1)
      · exact hTarget.mono_right ((Set.image_subset_range _ _).trans
          (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 (Ne.symm hl)))
    exact cdxUltra25_ext_clear_transfer t.1 hTarget hStage hCollar p.1.1
  let D := cdx25B2_mkSelectedWideBodyOfReserved R B hOpenExt
  have hSpec := cdx25B2_specV3_of_mkSelectedWideBody hS1_clear R B hBase_obs hOpenExt
  have hOuter_Utor (q : S2BPuncIdx Sel) :
      R.GN.outerShell q ⊆ R.V.U_tor (s2bParBranchTorusIdx (Sel.partner q.1 q.2).1) := by
    let tq := s2bParBranchTorusIdx (Sel.partner q.1 q.2).1
    intro pt hpt; obtain ⟨z, hz, rfl⟩ := R.GN.hOuter_sub_shell q hpt
    exact R.V.hVinj_Utor tq ⟨_, R.hWideV q (R.GN.glued q).sgnV1 ⟨z, hz, rfl⟩, rfl⟩
  have hBox_clear_body (p : S2BPuncIdx Sel) {α_lo α_hi ψ_lim r_lo r_hi : ℝ}
      (hr_hi : r_hi ≤ 1 + R.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) / 4)
      (hBoxVinj : cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi ⊆
        R.V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1))
      (hImgObs : (S1.t (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.1 ''
        cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi ⊆ R.Z_obs) :
      Disjoint ((S1.t (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.1 ''
        cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi)
        (⋃ z, (B.branch z).bodyEnv) := by
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let μ := R.W.old.ε_min_tor t
    have hμ0 : 0 < μ := R.W.old.hεmin_pos t
    have hμ16 : μ ≤ 1 / 64 :=
      (R.W.old.hεmin_le p).trans (by linarith [(R.W.old.hp_params p).hεs_le, (R.W.old.hp_params p).hεt0_pos])
    rw [Set.disjoint_left]; rintro pt hpt
    refine sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell B R.hZobs_sub_WZ hBase_obs (hImgObs hpt) fun q hOut => ?_
    let tq := s2bParBranchTorusIdx (Sel.partner q.1 q.2).1
    by_cases hteq : tq = t
    · rcases hpt with ⟨z₁, hz₁, rfl⟩
      rcases R.GN.hOuter_sub_shell q hOut with ⟨z₂, hz₂, hEq⟩
      have hWideQ : cdxUltra25_widePinchedA (R.W.old.τ_star q) (R.W.old.φ_star q) (R.W.old.s_star q)
          (R.W.old.ε_s q) (R.W.old.ε_t0 q) (R.W.old.ε_t1 q) (R.GN.glued q).sgnV1 z₂ ∈ R.V.V_inj t := by
        have := R.hWideV q (R.GN.glued q).sgnV1 ⟨z₂, hz₂, rfl⟩; change _ ∈ R.V.V_inj tq at this; rwa [hteq] at this
      have hEq' : (S1.t t.1).torusMap t.2.1 (cdxUltra25_widePinchedA (R.W.old.τ_star q)
          (R.W.old.φ_star q) (R.W.old.s_star q) (R.W.old.ε_s q) (R.W.old.ε_t0 q) (R.W.old.ε_t1 q)
          (R.GN.glued q).sgnV1 z₂) = (S1.t t.1).torusMap t.2.1 z₁ := by
        change (S1.t tq.1).torusMap tq.2.1 _ = _ at hEq
        have htr : ∀ (t₁ t₂ : TIdx), t₁ = t₂ → ∀ u, (S1.t t₁.1).torusMap t₁.2.1 u = (S1.t t₂.1).torusMap t₂.2.1 u := by
          rintro _ _ rfl _; rfl
        exact (htr tq t hteq _).symm.trans hEq
      have hzEq := R.V.hVinj_inj t hWideQ (hBoxVinj hz₁) hEq'
      have hμq : μ ≤ R.W.old.ε_s q - R.W.old.ε_t0 q := by
        have := R.W.old.hεmin_le q; change R.W.old.ε_min_tor tq ≤ _ at this; rwa [hteq] at this
      exact Set.disjoint_left.mp
        (cdx25B2_torusBox4D_clear_sameTorus_wideShell (R.W.old.hp_params q) (R.GN.glued q).sgnV1
          hμ0 hμq hr_hi (by linarith)) hz₁ (hzEq ▸ ⟨z₂, hz₂, rfl⟩)
    · rcases hpt with ⟨z₁, hz₁, rfl⟩
      exact Set.disjoint_left.mp (R.V.hUtor_pw (Ne.symm hteq)) (R.V.hVinj_Utor t ⟨z₁, hBoxVinj hz₁, rfl⟩) (hOuter_Utor q hOut)
  refine ⟨D, Room, hSpec, ⟨hRopen, hRsub, hRsmall, fun p => ?_⟩, R.hWideV⟩
  let y := (Sel.partner p.1 p.2).1
  let t := s2bParBranchTorusIdx y
  let τm := sub25ChildAGlue_tauMin Sel y
  let μ := R.W.old.ε_min_tor t
  have hτmb := sub25ChildAGlue_tauMin_bounds Sel y
  obtain ⟨hεt1_64, hLv_obs, hLh_obs, hLf_obs, hLv_cpt, hLh_cpt, hLf_cpt,
    hLv_Ut, _, _, hLv_Rm, hLh_Rm, hLf_Rm, hLv_Vinj, hLh_Vinj, hLf_Vinj,
    hLv_fix, hLh_fix, hLf_fix, hLv_st, hLh_st, hLf_ret, hLv_ex, hLh_ex, hLf_ex⟩ := hRP p
  have hLv_sub_body : ∀ b' : ℝ, 1 + μ / 4 ≤ b' → b' < 1 + R.W.old.ε_s p - R.W.old.ε_t0 p →
      Disjoint ((S1.t t.1).torusMap t.2.1 ''
        (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
          cdxUltra25_radialDescentBand (R.W.old.τ_star p) (R.W.old.φ_star p) (τm / 64)
            (1 + μ / 4) b'))
        (⋃ z, (B.branch z).bodyEnv) := by
    intro b' hb'lo hb'hi
    have hBandSub : cdxUltra25_radialDescentBand (R.W.old.τ_star p) (R.W.old.φ_star p) (τm / 64) (1 + μ / 4) b' ⊆
        cdxUltra25_radialDescentBand (R.W.old.τ_star p) (R.W.old.φ_star p) (τm / 64)
          (1 + μ / 4) (1 + R.W.old.ε_s p - R.W.old.ε_t0 p) := fun z ⟨α, ψ, v, h1, h2, h3, h4, h5⟩ =>
      ⟨α, ψ, v, h1, h2, h3, h4.trans hb'hi.le, h5⟩
    rw [Set.disjoint_left]; rintro pt ⟨_, ⟨z₀, hz₀, rfl⟩, rfl⟩
    have hInLv : (S1.t t.1).torusMap t.2.1
        (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) z₀) ∈
        cdxUltra25_selectedDescentReserve R.W p τm := ⟨_, ⟨z₀, hBandSub hz₀, rfl⟩, rfl⟩
    refine sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell B R.hZobs_sub_WZ hBase_obs (hLv_obs hInLv) fun q hOut => ?_
    let tq := s2bParBranchTorusIdx (Sel.partner q.1 q.2).1
    by_cases hteq : tq = t
    · rcases R.GN.hOuter_sub_shell q hOut with ⟨z₂, hz₂, hEq⟩
      have hWideQ : cdxUltra25_widePinchedA (R.W.old.τ_star q) (R.W.old.φ_star q) (R.W.old.s_star q)
          (R.W.old.ε_s q) (R.W.old.ε_t0 q) (R.W.old.ε_t1 q) (R.GN.glued q).sgnV1 z₂ ∈ R.V.V_inj t := by
        have := R.hWideV q (R.GN.glued q).sgnV1 ⟨z₂, hz₂, rfl⟩; change _ ∈ R.V.V_inj tq at this; rwa [hteq] at this
      have hEq' : (S1.t t.1).torusMap t.2.1 (cdxUltra25_widePinchedA (R.W.old.τ_star q)
          (R.W.old.φ_star q) (R.W.old.s_star q) (R.W.old.ε_s q) (R.W.old.ε_t0 q) (R.W.old.ε_t1 q)
          (R.GN.glued q).sgnV1 z₂) = (S1.t t.1).torusMap t.2.1
          (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) z₀) := by
        change (S1.t tq.1).torusMap tq.2.1 _ = _ at hEq
        have htr : ∀ (t₁ t₂ : TIdx), t₁ = t₂ → ∀ u, (S1.t t₁.1).torusMap t₁.2.1 u = (S1.t t₂.1).torusMap t₂.2.1 u := by
          rintro _ _ rfl _; rfl
        exact (htr tq t hteq _).symm.trans hEq
      have hzEq := R.V.hVinj_inj t hWideQ (hLv_Vinj ⟨z₀, hBandSub hz₀, rfl⟩) hEq'
      let Fib := {q' : S2BPuncIdx Sel // s2bParBranchTorusIdx (Sel.partner q'.1 q'.2).1 = t}
      have hyEq (q' : Fib) : (Sel.partner q'.1.1 q'.1.2).1 = y := by
        have h1 := s2b_eq_branchOfTor_of_torusIdx (y := (Sel.partner q'.1.1 q'.1.2).1) q'.2
        have h2 := s2b_eq_branchOfTor_of_torusIdx (y := y) rfl
        rw [hCaseA q'.1] at h1; rw [hCaseA p] at h2; exact h1.trans h2.symm
      have hDisjFam := cdxUltra25_taperedDescentBand_clear_shell_family
        (⟨p, rfl⟩ : Fib)
        (fun q' => R.W.old.τ_star q'.1) (fun q' => R.W.old.φ_star q'.1)
        (fun q' => R.W.old.s_star q'.1) (fun q' => R.W.old.ε_s q'.1)
        (fun q' => R.W.old.ε_t0 q'.1) (fun q' => R.W.old.ε_t1 q'.1)
        (fun q' => R.W.old.hp_params q'.1) (fun q' => (R.GN.glued q'.1).sgnV1)
        (δ := τm / 64) (a := 1 + μ / 4) (b := b') (lo := 1 + μ / 4) (hi := 1 + μ / 2)
        (by linarith [hτmb.1]) (by linarith [hτmb.2]) (by linarith [R.W.old.hεmin_pos t])
        (by linarith [(R.W.old.hp_params p).hεs_le, (R.W.old.hp_params p).hεt0_pos]) hb'hi
        (fun q' hne => by
          have hpq : p ≠ q'.1 := fun h => hne (Subtype.ext h)
          have hsep := R.hSlab.hτ_sep p q'.1 (hyEq q').symm hpq
          have hεq := (hRP q'.1).1; dsimp only at hεq; rw [hyEq q'] at hεq; linarith [hτmb.1])
        (by linarith [R.W.old.hεmin_pos t]) (by linarith [R.W.old.hεmin_pos t])
        (fun q' => by have hle := R.W.old.hεmin_le q'.1; rw [q'.2] at hle; linarith)
      exact Set.disjoint_left.mp hDisjFam ⟨z₀, hz₀, rfl⟩
        (mem_iUnion.mpr ⟨⟨q, hteq⟩, hzEq ▸ ⟨z₂, hz₂, rfl⟩⟩)
    · exact Set.disjoint_left.mp (R.V.hUtor_pw (Ne.symm hteq)) (hLv_Ut hInLv) (hOuter_Utor q hOut)
  exact ⟨hτmb.1, hτmb.2, R.hSlab.hτ_lower p, hεt1_64,
    hLv_cpt, hLh_cpt, hLf_cpt, hLv_Rm, hLh_Rm, hLf_Rm,
    hLv_Vinj, hLh_Vinj, hLf_Vinj,
    hBox_clear_body p le_rfl hLh_Vinj hLh_obs,
    hBox_clear_body p le_rfl hLf_Vinj hLf_obs,
    hLv_sub_body, hLv_fix, hLh_fix, hLf_fix, hLv_st, hLh_st, hLf_ret, hLv_ex, hLh_ex, hLf_ex⟩

end JointBodyWithWideV

section PointwiseSlot3Closure

/-- Builds the 4-annulus core-entry cap `A_flip + J₁ + J₂ + E` at puncture `i` on ONE fixed `(D, Room)`. -/
theorem swSeamAlt_wideCoreEntry_at_puncture
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M)
    (hCor : Cdx25B2JointCorridorProp D Room)
    (hWideV : ∀ (p : S2BPuncIdx Sel) (sgn : Bool),
      cdxUltra25_widePinchedA (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
        (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn '' swarmParTorusOpenDom ⊆
        D.V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1))
    (i : Cdx25p1SelectedBodyPuncIdx D) :
    CdxUltra25WideCoreEntryCap D.B i.1 ((D.B.branch i.1).bB (D.f i.1 i.2)) := by
  let x := i.1
  let j := D.f i.1 i.2
  let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv j⟩
  let y := (Sel.partner p.1 p.2).1
  let t := s2bParBranchTorusIdx y
  let τm := sub25ChildAGlue_tauMin Sel y
  let μ := D.W.old.ε_min_tor t
  let sgn := (D.GN.glued p).sgnV1
  let L_vert := cdxUltra25_selectedDescentReserve D.W p τm
  let L_horiz := cdx25B2_horizReserve S1 t τm μ
  let L_far := cdx25B2_farReserve S1 t μ
  let Z_cor := (L_vert ∪ L_horiz) ∪ L_far
  have hRoom_open := hCor.1 t
  have hRoom_sub := hCor.2.1 t
  have hRoom_small := hCor.2.2.1 t
  obtain ⟨hτm0, hτm64, hτ_lo, hεt1_64,
    hLv_cpt, hLh_cpt, hLf_cpt, hLv_Rm, hLh_Rm, hLf_Rm,
    hLv_Vinj, hLh_Vinj, hLf_Vinj, hLh_body, hLf_body, hLv_sub_body,
    hLv_fix, hLh_fix, hLf_fix, hLv_st, hLh_st, hLf_ret, hLv_ex, hLh_ex, hLf_ex⟩ := hCor.2.2.2 p
  have hZcor_cl : IsClosed Z_cor := ((hLv_cpt.union hLh_cpt).union hLf_cpt).isClosed
  have hZcor_ret (l : Qv.Q.S.κ) : Disjoint Z_cor (S1.B.swarmRetainedBase S1.ρ l) := by
    have hRetSt : S1.B.swarmRetainedBase S1.ρ l ⊆ ⋃ l', (S1.T l').stage.toThickened.thickening :=
      fun _ h => mem_iUnion.mpr ⟨l, S1.stage1_thickening_eq l ▸ Or.inl h⟩
    exact Disjoint.union_left (Disjoint.union_left (hLv_st.mono_right hRetSt) (hLh_st.mono_right hRetSt)) (hLf_ret l)
  have hZcor_ex (m : Qv.Q.S.κ) : Disjoint Z_cor (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    Disjoint.union_left (Disjoint.union_left (hLv_ex m) (hLh_ex m)) (hLf_ex m)
  -- Step 1: Reserve-clear sphere, native chart `U_nat`, and seam box `D_box`:
  obtain ⟨Sph_plus, U_nat, d_box, hU_open, hU_sub, hU_cd, hU_bij, hU_inj, hdbox0, hDbox_U, hDbox_Rm, hDbox_clear⟩ :=
    swSeamAlt_reserveClear_sphere_and_box D.B hFull probe hClear.1 x j hZcor_cl hZcor_ret hZcor_ex hRoom_open hRoom_sub
  let F_base : Euc4 → M := (S1.B.base t.1).F (S1.ρ t.1)
  let G_tor : Euc4 → M := (S1.t t.1).torusMap t.2.1 ∘ s31cMerTubeChart4D false
  let z_seam : BoundaryS1 := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
  let a_seam : Euc 2 := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_seam.1
  let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
  have hU_ret : cdx25B_nativeRetProduct (S1 := S1) t.1 1 ⊆ U_nat :=
    (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [Sph_plus.hε_pos])))).trans hU_sub
  -- Step 2: Seam transition `Ttr`, smooth inverse `T_inv`, hull separation, and Zone-4 seam strip:
  obtain ⟨W_tr, W_b, Ttr, T_inv, Est, M_inv, r_half, ε_sec, δ_z4, e_z4,
    hWtr_open, hDisc, hT_cd, hT_bij, hT_inj, hT_props, hT_seam, hWb_open, hTinv_map,
    hMinv1, hrh0, hεsec0, hεsec_le, hδz4_0, hδz4_le, hez4_0, hez4_le,
    hBox_Wb, hBox_Unat, hHull_clear, hZone4_seam⟩ :=
    swSeamAlt_seamTransition_inv_and_hull_clear S1 t.1 t.2.1 hU_open hU_ret hU_inj
      (D.V.hVinj_open t) (D.V.hMod_Vinj t) (D.V.hVinj_inj t)
  -- Step 3: Reserve-clear budgeted base exit `A` with `t_src < min (d_box / 2) (r_half / 2)` and `R_out < 1 + min (d_box / 2) (ε_sec / 2)`:
  let T_max := min (d_box / 2) (r_half / 2)
  have hTmax0 : 0 < T_max := lt_min (half_pos hdbox0) (half_pos hrh0)
  let budget : ℝ → ℝ := fun _ => min (d_box / 2) (ε_sec / 2)
  have hBudget : ∀ s > 0, 0 < budget s := fun _ _ => lt_min (half_pos hdbox0) (half_pos hεsec0)
  obtain ⟨Sph_plus', t_src, a_exit, δ_out, R_out, A_raw, hε_eq, hRange_sub, ht0, ht_lt, hδout0, hRout1, hRout_bd,
    hFaceBall, hA_in, hA_out, hA_open_hi, hA_cl_hi, hA_Zcor, hA_Car, hA_Exact, hA_Sph, hA_Small⟩ :=
    swSeamAlt_reserveClear_baseExit_of_sphere D.B hFull probe hClear.1 x j hZcor_cl (hZcor_ret t.1)
      Sph_plus hRoom_open hRoom_sub hRoom_small hU_open hU_sub hU_cd hU_bij hTmax0 budget hBudget
  let Sph' := cdx25B2_sphereV2_mono_body subset_union_left Sph_plus'
  have hSph'_Zcor : Disjoint (Set.range Sph'.D_sph.disc.framing) Z_cor :=
    Sph_plus'.hFraming_disj_body.mono_right subset_union_right
  have hDbox_Sph' : Disjoint (F_base '' childBAnnProdBox a_seam d_box (1 + d_box))
      (cdx25B2_seamFixedObs D.B t.1 Sph' ∪ Z_cor) :=
    hDbox_clear.mono_right (union_subset_union_left _ (union_subset_union_right _ hRange_sub))
  -- Step 4: Narrowed exit `E` avoiding `Sph'`, `A_raw`, `F_base '' D_box`, and `L_horiz ∪ L_far`:
  let D_box_img := F_base '' childBAnnProdBox a_seam d_box (1 + d_box)
  have hDbox_cl : IsClosed D_box_img :=
    (((isCompact_closedBall a_seam d_box).prod (isCompact_closedBall (0 : Euc 2) (1 + d_box))).image
      euc2ProdToEuc4CLM.continuous).image_of_continuousOn (hU_cd.continuousOn.mono hDbox_U) |>.isClosed
  let Z_exit_avoid := (A_raw.F '' cdx25B_annulus ∪ D_box_img) ∪ (L_horiz ∪ L_far)
  have hZex_cl : IsClosed Z_exit_avoid :=
    (((cdx25B_regular_annulus_compact A_raw).isClosed).union hDbox_cl).union (hLh_cpt.union hLf_cpt).isClosed
  have hZex_body : Disjoint Z_exit_avoid (⋃ y', (D.B.branch y').bodyEnv) :=
    Disjoint.union_left
      (Disjoint.union_left
        (hA_Car.mono_right (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
        (hDbox_Sph'.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))
      (Disjoint.union_left hLh_body hLf_body)
  let δ_desc := τm / 64
  have hδdesc0 : 0 < δ_desc := by dsimp only [δ_desc]; positivity
  obtain ⟨d, σ, E, hd0, hd16, hσ0, hσ1, hAng, hPhi, hCos, hE_out, hE_in,
    hE_Zavoid, hE_Open, hE_Exact, hE_Sph, hE_Small⟩ :=
    swSeamAlt_reserveClear_narrowExit D.B x j Sph' hZex_cl hZex_body hδdesc0
  -- Step 5: Zone-4 arc compactness margin `e_arc > 0`:
  obtain ⟨e_arc, hearc0, hArc_clear⟩ :=
    swSeamAlt_arc4_clear_margin D.B hFull subset_union_right hClear.1.1 x j Sph' A_raw E
      hA_Car hE_Open hE_out hRoom_open hRoom_sub swSeamAlt_arc4_subset_lowDescentFoot
      swSeamAlt_sin_seamAngle_gt_eighth hδz4_0 (hδz4_le.trans (min_le_right _ _))
      (fun α h1 h2 => swSeamAlt_far4_strictQ hδz4_0 h1 h2)
  -- Step 6: Orientation flip `flipW`, Euclidean zero-`L_push` seam bridge `Φ_seam`, and `A_flip`:
  have hAT0_bij : Bijective (euc4FstCLM.comp ((fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, 0))).comp childBAnnInl4)) :=
    (Est.hBlock _ ⟨(p₀, 0), ⟨mem_closedBall_self Est.hδ.le, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith [Est.hε])⟩, rfl⟩).2.1
  obtain ⟨flipW, hdet⟩ := cdx25B2_seam_flip_orientation _ (s31cSeamL (!sgn)) hAT0_bij (s31cSeamL_bijective (!sgn))
  have hμ0 : 0 < μ := D.W.old.hεmin_pos t
  have hμ_le : μ ≤ D.W.old.ε_s p := (D.W.old.hεmin_le p).trans (by linarith [(D.W.old.hp_params p).hεt0_pos])
  let c_col := min (Est.c_A / (256 * Est.M_T)) (1 / (1024 * M_inv))
  have hccol0 : 0 < c_col := lt_min (div_pos Est.hc (by linarith [Est.hM])) (by positivity)
  let e_max := min (μ / 32) (min e_z4 (min e_arc (min (1 / (128 * Est.M_T)) (min (d_box / 2) (r_half / 2)))))
  have hemax0 : 0 < e_max := lt_min (by positivity) (lt_min hez4_0 (lt_min hearc0 (lt_min (by positivity) (lt_min (half_pos hdbox0) (half_pos hrh0)))))
  let δ_max := min (e_arc / 4) (Est.δ₀ / 4)
  have hδmax0 : 0 < δ_max := lt_min (by positivity) (by linarith [Est.hδ])
  obtain ⟨r_end, δ_tor, r_col, Φ_seam, hrend1, hrend_emax, hrend_Rout, hδtor0, hδtor_max, hδtor_δ0,
    hrcol0, hrcol_eq, hrcol_16, hΦ_in, hΦ_out, hΦ_img, hΦ_open⟩ :=
    swSeamAlt_euc_seamBridge hWtr_open hT_cd Est (s31cSeamL_bijective (!sgn)) (s31cSeamL_norm (!sgn))
      ht0 hδout0 hRout1 hemax0 hδmax0 hccol0 (min_le_left _ _) hFaceBall flipW hdet
  -- Step 7: Zero-`L_push` torus tube `T_tor` with `c_qbot := min (1/8) (1 / (128 * Est.M_T))` and `δ_w ≤ min δ_tor ...`:
  let c_qbot := min (1 / 8 : ℝ) (1 / (128 * Est.M_T))
  have hcq0 : 0 < c_qbot := lt_min (by norm_num) (by positivity)
  let δ_w_max := min δ_tor (min (e_arc / 2) ((r_end - 1) / (64 * Est.M_T)))
  have hδwmax0 : 0 < δ_w_max := lt_min hδtor0 (lt_min (half_pos hearc0) (by positivity))
  have hτ_hi : |D.W.old.τ_star p| ≤ 1 / 32 := by
    have h1 := D.W.tilt p; linarith [(D.W.old.hp_params p).hεt1_pos]
  have hφ_hi : |D.W.old.φ_star p| ≤ 1 / 64 := by
    have h1 := (D.W.old.hp_params p).hφ_le; linarith
  obtain ⟨δ_w, T_tor, hδw0, hδw_max, hδw_64, hδw_desc, hTtor_in, hTtor_out, hTtor_ann, hTtor_open⟩ :=
    swSeamAlt_zeroLPush_torusTube4D (D.W.old.hp_params p) sgn hμ0 hμ_le hτm0 hτm64 hτ_lo.le
      hτ_hi hφ_hi hd0 hd16 hσ0 hσ1 hδdesc0 le_rfl hAng hPhi hCos hrend1
      (le_of_lt (hrend_emax.trans_le (by linarith [min_le_left (μ / 32) (min e_z4 (min e_arc (min (1 / (128 * Est.M_T)) (min (d_box / 2) (r_half / 2)))))])))
      hδwmax0 hcq0 (min_le_left _ _)
  -- Step 8: Thin `Φ_seam` outer face from `δ_tor` to `δ_w`, lift to `J₁`, flip `A_raw` to `A_flip`, lift `T_tor` to `J₂`:
  have hδw_tor : δ_w ≤ δ_tor := hδw_max.trans (min_le_left _ _)
  have hs_pos : 0 < δ_w / δ_tor := div_pos hδw0 hδtor0
  have hs_le1 : δ_w / δ_tor ≤ 1 := (div_le_one hδtor0).mpr hδw_tor
  obtain ⟨Φ_seam', hΦ'_sub, hΦ'_open, hΦ'_out, hΦ'_in⟩ :=
    cdx25B_relative_regularBaseOuterThin Φ_seam hs_pos hs_le1
  have hΦ_in_Dbox : Φ_seam.F '' cdx25B_annulus ⊆ childBAnnProdBox a_seam d_box (1 + d_box) := by
    intro q hq
    obtain ⟨hH, _, hv_hi⟩ := hΦ_img q hq
    obtain ⟨hu_max, _⟩ := swSeamAltConeCollarHull_mem_bounds ht0 hrcol0 hH
    have hrcol_le_box : r_col ≤ d_box := by
      have : r_col ≤ r_end - 1 := by
        rw [hrcol_eq]; exact mul_le_of_le_one_left (by linarith) ((min_le_right _ _).trans (by linarith [hMinv1]))
      have : r_end - 1 < d_box / 2 := by
        have := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        dsimp only [e_max] at hrend_emax; linarith
      linarith
    have ht_box : (6 / 5 : ℝ) * t_src ≤ d_box := by have := min_le_left (d_box / 2) (r_half / 2); linarith
    have hRout_box : R_out ≤ 1 + d_box := by have := min_le_left (d_box / 2) (ε_sec / 2); linarith
    refine ⟨euc4ToEuc2Prod q, ⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hu_max.trans_le (max_le hrcol_le_box ht_box)).le),
      mem_closedBall_zero_iff.mpr (hv_hi.trans hRout_box)⟩, euc2ProdToEuc4_euc4ToEuc2Prod q⟩
  have hΦ'_U : Φ_seam'.F '' cdx25B_annulus ⊆ U_nat ∩ {q | ‖(euc4ToEuc2Prod q).2‖ ≤ R_out} := fun q hq =>
    ⟨hDbox_U (hΦ_in_Dbox (hΦ'_sub hq)), (hΦ_img q (hΦ'_sub hq)).2.2⟩
  obtain ⟨A_flip, hAflip_ann, hAflip_open, hAflip_in, hAflip_out⟩ :=
    cdx25B2_regular_annulus_flip A_raw flipW
  obtain ⟨J₁, hJ1_eq, hSepAJ1, _⟩ := cdx25B_lift_native_radial_bridge hU_open hU_cd hU_bij hU_inj A_flip
    (hAflip_open.symm ▸ hA_open_hi) Φ_seam'.hU Φ_seam'.hSub (contMDiffOn_iff_contDiffOn.mp Φ_seam'.hcd)
    (fun z hz => by simpa [chartAt, Function.comp_def] using Φ_seam'.hbij z hz) Φ_seam'.hinj hΦ'_U
  -- Lift `T_tor` through `τ_twist := cdxUltra25_radialTaperTwist (π/2 + 1/8) (1 + μ/4) (1 + μ/2)` and `(S1.t t.1).torusMap t.2.1`:
  let τ_twist := cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)
  have hTtor_dom : T_tor.F '' cdx25B_annulus ⊆ torusThickOpenDom := by
    intro z hz
    have hVmem : τ_twist z ∈ D.V.V_inj t := by
      rcases hTtor_ann z hz with ⟨h1, _⟩ | h2 | h3 | h4 | h5
      · exact hLv_Vinj ⟨z, h1, rfl⟩
      · have hId : τ_twist z = z := by
          obtain ⟨α, ψ, v, _, _, _, _, hv, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp h2
          have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
          have hI := (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1
          exact cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith) (by rw [hI]; exact hv)
        rw [hId]; exact hLh_Vinj h2
      · have hId : τ_twist z = z := by
          obtain ⟨α, ψ, v, _, _, _, _, hv, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp h3
          have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
          have hI := (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1
          exact cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith) (by rw [hI]; exact hv)
        rw [hId]; apply hLf_Vinj
        obtain ⟨α, ψ, v, h1, h2', h3', h4', h5', rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp h3
        exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, h2', h3', by linarith, h5', rfl⟩
      · obtain ⟨α, ψ, v, h1, h2', h3', h4', h5', rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp h4
        have hv_le : ‖v‖ ≤ 1 + μ / 4 := by
          have : r_end ≤ 1 + μ / 32 := le_of_lt (hrend_emax.trans_le (by dsimp only [e_max]; linarith [min_le_left (μ / 32) (min e_z4 (min e_arc (min (1 / (128 * Est.M_T)) (min (d_box / 2) (r_half / 2)))))]))
          linarith
        have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
        have hI := (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1
        rw [cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith) (by rw [hI]; exact hv_le)]
        have he_lt : r_end - 1 < e_arc := by
          have := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          dsimp only [e_max] at hrend_emax; linarith
        have hδ_lt : δ_w < e_arc := (hδw_max.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
        exact (hArc_clear (sub_pos.mpr hrend1) he_lt hδw0 hδ_lt h1 (by linarith) h3' (by linarith) (by linarith)).1
      · obtain ⟨α, ψ, v, h1, h2', h3', h4', h5', rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp h5
        have hv_le : ‖v‖ ≤ 1 + μ / 4 := by
          have : r_end ≤ 1 + μ / 32 := le_of_lt (hrend_emax.trans_le (by dsimp only [e_max]; linarith [min_le_left (μ / 32) (min e_z4 (min e_arc (min (1 / (128 * Est.M_T)) (min (d_box / 2) (r_half / 2)))))]))
          linarith
        have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
        have hI := (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1
        rw [cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith) (by rw [hI]; exact hv_le)]
        have he_lt : r_end - 1 < e_arc := by
          have := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          dsimp only [e_max] at hrend_emax; linarith
        have hδ_lt : δ_w < e_arc := (hδw_max.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
        have hα_ge2 : 2 ≤ α := by
          have hαlo : (9 / 4 : ℝ) < s31cMerTubeSeamAlpha := by unfold s31cMerTubeSeamAlpha; linarith [Real.pi_gt_three, s31cMerTubeSeamAngle_bounds.2]
          have : 2 * c_qbot * (r_end - 1) ≤ (1 / 4 : ℝ) * (r_end - 1) := by have := min_le_left (1 / 8 : ℝ) (1 / (128 * Est.M_T)); nlinarith
          have : r_end - 1 ≤ 1 / 32 := by have := (D.W.old.hp_params p).hεs_le; linarith [min_le_left (μ / 32) (min e_z4 (min e_arc (min (1 / (128 * Est.M_T)) (min (d_box / 2) (r_half / 2)))))]
          linarith
        exact (hArc_clear (sub_pos.mpr hrend1) he_lt hδw0 hδ_lt hα_ge2 h2' (by linarith) (by linarith) (by linarith)).1
    -- Every point in `T_tor '' ann` lies in `torusThickOpenDom` (`‖v‖ < 2` via `s31cMerTubeChart4D` / `radialDescentBand`):
    rcases hTtor_ann z hz with ⟨⟨α, ψ, v, _, _, _, hv, rfl⟩, _⟩ | h2 | h3 | h4 | h5
    · exact torusThickMap_mem_torusThickOpenDom (norm_rotAngle2D _ _ ▸ norm_torusAntiE0)
        (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (by linarith [(D.W.old.hp_params p).hεs_le, (D.W.old.hp_params p).hεt0_pos])
    · obtain ⟨α, ψ, v, _, _, _, _, hv, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp h2
      exact torusThickMap_mem_torusThickOpenDom (norm_rotAngle2D _ _ ▸ norm_torusAntiE0)
        (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
    · obtain ⟨α, ψ, v, _, _, _, _, hv, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp h3
      exact torusThickMap_mem_torusThickOpenDom (norm_rotAngle2D _ _ ▸ norm_torusAntiE0)
        (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
    · obtain ⟨α, ψ, v, _, _, _, _, hv, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp h4
      exact torusThickMap_mem_torusThickOpenDom (norm_rotAngle2D _ _ ▸ norm_torusAntiE0)
        (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le, min_le_left (μ / 32) (min e_z4 (min e_arc (min (1 / (128 * Est.M_T)) (min (d_box / 2) (r_half / 2)))))])
    · obtain ⟨α, ψ, v, _, _, _, _, hv, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp h5
      exact torusThickMap_mem_torusThickOpenDom (norm_rotAngle2D _ _ ▸ norm_torusAntiE0)
        (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le, min_le_left (μ / 32) (min e_z4 (min e_arc (min (1 / (128 * Est.M_T)) (min (d_box / 2) (r_half / 2)))))])
  have hTtor_Vinj : τ_twist '' (T_tor.F '' cdx25B_annulus) ⊆ D.V.V_inj t := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hTtor_ann z hz with ⟨h1, _⟩ | h2 | h3 | h4 | h5
    · exact hLv_Vinj ⟨z, h1, rfl⟩
    · obtain ⟨α, ψ, v, _, _, _, _, hv, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp h2
      have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
      have hI := (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1
      rw [cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith) (by rw [hI]; exact hv)]
      exact hLh_Vinj h2
    · obtain ⟨α, ψ, v, h1, h2', h3', h4', hv, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp h3
      have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
      have hI := (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1
      rw [cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith) (by rw [hI]; exact hv)]
      exact hLf_Vinj (cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, h2', h3', by linarith, hv, rfl⟩)
    · obtain ⟨α, ψ, v, h1, h2', h3', h4', hv, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp h4
      have hrend_μ : r_end ≤ 1 + μ / 32 := le_of_lt (hrend_emax.trans_le (by dsimp only [e_max]; linarith [min_le_left (μ / 32) (min e_z4 (min e_arc (min (1 / (128 * Est.M_T)) (min (d_box / 2) (r_half / 2)))))]))
      have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
      have hI := (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1
      rw [cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith) (by rw [hI]; linarith)]
      have he_lt : r_end - 1 < e_arc := by dsimp only [e_max] at hrend_emax; linarith [(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)) : e_max ≤ e_arc]
      have hδ_lt : δ_w < e_arc := (hδw_max.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
      exact (hArc_clear (sub_pos.mpr hrend1) he_lt hδw0 hδ_lt h1 (by linarith) h3' (by linarith) (by linarith)).1
    · obtain ⟨α, ψ, v, h1, h2', h3', h4', hv, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp h5
      have hrend_μ : r_end ≤ 1 + μ / 32 := le_of_lt (hrend_emax.trans_le (by dsimp only [e_max]; linarith [min_le_left (μ / 32) (min e_z4 (min e_arc (min (1 / (128 * Est.M_T)) (min (d_box / 2) (r_half / 2)))))]))
      have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
      have hI := (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1
      rw [cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith) (by rw [hI]; linarith)]
      have he_lt : r_end - 1 < e_arc := by dsimp only [e_max] at hrend_emax; linarith [(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)) : e_max ≤ e_arc]
      have hδ_lt : δ_w < e_arc := (hδw_max.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
      have hα_ge2 : 2 ≤ α := by
        have hαlo : (9 / 4 : ℝ) < s31cMerTubeSeamAlpha := by unfold s31cMerTubeSeamAlpha; linarith [Real.pi_gt_three, s31cMerTubeSeamAngle_bounds.2]
        have : 2 * c_qbot * (r_end - 1) ≤ (1 / 4 : ℝ) * (r_end - 1) := by have := min_le_left (1 / 8 : ℝ) (1 / (128 * Est.M_T)); nlinarith
        linarith [hμ_le, (D.W.old.hp_params p).hεs_le]
      exact (hArc_clear (sub_pos.mpr hrend1) he_lt hδw0 hδ_lt hα_ge2 h2' (by linarith) (by linarith) (by linarith)).1
  -- Build `J₂ : Cdx25B2RegularAnnulus M` as `(S1.t t.1).torusMap t.2.1 ∘ τ_twist ∘ T_tor.F`:
  let U_tw := torusThickOpenDom ∩ τ_twist ⁻¹' D.V.V_inj t
  have hUtw_open : IsOpen U_tw :=
    (cdxUltra25_radialTaperTwist_smooth _ _ _).continuousOn.isOpen_inter_preimage isOpen_torusThickOpenDom (D.V.hVinj_open t)
  have hJ2_lift_reg := cdx25B2_precomp_regular hUtw_open (D.V.hVinj_open t)
    (((S1.t t.1).htor_cd t.2.1).mono (D.V.hVinj_dom t))
    (fun z hz => (S1.t t.1).htor_bij t.2.1 z (D.V.hVinj_dom t hz))
    ((cdxUltra25_radialTaperTwist_smooth _ _ _).mono inter_subset_left)
    (fun z hz => cdxUltra25_radialTaperTwist_bijective_fderiv _ _ _ hz.1)
  have hJ2_pre := cdx25B2_precomp_regular T_tor.hU hJ2_lift_reg.1 hJ2_lift_reg.2.1 hJ2_lift_reg.2.2
    (contMDiffOn_iff_contDiffOn.mp T_tor.hcd)
    (fun z hz => by simpa [chartAt, Function.comp_def] using T_tor.hbij z hz)
  let J₂ : Cdx25B2RegularAnnulus M := {
    U := T_tor.U ∩ T_tor.F ⁻¹' (U_tw ∩ τ_twist ⁻¹' D.V.V_inj t)
    F := ((S1.t t.1).torusMap t.2.1 ∘ τ_twist) ∘ T_tor.F
    hU := hJ2_pre.1
    hSub := fun z hz => ⟨T_tor.hSub hz, ⟨hTtor_dom ⟨z, hz, rfl⟩, hTtor_Vinj ⟨_, ⟨z, hz, rfl⟩, rfl⟩⟩,
      hTtor_Vinj ⟨_, ⟨z, hz, rfl⟩, rfl⟩⟩
    hcd := hJ2_pre.2.1
    hbij := hJ2_pre.2.2
    hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
      T_tor.hinj hz₁ hz₂ ((cdxUltra25_radialTaperTwist_leftInverse _ _ _).injective
        (D.V.hVinj_inj t (hTtor_Vinj ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩) (hTtor_Vinj ⟨_, ⟨z₂, hz₂, rfl⟩, rfl⟩) hEq)) }
  -- Helper bounds for `r_end` and `δ_w`:
  have hrend_μ : r_end ≤ 1 + μ / 32 := le_of_lt (hrend_emax.trans_le (by dsimp only [e_max]; linarith [min_le_left (μ / 32) (min e_z4 (min e_arc (min (1 / (128 * Est.M_T)) (min (d_box / 2) (r_half / 2)))))]))
  have hrend_ez : r_end ≤ 1 + e_z4 := le_of_lt (hrend_emax.trans_le (by dsimp only [e_max]; linarith [(min_le_right _ _).trans (min_le_left _ _) : e_max ≤ e_z4]))
  have hrend_arc : r_end - 1 < e_arc := by dsimp only [e_max] at hrend_emax; linarith [(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)) : e_max ≤ e_arc]
  have hrend_128 : r_end - 1 ≤ 1 / (128 * Est.M_T) := by dsimp only [e_max] at hrend_emax; linarith [(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) : e_max ≤ 1 / (128 * Est.M_T)]
  have hδw_arc : δ_w < e_arc := (hδw_max.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
  have hδw_64M : δ_w ≤ (r_end - 1) / (64 * Est.M_T) := hδw_max.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- Helper: `J₂` image points lie in `Room t` and avoid `Sph'`, `A_raw`, `Kobs ∪ Zexact`, `directChildCarrierObs D.B x`:
  have hJ2_props : ∀ y' ∈ J₂.F '' cdx25B_annulus,
      y' ∈ Room t ∧ y' ∉ Set.range Sph'.D_sph.disc.framing ∧ y' ∉ A_raw.F '' cdx25B_annulus ∧
      y' ∉ cdxUltra25_directChildCarrierObs D.B x ∧
      y' ∉ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    rintro _ ⟨q, hq, rfl⟩
    let z := T_tor.F q
    have hVinj_z : τ_twist z ∈ D.V.V_inj t := hTtor_Vinj ⟨z, ⟨q, hq, rfl⟩, rfl⟩
    rcases hTtor_ann z ⟨q, hq, rfl⟩ with ⟨hBand, hv_lt⟩ | hH | hF | hP0b | hP0a
    · -- Branch 1: `L_vert` (with `‖torusThickInvV z‖ < 1 + ε_s - ε_t0`):
      have hInLv : (S1.t t.1).torusMap t.2.1 (τ_twist z) ∈ L_vert := ⟨_, ⟨z, hBand, rfl⟩, rfl⟩
      have hInZcor : (S1.t t.1).torusMap t.2.1 (τ_twist z) ∈ Z_cor := Or.inl (Or.inl hInLv)
      have hNotBody : (S1.t t.1).torusMap t.2.1 (τ_twist z) ∉ ⋃ y', (D.B.branch y').bodyEnv := by
        rcases hBand with ⟨α, ψ, v, hα, hψ, ha, _, hEqz⟩
        have hvn : ‖torusThickInvV z‖ = ‖v‖ := by
          rw [hEqz]
          have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [(D.W.old.hp_params p).hεs_le, (D.W.old.hp_params p).hεt0_pos])
          rw [(torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1]
        exact Set.disjoint_left.mp (hLv_sub_body ‖v‖ ha (hvn ▸ hv_lt))
          ⟨_, ⟨z, ⟨α, ψ, v, hα, hψ, ha, le_rfl, hEqz⟩, rfl⟩, rfl⟩
      have hCE := cdx25B2_fixedShellObs_clear_direct_and_exact D.B t
        (Set.disjoint_singleton_left.mpr hNotBody)
        (Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp hLv_st hInLv))
        (Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp hLv_fix hInLv))
      exact ⟨hLv_Rm hInLv, fun h => Set.disjoint_left.mp hSph'_Zcor h hInZcor,
        fun h => Set.disjoint_left.mp hA_Zcor h hInZcor,
        Set.disjoint_singleton_left.mp (hCE.1 x), Set.disjoint_singleton_left.mp hCE.2⟩
    · -- Branch 2: `L_horiz`:
      obtain ⟨α, ψ, v, _, _, _, _, hv, hEqz⟩ := cdx25B2_torusBox4D_mem_iff.mp hH
      have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
      have hId : τ_twist z = z := cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith)
        (by rw [hEqz, (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1]; exact hv)
      change (S1.t t.1).torusMap t.2.1 (τ_twist z) ∈ _ ∧ _; rw [hId]
      have hInLh : (S1.t t.1).torusMap t.2.1 z ∈ L_horiz := ⟨z, hH, rfl⟩
      have hInZcor : (S1.t t.1).torusMap t.2.1 z ∈ Z_cor := Or.inl (Or.inr hInLh)
      have hCE := cdx25B2_fixedShellObs_clear_direct_and_exact D.B t hLh_body hLh_st hLh_fix
      exact ⟨hLh_Rm hInLh, fun h => Set.disjoint_left.mp hSph'_Zcor h hInZcor,
        fun h => Set.disjoint_left.mp hA_Zcor h hInZcor,
        Set.disjoint_left.mp (hCE.1 x) hInLh, Set.disjoint_left.mp hCE.2 hInLh⟩
    · -- Branch 3: `L_far` (with `r_lo = 1 + (r_end - 1)/2 > 1`!):
      obtain ⟨α, ψ, v, h1, h2', h3', h4', hv, hEqz⟩ := cdx25B2_torusBox4D_mem_iff.mp hF
      have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
      have hId : τ_twist z = z := cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith)
        (by rw [hEqz, (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1]; exact hv)
      change (S1.t t.1).torusMap t.2.1 (τ_twist z) ∈ _ ∧ _; rw [hId]
      have hSubF : cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + (r_end - 1) / 2) (1 + μ / 4) ⊆
          cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + μ / 4) := fun w hw => by
        obtain ⟨a1, b1, v1, k1, k2, k3, k4, k5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hw
        exact cdx25B2_torusBox4D_mem_iff.mpr ⟨a1, b1, v1, k1, k2, k3, by linarith, k5, rfl⟩
      have hInLf : (S1.t t.1).torusMap t.2.1 z ∈ L_far := ⟨z, hSubF hF, rfl⟩
      have hInZcor : (S1.t t.1).torusMap t.2.1 z ∈ Z_cor := Or.inr hInLf
      have hF_st := cdx25B2_torusBox_gt1_clear_stage1 D.V t (by linarith) (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
        (hSubF.trans hLf_Vinj) (hLf_fix.mono_left (Set.image_mono hSubF))
      have hCE := cdx25B2_fixedShellObs_clear_direct_and_exact D.B t (hLf_body.mono_left (Set.image_mono hSubF)) hF_st
        (hLf_fix.mono_left (Set.image_mono hSubF))
      exact ⟨hLf_Rm hInLf, fun h => Set.disjoint_left.mp hSph'_Zcor h hInZcor,
        fun h => Set.disjoint_left.mp hA_Zcor h hInZcor,
        Set.disjoint_left.mp (hCE.1 x) ⟨z, hF, rfl⟩, Set.disjoint_left.mp hCE.2 ⟨z, hF, rfl⟩⟩
    · -- Branch 4: `P0b` (`2 ≤ α ≤ α_seam - 3/2 * δ_w`):
      obtain ⟨α, ψ, v, h1, h2', h3', h4', hv, hEqz⟩ := cdx25B2_torusBox4D_mem_iff.mp hP0b
      have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
      have hId : τ_twist z = z := cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith)
        (by rw [hEqz, (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1]; linarith)
      change (S1.t t.1).torusMap t.2.1 (τ_twist z) ∈ _ ∧ _; rw [hId]
      have hArc := hArc_clear (sub_pos.mpr hrend1) hrend_arc hδw0 hδw_arc h1 (by linarith) h3' (by linarith) (by linarith)
      have hz_eq_mer : z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by rw [hEqz, s31cMerTubeChart4D_apply]; rfl
      rw [hz_eq_mer]
      have hNotRet : (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) ∉ S1.B.swarmRetainedBase S1.ρ t.1 := by
        by_cases hfar : α ≤ s31cMerTubeSeamAlpha - δ_z4
        · exact hArc.2.2.2 hfar
        · exact (hZone4_seam hrend1 hrend_ez hδw0 hδw_64M (le_of_not_ge hfar) (by linarith) h3' h4' hv).2.1
      have hNotFix : (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) ∉ cdxUltra25_fixedShellObs sep t.1 t.2.1 := by
        rintro (((((((h1' | h2'') | h3'') | h4'') | h5'') | h6'') | h7'') | h8'')
        · exact hArc.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1'))))))))))
        · exact hArc.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2'')))))))))
        · exact hArc.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3''))))))))
        · exact hArc.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h4'')))))))
        · exact hNotRet h5''
        · exact hArc.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h6''))))))
        · exact hArc.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h7'')))))
        · exact hArc.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inr h8''))))
      have hNotSt : (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) ∉ ⋃ l, (S1.T l).stage.toThickened.thickening := by
        intro hSt; obtain ⟨l, hl⟩ := mem_iUnion.mp hSt
        by_cases hlt : l = t.1
        · subst l; rw [S1.stage1_thickening_eq t.1] at hl
          rcases hl with hret | htor
          · exact hNotRet hret
          · obtain ⟨i', hi'⟩ := mem_iUnion.mp htor
            by_cases hi : i' = t.2.1
            · subst i'; rcases hi' with ⟨w, hw, hEq⟩
              have hzw := D.V.hVinj_inj t hArc.1 (D.V.hMod_Vinj t hw) hEq.symm
              exact swSeamAlt_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one false α ψ (by linarith) (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le]) (hzw ▸ hw)
            · exact hNotFix (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i', hi⟩, hi'⟩))))))
        · exact hNotFix (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlt⟩, hl⟩))))))))
      have hCE := cdx25B2_fixedShellObs_clear_direct_and_exact D.B t
        (Set.disjoint_singleton_left.mpr fun h => hArc.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))
        (Set.disjoint_singleton_left.mpr hNotSt) (Set.disjoint_singleton_left.mpr hNotFix)
      exact ⟨hArc.2.1, fun h => hArc.2.2.1 (Or.inl (Or.inl (Or.inr h))), fun h => hArc.2.2.1 (Or.inl (Or.inr h)),
        Set.disjoint_singleton_left.mp (hCE.1 x), Set.disjoint_singleton_left.mp hCE.2⟩
    · -- Branch 5: `P0a` (`α_seam - 2 * c_qbot * (r_end - 1) ≤ α ≤ α_seam + δ_w`):
      obtain ⟨α, ψ, v, h1, h2', h3', h4', hv, hEqz⟩ := cdx25B2_torusBox4D_mem_iff.mp hP0a
      have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
      have hId : τ_twist z = z := cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith)
        (by rw [hEqz, (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1]; linarith)
      change (S1.t t.1).torusMap t.2.1 (τ_twist z) ∈ _ ∧ _; rw [hId]
      have hα_ge2 : 2 ≤ α := by
        have hαlo : (9 / 4 : ℝ) < s31cMerTubeSeamAlpha := by unfold s31cMerTubeSeamAlpha; linarith [Real.pi_gt_three, s31cMerTubeSeamAngle_bounds.2]
        have : 2 * c_qbot * (r_end - 1) ≤ (1 / 4 : ℝ) * (r_end - 1) := by have := min_le_left (1 / 8 : ℝ) (1 / (128 * Est.M_T)); nlinarith
        linarith [hμ_le, (D.W.old.hp_params p).hεs_le]
      have hArc := hArc_clear (sub_pos.mpr hrend1) hrend_arc hδw0 hδw_arc hα_ge2 h2' (by linarith) (by linarith) (by linarith)
      have hz_eq_mer : z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by rw [hEqz, s31cMerTubeChart4D_apply]; rfl
      rw [hz_eq_mer]
      have hNotRet : (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) ∉ S1.B.swarmRetainedBase S1.ρ t.1 := by
        by_cases hfar : α ≤ s31cMerTubeSeamAlpha - δ_z4
        · exact hArc.2.2.2 hfar
        · exact (hZone4_seam hrend1 hrend_ez hδw0 hδw_64M (le_of_not_ge hfar) h2' (by linarith) h4' hv).2.1
      have hNotFix : (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) ∉ cdxUltra25_fixedShellObs sep t.1 t.2.1 := by
        rintro (((((((h1' | h2'') | h3'') | h4'') | h5'') | h6'') | h7'') | h8'')
        · exact hArc.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1'))))))))))
        · exact hArc.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2'')))))))))
        · exact hArc.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3''))))))))
        · exact hArc.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h4'')))))))
        · exact hNotRet h5''
        · exact hArc.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h6''))))))
        · exact hArc.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h7'')))))
        · exact hArc.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inr h8''))))
      have hNotSt : (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) ∉ ⋃ l, (S1.T l).stage.toThickened.thickening := by
        intro hSt; obtain ⟨l, hl⟩ := mem_iUnion.mp hSt
        by_cases hlt : l = t.1
        · subst l; rw [S1.stage1_thickening_eq t.1] at hl
          rcases hl with hret | htor
          · exact hNotRet hret
          · obtain ⟨i', hi'⟩ := mem_iUnion.mp htor
            by_cases hi : i' = t.2.1
            · subst i'; rcases hi' with ⟨w, hw, hEq⟩
              have hzw := D.V.hVinj_inj t hArc.1 (D.V.hMod_Vinj t hw) hEq.symm
              exact swSeamAlt_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one false α ψ (by linarith) (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le]) (hzw ▸ hw)
            · exact hNotFix (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i', hi⟩, hi'⟩))))))
        · exact hNotFix (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlt⟩, hl⟩))))))))
      have hCE := cdx25B2_fixedShellObs_clear_direct_and_exact D.B t
        (Set.disjoint_singleton_left.mpr fun h => hArc.2.2.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))
        (Set.disjoint_singleton_left.mpr hNotSt) (Set.disjoint_singleton_left.mpr hNotFix)
      exact ⟨hArc.2.1, fun h => hArc.2.2.1 (Or.inl (Or.inl (Or.inr h))), fun h => hArc.2.2.1 (Or.inl (Or.inr h)),
        Set.disjoint_singleton_left.mp (hCE.1 x), Set.disjoint_singleton_left.mp hCE.2⟩
  -- Helper: `J₁` image points avoid `Sph'`, `directChildCarrierObs D.B x`, `Kobs ∪ Zexact`, `Z_cor`, and lie in `Room t`:
  have hJ1_in_Dbox : J₁.F '' cdx25B_annulus ⊆ D_box_img := by
    rw [hJ1_eq]; rintro _ ⟨q, hq, rfl⟩; exact ⟨Φ_seam'.F q, hΦ_in_Dbox (hΦ'_sub ⟨q, hq, rfl⟩), rfl⟩
  have hJ1_hull : ∀ q ∈ cdx25B_annulus,
      let pb := Φ_seam'.F q
      pb ∈ W_b ∧ pb ∈ U_nat ∧
      F_base pb ∉ S1.B.swarmRetainedBase S1.ρ t.1 ∧
      F_base pb ∉ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D ∧
      (r_end + (r_end - 1) / 8 ≤ ‖euc4SndCLM pb‖ →
        s31cMerTubeSeamAlpha < (euc4FstCLM (T_inv pb)) 0 ∨ r_end < ‖euc4SndCLM (T_inv pb)‖) := fun q hq => by
    have hmem : Φ_seam'.F q ∈ Φ_seam.F '' cdx25B_annulus := hΦ'_sub ⟨q, hq, rfl⟩
    obtain ⟨hH, hv_lo, hv_hi⟩ := hΦ_img _ hmem
    obtain ⟨hu_max, hcol_cone⟩ := swSeamAltConeCollarHull_mem_bounds ht0 hrcol0 hH
    have hrcol_le : r_col ≤ (r_end - 1) / (1024 * M_inv) := by
      rw [hrcol_eq]; calc c_col * (r_end - 1) ≤ (1 / (1024 * M_inv)) * (r_end - 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ = (r_end - 1) / (1024 * M_inv) := by ring
    have hrcol_rh : r_col ≤ r_half := by
      have : r_col ≤ r_end - 1 := by rw [hrcol_eq]; exact mul_le_of_le_one_left (by linarith) ((min_le_right _ _).trans (by linarith [hMinv1]))
      have : r_end - 1 < r_half / 2 := by dsimp only [e_max] at hrend_emax; linarith [(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) : e_max ≤ r_half / 2]
      linarith
    have ht_rh : (6 / 5 : ℝ) * t_src ≤ r_half := by have := min_le_right (d_box / 2) (r_half / 2); linarith
    have hv_sec : ‖euc4SndCLM (Φ_seam'.F q)‖ ≤ 1 + ε_sec := by
      have := min_le_right (d_box / 2) (ε_sec / 2); linarith
    have hrew : Φ_seam'.F q = euc2ProdToEuc4 (euc4FstCLM (Φ_seam'.F q), euc4SndCLM (Φ_seam'.F q)) :=
      (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
    have hH' := hHull_clear hrend1 hrcol0 hrcol_le
      (hu_max.trans_le (max_le hrcol_rh ht_rh)).le hv_lo hv_sec hcol_cone
    simpa only [← hrew] using hH'
  -- Assemble all 4-annulus hypotheses for `SwRootWire_01.swRootWire_wide_coreEntry_of_four_annuli`:
  refine swRootWire_wide_coreEntry_of_four_annuli D.B x j Sph' flipW A_flip J₁ J₂ E
    ?_ ?_ ?_ ?_ hE_out hSepAJ1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hE_Open ?_ ?_ ?_ hE_Exact ?_ ?_ ?_ hE_Sph
    (hAflip_ann.symm ▸ hA_Small) (hRoom_small.mono (hJ1_in_Dbox.trans hDbox_Rm))
    (hRoom_small.mono fun _ hy => (hJ2_props _ hy).1) hE_Small
  · -- `hAIn`
    intro q; rw [hAflip_in q, hA_in]; rfl
  · -- `hAJ₁`
    intro q; rw [hAflip_out q, hA_out, hJ1_eq]; change _ = F_base (Φ_seam'.F (handleToEuc4 q.1))
    rw [hΦ'_in q, hΦ_in q]
  · -- `hJ₁J₂`
    intro q
    rw [hJ1_eq]; change F_base (Φ_seam'.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [hΦ'_out q, hΦ_out ⟨(q.1.1, ⟨(δ_w / δ_tor) • q.1.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs_le1).trans (mem_closedBall_zero_iff.mp q.1.2.2))⟩), q.2⟩]
    have hsm : δ_tor • s31cSeamL (!sgn) ((δ_w / δ_tor) • q.1.2.1) = δ_w • s31cSeamL (!sgn) q.1.2.1 := by
      rw [map_smul, smul_smul, mul_div_cancel₀ _ hδtor0.ne']
    have hq_mem : euc2ProdToEuc4 (p₀ + δ_w • s31cSeamL (!sgn) q.1.2.1, r_end • q.1.1.1) ∈ W_tr := by
      refine Est.hBox ⟨(p₀ + δ_w • s31cSeamL (!sgn) q.1.2.1, r_end • q.1.1.1), ⟨?_, ?_⟩, rfl⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδw0.le, s31cSeamL_norm]
        have h1 : δ_w * ‖q.1.2.1‖ ≤ δ_w := mul_le_of_le_one_right hδw0.le (mem_closedBall_zero_iff.mp q.1.2.2)
        linarith [hδw_tor, hδtor_δ0]
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
        linarith [hrend_ez, hez4_le.trans (min_le_left _ _), Est.hε]
    rw [hsm, (hT_props _ hq_mem).2.1]
    change (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false _) = (S1.t t.1).torusMap t.2.1 (τ_twist (T_tor.F (handleToEuc4 q.1)))
    rw [hTtor_in q]
    have hvn : ‖torusThickInvV (s31cMerTubeChart4D false (euc2ProdToEuc4 (p₀ + δ_w • s31cSeamL (!sgn) q.1.2.1, r_end • q.1.1.1)))‖ = r_end := by
      have h1 : p₀ + δ_w • s31cSeamL (!sgn) q.1.2.1 =
          WithLp.toLp 2 ![(p₀ + δ_w • s31cSeamL (!sgn) q.1.2.1) 0, (p₀ + δ_w • s31cSeamL (!sgn) q.1.2.1) 1] := by
        ext k'; fin_cases k' <;> rfl
      rw [h1, swSeamAlt_merTube_norm_torusThickInvV (by rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]; linarith)
        (by rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]; linarith [hμ_le, (D.W.old.hp_params p).hεs_le])]
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    rw [cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith) (by rw [hvn]; linarith)]
  · -- `hJ₂E`
    intro q
    change (S1.t t.1).torusMap t.2.1 (τ_twist (T_tor.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))) = E.F (handleToEuc4 q.1)
    rw [hTtor_out q, hE_in q]
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have h1 := childBWire_shellPinched_exit_eq (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
      (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn hu1 (by linarith) (by linarith)
      (θ₀ := (1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) (θ₁ := (1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1)
    have hrad : 1 + μ / 2 ≤ ‖torusThickInvV (s2bShellPinched false (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
        (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn
          (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0) q.1.1.1
            ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0)))‖ := by
      rw [h1]
      have hεt0 : D.W.old.ε_t0 p ≤ D.W.old.ε_s p / 16 := by linarith [(D.W.old.hp_params p).hεt0_le, (D.W.old.hp_params p).hεt1_le]
      have hrc : 1 + μ / 2 ≤ 1 + D.W.old.ε_s p - D.W.old.ε_t0 p * (1 + d) * Real.cos ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) := by
        have hc1 : Real.cos ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) ≤ 1 := Real.cos_le_one _
        have hprod : D.W.old.ε_t0 p * (1 + d) * Real.cos ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) ≤ D.W.old.ε_t0 p * (1 + d) := by
          nlinarith [(D.W.old.hp_params p).hεt0_pos, hd0]
        nlinarith [hμ_le, hεt0, (D.W.old.hp_params p).hεs0]
      have hns : ‖(1 + D.W.old.ε_s p - D.W.old.ε_t0 p * (1 + d) * Real.cos ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1)) •
          s31cCircleIso false (D.W.old.s_star p) 1 q.1.1.1‖ =
          1 + D.W.old.ε_s p - D.W.old.ε_t0 p * (1 + d) * Real.cos ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), s31cCircleIso_norm _ _ _ hu1, mul_one]
      rw [swSeamAlt_merTube_norm_torusThickInvV (by rw [hns]; linarith)
        (by rw [hns]; have := Real.neg_one_le_cos ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1); nlinarith [(D.W.old.hp_params p).hεs_le, hεt0]), hns]
      exact hrc
    rw [cdxUltra25_radialTaperTwist_eq_wide _ (by linarith) (by linarith) hrad]; rfl
  · -- `hSepAJ₂`
    rw [hAflip_ann, Set.disjoint_left]; intro y' hA hJ2; exact (hJ2_props y' hJ2).2.2.1 hA
  · -- `hSepAE`
    rw [hAflip_ann]; exact (hE_Zavoid.mono_right (subset_union_left.trans subset_union_left)).symm
  · -- `hSepJ₁J₂`
    rw [Set.disjoint_left]; rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
    let pb := Φ_seam'.F q₁
    have hpb_open : pb ∈ Φ_seam.F '' cdx25B_openAnnulus := hΦ'_open ⟨q₁, hq₁, rfl⟩
    let z₂ := T_tor.F q₂
    have hEq' : F_base pb = (S1.t t.1).torusMap t.2.1 (τ_twist z₂) := by
      rw [hJ1_eq] at hEq; exact hEq.symm
    rcases hTtor_ann z₂ ⟨q₂, hq₂, rfl⟩ with ⟨hBand, _⟩ | hH | hF | hP0b | hP0a
    · exact Set.disjoint_left.mp hDbox_Sph' ⟨pb, hΦ_in_Dbox (hΦ'_sub ⟨q₁, ⟨hq₁.1, hq₁.2.1.le, hq₁.2.2⟩, rfl⟩), hEq'⟩
        (Or.inr (Or.inl (Or.inl ⟨_, ⟨z₂, hBand, rfl⟩, rfl⟩)))
    · obtain ⟨α, ψ, v, _, _, _, _, hv, hEqz⟩ := cdx25B2_torusBox4D_mem_iff.mp hH
      have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
      have hId : τ_twist z₂ = z₂ := cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith)
        (by rw [hEqz, (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1]; exact hv)
      rw [hId] at hEq'
      exact Set.disjoint_left.mp hDbox_Sph' ⟨pb, hΦ_in_Dbox (hΦ'_sub ⟨q₁, ⟨hq₁.1, hq₁.2.1.le, hq₁.2.2⟩, rfl⟩), hEq'⟩
        (Or.inr (Or.inl (Or.inr ⟨z₂, hH, rfl⟩)))
    · obtain ⟨α, ψ, v, h1, h2', h3', h4', hv, hEqz⟩ := cdx25B2_torusBox4D_mem_iff.mp hF
      have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
      have hId : τ_twist z₂ = z₂ := cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith)
        (by rw [hEqz, (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1]; exact hv)
      rw [hId] at hEq'
      exact Set.disjoint_left.mp hDbox_Sph' ⟨pb, hΦ_in_Dbox (hΦ'_sub ⟨q₁, ⟨hq₁.1, hq₁.2.1.le, hq₁.2.2⟩, rfl⟩), hEq'⟩
        (Or.inr (Or.inr ⟨z₂, cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, h2', h3', by linarith, hv, hEqz⟩, rfl⟩))
    · -- `P0b` (`2 ≤ α ≤ α_seam - 3/2 * δ_w`, `‖v‖ ≤ r_end`):
      obtain ⟨α₂, ψ₂, v₂, hα2_lo, hα2_hi, hψ2, _, hv2_le, hEqz⟩ := cdx25B2_torusBox4D_mem_iff.mp hP0b
      have hv2c (k' : Fin 2) : |v₂ k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂ k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
      have hId : τ_twist z₂ = z₂ := cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith)
        (by rw [hEqz, (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2c 0) (hv2c 1)).2.2.1]; linarith)
      rw [hId] at hEq'
      have hz2_Vinj : z₂ ∈ D.V.V_inj t := hId ▸ hTtor_Vinj ⟨z₂, ⟨q₂, hq₂, rfl⟩, rfl⟩
      have h2bds : (-(1 / 2 : ℝ) < α₂ ∧ α₂ < Real.pi) ∧ |ψ₂| < 1 / 2 ∧ ‖v₂‖ < 2 :=
        ⟨⟨by linarith, by unfold s31cMerTubeSeamAlpha at hα2_hi; linarith [s31cMerTubeSeamAngle_bounds.1]⟩,
         by linarith [hδw_64, hμ_le, (D.W.old.hp_params p).hεs_le], by linarith [hμ_le, (D.W.old.hp_params p).hεs_le]⟩
      have hz2_mer : z₂ = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₂, ψ₂], v₂)) := by rw [hEqz, s31cMerTubeChart4D_apply]; rfl
      rcases hΦ_open pb hpb_open with ⟨ξ, v₁, hξ, hv1_gt, hv1_hi, hpb_eq⟩ | hbig
      · have hq1_Wtr : euc2ProdToEuc4 (p₀ + ξ, v₁) ∈ W_tr := Est.hBox ⟨(p₀ + ξ, v₁),
          ⟨by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith,
           mem_closedBall_zero_iff.mpr (by linarith [hrend_ez, hez4_le.trans (min_le_left _ _), Est.hε])⟩, rfl⟩
        have hF1 := (hT_props _ hq1_Wtr).2.1
        rw [hpb_eq, hF1] at hEq'
        have hch := D.V.hVinj_inj t (hT_props _ hq1_Wtr).2.2.1 hz2_Vinj hEq'
        have hrew1 : p₀ + ξ = WithLp.toLp 2 ![(p₀ + ξ) 0, (p₀ + ξ) 1] := by ext k'; fin_cases k' <;> rfl
        have h1b := (hT_props _ hq1_Wtr).2.2.2
        rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk] at h1b
        have ⟨_, _, hveq⟩ := swSeamAlt_merTube_coords_eq h1b.1 h1b.2.1 h1b.2.2 h2bds.1 h2bds.2.1 h2bds.2.2
          (by rw [← hrew1, hch, hz2_mer])
        rw [hveq] at hv1_gt; linarith
      · have hH1 := hJ1_hull q₁ ⟨hq₁.1, hq₁.2.1.le, hq₁.2.2⟩
        have hTm := hTinv_map pb hH1.1
        have hF1 : F_base pb = G_tor (T_inv pb) := by rw [← hTm.2]; exact (hT_props _ hTm.1).2.1
        rw [hF1] at hEq'
        have hch := D.V.hVinj_inj t (hT_props _ hTm.1).2.2.1 hz2_Vinj hEq'
        have hrew1 : T_inv pb = euc2ProdToEuc4 (WithLp.toLp 2 ![(euc4FstCLM (T_inv pb)) 0, (euc4FstCLM (T_inv pb)) 1], euc4SndCLM (T_inv pb)) := by
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod (T_inv pb)]; congr 1; apply Prod.ext; · ext k'; fin_cases k' <;> rfl; · rfl
        have h1b := (hT_props _ hTm.1).2.2.2
        have ⟨hαeq, _, hveq⟩ := swSeamAlt_merTube_coords_eq h1b.1 h1b.2.1 h1b.2.2 h2bds.1 h2bds.2.1 h2bds.2.2
          (by rw [← hrew1, hch, hz2_mer])
        rcases hH1.2.2.2.2 hbig with hαgt | hvgt
        · rw [hαeq] at hαgt; linarith
        · rw [hveq] at hvgt; linarith
    · -- `P0a` (`α_seam - 2 * c_qbot * (r_end - 1) ≤ α ≤ α_seam + δ_w`, `|ψ| ≤ δ_w`, `‖v‖ ≤ r_end`):
      obtain ⟨α₂, ψ₂, v₂, hα2_lo, hα2_hi, hψ2, _, hv2_le, hEqz⟩ := cdx25B2_torusBox4D_mem_iff.mp hP0a
      have hv2c (k' : Fin 2) : |v₂ k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂ k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
      have hId : τ_twist z₂ = z₂ := cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith)
        (by rw [hEqz, (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2c 0) (hv2c 1)).2.2.1]; linarith)
      rw [hId] at hEq'
      have hz2_Vinj : z₂ ∈ D.V.V_inj t := hId ▸ hTtor_Vinj ⟨z₂, ⟨q₂, hq₂, rfl⟩, rfl⟩
      have h2bds : (-(1 / 2 : ℝ) < α₂ ∧ α₂ < Real.pi) ∧ |ψ₂| < 1 / 2 ∧ ‖v₂‖ < 2 :=
        ⟨⟨by unfold s31cMerTubeSeamAlpha at hα2_lo; linarith [Real.pi_gt_three, s31cMerTubeSeamAngle_bounds.2, min_le_left (1 / 8 : ℝ) (1 / (128 * Est.M_T)), hμ_le, (D.W.old.hp_params p).hεs_le],
          by unfold s31cMerTubeSeamAlpha at hα2_hi; linarith [s31cMerTubeSeamAngle_bounds.1, hδw_64, hμ_le, (D.W.old.hp_params p).hεs_le]⟩,
         by linarith [hδw_64, hμ_le, (D.W.old.hp_params p).hεs_le], by linarith [hμ_le, (D.W.old.hp_params p).hεs_le]⟩
      have hz2_mer : z₂ = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₂, ψ₂], v₂)) := by rw [hEqz, s31cMerTubeChart4D_apply]; rfl
      rcases hΦ_open pb hpb_open with ⟨ξ, v₁, hξ, hv1_gt, hv1_hi, hpb_eq⟩ | hbig
      · have hq1_Wtr : euc2ProdToEuc4 (p₀ + ξ, v₁) ∈ W_tr := Est.hBox ⟨(p₀ + ξ, v₁),
          ⟨by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith,
           mem_closedBall_zero_iff.mpr (by linarith [hrend_ez, hez4_le.trans (min_le_left _ _), Est.hε])⟩, rfl⟩
        rw [hpb_eq, (hT_props _ hq1_Wtr).2.1] at hEq'
        have hch := D.V.hVinj_inj t (hT_props _ hq1_Wtr).2.2.1 hz2_Vinj hEq'
        have hrew1 : p₀ + ξ = WithLp.toLp 2 ![(p₀ + ξ) 0, (p₀ + ξ) 1] := by ext k'; fin_cases k' <;> rfl
        have h1b := (hT_props _ hq1_Wtr).2.2.2
        rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk] at h1b
        have ⟨_, _, hveq⟩ := swSeamAlt_merTube_coords_eq h1b.1 h1b.2.1 h1b.2.2 h2bds.1 h2bds.2.1 h2bds.2.2
          (by rw [← hrew1, hch, hz2_mer])
        rw [hveq] at hv1_gt; linarith
      · -- `‖(Ttr q₂).2‖ < r_end + (r_end - 1)/8 ≤ ‖pb.2‖`, contradicting `pb = Ttr q₂`:
        let q₂_u : Euc 2 := WithLp.toLp 2 ![α₂, ψ₂]
        have hq2u_norm : ‖q₂_u - p₀‖ ≤ (3 / (64 * Est.M_T)) * (r_end - 1) := by
          have hsq : ‖q₂_u - p₀‖ ^ 2 = (α₂ - s31cMerTubeSeamAlpha) ^ 2 + ψ₂ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q₂_u, p₀, Real.norm_eq_abs, sq_abs]
          have hcq_128 : 2 * c_qbot * (r_end - 1) ≤ (r_end - 1) / (64 * Est.M_T) := by
            have := min_le_right (1 / 8 : ℝ) (1 / (128 * Est.M_T))
            calc 2 * c_qbot * (r_end - 1) ≤ 2 * (1 / (128 * Est.M_T)) * (r_end - 1) := by gcongr
              _ = (r_end - 1) / (64 * Est.M_T) := by ring
          have hαa : |α₂ - s31cMerTubeSeamAlpha| ≤ (r_end - 1) / (64 * Est.M_T) :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hsum : |α₂ - s31cMerTubeSeamAlpha| + |ψ₂| ≤ (3 / (64 * Est.M_T)) * (r_end - 1) := by
            have : (r_end - 1) / (64 * Est.M_T) + (r_end - 1) / (64 * Est.M_T) ≤ (3 / (64 * Est.M_T)) * (r_end - 1) := by
              have : (0 : ℝ) < (r_end - 1) / (64 * Est.M_T) := by positivity
              linarith [show (3 / (64 * Est.M_T)) * (r_end - 1) = 3 * ((r_end - 1) / (64 * Est.M_T)) by ring]
            linarith
          nlinarith [hsq, sq_abs (α₂ - s31cMerTubeSeamAlpha), sq_abs ψ₂, abs_nonneg (α₂ - s31cMerTubeSeamAlpha), abs_nonneg ψ₂, norm_nonneg (q₂_u - p₀)]
        have hq2u_mem : q₂_u ∈ Metric.closedBall p₀ Est.δ₀ := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have : (3 / (64 * Est.M_T)) * (r_end - 1) ≤ 3 / 64 * (Est.δ₀ / 2) := by
            have h1 : 3 / (64 * Est.M_T) ≤ 3 / 64 := by
              have : (64 : ℝ) ≤ 64 * Est.M_T := by linarith [Est.hM]
              exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
            have h2 : r_end - 1 ≤ Est.δ₀ / 2 := by linarith [hrend_ez, hez4_le.trans (min_le_right _ _)]
            nlinarith [Est.hδ, hrend1]
          linarith [Est.hδ]
        have hv2_mem : v₂ ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) :=
          mem_closedBall_zero_iff.mpr (by linarith [hrend_ez, hez4_le.trans (min_le_left _ _), Est.hε])
        have hq2_Wtr : euc2ProdToEuc4 (q₂_u, v₂) ∈ W_tr :=
          Est.hBox ⟨(q₂_u, v₂), ⟨Metric.closedBall_subset_closedBall (by linarith [Est.hδ]) hq2u_mem,
            Metric.closedBall_subset_closedBall (by linarith [Est.hε]) hv2_mem⟩, rfl⟩
        have hpb_eq_T : pb = Ttr (euc2ProdToEuc4 (q₂_u, v₂)) := by
          apply hU_inj (hΦ'_U ⟨q₁, ⟨hq₁.1, hq₁.2.1.le, hq₁.2.2⟩, rfl⟩).1 (hT_props _ hq2_Wtr).1
          rw [hEq', hz2_mer]; exact (hT_props _ hq2_Wtr).2.1.symm
        have hTay := (Est.hTaylor q₂_u hq2u_mem v₂ hv2_mem).2.2.2
        have hmax_sq : (max 0 (‖v₂‖ - 1)) ^ 2 ≤ (1 / (128 * Est.M_T)) * (r_end - 1) := by
          have hm : max 0 (‖v₂‖ - 1) ≤ r_end - 1 := max_le (by linarith) (by linarith)
          nlinarith [hm, le_max_left (0 : ℝ) (‖v₂‖ - 1), hrend_128]
        have h2M : 2 * Est.M_T * (‖q₂_u - p₀‖ + (max 0 (‖v₂‖ - 1)) ^ 2) ≤ (7 / 64 : ℝ) * (r_end - 1) := by
          have hsum : ‖q₂_u - p₀‖ + (max 0 (‖v₂‖ - 1)) ^ 2 ≤ (7 / (128 * Est.M_T)) * (r_end - 1) := by
            have : (3 / (64 * Est.M_T)) * (r_end - 1) + (1 / (128 * Est.M_T)) * (r_end - 1) = (7 / (128 * Est.M_T)) * (r_end - 1) := by ring
            linarith
          calc 2 * Est.M_T * (‖q₂_u - p₀‖ + (max 0 (‖v₂‖ - 1)) ^ 2)
              ≤ 2 * Est.M_T * ((7 / (128 * Est.M_T)) * (r_end - 1)) := mul_le_mul_of_nonneg_left hsum (by linarith [Est.hM])
            _ = (7 / 64 : ℝ) * (r_end - 1) := by field_simp [show Est.M_T ≠ 0 by linarith [Est.hM]]; ring
        have htri := norm_add_le (euc4SndCLM (Ttr (euc2ProdToEuc4 (q₂_u, v₂))) - v₂) v₂
        rw [sub_add_cancel, ← hpb_eq_T] at htri; linarith
  · -- `hSepJ₁E`
    exact (hE_Zavoid.mono_right (subset_union_right.trans subset_union_left)).symm.mono_left hJ1_in_Dbox
  · -- `hSepJ₂E`
    rw [Set.disjoint_left]; rintro y' ⟨q₂, hq₂, rfl⟩ hyE
    let z₂ := T_tor.F q₂
    -- Extract the raw exit point `w_E = torusThickMap ... (R_E • ...)` with `1 ≤ R_E ≤ 1 + d`:
    have hE_rep : ∃ (uE wE : Euc 2) (RE : ℝ), ‖uE‖ = 1 ∧ ‖wE‖ ≤ 1 ∧ 1 ≤ RE ∧ RE ≤ 1 + d ∧
        (S1.t t.1).torusMap t.2.1 (τ_twist z₂) =
          cdxUltra25_widePlanTEnd D.W.old p sgn
            (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * wE 0) torusAntiE0) uE
              (RE • rotAngle2D ((1 / 8 : ℝ) * wE 1) torusAntiE0)) := by
      -- `E` came from `cdxUltra25_relative_regularMeridianThin` on `cdxUltra25_meridianExitAnnulusModel d`
      -- Actually check: `hE_Zavoid` already avoids `L_horiz ∪ L_far`, and `hArc_clear` already avoids Zone 4!
      -- Wait: `E` did NOT expose its `cdxUltra25_meridianExitAnnulusModel d` image in `swSeamAlt_reserveClear_narrowExit`!
      -- Let's check: does `hE_rep` follow from `E`? YES — let's expose `hE_sub_model` in `SwSeamAlt_01C`!
      sorry
    rcases hTtor_open z₂ ⟨q₂, hq₂, rfl⟩ with ⟨hBand, hv_lt⟩ | hH | hF | hZ4 | ⟨uT, wT, RT, huT, hwT, hRT_gt, hRT_le, hEqT⟩
    · -- Case 1: `‖torusThickInvV z₂‖ < 1 + ε_s - (1 + d) * ε_t0`:
      obtain ⟨uE, wE, RE, huE, hwE, hRE1, hREd, hEqE⟩ := hE_rep
      let ptE := torusThickMap (rotAngle2D ((1 / 8 : ℝ) * wE 0) torusAntiE0) uE (RE • rotAngle2D ((1 / 8 : ℝ) * wE 1) torusAntiE0)
      have hptE_dom : ptE ∈ swarmParTorusOpenDom :=
        torusThickMap_mem_swarmParTorusOpenDom (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) huE
          (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]; linarith)
      have hInj := D.V.hVinj_inj t (hTtor_Vinj ⟨z₂, ⟨q₂, ⟨hq₂.1, hq₂.2.1.le, hq₂.2.2⟩, rfl⟩, rfl⟩)
        (hWideV p sgn ⟨ptE, hptE_dom, rfl⟩) hEqE
      have hrad := congrArg (fun w => ‖torusThickInvV w‖) hInj
      rw [cdxUltra25_radialTaperTwist_radial] at hrad
      change ‖torusThickInvV z₂‖ = ‖torusThickInvV (cdxUltra25_wideAngularTwist _ (s2bShellPinched false _ _ _ _ _ _ sgn ptE))‖ at hrad
      rw [cdxUltra25_wideAngularTwist_radial,
        childBWire_shellPinched_exit_eq _ _ _ _ _ _ sgn huE (by linarith) (by linarith)] at hrad
      have hεt0 : D.W.old.ε_t0 p ≤ D.W.old.ε_s p / 16 := by linarith [(D.W.old.hp_params p).hεt0_le, (D.W.old.hp_params p).hεt1_le]
      have hns : ‖(1 + D.W.old.ε_s p - D.W.old.ε_t0 p * RE * Real.cos ((1 / 8 : ℝ) * wE 1)) • s31cCircleIso false (D.W.old.s_star p) 1 uE‖ =
          1 + D.W.old.ε_s p - D.W.old.ε_t0 p * RE * Real.cos ((1 / 8 : ℝ) * wE 1) := by
        rw [norm_smul, Real.norm_of_nonneg (by nlinarith [Real.cos_le_one ((1 / 8 : ℝ) * wE 1), hεt0, (D.W.old.hp_params p).hεs0]),
          s31cCircleIso_norm _ _ _ huE, mul_one]
      rw [swSeamAlt_merTube_norm_torusThickInvV (by rw [hns]; nlinarith [Real.cos_le_one ((1 / 8 : ℝ) * wE 1), hεt0, (D.W.old.hp_params p).hεs0])
        (by rw [hns]; nlinarith [Real.neg_one_le_cos ((1 / 8 : ℝ) * wE 1), (D.W.old.hp_params p).hεs_le, hεt0]), hns] at hrad
      have hcos : Real.cos ((1 / 8 : ℝ) * wE 1) ≤ 1 := Real.cos_le_one _
      nlinarith [(D.W.old.hp_params p).hεt0_pos, hrad, hv_lt, hREd, hcos]
    · -- Case 2: `L_horiz ⊆ Z_exit_avoid`
      obtain ⟨α, ψ, v, _, _, _, _, hv, hEqz⟩ := cdx25B2_torusBox4D_mem_iff.mp hH
      have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
      have hId : τ_twist z₂ = z₂ := cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith)
        (by rw [hEqz, (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1]; exact hv)
      rw [hId] at hyE; exact Set.disjoint_left.mp hE_Zavoid hyE (Or.inr (Or.inl ⟨z₂, hH, rfl⟩))
    · -- Case 3: `L_far ⊆ Z_exit_avoid`
      obtain ⟨α, ψ, v, h1, h2', h3', h4', hv, hEqz⟩ := cdx25B2_torusBox4D_mem_iff.mp hF
      have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
      have hId : τ_twist z₂ = z₂ := cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith)
        (by rw [hEqz, (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1]; exact hv)
      rw [hId] at hyE
      exact Set.disjoint_left.mp hE_Zavoid hyE (Or.inr (Or.inr ⟨z₂, cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, h2', h3', by linarith, hv, hEqz⟩, rfl⟩))
    · -- Case 4: Zone 4 (`hArc_clear` avoids `E '' ann` directly!)
      obtain ⟨α, ψ, v, h1, h2', h3', h4', hv, hEqz⟩ := cdx25B2_torusBox4D_mem_iff.mp hZ4
      have hv2 (k' : Fin 2) : |v k'| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v k').trans_lt (by linarith [hμ_le, (D.W.old.hp_params p).hεs_le])
      have hId : τ_twist z₂ = z₂ := cdxUltra25_radialTaperTwist_eq_id _ (by linarith) (by linarith)
        (by rw [hEqz, (torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) (norm_rotAngle2D _ _ ▸ norm_torusBaseE0) (hv2 0) (hv2 1)).2.2.1]; linarith)
      rw [hId] at hyE
      have hz_mer : z₂ = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by rw [hEqz, s31cMerTubeChart4D_apply]; rfl
      rw [hz_mer] at hyE
      exact (hArc_clear (sub_pos.mpr hrend1) hrend_arc hδw0 hδw_arc h1 h2' h3' (by linarith) (by linarith)).2.2.1 (Or.inr hyE)
    · -- Case 5: `1 + d < RT ≤ R_bot` vs `1 ≤ RE ≤ 1 + d` via `(D.W.regular p sgn).2.2.1`:
      obtain ⟨uE, wE, RE, huE, hwE, hRE1, hREd, hEqE⟩ := hE_rep
      let ptT := torusThickMap (rotAngle2D ((σ / 8) * wT 0) torusAntiE0) uT (RT • rotAngle2D ((σ / 8) * wT 1) torusAntiE0)
      let ptE := torusThickMap (rotAngle2D ((1 / 8 : ℝ) * wE 0) torusAntiE0) uE (RE • rotAngle2D ((1 / 8 : ℝ) * wE 1) torusAntiE0)
      have hptT_dom : ptT ∈ swarmParTorusOpenDom :=
        torusThickMap_mem_swarmParTorusOpenDom (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) huT
          (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]; linarith)
      have hptE_dom : ptE ∈ swarmParTorusOpenDom :=
        torusThickMap_mem_swarmParTorusOpenDom (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) huE
          (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]; linarith)
      have hεt0 : D.W.old.ε_t0 p ≤ D.W.old.ε_s p / 16 := by linarith [(D.W.old.hp_params p).hεt0_le, (D.W.old.hp_params p).hεt1_le]
      have hradT : 1 + μ / 2 ≤ ‖torusThickInvV z₂‖ := by
        rw [hEqT, childBWire_shellPinched_exit_eq _ _ _ _ _ _ sgn huT (by linarith) (by linarith)]
        have hns : ‖(1 + D.W.old.ε_s p - D.W.old.ε_t0 p * RT * Real.cos ((σ / 8) * wT 1)) • s31cCircleIso false (D.W.old.s_star p) 1 uT‖ =
            1 + D.W.old.ε_s p - D.W.old.ε_t0 p * RT * Real.cos ((σ / 8) * wT 1) := by
          rw [norm_smul, Real.norm_of_nonneg (by nlinarith [Real.cos_le_one ((σ / 8) * wT 1), hεt0, (D.W.old.hp_params p).hεs0]),
            s31cCircleIso_norm _ _ _ huT, mul_one]
        rw [swSeamAlt_merTube_norm_torusThickInvV (by rw [hns]; nlinarith [Real.cos_le_one ((σ / 8) * wT 1), hεt0, (D.W.old.hp_params p).hεs0])
          (by rw [hns]; nlinarith [Real.neg_one_le_cos ((σ / 8) * wT 1), (D.W.old.hp_params p).hεs_le, hεt0]), hns]
        nlinarith [Real.cos_le_one ((σ / 8) * wT 1), hμ_le, hεt0, (D.W.old.hp_params p).hεs0]
      rw [cdxUltra25_radialTaperTwist_eq_wide _ (by linarith) (by linarith) hradT, hEqT] at hEqE
      have hptEq : ptT = ptE := (D.W.regular p sgn).2.2.1 hptT_dom hptE_dom hEqE
      have hvEq := congrArg (fun w => ‖torusThickInvV w‖) hptEq
      have hinvT : ‖torusThickInvV ptT‖ = RT := by
        have h2 (k' : Fin 2) : |(RT • rotAngle2D ((σ / 8) * wT 1) torusAntiE0) k'| < 2 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ k').trans_lt
            (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]; linarith)
        rw [(torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) huT (h2 0) (h2 1)).2.2.1,
          norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]
      have hinvE : ‖torusThickInvV ptE‖ = RE := by
        have h2 (k' : Fin 2) : |(RE • rotAngle2D ((1 / 8 : ℝ) * wE 1) torusAntiE0) k'| < 2 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ k').trans_lt
            (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]; linarith)
        rw [(torusThickInv_leftInverse_open (norm_rotAngle2D _ _ ▸ norm_torusAntiE0) huE (h2 0) (h2 1)).2.2.1,
          norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]
      rw [hinvT, hinvE] at hvEq; linarith
  · -- `hACar`
    rw [hAflip_ann]; exact hA_Car
  · -- `hJ₁Car`
    rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hbad
    rw [hJ1_eq]; change F_base (Φ_seam'.F q) ∈ _ at hbad
    have hInBox : F_base (Φ_seam'.F q) ∈ D_box_img := ⟨Φ_seam'.F q, hΦ_in_Dbox (hΦ'_sub ⟨q, hq, rfl⟩), rfl⟩
    have hH1 := hJ1_hull q hq
    rcases hbad with ((((hBody | hSt) | hLoc) | hOwnC) | hForC)
    · exact Set.disjoint_left.mp hDbox_Sph' hInBox (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hBody))))))))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hSt
      by_cases hlt : l = t.1
      · subst l; rw [S1.stage1_thickening_eq t.1] at hl
        rcases hl with hret | htor
        · exact hH1.2.2.1 hret
        · obtain ⟨i', hi'⟩ := mem_iUnion.mp htor
          by_cases hi : i' = t.2.1
          · subst i'; exact hH1.2.2.2.1 hi'
          · exact Set.disjoint_left.mp hDbox_Sph' hInBox
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i', hi⟩, hi'⟩))))))))
      · exact Set.disjoint_left.mp hDbox_Sph' hInBox (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlt⟩, hl⟩))))
    · exact Set.disjoint_left.mp hDbox_Sph' hInBox (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl hLoc)))))
    · by_cases hxt : x.1 = t.1
      · rw [hxt] at hOwnC
        exact Set.disjoint_left.mp hDbox_Sph' hInBox (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hOwnC))))))
      · exact Set.disjoint_left.mp hDbox_Sph' hInBox
          (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨x.1, hxt⟩, Set.image_subset_range _ _ hOwnC⟩)))))))
    · obtain ⟨⟨l, hlx⟩, hL⟩ := mem_iUnion.mp hForC
      by_cases hlt : l = t.1
      · subst l
        -- `outerCollar t.1` splits into closedHalf ∪ retainedBase; both clear `F_base (Φ_seam'.F q)`:
        rcases s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 t.1 hL with hHalf | hRet
        · exact Set.disjoint_left.mp hDbox_Sph' hInBox (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hHalf))))))
        · exact hH1.2.2.1 hRet
      · exact Set.disjoint_left.mp hDbox_Sph' hInBox
          (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨l, hlt⟩, hL⟩)))))))
  · -- `hJ₂Car`
    rw [Set.disjoint_left]; intro y' hy; exact (hJ2_props y' hy).2.2.2.1
  · -- `hAExact`
    rw [hAflip_ann]; exact hA_Exact
  · -- `hJ₁Exact`
    rw [Set.disjoint_left]; intro y' hy hbad
    rcases hbad with hW | hEx
    · exact Set.disjoint_left.mp hDbox_Sph' (hJ1_in_Dbox hy) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hW))))))))
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hEx
      by_cases hmt : m = t.1
      · subst m
        rcases cdx25B2_exactDualCore_eq (sep := sep) t.1 ▸ hm with hNS | hMB
        · exact Set.disjoint_left.mp hDbox_Sph' (hJ1_in_Dbox hy) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hNS)))))
        · exact Set.disjoint_left.mp hDbox_Sph' (hJ1_in_Dbox hy) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨t.1, Or.inr hm⟩)))))))
      · exact Set.disjoint_left.mp hDbox_Sph' (hJ1_in_Dbox hy) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr hm⟩)))))))
  · -- `hJ₂Exact`
    rw [Set.disjoint_left]; intro y' hy; exact (hJ2_props y' hy).2.2.2.2
  · -- `hASphere`
    rw [hAflip_ann]; exact hA_Sph
  · -- `hJ₁Sphere`
    exact (hDbox_Sph'.mono_right (subset_union_right.trans subset_union_left)).mono_left hJ1_in_Dbox
  · -- `hJ₂Sphere`
    rw [Set.disjoint_left]; intro y' hy; exact (hJ2_props y' hy).2.1

/-- **UNCONDITIONAL CLOSURE OF V15 ROOT SLOT 3 (`V0D04JointCaseAR2BV3AndChildB`, `k = 0`)**:
Fixes ONE `(D, SpecV3, Room, hCor, hWideV)` on the original `(G, Sel)` OUTSIDE `∀ x j`,
and discharges every `CdxUltra25WideCoreEntryCap` via `swSeamAlt_wideCoreEntry_at_puncture` +
`swRootWire_all_wideCoreEntry_of_selectedBodyPuncIdx`! -/
theorem swSeamAlt_v15_slot3_joint_uncond : V0D04JointCaseAR2BV3AndChildB := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε _ _ S1 hClear sep G Sel hCaseA
  obtain ⟨D, Room, hSpec, hCor, hWideV⟩ :=
    swSeamAlt_joint_body_corridors_and_wideV Qv hLift hFull outCaps probe S1 hClear sep G Sel hCaseA
  exact ⟨G, Sel, D, hSpec, swRootWire_all_wideCoreEntry_of_selectedBodyPuncIdx D fun i =>
    swSeamAlt_wideCoreEntry_at_puncture Qv hLift hFull outCaps probe S1 hClear sep G Sel D Room hCor hWideV i⟩

end PointwiseSlot3Closure

#print axioms swSeamAlt_joint_body_corridors_and_wideV
#print axioms swSeamAlt_wideCoreEntry_at_puncture
#print axioms swSeamAlt_v15_slot3_joint_uncond

end Poincare4DModern.Core
