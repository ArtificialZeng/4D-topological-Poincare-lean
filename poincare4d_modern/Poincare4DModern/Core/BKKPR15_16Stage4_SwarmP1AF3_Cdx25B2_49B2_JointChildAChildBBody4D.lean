import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_49A_JointReservedPlanAndGN4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_49B1_ReservedSpecV3Helper4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_JointCoreEntryClosure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60A_RadialDescentCorridor4D

/-! Constructs ONE limit-clear selected wide Case-A body `D` carrying BOTH:
1. `Nonempty (R2BSub25ChildAShellSpecV3 D.Body)` (via `49B1`), and
2. `Cdx25B2JointCorridorProp D Room` (every puncture `p`'s vertical descent, horizontal, and
   far-torus corridors lie inside `Room t` and `D.V.V_inj t`, and clear the ENTIRE wide body
   envelope `⋃ z, (D.B.branch z).bodyEnv`, all outer collars, fixed shell obstacles, and exact dual cores). -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Direct carrier obstacle + Whitney/exact-dual-core clearance derived in one step from
body-envelope, Stage-1, and `cdxUltra25_fixedShellObs` disjointness. -/
lemma cdx25B2_fixedShellObs_clear_direct_and_exact
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
    {GN : CdxUltra25WideGluedNeckAndOuterData W}
    (B : CdxUltra25WideBodyData GN)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    {S : Set M}
    (hBody : Disjoint S (⋃ z, (B.branch z).bodyEnv))
    (hStage : Disjoint S (⋃ l, (S1.T l).stage.toThickened.thickening))
    (hFixed : Disjoint S (cdxUltra25_fixedShellObs sep t.1 t.2.1)) :
    (∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint S (cdxUltra25_directChildCarrierObs B x)) ∧
    Disjoint S (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  have hNo : Disjoint S (v0Stage4Obs_noCapBdy Qv) :=
    hFixed.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
  have hColAll (l : Qv.Q.S.κ) : Disjoint S (Set.range (Qv.Q.S.outerCollar l).collarMap) := by
    by_cases hl : l = t.1
    · subst hl
      exact Disjoint.mono_right (s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 t.1)
        (Disjoint.union_right
          (hNo.mono_right fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨t.1, h⟩)))
          (hFixed.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h)))))
    · exact hFixed.mono_right fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hl⟩, h⟩))))))
  refine ⟨fun x => ?_, Disjoint.union_right
    (hNo.mono_right fun _ h => Or.inl (Or.inl h))
    (disjoint_iUnion_right.mpr fun m =>
      hFixed.mono_right fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr h⟩)))⟩
  unfold cdxUltra25_directChildCarrierObs
  refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
    (Disjoint.union_right hBody hStage)
    (hFixed.mono_right fun _ h => Or.inl (Or.inl (Or.inr h))))
    ((hColAll x.1).mono_right (Set.image_subset_range _ _)))
    (disjoint_iUnion_right.mpr fun l => hColAll l.1)

/-- Any torus box with `1 < r_lo` and `r_hi < 2` inside `V.V_inj t` whose image clears
`cdxUltra25_fixedShellObs sep t.1 t.2.1` automatically clears ALL Stage-1 thickened surfaces
`⋃ l, (S1.T l).stage.toThickened.thickening`. -/
lemma cdx25B2_torusBox_gt1_clear_stage1
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    {α_lo α_hi ψ_lim r_lo r_hi : ℝ} (hrlo : 1 < r_lo) (hrhi : r_hi < 2)
    (hVinj : cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi ⊆ V.V_inj t)
    (hFixed : Disjoint ((S1.t t.1).torusMap t.2.1 '' cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi)
      (cdxUltra25_fixedShellObs sep t.1 t.2.1)) :
    Disjoint ((S1.t t.1).torusMap t.2.1 '' cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi)
      (⋃ l, (S1.T l).stage.toThickened.thickening) := by
  refine disjoint_iUnion_right.mpr fun l => ?_
  by_cases hl : l = t.1
  · subst hl
    rw [S1.stage1_thickening_eq t.1]
    refine Disjoint.union_right
      (hFixed.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h))))
      (disjoint_iUnion_right.mpr fun i => ?_)
    by_cases hi : i = t.2.1
    · subst hi
      rw [Set.disjoint_left]
      rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
      have hzEq : z₁ = z₂ := V.hVinj_inj t (hVinj hz₁) (V.hMod_Vinj t hz₂) hEq.symm
      rcases cdx25B2_torusBox4D_mem_iff.mp hz₁ with ⟨α, ψ, v₁, _, _, _, hr₁, hr₁hi, rfl⟩
      rcases hz₂ with ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, _, hEq2⟩
      have hv1 : ‖v₁‖ < 2 := hr₁hi.trans_lt hrhi
      have hv1c (i : Fin 2) : |v₁ i| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ i).trans_lt hv1
      have hinv1 := (torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
        (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hv1c 0) (hv1c 1)).2.2.1
      have hinv2 := (torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ₂)
        (norm_eq_one_of_boundaryS1 φ₂) (mem_closedBall_zero_iff.mp v₂.2)).2.2
      have hvEq : v₁ = v₂.1 := by
        rw [← hinv1, hzEq, ← hEq2]; exact hinv2
      have hle1 : ‖v₁‖ ≤ 1 := hvEq ▸ mem_closedBall_zero_iff.mp v₂.2
      linarith
    · exact hFixed.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩)))))
  · exact hFixed.mono_right fun _ h =>
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hl⟩, h⟩)))))))

/-- Complete ChildB corridor & body-clearance contract attached to ONE jointly reserved
selected wide Case-A body `D : CdxUltra25SelectedWideBodyData Sel` and open room family `Room`. -/
def Cdx25B2JointCorridorProp
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M) : Prop :=
  (∀ t, IsOpen (Room t)) ∧
  (∀ t, (S1.T t.1).stage.toThickened.thickening ⊆ Room t) ∧
  (∀ t, HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (Room t)) ∧
  (∀ p : S2BPuncIdx Sel,
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let τm := sub25ChildAGlue_tauMin Sel y
    let μ := D.W.old.ε_min_tor t
    let L_vert := cdxUltra25_selectedDescentReserve D.W p τm
    let L_horiz := cdx25B2_horizReserve S1 t τm μ
    let L_far := cdx25B2_farReserve S1 t μ
    0 < τm ∧ τm ≤ 1 / 64 ∧ (3 / 4 : ℝ) * τm < D.W.old.τ_star p ∧ D.W.old.ε_t1 p < τm / 64 ∧
    IsCompact L_vert ∧ IsCompact L_horiz ∧ IsCompact L_far ∧
    L_vert ⊆ Room t ∧ L_horiz ⊆ Room t ∧ L_far ⊆ Room t ∧
    (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
      cdxUltra25_radialDescentBand (D.W.old.τ_star p) (D.W.old.φ_star p) (τm / 64)
        (1 + μ / 4) (1 + D.W.old.ε_s p - D.W.old.ε_t0 p) ⊆ D.V.V_inj t) ∧
    (cdx25B2_torusBox4D (τm / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ⊆ D.V.V_inj t) ∧
    (cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + μ / 4) ⊆ D.V.V_inj t) ∧
    Disjoint L_horiz (⋃ z, (D.B.branch z).bodyEnv) ∧
    Disjoint L_far (⋃ z, (D.B.branch z).bodyEnv) ∧
    (∀ b' : ℝ, 1 + μ / 4 ≤ b' → b' < 1 + D.W.old.ε_s p - D.W.old.ε_t0 p →
      Disjoint ((S1.t t.1).torusMap t.2.1 ''
        (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
          cdxUltra25_radialDescentBand (D.W.old.τ_star p) (D.W.old.φ_star p) (τm / 64)
            (1 + μ / 4) b'))
        (⋃ z, (D.B.branch z).bodyEnv)) ∧
    Disjoint L_vert (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
    Disjoint L_horiz (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
    Disjoint L_far (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
    Disjoint L_vert (⋃ l, (S1.T l).stage.toThickened.thickening) ∧
    Disjoint L_horiz (⋃ l, (S1.T l).stage.toThickened.thickening) ∧
    (∀ l : Qv.Q.S.κ, Disjoint L_far (S1.B.swarmRetainedBase S1.ρ l)) ∧
    (∀ m : Qv.Q.S.κ, Disjoint L_vert (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
    (∀ m : Qv.Q.S.κ, Disjoint L_horiz (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
    (∀ m : Qv.Q.S.κ, Disjoint L_far (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
    (∀ sgn : Bool,
      cdxUltra25_widePinchedA (D.W.old.τ_star p) (D.W.old.φ_star p) (D.W.old.s_star p)
        (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p) sgn '' swarmFullThickTorus4D ⊆
        D.V.V_inj t))

/-- **Joint ChildA + ChildB Reserved Body Theorem**:
Under `V0Stage1ClearV3_ClosedLoc` and all-Case-A `Sel`, constructs ONE selected wide Case-A body
`D : CdxUltra25SelectedWideBodyData Sel` on the original `(G, Sel)` together with BOTH
`Nonempty (R2BSub25ChildAShellSpecV3 D.Body)` AND `Cdx25B2JointCorridorProp D Room`. -/
theorem cdx25B2_exists_joint_childA_and_childB_body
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
      Cdx25B2JointCorridorProp D Room := by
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
      (R.W.regular p s).2.2.2.1.mono_right (fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h⟩)))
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
    intro pt hpt
    obtain ⟨z, hz, rfl⟩ := R.GN.hOuter_sub_shell q hpt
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
    have hμ_le_16 : μ ≤ 1 / 64 :=
      (R.W.old.hεmin_le p).trans (by linarith [(R.W.old.hp_params p).hεs_le, (R.W.old.hp_params p).hεt0_pos])
    rw [Set.disjoint_left]
    rintro pt hpt
    refine sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell B R.hZobs_sub_WZ hBase_obs (hImgObs hpt) fun q hOut => ?_
    let tq := s2bParBranchTorusIdx (Sel.partner q.1 q.2).1
    by_cases hteq : tq = t
    · rcases hpt with ⟨z₁, hz₁, rfl⟩
      rcases R.GN.hOuter_sub_shell q hOut with ⟨z₂, hz₂, hEq⟩
      have hWideQ : cdxUltra25_widePinchedA (R.W.old.τ_star q) (R.W.old.φ_star q) (R.W.old.s_star q)
          (R.W.old.ε_s q) (R.W.old.ε_t0 q) (R.W.old.ε_t1 q) (R.GN.glued q).sgnV1 z₂ ∈ R.V.V_inj t := by
        have := R.hWideV q (R.GN.glued q).sgnV1 ⟨z₂, hz₂, rfl⟩
        change _ ∈ R.V.V_inj tq at this; rwa [hteq] at this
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
          hμ0 hμq hr_hi (by linarith))
        hz₁ (hzEq ▸ ⟨z₂, hz₂, rfl⟩)
    · have hInUt : pt ∈ R.V.U_tor t := by
        rcases hpt with ⟨z₁, hz₁, rfl⟩; exact R.V.hVinj_Utor t ⟨z₁, hBoxVinj hz₁, rfl⟩
      exact Set.disjoint_left.mp (R.V.hUtor_pw (Ne.symm hteq)) hInUt (hOuter_Utor q hOut)
  refine ⟨D, Room, hSpec, hRopen, hRsub, hRsmall, fun p => ?_⟩
  let y := (Sel.partner p.1 p.2).1
  let t := s2bParBranchTorusIdx y
  let τm := sub25ChildAGlue_tauMin Sel y
  let μ := R.W.old.ε_min_tor t
  have hμ0 : 0 < μ := R.W.old.hεmin_pos t
  have hτmb := sub25ChildAGlue_tauMin_bounds Sel y
  obtain ⟨hεt1_64, hLv_obs, hLh_obs, hLf_obs, hLv_cpt, hLh_cpt, hLf_cpt,
    hLv_Ut, _hLh_Ut, _hLf_Ut, hLv_Rm, hLh_Rm, hLf_Rm, hLv_Vinj, hLh_Vinj, hLf_Vinj,
    hLv_fix, hLh_fix, hLf_fix, hLv_st, hLh_st, hLf_ret, hLv_ex, hLh_ex, hLf_ex⟩ := hRP p
  have hLv_sub_body : ∀ b' : ℝ, 1 + μ / 4 ≤ b' → b' < 1 + R.W.old.ε_s p - R.W.old.ε_t0 p →
      Disjoint ((S1.t t.1).torusMap t.2.1 ''
        (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
          cdxUltra25_radialDescentBand (R.W.old.τ_star p) (R.W.old.φ_star p) (τm / 64)
            (1 + μ / 4) b'))
        (⋃ z, (B.branch z).bodyEnv) := by
    intro b' hb'lo hb'hi
    have hBandSub : cdxUltra25_radialDescentBand (R.W.old.τ_star p) (R.W.old.φ_star p) (τm / 64)
          (1 + μ / 4) b' ⊆
        cdxUltra25_radialDescentBand (R.W.old.τ_star p) (R.W.old.φ_star p) (τm / 64)
          (1 + μ / 4) (1 + R.W.old.ε_s p - R.W.old.ε_t0 p) := by
      rintro z ⟨α, ψ, v, h1, h2, h3, h4, rfl⟩
      exact ⟨α, ψ, v, h1, h2, h3, h4.trans hb'hi.le, rfl⟩
    rw [Set.disjoint_left]
    rintro pt ⟨z₁, ⟨z₀, hz₀, rfl⟩, rfl⟩
    have hInLv : (S1.t t.1).torusMap t.2.1
        (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) z₀) ∈
        cdxUltra25_selectedDescentReserve R.W p τm :=
      ⟨_, ⟨z₀, hBandSub hz₀, rfl⟩, rfl⟩
    refine sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell B R.hZobs_sub_WZ hBase_obs
      (hLv_obs hInLv) fun q hOut => ?_
    let tq := s2bParBranchTorusIdx (Sel.partner q.1 q.2).1
    by_cases hteq : tq = t
    · rcases R.GN.hOuter_sub_shell q hOut with ⟨z₂, hz₂, hEq⟩
      have hWideQ : cdxUltra25_widePinchedA (R.W.old.τ_star q) (R.W.old.φ_star q) (R.W.old.s_star q)
          (R.W.old.ε_s q) (R.W.old.ε_t0 q) (R.W.old.ε_t1 q) (R.GN.glued q).sgnV1 z₂ ∈ R.V.V_inj t := by
        have := R.hWideV q (R.GN.glued q).sgnV1 ⟨z₂, hz₂, rfl⟩
        change _ ∈ R.V.V_inj tq at this; rwa [hteq] at this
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
        (by linarith [hτmb.1]) (by linarith [hτmb.2]) (by linarith)
        (by linarith [(R.W.old.hp_params p).hεs_le, (R.W.old.hp_params p).hεt0_pos])
        hb'hi
        (fun q' hne => by
          have hpq : p ≠ q'.1 := fun h => hne (Subtype.ext h)
          have hsep := R.hSlab.hτ_sep p q'.1 (hyEq q').symm hpq
          have hεq := (hRP q'.1).1
          dsimp only at hεq; rw [hyEq q'] at hεq
          linarith [hτmb.1])
        (by linarith) (by linarith)
        (fun q' => by
          have hle := R.W.old.hεmin_le q'.1
          rw [q'.2] at hle; linarith)
      exact Set.disjoint_left.mp hDisjFam ⟨z₀, hz₀, rfl⟩
        (mem_iUnion.mpr ⟨⟨q, hteq⟩, hzEq ▸ ⟨z₂, hz₂, rfl⟩⟩)
    · exact Set.disjoint_left.mp (R.V.hUtor_pw (Ne.symm hteq)) (hLv_Ut hInLv) (hOuter_Utor q hOut)
  exact ⟨hτmb.1, hτmb.2, R.hSlab.hτ_lower p, hεt1_64,
    hLv_cpt, hLh_cpt, hLf_cpt, hLv_Rm, hLh_Rm, hLf_Rm,
    hLv_Vinj, hLh_Vinj, hLf_Vinj,
    hBox_clear_body p le_rfl hLh_Vinj hLh_obs,
    hBox_clear_body p le_rfl hLf_Vinj hLf_obs,
    hLv_sub_body,
    hLv_fix, hLh_fix, hLf_fix, hLv_st, hLh_st, hLf_ret, hLv_ex, hLh_ex, hLf_ex, R.hWideV p⟩

#print axioms cdx25B2_fixedShellObs_clear_direct_and_exact
#print axioms cdx25B2_torusBox_gt1_clear_stage1
#print axioms cdx25B2_exists_joint_childA_and_childB_body

end Poincare4DModern.Core
