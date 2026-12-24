import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_08A_ChildAPairingTransfer4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_02B_CapBdyClearSecondSpheres4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildA` — Module R2B_08B: Global Obstacle-Tube Clearance & Collar Bridge
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_08B_ChildATubeClearAndEnv4D`)

Provides the unconditional obstacle-closedness, central normal-tube clearance radius `ρ_tube`,
exact `C_opp → M_targ` outer-collar bridge, and outer-annulus `M_B1`/`exactNeckAndSlab` avoidance
theorems for `Sub2.5` Piece 2 (`Extra05ESub25_ChildACapFactory`):

1. **Section 1 — Global Closedness, Local Finiteness & Universal Stage-1/Body Obstacle**:
   - `r2b_bodyBranch_isCompact`, `r2b_bodyEnv_lf`, `r2b_bodyEnv_union_isClosed`: unconditional
     compactness, local finiteness, and closedness of `⋃ y, (Body.branch y).bodyEnv` for ANY
     `Body : Extra05ESub25BodyData G`.
   - `r2bChildAGlobalClosedObs Qv S1 Body`: single `x`-independent closed obstacle containing EVERY
     `(S1.T l).stage.toThickened.thickening`, EVERY `(Body.branch y).bodyEnv`, EVERY
     `v5cStage1ExtObstacle S1 x.1`, and `stage3WhitneyObstacle P Qv.Q.S.F'`.
   - `r2b_MA1_core_disj_globalObs` & `r2b_MB1_core_disj_globalObs`: BOTH `Set.range (sep.M_A1 l).disc.core`
     and `Set.range (sep.M_B1 l).disc.core` are 100% disjoint from `r2bChildAGlobalClosedObs Qv S1 Body`.
2. **Section 2 — Per-Label Central Normal-Tube Clearance Radius (`r2b_exists_childA_tube_radius`)**:
   - `r2b_smoothCap_tube_disj_closed`: generic compact normal-tube clearance lemma.
   - `r2b_MA1_inner58_clear_capBdy_and_neckSlab`, `r2b_MB1_inner58_clear_capBdy`,
     `r2b_MB1_innerHalf_nonzeroW1_clear_neckSlab` (proving `‖euc4SndCLM (swarmModelMeridianB (u, w))‖ ≤ 5/8 < 63/64`
     against `v0ModelExactNeck` and using `disc_framing_uniform_local_inj_v3` + compact `K_slab_far`
     against `v0ModelOuterSlab`, plus `hFull.cornerChart_imgBall_pairwise_disjoint` against foreign `m ≠ l`).
   - `r2b_exists_childA_tube_radius`: single per-label `ρ_tube : Qv.Q.S.κ → ℝ` (`0 < ρ_tube l ≤ 1/25`)
     simultaneously discharging all central-disc obstacle, capBdy, and neckSlab clearances for BOTH
     `sep.M_A1 l` (allowing `w = 0`!) and `sep.M_B1 l` (for `w.1 1 ≠ 0`!).
3. **Section 3 — Exact `C_opp → M_targ` Outer-Collar Identification & Outer `M_B1` Avoidance**:
   - `r2b_C_opp_collar_eq_Mcap_parSubCap`: identifies `(G.C y_opp).disc.framing (u, w)` on
     `{max (G.r_col y_opp) (1/2) ≤ ‖u‖ ≤ 1}` directly with `M_targ.disc.framing` (`sep.M_A1 l` /
     `sep.M_B1 l`) at `(swarmPuncDiskDiffeo2D u, (ρ_t * w 0, ±8α_t + sgn * ρ_t * w 1))`!
   - `r2b_Mcap_outer_clear_MB1_of_compact_off_zero`: for any compact `K_w ⊆ ClosedD2 \ {0}`, yields
     `r_cl ∈ [1/2, 1)` such that `M_targ.disc.framing '' {p | r_cl ≤ ‖p.1‖ ∧ p.2 ∈ K_w}` is 100%
     disjoint from `⋃ m, Set.range (sep.M_B1 m).disc.core`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Global Body Closedness & Universal Stage-1/Body Obstacle -/

section GlobalObsChildA

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma r2b_isCompact_modelPuncturedTorus4D : IsCompact modelPuncturedTorus4D := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hP_cl : IsClosed torusPunctured2D :=
    isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
       (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  have hDom_cpt : IsCompact (torusPunctured2D ×ˢ (Set.univ : Set ClosedD2)) :=
    hP_cl.isCompact.prod isCompact_univ
  have hMap_cont : Continuous (fun q : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
      torusThickMap q.1.1.1 q.1.2.1 q.2.1) := by
    unfold torusThickMap
    have hθ : Continuous (fun q : (BoundaryS1 × BoundaryS1) × ClosedD2 => (q.1.1 : Euc 2)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have hφ : Continuous (fun q : (BoundaryS1 × BoundaryS1) × ClosedD2 => (q.1.2 : Euc 2)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hv : Continuous (fun q : (BoundaryS1 × BoundaryS1) × ClosedD2 => (q.2 : Euc 2)) :=
      continuous_subtype_val.comp continuous_snd
    have hc1 : Continuous (fun q : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
        1 + (1 / 4 : ℝ) * (q.2 : Euc 2) 0) :=
      continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv))
    have hc2 : Continuous (fun q : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
        1 + (1 / 4 : ℝ) * (q.2 : Euc 2) 1) :=
      continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv))
    exact contDiff_euc2ProdToEuc4.continuous.comp ((hc1.smul hθ).prodMk (hc2.smul hφ))
  exact hDom_cpt.image hMap_cont

/-- Every Stage-2 body branch envelope `(Body.branch y).bodyEnv` is compact. -/
lemma r2b_bodyBranch_isCompact
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    IsCompact (Body.branch y).bodyEnv := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  cases hBy : Body.branch y with
  | embedded E =>
    simpa [Extra05ESub25BodyBranch.bodyEnv] using isCompact_range E.C.disc.framing.continuous
  | punctured Q =>
    have hcl : IsClosed {p : StandardHandle | ∀ j : Fin Q.g, Q.δ j ≤ ‖(p.1 : Euc 2) - Q.u j‖} := by
      have hEq : {p : StandardHandle | ∀ j : Fin Q.g, Q.δ j ≤ ‖(p.1 : Euc 2) - Q.u j‖} =
          ⋂ j : Fin Q.g, {p : StandardHandle | Q.δ j ≤ ‖(p.1 : Euc 2) - Q.u j‖} := by
        ext p; simp
      rw [hEq]
      exact isClosed_iInter fun j =>
        isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
    have hBase_cpt : IsCompact (Q.C.disc.framing '' {p : StandardHandle | ∀ j, Q.δ j ≤ ‖(p.1 : Euc 2) - Q.u j‖}) :=
      hcl.isCompact.image Q.C.disc.framing.continuous
    have hTor_cpt : ∀ j : Fin Q.g, IsCompact (Q.torusMap j '' modelPuncturedTorus4D) := fun j =>
      r2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((Q.htor_cd j).continuousOn.mono (Q.htor_dom j))
    simpa [Extra05ESub25BodyBranch.bodyEnv] using hBase_cpt.union (isCompact_iUnion hTor_cpt)

/-- Unconditional local finiteness of `y ↦ (Body.branch y).bodyEnv` for any `Body : Extra05ESub25BodyData G`. -/
lemma r2b_bodyEnv_lf
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) :
    LocallyFinite fun y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => (Body.branch y).bodyEnv := by
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  have hG_small : ∀ x : Idx,
      HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (G.C x).disc.framing) := by
    intro x
    have h0 : HasControlDiameter r (extra05_r1WhitRadius η_fill)
        (Set.range (extra05E_sub25_initCap sep x).disc.framing) := by
      rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact (sep.hCpar_small k j h).1
      · exact (sep.hCpar_small k j h).2
    exact h0.mono (G.sub x)
  have hBody_diam : ∀ x : Idx,
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Body.branch x).bodyEnv := by
    intro x
    cases hBx : Body.branch x with
    | embedded E =>
      have hW := (hG_small x).mono E.hSub_G
      have hle : ∀ t, extra05_r1WhitRadius η_fill t ≤ extra05E_r1BodyRadius η_fill t := fun t => by
        rw [extra05E_r1Whit_eq_twoThirds_chain3_body η_fill t]
        have hch := chainControlRadius_le_self (extra05E_r1BodyRadius η_fill) (by omega : 1 ≤ 3) t
        have hpos := (chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega)).pos t
        linarith
      simpa [Extra05ESub25BodyBranch.bodyEnv] using hasControlDiameter_mono_radius hle hW
    | punctured Q =>
      have hSub : (Q.C.disc.framing '' {p : StandardHandle | ∀ j, Q.δ j ≤ ‖(p.1 : Euc 2) - Q.u j‖} ∪
          ⋃ j, Q.torusMap j '' modelPuncturedTorus4D) ⊆
          Set.range (G.C x).disc.framing ∪ ⋃ j : Fin Q.g, (Q.T_arm j ∪ Q.S_shell j) :=
        union_subset_union ((Set.image_subset_range _ _).trans Q.hSub_G) (iUnion_mono Q.htor_sub_armShell)
      simpa [Extra05ESub25BodyBranch.bodyEnv] using
        extra05E_sub25_bodyCarrier_small η_fill (hG_small x)
          (fun j => (hG_small (Q.target j)).mono (Q.hT_sub j)) Q.hS_small Q.hCT Q.hTS hSub
  refine extra05E_lf_of_finite_fiber_and_control P.continuous_r P.proper_r
    (fun x : Idx => x.1) (fun k => ?_) (extra05E_stage1_thickening_lf S1) (fun x => ?_) hBody_diam
  · let f : {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
        S1.isParTorus k ((Sum.elim id id i).cast (sep.hG_eq k))} → Idx := fun p => ⟨k, p⟩
    refine (Set.finite_range f).subset ?_
    rintro ⟨k', p⟩ hk'; change k' = k at hk'; subst hk'; exact ⟨p, rfl⟩
  · have hBdy_in_T : (extra05E_sub25_parBdry x).map extra05E_baseAttPt ∈
        (S1.T x.1).stage.toThickened.thickening := by
      rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact (S1.T k).stage.toThickened.basisA_subset j ⟨extra05E_baseAttPt, rfl⟩
      · exact (S1.T k).stage.toThickened.basisB_subset j ⟨extra05E_baseAttPt, rfl⟩
    refine ⟨(extra05E_sub25_parBdry x).map extra05E_baseAttPt, ?_, hBdy_in_T⟩
    cases hBx : Body.branch x with
    | embedded E =>
      exact ⟨extra05E_baseAttPt.1, E.C.disc.agrees_boundary extra05E_baseAttPt⟩
    | punctured Q =>
      refine Or.inl ⟨extra05E_baseAttPt.1, fun j => ?_, Q.C.disc.agrees_boundary extra05E_baseAttPt⟩
      have h1 : ‖(extra05E_baseAttPt.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp extra05E_baseAttPt.2
      have htri := norm_sub_norm_le (extra05E_baseAttPt.1.1 : Euc 2) (Q.u j)
      linarith [Q.hu_in j]

/-- Unconditional closedness of the global Stage-2 body carrier union `⋃ y, (Body.branch y).bodyEnv`. -/
lemma r2b_bodyEnv_union_isClosed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) :
    IsClosed (⋃ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch y).bodyEnv) :=
  (r2b_bodyEnv_lf Body).isClosed_iUnion fun y => (r2b_bodyBranch_isCompact Body y).isClosed

/-- Single `x`-independent closed global obstacle for `ChildA` open-interior avoidance, containing
ALL Stage-1 thickenings, ALL closed `.localFill` balls, ALL outer collars, ALL Stage-2 bodies,
and `stage3WhitneyObstacle P Qv.Q.S.F'`. -/
def r2bChildAGlobalClosedObs
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) : Set M :=
  (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
  (⋃ k₂ : Qv.Q.S.κ, ⋃ j₂ : Fin (S1.C k₂).g,
    match S1.kind k₂ j₂ with
    | .localFill .. =>
        (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂})
    | .parallelTorus .. => ∅) ∪
  (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) ∪
  (⋃ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch y).bodyEnv) ∪
  stage3WhitneyObstacle P Qv.Q.S.F'

lemma r2b_stage1_subset_globalObs
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) (l : Qv.Q.S.κ) :
    (S1.T l).stage.toThickened.thickening ⊆ r2bChildAGlobalClosedObs Qv S1 Body :=
  (Set.subset_iUnion (fun k => (S1.T k).stage.toThickened.thickening) l).trans
    (((subset_union_left.trans subset_union_left).trans subset_union_left).trans subset_union_left)

lemma r2b_body_subset_globalObs
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    (Body.branch y).bodyEnv ⊆ r2bChildAGlobalClosedObs Qv S1 Body :=
  (Set.subset_iUnion (fun z => (Body.branch z).bodyEnv) y).trans
    (subset_union_right.trans subset_union_left)

lemma r2b_extObs_subset_globalObs
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ) :
    SwarmV5Close.v5cStage1ExtObstacle S1 k ⊆ r2bChildAGlobalClosedObs Qv S1 Body := by
  rintro pt ((hFor | hLoc) | (hOwnCol | hForCol))
  · rcases mem_iUnion.mp hFor with ⟨l, hl⟩
    exact r2b_stage1_subset_globalObs Body l.1 hl
  · exact Or.inl (Or.inl (Or.inl (Or.inr hLoc)))
  · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, Set.image_subset_range _ _ hOwnCol⟩)))
  · rcases mem_iUnion.mp hForCol with ⟨l, hl⟩
    exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l.1, hl⟩)))

lemma r2bChildAGlobalClosedObs_isClosed_of_bodyClosed
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G)
    (hBody_cl : IsClosed (⋃ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch y).bodyEnv)) :
    IsClosed (r2bChildAGlobalClosedObs Qv S1 Body) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have h1 : IsClosed (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) :=
    (extra05E_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed
  have h2 : IsClosed (⋃ k₂ : Qv.Q.S.κ, ⋃ j₂ : Fin (S1.C k₂).g,
      match S1.kind k₂ j₂ with
      | .localFill .. =>
          (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂})
      | .parallelTorus .. => ∅) := by
    have hF_cont (k₂ : Qv.Q.S.κ) : Continuous ((S1.B.base k₂).F (S1.ρ k₂)) := by
      have ha_room := S1.B.a_room k₂
      have ha_pos : 0 < S1.B.a k₂ := lt_trans (Qv.Q.bandStart_pos k₂) ha_room.1
      have hPrep_cd : ContDiff ℝ ∞ (preparedThinMap (S1.ρ k₂).1 (S1.B.a k₂)) :=
        (contDiff_affDisc4DInv 0 2).comp
          ((contDiff_thinNormalMap4D (by linarith) (by linarith)).comp (contDiff_affDisc4D 0 2))
      exact (Qv.Q.S.whitney k₂).contMDiff_extMap.continuous.comp hPrep_cd.continuous
    have hPer_cpt (k₂ : Qv.Q.S.κ) (j₂ : Fin (S1.C k₂).g) : IsCompact (match S1.kind k₂ j₂ with
        | .localFill .. => (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂})
        | .parallelTorus .. => ∅) := by
      cases S1.kind k₂ j₂ with
      | parallelTorus => exact isCompact_empty
      | localFill =>
        have hcl : IsClosed {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂} :=
          isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const
        exact (hcl.isCompact.image isEmbedding_handleToEuc4.continuous).image (hF_cont k₂)
    have hSub_k (k₂ : Qv.Q.S.κ) :
        (⋃ j₂ : Fin (S1.C k₂).g, match S1.kind k₂ j₂ with
          | .localFill .. => (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
              ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂})
          | .parallelTorus .. => ∅) ⊆ Set.range (Qv.Q.S.whitney k₂).framing := by
      refine iUnion_subset fun j₂ => ?_
      cases S1.kind k₂ j₂ with
      | parallelTorus => exact empty_subset _
      | localFill =>
        rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
        let s : ℝ := thinNormalScale (S1.ρ k₂).1 (2 * S1.B.a k₂) (2 * ‖(p.1 : Euc 2)‖)
        have hρle1 : (S1.ρ k₂).1 ≤ 1 := (S1.ρ k₂).2.2.trans (S1.B.base k₂).ρmax_le
        have hs0 : 0 ≤ s := le_trans (S1.ρ k₂).2.1.le (thinNormalScale_bounds hρle1 _).1
        have hs1 : s ≤ 1 := (thinNormalScale_bounds hρle1 _).2
        let q : StandardHandle := (p.1, ⟨s • (p.2 : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩)
        refine ⟨q, ?_⟩
        change (Qv.Q.S.whitney k₂).framing q = (Qv.Q.S.whitney k₂).extMap (preparedThinMap (S1.ρ k₂).1 (S1.B.a k₂) (handleToEuc4 p))
        rw [← (Qv.Q.S.whitney k₂).extMap_eq q]
        congr 1
        simp only [preparedThinMap, Function.comp_apply, affDisc4D, affDisc4DInv, thinNormalMap4D,
          handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), q]
        congr 1; ext <;> simp [s, smul_smul]
    exact (Qv.Q.S.whitney_lf.subset hSub_k).isClosed_iUnion fun k₂ =>
      (isCompact_iUnion (hPer_cpt k₂)).isClosed
  have h3 : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) :=
    SwarmV5.swarm_twoRound_isClosed_allOuterCollars Qv
  unfold r2bChildAGlobalClosedObs
  exact (((h1.union h2).union h3).union hBody_cl).union Qv.Q.S.isClosed_obstacleW

lemma r2bChildAGlobalClosedObs_isClosed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) :
    IsClosed (r2bChildAGlobalClosedObs Qv S1 Body) :=
  r2bChildAGlobalClosedObs_isClosed_of_bodyClosed Qv S1 Body (r2b_bodyEnv_union_isClosed Body)

/-- `Set.range (sep.M_A1 l).disc.core` is 100% disjoint from `r2bChildAGlobalClosedObs Qv S1 Body`. -/
lemma r2b_MA1_core_disj_globalObs
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) (l : Qv.Q.S.κ) :
    Disjoint (Set.range (sep.M_A1 l).disc.core) (r2bChildAGlobalClosedObs Qv S1 Body) := by
  refine (((Disjoint.union_right
    (disjoint_iUnion_right.mpr fun k => by
      rw [S1.stage1_thickening_eq k]
      exact Disjoint.union_right
        ((sep.hM1_clear_retBase l k).symm.mono_left subset_union_left)
        (disjoint_iUnion_right.mpr fun j => (sep.hM1_clear_stage1Tor l k j).symm.mono_left subset_union_left))
    (disjoint_iUnion_right.mpr fun k₂ => disjoint_iUnion_right.mpr fun j₂ => by
      cases hk : S1.kind k₂ j₂ with
      | parallelTorus => exact Set.disjoint_empty _
      | localFill =>
        have hnot : ¬ S1.isParTorus k₂ j₂ := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
        exact (sep.hM1_clear_localFill_closed l k₂ j₂ hnot).symm.mono_left subset_union_left)).union_right
    (disjoint_iUnion_right.mpr fun k => sep.hMA1_outerCollar l k)).union_right
    (disjoint_iUnion_right.mpr fun y => by
      cases hBy : Body.branch y with
      | embedded E => exact (E.hRange_clear_MA1 l).symm
      | punctured Q => exact (Q.hBody_clear_MA1 l).symm)).union_right
    ((sep.M_A1 l).disc.disjoint_K.mono_left (sep.M_A1 l).disc.range_core_subset)

/-- `Set.range (sep.M_B1 l).disc.core` is 100% disjoint from `r2bChildAGlobalClosedObs Qv S1 Body`. -/
lemma r2b_MB1_core_disj_globalObs
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) (l : Qv.Q.S.κ) :
    Disjoint (Set.range (sep.M_B1 l).disc.core) (r2bChildAGlobalClosedObs Qv S1 Body) := by
  have hSub_ex : Set.range (sep.M_B1 l).disc.core ⊆ SwarmV5.swarmRound2ExactDualCore Qv l (sep.M_B1 l) :=
    subset_union_right
  refine (((Disjoint.union_right
    (disjoint_iUnion_right.mpr fun k => by
      rw [S1.stage1_thickening_eq k]
      exact Disjoint.union_right
        ((sep.hM1_clear_retBase l k).symm.mono_left subset_union_right)
        (disjoint_iUnion_right.mpr fun j =>
          (sep.hM1_clear_stage1Tor l k j).symm.mono_left (hSub_ex.trans subset_union_right)))
    (disjoint_iUnion_right.mpr fun k₂ => disjoint_iUnion_right.mpr fun j₂ => by
      cases hk : S1.kind k₂ j₂ with
      | parallelTorus => exact Set.disjoint_empty _
      | localFill =>
        have hnot : ¬ S1.isParTorus k₂ j₂ := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
        exact (sep.hM1_clear_localFill_closed l k₂ j₂ hnot).symm.mono_left (hSub_ex.trans subset_union_right))).union_right
    (disjoint_iUnion_right.mpr fun k => sep.validMB1.hOuterCollarCore l k)).union_right
    (disjoint_iUnion_right.mpr fun y => by
      cases hBy : Body.branch y with
      | embedded E => exact (E.hRange_clear_exact l).symm.mono_left hSub_ex
      | punctured Q => exact (Q.hBody_clear_exact l).symm.mono_left hSub_ex)).union_right
    ((sep.M_B1 l).disc.disjoint_K.mono_left (sep.M_B1 l).disc.range_core_subset)

end GlobalObsChildA

/-! ## Section 2: Per-Label Central Normal-Tube Clearance Radius (`r2b_exists_childA_tube_radius`) -/

section CentralTubeClearance

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- Generic compact normal-tube clearance: if `C.disc.core '' K_u` avoids closed `Z_cl`, then
there exists `ρ ∈ (0, 1/4]` such that `C.disc.framing '' {p | p.1 ∈ K_u ∧ ‖p.2‖ ≤ ρ}` avoids `Z_cl`. -/
lemma r2b_smoothCap_tube_disj_closed
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {K_u : Set ClosedD2} (hKu_cpt : IsCompact K_u)
    {Z_cl : Set M} (hZ_cl : IsClosed Z_cl)
    (hDisj : Disjoint (C.disc.core '' K_u) Z_cl) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | p.1 ∈ K_u ∧ ‖(p.2 : Euc 2)‖ ≤ ρ}) Z_cl := by
  let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let K0 : Set StandardHandle := K_u ×ˢ ({z0} : Set ClosedD2)
  have hK0_cpt : IsCompact K0 := hKu_cpt.prod isCompact_singleton
  let U : Set StandardHandle := C.disc.framing ⁻¹' Z_clᶜ
  have hU_open : IsOpen U := hZ_cl.isOpen_compl.preimage C.disc.framing.continuous
  have hK0_U : K0 ⊆ U := by
    rintro ⟨u, w⟩ ⟨hu, hw⟩
    have hw0 : w = z0 := hw
    subst hw0
    exact Set.disjoint_left.mp hDisj ⟨u, hu, rfl⟩
  obtain ⟨δ, hδ0, hδ_sub⟩ := hK0_cpt.exists_thickening_subset_open hU_open hK0_U
  refine ⟨min (δ / 2) (1 / 4), lt_min (half_pos hδ0) (by norm_num), min_le_right _ _, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩ hZ
  have hmem : (u, w) ∈ Metric.thickening δ K0 := by
    refine Metric.mem_thickening_iff.mpr ⟨(u, z0), ⟨hu, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    change dist (w : Euc 2) (0 : Euc 2) < δ
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hw.trans (min_le_left _ _)) (by linarith)
  exact hδ_sub hmem hZ

private lemma r2b_capBdy_subset_bodyThickening
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ) :
    (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
     Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) ⊆
      (Qv.Q.transverseSurface m).body.thickening :=
  union_subset ((Qv.Q.transverseSurface m).body.basisA_subset _)
    ((Qv.Q.transverseSurface m).body.basisB_subset _)

/-- `(sep.M_A1 l).disc.core '' {‖u‖ ≤ 5/8}` clears `v0AllCapBdy Qv` and `⋃ m, exactNeckAndSlab Qv m`. -/
lemma r2b_MA1_inner58_clear_capBdy_and_neckSlab
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) :
    Disjoint ((sep.M_A1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 5 / 8})
      (v0AllCapBdy Qv ∪ ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu58, rfl⟩ (hBdy | hNS)
  · rcases mem_iUnion.mp hBdy with ⟨m, hm⟩
    by_cases hu : ‖(u : Euc 2)‖ < 1 / 2
    · exact Set.disjoint_left.mp (sep.hMA1_inner_clear_capBdy l m) ⟨u, hu, rfl⟩ hm
    · push Not at hu
      have hEq : (sep.M_A1 l).disc.core u = (outCaps.toF3S2.clean.capA l).disc.framing
          (u, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        sep.hMA1_collar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu
      rw [hEq] at hm
      have hB := r2b_capBdy_subset_bodyThickening Qv m hm
      by_cases hml : m = l
      · subst hml
        have hu58' : ‖(u : Euc 2)‖ ≤ 5 / 8 := hu58
        exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body m)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            mem_ball_zero_iff.mpr (show ‖(u : Euc 2)‖ < 1 by linarith), rfl⟩ hB
      · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_foreign_body l m (Ne.symm hml))
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ hB
  · rcases mem_iUnion.mp hNS with ⟨m, hm⟩
    by_cases hu : ‖(u : Euc 2)‖ < 1 / 2
    · exact Set.disjoint_left.mp (sep.hMA1_inner_clear_neckSlab l m) ⟨u, hu, rfl⟩ hm
    · push Not at hu
      have hu58' : ‖(u : Euc 2)‖ ≤ 5 / 8 := hu58
      have hEq : (sep.M_A1 l).disc.core u = (outCaps.toF3S2.clean.capA l).disc.framing
          (u, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        sep.hMA1_collar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu
      rw [hEq] at hm
      exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_exactNeckAndSlab l m)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_ball_zero_iff.mpr (show ‖(u : Euc 2)‖ < 1 by linarith), rfl⟩ hm

/-- `(sep.M_B1 l).disc.core '' {‖u‖ ≤ 5/8}` clears `v0AllCapBdy Qv`. -/
lemma r2b_MB1_inner58_clear_capBdy
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) :
    Disjoint ((sep.M_B1 l).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 5 / 8}) (v0AllCapBdy Qv) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu58, rfl⟩ hBdy
  rcases mem_iUnion.mp hBdy with ⟨m, hm⟩
  by_cases hu : ‖(u : Euc 2)‖ < 1 / 2
  · exact Set.disjoint_left.mp (sep.hMB1_inner_clear_capBdy l m) ⟨u, hu, rfl⟩ hm
  · push Not at hu
    have hEq : (sep.M_B1 l).disc.core u = (outCaps.toF3S2.clean.capB l).disc.framing
        (u, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      (sep.validMB1.hCollar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu).trans
        (outCaps.toF3S2.clean.capB_outer_eq l (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu).symm
    rw [hEq] at hm
    have hB := r2b_capBdy_subset_bodyThickening Qv m hm
    by_cases hml : m = l
    · subst hml
      have hu58' : ‖(u : Euc 2)‖ ≤ 5 / 8 := hu58
      exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body m)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_ball_zero_iff.mpr (show ‖(u : Euc 2)‖ < 1 by linarith), rfl⟩ hB
    · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_foreign_body l m (Ne.symm hml))
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ hB

private lemma r2b_exactNeckAndSlab_subset_imgBall
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ) :
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  rintro _ (⟨u, hu, rfl⟩ | ⟨z, ⟨p, _, rfl⟩, rfl⟩)
  · exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨_, h24 (v0ModelExactNeck_fst_snd hu).2.2.2.2.2, rfl⟩
  · exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩), rfl⟩

private lemma r2b_meridianB_inner58_disj_v0ModelExactNeck (p : StandardHandle)
    (hp : ‖(p.1 : Euc 2)‖ ≤ 5 / 8) :
    swarmModelMeridianB.framing p ∉ v0ModelExactNeck := by
  rintro ⟨u, hu, hEq⟩
  have h1 := (v0ModelExactNeck_fst_snd hu).2.2.1
  have hge := (v0ModelExactNeck_fst_snd hu).2.2.2.1
  have h2 : ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ ≤ (1 + 1 / 32) * (5 / 8) := by
    have hcos := Real.neg_one_le_cos ((p.2 : Euc 2) 1 / 8)
    have hsin := Real.sin_le_one ((p.2 : Euc 2) 1 / 8)
    have hcos1 := Real.cos_le_one ((p.2 : Euc 2) 1 / 8)
    have hsin1 := Real.neg_one_le_sin ((p.2 : Euc 2) 1 / 8)
    have hsn : ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ =
        (1 - (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) * ‖(p.1 : Euc 2)‖ := by
      change ‖euc4SndCLM (swarmMeridianBExt (handleToEuc4 p))‖ = _
      unfold swarmMeridianBExt handleToEuc4
      have hf : euc4FstCLM (euc2ProdToEuc4 (p.1.1, p.2.1)) = p.1.1 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM (euc2ProdToEuc4 (p.1.1, p.2.1)) = p.2.1 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs2 : ∀ a b : Euc 2, euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := fun a b => by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, hs, hs2, norm_smul, Real.norm_of_nonneg (by linarith), norm_swarmDiskShift2D, norm_neg]
    rw [hsn]
    have hcoef : 1 - (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 ≤ 1 + 1 / 32 := by
      linarith
    nlinarith [norm_nonneg (p.1 : Euc 2)]
  dsimp only at hEq
  rw [hEq] at h1
  linarith

private lemma r2b_exactNeckAndSlab_isCompact
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ) :
    IsCompact (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  unfold SwarmV5.swarmRound2ModelExactNeckAndSlab
  have hsc_c : ContinuousOn (Qv.Q.cornerChart m).chart.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
    (OpenChart4D_A4.ofSmoothChart4D (Qv.Q.cornerChart m).chart (Qv.Q.cornerChart m).scale_four).smooth_on.continuousOn
  have hN_cl : IsClosed swarmContractionNeck :=
    isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const
  have hN_cpt : IsCompact ((fun u : SphereS2 => (Qv.Q.cornerChart m).chart.scaledEmbed
      (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) := by
    have hsub : (fun u : SphereS2 => swarmBlendNeckShifted (1 / 16) (u.1, 0)) '' swarmContractionNeck ⊆
        Metric.ball (0 : Euc4) 4 := by
      rintro _ ⟨u, hu, rfl⟩
      exact Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelExactNeck_fst_snd hu).2.2.2.2.2
    have hcont_b : Continuous (fun u : SphereS2 => swarmBlendNeckShifted (1 / 16) (u.1, 0)) :=
      (contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
        (continuous_subtype_val.prodMk continuous_const)
    have hN_eq : (Qv.Q.cornerChart m).chart.scaledEmbed ''
        ((fun u : SphereS2 => swarmBlendNeckShifted (1 / 16) (u.1, 0)) '' swarmContractionNeck) =
        (fun u : SphereS2 => (Qv.Q.cornerChart m).chart.scaledEmbed
          (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck := by
      ext z; simp
    rw [← hN_eq]
    exact (hN_cl.isCompact.image hcont_b).image_of_continuousOn (hsc_c.mono hsub)
  have hS_cl : IsClosed {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const)
  have hS_cpt : IsCompact ((Qv.Q.cornerChart m).chart.scaledEmbed ''
      (swarmModelMeridianB.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})) :=
    (hS_cl.isCompact.image swarmModelMeridianB.framing.continuous).image_of_continuousOn
      (hsc_c.mono (fun _ hz => Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 (Set.image_subset_range _ _ hz))))
  exact hN_cpt.union hS_cpt

/-- For every `l : Qv.Q.S.κ`, there exists `ρ_ns ∈ (0, 1/4]` such that for ALL `u, w : ClosedD2`
with `‖u‖ ≤ 1/2`, `‖w‖ ≤ ρ_ns`, and **`w.1 1 ≠ 0`**, `(sep.M_B1 l).disc.framing (u, w)` avoids
`⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`! -/
theorem r2b_MB1_innerHalf_nonzeroW1_clear_neckSlab
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (hCorner_lf : LocallyFinite fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) :
    ∃ ρ_ns : ℝ, 0 < ρ_ns ∧ ρ_ns ≤ 1 / 4 ∧
      ∀ (u w : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 → ‖(w : Euc 2)‖ ≤ ρ_ns → (w : Euc 2) 1 ≠ 0 →
        (sep.M_B1 l).disc.framing (u, w) ∉
          ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let K_half : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2}
  have hKhalf_cpt : IsCompact K_half :=
    (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  -- Part 1: Foreign `exactNeckAndSlab m` (`m ≠ l`) is closed and disjoint from `M_B1 l`'s core on `K_half`.
  let Z_for : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ l}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1
  have hZfor_cl : IsClosed Z_for :=
    ((hCorner_lf.subset (r2b_exactNeckAndSlab_subset_imgBall Qv)).comp_injective Subtype.val_injective).isClosed_iUnion
      fun m => (r2b_exactNeckAndSlab_isCompact Qv m.1).isClosed
  have hCore_for : Disjoint ((sep.M_B1 l).disc.core '' K_half) Z_for := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hm
    rcases mem_iUnion.mp hm with ⟨⟨m, hml⟩, hmem⟩
    have hu' : ‖(u : Euc 2)‖ ≤ 1 / 2 := hu
    rcases lt_or_eq_of_le hu' with hlt | heq
    · exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab l m) ⟨u, hlt, rfl⟩ hmem
    · have hCol := sep.validMB1.hCollar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) heq.ge
      have hinL : (sep.M_B1 l).disc.core u ∈ (Qv.Q.cornerChart l).chart.imgBall := by
        change (sep.M_B1 l).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ _
        rw [hCol]
        exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
          ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩), rfl⟩
      exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hml)) hinL
        (r2b_exactNeckAndSlab_subset_imgBall Qv m hmem)
  obtain ⟨ρ_for, hρfor0, hρfor_le, hTube_for⟩ :=
    r2b_smoothCap_tube_disj_closed (sep.M_B1 l) hKhalf_cpt hZfor_cl hCore_for
  -- Part 2: Own `v0ModelExactNeck` is compact and disjoint from `M_B1 l`'s core on `K_half`.
  let Z_neck : Set M :=
    (fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
      (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck
  have hZneck_cl : IsClosed Z_neck := by
    have hsc_c : ContinuousOn (Qv.Q.cornerChart l).chart.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
      (OpenChart4D_A4.ofSmoothChart4D (Qv.Q.cornerChart l).chart (Qv.Q.cornerChart l).scale_four).smooth_on.continuousOn
    have hN_cl : IsClosed swarmContractionNeck :=
      isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const
    have hsub : (fun u : SphereS2 => swarmBlendNeckShifted (1 / 16) (u.1, 0)) '' swarmContractionNeck ⊆
        Metric.ball (0 : Euc4) 4 := by
      rintro _ ⟨u, hu, rfl⟩
      exact Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelExactNeck_fst_snd hu).2.2.2.2.2
    have hcont_b : Continuous (fun u : SphereS2 => swarmBlendNeckShifted (1 / 16) (u.1, 0)) :=
      (contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
        (continuous_subtype_val.prodMk continuous_const)
    have hN_eq : (Qv.Q.cornerChart l).chart.scaledEmbed ''
        ((fun u : SphereS2 => swarmBlendNeckShifted (1 / 16) (u.1, 0)) '' swarmContractionNeck) =
        Z_neck := by
      ext z; simp [Z_neck]
    rw [← hN_eq]
    exact ((hN_cl.isCompact.image hcont_b).image_of_continuousOn (hsc_c.mono hsub)).isClosed
  have hCore_neck : Disjoint ((sep.M_B1 l).disc.core '' K_half) Z_neck := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hmem
    have hu' : ‖(u : Euc 2)‖ ≤ 1 / 2 := hu
    rcases lt_or_eq_of_le hu' with hlt | heq
    · exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab l l) ⟨u, hlt, rfl⟩ (Or.inl hmem)
    · rcases hmem with ⟨vS, hvS, hEq⟩
      have hCol := sep.validMB1.hCollar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) heq.ge
      have hEq' : (Qv.Q.cornerChart l).chart.scaledEmbed (swarmBlendNeckShifted (1 / 16) (vS.1, 0)) =
          (sep.M_B1 l).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) := hEq
      rw [hCol] at hEq'
      have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
      have hmod := hInj4 (h24 (v0ModelExactNeck_fst_snd hvS).2.2.2.2.2)
        (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩)) hEq'
      exact r2b_meridianB_inner58_disj_v0ModelExactNeck (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        (by linarith [heq]) ⟨vS, hvS, hmod⟩
  obtain ⟨ρ_neck, hρneck0, hρneck_le, hTube_neck⟩ :=
    r2b_smoothCap_tube_disj_closed (sep.M_B1 l) hKhalf_cpt hZneck_cl hCore_neck
  -- Part 3: Own `v0ModelOuterSlab` cleared by local injectivity `disc_framing_uniform_local_inj_v3` + `K_slab_far`!
  obtain ⟨δ_inj, ε_inj, hδinj0, hεinj0, hεinj_le, hloc_inj⟩ :=
    disc_framing_uniform_local_inj_v3 (sep.M_B1 l).disc
  let K_slab_far : Set (ClosedD2 × StandardHandle) :=
    {q | ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ ‖(q.2.1 : Euc 2)‖ ∧ (q.2.2 : Euc 2) 1 = 0 ∧
      (δ_inj ≤ ‖(q.1 : Euc 2) - (q.2.1 : Euc 2)‖ ∨ ε_inj / 2 ≤ ‖(q.2.2 : Euc 2)‖)}
  have hKsf_cpt : IsCompact K_slab_far :=
    ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
      ((isClosed_le continuous_const (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).norm).inter
        ((isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))) continuous_const).inter
          ((isClosed_le continuous_const
            ((continuous_subtype_val.comp continuous_fst).sub
              (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).norm).union
           (isClosed_le continuous_const
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).norm))))).isCompact
  have hKsf_ne : ∀ q ∈ K_slab_far, (sep.M_B1 l).disc.core q.1 ≠ (sep.M_B1 l).disc.framing q.2 := by
    intro ⟨u, p⟩ ⟨hu, hp1, hp2, hfar⟩ hEq
    rcases lt_or_eq_of_le hu with hlt | heq
    · refine Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab l l) ⟨u, hlt, rfl⟩ ?_
      rw [hEq, sep.validMB1.hCollar l p hp1]
      exact Or.inr ⟨swarmModelMeridianB.framing p, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩
    · have h1 := sep.validMB1.hCollar l (u, ⟨0, mem_closedBall_self zero_le_one⟩) heq.ge
      have h2 := sep.validMB1.hCollar l p hp1
      change (sep.M_B1 l).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _ at hEq
      rw [h1, h2] at hEq
      have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
      have hmod := hInj4 (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩))
        (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩)) hEq
      have hp_eq : (u, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) = p :=
        swarmMeridianB_handle_injective hmod
      have hup : u = p.1 := congrArg Prod.fst hp_eq
      have h0p : (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) = p.2 := congrArg Prod.snd hp_eq
      rcases hfar with hd | hw
      · rw [hup, sub_self, norm_zero] at hd; linarith
      · rw [← h0p] at hw; simp at hw; linarith
  have hρ_sf_ex : ∃ ρ_sf : ℝ, 0 < ρ_sf ∧ ρ_sf ≤ ε_inj / 2 ∧
      ∀ q ∈ K_slab_far, ∀ w : ClosedD2, ‖(w : Euc 2)‖ ≤ ρ_sf →
        (sep.M_B1 l).disc.framing (q.1, w) ≠ (sep.M_B1 l).disc.framing q.2 := by
    by_cases hne : K_slab_far.Nonempty
    · let f : ClosedD2 × StandardHandle → ℝ := fun q => dist ((sep.M_B1 l).disc.core q.1) ((sep.M_B1 l).disc.framing q.2)
      have hf_cont : Continuous f :=
        ((sep.M_B1 l).disc.core.continuous.comp continuous_fst).dist
          ((sep.M_B1 l).disc.framing.continuous.comp continuous_snd)
      obtain ⟨q₀, hq₀, hmin⟩ := hKsf_cpt.exists_isMinOn hne hf_cont.continuousOn
      have hd0 : 0 < f q₀ := dist_pos.mpr (hKsf_ne q₀ hq₀)
      have hUC := CompactSpace.uniformContinuous_of_continuous (sep.M_B1 l).disc.framing.continuous
      rw [Metric.uniformContinuous_iff] at hUC
      obtain ⟨δ, hδ0, hδ⟩ := hUC (f q₀ / 2) (half_pos hd0)
      refine ⟨min (δ / 2) (ε_inj / 2), lt_min (half_pos hδ0) (half_pos hεinj0), min_le_right _ _,
        fun q hq w hw hEq => ?_⟩
      have hdist_p : dist ((q.1, w) : StandardHandle) (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        change dist (w : Euc 2) (0 : Euc 2) < δ
        rw [dist_zero_right]
        exact lt_of_le_of_lt (hw.trans (min_le_left _ _)) (by linarith)
      have hclose := hδ hdist_p
      change dist ((sep.M_B1 l).disc.framing (q.1, w)) ((sep.M_B1 l).disc.core q.1) < f q₀ / 2 at hclose
      rw [hEq, dist_comm] at hclose
      have hle : f q₀ ≤ f q := hmin hq
      linarith
    · exact ⟨ε_inj / 2, half_pos hεinj0, le_rfl, fun q hq => (hne ⟨q, hq⟩).elim⟩
  obtain ⟨ρ_sf, hρsf0, hρsf_le, hsf_disj⟩ := hρ_sf_ex
  let ρ_ns : ℝ := min (min ρ_for ρ_neck) ρ_sf
  have hρns0 : 0 < ρ_ns := lt_min (lt_min hρfor0 hρneck0) hρsf0
  have hρns_le : ρ_ns ≤ 1 / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans hρfor_le
  refine ⟨ρ_ns, hρns0, hρns_le, fun u w hu hw hw1 hmem => ?_⟩
  rcases mem_iUnion.mp hmem with ⟨m, hm⟩
  by_cases hml : m = l
  · subst hml
    rcases hm with hNeck | hSlab
    · exact Set.disjoint_left.mp hTube_neck
        ⟨(u, w), ⟨hu, hw.trans ((min_le_left _ _).trans (min_le_right _ _))⟩, rfl⟩ hNeck
    · rcases hSlab with ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩, hEq⟩
      have hMp : (sep.M_B1 m).disc.framing p = (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
        sep.validMB1.hCollar m p hp1
      rw [← hMp] at hEq
      by_cases hfar : δ_inj ≤ ‖(u : Euc 2) - (p.1 : Euc 2)‖ ∨ ε_inj / 2 ≤ ‖(p.2 : Euc 2)‖
      · exact hsf_disj (u, p) ⟨hu, hp1, hp2, hfar⟩ w (hw.trans (min_le_right _ _)) hEq.symm
      · push Not at hfar
        have hw_lt : ‖(w : Euc 2)‖ < ε_inj := by
          have := hw.trans (min_le_right _ _); linarith [hρsf_le, hεinj0]
        have hp2_lt : ‖(p.2 : Euc 2)‖ < ε_inj := by linarith [hfar.2, hεinj0]
        have hEq_ext : (sep.M_B1 m).disc.extMap (euc2ProdToEuc4 (u.1, w.1)) =
            (sep.M_B1 m).disc.extMap (euc2ProdToEuc4 (p.1.1, p.2.1)) := by
          change (sep.M_B1 m).disc.extMap (handleToEuc4 (u, w)) =
            (sep.M_B1 m).disc.extMap (handleToEuc4 p)
          rw [(sep.M_B1 m).disc.extMap_eq (u, w), (sep.M_B1 m).disc.extMap_eq p]
          exact hEq.symm
        exact hloc_inj u p.1 w.1 p.2.1 hfar.1 hw_lt hp2_lt
          (Or.inr fun hwEq => hw1 (by rw [hwEq]; exact hp2)) hEq_ext
  · exact Set.disjoint_left.mp hTube_for
      ⟨(u, w), ⟨hu, hw.trans ((min_le_left _ _).trans (min_le_left _ _))⟩, rfl⟩
      (mem_iUnion.mpr ⟨⟨m, hml⟩, hm⟩)

/-- **Master Per-Label Central Normal-Tube Clearance Radius (`r2b_exists_childA_tube_radius_gen`)**:
Free-radius version of `r2b_exists_childA_tube_radius`, taking `hBody_cl` directly so
free-radius consumers (such as `R2BChildAPiece2_CapFromModelTaper`) suffer zero `isDefEq` blowup.
Produces a single per-label threshold `ρ_tube : Qv.Q.S.κ → ℝ` (`0 < ρ_tube l ≤ 1/25`) such that:
1. Full-disc `{‖u‖ ≤ 1, ‖w‖ ≤ ρ_tube l}` of BOTH `sep.M_A1 l` and `sep.M_B1 l` clears
   `r2bChildAGlobalClosedObs Qv S1 Body` (ALL Stage-1 thickenings, ALL Stage-2 bodies,
   ALL `v5cStage1ExtObstacle S1 k`, and `stage3WhitneyObstacle P Qv.Q.S.F'`);
2. Inner `{‖u‖ ≤ 5/8, ‖w‖ ≤ ρ_tube l}` of `sep.M_A1 l` clears BOTH `v0AllCapBdy Qv` AND
   `⋃ m, exactNeckAndSlab Qv m` (INCLUDING `w = 0`!);
3. Inner `{‖u‖ ≤ 5/8, ‖w‖ ≤ ρ_tube l}` of `sep.M_B1 l` clears `v0AllCapBdy Qv`, AND
   inner `{‖u‖ ≤ 1/2, ‖w‖ ≤ ρ_tube l, w.1 1 ≠ 0}` of `sep.M_B1 l` clears `⋃ m, exactNeckAndSlab Qv m`! -/
theorem r2b_exists_childA_tube_radius_gen
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G)
    (hBody_cl : IsClosed (⋃ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch y).bodyEnv)) :
    ∃ ρ_tube : Qv.Q.S.κ → ℝ, (∀ l, 0 < ρ_tube l ∧ ρ_tube l ≤ 1 / 25) ∧
      (∀ l, Disjoint ((sep.M_A1 l).disc.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ρ_tube l})
        (r2bChildAGlobalClosedObs Qv S1 Body)) ∧
      (∀ l, Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ρ_tube l})
        (r2bChildAGlobalClosedObs Qv S1 Body)) ∧
      (∀ l, Disjoint ((sep.M_A1 l).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 5 / 8 ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_tube l})
        (v0AllCapBdy Qv ∪ ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
      (∀ l, Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 5 / 8 ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_tube l})
        (v0AllCapBdy Qv)) ∧
      (∀ l (u w : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 → ‖(w : Euc 2)‖ ≤ ρ_tube l → (w : Euc 2) 1 ≠ 0 →
        (sep.M_B1 l).disc.framing (u, w) ∉
          ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hZglob_cl := r2bChildAGlobalClosedObs_isClosed_of_bodyClosed Qv S1 Body hBody_cl
  have hBdy_cl : IsClosed (v0AllCapBdy Qv) := v0AllCapBdy_isClosed Qv
  have hNS_cl : IsClosed (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  let K58 : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 5 / 8}
  have hK58_cpt : IsCompact K58 := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  have hPer (l : Qv.Q.S.κ) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 25 ∧
      Disjoint ((sep.M_A1 l).disc.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ρ})
        (r2bChildAGlobalClosedObs Qv S1 Body) ∧
      Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ρ})
        (r2bChildAGlobalClosedObs Qv S1 Body) ∧
      Disjoint ((sep.M_A1 l).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 5 / 8 ∧ ‖(p.2 : Euc 2)‖ ≤ ρ})
        (v0AllCapBdy Qv ∪ ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∧
      Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 5 / 8 ∧ ‖(p.2 : Euc 2)‖ ≤ ρ})
        (v0AllCapBdy Qv) ∧
      (∀ (u w : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 → ‖(w : Euc 2)‖ ≤ ρ → (w : Euc 2) 1 ≠ 0 →
        (sep.M_B1 l).disc.framing (u, w) ∉
          ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    obtain ⟨ρ1, hρ1_0, _, h1⟩ := r2b_smoothCap_tube_disj_closed (sep.M_A1 l) isCompact_univ hZglob_cl
      (by simpa [Set.image_univ] using r2b_MA1_core_disj_globalObs Body l)
    obtain ⟨ρ2, hρ2_0, _, h2⟩ := r2b_smoothCap_tube_disj_closed (sep.M_B1 l) isCompact_univ hZglob_cl
      (by simpa [Set.image_univ] using r2b_MB1_core_disj_globalObs Body l)
    obtain ⟨ρ3, hρ3_0, _, h3⟩ := r2b_smoothCap_tube_disj_closed (sep.M_A1 l) hK58_cpt (hBdy_cl.union hNS_cl)
      (r2b_MA1_inner58_clear_capBdy_and_neckSlab sep l)
    obtain ⟨ρ4, hρ4_0, _, h4⟩ := r2b_smoothCap_tube_disj_closed (sep.M_B1 l) hK58_cpt hBdy_cl
      (r2b_MB1_inner58_clear_capBdy sep l)
    obtain ⟨ρ5, hρ5_0, _, h5⟩ := r2b_MB1_innerHalf_nonzeroW1_clear_neckSlab Qv hLift
      hFull.cornerChart_imgBall_pairwise_disjoint hFull.cornerChart_lf sep l
    let ρ : ℝ := min (min (min ρ1 ρ2) (min ρ3 ρ4)) (min ρ5 (1 / 25))
    have hρ0 : 0 < ρ := lt_min (lt_min (lt_min hρ1_0 hρ2_0) (lt_min hρ3_0 hρ4_0)) (lt_min hρ5_0 (by norm_num))
    refine ⟨ρ, hρ0, (min_le_right _ _).trans (min_le_right _ _), ?_, ?_, ?_, ?_, ?_⟩
    · exact h1.mono_left (Set.image_mono fun (p : StandardHandle) (hp : ‖(p.2 : Euc 2)‖ ≤ ρ) =>
        show p.1 ∈ (Set.univ : Set ClosedD2) ∧ ‖(p.2 : Euc 2)‖ ≤ ρ1 from
          ⟨trivial, hp.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))⟩)
    · exact h2.mono_left (Set.image_mono fun (p : StandardHandle) (hp : ‖(p.2 : Euc 2)‖ ≤ ρ) =>
        show p.1 ∈ (Set.univ : Set ClosedD2) ∧ ‖(p.2 : Euc 2)‖ ≤ ρ2 from
          ⟨trivial, hp.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))⟩)
    · exact h3.mono_left (Set.image_mono fun (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ ≤ 5 / 8 ∧ ‖(p.2 : Euc 2)‖ ≤ ρ) =>
        show p.1 ∈ K58 ∧ ‖(p.2 : Euc 2)‖ ≤ ρ3 from
          ⟨hp.1, hp.2.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))⟩)
    · exact h4.mono_left (Set.image_mono fun (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ ≤ 5 / 8 ∧ ‖(p.2 : Euc 2)‖ ≤ ρ) =>
        show p.1 ∈ K58 ∧ ‖(p.2 : Euc 2)‖ ≤ ρ4 from
          ⟨hp.1, hp.2.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))⟩)
    · exact fun u w hu hw hw1 =>
        h5 u w hu (hw.trans ((min_le_right _ _).trans (min_le_left _ _))) hw1
  choose ρ_tube hρ0 hρle hA_g hB_g hA_bn hB_b hB_ns using hPer
  exact ⟨ρ_tube, fun l => ⟨hρ0 l, hρle l⟩, hA_g, hB_g, hA_bn, hB_b, hB_ns⟩

theorem r2b_exists_childA_tube_radius
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) :
    ∃ ρ_tube : Qv.Q.S.κ → ℝ, (∀ l, 0 < ρ_tube l ∧ ρ_tube l ≤ 1 / 25) ∧
      (∀ l, Disjoint ((sep.M_A1 l).disc.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ρ_tube l})
        (r2bChildAGlobalClosedObs Qv S1 Body)) ∧
      (∀ l, Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ρ_tube l})
        (r2bChildAGlobalClosedObs Qv S1 Body)) ∧
      (∀ l, Disjoint ((sep.M_A1 l).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 5 / 8 ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_tube l})
        (v0AllCapBdy Qv ∪ ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
      (∀ l, Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 5 / 8 ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_tube l})
        (v0AllCapBdy Qv)) ∧
      (∀ l (u w : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 → ‖(w : Euc 2)‖ ≤ ρ_tube l → (w : Euc 2) 1 ≠ 0 →
        (sep.M_B1 l).disc.framing (u, w) ∉
          ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
  r2b_exists_childA_tube_radius_gen Qv hLift hFull S1 sep Body (r2b_bodyEnv_union_isClosed Body)

end CentralTubeClearance

/-! ## Section 3: Exact `C_opp → M_targ` Outer-Collar Bridge & Outer `M_B1` Avoidance -/

section CollarBridgeAndOuterMB1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact outer-collar identification of `(G.C y_opp).disc.framing` on `{max (G.r_col y_opp) (1/2) ≤ ‖u‖}`
with `(sep.M_A1 l).swarmParSubCap` (when `y_opp` is an A-branch) or `(sep.M_B1 l).swarmParSubCap`
(when `y_opp` is a B-branch)! -/
theorem r2b_C_opp_collar_eq_Mcap_parSubCap
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (y_opp : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (p : StandardHandle)
    (hp_rcol : G.r_col y_opp ≤ ‖(p.1 : Euc 2)‖) (hp_half : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
    let j' := (Sum.elim id id y_opp.2.1).cast (sep.hG_eq y_opp.1)
    let l := S1.parTorusLabel y_opp.1 j' y_opp.2.2
    let sgn := S1.parTorusSgn y_opp.1 j' y_opp.2.2
    let hb := S1.parTorus_bounds y_opp.1 j' y_opp.2.2
    (G.C y_opp).disc.framing p =
      if y_opp.2.1.isRight then
        ((sep.M_B1 l).swarmParSubCap sgn (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2).disc.framing p
      else
        ((sep.M_A1 l).swarmParSubCap sgn (extra05E_abs_eight_le_half hb.1) hb.2.1 hb.2.2).disc.framing p := by
  have hPar_eq : ∀ {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
      (C₁ C₂ : SmoothCap4D b)
      (hCol : ∀ q : StandardHandle, (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ → C₁.disc.framing q = C₂.disc.framing q)
      (sgn : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      (C₁.swarmParSubCap sgn ho hρ0 hρ).disc.framing p =
        (C₂.swarmParSubCap sgn ho hρ0 hρ).disc.framing p := by
    intro K_obs b C₁ C₂ hCol sgn o ρ ho hρ0 hρ
    let sgnρ : ℝ := if sgn then -ρ else ρ
    let q : StandardHandle :=
      (⟨swarmPuncDiskDiffeo2D.toEquiv p.1.1, by
          rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp p.1.2⟩,
       ⟨WithLp.toLp 2 ![ρ * (p.2 : Euc 2) 0, o + sgnρ * (p.2 : Euc 2) 1], by
          rw [mem_closedBall_zero_iff]
          have hw := mem_closedBall_zero_iff.mp p.2.2
          have hw0 : |(p.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans hw
          have hw1 : |(p.2 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans hw
          have h0 : |ρ * (p.2 : Euc 2) 0| ≤ 1 / 32 := by rw [abs_mul, abs_of_pos hρ0]; nlinarith
          have hsgn : |sgnρ| = ρ := by dsimp only [sgnρ]; cases sgn <;> simp [abs_of_pos hρ0]
          have h1 : |o + sgnρ * (p.2 : Euc 2) 1| ≤ 1 / 2 + 1 / 32 := by
            have := abs_add_le o (sgnρ * (p.2 : Euc 2) 1); rw [abs_mul, hsgn] at this; nlinarith
          have hsq : ‖(WithLp.toLp 2 ![ρ * (p.2 : Euc 2) 0, o + sgnρ * (p.2 : Euc 2) 1] : Euc 2)‖ ^ 2 ≤ 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
            nlinarith [abs_nonneg (ρ * (p.2 : Euc 2) 0), abs_nonneg (o + sgnρ * (p.2 : Euc 2) 1)]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![ρ * (p.2 : Euc 2) 0, o + sgnρ * (p.2 : Euc 2) 1] : Euc 2)]⟩)
    have hq_ge : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := by
      change (1 / 2 : ℝ) ≤ ‖swarmPuncDiskDiffeo2D.toEquiv p.1.1‖
      rwa [norm_swarmPuncDiskDiffeo2D]
    exact hCol q hq_ge
  rcases y_opp with ⟨k, ⟨j | j, hpar⟩⟩
  · simp only [Sum.isRight, Bool.false_eq_true, ↓reduceIte]
    have hG := G.collar ⟨k, ⟨.inl j, hpar⟩⟩ p hp_rcol
    have hC := (sep.hCpar_collar k j hpar p hp_half).1
    exact hG.trans (hC.trans (hPar_eq (outCaps.toF3S2.clean.capA _) (sep.M_A1 _)
      (fun q hq => (sep.hMA1_collar _ q hq).symm) _ _ _ _))
  · simp only [Sum.isRight, ↓reduceIte]
    have hG := G.collar ⟨k, ⟨.inr j, hpar⟩⟩ p hp_rcol
    have hC := (sep.hCpar_collar k j hpar p hp_half).2
    exact hG.trans (hC.trans (hPar_eq (outCaps.toF3S2.clean.capB _) (sep.M_B1 _)
      (fun q hq => (outCaps.toF3S2.clean.capB_outer_eq _ q hq).trans (sep.validMB1.hCollar _ q hq).symm) _ _ _ _))

set_option maxHeartbeats 400000 in
/-- For any compact `K_w ⊆ ClosedD2 \ {0}` (nonzero normal coordinates), there exists `r_cl ∈ [1/2, 1)`
such that BOTH `(sep.M_A1 l).disc.framing '' {p | r_cl ≤ ‖p.1‖ ∧ p.2 ∈ K_w}` AND
`(sep.M_B1 l).disc.framing '' {p | r_cl ≤ ‖p.1‖ ∧ p.2 ∈ K_w}` are 100% disjoint from
`⋃ m, Set.range (sep.M_B1 m).disc.core`! -/
theorem r2b_Mcap_outer_clear_MB1_of_compact_off_zero
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) {K_w : Set ClosedD2} (hKw_cpt : IsCompact K_w)
    (hKw_nz : ∀ w ∈ K_w, (w : Euc 2) ≠ 0) :
    ∃ r_cl : ℝ, 1 / 2 ≤ r_cl ∧ r_cl < 1 ∧
      Disjoint ((sep.M_A1 l).disc.framing '' {p : StandardHandle | r_cl ≤ ‖(p.1 : Euc 2)‖ ∧ p.2 ∈ K_w})
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) ∧
      Disjoint ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_cl ≤ ‖(p.1 : Euc 2)‖ ∧ p.2 ∈ K_w})
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  let Z_MB : Set M := ⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core
  have hZMB_cl : IsClosed Z_MB :=
    ((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
      fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed
  let K_att : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ p.2 ∈ K_w}
  have hKatt_cpt : IsCompact K_att :=
    ((isClosed_eq continuous_subtype_val.norm continuous_const).isCompact).prod hKw_cpt
  -- Helper: at `‖p.1‖ = 1` with `p.2 ∈ K_w`, both `M_A1 l` and `M_B1 l` miss `Z_MB`!
  have hBdy_disj_A : ∀ p ∈ K_att, (sep.M_A1 l).disc.framing p ∉ Z_MB := by
    intro p ⟨hp1, _⟩ hmem
    rcases mem_iUnion.mp hmem with ⟨m, v, hvEq⟩
    by_cases hv : ‖(v : Euc 2)‖ < 1 / 2
    · refine Set.disjoint_left.mp (sep.hMB1_inner_clear_capBdy m l) ⟨v, hv, rfl⟩ ?_
      rw [hvEq]
      exact Or.inl ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, ((sep.M_A1 l).disc.agrees_boundary _).symm⟩
    · push Not at hv
      have hA_col : (sep.M_A1 l).disc.framing p = (outCaps.toF3S2.clean.capA l).disc.framing p :=
        sep.hMA1_collar l p (by linarith)
      have hB_col : (sep.M_B1 m).disc.core v = (outCaps.toF3S2.clean.capB m).disc.framing
          (v, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        (sep.validMB1.hCollar m (v, ⟨0, mem_closedBall_self zero_le_one⟩) hv).trans
          (outCaps.toF3S2.clean.capB_outer_eq m (v, ⟨0, mem_closedBall_self zero_le_one⟩) hv).symm
      rw [hA_col, hB_col] at hvEq
      by_cases hml : m = l
      · subst hml
        exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB m)
          ⟨p, show (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ by linarith, rfl⟩
          ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), hvEq⟩
      · have hB_img : (outCaps.toF3S2.clean.capB m).disc.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩) ∈
            (Qv.Q.cornerChart m).chart.imgBall := by
          rw [outCaps.toF3S2.clean.capB_outer_eq m (v, ⟨0, mem_closedBall_self zero_le_one⟩) hv]
          exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
            ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩), rfl⟩
        have hA_img : (outCaps.toF3S2.clean.capA l).disc.framing p ∈ (Qv.Q.cornerChart l).chart.imgBall :=
          outCaps.toF3S2.capA_outer_mem_imgBall l p (by linarith)
        have hB_img' : (outCaps.toF3S2.clean.capA l).disc.framing p ∈ (Qv.Q.cornerChart m).chart.imgBall :=
          hvEq ▸ hB_img
        exact Set.disjoint_left.mp (hCorner_pw hml) hB_img' hA_img
  have hBdy_disj_B : ∀ p ∈ K_att, (sep.M_B1 l).disc.framing p ∉ Z_MB := by
    intro p ⟨hp1, hp2⟩ hmem
    rcases mem_iUnion.mp hmem with ⟨m, v, hvEq⟩
    by_cases hv : ‖(v : Euc 2)‖ < 1 / 2
    · refine Set.disjoint_left.mp (sep.hMB1_inner_clear_capBdy m l) ⟨v, hv, rfl⟩ ?_
      rw [hvEq]
      exact Or.inr ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, ((sep.M_B1 l).disc.agrees_boundary _).symm⟩
    · push Not at hv
      have hL := sep.validMB1.hCollar l p (by linarith)
      have hM := sep.validMB1.hCollar m (v, ⟨0, mem_closedBall_self zero_le_one⟩) hv
      change (sep.M_B1 m).disc.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩) = _ at hvEq
      rw [hL, hM] at hvEq
      by_cases hml : m = l
      · subst hml
        have hInj4 := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
        have hmod := hInj4 (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩))
          (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩)) hvEq
        have hpeq := swarmMeridianB_handle_injective hmod
        have hw0 : (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) = p.2 := congrArg Prod.snd hpeq
        exact hKw_nz p.2 hp2 (congrArg Subtype.val hw0.symm)
      · have hB_img1 : (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing
            (v, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ (Qv.Q.cornerChart m).chart.imgBall :=
          (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
            ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩), rfl⟩
        have hB_img2 : (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing p) ∈
            (Qv.Q.cornerChart l).chart.imgBall :=
          (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
            ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩), rfl⟩
        rw [hvEq] at hB_img1
        exact Set.disjoint_left.mp (hCorner_pw hml) hB_img1 hB_img2
  let U : Set StandardHandle := ((sep.M_A1 l).disc.framing ⁻¹' Z_MBᶜ) ∩ ((sep.M_B1 l).disc.framing ⁻¹' Z_MBᶜ)
  have hU_open : IsOpen U :=
    (hZMB_cl.isOpen_compl.preimage (sep.M_A1 l).disc.framing.continuous).inter
      (hZMB_cl.isOpen_compl.preimage (sep.M_B1 l).disc.framing.continuous)
  have hKatt_U : K_att ⊆ U := fun p hp => ⟨hBdy_disj_A p hp, hBdy_disj_B p hp⟩
  obtain ⟨δ, hδ0, hδ_sub⟩ := hKatt_cpt.exists_thickening_subset_open hU_open hKatt_U
  let r_cl : ℝ := max (1 / 2) (1 - δ / 2)
  have hrcl_ge : 1 / 2 ≤ r_cl := le_max_left _ _
  have hrcl_lt1 : r_cl < 1 := max_lt (by norm_num) (by linarith)
  have hmem_U : ∀ p : StandardHandle, r_cl ≤ ‖(p.1 : Euc 2)‖ → p.2 ∈ K_w → p ∈ U := fun p hp1 hp2 => by
    have hp_pos : 0 < ‖(p.1 : Euc 2)‖ := by linarith
    let u1 : ClosedD2 := ⟨‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le),
        inv_mul_cancel₀ hp_pos.ne']⟩
    have hu1_n : ‖(u1 : Euc 2)‖ = 1 := by
      change ‖‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2)‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
    refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨(u1, p.2), ⟨hu1_n, hp2⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    change dist (p.1 : Euc 2) (‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2)) < δ
    rw [dist_eq_norm]
    have hsub : (p.1 : Euc 2) - ‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2) =
        (1 - ‖(p.1 : Euc 2)‖⁻¹) • (p.1 : Euc 2) := by rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have hle1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hinv_ge : 1 ≤ ‖(p.1 : Euc 2)‖⁻¹ := one_le_inv₀ hp_pos |>.mpr hle1
    rw [abs_of_nonpos (by linarith)]
    have hmul : (‖(p.1 : Euc 2)‖⁻¹ - 1) * ‖(p.1 : Euc 2)‖ = 1 - ‖(p.1 : Euc 2)‖ := by
      rw [sub_mul, inv_mul_cancel₀ hp_pos.ne', one_mul]
    rw [show -(1 - ‖(p.1 : Euc 2)‖⁻¹) * ‖(p.1 : Euc 2)‖ = 1 - ‖(p.1 : Euc 2)‖ by linarith [hmul]]
    have hge_del : 1 - δ / 2 ≤ ‖(p.1 : Euc 2)‖ := (le_max_right _ _).trans hp1
    linarith
  refine ⟨r_cl, hrcl_ge, hrcl_lt1, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩ hZ; exact (hmem_U p hp1 hp2).1 hZ
  · rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩ hZ; exact (hmem_U p hp1 hp2).2 hZ

end CollarBridgeAndOuterMB1

#print axioms Poincare4DModern.Core.r2b_bodyEnv_lf
#print axioms Poincare4DModern.Core.r2b_bodyEnv_union_isClosed
#print axioms Poincare4DModern.Core.r2bChildAGlobalClosedObs_isClosed_of_bodyClosed
#print axioms Poincare4DModern.Core.r2bChildAGlobalClosedObs_isClosed
#print axioms Poincare4DModern.Core.r2b_MA1_core_disj_globalObs
#print axioms Poincare4DModern.Core.r2b_MB1_core_disj_globalObs
#print axioms Poincare4DModern.Core.r2b_MB1_innerHalf_nonzeroW1_clear_neckSlab
#print axioms Poincare4DModern.Core.r2b_exists_childA_tube_radius_gen
#print axioms Poincare4DModern.Core.r2b_exists_childA_tube_radius
#print axioms Poincare4DModern.Core.r2b_C_opp_collar_eq_Mcap_parSubCap
#print axioms Poincare4DModern.Core.r2b_Mcap_outer_clear_MB1_of_compact_off_zero

end Poincare4DModern.Core
