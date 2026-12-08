import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_04B2_SingleLabelClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_01_ConcreteSub25Assembly4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Final Closure Module (`Sub24Neck_CloseSub24_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_CloseSub24_4D`)

Completes the unconditional closure of Pillar 1A Frontier #3 `Sub2.4` (`22/24 → 23/24` cells!)
using the two-pass body-preserving collar repair over `sub24NeckNarrowShellUnion Qv` (`01A..04B2`):
1. **Pass 1** (`04A.sub24Neck_pass1_clear_dpBoxes`): clears all `dp.dpBox p (2 * dp.r_p p)` inside
   `Shell(3/10)` while preserving `s24cBaseObs Qv narrowShell`.
2. **Pass 2** (`Finset.induction` over locally finite labels meeting `K_32` via `04B2.sub24Neck_clear_one_label`):
   clears every `(P_box l ∪ T_out l)` inside `Shell(2/5)` while shrinking incident double-point
   4-boxes along `R_of done p ∈ {2 * r_p, (3/2) * r_p, r_p}` (even for self-double-points!) and
   carrying `K_far` inside `K_other`, leaving `f_fin` completely disjoint from
   `s24cBaseObs Qv narrowShell ∪ cdx24BodyClearResidual T.S1`!
3. **Exact Separation & Frozen `hP1A_v3` Closure**:
   - `sub24Neck_exact_sep_uncond`: unconditionally constructs `Extra05Round1SeparatedCapsV2`.
   - `sub24Neck_hP1A_v3_of_sub25V3_uncond`: `V0Sub2_5_Stage2GropeResolution_V3 → Poincare4DModern.Core.hP1A_v3`.
   - `sub24Neck_hP1A_v3_of_sub25ConcreteSpec_uncond`: polymorphic 3-hypothesis `Sub2.5` → `hP1A_v3`.
   - `sub24Neck_hP1A_v3_of_outCorThreeConcrete_uncond`: concrete 3-hypothesis `Sub2.5` at
     `sub25SealOutCorSpec` → untouched frozen `Poincare4DModern.Core.hP1A_v3` (plugs directly into
     `Poincare4DModern.Final.poincare_4d_topological_of_one_pillar_hP1A_SwarmV13`!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section ShellBudgetAndRepair

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma sub24Neck_hop_eta {η_fill : ControlRadius} {p₀ a b : M} {c : ℝ} {S : Set M}
    (hc : c ≤ 2 / 5)
    (ha : dist (r p₀) (r a) < c * extra05_r1SlabClearRadius η_fill (r p₀))
    (haS : a ∈ S) (hbS : b ∈ S)
    (hS : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) S) :
    dist (r p₀) (r b) < (c + 1 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀) := by
  have hR : 0 < extra05_r1SlabClearRadius η_fill (r p₀) := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hη : extra05_r1SlabClearRadius η_fill (r a) < (1 + c / 12) * extra05_r1SlabClearRadius η_fill (r p₀) :=
    s24c_r1SlabClear_le_of_shell ha
  have hd : dist (r a) (r b) < extra05_r1SlabClearRadius η_fill (r a) / 144 := by
    have h := (hS a haS b hbS).trans_le (sub24_twoRoundEta_le_preSlab2 η_fill (r a))
    rwa [s24c_r1PreSlab2_eq_div] at h
  have htri := dist_triangle (r p₀) (r a) (r b)
  nlinarith

private lemma sub24Neck_hop_sph {η_fill : ControlRadius} {p₀ a b : M} {c : ℝ} {S : Set M}
    (hc : c ≤ 2 / 5)
    (ha : dist (r p₀) (r a) < c * extra05_r1SlabClearRadius η_fill (r p₀))
    (haS : a ∈ S) (hbS : b ∈ S)
    (hS : HasControlDiameter r (chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 (by omega)) S) :
    dist (r p₀) (r b) < (c + 2 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀) := by
  have hR : 0 < extra05_r1SlabClearRadius η_fill (r p₀) := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hη : extra05_r1SlabClearRadius η_fill (r a) < (1 + c / 12) * extra05_r1SlabClearRadius η_fill (r p₀) :=
    s24c_r1SlabClear_le_of_shell ha
  have hd : dist (r a) (r b) < extra05_r1SlabClearRadius η_fill (r a) / 96 := by
    have h := hS a haS b hbS
    rwa [s24c_r1SphRadius_eq_div] at h
  have htri := dist_triangle (r p₀) (r a) (r b)
  nlinarith

private lemma sub24Neck_label_shell_budget
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (T : Sub24NeckTrappedStage1 η_fill Qv hLift outCaps probe ownProbe ε)
    (l : Qv.Q.S.κ) {p₀ y₁ : M}
    (hy₁ : y₁ ∈ sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + 2 * T.env.δ_box l) (2 * T.env.θ_box l) ∪
      sub24NeckTout Qv l (T.env.r_W l) (T.env.a_band l) (sub24NeckAOut Qv T.env.dp T.env.δ_box l))
    (hy₁_sh : dist (r p₀) (r y₁) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    Set.range (Qv.Q.S.whitney l).framing ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} ∧
    sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + 2 * T.env.δ_box l) (2 * T.env.θ_box l) ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} ∧
    Set.range (T.sph l).sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  have hR : 0 < extra05_r1SlabClearRadius η_fill (r p₀) := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hPiece_le : ∀ t : HalfLine, stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      stage4TwoRoundEta_v4 η_fill t := fun t => by
    rw [stage4PieceRadius_eq_div_A3]
    have hlt := stage4TargetRadius_lt_etaFill_A3 (stage4TwoRoundEta_v4 η_fill) t
    linarith [(stage4TwoRoundEta_v4 η_fill).pos t]
  have hW_sm : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (Set.range (Qv.Q.S.whitney l).framing) :=
    hasControlDiameter_mono_radius hPiece_le (Qv.Q.S.whitney_small l)
  have hC_sm : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (Qv.Q.cornerChart l).chart.imgBall :=
    hasControlDiameter_mono_radius hPiece_le (Qv.Q.cornerChart l).imgBall_small
  have hSph_sm : HasControlDiameter r (chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 (by omega))
      (Set.range (T.sph l).sphere.core) := (T.sph l).small.mono (T.sph l).sphere.range_core_subset
  have hr0_l : 0 < T.env.r_ext l := cliffR0_pos.trans (T.env.hrgt l)
  let y_q : M := discCoreMap4D (Qv.Q.S.whitney l) ((T.env.D_ext l).φ 0)
  have hyq_W : y_q ∈ Set.range (Qv.Q.S.whitney l).framing := by
    have h0D : (T.env.D_ext l).φ 0 ∈ ClosedD2 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (7 / 16 : ℝ) ≤ 1)
        (T.env.hD_sub l ⟨0, mem_closedBall_self zero_le_one, rfl⟩))
    exact (Qv.Q.S.whitney l).range_core_subset ⟨⟨_, h0D⟩, (discCoreMap4D_eq_core _ ⟨_, h0D⟩).symm⟩
  have hyq_C : y_q ∈ (Qv.Q.cornerChart l).chart.imgBall := by
    dsimp only [y_q]
    rw [T.env.hParam l 0 (mem_closedBall_self zero_le_one)]
    exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
      ⟨sub24NeckQuarterPt (T.env.r_ext l) 0,
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          (sub24NeckQuarterPt_props hr0_l (T.env.hrle l) (by simp)).2.1), rfl⟩
  let y_h : M := (T.sph l).sphere.core swarmContractionHitPole
  have hyh_sph : y_h ∈ Set.range (T.sph l).sphere.core := ⟨swarmContractionHitPole, rfl⟩
  have hyh_W : y_h ∈ Set.range (Qv.Q.S.whitney l).framing :=
    (Qv.Q.S.whitney l).range_core_subset ⟨(T.sph l).x_hit, (T.sph l).hit_eq.symm⟩
  rcases hy₁ with hy₁P | hy₁T
  · have hy₁C : y₁ ∈ (Qv.Q.cornerChart l).chart.imgBall := T.env.hPbig_img l hy₁P
    have hyq_sh : dist (r p₀) (r y_q) < (36 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀) := by
      have h := sub24Neck_hop_eta (by norm_num) hy₁_sh hy₁C hyq_C hC_sm; linarith
    have hyh_sh : dist (r p₀) (r y_h) < (37 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀) := by
      have h := sub24Neck_hop_eta (by norm_num) hyq_sh hyq_W hyh_W hW_sm; linarith
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · have h := sub24Neck_hop_eta (by norm_num) hyq_sh hyq_W hy hW_sm; change dist _ _ < _; linarith
    · have h := sub24Neck_hop_eta (by norm_num) hy₁_sh hy₁C (T.env.hPbig_img l hy) hC_sm; change dist _ _ < _; linarith
    · have h := sub24Neck_hop_sph (by norm_num) hyh_sh hyh_sph hy hSph_sm; change dist _ _ < _; linarith
  · have hy₁W : y₁ ∈ Set.range (Qv.Q.S.whitney l).framing := T.env.tout_sub_whitney l hy₁T
    have hyq_sh : dist (r p₀) (r y_q) < (36 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀) := by
      have h := sub24Neck_hop_eta (by norm_num) hy₁_sh hy₁W hyq_W hW_sm; linarith
    have hyh_sh : dist (r p₀) (r y_h) < (36 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀) := by
      have h := sub24Neck_hop_eta (by norm_num) hy₁_sh hy₁W hyh_W hW_sm; linarith
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · have h := sub24Neck_hop_eta (by norm_num) hy₁_sh hy₁W hy hW_sm; change dist _ _ < _; linarith
    · have h := sub24Neck_hop_eta (by norm_num) hyq_sh hyq_C (T.env.hPbig_img l hy) hC_sm; change dist _ _ < _; linarith
    · have h := sub24Neck_hop_sph (by norm_num) hyh_sh hyh_sph hy hSph_sm; change dist _ _ < _; linarith

set_option maxHeartbeats 1600000 in
/-- **Two-Pass Body-Preserving Collar Repair (`sub24Neck_repair_one_collar`)**:
Repairs any raw collar fill `B.f_raw i` inside `Shell(2/5)` so that it avoids BOTH
`s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv)` AND `cdx24BodyClearResidual T.S1`! -/
theorem sub24Neck_repair_one_collar
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (T : Sub24NeckTrappedStage1 η_fill Qv hLift outCaps probe ownProbe ε_s1)
    {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps T.S1 Z_slab}
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps T.S1 Z_slab C0) (i : B.Idx) :
    ∃ f : Euc 2 → M, ContinuousOn f parabLens2D ∧
      (∀ q ∈ parabLensBdry2D, f q = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0])) ∧
      Disjoint (f '' parabLens2D) (s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv)) ∧
      Disjoint (f '' parabLens2D) (cdx24BodyClearResidual T.S1) ∧
      (∀ q ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f q)) <
          (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := by
  classical
  let env := T.env
  let dp := env.dp
  let p₀ := (sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR0 : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  -- Pass 1: Clear all double-point 4-boxes `dpBox p (2 * r_p p)` inside `Shell(3/10)`
  obtain ⟨f₀, hf₀_cont, hf₀_bdry, hf₀_disj, hf₀_shell⟩ :=
    sub24Neck_pass1_clear_dpBoxes Qv hLift hFull outCaps probe ownProbe T B i
  -- Compact shell `K_32` and finite active label set `L_fin`
  let K_32 : Set M := {y : M | dist (r p₀) (r y) ≤ (32 / 100 : ℝ) * R}
  have hK32_cpt : IsCompact K_32 := by
    have hsub : ((↑) : HalfLine → ℝ) '' Metric.closedBall (r p₀) ((32 / 100 : ℝ) * R) =
        Set.Ici (0 : ℝ) ∩ Metric.closedBall ((r p₀) : ℝ) ((32 / 100 : ℝ) * R) := by
      ext z; constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨s.2, hs⟩
      · rintro ⟨hz0, hzB⟩; exact ⟨⟨z, hz0⟩, hzB, rfl⟩
    have hBall_cpt : IsCompact (Metric.closedBall (r p₀) ((32 / 100 : ℝ) * R)) :=
      Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
        (hsub ▸ (isCompact_closedBall ((r p₀) : ℝ) ((32 / 100 : ℝ) * R)).inter_left isClosed_Ici)
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    have hPre := (isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩).isCompact_preimage hBall_cpt
    exact hPre.of_isClosed_subset (isClosed_le (continuous_const.dist P.continuous_r) continuous_const)
      fun y hy => by rw [Set.mem_preimage, Metric.mem_closedBall, dist_comm]; exact hy
  let P_box (k : Qv.Q.S.κ) : Set M := sub24NeckPolarBoxAt Qv k (cliffR0 ^ 2 + env.δ_box k) (env.θ_box k)
  let P_big (k : Qv.Q.S.κ) : Set M := sub24NeckPolarBoxAt Qv k (cliffR0 ^ 2 + 2 * env.δ_box k) (2 * env.θ_box k)
  let T_out (k : Qv.Q.S.κ) : Set M := sub24NeckTout Qv k (env.r_W k) (env.a_band k) (sub24NeckAOut Qv dp env.δ_box k)
  have hPbox_sub_big : ∀ k, P_box k ⊆ P_big k := fun k _ ⟨z, hz, hEq⟩ =>
    ⟨z, ⟨hz.1, by linarith [hz.2.1, env.hδ0 k], by linarith [hz.2.2, env.hθ0 k]⟩, hEq⟩
  have hPbox_cpt : ∀ k, IsCompact (P_box k) := fun k =>
    sub24Neck_isCompact_polarBoxAt Qv k (by nlinarith [cliffR0_pos, env.hδ0 k])
      (by nlinarith [env.h2δ_le k, env.hδ0 k, env.hrle k]) (by linarith [env.h2θ_lt k, env.hθ0 k])
  have hPT_lf : LocallyFinite (fun k : Qv.Q.S.κ => P_big k ∪ T_out k) := fun x => by
    obtain ⟨U₁, hU₁, hfin₁⟩ := hFull.cornerChart_lf x
    obtain ⟨U₂, hU₂, hfin₂⟩ := Qv.Q.S.whitney_lf x
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hfin₁.union hfin₂).subset fun k ⟨y, hyPT, hy1, hy2⟩ => ?_⟩
    rcases hyPT with hyP | hyT
    · exact Or.inl ⟨y, env.hPbig_img k hyP, hy1⟩
    · exact Or.inr ⟨y, env.tout_sub_whitney k hyT, hy2⟩
  let L_set : Set Qv.Q.S.κ := {l | ((P_big l ∪ T_out l) ∩ K_32).Nonempty}
  have hL_fin : L_set.Finite := hPT_lf.finite_nonempty_inter_compact hK32_cpt
  let L_fin : Finset Qv.Q.S.κ := hL_fin.toFinset
  let K_far : Set M := ⋃ k : Qv.Q.S.κ, ⋃ (_ : k ∉ L_fin), (P_box k ∪ T_out k)
  have hKfar_cl : IsClosed K_far := by
    refine (hPT_lf.subset fun k => ?_).isClosed_iUnion fun k =>
      isClosed_iUnion_of_finite fun _ => (hPbox_cpt k).isClosed.union (env.isCompact_tout k).isClosed
    rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, hP | hT⟩
    · exact Or.inl (hPbox_sub_big k hP)
    · exact Or.inr hT
  have hCar_sub_Zbase : outCaps.toF3S2.clean.carrierUnion ⊆ sub24NeckZBase Qv hLift outCaps probe ownProbe :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hPiece_disj_all : ∀ k l : Qv.Q.S.κ, k ≠ l →
      Disjoint (P_box k ∪ T_out k) (Set.range (T.sph l).sphere.core) ∧
      Disjoint (P_box k ∪ T_out k) (Set.range (Qv.Q.S.whitney l).core) ∧
      Disjoint (P_box k ∪ T_out k) (P_big l) ∧
      Disjoint (P_box k ∪ T_out k) (T_out l) := fun k l hkl =>
    ⟨Disjoint.union_left
      ((T.sph l).clear_extra.symm.mono_left fun _ hP => Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkl, Or.inl (hPbox_sub_big k hP)⟩))
      ((T.sph l).clear_extra.symm.mono_left fun _ hT => Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkl, Or.inr hT⟩)),
     Disjoint.union_left ((env.hPbig_disj_forW k l hkl.symm).mono_left (hPbox_sub_big k)) (env.hTout_disj_forW k l hkl.symm),
     Disjoint.union_left
      ((hFull.cornerChart_imgBall_pairwise_disjoint hkl).mono ((hPbox_sub_big k).trans (env.hPbig_img k)) (env.hPbig_img l))
      (env.hTout_disj_forPbig k l hkl.symm),
     Disjoint.union_left ((env.hTout_disj_forPbig l k hkl).symm.mono_left (hPbox_sub_big k)) (env.hTout_pw hkl)⟩
  have hPiece_car : ∀ k : Qv.Q.S.κ, Disjoint (P_box k ∪ T_out k) outCaps.toF3S2.clean.carrierUnion := fun k =>
    Disjoint.union_left
      ((env.hPbig_disj_Z k).mono (hPbox_sub_big k) hCar_sub_Zbase)
      ((env.hTout_disj_Z k).mono_right hCar_sub_Zbase)
  -- Radius tracker `R_of done p`
  let R_of (done : Finset Qv.Q.S.κ) (p : Sub24NeckDpSet Qv) : ℝ :=
    (2 - (if dp.k₁ p ∈ done then (1 / 2 : ℝ) else 0) -
      (if dp.l₁ p ∈ done ∧ dp.l₁ p ≠ dp.k₁ p then (1 / 2 : ℝ) else 0)) * dp.r_p p
  have hRof_ge1 : ∀ done p, dp.r_p p ≤ R_of done p := fun done p => by
    dsimp only [R_of]; split_ifs <;> linarith [dp.hrp_pos p]
  have hRof_le2 : ∀ done p, R_of done p ≤ 2 * dp.r_p p := fun done p => by
    dsimp only [R_of]; split_ifs <;> linarith [dp.hrp_pos p]
  have hRof_inc : ∀ done l, l ∉ done → ∀ p, (dp.k₁ p = l ∨ dp.l₁ p = l) →
      R_of done p = 2 * dp.r_p p ∨ R_of done p = (3 / 2 : ℝ) * dp.r_p p := fun done l hl p hInc => by
    dsimp only [R_of]
    rcases hInc with hk | hl'
    · have h1 : dp.k₁ p ∉ done := hk ▸ hl
      by_cases h2 : dp.l₁ p ∈ done ∧ dp.l₁ p ≠ dp.k₁ p
      · right; simp [h1, h2]; ring
      · left; simp [h1, h2]
    · by_cases heq : dp.l₁ p = dp.k₁ p
      · have h1 : dp.k₁ p ∉ done := heq ▸ hl' ▸ hl
        left; simp [h1, heq]
      · have h2 : ¬(dp.l₁ p ∈ done ∧ dp.l₁ p ≠ dp.k₁ p) := fun h => hl (hl' ▸ h.1)
        by_cases h1 : dp.k₁ p ∈ done
        · right; simp [h1, h2]; ring
        · left; simp [h1, h2]
  have hRof_step : ∀ done l, l ∉ done → ∀ p,
      R_of (insert l done) p = if dp.k₁ p = l ∨ dp.l₁ p = l then R_of done p - dp.r_p p / 2 else R_of done p := by
    intro done l hl p
    dsimp only [R_of]
    by_cases hk : dp.k₁ p = l <;> by_cases hl' : dp.l₁ p = l
    · have h1 : dp.k₁ p ∉ done := hk ▸ hl
      simp [hk, hl', h1]; ring
    · have h1 : dp.k₁ p ∉ done := hk ▸ hl
      have hne : dp.l₁ p ≠ dp.k₁ p := by rw [hk]; exact hl'
      by_cases h2 : dp.l₁ p ∈ done <;> simp [hk, hl', h1, hne, h2] <;> ring
    · have h2 : dp.l₁ p ∉ done := hl' ▸ hl
      have hne : dp.l₁ p ≠ dp.k₁ p := by rw [hl']; exact Ne.symm hk
      by_cases h1 : dp.k₁ p ∈ done <;> simp [hk, hl', h1, hne, h2] <;> ring
    · have h1 : dp.k₁ p ∈ insert l done ↔ dp.k₁ p ∈ done := by simp [hk]
      have h2 : dp.l₁ p ∈ insert l done ↔ dp.l₁ p ∈ done := by simp [hl']
      simp [hk, hl', h1, h2]
  -- Pass 2 induction over `done ⊆ L_fin`
  have hInd : ∀ done : Finset Qv.Q.S.κ, done ⊆ L_fin →
      ∃ f : Euc 2 → M, ContinuousOn f parabLens2D ∧
        (∀ q ∈ parabLensBdry2D, f q = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ∪
            (⋃ p : Sub24NeckDpSet Qv, dp.dpBox p (R_of done p)) ∪
            (K_far ∪ ⋃ k ∈ done, (P_box k ∪ T_out k))) ∧
        (∀ q ∈ parabLens2D, dist (r p₀) (r (f q)) < (2 / 5 : ℝ) * R) := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₀, hf₀_cont, hf₀_bdry, ?_, fun q hq => (hf₀_shell q hq).trans (by linarith)⟩
      refine Disjoint.union_right ?_ (Disjoint.union_right ?_ (by simp))
      · refine hf₀_disj.mono_right (Set.union_subset_union_right _ (Set.iUnion_mono fun p => ?_))
        have : R_of ∅ p = 2 * dp.r_p p := by simp [R_of]
        rw [this]
      · rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hKf
        rcases Set.mem_iUnion.mp hKf with ⟨k, hk⟩
        rcases Set.mem_iUnion.mp hk with ⟨hkNot, hPT⟩
        have hkMem : k ∈ L_set := ⟨f₀ q, hPT.imp (hPbox_sub_big k) id,
          le_of_lt ((hf₀_shell q hq).trans (by linarith))⟩
        exact hkNot (hL_fin.mem_toFinset.mpr hkMem)
    | @insert l done hl_not ih =>
      intro hsub
      have hl_in : l ∈ L_fin := hsub (Finset.mem_insert_self l done)
      obtain ⟨f, hf_cont, hf_bdry, hf_disj, hf_shell⟩ :=
        ih (fun k hk => hsub (Finset.mem_insert_of_mem hk))
      let K_other : Set M := K_far ∪ ⋃ k ∈ done, (P_box k ∪ T_out k)
      have hKother_cl : IsClosed K_other :=
        hKfar_cl.union (done.finite_toSet.isClosed_biUnion fun k _ => (hPbox_cpt k).isClosed.union (env.isCompact_tout k).isClosed)
      have hKother_disj_all : Disjoint K_other (Set.range (T.sph l).sphere.core) ∧
          Disjoint K_other (Set.range (Qv.Q.S.whitney l).core) ∧
          Disjoint K_other (P_big l) ∧ Disjoint K_other (T_out l) := by
        refine ⟨Disjoint.union_left ?_ ?_, Disjoint.union_left ?_ ?_, Disjoint.union_left ?_ ?_, Disjoint.union_left ?_ ?_⟩
        · exact disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun hk =>
            (hPiece_disj_all k l (fun h => hk (h ▸ hl_in))).1
        · exact disjoint_iUnion₂_left.mpr fun k hk => (hPiece_disj_all k l (fun h => hl_not (h ▸ hk))).1
        · exact disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun hk =>
            (hPiece_disj_all k l (fun h => hk (h ▸ hl_in))).2.1
        · exact disjoint_iUnion₂_left.mpr fun k hk => (hPiece_disj_all k l (fun h => hl_not (h ▸ hk))).2.1
        · exact disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun hk =>
            (hPiece_disj_all k l (fun h => hk (h ▸ hl_in))).2.2.1
        · exact disjoint_iUnion₂_left.mpr fun k hk => (hPiece_disj_all k l (fun h => hl_not (h ▸ hk))).2.2.1
        · exact disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun hk =>
            (hPiece_disj_all k l (fun h => hk (h ▸ hl_in))).2.2.2
        · exact disjoint_iUnion₂_left.mpr fun k hk => (hPiece_disj_all k l (fun h => hl_not (h ▸ hk))).2.2.2
      have hKother_car : Disjoint K_other outCaps.toF3S2.clean.carrierUnion :=
        Disjoint.union_left
          (disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun _ => hPiece_car k)
          (disjoint_iUnion₂_left.mpr fun k _ => hPiece_car k)
      obtain ⟨y₁, hy₁PT, hy₁K⟩ := hL_fin.mem_toFinset.mp hl_in
      obtain ⟨hW_sh, hP_sh, hS_sh⟩ := sub24Neck_label_shell_budget Qv hLift outCaps probe ownProbe T l hy₁PT
        (lt_of_le_of_lt hy₁K (by linarith))
      obtain ⟨f₃, hf₃_cont, hf₃_bdry, hf₃_disj, hf₃_shell⟩ :=
        sub24Neck_clear_one_label Qv hLift hFull outCaps probe ownProbe T B i l
          (fun p => (dp.hrp_pos p).trans_le (hRof_ge1 done p)) (hRof_le2 done) (hRof_inc done l hl_not)
          hKother_cl hKother_disj_all.1 hKother_disj_all.2.1 hKother_disj_all.2.2.1 hKother_disj_all.2.2.2
          hKother_car hW_sh hP_sh hS_sh hf_cont hf_bdry hf_disj hf_shell
      refine ⟨f₃, hf₃_cont, hf₃_bdry, ?_, hf₃_shell⟩
      refine hf₃_disj.mono_right ?_
      rintro y ((hB | hDp) | (hKf | hIns))
      · exact Or.inl (Or.inl (Or.inl hB))
      · rcases Set.mem_iUnion.mp hDp with ⟨p, hp⟩
        rw [hRof_step done l hl_not p] at hp
        exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨p, hp⟩)))
      · exact Or.inl (Or.inr (Or.inl hKf))
      · rcases Set.mem_iUnion₂.mp hIns with ⟨k, hk, hPT⟩
        rcases Finset.mem_insert.mp hk with rfl | hkd
        · exact Or.inr hPT
        · exact Or.inl (Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkd, hPT⟩)))
  obtain ⟨f_fin, hf_cont, hf_bdry, hf_disj, hf_shell⟩ := hInd L_fin (Finset.Subset.refl _)
  refine ⟨f_fin, hf_cont, hf_bdry,
    hf_disj.mono_right (Set.subset_union_left.trans Set.subset_union_left),
    hf_disj.mono_right (T.hResidual_sub.trans ?_), hf_shell⟩
  rintro y ((hDp | hP) | hT)
  · rcases Set.mem_iUnion.mp hDp with ⟨p, hp⟩
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨p, dp.dpBox_mono p (hRof_ge1 L_fin p) hp⟩))
  · rcases Set.mem_iUnion.mp hP with ⟨k, hk⟩
    by_cases hkl : k ∈ L_fin
    · exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkl, Or.inl hk⟩))
    · exact Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨k, hkl, Or.inl hk⟩))
  · rcases Set.mem_iUnion.mp hT with ⟨k, hk⟩
    by_cases hkl : k ∈ L_fin
    · exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkl, Or.inr hk⟩))
    · exact Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨k, hkl, Or.inr hk⟩))

end ShellBudgetAndRepair

section UnconditionalSub24Closure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **UNCONDITIONAL `Sub2.4` EXACT SEPARATION (`sub24Neck_exact_sep_uncond`)**:
Builds `Extra05Round1SeparatedCapsV2` directly on the trapped Stage-1 handoff `T.S1`. -/
theorem sub24Neck_exact_sep_uncond
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (T : Sub24NeckTrappedStage1 η_fill Qv hLift outCaps probe ownProbe ε)
    (pair : Sub24PairwiseSlabChoice Qv hLift
      (extra05E_combinedCapFamily hε T.S1
        (fun x => ⟨(T.hClearV3_CL.1.1.1 x).2.2.2.1, (T.hClearV3_CL.1.1.1 x).2.2.2.2⟩)))
    (Z_slab : Set M) (hZsl_cl : IsClosed Z_slab)
    (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (hZsl_disc : ∀ c p, ∃ D' : C(ClosedD2, M),
      (∀ t : BoundaryS1, D' ⟨t.1, Metric.sphere_subset_closedBall t.2⟩ = (pair.strip c p).bdryLoop t) ∧
      Set.range D' ⊆ Z_slab ∧
      HasControlDiameter r (sub24_r1SlabQuarter η_fill) (Set.range D')) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps T.S1) := by
  have hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv :=
    Set.subset_union_left.trans Set.subset_union_left
  have hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion T.S1 :=
    extra05E_stage1Clear_mono_Z hCar_sub T.hClearV3_CL.1.1
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull outCaps hε hεA T.S1
    hClear_car pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull outCaps T.S1 hClear_car C0
  obtain ⟨SC⟩ := sub24Neck_stepC_narrowShell_of_residual_repair B
    T.hClearV3_CL.1.1.2.2.1 T.hClearV3_CL.1.2.2.1
    (fun i _ => sub24Neck_repair_one_collar Qv hLift hFull outCaps probe ownProbe T B i)
  exact sub24Neck_exact_sep_of_narrowShell_stepC hFull hClear_car hZsl_cl hZsl_disj B SC

end UnconditionalSub24Closure

section FinalHP1AAndPoincareClosure

/-- **UNCONDITIONAL CLOSURE OF `Sub2.4` IN UNTOUCHED FROZEN `Poincare4DModern.Core.hP1A_v3`**:
Eliminates Slot #1 (`Sub2.4` / `Cdx24RestoreSeparatedCaps` / `V0Sub2_4_Round1CapSeparation_V3`)
completely! ONLY `V0Sub2_5_Stage2GropeResolution_V3` remains to close `hP1A_v3`! -/
theorem sub24Neck_hP1A_v3_of_sub25V3_uncond
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine sub24Neck_hP1A_v3_of_torusExtraExtBodyDisc ?_
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hExt
  let hFull := hExt.toFull
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨ownProbe⟩ := s2b_exists_ownBaseProbe Qv hLift
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j =>
      exact ⟨lt_min (hε₀ ⟨k, Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
        (min_le_left _ _).trans (hε₀ ⟨k, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k, Sum.inr j⟩
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have hε_capA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun l =>
    min_le_right _ _
  obtain ⟨T⟩ := sub24Neck_exists_trapped_stage1 η_fill Qv hLift hExt oc probe ownProbe ε
    (fun i => (hε_bounds i).1)
  let F := extra05E_combinedCapFamily hε_bounds T.S1
    (fun x => ⟨(T.hClearV3_CL.1.1.1 x).2.2.2.1, (T.hClearV3_CL.1.1.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx
    label := F.label
    sgn := F.sgn
    offset := F.offset
    width := F.width
    offset_le := F.offset_le
    width_pos := F.width_pos
    width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_le_ε₀ (F.label a))
    finite_fiber := F.finite_fiber
  }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  obtain ⟨sep⟩ := sub24Neck_exact_sep_uncond Qv hLift hFull oc probe ownProbe hε_bounds hε_capA
    T pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨S2_r1, hInv2⟩ :=
    h25 η_fill Qv hLift hFull oc probe hε_bounds hε_capA T.S1 T.hClearV3_CL.1 sep
  obtain ⟨ownProbe', hS1_own⟩ := T.hClearV3_CL.1.2.2.2
  obtain ⟨U⟩ :=
    v0_f3_sub3_v3_uncond η_fill Qv hLift hFull ownProbe' T.S1 hS1_own
      T.hClearV3_CL.1.1.2.1 T.hClearV3_CL.1.1.2.2.1 T.hClearV3_CL.1.2.1 S2_r1 hInv2
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill T.S1 S2'
  have hFresh :=
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv T.S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨T.S1.δ, T.S1.B, T.S1.ρ, T.S1.t, A, ⟨hPieces⟩, hFresh⟩

/-- **Polymorphic 3-Hypothesis Pillar 1A Closure (`Sub2.5` concrete spec → `hP1A_v3`, `Sub2.4` CLOSED!)**. -/
theorem sub24Neck_hP1A_v3_of_sub25ConcreteSpec_uncond
    {Spec : Sub25SealBodySpecFamily}
    (hSub25_body : Sub25SealConcreteBodyFactory Spec)
    (hSub25_childA : Sub25SealConcreteChildAFactory Spec)
    (hSub25_childB : Sub25SealConcreteChildBFactory Spec) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Neck_hP1A_v3_of_sub25V3_uncond (sub25Seal_v3_of_concreteSpec hSub25_body hSub25_childA hSub25_childB)

/-- **3-HYPOTHESIS CONCRETE PILLAR 1A CLOSURE (`sub25SealOutCorSpec` → `hP1A_v3`, `23/24` CELLS CLOSED!)**:
Down from 4 Pillar-1A hypotheses in `Frontier_Swarm_V13` to **EXACTLY 3** (`Sub2.5` only), plugging
directly into `Poincare4DModern.Final.poincare_4d_topological_of_one_pillar_hP1A_SwarmV13`! -/
theorem sub24Neck_hP1A_v3_of_outCorThreeConcrete_uncond
    (hSub25_body : Sub25SealConcreteBodyFactory sub25SealOutCorSpec)
    (hSub25_childA : Sub25SealConcreteChildAFactory sub25SealOutCorSpec)
    (hSub25_childB : Sub25SealConcreteChildBFactory sub25SealOutCorSpec) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Neck_hP1A_v3_of_sub25ConcreteSpec_uncond hSub25_body hSub25_childA hSub25_childB

end FinalHP1AAndPoincareClosure

#print axioms sub24Neck_repair_one_collar
#print axioms sub24Neck_exact_sep_uncond
#print axioms sub24Neck_hP1A_v3_of_sub25V3_uncond
#print axioms sub24Neck_hP1A_v3_of_sub25ConcreteSpec_uncond
#print axioms sub24Neck_hP1A_v3_of_outCorThreeConcrete_uncond

end Poincare4DModern.Core
