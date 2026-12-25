import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PushdownDonorPath4D

import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D2_StepFParam4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Control of the entire carrier of a donor guide, with a positive ambient margin. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift} {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

private theorem core_meets_stage (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    (Set.range (G.C y).disc.core ∩ (S1.T y.1).stage.toThickened.thickening).Nonempty := by
  let v : ClosedD2 := ⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩
  let a : attachingRegion := ⟨(v,⟨0,mem_closedBall_self zero_le_one⟩),basePointS1.2⟩
  refine ⟨(s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map a,
    ⟨v,(G.C y).disc.agrees_boundary a⟩,?_⟩
  rcases y with ⟨k,⟨j|j,h⟩⟩
  · exact (S1.T k).stage.toThickened.basisA_subset j ⟨a,rfl⟩
  · exact (S1.T k).stage.toThickened.basisB_subset j ⟨a,rfl⟩

private theorem carrier_neighborhood
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {R A : ControlRadius} (hR : ∀ s t : HalfLine, |R s - R t| ≤ dist s t)
    {c₁ c₂ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (hA : ∀ t, A t ≤ c₁ * R t) (hB : ∀ t, stage4TwoRoundEta_v4 η_fill t ≤ c₂ * R t)
    (hs : c₁ + c₂ + c₁*c₂ ≤ 1)
    (hc : HasControlDiameter r A (Set.range (G.C y).disc.core)) :
    ∃ d > (0:ℝ), HasControlDiameter r R (Metric.thickening d
      (Set.range (G.C y).disc.core ∪ (S1.T y.1).stage.toThickened.thickening)) := by
  have hStage := hasControlDiameter_mono_radius (extra05E_capSep_twoRoundEta_le η_fill)
    (S1.stage1_small_capSep y.1)
  have h := extra05E_hasControlDiameter_union_weighted hR h₁ h₂ hA hB hs hc hStage
    (core_meets_stage (G := G) y)
  have hcompact := (isCompact_range (G.C y).disc.core.continuous).union
    (S1.T y.1).stage.toThickened.isCompact_thickening
  obtain ⟨U,hU,hsub,hsmall⟩ := s2b_exists_open_nhd_controlDiam P.continuous_r hcompact h
  obtain ⟨d,hd,hnb⟩ := hcompact.exists_thickening_subset_open hU hsub
  exact ⟨d,hd,hsmall.mono hnb⟩

/-- Uniform budget on a whole partner core together with its receiving Stage 1.
Every path supported there inherits the same metric-neighborhood estimate. -/
theorem cdxAstra25_partner_guide_neighborhood
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    ∃ d > (0:ℝ), HasControlDiameter r
      (ControlRadius.scale (501/500) (by norm_num) (extra05_r1WhitRadius η_fill))
      (Metric.thickening d (Set.range (G.C y).disc.core ∪ (S1.T y.1).stage.toThickened.thickening)) := by
  let R := ControlRadius.scale (501/500) (by norm_num) (extra05_r1WhitRadius η_fill)
  have hR (s t : HalfLine) : |R s - R t| ≤ dist s t := by
    change |(501/500 : ℝ) * _ - (501/500 : ℝ) * _| ≤ _
    rw [← mul_sub,abs_mul]
    have h := chainControlRadius_lipschitz (extra05_r1CapRadius η_fill) (N := 3) (by omega) s t
    change |extra05_r1WhitRadius η_fill s - extra05_r1WhitRadius η_fill t| ≤ _ at h
    norm_num at h ⊢
    linarith [show 0 ≤ dist s t from dist_nonneg]
  apply carrier_neighborhood (G := G) y (R := R) (A := extra05_r1WhitRadius η_fill)
    hR (c₁ := 500/501) (c₂ := 1/1002) (by norm_num) (by norm_num)
    (fun t => by change _ ≤ 500/501 * (501/500 * _); linarith)
    (fun t => by change _ ≤ 1/1002 * (501/500 * _); linarith [extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t])
    (by norm_num)
  have hInit : HasControlDiameter r (extra05_r1WhitRadius η_fill)
      (Set.range (s2bInitCap sep y).disc.framing) := by
    rcases y with ⟨k,⟨j|j,h⟩⟩
    · exact (sep.hCpar_small k j h).1
    · exact (sep.hCpar_small k j h).2
  exact hInit.mono ((G.C y).disc.range_core_subset.trans (G.sub y))

/-- A reserve of two parts in 1001 in the chosen partner core gives the exact
Whitney radius on a positive ambient neighborhood of the entire route. -/
theorem cdxAstra25_partner_guide_neighborhood_at_Whit
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hcore : HasControlDiameter r
      (ControlRadius.scale (999/1001) (by norm_num) (extra05_r1WhitRadius η_fill))
      (Set.range (G.C y).disc.core)) :
    ∃ d > (0:ℝ), HasControlDiameter r (extra05_r1WhitRadius η_fill)
      (Metric.thickening d (Set.range (G.C y).disc.core ∪ (S1.T y.1).stage.toThickened.thickening)) := by
  exact carrier_neighborhood (G := G) y (extra05E_r1WhitRadius_one_lipschitz η_fill)
    (c₁ := 999/1001) (c₂ := 1/1000) (by norm_num) (by norm_num) (fun _ => le_rfl)
    (extra05E_twoRoundEta_le_thousandth_r1Whit η_fill) (by norm_num) hcore

/-- Before Step F packages the separation, the pre-move cap and *all* Whitney
patches assigned to it already fit in the slab-clear radius. The estimate
holds on the entire allowed support of the simultaneous cap repair. -/
theorem cdxAstra25_stepF_support_slab_control
    {Z_slab K_par : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (c : Sub24ParCapIdx S1) :
    HasControlDiameter r (extra05_r1SlabClearRadius η_fill)
      (Set.range (C0.C_par c).disc.framing ∪
        ⋃ i : {i : B.Idx // B.parIdx i = c},
          (D.W i).Ψ_W '' Metric.thickening (D.W i).r_W parabLens4D) := by
  let R := extra05_r1SlabClearRadius η_fill
  let A := Set.range (C0.C_par c).disc.framing
  let T := ⋃ i : {i : B.Idx // B.parIdx i = c},
    (D.W i).Ψ_W '' Metric.thickening (D.W i).r_W parabLens4D
  have hlip (s t : HalfLine) : |R s - R t| ≤ (1/12 : ℝ) * dist s t := by
    simpa only [R,extra05_r1SlabClearRadius,Nat.cast_ofNat,show (4:ℝ)*3 = 12 by norm_num] using
      chainControlRadius_lipschitz (extra05_r1WhitRadius η_fill) (N := 3) (by omega) s t
  have hanch (x : M) (hx : x ∈ A ∪ T) :
      ∃ a ∈ A, dist (r a) (r x) < (9/20 : ℝ) * R (r a) := by
    rcases hx with hx | hx
    · exact ⟨x,hx,by rw [dist_self]; exact mul_pos (by norm_num) (R.pos (r x))⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      refine ⟨_,?_,D.hW_shell i x hi⟩
      rw [← B.hHitPos i]
      exact (C0.C_par c).disc.range_core_subset ⟨B.uPos i,
        congrArg (fun c' => (C0.C_par c').disc.core (B.uPos i)) i.2.symm⟩
  have hcenter (a : M) (ha : a ∈ A) (b : M) (hb : b ∈ A) :
      dist (r a) (r b) < R (r a)/144 := by
    have h1 := chainControlRadius_le (extra05_r1PreSlabRadius η_fill) (N := 3) (by omega) (r a)
    have h2 := chainControlRadius_le (extra05_r1SlabClearRadius η_fill) (N := 3) (by omega) (r a)
    change sub24_r1PreSlab2 η_fill (r a) ≤ extra05_r1PreSlabRadius η_fill (r a) / _ at h1
    change extra05_r1PreSlabRadius η_fill (r a) ≤ R (r a) / _ at h2
    linarith [(C0.hCpar_small c) a ha b hb]
  intro x hx y hy
  obtain ⟨a,ha,hxa⟩ := hanch x hx
  obtain ⟨b,hb,hyb⟩ := hanch y hy
  have hba := (abs_le.mp (hlip (r b) (r a))).2
  rw [dist_comm (r b) (r a)] at hba
  have hax := (abs_le.mp (hlip (r a) (r x))).2
  have hxy := dist_triangle4 (r x) (r a) (r b) (r y)
  rw [dist_comm (r x) (r a)] at hxy
  change dist (r x) (r y) < R (r x)
  linarith only [hxa,hyb,hax,hba,hxy,hcenter a ha b hb,R.pos (r a)]

open private sub24_p_crescent_subset_stage1Obs sub24_p_exactNeckAndSlab_subset_v0Stage4Obs
  sub24_p_stage3Obs_subset_v0Stage4Obs sub24_p_torusBasisCore_mem_punctured
  sub24_p_v0Stage4Obs_subset_stage1Obs sub24_p_wCore_on_lower_bdry sub24_p_wCore_on_upper_bdry
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D2_StepFParam4D

set_option maxHeartbeats 1200000 in
/-- Carry the support of the sequential Whitney move through the parametric
Step F proof. The selected output has every per-cap separation field and
stays in its pre-move cap and the Whitney patches assigned to that cap. -/
theorem cdxAstra25_stepF_move_with_support
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M} (hKpar_cl : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par)
    (E2 : Sub24StepE2Param η_fill Qv hLift outCaps S1 Z_slab C0 B D)
    (c : Sub24ParCapIdx S1) :
    ∃ C' : SmoothCap4D (sub24_parCapBdry S1 C0.hG_eq c),
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        C'.disc.framing p = (C0.C_par c).disc.framing p) ∧
      Set.range C'.disc.framing ⊆ Set.range (C0.C_par c).disc.framing ∪
        ⋃ i : {i : B.Idx // B.parIdx i = c},
          (D.W i).Ψ_W '' Metric.thickening (D.W i).r_W parabLens4D ∧
      HasControlDiameter r (extra05_r1SlabClearRadius η_fill) (Set.range C'.disc.framing) ∧
      (∀ m : Qv.Q.S.κ,
        Disjoint (Set.range C'.disc.core)
          (Set.range (E2.M_1 (m, false)).disc.core ∪
            SwarmV5.swarmRound2ExactDualCore Qv m (E2.M_1 (m, true)))) ∧
      Disjoint (C'.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        ((S1.T c.1.1).stage.toThickened.thickening) ∧
      Disjoint (Set.range C'.disc.core) (SwarmV5Close.v5cStage1ExtObstacle S1 c.1.1) ∧
      Disjoint (C'.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (v0Stage4Obs Qv) ∧
      (∀ m : Qv.Q.S.κ,
        Disjoint (C'.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
          ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
      C'.disc.doublePoints.Finite := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let s : Finset B.Idx := (B.hIA_fin c).toFinset
  let e : Fin s.card ≃ {i : B.Idx // i ∈ s} := s.equivFin.symm
  let idx : Fin s.card → B.Idx := fun a => (e a).1
  have hidx_inj : Function.Injective idx := fun a b h => e.injective (Subtype.ext h)
  have hidx_par (a : Fin s.card) : B.parIdx (idx a) = c :=
    (B.hIA_fin c).mem_toFinset.mp (e a).2
  have hCoreParEq (a : Fin s.card) (u : ClosedD2) :
      (C0.C_par (B.parIdx (idx a))).disc.core u = (C0.C_par c).disc.core u :=
    congrArg (fun c' => (C0.C_par c').disc.core u) (hidx_par a)
  have hDiscCoreMapEq (a : Fin s.card) (x : Euc 2) :
      discCoreMap4D (C0.C_par (B.parIdx (idx a))).disc x = discCoreMap4D (C0.C_par c).disc x :=
    congrArg (fun c' => discCoreMap4D (C0.C_par c').disc x) (hidx_par a)
  let L_global : Set M := s24cStage1Obs Qv hLift S1 K_par
  have hLglob_cl : IsClosed L_global :=
    s24cStage1Obs_isClosed Qv hLift hFull S1 hKpar_cl
  have hKobs_sub_L : stage3WhitneyObstacle P Qv.Q.S.F' ⊆ L_global :=
    (sub24_p_stage3Obs_subset_v0Stage4Obs Qv).trans (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)
  have hBdy_sub_L : Set.range (sub24_parCapBdry S1 C0.hG_eq c).map ⊆ L_global := by
    rintro x hx
    refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨c.1.1, ?_⟩))
    cases hc : c.2
    · simp only [sub24_parCapBdry, hc, Bool.false_eq_true, ↓reduceIte] at hx
      exact (S1.T c.1.1).stage.toThickened.basisA_subset _ hx
    · simp only [sub24_parCapBdry, hc, ↓reduceIte] at hx
      exact (S1.T c.1.1).stage.toThickened.basisB_subset _ hx
  let openF (a : Fin s.card) : Set (Euc 2) :=
    B.φ_F (idx a) '' {q : Euc 2 | |q 0| < 1 + E2.δ_s (idx a) ∧ |q 1| < E2.δ_s (idx a)}
  have hopenF_open (a : Fin s.card) : IsOpen (openF a) := by
    have hRect : IsOpen {q : Euc 2 | |q 0| < 1 + E2.δ_s (idx a) ∧ |q 1| < E2.δ_s (idx a)} :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    exact (B.φ_F (idx a)).isOpenMap _ hRect
  let K_other (a : Fin s.card) : Set M :=
    ⋃ β : Sub24BaseCapIdx Qv,
      if β = B.baseIdx (idx a) then ∅ else Set.range (E2.M_1 β).disc.core
  let K_selfOff (a : Fin s.card) : Set M :=
    (E2.M_1 (B.baseIdx (idx a))).disc.core '' {v : ClosedD2 | v.1 ∉ openF a}
  let K_disj (a : Fin s.card) : Set M := L_global ∪ K_other a ∪ K_selfOff a
  have hKdisj_cl (a : Fin s.card) : IsClosed (K_disj a) := by
    have hOther_lf : LocallyFinite fun β : Sub24BaseCapIdx Qv =>
        if β = B.baseIdx (idx a) then (∅ : Set M) else Set.range (E2.M_1 β).disc.core :=
      E2.hM1_lf.subset fun β => by
        by_cases hβ : β = B.baseIdx (idx a)
        · simp [hβ]
        · simp only [hβ, ↓reduceIte]; exact (E2.M_1 β).disc.range_core_subset
    have hOther_cl : IsClosed (K_other a) :=
      hOther_lf.isClosed_iUnion fun β => by
        by_cases hβ : β = B.baseIdx (idx a)
        · simp [hβ]
        · simp only [hβ, ↓reduceIte]; exact (isCompact_range (E2.M_1 β).disc.core.continuous).isClosed
    have hSelf_cl : IsClosed (K_selfOff a) := by
      have hSub_cl : IsClosed {v : ClosedD2 | v.1 ∉ openF a} :=
        (hopenF_open a).isClosed_compl.preimage continuous_subtype_val
      exact (hSub_cl.isCompact.image (E2.M_1 (B.baseIdx (idx a))).disc.core.continuous).isClosed
    exact (hLglob_cl.union hOther_cl).union hSelf_cl
  have hW_disj_L (a : Fin s.card) : Disjoint ((D.W (idx a)).wCore '' parabLens2D) L_global :=
    (D.W (idx a)).disj_K.mono_left (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
        Metric.self_subset_thickening (D.W (idx a)).hrW_pos _ ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩, rfl⟩)
  have hW_disj_K (a : Fin s.card) : Disjoint ((D.W (idx a)).wCore '' parabLens2D) (K_disj a) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ((hL | hOth) | hSelf)
    · exact Set.disjoint_left.mp (hW_disj_L a) ⟨p, hp, rfl⟩ hL
    · rcases Set.mem_iUnion.mp hOth with ⟨β, hβ⟩
      by_cases hEqB : β = B.baseIdx (idx a)
      · simp [hEqB] at hβ
      · simp only [hEqB, ↓reduceIte] at hβ
        rcases hβ with ⟨v, hvEq⟩
        by_cases hpInt : p ∈ parabLensInt2D
        · exact E2.hM1_clr β (idx a) p hpInt v hvEq
        · rcases E2.hM1_mov β v with hUnch | ⟨-, -, -, hNoW⟩
          · have hEq0 : (sub24_baseCap0 outCaps β).disc.core v = (D.W (idx a)).wCore p :=
              hUnch.symm.trans hvEq
            have hpBdry : p ∈ parabLensBdry2D := by
              refine ⟨hp.1, ?_⟩
              by_contra hnot
              push Not at hnot
              exact hpInt ⟨lt_of_le_of_ne hp.1 (fun h => by
                  have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
                  exact hnot.1 (by linarith [hp.2.1, hp.2.2, hsq])),
                lt_of_le_of_ne hp.2.1 (Ne.symm hnot.1), lt_of_le_of_ne hp.2.2 hnot.2⟩
            have hlo : p 1 = p 0 ^ 2 - 1 := by
              rcases hpBdry.2 with hlo | hhi
              · exact hlo
              · by_cases hlt : |p 0| < 1
                · have hUp := sub24_p_wCore_on_upper_bdry (D.W (idx a)) hp.1 hhi
                  have hGeq := D.hG_eq (idx a) 0 (p 0)
                    (by linarith [hp.1, (D.W (idx a)).hrtop_pos])
                    (by simp; linarith [(D.W (idx a)).hrtop_pos])
                  exact absurd (hEq0.trans (hUp.trans hGeq))
                    (B.hG_arc_off_B (idx a) β v (p 0) hlt)
                · have hsq : p 0 ^ 2 = 1 := by
                    have hab : |p 0| = 1 := le_antisymm hp.1 (not_lt.mp hlt)
                    rw [← sq_abs, hab]; norm_num
                  linarith
            have hLoW := sub24_p_wCore_on_lower_bdry (D.W (idx a)) hp.1 hlo
            have hFeq := D.hF_eq (idx a) (p 0) 0
              (by linarith [hp.1, (D.W (idx a)).hrtop_pos])
              (by simp; linarith [(D.W (idx a)).hrtop_pos])
            have hCl := B.hF_strip_clean (idx a) β v (p 0) 0
              (by linarith [hp.1, B.hδs0 (idx a)]) (by simp [(B.hδs0 (idx a)).le])
              (hEq0.trans (hLoW.trans hFeq))
            exact hEqB hCl.1
          · exact hNoW (idx a) ⟨p, hp, hvEq.symm⟩
    · rcases hSelf with ⟨v, hvNot, hvEq⟩
      by_cases hpInt : p ∈ parabLensInt2D
      · exact E2.hM1_clr (B.baseIdx (idx a)) (idx a) p hpInt v hvEq
      · rcases E2.hM1_mov (B.baseIdx (idx a)) v with hUnch | ⟨-, -, -, hNoW⟩
        · have hEq0 : (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.core v = (D.W (idx a)).wCore p :=
            hUnch.symm.trans hvEq
          have hpBdry : p ∈ parabLensBdry2D := by
            refine ⟨hp.1, ?_⟩
            by_contra hnot
            push Not at hnot
            exact hpInt ⟨lt_of_le_of_ne hp.1 (fun h => by
                have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
                exact hnot.1 (by linarith [hp.2.1, hp.2.2, hsq])),
              lt_of_le_of_ne hp.2.1 (Ne.symm hnot.1), lt_of_le_of_ne hp.2.2 hnot.2⟩
          have hlo : p 1 = p 0 ^ 2 - 1 := by
            rcases hpBdry.2 with hlo | hhi
            · exact hlo
            · by_cases hlt : |p 0| < 1
              · have hUp := sub24_p_wCore_on_upper_bdry (D.W (idx a)) hp.1 hhi
                have hGeq := D.hG_eq (idx a) 0 (p 0)
                  (by linarith [hp.1, (D.W (idx a)).hrtop_pos])
                  (by simp; linarith [(D.W (idx a)).hrtop_pos])
                exact absurd (hEq0.trans (hUp.trans hGeq))
                  (B.hG_arc_off_B (idx a) (B.baseIdx (idx a)) v (p 0) hlt)
              · have hsq : p 0 ^ 2 = 1 := by
                  have hab : |p 0| = 1 := le_antisymm hp.1 (not_lt.mp hlt)
                  rw [← sq_abs, hab]; norm_num
                linarith
          have hLoW := sub24_p_wCore_on_lower_bdry (D.W (idx a)) hp.1 hlo
          have hFeq := D.hF_eq (idx a) (p 0) 0
            (by linarith [hp.1, (D.W (idx a)).hrtop_pos])
            (by simp; linarith [(D.W (idx a)).hrtop_pos])
          have hCl := B.hF_strip_clean (idx a) (B.baseIdx (idx a)) v (p 0) 0
            (by linarith [hp.1, B.hδs0 (idx a)]) (by simp [(B.hδs0 (idx a)).le])
            (hEq0.trans (hLoW.trans hFeq))
          exact hvNot ⟨WithLp.toLp 2 ![p 0, 0],
            ⟨by simp; linarith [hp.1, E2.hδs_pos (idx a)], by simp [E2.hδs_pos (idx a)]⟩,
            hCl.2.symm⟩
        · exact hNoW (idx a) ⟨p, hp, hvEq.symm⟩
  -- Execute `03C3B.v6attack_cancel_cap_patch_seq` on `C0.C_par c`:
  obtain ⟨t_0, s_0, C', S_all, hts, hTrack, -, hCollar, hOut, hIn, hFrame, -, hFinDP, _⟩ :=
    v6attack_cancel_cap_patch_seq P.orient
      (s24c_r1PreSlab2_le_chain3_r1Whit η_fill) (fun _ => le_rfl)
      s.card (C0.C_par c) (C0.hCpar_finDP c) (C0.hCpar_small c)
      (fun _ _ => le_rfl)
      (fun a => E2.hδs_pos (idx a)) (fun a => D.hρ'0 (idx a)) (fun a => D.hρ'1 (idx a))
      (fun a => E2.hδs_rho (idx a))
      (fun a => D.hΦ'_sm (idx a)) (fun a => D.hΦ'_inj (idx a)) (fun a => D.hΦ'_bij (idx a))
      (fun a => D.W (idx a))
      (fun a => E2.hδs_pos (idx a))
      (fun a => le_min (E2.hδs_rtop (idx a)) (E2.hδs_rho (idx a)))
      (fun a => B.φ_G (idx a)) (fun a => B.hφG_cd (idx a)) (fun a => B.hφG_inv (idx a))
      (fun a _ ⟨q, hq, hqEq⟩ => B.hφG_ball (idx a)
        ⟨q, ⟨hq.1.trans (E2.hδs_str (idx a)), hq.2.trans (by linarith [E2.hδs_str (idx a)])⟩, hqEq⟩)
      (fun a b hab => (B.hG_strip_pw (idx a) (idx b) (fun h => hab (hidx_inj h))
        ((hidx_par a).trans (hidx_par b).symm)).mono
        (by rintro _ ⟨q, hq, rfl⟩
            exact ⟨q, ⟨hq.1.trans (E2.hδs_str (idx a)), hq.2.trans (by linarith [E2.hδs_str (idx a)])⟩, rfl⟩)
        (by rintro _ ⟨q, hq, rfl⟩
            exact ⟨q, ⟨hq.1.trans (E2.hδs_str (idx b)), hq.2.trans (by linarith [E2.hδs_str (idx b)])⟩, rfl⟩))
      (fun a b hab => D.hCol_pw (fun h => hab (hidx_inj h)))
      (fun a t' s' hs' ht' =>
        (D.hG_eq (idx a) t' s' (hs'.trans (by linarith [E2.hδs_rtop (idx a)]))
          (ht'.trans (E2.hδs_rtop (idx a)))).trans
        ((B.hΦ_sheetG (idx a) t' s' (hs'.trans (by linarith [E2.hδs_str (idx a)]))
          (ht'.trans (E2.hδs_str (idx a)))).trans (hDiscCoreMapEq a _)))
      (fun a u t' s' hs' ht' hEq =>
        (B.hG_strip_clean_global (idx a) c u t' s'
          (hs'.trans (by linarith [E2.hδs_str (idx a)]))
          (ht'.trans (E2.hδs_str (idx a)))
          (hEq.trans (D.hG_eq (idx a) t' s' (hs'.trans (by linarith [E2.hδs_rtop (idx a)]))
            (ht'.trans (E2.hδs_rtop (idx a)))))).2)
      (fun a p hp q hq0 hq1 hEq => by
        have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext k; fin_cases k <;> rfl
        rw [hqv] at hEq
        exact E2.hF_clr (idx a) (idx a) p hp (q 0) (q 1) hq0 hq1 hEq)
      (fun a p hp s' hs' => E2.hG_clr_self (idx a) p hp s' hs')
      (fun a b hab p hp t' s' hs' ht' =>
        E2.hG_clr_ne (idx a) (idx b) (fun h => hab (hidx_inj h)) p hp t' s' hs' ht')
      (fun a => D.hFin_par (idx a) c)
      (fun a p hp u hEq => ⟨D.hPar_hit_inner (idx a) c p u hp hEq, D.hTr_par (idx a) c p u hp hEq⟩)
      (fun a p hp u hEq u' hu' => D.hNoDP_par_par (idx a) c p u hp hEq u' hu')
      (fun a b hab p hp u hEq => D.hNoPar_cross (idx a) (idx b) (fun h => hab (hidx_inj h)) c p u hp hEq)
      (fun a p hp u hEq => by
        have hhi : p 1 = 1 - p 0 ^ 2 := by
          rcases hp.2 with hlo | hhi
          · by_cases hlt : |p 0| < 1
            · have hLoW := sub24_p_wCore_on_lower_bdry (D.W (idx a)) hp.1 hlo
              have hFeq := D.hF_eq (idx a) (p 0) 0
                (by linarith [hp.1, (D.W (idx a)).hrtop_pos])
                (by simp; linarith [(D.W (idx a)).hrtop_pos])
              exact absurd (hEq.symm.trans (hLoW.trans hFeq)) (B.hF_arc_off_T (idx a) c u (p 0) hlt)
            · have hsq : p 0 ^ 2 = 1 := by
                have hab : |p 0| = 1 := le_antisymm hp.1 (not_lt.mp hlt)
                rw [← sq_abs, hab]; norm_num
              linarith
          · exact hhi
        have hUp := sub24_p_wCore_on_upper_bdry (D.W (idx a)) hp.1 hhi
        have hGeq := D.hG_eq (idx a) 0 (p 0)
          (by linarith [hp.1, (D.W (idx a)).hrtop_pos])
          (by simp; linarith [(D.W (idx a)).hrtop_pos])
        exact ⟨hhi, (B.hG_strip_clean_global (idx a) c u 0 (p 0)
          (by linarith [hp.1, B.hδs0 (idx a)]) (by simp [(B.hδs0 (idx a)).le])
          (hEq.symm.trans (hUp.trans hGeq))).2⟩)
      (fun a b hab p hp q hq hEq => D.hCross_int (idx a) (idx b) (fun h => hab (hidx_inj h)) p hp q hq hEq)
      (fun a b hab p hp q hq => D.hTr_cross (idx a) (idx b) (fun h => hab (hidx_inj h)) p hp q hq)
      (fun a p hp b₁ q₁ b₂ q₂ hb₁ hb₂ hq₁ hq₂ h1 h2 => by
        obtain ⟨hj, hq⟩ := D.hCross_uniq (idx a) p hp (idx b₁) q₁ (idx b₂) q₂
          (fun h => hb₁ (hidx_inj h)) (fun h => hb₂ (hidx_inj h)) hq₁ hq₂ h1 h2
        exact ⟨hidx_inj hj, hq⟩)
      hKdisj_cl hLglob_cl hW_disj_K hW_disj_L hKobs_sub_L hBdy_sub_L
  let P_G (a : Fin s.card) : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ t_0 a ∧ |q 1| ≤ s_0 a}
  -- Helper: any subset `Z ⊆ L_global` avoided by `C0.C_par c` on `u` is avoided by `C'` on `u`.
  have hAvoid_subL : ∀ (Z : Set M), Z ⊆ L_global → ∀ (u : ClosedD2),
      (C0.C_par c).disc.core u ∉ Z → C'.disc.core u ∉ Z := fun Z hZL u hC0 => by
    by_cases hmem : ∃ a : Fin s.card, u.1 ∈ B.φ_G (idx a) '' P_G a
    · rcases hmem with ⟨a, ha⟩
      exact fun huZ => (hIn a u ha).1 (Or.inl (Or.inl (hZL huZ)))
    · push Not at hmem
      rw [hOut u hmem]; exact hC0
  -- Helper: full range of `C0.C_par c` avoids every `exactNeckAndSlab Qv m`.
  have hC0_disj_neckSlab (m : Qv.Q.S.κ) :
      Disjoint (Set.range (C0.C_par c).disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hNS
    by_cases hu : (u : Euc 2) ∈ OpenD2
    · exact Set.disjoint_left.mp (C0.hCpar_open_clear_v0Stage4Obs c) ⟨u, hu, rfl⟩
        (sub24_p_exactNeckAndSlab_subset_v0Stage4Obs Qv m hNS)
    · have hu1 : ‖(u : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2)
          (le_of_not_gt fun h => hu (mem_ball_zero_iff.mpr h))
      let pa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_sphere_zero_iff_norm.mpr hu1⟩
      have hCore_bdy : (C0.C_par c).disc.core u = (sub24_parCapBdry S1 C0.hG_eq c).map pa :=
        (C0.C_par c).disc.agrees_boundary pa
      rw [hCore_bdy] at hNS
      have hTor_mem : (sub24_parCapBdry S1 C0.hG_eq c).map pa ∈
          (S1.t c.1.1).torusMap c.1.2.1 '' modelPuncturedTorus4D := by
        cases hc : c.2
        · simp only [sub24_parCapBdry, hc, Bool.false_eq_true, ↓reduceIte]
          rw [C0.hB_A c.1.1 c.1.2.1 pa]
          exact ⟨torusBasisAMap pa, (sub24_p_torusBasisCore_mem_punctured u hu1).1, rfl⟩
        · simp only [sub24_parCapBdry, hc, ↓reduceIte]
          rw [C0.hB_B c.1.1 c.1.2.1 pa]
          exact ⟨torusBasisBMap pa, (sub24_p_torusBasisCore_mem_punctured u hu1).2, rfl⟩
      exact Set.disjoint_left.mp (hClear_car.2.1 m c.1.1 c.1.2.1) hTor_mem hNS
  have hSupport : Set.range C'.disc.framing ⊆ Set.range (C0.C_par c).disc.framing ∪
      ⋃ i : {i : B.Idx // B.parIdx i = c},
        (D.W i).Ψ_W '' Metric.thickening (D.W i).r_W parabLens4D := by
    refine hFrame.trans (Set.union_subset_union_right _ (hTrack.trans ?_))
    exact iUnion_subset fun a => Set.subset_iUnion_of_subset ⟨idx a,hidx_par a⟩ subset_rfl
  refine ⟨C', hCollar, hSupport, (cdxAstra25_stepF_support_slab_control C0 B D c).mono hSupport,
    ?_, ?_, ?_, ?_, ?_, hFinDP⟩
  · -- `Disjoint (Set.range C'.disc.core) (range (M_A1 m).core ∪ exactDualCore (M_B1 m))`
    intro m
    have hMB1_col : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        (E2.M_1 (m, true)).disc.framing p =
          (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p) := fun p hp =>
      (E2.hM1_collar (m, true) p hp).trans (outCaps.toF3S2.validB.hCollar m p hp)
    rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (E2.M_1 (m, true)) hMB1_col,
      Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ (hA | hNS | hB)
    · -- Hit with `M_A1 m = E2.M_1 (m, false)`:
      rcases hA with ⟨v, hvEq⟩
      by_cases hmem : ∃ a : Fin s.card, x.1 ∈ B.φ_G (idx a) '' P_G a
      · rcases hmem with ⟨a, ha⟩
        by_cases hβ : (m, false) = B.baseIdx (idx a)
        · by_cases hvIn : v.1 ∈ openF a
          · rcases hvIn with ⟨q, ⟨hq0, hq1⟩, hqEq⟩
            have hv_keep : v.1 ∈ B.φ_F (idx a) ''
                {q : Euc 2 | |q 0| ≤ 1 + E2.δ_s (idx a) ∧ |q 1| ≤ E2.δ_s (idx a)} :=
              ⟨q, ⟨hq0.le, hq1.le⟩, hqEq⟩
            have hM1_eq : (E2.M_1 (m, false)).disc.core v =
                (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.core v := by
              rw [hβ]; exact E2.hM1_keep (idx a) v hv_keep
            have hv_norm : ‖(v : Euc 2)‖ < 1 / 2 :=
              mem_ball_zero_iff.mp (B.hφF_ball (idx a)
                ⟨q, ⟨hq0.le.trans (by linarith [E2.hδs_str (idx a)]),
                     hq1.le.trans (E2.hδs_str (idx a))⟩, hqEq⟩)
            have hCore_eq_map : (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.core v =
                discCoreMap4D (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc v.1 := by
              have hv_eq : handleToEuc4 (v, ⟨0, mem_closedBall_self zero_le_one⟩) =
                  euc2ProdToEuc4 (v.1, 0) := rfl
              change (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.framing (v, ⟨0, _⟩) =
                (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.extMap (euc2ProdToEuc4 (v.1, 0))
              rw [← (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.extMap_eq]; rfl
            have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext l; fin_cases l <;> rfl
            have hΦ_eq : D.Φ' (idx a) (parabSheetF q) = (E2.M_1 (m, false)).disc.core v := by
              rw [hM1_eq, hCore_eq_map, ← hqEq, hqv]
              exact (D.hF_eq (idx a) (q 0) (q 1)
                (hq0.le.trans (by linarith [E2.hδs_rtop (idx a)]))
                (hq1.le.trans (E2.hδs_rtop (idx a)))).trans
                (B.hΦ_sheetF (idx a) (q 0) (q 1)
                  (hq0.le.trans (by linarith [E2.hδs_str (idx a)]))
                  (hq1.le.trans (E2.hδs_str (idx a))))
            exact (hIn a x ha).2 q hq0.le hq1.le (hvEq.symm.trans hΦ_eq.symm)
          · exact (hIn a x ha).1 (Or.inr ⟨v, hvIn, by rw [← hβ]; exact hvEq⟩)
        · exact (hIn a x ha).1 (Or.inl (Or.inr (Set.mem_iUnion.mpr
            ⟨(m, false), by simp only [hβ, ↓reduceIte]; exact ⟨v, hvEq⟩⟩)))
      · push Not at hmem
        rw [hOut x hmem] at hvEq
        rcases E2.hM1_mov (m, false) v with hUnch | ⟨-, -, hNoPar, -⟩
        · rw [hUnch] at hvEq
          obtain ⟨i, hiPar, -, hiPts⟩ := B.hCoverHits (m, false) c x v hvEq.symm
          let a : Fin s.card := e.symm ⟨i, (B.hIA_fin c).mem_toFinset.mpr hiPar⟩
          have hia : idx a = i := congrArg Subtype.val (e.apply_symm_apply _)
          have hx_in : x.1 ∈ B.φ_G (idx a) '' P_G a := by
            rw [hia]
            rcases hiPts with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 1], ⟨?_, ?_⟩, (B.hφG_pts i).1⟩
              · simp [(hts a).1.le]
              · simp; linarith [(hts a).2.2.1]
            · refine ⟨WithLp.toLp 2 ![(0 : ℝ), -1], ⟨?_, ?_⟩, (B.hφG_pts i).2⟩
              · simp [(hts a).1.le]
              · simp; linarith [(hts a).2.2.1]
          exact hmem a hx_in
        · exact hNoPar (Set.mem_iUnion.mpr ⟨c, x, hvEq.symm⟩)
    · -- Hit with `exactNeckAndSlab Qv m`:
      exact hAvoid_subL _ ((sub24_p_exactNeckAndSlab_subset_v0Stage4Obs Qv m).trans
        (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)) x
        (fun h => Set.disjoint_left.mp (hC0_disj_neckSlab m) ⟨x, rfl⟩ h) hNS
    · -- Hit with inner core of `M_B1 m = E2.M_1 (m, true)`:
      rcases hB with ⟨v, -, hvEq⟩
      by_cases hmem : ∃ a : Fin s.card, x.1 ∈ B.φ_G (idx a) '' P_G a
      · rcases hmem with ⟨a, ha⟩
        by_cases hβ : (m, true) = B.baseIdx (idx a)
        · by_cases hvIn : v.1 ∈ openF a
          · rcases hvIn with ⟨q, ⟨hq0, hq1⟩, hqEq⟩
            have hv_keep : v.1 ∈ B.φ_F (idx a) ''
                {q : Euc 2 | |q 0| ≤ 1 + E2.δ_s (idx a) ∧ |q 1| ≤ E2.δ_s (idx a)} :=
              ⟨q, ⟨hq0.le, hq1.le⟩, hqEq⟩
            have hM1_eq : (E2.M_1 (m, true)).disc.core v =
                (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.core v := by
              rw [hβ]; exact E2.hM1_keep (idx a) v hv_keep
            have hCore_eq_map : (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.core v =
                discCoreMap4D (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc v.1 := by
              change (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.framing (v, ⟨0, _⟩) =
                (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.extMap (euc2ProdToEuc4 (v.1, 0))
              rw [← (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.extMap_eq]; rfl
            have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext l; fin_cases l <;> rfl
            have hΦ_eq : D.Φ' (idx a) (parabSheetF q) = (E2.M_1 (m, true)).disc.core v := by
              rw [hM1_eq, hCore_eq_map, ← hqEq, hqv]
              exact (D.hF_eq (idx a) (q 0) (q 1)
                (hq0.le.trans (by linarith [E2.hδs_rtop (idx a)]))
                (hq1.le.trans (E2.hδs_rtop (idx a)))).trans
                (B.hΦ_sheetF (idx a) (q 0) (q 1)
                  (hq0.le.trans (by linarith [E2.hδs_str (idx a)]))
                  (hq1.le.trans (E2.hδs_str (idx a))))
            exact (hIn a x ha).2 q hq0.le hq1.le (hvEq.symm.trans hΦ_eq.symm)
          · exact (hIn a x ha).1 (Or.inr ⟨v, hvIn, by rw [← hβ]; exact hvEq⟩)
        · exact (hIn a x ha).1 (Or.inl (Or.inr (Set.mem_iUnion.mpr
            ⟨(m, true), by simp only [hβ, ↓reduceIte]; exact ⟨v, hvEq⟩⟩)))
      · push Not at hmem
        rw [hOut x hmem] at hvEq
        rcases E2.hM1_mov (m, true) v with hUnch | ⟨-, -, hNoPar, -⟩
        · have hvEq0 : (C0.C_par c).disc.core x = (sub24_baseCap0 outCaps (m, true)).disc.core v :=
            hvEq.symm.trans hUnch
          obtain ⟨i, hiPar, -, hiPts⟩ := B.hCoverHits (m, true) c x v hvEq0
          let a : Fin s.card := e.symm ⟨i, (B.hIA_fin c).mem_toFinset.mpr hiPar⟩
          have hia : idx a = i := congrArg Subtype.val (e.apply_symm_apply _)
          have hx_in : x.1 ∈ B.φ_G (idx a) '' P_G a := by
            rw [hia]
            rcases hiPts with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 1], ⟨?_, ?_⟩, (B.hφG_pts i).1⟩
              · simp [(hts a).1.le]
              · simp; linarith [(hts a).2.2.1]
            · refine ⟨WithLp.toLp 2 ![(0 : ℝ), -1], ⟨?_, ?_⟩, (B.hφG_pts i).2⟩
              · simp [(hts a).1.le]
              · simp; linarith [(hts a).2.2.1]
          exact hmem a hx_in
        · exact hNoPar (Set.mem_iUnion.mpr ⟨c, x, hvEq.symm⟩)
  · -- `Disjoint (C'.disc.core '' OpenD2) (S1.T c.1.1).stage.toThickened.thickening`
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
    exact hAvoid_subL _ (fun _ hx => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨c.1.1, hx⟩))) u
      (fun h => Set.disjoint_left.mp (C0.hCpar_open_disj_stage1 c c.1.1) ⟨u, hu, rfl⟩ h)
  · -- `Disjoint (Set.range C'.disc.core) (v5cStage1ExtObstacle S1 c.1.1)`
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩
    exact hAvoid_subL _ (s24c_v5cExt_subset_stage1Obs Qv hLift S1 _ c.1.1) u
      (fun h => Set.disjoint_left.mp (C0.hCpar_clear_ext c) ⟨u, rfl⟩ h)
  · -- `Disjoint (C'.disc.core '' OpenD2) (v0Stage4Obs Qv)`
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
    exact hAvoid_subL _ (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _) u
      (fun h => Set.disjoint_left.mp (C0.hCpar_open_clear_v0Stage4Obs c) ⟨u, hu, rfl⟩ h)
  · -- `∀ m, Disjoint (C'.disc.core '' OpenD2) (scaledEmbed '' v0ModelArchedCrescent)`
    intro m; rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
    exact hAvoid_subL _ (sub24_p_crescent_subset_stage1Obs Qv hLift S1 _ m) u
      (fun h => Set.disjoint_left.mp (C0.hCpar_open_clear_crescent c m) ⟨u, hu, rfl⟩ h)


#print axioms cdxAstra25_stepF_move_with_support
#print axioms cdxAstra25_stepF_support_slab_control
#print axioms cdxAstra25_partner_guide_neighborhood
#print axioms cdxAstra25_partner_guide_neighborhood_at_Whit
end Poincare4DModern.Core
