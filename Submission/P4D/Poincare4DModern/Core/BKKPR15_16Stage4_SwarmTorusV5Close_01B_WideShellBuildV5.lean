import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_01A_WideShellEngineV5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #63 — Frontier #3 `v5_canon` Closer — Module 01B: V5 Wide-Shell Branch Builder & Choice Preparation
(`BKKPR15_16Stage4_SwarmTorusV5Close_01B_WideShellBuildV5`)

1. **`swarmV5Close_wideShell_prepare_and_build`**:
   Obstruction-6 & Obstruction-8-free V5 post-`y_min`/post-`r_punc` wide-shell multi-puncture branch
   builder targeting ANY closed lower set `S_lower` containing `Set.range b.map` (either the full 4D
   thickening `(S1.T k).stage.toThickened.thickening` OR its 2D core before radial-stretch push-forward!).
2. **`SwarmV5CloseWideShellChoice` & `SwarmV5CloseWideShellChoice.prepare`**:
   Uniform Phase-1 preparation of `.embedded` and `.widePunctured` choices for the V5 global
   three-phase locally-finite assembler in Module `01C`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ThinNormalHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma v5c_thinNormal_injective {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (hInj : Function.Injective C.disc.framing)
    {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    Function.Injective (C.thinNormal hρ0 hρ1 hr0 hr1).disc.framing := by
  intro p q hEq
  have hpq := hInj hEq
  dsimp only at hpq
  have h1 : p.1 = q.1 := by simpa using congrArg Prod.fst hpq
  have h2_val : thinNormalScale ρ r₀ ‖(p.1 : Euc 2)‖ • (p.2 : Euc 2) =
      thinNormalScale ρ r₀ ‖(q.1 : Euc 2)‖ • (q.2 : Euc 2) :=
    congrArg (fun x : StandardHandle => (x.2 : Euc 2)) hpq
  rw [h1] at h2_val
  have hs_pos : 0 < thinNormalScale ρ r₀ ‖(q.1 : Euc 2)‖ :=
    lt_of_lt_of_le hρ0 (thinNormalScale_bounds hρ1 _).1
  exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) hs_pos.ne' h2_val))

lemma v5c_thinNormal_open_sub {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    (C.thinNormal hρ0 hρ1 hr0 hr1).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
  rintro _ ⟨p, hp, rfl⟩
  let s : ℝ := thinNormalScale ρ r₀ ‖(p.1 : Euc 2)‖
  have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  exact ⟨(p.1, ⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩), hp, rfl⟩

lemma v5c_thinNormal_mem_collar {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {ρ' r₀ r_c : ℝ}
    (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0_pos : 0 < r₀) (hr0_lt1 : r₀ < 1)
    {p : StandardHandle} (hp : r_c ≤ ‖(p.1 : Euc 2)‖) :
    (C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1).disc.framing p ∈
      C.disc.framing '' {q : StandardHandle | r_c ≤ ‖(q.1 : Euc 2)‖} := by
  let s : ℝ := thinNormalScale ρ' r₀ ‖(p.1 : Euc 2)‖
  have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
  refine ⟨(p.1, ⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩), hp, rfl⟩

lemma v5c_thinNormal_mem_collar_open {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {ρ' r₀ r_c : ℝ}
    (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0_pos : 0 < r₀) (hr0_lt1 : r₀ < 1)
    {p : StandardHandle} (hp : r_c ≤ ‖(p.1 : Euc 2)‖) (hpo : (p.1 : Euc 2) ∈ OpenD2) :
    (C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1).disc.framing p ∈
      C.disc.framing '' {q : StandardHandle | r_c ≤ ‖(q.1 : Euc 2)‖ ∧ (q.1 : Euc 2) ∈ OpenD2} := by
  let s : ℝ := thinNormalScale ρ' r₀ ‖(p.1 : Euc 2)‖
  have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
  refine ⟨(p.1, ⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩), ⟨hp, hpo⟩, rfl⟩

lemma v5c_thinNormal_framing_eq_of_le {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {ρ' r₀ : ℝ}
    (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0_pos : 0 < r₀) (hr0_lt1 : r₀ < 1)
    {p : StandardHandle} (hp : ‖(p.1 : Euc 2)‖ ≤ r₀) :
    (C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1).disc.framing p =
      C.disc.framing (p.1, ⟨ρ' • (p.2 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ'0.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩) := by
  let q : StandardHandle := (p.1, ⟨ρ' • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ'0.le]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩)
  rw [← (C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1).disc.extMap_eq p]
  change (C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1).disc.extMap (euc2ProdToEuc4 (p.1.1, p.2.1)) = _
  rw [SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hp]
  exact C.disc.extMap_eq q

end ThinNormalHelpers

section WideShellBuildV5

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **V5 Post-`y_min`/Post-`r_punc` Wide-Shell Branch Builder (`swarmV5Close_wideShell_prepare_and_build`)**:
Emits a width-parameterized `.punctured` `SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower`
whose body stays strictly inside `C'.disc.framing '' K_base ∪ ⋃ j, (R j).wideShellEnv (y_min j) (r_punc j)`
(free of BOTH Obstruction 6 AND Obstruction 8!). -/
theorem swarmV5Close_wideShell_prepare_and_build
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {S_lower : Set M} (hS_cl : IsClosed S_lower) (hb_sub : Set.range b.map ⊆ S_lower)
    (C : SmoothCap4D b) {g : ℕ} (hg : 1 ≤ g)
    (R : Fin g → SwarmV5CloseTransversePunctureRoute Qv hLift C)
    (hu_gap_max : Pairwise fun j₁ j₂ => (R j₁).r_start_max + (R j₂).r_start_max < ‖(R j₁).u_s - (R j₂).u_s‖)
    (hCore_inj_off : Set.InjOn C.disc.core {u : ClosedD2 | ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s})
    (hEnv_pw : Pairwise fun j₁ j₂ : Fin g => Disjoint (R j₁).hollowEnv (R j₂).hollowEnv)
    (hEnv_K : ∀ j, Disjoint (R j).hollowEnv (stage3WhitneyObstacle P Qv.Q.S.F'))
    {r_col : ℝ} (hrcol0 : 0 < r_col) (hrcol1 : r_col < 1)
    (hC_collar_lower : Disjoint
      (C.disc.framing '' {p : StandardHandle | r_col ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2}) S_lower)
    (hC_core_punc_lower : Disjoint
      (C.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s}) S_lower)
    (hEnv_lower : ∀ j, Disjoint (R j).hollowEnv S_lower)
    (CA : ∀ (j : Fin g) (sgn : Bool),
      SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
        (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
        (offset := 8 * (R j).α)
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
    (CB : ∀ (j : Fin g) (sgn : Bool),
      SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
        (offset := -(8 * (R j).α))
        (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
    (hCA_fin : ∀ j sgn, (CA j sgn).disc.doublePoints.Finite)
    (hCB_fin : ∀ j sgn, (CB j sgn).disc.doublePoints.Finite)
    (hCA_disj_env : ∀ j sgn, Disjoint (swarmTwoRoundOpenCap (CA j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv))
    (hCB_disj_env : ∀ j sgn, Disjoint (swarmTwoRoundOpenCap (CB j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv))
    (hCA_sm : ∀ j sgn, HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius η_branch) (Set.range (CA j sgn).disc.framing))
    (hCB_sm : ∀ j sgn, HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius η_branch) (Set.range (CB j sgn).disc.framing))
    (hC_small : HasControlDiameter r (SwarmV5.swarmTwoRoundBranchSubRadius η_branch) (Set.range C.disc.framing))
    (hEnv_small : ∀ j, HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius η_branch) (R j).hollowEnv) :
    ∃ (sgn : Fin g → Bool) (r_punc y_min : Fin g → ℝ) (ρ_self_max r_self_min : ℝ),
      (∀ j, 0 < r_punc j ∧ r_punc j ≤ (R j).r_start_max ∧ r_punc j < (R j).r_H / 4 ∧ 0 < y_min j) ∧
      0 < ρ_self_max ∧ ρ_self_max ≤ 1 ∧ 0 < r_self_min ∧ r_self_min < 1 ∧
      r_col ≤ r_self_min ∧
      (∀ (ρ' r₀ : ℝ) (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (_hρ'_le : ρ' ≤ ρ_self_max)
        (hr0_pos : 0 < r₀) (_hr0_ge : r_self_min ≤ r₀) (hr0_lt1 : r₀ < 1),
        let C' := C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
        ∃ B : SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower,
          B.bodyEnv ⊆
            C'.disc.framing '' {p : StandardHandle | ∀ j, r_punc j ≤ ‖(p.1 : Euc 2) - (R j).u_s‖} ∪
            ⋃ j, (R j).wideShellEnv (y_min j) (r_punc j) ∧
          B.openCapsEnv = (⋃ j, swarmTwoRoundOpenCap (CA j (sgn j))) ∪ (⋃ j, swarmTwoRoundOpenCap (CB j (sgn j))) ∧
          HasControlDiameter r η_branch (B.bodyEnv ∪ B.openCapsEnv)) := by
  classical
  have hFam (j : Fin g) :=
    SwarmV5.exists_close3_glued_parTorus_family Qv hLift (R j).l_t (R j).hα0 (R j).hα (R j).hρ0 (R j).hρ
      (R j).hUE_open (R j).hE_cd (R j).hE_bij (R j).hE_inj
      (R j).hL (R j).hRcap (R j).hεcap (R j).hrH0 (R j).hrH_lt (R j).hrs_max (R j).hρ_max_in
      (R j).hBox_sub (R j).hHs_cd (R j).hHs0 (R j).hHs_bij (R j).hAs_bij (R j).hHs_axis
      (R j).hHs_sub (R j).hHs_eq (R j).hHe_cd (R j).hHe0 (R j).hHe_bij (R j).hAe_bij
      (R j).hHe_axis (R j).hHe_sub (R j).hHe_eq (R j).hBox_disj_far
  choose sgn r_punc ρ_nmax y_min hrp0 hrp_max hrp_rH hρn0 hρn_in hρn_le1 hρn_rH hymin hGlue using hFam
  let K_base : Set ClosedD2 := {u : ClosedD2 | ∀ j : Fin g, r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖}
  have hKbase_cl : IsClosed K_base := by
    have hEq : K_base = ⋂ j : Fin g, {u : ClosedD2 | r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖} := by
      ext u; simp [K_base]
    rw [hEq]
    exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
  have hKbase_inj : Set.InjOn C.disc.core K_base :=
    hCore_inj_off.mono (by
      intro u hu j heq
      have hle : r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖ := hu j
      rw [heq, sub_self, norm_zero] at hle; linarith [hrp0 j])
  obtain ⟨r_inj, ρ_inj, hrinj0, hrinj1, hρinj0, hρinj1, hThinInj⟩ :=
    C.exists_thinNormal_injOn_punctured_v5 hKbase_cl hKbase_inj
  have hColEach (j : Fin g) : ∃ r_b : ℝ, 0 < r_b ∧ r_b < 1 ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | r_b ≤ ‖(p.1 : Euc 2)‖})
        ((R j).wideShellEnv (y_min j) (r_punc j)) :=
    geom2B_exists_collar_disj_closed C ((R j).isCompact_wideShellEnv (y_min j) (r_punc j)).isClosed
      ((hEnv_lower j).symm.mono hb_sub ((R j).wideShellEnv_subset_hollowEnv (hymin j) (hrp0 j)))
  choose r_bdy hrb0 hrb1 hrb_disj using hColEach
  have hShellEach (j : Fin g) : ∃ ρ_sh : ℝ, 0 < ρ_sh ∧ ρ_sh ≤ 1 ∧
      Disjoint
        (C.disc.framing '' {p : StandardHandle | (R j).r_H / 2 ≤ ‖(p.1 : Euc 2) - (R j).u_s‖ ∧ ‖(p.2 : Euc 2)‖ ≤ ρ_sh})
        ((R j).E '' close3WideShellGuideBox (R j).L (R j).R_cap (R j).ε_cap (y_min j)) := by
    have hKu : IsClosed {u : ClosedD2 | (R j).r_H / 2 ≤ ‖(u : Euc 2) - (R j).u_s‖} :=
      isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
    have hF : IsClosed ((R j).E '' close3WideShellGuideBox (R j).L (R j).R_cap (R j).ε_cap (y_min j)) :=
      ((isCompact_close3WideShellGuideBox _ _ _ _).image_of_continuousOn
        ((R j).hE_cd.continuousOn.mono fun _ hp => (R j).hBox_sub hp.1)).isClosed
    have hSub : close3WideShellGuideBox (R j).L (R j).R_cap (R j).ε_cap (y_min j) ⊆
        SwarmV5.close3HollowGuideBox (R j).L (R j).R_cap (R j).ε_cap := by
      intro p hp
      refine ⟨hp.1, fun h0 => ?_⟩
      have hle := hp.2; rw [h0, norm_zero] at hle; linarith [hymin j]
    exact geom2B_exists_thinNormal_disj_closed C hKu hF
      ((R j).hHollowBox_disj_core_far.mono_right (Set.image_mono hSub))
  choose ρ_sh hρsh0 hρsh1 hρsh_disj using hShellEach
  have hTorEach (j : Fin g) : ∃ ρ_t : ℝ, 0 < ρ_t ∧ ρ_t ≤ 1 ∧
      Disjoint
        (C.disc.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ρ_t})
        ((SwarmV5.swarmLiftParTorus Qv hLift (R j).l_t false
          (show |(R j).α| ≤ 1 / 16 by rw [abs_of_pos (R j).hα0]; linarith [(R j).hα]) (R j).hρ0
          (by linarith [(R j).hα, (R j).hρ])).torusMap '' (swarmFullThickTorus4D \ SwarmV5.close3ChordBall (r_punc j))) := by
    let T := SwarmV5.swarmLiftParTorus Qv hLift (R j).l_t false
      (show |(R j).α| ≤ 1 / 16 by rw [abs_of_pos (R j).hα0]; linarith [(R j).hα]) (R j).hρ0
      (by linarith [(R j).hα, (R j).hρ])
    have hT_cl : IsClosed (T.torusMap '' (swarmFullThickTorus4D \ SwarmV5.close3ChordBall (r_punc j))) :=
      ((swarmV5Close_isCompact_diff_chordBall (r_punc j)).image_of_continuousOn
        (T.htor_cd.continuousOn.mono (by exact fun z hz => T.htor_dom_full hz.1))).isClosed
    have hCoreDisj : Disjoint (C.disc.core '' (Set.univ : Set ClosedD2))
        (T.torusMap '' (swarmFullThickTorus4D \ SwarmV5.close3ChordBall (r_punc j))) := by
      rw [Set.image_univ]
      exact (R j).hTorus_disj_core.mono_right (Set.image_mono (swarmV5Close_diff_chordBall_subset_punctured (hrp0 j)))
    obtain ⟨ρ_t, hρt0, hρt1, hdisj⟩ := geom2B_exists_thinNormal_disj_closed C isClosed_univ hT_cl hCoreDisj
    exact ⟨ρ_t, hρt0, hρt1, hdisj.mono_left (Set.image_mono (by intro p hp; exact ⟨trivial, hp⟩))⟩
  choose ρ_tor hρtor0 hρtor1 hρtor_disj using hTorEach
  let K_inLow : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_col ∧ u ∈ K_base}
  have hKinLow_cl : IsClosed K_inLow :=
    (isClosed_le continuous_subtype_val.norm continuous_const).inter hKbase_cl
  have hKinLow_core : Disjoint (C.disc.core '' K_inLow) S_lower :=
    hC_core_punc_lower.mono_left (Set.image_mono (by
      intro u hu
      refine ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt hu.1 hrcol1), fun j heq => ?_⟩
      have hle : r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖ := hu.2 j
      rw [heq, sub_self, norm_zero] at hle; linarith [hrp0 j]))
  obtain ⟨ρ_low, hρlow0, hρlow1, hρlow_disj⟩ :=
    geom2B_exists_thinNormal_disj_closed C hKinLow_cl hS_cl hKinLow_core
  have hFin_ne : (Finset.univ : Finset (Fin g)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let m_rad : ℝ := Finset.univ.sup' hFin_ne fun j => ‖(R j).u_s‖ + (R j).r_H / 2
  have hm_lt1 : m_rad < 1 := (Finset.sup'_lt_iff hFin_ne).mpr fun j _ => (R j).hu_s_rH
  let m_bdy : ℝ := Finset.univ.sup' hFin_ne r_bdy
  have hmb_lt1 : m_bdy < 1 := (Finset.sup'_lt_iff hFin_ne).mpr fun j _ => hrb1 j
  let r_self_min : ℝ := max (max r_col r_inj) (max m_bdy ((m_rad + 1) / 2))
  have hrmin0 : 0 < r_self_min := lt_of_lt_of_le hrcol0 ((le_max_left _ _).trans (le_max_left _ _))
  have hrmin1 : r_self_min < 1 := max_lt (max_lt hrcol1 hrinj1) (max_lt hmb_lt1 (by linarith))
  have hrcol_le : r_col ≤ r_self_min := (le_max_left _ _).trans (le_max_left _ _)
  let ρ_n_inf : ℝ := Finset.univ.inf' hFin_ne ρ_nmax
  let ρ_sh_inf : ℝ := Finset.univ.inf' hFin_ne ρ_sh
  let ρ_tor_inf : ℝ := Finset.univ.inf' hFin_ne ρ_tor
  let ρ_self_max : ℝ := min (min ρ_inj ρ_low) (min ρ_n_inf (min ρ_sh_inf ρ_tor_inf))
  have hρmax0 : 0 < ρ_self_max := lt_min (lt_min hρinj0 hρlow0)
    (lt_min ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => hρn0 j)
      (lt_min ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => hρsh0 j)
        ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => hρtor0 j)))
  have hρmax1 : ρ_self_max ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans hρinj1
  refine ⟨sgn, r_punc, y_min, ρ_self_max, r_self_min,
    fun j => ⟨hrp0 j, hrp_max j, hrp_rH j, hymin j⟩, hρmax0, hρmax1, hrmin0, hrmin1, hrcol_le, ?_⟩
  intro ρ' r₀ hρ'0 hρ'1 hρ'_le hr0_pos hr0_ge hr0_lt1
  have hr_inj_le : r_inj ≤ r₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hr0_ge
  have hr_col_le_r0 : r_col ≤ r₀ := hrcol_le.trans hr0_ge
  have hr_bdy_le : ∀ j, r_bdy j ≤ r₀ := fun j =>
    ((Finset.le_sup' (f := r_bdy) (Finset.mem_univ j)).trans (le_max_left _ _)).trans
      ((le_max_right _ _).trans hr0_ge)
  have hu_rH_lt_r0 : ∀ j, ‖(R j).u_s‖ + (R j).r_H / 2 < r₀ := fun j => by
    have hle : ‖(R j).u_s‖ + (R j).r_H / 2 ≤ m_rad :=
      Finset.le_sup' (f := fun j => ‖(R j).u_s‖ + (R j).r_H / 2) (Finset.mem_univ j)
    exact lt_of_lt_of_le (by linarith) (((le_max_right _ _).trans (le_max_right _ _)).trans hr0_ge)
  have hu_65_lt_r0 : ∀ j, ‖(R j).u_s‖ + (65 / 64 : ℝ) * r_punc j < r₀ := fun j => by
    linarith [hrp0 j, hrp_rH j, hu_rH_lt_r0 j, (R j).hrH0]
  have hu_in : ∀ j, ‖(R j).u_s‖ + r_punc j < 1 := fun j => by linarith [hu_65_lt_r0 j, hrp0 j]
  have hu_gap : Pairwise fun j₁ j₂ => r_punc j₁ + r_punc j₂ < ‖(R j₁).u_s - (R j₂).u_s‖ :=
    fun j₁ j₂ hne => by linarith [hu_gap_max hne, hrp_max j₁, hrp_max j₂]
  have hρ'_le_inj : ρ' ≤ ρ_inj := hρ'_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ'_le_low : ρ' ≤ ρ_low := hρ'_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ'_le_nmax : ∀ j, ρ' ≤ ρ_nmax j := fun j =>
    hρ'_le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (Finset.inf'_le _ (Finset.mem_univ j)))
  have hρ'_le_sh : ∀ j, ρ' ≤ ρ_sh j := fun j =>
    hρ'_le.trans (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans
      (Finset.inf'_le _ (Finset.mem_univ j)))
  have hρ'_le_tor : ∀ j, ρ' ≤ ρ_tor j := fun j =>
    hρ'_le.trans (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans
      (Finset.inf'_le _ (Finset.mem_univ j)))
  let C' : SmoothCap4D b := C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
  let G (j : Fin g) := Classical.choice (hGlue j ρ' hρ'0 (hρ'_le_nmax j))
  have hG_sub_ws (j : Fin g) : (G j).torusMap '' modelPuncturedTorus4D ⊆ (R j).wideShellEnv (y_min j) (r_punc j) := by
    refine (G j).himage_subset.trans (union_subset subset_union_left ?_)
    rw [(R j).parTorus_diff_image_eq_false (sgn j) (r_punc j)]
    exact subset_union_right
  have hG_sub_hol (j : Fin g) : (G j).torusMap '' modelPuncturedTorus4D ⊆ (R j).hollowEnv :=
    (hG_sub_ws j).trans ((R j).wideShellEnv_subset_hollowEnv (hymin j) (hrp0 j))
  have hC'_sub : Set.range C'.disc.framing ⊆ Set.range C.disc.framing :=
    C.thinNormal_range_subset hρ'0 hρ'1 hr0_pos hr0_lt1
  have hseam_glue' : ∀ (j : Fin g) (p : attachingRegion),
      C'.disc.extMap (handleToEuc4 (⟨(R j).u_s + r_punc j • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff]
        calc ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖
            ≤ ‖(R j).u_s‖ + ‖r_punc j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖(R j).u_s‖ + r_punc j := by rw [norm_smul, Real.norm_of_nonneg (hrp0 j).le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
      (G j).torusMap (torusThickMap
        ((G j).seamParam ⟨p.1.1.1, p.2⟩).1.1.1 ((G j).seamParam ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) := by
    intro j p
    have hnorm_le : ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖ ≤ r₀ := by
      have h1 : ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖ ≤ ‖(R j).u_s‖ + r_punc j := by
        calc ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖
            ≤ ‖(R j).u_s‖ + ‖r_punc j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖(R j).u_s‖ + r_punc j := by rw [norm_smul, Real.norm_of_nonneg (hrp0 j).le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
      linarith [hu_65_lt_r0 j, hrp0 j]
    change C'.disc.extMap (euc2ProdToEuc4 ((R j).u_s + r_punc j • (p.1.1 : Euc 2), p.1.2.1)) = _
    rw [SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hnorm_le]
    exact (G j).hseam_glue p
  have hbase_inter : ∀ j : Fin g,
      (C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, r_punc l ≤ ‖(p.1 : Euc 2) - (R l).u_s‖})) ∩
        ((G j).torusMap '' modelPuncturedTorus4D) =
      C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (R j).u_s‖ = r_punc j}) := by
    intro j; ext y; constructor
    · rintro ⟨⟨_, ⟨p, hp_all, rfl⟩, rfl⟩, ⟨z, hz_dom, hz_eq⟩⟩
      rcases (G j).himage_cases z hz_dom with ⟨hz_cd, hq_lo, hq_hi, pE, hpE_box, hpE_ymin, hz_E⟩ | ⟨w, hw_diff, _, hz_par⟩
      · rcases eq_or_lt_of_le hq_lo with hq_eq | hq_gt
        · obtain ⟨u, v, hu1, hv1, hz_st⟩ := (G j).hbdry_eq_start z hz_dom hz_cd hq_eq.symm
          have hu_le_r0 : ‖(R j).u_s + r_punc j • u‖ ≤ r₀ := by
            have h1 : ‖(R j).u_s + r_punc j • u‖ ≤ ‖(R j).u_s‖ + r_punc j := by
              calc ‖(R j).u_s + r_punc j • u‖ ≤ ‖(R j).u_s‖ + ‖r_punc j • u‖ := norm_add_le _ _
                _ = ‖(R j).u_s‖ + r_punc j := by rw [norm_smul, Real.norm_of_nonneg (hrp0 j).le, hu1, mul_one]
            linarith [hu_65_lt_r0 j, hrp0 j]
          let qH : StandardHandle :=
            (⟨(R j).u_s + r_punc j • u, mem_closedBall_zero_iff.mpr (hu_le_r0.trans hr0_lt1.le)⟩,
             ⟨v, mem_closedBall_zero_iff.mpr hv1⟩)
          refine ⟨handleToEuc4 qH, ⟨qH, ?_, rfl⟩, ?_⟩
          · change ‖(R j).u_s + r_punc j • u - (R j).u_s‖ = r_punc j
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hrp0 j).le, hu1, mul_one]
          · change C'.disc.extMap (euc2ProdToEuc4 ((R j).u_s + r_punc j • u, v)) = _
            rw [SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hu_le_r0, ← hz_st, hz_eq]
        · exfalso
          by_cases hnear : ‖(p.1 : Euc 2) - (R j).u_s‖ ≤ (R j).r_H / 2
          · have hp_le_r0 : ‖(p.1 : Euc 2)‖ ≤ r₀ := by
              have htri := norm_add_le (R j).u_s ((p.1 : Euc 2) - (R j).u_s)
              rw [add_sub_cancel] at htri; linarith [hu_rH_lt_r0 j]
            have hp_ext : C'.disc.extMap (handleToEuc4 p) =
                C.disc.extMap (euc2ProdToEuc4 ((R j).u_s + ((p.1 : Euc 2) - (R j).u_s), ρ' • (p.2 : Euc 2))) := by
              rw [add_sub_cancel]; exact SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hp_le_r0
            have hws : ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ' := by
              rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
              exact mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)
            exact (G j).hneck_disj_start_near z hz_dom hz_cd hq_gt hq_hi
              ((p.1 : Euc 2) - (R j).u_s) (ρ' • (p.2 : Euc 2)) (hp_all j) hnear hws (hz_eq.trans hp_ext)
          · push Not at hnear
            by_cases hcol : r₀ ≤ ‖(p.1 : Euc 2)‖
            · exact Set.disjoint_left.mp (hrb_disj j)
                (C'.disc.extMap_eq p ▸ v5c_thinNormal_mem_collar C hρ'0 hρ'1 hr0_pos hr0_lt1 ((hr_bdy_le j).trans hcol))
                (Or.inl ⟨pE, ⟨hpE_box, hpE_ymin⟩, hz_E.symm.trans hz_eq⟩)
            · push Not at hcol
              have hws_le : ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ_sh j := by
                rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
                exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ'_le_sh j)
              have hp_eq := (C'.disc.extMap_eq p).trans
                (v5c_thinNormal_framing_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hcol.le)
              exact Set.disjoint_left.mp (hρsh_disj j)
                ⟨(p.1, ⟨ρ' • (p.2 : Euc 2), by rw [mem_closedBall_zero_iff]; exact hws_le.trans (hρsh1 j)⟩),
                  ⟨hnear.le, hws_le⟩, hp_eq.symm⟩
                ⟨pE, ⟨hpE_box, hpE_ymin⟩, hz_E.symm.trans hz_eq⟩
      · exfalso
        have hz_in_T : (G j).torusMap z ∈
            (SwarmV5.swarmLiftParTorus Qv hLift (R j).l_t false
              (show |(R j).α| ≤ 1 / 16 by rw [abs_of_pos (R j).hα0]; linarith [(R j).hα]) (R j).hρ0
              (by linarith [(R j).hα, (R j).hρ])).torusMap '' (swarmFullThickTorus4D \ SwarmV5.close3ChordBall (r_punc j)) := by
          rw [← (R j).parTorus_diff_image_eq_false (sgn j) (r_punc j), hz_par]; exact ⟨w, hw_diff, rfl⟩
        by_cases hcol : r₀ ≤ ‖(p.1 : Euc 2)‖
        · exact Set.disjoint_left.mp (hrb_disj j)
            (C'.disc.extMap_eq p ▸ v5c_thinNormal_mem_collar C hρ'0 hρ'1 hr0_pos hr0_lt1 ((hr_bdy_le j).trans hcol))
            (Or.inr (hz_eq ▸ hz_in_T))
        · push Not at hcol
          have hws_le : ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ_tor j := by
            rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
            exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ'_le_tor j)
          have hp_eq := (C'.disc.extMap_eq p).trans
            (v5c_thinNormal_framing_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hcol.le)
          exact Set.disjoint_left.mp (hρtor_disj j)
            ⟨(p.1, ⟨ρ' • (p.2 : Euc 2), by rw [mem_closedBall_zero_iff]; exact hws_le.trans (hρtor1 j)⟩),
              hws_le, hp_eq.symm⟩ (hz_eq ▸ hz_in_T)
    · rintro ⟨_, ⟨p, hp_eq, rfl⟩, rfl⟩
      have hp_eq' : ‖(p.1 : Euc 2) - (R j).u_s‖ = r_punc j := hp_eq
      refine ⟨?_, ?_⟩
      · refine ⟨handleToEuc4 p, ⟨p, fun l => ?_, rfl⟩, rfl⟩
        by_cases hlj : l = j
        · subst hlj; exact hp_eq'.ge
        · have hgap := hu_gap hlj
          have htri := norm_sub_le ((p.1 : Euc 2) - (R l).u_s) ((p.1 : Euc 2) - (R j).u_s)
          rw [show ((p.1 : Euc 2) - (R l).u_s) - ((p.1 : Euc 2) - (R j).u_s) = (R j).u_s - (R l).u_s by abel,
            norm_sub_rev (R j).u_s (R l).u_s] at htri; linarith [hp_eq']
      · let u' : Euc 2 := (r_punc j)⁻¹ • ((p.1 : Euc 2) - (R j).u_s)
        have hu'_norm : ‖u'‖ = 1 := by
          dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrp0 j).le), hp_eq',
            inv_mul_cancel₀ (hrp0 j).ne']
        obtain ⟨z, hz_dom, -, hz_eq⟩ := (G j).hseam_collar_eq u' (p.2 : Euc 2)
          (by rw [hu'_norm]; norm_num) hu'_norm.le (mem_closedBall_zero_iff.mp p.2.2)
        have hp_le_r0 : ‖(p.1 : Euc 2)‖ ≤ r₀ := by
          have htri := norm_add_le (R j).u_s ((p.1 : Euc 2) - (R j).u_s)
          rw [add_sub_cancel] at htri; linarith [hp_eq', hu_65_lt_r0 j, hrp0 j]
        refine ⟨z, hz_dom, ?_⟩
        rw [hz_eq]
        have hu_rec : (R j).u_s + r_punc j • u' = (p.1 : Euc 2) := by
          dsimp only [u']; rw [smul_smul, mul_inv_cancel₀ (hrp0 j).ne', one_smul, add_sub_cancel]
        rw [hu_rec]
        exact (SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hp_le_r0).symm
  have hC'_punc_lower : Disjoint
      (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, r_punc j ≤ ‖(p.1 : Euc 2) - (R j).u_s‖})
      S_lower := by
    rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp_open, hp_punc⟩, rfl⟩ hyS
    by_cases hcol : r_col ≤ ‖(p.1 : Euc 2)‖
    · exact Set.disjoint_left.mp hC_collar_lower
        (v5c_thinNormal_mem_collar_open C hρ'0 hρ'1 hr0_pos hr0_lt1 hcol hp_open) hyS
    · push Not at hcol
      have hws_le : ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ_low := by
        rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
        exact (mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ'_le_low
      have hp_eq := v5c_thinNormal_framing_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 (hcol.le.trans hr_col_le_r0)
      exact Set.disjoint_left.mp hρlow_disj
        ⟨(p.1, ⟨ρ' • (p.2 : Euc 2), by rw [mem_closedBall_zero_iff]; exact hws_le.trans hρlow1⟩),
          ⟨⟨hcol.le, hp_punc⟩, hws_le⟩, hp_eq.symm⟩ hyS
  have hBodySub_hol :
      C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, r_punc l ≤ ‖(p.1 : Euc 2) - (R l).u_s‖}) ∪
        (⋃ l : Fin g, (G l).torusMap '' modelPuncturedTorus4D) ⊆
      Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv := by
    refine union_subset ?_ ((iUnion_mono hG_sub_hol).trans subset_union_right)
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; rw [C'.disc.extMap_eq p]; exact Or.inl (hC'_sub ⟨p, rfl⟩)
  let bA (j : Fin g) :=
    (preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
      (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc (sgn j)
      (offset := 8 * (R j).α)
      (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
      (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])
  let bB (j : Fin g) :=
    (preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc (sgn j)
      (offset := -(8 * (R j).α))
      (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
      (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])
  let B : SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower :=
    .punctured C' g hg (fun j => (R j).u_s) r_punc hrp0 hu_in hu_gap
      (hThinInj hρ'0 hρ'1 hr0_pos hr0_lt1 hr_inj_le hρ'_le_inj)
      (fun j => (G j).torusMap) (fun j => (G j).torusOpenDom)
      (fun j => (G j).htor_open) (fun j => (G j).htor_cd) (fun j => (G j).htor_bij)
      (fun j => (G j).htor_dom) (fun j => (G j).htor_inj)
      (fun j₁ j₂ hne => (hEnv_pw hne).mono (hG_sub_hol j₁) (hG_sub_hol j₂))
      (fun j => (hEnv_K j).mono_left (hG_sub_hol j))
      (fun j => (G j).seamParam) hseam_glue' hbase_inter
      (fun j p hp hpv => SwarmV5.r2p_seam_open_of_close3 C hρ'0 hρ'1 hr0_pos hr0_lt1
        (fun l => (R l).u_s) r_punc hrp0 hu_65_lt_r0 hu_gap j (G j).hseam_collar_eq p hp hpv)
      bA bB
      (fun j p => ((Qv.capSmooth (R j).l_t (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubCap
        (sgn j) (offset := 8 * (R j).α)
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])).disc.agrees_boundary p |>.symm.trans ((G j).hbasisA p).symm)
      (fun j p => ((Qv.capSmooth (R j).l_t (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubCap
        (sgn j) (offset := -(8 * (R j).α))
        (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])).disc.agrees_boundary p |>.symm.trans ((G j).hbasisB p).symm)
      (fun j => CA j (sgn j)) (fun j => CB j (sgn j))
      (fun j => (hCA_disj_env j (sgn j)).mono_right hBodySub_hol)
      (fun j => (hCB_disj_env j (sgn j)).mono_right hBodySub_hol)
      (fun j => hCA_fin j (sgn j)) (fun j => hCB_fin j (sgn j))
      hC'_punc_lower
      (fun j => (hEnv_lower j).mono_left (hG_sub_hol j))
  refine ⟨B, union_subset subset_union_left ((iUnion_mono hG_sub_ws).trans subset_union_right), rfl, ?_⟩
  exact B.small_of_pieces
    ⟨hC_small.mono ((Set.image_subset_range _ _).trans hC'_sub),
     fun j => (hEnv_small j).mono (hG_sub_hol j),
     fun j => hCA_sm j (sgn j), fun j => hCB_sm j (sgn j)⟩

/-- **Obstruction-6 & Obstruction-8-Free V5 Per-Branch Wide-Shell Choice**:
Targets ANY closed `S_lower` (e.g. `(S1.T k).stage.toThickened.thickening` or its 2D core). -/
inductive SwarmV5CloseWideShellChoice
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} (S_lower : Set M)
    (η_branch : ControlRadius) where
  | embedded
      (C : SmoothCap4D b)
      (hInj : Function.Injective C.disc.framing)
      (hOpen_lower : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) S_lower)
      (hSmall : HasControlDiameter r η_branch (Set.range C.disc.framing))
  | widePunctured
      (C : SmoothCap4D b) (g : ℕ) (hg : 1 ≤ g)
      (R : Fin g → SwarmV5CloseTransversePunctureRoute Qv hLift C)
      (hu_gap_max : Pairwise fun j₁ j₂ => (R j₁).r_start_max + (R j₂).r_start_max < ‖(R j₁).u_s - (R j₂).u_s‖)
      (hCore_inj_off : Set.InjOn C.disc.core {u : ClosedD2 | ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s})
      (hEnv_pw : Pairwise fun j₁ j₂ : Fin g => Disjoint (R j₁).hollowEnv (R j₂).hollowEnv)
      (hEnv_K : ∀ j, Disjoint (R j).hollowEnv (stage3WhitneyObstacle P Qv.Q.S.F'))
      (r_col : ℝ) (hrcol0 : 0 < r_col) (hrcol1 : r_col < 1)
      (hC_collar_lower : Disjoint
        (C.disc.framing '' {p : StandardHandle | r_col ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2}) S_lower)
      (hC_core_punc_lower : Disjoint
        (C.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s}) S_lower)
      (hEnv_lower : ∀ j, Disjoint (R j).hollowEnv S_lower)
      (CA : ∀ (j : Fin g) (sgn : Bool),
        SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
          (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
          (offset := 8 * (R j).α)
          (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
          (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
      (CB : ∀ (j : Fin g) (sgn : Bool),
        SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
          (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
          (offset := -(8 * (R j).α))
          (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
          (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
      (hCA_fin : ∀ j sgn, (CA j sgn).disc.doublePoints.Finite)
      (hCB_fin : ∀ j sgn, (CB j sgn).disc.doublePoints.Finite)
      (hCA_disj_env : ∀ j sgn, Disjoint (swarmTwoRoundOpenCap (CA j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv))
      (hCB_disj_env : ∀ j sgn, Disjoint (swarmTwoRoundOpenCap (CB j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv))
      (hCA_sm : ∀ j sgn, HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius η_branch) (Set.range (CA j sgn).disc.framing))
      (hCB_sm : ∀ j sgn, HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius η_branch) (Set.range (CB j sgn).disc.framing))
      (hC_small : HasControlDiameter r (SwarmV5.swarmTwoRoundBranchSubRadius η_branch) (Set.range C.disc.framing))
      (hEnv_small : ∀ j, HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius η_branch) (R j).hollowEnv)

namespace SwarmV5CloseWideShellChoice

variable {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M} {η_branch : ControlRadius}

def baseCap (ch : SwarmV5CloseWideShellChoice Qv hLift S_lower (b := b) η_branch) : SmoothCap4D b :=
  match ch with | .embedded C .. => C | .widePunctured C .. => C

def puncturedCore (ch : SwarmV5CloseWideShellChoice Qv hLift S_lower (b := b) η_branch) : Set M :=
  match ch with
  | .embedded C .. => Set.range C.disc.core
  | .widePunctured C _ _ R .. => C.disc.core '' {u : ClosedD2 | ∀ j, (u : Euc 2) ≠ (R j).u_s}

def tubesHollowEnv (ch : SwarmV5CloseWideShellChoice Qv hLift S_lower (b := b) η_branch) : Set M :=
  match ch with | .embedded .. => ∅ | .widePunctured _ _ _ R .. => ⋃ j, (R j).hollowEnv

def coarseBodyEnv (ch : SwarmV5CloseWideShellChoice Qv hLift S_lower (b := b) η_branch) : Set M :=
  Set.range ch.baseCap.disc.framing ∪ ch.tubesHollowEnv

def openCapsEnv (ch : SwarmV5CloseWideShellChoice Qv hLift S_lower (b := b) η_branch) : Set M :=
  match ch with
  | .embedded C .. => C.disc.framing '' handleInterior
  | .widePunctured _ _ _ _ _ _ _ _ _ _ _ _ _ _ CA CB .. =>
      (⋃ j, ⋃ sgn : Bool, swarmTwoRoundOpenCap (CA j sgn)) ∪
      (⋃ j, ⋃ sgn : Bool, swarmTwoRoundOpenCap (CB j sgn))

/-- Phase-1 preparation of any `.embedded` or `.widePunctured` V5 choice into a uniform
width-parameterized branch builder `(K_dom, W_shell, ρ_max, r_min, hBuild)`! -/
theorem prepare (hS_cl : IsClosed S_lower) (hb_sub : Set.range b.map ⊆ S_lower)
    (ch : SwarmV5CloseWideShellChoice Qv hLift S_lower (b := b) η_branch) :
    ∃ (K_dom : Set ClosedD2) (W_shell : Set M) (ρ_max r_min : ℝ),
      IsClosed K_dom ∧ IsCompact W_shell ∧
      ch.baseCap.disc.core '' K_dom ⊆ ch.puncturedCore ∧
      W_shell ⊆ ch.tubesHollowEnv ∧
      0 < ρ_max ∧ ρ_max ≤ 1 ∧ 0 < r_min ∧ r_min < 1 ∧
      (∀ (ρ' r₀ : ℝ) (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (_hρ'_le : ρ' ≤ ρ_max)
        (hr0_pos : 0 < r₀) (_hr0_ge : r_min ≤ r₀) (hr0_lt1 : r₀ < 1),
        let C' := ch.baseCap.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
        ∃ B : SwarmV5.SwarmOblig2BPushedCapBranchData b S_lower,
          B.bodyEnv ⊆ C'.disc.framing '' {p : StandardHandle | p.1 ∈ K_dom} ∪ W_shell ∧
          B.openCapsEnv ⊆ ch.openCapsEnv ∧
          HasControlDiameter r η_branch (B.bodyEnv ∪ B.openCapsEnv)) := by
  cases ch with
  | embedded C hInj hOpen hSm =>
    refine ⟨Set.univ, ∅, 1, 1 / 2, isClosed_univ, isCompact_empty,
      by simp [puncturedCore, baseCap], Subset.rfl, zero_lt_one, le_rfl, by norm_num, by norm_num, ?_⟩
    intro ρ' r₀ hρ'0 hρ'1 _ hr0_pos _ hr0_lt1
    let C' := C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
    refine ⟨.embedded C' (v5c_thinNormal_injective C hInj hρ'0 hρ'1 hr0_pos hr0_lt1)
        (hOpen.mono_left (v5c_thinNormal_open_sub C hρ'0 hρ'1 hr0_pos hr0_lt1)), ?_, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩; exact Or.inl ⟨p, trivial, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      let s : ℝ := thinNormalScale ρ' r₀ ‖(p.1 : Euc 2)‖
      have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
      refine ⟨(p.1, ⟨s • (p.2 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩), ⟨hp.1, ?_⟩, rfl⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
      nlinarith [mem_ball_zero_iff.mp hp.2, norm_nonneg (p.2 : Euc 2)]
    · exact hSm.mono (union_subset (C.thinNormal_range_subset hρ'0 hρ'1 hr0_pos hr0_lt1)
        ((Set.image_subset_range _ _).trans (C.thinNormal_range_subset hρ'0 hρ'1 hr0_pos hr0_lt1)))
  | widePunctured C g hg R hu_gap hCore hEnv_pw hEnv_K r_col hrcol0 hrcol1
      hC_col hC_core hEnv_low CA CB hCA_fin hCB_fin hCA_disj hCB_disj hCA_sm hCB_sm hC_sm hEnv_sm =>
    obtain ⟨sgn, r_punc, y_min, ρ_max, r_min, hrp, hρmax0, hρmax1, hrmin0, hrmin1, _, hBuild⟩ :=
      swarmV5Close_wideShell_prepare_and_build Qv hLift hS_cl hb_sub C hg R hu_gap hCore
        hEnv_pw hEnv_K hrcol0 hrcol1 hC_col hC_core hEnv_low
        CA CB hCA_fin hCB_fin hCA_disj hCB_disj hCA_sm hCB_sm hC_sm hEnv_sm
    let K_dom : Set ClosedD2 := {u : ClosedD2 | ∀ j : Fin g, r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖}
    let W_shell : Set M := ⋃ j : Fin g, (R j).wideShellEnv (y_min j) (r_punc j)
    have hK_cl : IsClosed K_dom := by
      have hEq : K_dom = ⋂ j : Fin g, {u : ClosedD2 | r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖} := by ext u; simp [K_dom]
      rw [hEq]; exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
    refine ⟨K_dom, W_shell, ρ_max, r_min, hK_cl,
      isCompact_iUnion fun j => (R j).isCompact_wideShellEnv (y_min j) (r_punc j),
      Set.image_mono (fun u hu j heq => by
        have hle : r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖ := hu j
        rw [heq, sub_self, norm_zero] at hle; linarith [(hrp j).1]),
      iUnion_mono fun j => (R j).wideShellEnv_subset_hollowEnv (hrp j).2.2.2 (hrp j).1,
      hρmax0, hρmax1, hrmin0, hrmin1, ?_⟩
    intro ρ' r₀ hρ'0 hρ'1 hρ'_le hr0_pos hr0_ge hr0_lt1
    obtain ⟨B, hB_sub, hO_eq, hSm⟩ := hBuild ρ' r₀ hρ'0 hρ'1 hρ'_le hr0_pos hr0_ge hr0_lt1
    refine ⟨B, hB_sub, ?_, hSm⟩
    rw [hO_eq]
    exact union_subset_union
      (iUnion_mono fun j => subset_iUnion (fun s : Bool => swarmTwoRoundOpenCap (CA j s)) (sgn j))
      (iUnion_mono fun j => subset_iUnion (fun s : Bool => swarmTwoRoundOpenCap (CB j s)) (sgn j))

end SwarmV5CloseWideShellChoice

end WideShellBuildV5

#print axioms swarmV5Close_wideShell_prepare_and_build
#print axioms SwarmV5CloseWideShellChoice.prepare

end SwarmV5Close

end Poincare4DModern.Core


