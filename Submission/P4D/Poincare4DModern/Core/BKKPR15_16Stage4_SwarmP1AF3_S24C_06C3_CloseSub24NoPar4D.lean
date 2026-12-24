import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06C2_TwoWallStripClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06B1_ParTorusTrimmedPushDownTwoWall4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D3_StepCExactEmptyDriver4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_11_ParTorSweepAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06C2_UncondStage1AllPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` — Module 06C3: Unconditional Closure of `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar`
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_06C3_CloseSub24NoPar4D`)

Closes the exact `K_par = ∅` (`ClosedLoc_NoPar`) `Sub2.4` leaf unconditionally (`k = 0`) strictly
over our own compiled `S24C` two-wall pushdown chain (`S24C_06A1` + `S24C_06A1B` + `S24C_06B1` +
`S24C_06C1` + `S24C_06C2`), providing BOTH independent closures:

1. **`s24c_06c3_twoWallPreclear_uncond : Cdx24TwoWallPreclear`** (directly from `S24C_06C2`).
2. **`s24c_06c3_stepC_hParTor_step_empty`**: unconditionally proves `Sub24ParTorStepEmptyExact`
   using `S24C_06C2.s24c_06c2_parTorus_clear_bothWalls_capBdy_free` +
   `S24C_06B1.s24c_parTorus_trimmed_pushdown_twoWall` + `Cdx24_04`.
3. **`s24c_06c3_sub24_v3_closedLoc_noPar_uncond : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar`**
   (wired directly through `Sub24_05D3.sub24_v3_closedLoc_noPar_of_parTorStepEmptyExact` +
   `s24c_06c3_stepC_hParTor_step_empty`).
4. **`s24c_06c3_sub24_v3_closedLoc_noPar_via_cdx24 : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar`**
   (wired directly through `Cdx24_11.cdx24_closedLoc_noPar_of_wallPreclear` +
   `s24c_06c3_twoWallPreclear_uncond`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Direct unconditional witness of `Cdx24TwoWallPreclear` from `S24C_06C2`. -/
theorem s24c_06c3_twoWallPreclear_uncond : Cdx24TwoWallPreclear :=
  @s24c_06c2_parTorus_clear_bothWalls_capBdy_free

/-- Unconditional `ClosedLoc_NoPar` `Sub2.4` closure via `Cdx24_11` + `S24C_06C2`. -/
theorem s24c_06c3_sub24_v3_closedLoc_noPar_via_cdx24 :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar :=
  cdx24_closedLoc_noPar_of_wallPreclear s24c_06c3_twoWallPreclear_uncond

section ParTorusStepCEmpty

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma s24c_06c3_radial_proj_unit_dist (v : Euc 2) (r_max : ℝ) (hr : 0 ≤ r_max) (hv : ‖v‖ ≤ 1 + r_max) :
    ∃ v' : Euc 2, ‖v'‖ ≤ 1 ∧ dist v v' ≤ r_max := by
  by_cases h1 : ‖v‖ ≤ 1
  · exact ⟨v, h1, by simpa using hr⟩
  · push Not at h1
    have hpos : 0 < ‖v‖ := by linarith
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    · rw [dist_eq_norm, show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
        Real.norm_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1.le),
        sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
      linarith

private lemma s24c_06c3_stage1_torus_ex_etaQ
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_fc : Set M} (hKfc_cl : IsClosed K_fc)
    (hKfc_disj : Disjoint K_fc (S1.B.swarmRetainedBase S1.ρ l)) :
    ∃ η_Q : ℝ, 0 < η_Q ∧ η_Q < 1 / 32 ∧
      ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
        ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q →
        ∀ v : ClosedD2, (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ K_fc := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let mkP : (BoundaryS1 × BoundaryS1) × ClosedD2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2.1
  have hmkP_c : Continuous mkP := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  let Qfn : BoundaryS1 × BoundaryS1 → ℝ := fun q =>
    ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
  have hQfn_c : Continuous Qfn :=
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)
  let W_s : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
    mkP ⁻¹' ((S1.t l).torusOpenDom j ∩ (S1.t l).torusMap j ⁻¹' K_fcᶜ)
  have hWs_open : IsOpen W_s :=
    (((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
      hKfc_cl.isOpen_compl).preimage hmkP_c
  let S_bad : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
    {p | (1 / 16 : ℝ) ≤ Qfn p.1} ∩ W_sᶜ
  have hSbad_cpt : IsCompact S_bad :=
    isCompact_univ.of_isClosed_subset
      ((isClosed_le continuous_const (hQfn_c.comp continuous_fst)).inter hWs_open.isClosed_compl)
      (Set.subset_univ _)
  by_cases hne : S_bad.Nonempty
  · let imgQ : Set ℝ := (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => Qfn p.1) '' S_bad
    have himg_cpt : IsCompact imgQ := hSbad_cpt.image (hQfn_c.comp continuous_fst)
    obtain ⟨p_min, hp_min, hp_eq⟩ := himg_cpt.sInf_mem (hne.image _)
    have hgt : (1 / 16 : ℝ) < Qfn p_min.1 := lt_of_le_of_ne hp_min.1 fun hEq => by
      have hbd : p_min.1 ∈ torusPuncturedBdry := hEq.symm
      have hdom : mkP p_min ∈ (S1.t l).torusOpenDom j :=
        (S1.t l).htor_dom j ⟨p_min, ⟨hbd.ge, trivial⟩, rfl⟩
      have hmem : (S1.t l).torusMap j (mkP p_min) ∈ S1.B.swarmRetainedBase S1.ρ l :=
        s32c_stage1_torus_seam_mem_base Qv hLift S1 l j hbd p_min.2
      exact hp_min.2 ⟨hdom, fun hK => Set.disjoint_left.mp hKfc_disj hK hmem⟩
    let η_Q : ℝ := min (1 / 64 : ℝ) ((Qfn p_min.1 - 1 / 16) / 4)
    refine ⟨η_Q, lt_min (by norm_num) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by norm_num),
      fun θ φ hq hQle v hmem => ?_⟩
    have hnotW : ((θ, φ), v) ∉ W_s := fun hW => by
      dsimp only [W_s, mkP, Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff] at hW
      exact hW.2 hmem
    have hmem_bad : ((θ, φ), v) ∈ S_bad := ⟨hq, hnotW⟩
    have hmin_le : Qfn p_min.1 ≤ Qfn (θ, φ) := by
      dsimp only at hp_eq
      rw [hp_eq]
      exact csInf_le himg_cpt.bddBelow ⟨((θ, φ), v), hmem_bad, rfl⟩
    have hη_le : η_Q ≤ (Qfn p_min.1 - 1 / 16) / 4 := min_le_right _ _
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1 / 64, by norm_num, by norm_num, fun θ φ hq _ v hmem => ?_⟩
    have hnotW : ((θ, φ), v) ∉ W_s := fun hW => by
      dsimp only [W_s, mkP, Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff] at hW
      exact hW.2 hmem
    exact Set.eq_empty_iff_forall_notMem.mp hne ((θ, φ), v) ⟨hq, hnotW⟩

set_option maxHeartbeats 2400000 in
/-- **Unconditional Round-1 `.parallelTorus` Stage-1 Clearing Step (`Sub24ParTorStepEmptyExact`)**
over our own `S24C_06B1` + `S24C_06C2` two-wall pushdown engine! -/
theorem s24c_06c3_stepC_hParTor_step_empty
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε_s1 Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅) :
    Sub24ParTorStepEmptyExact η_fill Qv hLift S1 sph := by
  classical
  intro l j hpar p₀ ρ_c Φ_col hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
    hS1_shell hSph_shell K_ext hK_cl hBase_sub hK_sub hK_sph hK_ret hK_tor
    f hf_cont hf_bdry hf_disj hf_shell
  have hClear := hClearV3.1.1
  have hKind := hClear.2.2.1
  have hExt := hClearV3.1.2.1
  obtain ⟨ownProbe, hS1_own⟩ := hClearV3.1.2.2.2
  have hCL := hClearV3.2
  cases hkind_eq : S1.kind l j with
  | localFill =>
    exact False.elim (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hkind_eq] at hpar)
  | parallelTorus m sgn α_par ρ_par hα hρ0 hρ hA hB =>
    let R_W := extra05_r1SlabClearRadius η_fill
    have hc : (0 : ℝ) < 2 / 5 := by norm_num
    have hL : (0 : ℝ) ≤ 1 / 12 := by norm_num
    have hcL : 2 * (2 / 5 : ℝ) + (2 / 5 : ℝ) * (1 / 12 : ℝ) ≤ 1 := by norm_num
    have hη_lip := s24c_r1SlabClear_lipschitz η_fill
    let U_shell : Set M := {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * R_W (r p₀)}
    have hU_open : IsOpen U_shell :=
      isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
    let G := (S1.t l).torusMap j
    let UG := (S1.t l).torusOpenDom j
    let Qfn : BoundaryS1 × BoundaryS1 → ℝ := fun q =>
      ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
    have hQfn_c : Continuous Qfn :=
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
    have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
    have hCl1 : Continuous (fun q : BoundaryS1 × BoundaryS1 => r2bThetaAbsAlphaClamped q.1.1) :=
      (continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp continuous_fst
    have hCl2 : Continuous (fun q : BoundaryS1 × BoundaryS1 => r2bThetaAbsAlphaClamped q.2.1) :=
      (continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp continuous_snd
    have hTor_sub_S1 : G '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]
      exact fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
    have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
    have hRet_cl : IsClosed (S1.B.swarmRetainedBase S1.ρ l) :=
      (s31c_retainedBase_isCompact Qv hLift S1 l).isClosed
    -- Step 1: Closed two-wall obstacle split `K_ext ∪ S1.B.swarmRetainedBase S1.ρ l = K_avoid ∪ v0AllCapBdy Qv`!
    obtain ⟨hStat_cl, hStat_disj⟩ :=
      cdx24_stage1_torus_static_noWalls Qv hLift hFull hCresc_sub S1 hClear l j
    let K_for : Set M := ⋃ m' : {m' : Qv.Q.S.κ // m' ≠ l}, (S1.T m'.1).stage.toThickened.thickening
    have hKfor_cl : IsClosed K_for :=
      ((s24c_stage1_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion fun m' =>
        (S1.T m'.1).stage.toThickened.isCompact_thickening.isClosed
    let K_prev : Set M := ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j},
      (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D
    have hKprev_cl : IsClosed K_prev :=
      isClosed_iUnion_of_finite fun j' =>
        (v0_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((S1.t l).htor_cd j'.1).continuousOn.mono ((S1.t l).htor_dom j'.1))).isClosed
    let K_bad_noRet : Set M :=
      (v0Stage4Obs_noCapBdy Qv ∪ extra05E_crescentUnion Qv) ∪
        (s24cLocalFillUnion S1 ∪ K_for ∪ K_prev)
    have hKbad_cl : IsClosed K_bad_noRet :=
      hStat_cl.union (((s24cLocalFillUnion_isClosed S1).union hKfor_cl).union hKprev_cl)
    have hKbad_disj : Disjoint (G '' modelPuncturedTorus4D) K_bad_noRet :=
      hStat_disj.union_right
        (cdx24_parallelTorus_disj_sweep_other Qv hLift S1 hCL l j hpar Set.Subset.rfl Set.Subset.rfl)
    let K_avoid : Set M := (K_ext ∩ K_bad_noRet) ∪ S1.B.swarmRetainedBase S1.ρ l
    have hKavoid_cl : IsClosed K_avoid := (hK_cl.inter hKbad_cl).union hRet_cl
    have hSplit_eq : K_ext ∪ S1.B.swarmRetainedBase S1.ρ l = K_avoid ∪ v0AllCapBdy Qv := by
      ext y; constructor
      · rintro (hyK | hyR)
        · have hyObs := hK_sub hyK
          rcases hyObs with (hyBase | hyT) | hyLoc
          · rw [cdx24_baseObs_empty_split] at hyBase
            rcases hyBase with hst | hcb
            · exact Or.inl (Or.inl ⟨hyK, Or.inl hst⟩)
            · exact Or.inr hcb
          · rcases Set.mem_iUnion.mp hyT with ⟨m', hm'⟩
            by_cases hml : m' = l
            · subst hml
              rw [S1.stage1_thickening_eq m'] at hm'
              rcases hm' with hR | hTor
              · exact Or.inl (Or.inr hR)
              · rcases Set.mem_iUnion.mp hTor with ⟨j', hj'⟩
                by_cases hjj : j' = j
                · subst hjj
                  have hyB := hK_tor ⟨hyK, hj'⟩
                  rw [cdx24_baseObs_empty_split] at hyB
                  rcases hyB with hst | hcb
                  · exact Or.inl (Or.inl ⟨hyK, Or.inl hst⟩)
                  · exact Or.inr hcb
                · exact Or.inl (Or.inl ⟨hyK, Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨j', hjj⟩, hj'⟩))⟩)
            · exact Or.inl (Or.inl ⟨hyK, Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m', hml⟩, hm'⟩)))⟩)
          · exact Or.inl (Or.inl ⟨hyK, Or.inr (Or.inl (Or.inl hyLoc))⟩)
        · exact Or.inl (Or.inr hyR)
      · rintro ((⟨hyK, _⟩ | hyR) | hcb)
        · exact Or.inl hyK
        · exact Or.inr hyR
        · exact Or.inl (hBase_sub (Or.inl (by rw [cdx24_baseObs_empty_split]; exact Or.inr hcb)))
    have hKavoid_strictQ : ∀ θ φ : BoundaryS1,
        (1 / 16 : ℝ) < Qfn (θ, φ) → ∀ v : ClosedD2, G (torusThickMap θ.1 φ.1 v.1) ∉ K_avoid := by
      intro θ φ hQ v hmem
      rcases hmem with ⟨_, hbad⟩ | hret
      · exact Set.disjoint_left.mp hKbad_disj
          ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨hQ.le, Set.mem_univ _⟩, rfl⟩, rfl⟩ hbad
      · exact cdx24_torus_strictQ_disj_retainedBase Qv hLift S1 l j hQ v hret
    -- Step 2: Two-wall clearing (`S24C_06C2.s24c_06c2_parTorus_clear_bothWalls_capBdy_free`)!
    have hΦ_disj_av : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
        (K_avoid ∪ v0AllCapBdy Qv) := by
      rw [← hSplit_eq]
      refine hΦ_disj.mono_right (Set.union_subset hK_sub ?_)
      intro y hy; exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hRet_sub_S1 hy⟩))
    have hΦ_disj_tor : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
        (G '' modelPuncturedTorus4D) :=
      hΦ_disj.mono_right fun y hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hTor_sub_S1 hy⟩))
    obtain ⟨α₁, α_s, ε_w, hα₁0, hα₁_lt, hαs_lt, hεw0, _, hCollar_nobdy,
        f_w, hfw_cont, hfw_bdry, hfw_avoid, hfw_shell, hfw_noWall⟩ :=
      s24c_06c2_parTorus_clear_bothWalls_capBdy_free Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
        S1 hKind hExt l j m sgn α_par ρ_par hα hρ0 hρ hA hB hkind_eq
        hc hL hcL hη_lip hKavoid_cl hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj_av hΦ_disj_tor hΦ_shell
        hf_cont hf_bdry (by rwa [← hSplit_eq]) hf_shell (fun θ φ v hQ => by
          have hQ16 : (1 / 16 : ℝ) < Qfn (θ, φ) := by dsimp only [Qfn]; linarith
          exact ⟨hKavoid_strictQ θ φ hQ16 v,
            hS1_shell (hTor_sub_S1 ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨hQ16.le, Set.mem_univ _⟩, rfl⟩, rfl⟩)⟩)
    -- Step 3: Extract `η_Q`, `ε_inj`, `ε_tr`, `ε_wc`, and re-smooth transverse to `G`!
    let ρ' : ℝ := ρ_c / 2
    have hρ'0 : 0 < ρ' := half_pos hρc0
    have hρ'1 : ρ' < 1 / 4 := by dsimp only [ρ']; linarith
    have hcth_sub : Metric.cthickening ρ' parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.cthickening_subset_thickening' hρc0 (half_lt_self hρc0) parabLensBdry4D
    have hth'_sub : Metric.thickening ρ' parabLensBdry4D ⊆ Metric.cthickening ρ' parabLensBdry4D :=
      Metric.thickening_subset_cthickening ρ' parabLensBdry4D
    let K_col : Set M := Φ_col '' Metric.cthickening ρ' parabLensBdry4D
    have hKcol_cl : IsClosed K_col :=
      (isCompact_parabLensBdry4D.cthickening.image_of_continuousOn (hΦ_sm.continuousOn.mono hcth_sub)).isClosed
    have hKcol_disj_S1 : Disjoint K_col (S1.T l).stage.toThickened.thickening :=
      (hΦ_disj.mono_right (by
        intro y hy
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩)))).mono_left
        (Set.image_mono hcth_sub)
    have hKcol_disj_av : Disjoint K_col (K_avoid ∪ v0AllCapBdy Qv) :=
      hΦ_disj_av.mono_left (Set.image_mono hcth_sub)
    obtain ⟨η_Q, hηQ0, _, hηQ_seam⟩ := s24c_06c3_stage1_torus_ex_etaQ Qv hLift S1 l j
      ((isCompact_parabLens2D.image_of_continuousOn hfw_cont).isClosed.union hKcol_cl)
      (Disjoint.union_left
        (hfw_avoid.mono_right (Set.subset_union_right.trans Set.subset_union_left))
        (hKcol_disj_S1.mono_right hRet_sub_S1))
    obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ :=
      r2b_injOn_open_nhds_of_compact ((S1.t l).htor_open j) v0_isCompact_modelPuncturedTorus4D
        ((S1.t l).htor_dom j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j) ((S1.t l).htor_inj j)
    have hEx_eps_inj : ∃ ε_inj : ℝ, 0 < ε_inj ∧ ε_inj ≤ 1 / 8 ∧
        mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_inj)) ⊆
          Metric.thickening r_inj modelPuncturedTorus4D := by
      let K_0 : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
        torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) 1
      have hK0_cpt : IsCompact K_0 :=
        (isCompact_univ.of_isClosed_subset (isClosed_le continuous_const hQfn_c) (Set.subset_univ _)).prod
          (isCompact_closedBall (0 : Euc 2) 1)
      obtain ⟨δ, hδ0, hδ_sub⟩ := hK0_cpt.exists_thickening_subset_open
        (Metric.isOpen_thickening.preimage hmkT_c) (by
          rintro ⟨⟨θ, φ⟩, v⟩ ⟨hq, hv⟩
          exact Metric.self_subset_thickening hrinj0 modelPuncturedTorus4D ⟨((θ, φ), ⟨v, hv⟩), ⟨hq, trivial⟩, rfl⟩)
      refine ⟨min (1 / 8 : ℝ) (δ / 4), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
      rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
      obtain ⟨v', hv'1, hdv⟩ := s24c_06c3_radial_proj_unit_dist v (2 * min (1 / 8 : ℝ) (δ / 4))
        (by positivity) (mem_closedBall_zero_iff.mp hv)
      refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨((θ, φ), v'), ⟨hq, mem_closedBall_zero_iff.mpr hv'1⟩, ?_⟩)
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      have : min (1 / 8 : ℝ) (δ / 4) ≤ δ / 4 := min_le_right _ _; linarith
    obtain ⟨ε_inj, hεinj0, hεinj8, hεinj_sub⟩ := hEx_eps_inj
    have hEx_trim_eps : ∃ ε_tr : ℝ, 0 < ε_tr ∧ ε_tr ≤ ε_inj ∧
        G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ Qfn q} ×ˢ
          Metric.closedBall (0 : Euc 2) (1 + 2 * ε_tr))) ⊆ U_shell ∩ (K_avoid ∪ K_col)ᶜ := by
      let S_tr : Set (BoundaryS1 × BoundaryS1) := {q | 1 / 16 + η_Q / 2 ≤ Qfn q}
      have hStr_cpt : IsCompact S_tr :=
        isCompact_univ.of_isClosed_subset (isClosed_le continuous_const hQfn_c) (Set.subset_univ _)
      let W_tr : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
        mkT ⁻¹' (UG ∩ G ⁻¹' (U_shell ∩ (K_avoid ∪ K_col)ᶜ))
      have hWtr_open : IsOpen W_tr :=
        (((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
          (hU_open.inter (hKavoid_cl.union hKcol_cl).isOpen_compl)).preimage hmkT_c
      obtain ⟨δ, hδ0, hδ_sub⟩ := (hStr_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open
        hWtr_open (by
          rintro ⟨⟨θ, φ⟩, v⟩ ⟨hq, hv⟩
          have hq' : 1 / 16 + η_Q / 2 ≤ Qfn (θ, φ) := hq
          have hq16 : (1 / 16 : ℝ) ≤ Qfn (θ, φ) := by linarith
          have hy_tor : G (torusThickMap θ.1 φ.1 v) ∈ G '' modelPuncturedTorus4D :=
            ⟨torusThickMap θ.1 φ.1 v, ⟨((θ, φ), ⟨v, hv⟩), ⟨hq16, trivial⟩, rfl⟩, rfl⟩
          refine ⟨(S1.t l).htor_dom j ⟨((θ, φ), ⟨v, hv⟩), ⟨hq16, trivial⟩, rfl⟩, hS1_shell (hTor_sub_S1 hy_tor), ?_⟩
          rintro (hKa | hKc)
          · exact hKavoid_strictQ θ φ (by linarith) ⟨v, hv⟩ hKa
          · exact Set.disjoint_left.mp hKcol_disj_S1 hKc (hTor_sub_S1 hy_tor))
      refine ⟨min ε_inj (δ / 4), lt_min hεinj0 (by positivity), min_le_left _ _, ?_⟩
      rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩
      obtain ⟨v', hv'1, hdv⟩ := s24c_06c3_radial_proj_unit_dist v (2 * min ε_inj (δ / 4))
        (by positivity) (mem_closedBall_zero_iff.mp hv)
      exact (hδ_sub (Metric.mem_thickening_iff.mpr ⟨((θ, φ), v'), ⟨hq, mem_closedBall_zero_iff.mpr hv'1⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        have : min ε_inj (δ / 4) ≤ δ / 4 := min_le_right _ _; linarith⟩)).2
    obtain ⟨ε_tr, hεtr0, hεtr_inj, hNtrim_ok⟩ := hEx_trim_eps
    let α_mid : ℝ := (α₁ + α_s) / 2
    have hα₁_mid : α₁ < α_mid := by dsimp only [α_mid]; linarith
    have hαmid_s : α_mid < α_s := by dsimp only [α_mid]; linarith
    let S_w : Set (BoundaryS1 × BoundaryS1) :=
      {q | q ∈ torusPunctured2D ∧ (r2bThetaAbsAlphaClamped q.1.1 ≤ α_mid ∨ r2bThetaAbsAlphaClamped q.2.1 ≤ α_mid)}
    have hSw_cpt : IsCompact S_w :=
      isCompact_univ.of_isClosed_subset
        ((isClosed_le continuous_const hQfn_c).inter
          ((isClosed_le hCl1 continuous_const).union (isClosed_le hCl2 continuous_const)))
        (Set.subset_univ _)
    have hEx_eps_wc : ∃ ε_wc : ℝ, 0 < ε_wc ∧
        Disjoint K_col (G '' (mkT '' (S_w ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_wc)))) := by
      let W_wc : Set ((BoundaryS1 × BoundaryS1) × Euc 2) := mkT ⁻¹' (UG ∩ G ⁻¹' K_colᶜ)
      have hWwc_open : IsOpen W_wc :=
        (((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
          hKcol_cl.isOpen_compl).preimage hmkT_c
      obtain ⟨δ, hδ0, hδ_sub⟩ := (hSw_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open
        hWwc_open (by
          rintro ⟨⟨θ, φ⟩, v⟩ ⟨⟨hq, _⟩, hv⟩
          exact ⟨(S1.t l).htor_dom j ⟨((θ, φ), ⟨v, hv⟩), ⟨hq, trivial⟩, rfl⟩, fun hc =>
            Set.disjoint_left.mp hKcol_disj_S1 hc
              (hTor_sub_S1 ⟨torusThickMap θ.1 φ.1 v, ⟨((θ, φ), ⟨v, hv⟩), ⟨hq, trivial⟩, rfl⟩, rfl⟩)⟩)
      refine ⟨δ / 4, by positivity, ?_⟩
      rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩
      obtain ⟨v', hv'1, hdv⟩ := s24c_06c3_radial_proj_unit_dist v (2 * (δ / 4)) (by positivity)
        (mem_closedBall_zero_iff.mp hv)
      exact (hδ_sub (Metric.mem_thickening_iff.mpr ⟨((θ, φ), v'), ⟨hq, mem_closedBall_zero_iff.mpr hv'1⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; linarith⟩)).2 hy
    obtain ⟨ε_wc, hεwc0, hKcol_disj_wall⟩ := hEx_eps_wc
    let ε : ℝ := min (min ε_tr (ε_w / 2)) ε_wc
    have hε0 : 0 < ε := lt_min (lt_min hεtr0 (half_pos hεw0)) hεwc0
    have hε_tr : ε ≤ ε_tr := (min_le_left _ _).trans (min_le_left _ _)
    have hε_w : 2 * ε ≤ ε_w := by have : ε ≤ ε_w / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
    have hε_wc : ε ≤ ε_wc := min_le_right _ _
    have hε_inj : ε ≤ ε_inj := hε_tr.trans hεtr_inj
    have hε_half : ε < 1 / 2 := by linarith
    have hFull_sub : mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ UG :=
      ((Set.image_mono (Set.prod_mono Set.Subset.rfl (Metric.closedBall_subset_closedBall (by linarith)))).trans
        hεinj_sub).trans hrinj_sub
    have hFull_inj : Set.InjOn G (mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) :=
      hrinj.mono ((Set.image_mono (Set.prod_mono Set.Subset.rfl
        (Metric.closedBall_subset_closedBall (by linarith)))).trans hεinj_sub)
    let K_seam : Set M := G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧ Qfn q ≤ 1 / 16 + 2 * η_Q} ×ˢ
      Metric.closedBall (0 : Euc 2) 1))
    have hKseam_cl : IsClosed K_seam := by
      have hS_cpt : IsCompact {q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧ Qfn q ≤ 1 / 16 + 2 * η_Q} :=
        isCompact_univ.of_isClosed_subset
          ((isClosed_le continuous_const hQfn_c).inter (isClosed_le hQfn_c continuous_const)) (Set.subset_univ _)
      refine ((hS_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image hmkT_c |>.image_of_continuousOn
        (((S1.t l).htor_cd j).continuousOn.mono ?_)).isClosed
      rintro _ ⟨⟨q, v⟩, ⟨⟨hq, _⟩, hv⟩, rfl⟩
      exact hFull_sub ⟨(q, v), ⟨hq, Metric.closedBall_subset_closedBall (by linarith) hv⟩, rfl⟩
    let K_wall_cl : Set M := G '' (mkT '' (S_w ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))
    have hKwall_cl : IsClosed K_wall_cl := by
      refine ((hSw_cpt.prod (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε))).image hmkT_c |>.image_of_continuousOn
        (((S1.t l).htor_cd j).continuousOn.mono ?_)).isClosed
      rintro _ ⟨⟨q, v⟩, ⟨⟨hq, _⟩, hv⟩, rfl⟩
      exact hFull_sub ⟨(q, v), ⟨hq, hv⟩, rfl⟩
    let S_cov : Set (BoundaryS1 × BoundaryS1) := {q | 1 / 16 + η_Q ≤ Qfn q}
    have hScov_cpt : IsCompact S_cov :=
      isCompact_univ.of_isClosed_subset (isClosed_le continuous_const hQfn_c) (Set.subset_univ _)
    obtain ⟨_, _, hsurf_sm, hsurf_cov⟩ :=
      r2b_torus_local_transv_cover ((S1.t l).htor_open j) ((S1.t l).htor_cd j) hScov_cpt fun q hq =>
        hFull_sub ⟨(q, 0), ⟨by change (1 / 16 : ℝ) ≤ Qfn q; linarith [show 1 / 16 + η_Q ≤ Qfn q from hq],
          mem_closedBall_zero_iff.mpr (by simp; linarith)⟩, rfl⟩
    let Q_core : Set M := G '' ((fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' S_cov)
    have hQcore_cl : IsClosed Q_core := by
      have hc0 : Continuous (fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) :=
        hmkT_c.comp (continuous_id.prodMk continuous_const)
      refine ((hScov_cpt.image hc0).image_of_continuousOn (((S1.t l).htor_cd j).continuousOn.mono ?_)).isClosed
      rintro _ ⟨q, hq, rfl⟩
      exact hFull_sub ⟨(q, 0), ⟨by change (1 / 16 : ℝ) ≤ Qfn q; linarith [show 1 / 16 + η_Q ≤ Qfn q from hq],
        mem_closedBall_zero_iff.mpr (by simp; linarith)⟩, rfl⟩
    have hAvWall_cl : IsClosed (K_avoid ∪ v0AllCapBdy Qv) := by
      rw [← hSplit_eq]; exact hK_cl.union hRet_cl
    have hΦ'_disj_Kfull : Disjoint (Φ_col '' Metric.thickening ρ' parabLensBdry4D)
        ((K_avoid ∪ v0AllCapBdy Qv) ∪ K_seam ∪ K_wall_cl) := by
      rw [Set.disjoint_left]; rintro y hy ((hAv | hSm) | hWl)
      · exact Set.disjoint_left.mp hKcol_disj_av (Set.image_mono hth'_sub hy) hAv
      · rcases hSm with ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hq, hqle⟩, hv⟩, rfl⟩, rfl⟩
        exact hηQ_seam θ φ hq hqle ⟨v, hv⟩ (Or.inr (Set.image_mono hth'_sub hy))
      · exact Set.disjoint_left.mp hKcol_disj_wall (Set.image_mono hth'_sub hy)
          (Set.image_mono (Set.image_mono (Set.prod_mono Set.Subset.rfl
            (Metric.closedBall_subset_closedBall (by linarith)))) hWl)
    have hΦ'_disj_Q : Disjoint (Φ_col '' Metric.thickening ρ' parabLensBdry4D) Q_core := by
      rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨θ, φ⟩, hq, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp hKcol_disj_S1 (Set.image_mono hth'_sub hy)
        (hTor_sub_S1 ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩),
          ⟨by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith [show 1 / 16 + η_Q ≤ Qfn (θ, φ) from hq], trivial⟩, rfl⟩, rfl⟩)
    obtain ⟨f_sm, U_f, hUf_open, hLens_Uf, hf_cd, hf_sm_bdry, hf_sm_disj, hf_sm_shell, hf_sm_tr, -⟩ :=
      s32c_resmooth_transv_on_lens P.continuous_r hc hL hcL hη_lip
        ((hAvWall_cl.union hKseam_cl).union hKwall_cl)
        hρ'0 hρ'1
        (hΦ_sm.mono (hth'_sub.trans hcth_sub))
        (hΦ_inj.mono (hth'_sub.trans hcth_sub))
        (fun z hz => hΦ_bij z (hcth_sub (hth'_sub hz)))
        hΦ'_disj_Kfull
        (fun y hy => hΦ_shell y (Set.image_mono (hth'_sub.trans hcth_sub) hy))
        hfw_cont hfw_bdry
        (Disjoint.union_right (Disjoint.union_right hfw_avoid (by
          rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hq, hqle⟩, hv⟩, rfl⟩, rfl⟩
          exact hηQ_seam θ φ hq hqle ⟨v, hv⟩ (Or.inl hy))) (by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨_, hor⟩, hv⟩, rfl⟩, hEq⟩
          exact hfw_noWall p hp θ φ v
            (hor.imp (fun h => lt_of_le_of_lt h hαmid_s) (fun h => lt_of_le_of_lt h hαmid_s))
            ((mem_closedBall_zero_iff.mp hv).trans (by linarith)) hEq.symm))
        hfw_shell zero_lt_one hQcore_cl hΦ'_disj_Q hsurf_sm
    -- Step 4: Two-wall guarded trimmed push-down (`S24C_06B1.s24c_parTorus_trimmed_pushdown_twoWall`)!
    have hNtrim_sub_ok : G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ Qfn q} ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell ∩ (K_avoid ∪ K_col)ᶜ :=
      (Set.image_mono (Set.image_mono (Set.prod_mono Set.Subset.rfl
        (Metric.closedBall_subset_closedBall (by linarith))))).trans hNtrim_ok
    have hNoWall_sm : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        (r2bThetaAbsAlphaClamped θ.1 ≤ α_mid ∨ r2bThetaAbsAlphaClamped φ.1 ≤ α_mid) → ‖v‖ ≤ 1 + 2 * ε →
        f_sm p ≠ G (torusThickMap θ.1 φ.1 v) := by
      intro p hp θ φ v hor hv hEq
      have hq_mem : (θ, φ) ∈ torusPunctured2D := by
        change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
        rcases hor with hθ | hφ
        · have hgt4 := s32c_norm_sub_e0_gt_quarter_of_absAlpha_lt_quarter (θ := θ) (by linarith)
          nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
        · have hgt4 := s32c_norm_sub_e0_gt_quarter_of_absAlpha_lt_quarter (θ := φ) (by linarith)
          nlinarith [sq_nonneg ‖θ.1 - torusBaseE0‖]
      exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
        (Or.inr ⟨torusThickMap θ.1 φ.1 v, ⟨((θ, φ), v), ⟨⟨hq_mem, hor⟩, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, hEq.symm⟩)
    obtain ⟨f', hf'_cont, hf'_bdry, hf'_disj, hf'_shell⟩ :=
      s24c_parTorus_trimmed_pushdown_twoWall ((S1.t l).htor_open j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j)
        hηQ0 hε0 hε_half hα₁_mid hFull_sub hFull_inj hUf_open hLens_Uf hf_cd
        (K_avoid := K_avoid) (K_wallBad := v0AllCapBdy Qv) (U_shell := U_shell)
        (hf_sm_disj.mono_right (Set.subset_union_left.trans Set.subset_union_left))
        (by rintro _ ⟨p, hp, rfl⟩; exact hf_sm_shell p hp)
        (Set.disjoint_left.mpr fun _ hy hK => (hNtrim_sub_ok hy).2 (Or.inl hK))
        (fun _ hy => (hNtrim_sub_ok hy).1)
        (fun θ φ hθ hφ hq v hv => (hCollar_nobdy θ φ hθ hφ hq v (hv.trans (by linarith))).2)
        hNoWall_sm
        (Set.disjoint_left.mpr fun _ ⟨p, hpB, hfp⟩ hy => (hNtrim_sub_ok hy).2 (Or.inr (by
          rw [← hfp, hf_sm_bdry p hpB]
          exact ⟨_, Metric.self_subset_cthickening parabLensBdry4D ⟨by simp, by simp, hpB.1, hpB.2⟩, rfl⟩)))
        (fun p hp θ φ v hq hqlt hEq =>
          Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
            (Or.inl (Or.inr ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v.1), ⟨⟨hq, by linarith⟩, v.2⟩, rfl⟩, hEq.symm⟩)))
        (fun p hp θ φ hq hEq => by
          by_contra hle; push Not at hle
          exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
            (Or.inl (Or.inr ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), 0), ⟨⟨hq, by linarith⟩,
              mem_closedBall_self zero_le_one⟩, rfl⟩, hEq.symm⟩)))
        (fun p hp θ φ hq hEq => by
          have hqgt : 1 / 16 + η_Q < Qfn (θ, φ) := by
            by_contra hle; push Not at hle
            exact Set.disjoint_left.mp hf_sm_disj ⟨p, hp, rfl⟩
              (Or.inl (Or.inr ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), 0), ⟨⟨hq, by linarith⟩,
                mem_closedBall_self zero_le_one⟩, rfl⟩, hEq.symm⟩))
          exact hsurf_cov f_sm p (hf_sm_tr p hp ⟨torusThickMap θ.1 φ.1 0, ⟨(θ, φ), hqgt.le, rfl⟩, hEq.symm⟩)
            θ φ hqgt.le)
        (fun θ φ hqgt hθ hφ => by
          obtain ⟨γ, hγ0, hγ1, hγ_ok⟩ :=
            s24c_parTorus_punctured_square_path_to_seam hα₁0 (by linarith) θ φ
              (by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith) hθ.le hφ.le
          have hSmall := cdx24_round1_str_torus_cap_path Qv hLift ownProbe S1 hS1_own l j (sph l)
            γ (fun s => (hγ_ok s).1) hγ1 hK_cl hU_open hK_sph.symm hSph_shell
            (cdx24_round1_strict_base_avoid_noOwn Qv hLift outCaps probe hCar_sub hProbe_sub hCresc_sub
              S1 hClear hCL l j hK_ret)
            hS1_shell (fun s v hyK => by
              have hy_tor : G (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∈ G '' modelPuncturedTorus4D :=
                ⟨torusThickMap (γ s).1.1 (γ s).2.1 v.1, ⟨(γ s, v), ⟨(hγ_ok s).1, Set.mem_univ _⟩, rfl⟩, rfl⟩
              have hyB := hK_tor ⟨hyK, hy_tor⟩
              rw [cdx24_baseObs_empty_split] at hyB
              rcases hyB with hst | hcb
              · exact Set.disjoint_left.mp hStat_disj hy_tor hst
              · exact (hCollar_nobdy (γ s).1 (γ s).2 (hγ_ok s).2.1 (hγ_ok s).2.2 (hγ_ok s).1 v.1
                  ((mem_closedBall_zero_iff.mp v.2).trans (by linarith))).2 hcb)
          have hcap_res := r2b_lift_meridian_cap_radius
            (G_rad := fun s w => G (torusThickMap θ.1 φ.1 (min s (1 + ε) • w.1)))
            (K_bad := K_avoid ∪ v0AllCapBdy Qv ∪ G '' modelPuncturedTorus4D) (U_shell := U_shell) ?_ hε0 ?_ ?_
          · rcases hcap_res with ⟨D, hDb, hDd, hDs⟩
            exact ⟨D, fun w => by simpa [min_self] using hDb w, hDd, hDs⟩
          · intro ε₁ ε₂ hε₁0 hε₁₂
            have ht_c : Continuous (fun p : unitInterval × BoundaryS1 =>
                min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε)) :=
              ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
                ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).min continuous_const)
            have hv_c : Continuous (fun p : unitInterval × BoundaryS1 =>
                min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) • p.2.1) :=
              ht_c.smul (continuous_subtype_val.comp continuous_snd)
            have harg : Continuous (fun p : unitInterval × BoundaryS1 =>
                torusThickMap θ.1 φ.1 (min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) • p.2.1)) :=
              hmkT_c.comp ((continuous_const (y := (θ, φ))).prodMk hv_c)
            exact ((S1.t l).htor_cd j).continuousOn.comp_continuous harg fun p =>
              hFull_sub ⟨((θ, φ), _), ⟨by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith,
                mem_closedBall_zero_iff.mpr (by
                  have hpos_m : 0 ≤ min ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) (1 + ε) :=
                    le_min (by nlinarith [p.1.2.1, p.1.2.2]) (by linarith)
                  rw [norm_smul, norm_eq_one_of_boundaryS1 p.2, mul_one, Real.norm_of_nonneg hpos_m]
                  exact (min_le_right _ _).trans (by linarith))⟩, rfl⟩
          · obtain ⟨ε₀, hε₀0, hD⟩ := hSmall
            refine ⟨min ε₀ ε, lt_min hε₀0 hε0, fun ε' hε'0 hε'le => ?_⟩
            obtain ⟨D, hDb, hDd, hDs⟩ := hD ε' hε'0 (hε'le.trans (min_le_left _ _))
            have hmin_eq : min (1 + ε') (1 + ε) = 1 + ε' := min_eq_left (by linarith [hε'le.trans (min_le_right _ _)])
            refine ⟨D, fun w => by simpa [hγ0, hmin_eq, G] using hDb w, hDd.mono_right ?_, hDs⟩
            rintro y (hAv | hT)
            · rw [← hSplit_eq] at hAv
              exact hAv.elim Or.inl (fun hR => Or.inr (hRet_sub_S1 hR))
            · exact Or.inr (hTor_sub_S1 hT)
          · intro s hs1 hs_le w
            rw [min_eq_left hs_le]
            have hns : ‖s • w.1‖ = s := by
              rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
            have hok := hNtrim_sub_ok ⟨torusThickMap θ.1 φ.1 (s • w.1),
              ⟨((θ, φ), s • w.1), ⟨by change 1 / 16 + η_Q / 2 ≤ Qfn (θ, φ); linarith,
                mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩, rfl⟩
            refine ⟨?_, hok.1⟩
            rintro ((hKa | hKb) | ⟨_, ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hq', _⟩, rfl⟩, hEq⟩)
            · exact hok.2 (Or.inl hKa)
            · exact (hCollar_nobdy θ φ hθ.le hφ.le (by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith)
                (s • w.1) (by rw [hns]; linarith)).2 hKb
            · have hz_eq := hFull_inj
                ⟨((θ', φ'), v'.1), ⟨hq', mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp v'.2])⟩, rfl⟩
                ⟨((θ, φ), s • w.1), ⟨by change (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith,
                  mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩ hEq
              have hb1 : -4 < v'.1 0 ∧ -4 < v'.1 1 := by
                have h1 := mem_closedBall_zero_iff.mp v'.2
                exact ⟨by linarith [(abs_le.mp (show |v'.1 0| ≤ 1 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v'.1 0).trans h1)).1],
                  by linarith [(abs_le.mp (show |v'.1 1| ≤ 1 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v'.1 1).trans h1)).1]⟩
              have hb2 : -4 < (s • w.1) 0 ∧ -4 < (s • w.1) 1 := by
                have h1 : ‖s • w.1‖ ≤ 2 := by rw [hns]; linarith
                exact ⟨by linarith [(abs_le.mp (show |(s • w.1) 0| ≤ 2 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (s • w.1) 0).trans h1)).1],
                  by linarith [(abs_le.mp (show |(s • w.1) 1| ≤ 2 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (s • w.1) 1).trans h1)).1]⟩
              have hu1 := r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ') hb1.1 hb1.2
              have hu2 := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hb2.1 hb2.2
              have hv_eq : v'.1 = s • w.1 := by dsimp only [mkT] at hz_eq; rw [← hu1.2.1, hz_eq, hu2.2.1]
              have hv1 := mem_closedBall_zero_iff.mp v'.2
              rw [hv_eq, hns] at hv1; linarith)
    exact ⟨f', hf'_cont, fun p hpB => (hf'_bdry p hpB).trans (hf_sm_bdry p hpB),
      by rwa [hSplit_eq], fun p hp => hf'_shell ⟨p, hp, rfl⟩⟩

end ParTorusStepCEmpty

/-- **Unconditional Closure of `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar`** (`k = 0`)
strictly over our own `S24C_06B1` + `S24C_06C1` + `S24C_06C2` two-wall pushdown chain and
`Sub24_05D3.sub24_v3_closedLoc_noPar_of_parTorStepEmptyExact`! -/
theorem s24c_06c3_sub24_v3_closedLoc_noPar_uncond :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar :=
  sub24_v3_closedLoc_noPar_of_parTorStepEmptyExact
    (fun _η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull outCaps probe _ _ _ S1 hClearV3 sph =>
      s24c_06c3_stepC_hParTor_step_empty Qv hLift hFull outCaps probe
        (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
        (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left))
        (Set.subset_union_right.trans Set.subset_union_left)
        S1 hClearV3 sph)

#print axioms s24c_06c3_twoWallPreclear_uncond
#print axioms s24c_06c3_stepC_hParTor_step_empty
#print axioms s24c_06c3_sub24_v3_closedLoc_noPar_uncond
#print axioms s24c_06c3_sub24_v3_closedLoc_noPar_via_cdx24

end Poincare4DModern.Core
