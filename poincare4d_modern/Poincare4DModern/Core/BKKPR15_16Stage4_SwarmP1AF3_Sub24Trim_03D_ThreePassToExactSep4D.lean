import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_03C_Pass2AOneLabel4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_62_LocalRadialPass1_4D

/-!
# Frontier #3 `Sub2.4` Trimmed/Narrow-Shell Track — Module 03D: Full Three-Pass Pipeline to Exact `Extra05Round1SeparatedCapsV2`
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_03D_ThreePassToExactSep4D`)

Chains ALL THREE PASSES end-to-end inside `< (2 / 5) * R`:
1. **Pass 1** (`Sub24_06B.sub24_pass1_rawFamily_preserve_bodyNeckSlab`, `< (3 / 10) * R`):
   clears `s24cLocalFillUnion S1` preserving `extra05_bodyAndNeckSlabObs Qv`.
2. **Pass 2A** (`sub24Trim_pass2A_clear_all_retainedBases` / `sub24Trim_pass2A_rawFamily`, `< (7 / 20) * R`):
   clears `⋃ l, S1.B.swarmRetainedBase S1.ρ l` preserving `s24cBaseObs Qv K_out ∪ s24cLocalFillUnion S1`.
3. **Pass 2B** (`Sub24Trim_02D.sub24Trim_pass2B_rawFamily_to_exact_sep`, `< (2 / 5) * R`):
   clears all `.parallelTorus` necks preserving `s24cBaseObs Qv K_in ∪ s24cLocalFillUnion S1 ∪ retainedBases`
   and outputs **LITERAL `Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)`**!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section ThreePassDriver

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1800000 in
/-- **Full Pass 2A Driver (`sub24Trim_pass2A_clear_all_retainedBases`)**:
Clears ALL Stage-1 retained bases `⋃ l, S1.B.swarmRetainedBase S1.ρ l` inside `< (7 / 20) * R`
from Pass 1's output `f₁` (`< (3 / 10) * R`, avoiding `extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1`),
preserving `s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪ s24cLocalFillUnion S1`. -/
theorem sub24Trim_pass2A_clear_all_retainedBases
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε_s1 Z_extra S1)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (c_out : ℝ) {Z_bdry : Set M}
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (hSph_forCar : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (Set.range (sph l).sphere.core) (Qv.swarmClosedTorusCarrier m))
    (G_all : ∀ l : Qv.Q.S.κ,
      Sub24TrimPass2AGuard Qv hLift S1 c_out Z_bdry l (Set.range (sph l).sphere.core) (sph l).x_hit.1)
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f₁ : Euc 2 → M}
    (hf₁_cont : ContinuousOn f₁ parabLens2D)
    (hf₁_bdry : ∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₁_bdry_Z : f₁ '' parabLensBdry2D ⊆ Z_bdry)
    (hf₁_disj : Disjoint (f₁ '' parabLens2D) (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1))
    (hf₁_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f₁ p)) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₂ : Euc 2 → M,
      ContinuousOn f₂ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₂ '' parabLens2D)
        (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪
          s24cLocalFillUnion S1 ∪ ⋃ l : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ l) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₂ p)) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  classical
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let K_nar : Set M := sub24NarrowClosedShellUnionC Qv c_out
  have hKnar_cl : IsClosed K_nar := sub24_narrowClosedShellUnionC_isClosed Qv c_out hFull.cornerChart_lf
  have hKnar_sub : K_nar ⊆ s24cParTorusShellUnion Qv := sub24_narrowClosedShellUnionC_sub_shell Qv c_out
  have hK0_cl : IsClosed (s24cBaseObs Qv K_nar ∪ s24cLocalFillUnion S1) :=
    (s24cBaseObs_isClosed Qv hLift hFull hKnar_cl).union (s24cLocalFillUnion_isClosed S1)
  have hObs_cl : IsClosed (extra05_bodyAndNeckSlabObs Qv) := extra05_isClosed_bodyAndNeckSlabObs Qv hLift
  have hBdry4_disj : Disjoint (Φ_col '' parabLensBdry4D) (extra05_bodyAndNeckSlabObs Qv) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, ⟨hz0, hz3, hz1, hz2⟩, rfl⟩ hObs
    let p : Euc 2 := WithLp.toLp 2 ![z 1, z 2]
    have hp : p ∈ parabLensBdry2D := ⟨hz1, hz2⟩
    have hzEq : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] = z := by
      ext k; fin_cases k
      · exact hz0.symm
      · rfl
      · rfl
      · exact hz3.symm
    exact Set.disjoint_left.mp hf₁_disj ⟨p, sub24_parabLensBdry2D_subset_parabLens2D hp,
      (hf₁_bdry p hp).trans (congrArg Φ_col hzEq)⟩ (Or.inl hObs)
  let W_col : Set Euc4 := Metric.thickening ρ_c parabLensBdry4D ∩ Φ_col ⁻¹' (extra05_bodyAndNeckSlabObs Qv)ᶜ
  obtain ⟨ρ_a, hρa0, hρa_sub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open
    (hΦ_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hObs_cl.isOpen_compl)
    fun z hz => ⟨Metric.self_subset_thickening hρc0 parabLensBdry4D hz,
      fun h => Set.disjoint_left.mp hBdry4_disj ⟨z, hz, rfl⟩ h⟩
  let ρ_col : ℝ := min ρ_a ρ_c
  have hρcol0 : 0 < ρ_col := lt_min hρa0 hρc0
  have hρcol1 : ρ_col < 1 / 4 := (min_le_right _ _).trans_lt hρc1
  have hTh_sub_c := Metric.thickening_mono (min_le_right ρ_a ρ_c) parabLensBdry4D
  have hTh_sub_a := Metric.thickening_mono (min_le_left ρ_a ρ_c) parabLensBdry4D
  have hΦ_disj_obs : Disjoint (Φ_col '' Metric.thickening ρ_col parabLensBdry4D) (extra05_bodyAndNeckSlabObs Qv) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hObs; exact (hρa_sub (hTh_sub_a hz)).2 hObs
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (7 / 20)).toFinset
  have hRet_cl (m : Qv.Q.S.κ) : IsClosed (S1.B.swarmRetainedBase S1.ρ m) :=
    (s31c_retainedBase_isCompact Qv hLift S1 m).isClosed
  have hRet_sub_T (m : Qv.Q.S.κ) : S1.B.swarmRetainedBase S1.ρ m ⊆ (S1.T m).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq m]; exact Set.subset_union_left
  have hSph_disj_K0 (l : Qv.Q.S.κ) :
      Disjoint (s24cBaseObs Qv K_nar ∪ s24cLocalFillUnion S1) (Set.range (sph l).sphere.core) := by
    rw [Set.disjoint_right]; rintro y hy (((hV | hCr) | hP) | hloc)
    · exact Set.disjoint_left.mp (sph l).clear_stage4Obs hy hV
    · rcases Set.mem_iUnion.mp hCr with ⟨m, hm⟩; exact Set.disjoint_left.mp ((sph l).clear_crescent m) hy hm
    · rcases Set.mem_iUnion.mp (hKnar_sub hP) with ⟨m, hm⟩; exact Set.disjoint_left.mp ((sph l).clear_parTorusShell m) hy hm
    · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
      cases hk : S1.kind m j with
      | parallelTorus => simp [hk] at hj
      | localFill =>
        simp only [hk] at hj
        exact Set.disjoint_left.mp ((sph l).clear_allLocalFill m j
          (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk])) hy hj
  have hInd : ∀ done : Finset Qv.Q.S.κ, done ⊆ L_fin →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (s24cBaseObs Qv K_nar ∪ s24cLocalFillUnion S1 ∪
            (⋃ m ∈ done, S1.B.swarmRetainedBase S1.ρ m) ∪
            (⋃ m ∈ L_fin \ done, Qv.swarmClosedTorusCarrier m)) ∧
        (∀ m ∈ L_fin \ done, ∀ y ∈ f '' parabLens2D ∩ S1.B.swarmRetainedBase S1.ρ m,
          dist (r p₀) (r y) < (3 / 10 : ℝ) * R) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (7 / 20 : ℝ) * R) := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₁, hf₁_cont, hf₁_bdry, ?_, fun m _ y hy => ?_, fun p hp => ?_⟩
      · rw [Set.disjoint_left]; rintro y hy (((hB | hL) | hD) | hC)
        · exact Set.disjoint_left.mp hf₁_disj hy (Or.inl (s24cBaseObs_subset_bodyAndNeckSlab Qv hLift hKnar_sub hB))
        · exact Set.disjoint_left.mp hf₁_disj hy (Or.inr hL)
        · simp at hD
        · rcases Set.mem_iUnion₂.mp hC with ⟨m, _, hm⟩
          exact Set.disjoint_left.mp hf₁_disj hy (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))))
      · rcases hy.1 with ⟨p, hp, rfl⟩; exact hf₁_shell p hp
      · exact (hf₁_shell p hp).trans (by dsimp only [R]; linarith)
    | @insert l s hl_not ih =>
      intro hsub
      have hlL : l ∈ L_fin := hsub (Finset.mem_insert_self l s)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_far, hf_s⟩ := ih (fun m hm => hsub (Finset.mem_insert_of_mem hm))
      by_cases hAlready : Disjoint (f '' parabLens2D) (S1.B.swarmRetainedBase S1.ρ l)
      · refine ⟨f, hf_c, hf_b, ?_, fun m hm => hf_far m (by
            have h := Finset.mem_sdiff.mp hm
            exact Finset.mem_sdiff.mpr ⟨h.1, fun hh => h.2 (Finset.mem_insert_of_mem hh)⟩), hf_s⟩
        rw [Set.disjoint_left]; rintro y hy (((hB | hL) | hD) | hC)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inl hB)))
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inr hL)))
        · rcases Set.mem_iUnion₂.mp hD with ⟨m, hm, hym⟩
          rcases Finset.mem_insert.mp hm with rfl | hms
          · exact Set.disjoint_left.mp hAlready hy hym
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩)))
        · rcases Set.mem_iUnion₂.mp hC with ⟨m, hm, hym⟩
          have h := Finset.mem_sdiff.mp hm
          exact Set.disjoint_left.mp hf_d hy
            (Or.inr (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_sdiff.mpr ⟨h.1, fun hh => h.2 (Finset.mem_insert_of_mem hh)⟩, hym⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_R⟩ := Set.not_disjoint_iff.mp hAlready
        have hSh := sub24Trim_pass2A_shell_30_to_35 Qv hLift S1 sph l hy₁_R
          (hf_far l (Finset.mem_sdiff.mpr ⟨hlL, hl_not⟩) y₁ ⟨hy₁_f, hy₁_R⟩)
        let K_far : Set M := (⋃ m ∈ L_fin \ insert l s, S1.B.swarmRetainedBase S1.ρ m) ∩
          {y : M | (3 / 10 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_cur : Set M := (s24cBaseObs Qv K_nar ∪ s24cLocalFillUnion S1) ∪
          (⋃ m ∈ s, S1.B.swarmRetainedBase S1.ρ m) ∪
          (⋃ m ∈ L_fin \ insert l s, Qv.swarmClosedTorusCarrier m) ∪ K_far
        have hKcur_cl : IsClosed K_cur :=
          ((hK0_cl.union (s.finite_toSet.isClosed_biUnion fun m _ => hRet_cl m)).union
            ((L_fin \ insert l s).finite_toSet.isClosed_biUnion fun m _ => (Qv.swarm_closed_torus_carrier_compact m).isClosed)).union
            (((L_fin \ insert l s).finite_toSet.isClosed_biUnion fun m _ => hRet_cl m).inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r)))
        let B_box_l : Set M :=
          (Qv.Q.cornerChart l).chart.scaledEmbed ''
            sub24CliffordRadBox (cliffR0 + (G_all l).ε_r) (G_all l).y_lo (G_all l).y_hi (G_all l).D_dir
        let S_loc_out : Finset (Σ m : Qv.Q.S.κ, Fin (S1.C m).g) :=
          (L_fin.sigma fun m => (Finset.univ : Finset (Fin (S1.C m).g))).filter
            fun x => ¬ S1.isParTorus x.1 x.2 ∧
              ¬ (s24cPunctureClosedBall S1 x.1 x.2 ⊆ Qv.swarmClosedTorusCarrier l ∪ B_box_l)
        let K_cur_out : Set M := sub24TrimBaseObsWithoutCarrier Qv c_out l ∪
          (⋃ x ∈ S_loc_out, s24cPunctureClosedBall S1 x.1 x.2) ∪
          (⋃ m ∈ s, S1.B.swarmRetainedBase S1.ρ m) ∪
          (⋃ m ∈ L_fin \ insert l s, Qv.swarmClosedTorusCarrier m) ∪ K_far
        have hKout_cl : IsClosed K_cur_out :=
          ((((sub24Trim_baseObsWithoutCarrier_isClosed Qv hLift hFull.cornerChart_lf c_out l).union
            (S_loc_out.finite_toSet.isClosed_biUnion fun x _ => (s24cPunctureClosedBall_isCompact S1 x.1 x.2).isClosed)).union
            (s.finite_toSet.isClosed_biUnion fun m _ => hRet_cl m)).union
            ((L_fin \ insert l s).finite_toSet.isClosed_biUnion fun m _ => (Qv.swarm_closed_torus_carrier_compact m).isClosed)).union
            (((L_fin \ insert l s).finite_toSet.isClosed_biUnion fun m _ => hRet_cl m).inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r)))
        have hKout_sub_K : K_cur_out ⊆ K_cur := by
          rintro y ((((hB | hL) | hS) | hC) | hF)
          · exact Or.inl (Or.inl (Or.inl (Or.inl (sub24Trim_baseObsWithoutCarrier_subset_baseObs Qv c_out l hB))))
          · rcases Set.mem_iUnion₂.mp hL with ⟨x, hx, hyx⟩
            have hnot := (Finset.mem_filter.mp hx).2.1
            refine Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨x.1, Set.mem_iUnion.mpr ⟨x.2, ?_⟩⟩))))
            cases hk : S1.kind x.1 x.2 with
            | parallelTorus => exact False.elim (hnot (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
            | localFill => exact hyx
          · exact Or.inl (Or.inl (Or.inr hS))
          · exact Or.inl (Or.inr hC)
          · exact Or.inr hF
        have hK_split : K_cur ∩ {y : M | dist (r p₀) (r y) < (7 / 20 : ℝ) * R} ⊆
            K_cur_out ∪ Qv.swarmClosedTorusCarrier l ∪ B_box_l := by
          rintro y ⟨((((hB | hL) | hS) | hC) | hF), hy35⟩
          · rcases sub24Trim_baseObs_subset_withoutCarrier_union_carrier Qv hLift c_out l hB with h1 | h2
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))
            · exact Or.inl (Or.inr h2)
          · rcases Set.mem_iUnion.mp hL with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
            cases hk : S1.kind m j with
            | parallelTorus => simp [hk] at hj
            | localFill =>
              simp only [hk] at hj
              have hnot : ¬ S1.isParTorus m j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
              by_cases hsubC : s24cPunctureClosedBall S1 m j ⊆ Qv.swarmClosedTorusCarrier l ∪ B_box_l
              · rcases hsubC hj with hc | hb
                · exact Or.inl (Or.inr hc)
                · exact Or.inr hb
              · have hmL : m ∈ L_fin := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (7 / 20)).mem_toFinset.mpr
                  ⟨y, Or.inr (Set.mem_iUnion.mpr ⟨j, by simp [hk, hj]⟩), show dist (r p₀) (r y) ≤ (7 / 20 : ℝ) * R from le_of_lt hy35⟩
                exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                  ⟨⟨m, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hmL, Finset.mem_univ j⟩, hnot, hsubC⟩, hj⟩))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hS))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr hC)))
          · exact Or.inl (Or.inl (Or.inr hF))
        have hBout_disj_Kout : Disjoint
            ((Qv.Q.cornerChart l).chart.scaledEmbed ''
              sub24CliffordRadBoxOut (G_all l).ε_r (G_all l).y_lo (G_all l).y_hi (G_all l).D_dir) K_cur_out := by
          rw [Set.disjoint_left]; rintro y hy ((((hB | hL) | hS) | hC) | hF)
          · exact Set.disjoint_left.mp (G_all l).hBout_disj_static hy
              (Or.inl (sub24Trim_baseObsWithoutCarrier_subset_bodyNeckWithoutCarrier Qv hLift c_out l hB))
          · rcases Set.mem_iUnion₂.mp hL with ⟨x, hx, hyx⟩
            exact Set.disjoint_left.mp ((G_all l).hBout_disj_loc x.1 x.2 (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2) hy hyx
          · rcases Set.mem_iUnion₂.mp hS with ⟨m, hm, hym⟩
            exact Set.disjoint_left.mp ((G_all l).hBout_disj_forRet m (fun h => hl_not (h ▸ hm))) hy hym
          · rcases Set.mem_iUnion₂.mp hC with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
            exact Set.disjoint_left.mp (G_all l).hBout_disj_static hy
              (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hne⟩, hym⟩)))))
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨m, hm, hym⟩
            exact Set.disjoint_left.mp ((G_all l).hBout_disj_forRet m
              (fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s))) hy hym
        have hΦ_disj_K : Disjoint (Φ_col '' Metric.thickening ρ_col parabLensBdry4D)
            (K_cur ∪ (S1.T l).stage.toThickened.thickening) := by
          rw [Set.disjoint_left]; rintro y hy (((((hB | hL) | hS) | hC) | hF) | hT)
          · exact Set.disjoint_left.mp hΦ_disj (Set.image_mono hTh_sub_c hy) (Or.inl (Or.inl (hB.imp_right fun h => hKnar_sub h)))
          · exact Set.disjoint_left.mp hΦ_disj (Set.image_mono hTh_sub_c hy) (Or.inr hL)
          · rcases Set.mem_iUnion₂.mp hS with ⟨m, _, hym⟩
            exact Set.disjoint_left.mp hΦ_disj (Set.image_mono hTh_sub_c hy) (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hRet_sub_T m hym⟩)))
          · rcases Set.mem_iUnion₂.mp hC with ⟨m, _, hym⟩
            exact Set.disjoint_left.mp hΦ_disj_obs hy (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hym⟩)))
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨m, _, hym⟩
            exact Set.disjoint_left.mp hΦ_disj (Set.image_mono hTh_sub_c hy) (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hRet_sub_T m hym⟩)))
          · exact Set.disjoint_left.mp hΦ_disj (Set.image_mono hTh_sub_c hy) (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hT⟩)))
        have hKcur_sph : Disjoint K_cur (Set.range (sph l).sphere.core) := by
          rw [Set.disjoint_right]; rintro y hy (((h0 | hS) | hC) | hF)
          · exact Set.disjoint_right.mp (hSph_disj_K0 l) hy h0
          · rcases Set.mem_iUnion₂.mp hS with ⟨m, hm, hym⟩
            exact Set.disjoint_left.mp ((sph l).clear_foreignRetBase m (fun h => hl_not (h.symm ▸ hm))) hy hym
          · rcases Set.mem_iUnion₂.mp hC with ⟨m, hm, hym⟩
            exact Set.disjoint_left.mp (hSph_forCar l m (fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s))) hy hym
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨m, hm, hym⟩
            exact Set.disjoint_left.mp ((sph l).clear_foreignRetBase m
              (fun h => (Finset.mem_sdiff.mp hm).2 (h.symm ▸ Finset.mem_insert_self l s))) hy hym
        have hKcur_ret : K_cur ∩ S1.B.swarmRetainedBase S1.ρ l ⊆ s24cBaseObs Qv K_nar ∪ s24cLocalFillAt S1 l := by
          have hS1_for := probe.hForce_retBase S1 (fun m => (hClear.2.2.2.2.1 m).mono_right hProbe_sub) l
          rintro y ⟨((((hB | hL) | hS) | hC) | hF), hyR⟩
          · exact Or.inl hB
          · rcases Set.mem_iUnion.mp hL with ⟨m, hm⟩
            by_cases hml : m = l
            · subst hml; exact Or.inr hm
            · rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
              cases hk : S1.kind m j with
              | parallelTorus => simp [hk] at hj
              | localFill =>
                simp only [hk] at hj
                exact False.elim (Set.disjoint_left.mp (hCL.hLoc_disj_foreign_stage1 m j l
                  (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]) (Ne.symm hml)) hj (hRet_sub_T l hyR))
          · rcases Set.mem_iUnion₂.mp hS with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => hl_not (h ▸ hm)
            exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) (hRet_sub_T m hym) (hRet_sub_T l hyR))
          · rcases Set.mem_iUnion₂.mp hC with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
            exact False.elim (Set.disjoint_left.mp hS1_for hyR (Set.mem_iUnion.mpr ⟨⟨m, hne⟩, Or.inl hym⟩))
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
            exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) (hRet_sub_T m hym) (hRet_sub_T l hyR))
        have hf_disj_Kcar : Disjoint (f '' parabLens2D) (K_cur ∪ Qv.swarmClosedTorusCarrier l) := by
          rw [Set.disjoint_left]; rintro y hy (((((hB | hL) | hS) | hC) | hF) | hCar)
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inl hB)))
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inr hL)))
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr hS))
          · rcases Set.mem_iUnion₂.mp hC with ⟨m, hm, hym⟩
            have h := Finset.mem_sdiff.mp hm
            exact Set.disjoint_left.mp hf_d hy
              (Or.inr (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_sdiff.mpr ⟨h.1, fun hh => h.2 (Finset.mem_insert_of_mem hh)⟩, hym⟩))
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨m, hm, hym⟩
            have h := Finset.mem_sdiff.mp hm
            have hlt := hf_far m (Finset.mem_sdiff.mpr ⟨h.1, fun hh => h.2 (Finset.mem_insert_of_mem hh)⟩) y ⟨hy, hym⟩
            exact absurd hlt (not_lt.mpr hF.2)
          · exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_sdiff.mpr ⟨hlL, hl_not⟩, hCar⟩))
        have hf_bdry_Z : f '' parabLensBdry2D ⊆ Z_bdry := by
          rintro _ ⟨p, hp, rfl⟩; rw [hf_b p hp, ← hf₁_bdry p hp]; exact hf₁_bdry_Z ⟨p, hp, rfl⟩
        obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ :=
          sub24Trim_pass2A_base_step_narrowShell Qv hLift outCaps probe hCar_sub hProbe_sub hCresc_sub
            S1 hClear c_out l (sph l) (G_all l) (hCL.hLoc_disj_ret l) p₀
            hρcol0 hρcol1 (hΦ_sm.mono hTh_sub_c) (hΦ_inj.mono hTh_sub_c)
            (fun z hz => hΦ_bij z (hTh_sub_c hz)) (fun y hy => hΦ_shell y (Set.image_mono hTh_sub_c hy))
            hSh.1 hSh.2.1 hSh.2.2 hKcur_cl hKout_cl
            (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
            hKout_sub_K hK_split hBout_disj_Kout hΦ_disj_K hKcur_sph hKcur_ret
            hf_c hf_b hf_bdry_Z hf_disj_Kcar hf_s
        refine ⟨f', hf'_c, hf'_b, ?_, ?_, hf'_s⟩
        · rw [Set.disjoint_left]; rintro y hy (((hB | hL) | hD) | hC)
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hB)))))
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hL)))))
          · rcases Set.mem_iUnion₂.mp hD with ⟨m, hm, hym⟩
            rcases Finset.mem_insert.mp hm with rfl | hms
            · exact Set.disjoint_left.mp hf'_d hy (Or.inr hym)
            · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩)))))
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inr hC)))
        · intro m hm y ⟨hyf, hym⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hf'_d hyf (Or.inl (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨m, hm, hym⟩, hge⟩))
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, _, hf₂_s⟩ := hInd L_fin (Finset.Subset.refl _)
  refine ⟨f₂, hf₂_c, hf₂_b, ?_, hf₂_s⟩
  rw [Set.disjoint_left]; rintro y hy ((hB | hL) | hR)
  · exact Set.disjoint_left.mp hf₂_d hy (Or.inl (Or.inl (Or.inl hB)))
  · exact Set.disjoint_left.mp hf₂_d hy (Or.inl (Or.inl (Or.inr hL)))
  · rcases Set.mem_iUnion.mp hR with ⟨l, hl⟩; rcases hy with ⟨p, hp, rfl⟩
    have hlL : l ∈ L_fin := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (7 / 20)).mem_toFinset.mpr
      ⟨f₂ p, Or.inl (hRet_sub_T l hl), le_of_lt (hf₂_s p hp)⟩
    exact Set.disjoint_left.mp hf₂_d ⟨p, hp, rfl⟩ (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hlL, hl⟩)))

/-- **Family Pass 2A Wrapper (`sub24Trim_pass2A_rawFamily`)**. -/
theorem sub24Trim_pass2A_rawFamily
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε_s1 Z_extra S1) (hCL : V0Stage1ClosedLocalFillClear S1)
    (c_out : ℝ) (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (hSph_forCar : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (Set.range (sph l).sphere.core) (Qv.swarmClosedTorusCarrier m))
    (G_all : ∀ l : Qv.Q.S.κ, Sub24TrimPass2AGuard Qv hLift S1 c_out
      outCaps.toF3S2.clean.carrierUnion l (Set.range (sph l).sphere.core) (sph l).x_hit.1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (f₁ : B.Idx → Euc 2 → M)
    (hf₁_cont : ∀ i, ContinuousOn (f₁ i) parabLens2D)
    (hf₁_bdry : ∀ i p, p ∈ parabLensBdry2D → f₁ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₁_disj : ∀ i, Disjoint (f₁ i '' parabLens2D) (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1))
    (hf₁_shell : ∀ i p, p ∈ parabLens2D →
      dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f₁ i p)) <
        (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) :
    ∃ f₁₅ : B.Idx → Euc 2 → M,
      (∀ i, ContinuousOn (f₁₅ i) parabLens2D) ∧
      (∀ i p, p ∈ parabLensBdry2D → f₁₅ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      (∀ i, Disjoint (f₁₅ i '' parabLens2D)
        (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪ s24cLocalFillUnion S1 ∪
          ⋃ l : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ l)) ∧
      (∀ i p, p ∈ parabLens2D →
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f₁₅ i p)) <
          (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := by
  have hEach : ∀ i : B.Idx, ∃ f : Euc 2 → M,
      ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D)
        (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪ s24cLocalFillUnion S1 ∪
          ⋃ l : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ l) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := fun i => by
    have hth_sub := Metric.thickening_mono (B.hρc_lt_hi i).le parabLensBdry4D
    have hbdry_Z : f₁ i '' parabLensBdry2D ⊆ outCaps.toF3S2.clean.carrierUnion := by
      rintro _ ⟨p, hp, rfl⟩; rw [hf₁_bdry i p hp, ← B.hf_raw_bdry i p hp]
      exact sub24_stepB_bdry_subset_carrierUnion B i ⟨p, hp, rfl⟩
    exact sub24Trim_pass2A_clear_all_retainedBases Qv hLift hFull outCaps probe
      hCar_sub hProbe_sub hCresc_sub S1 hClear hCL c_out sph hSph_forCar G_all
      (B.hρc0 i) ((B.hρc_lt_hi i).trans (B.hρhi_lt i))
      ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
      (fun z hz => B.hΦ_bij i z (hth_sub hz))
      ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
      (fun y hy => (B.hCol_shell i y (Set.image_mono hth_sub hy)).trans (by
        have := (extra05_r1SlabClearRadius η_fill).pos (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))); linarith))
      (hf₁_cont i) (hf₁_bdry i) hbdry_Z (hf₁_disj i) (hf₁_shell i)
  choose f hf₁ hf₂ hf₃ hf₄ using hEach
  exact ⟨f, hf₁, hf₂, hf₃, hf₄⟩

/-- **Master Three-Pass Exact Separation Theorem (`sub24Trim_threePass_rawFamily_to_exact_sep`)**:
Chains Pass 1 (`Sub24_06B`) → Pass 2A (`sub24Trim_pass2A_rawFamily`) → Pass 2B
(`sub24Trim_pass2B_rawFamily_to_exact_sep`) directly to **LITERAL**
`Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)` (with full all-parameter
`V0ValidCapBV2.hCoreDisjPar`)! -/
theorem sub24Trim_threePass_rawFamily_to_exact_sep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε_s1 Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (hSph_forCar : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (Set.range (sph l).sphere.core) (Qv.swarmClosedTorusCarrier m))
    {c_in c_out : ℝ} (hcin_5120 : (1 / 5120 : ℝ) ≤ c_in) (hcin_le : c_in ≤ c_out)
    (hClass : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
      Cdx24P2LocalRadialClass S1 outCaps.toF3S2.clean.carrierUnion l j)
    (G_all : ∀ l : Qv.Q.S.κ, Sub24TrimPass2AGuard Qv hLift S1 c_out
      outCaps.toF3S2.clean.carrierUnion l (Set.range (sph l).sphere.core) (sph l).x_hit.1)
    (hLo_clear : ∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      ∀ (θ φ : BoundaryS1) (v : ClosedD2), (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (9 / 32 : ℝ) ^ 2 →
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ sub24NarrowClosedShellUnionC Qv c_in)
    (hHi_in_out : ∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      (S1.t l).torusMap j '' sub24TrimHiNeckModel ⊆ sub24NarrowClosedShellUnionC Qv c_out)
    {Z_slab : Set M}
    (hZsl_cl : IsClosed Z_slab) (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) := by
  have hP1 : ∀ i : B.Idx, ∃ f : Euc 2 → M,
      ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D) (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := fun i => by
    have hth_sub := Metric.thickening_mono (B.hρc_lt_hi i).le parabLensBdry4D
    exact cdx24P2_pass1_clear_localRadial Qv hLift hFull S1 hClear.2 hClass
      (B.hρc0 i) ((B.hρc_lt_hi i).trans (B.hρhi_lt i))
      ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
      (fun z hz => B.hΦ_bij i z (hth_sub hz))
      ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
      (fun y hy => B.hCol_shell i y (Set.image_mono hth_sub hy))
      (B.hf_raw_cont i) (B.hf_raw_bdry i)
      (sub24_stepB_bdry_subset_carrierUnion B i)
      (B.hf_raw_disj_bodyNeckSlab i) (B.hf_raw_shell i)
  choose f₁ hf₁_c hf₁_b hf₁_d hf₁_s using hP1
  obtain ⟨f₁₅, hf₁₅_c, hf₁₅_b, hf₁₅_d, hf₁₅_s⟩ :=
    sub24Trim_pass2A_rawFamily Qv hLift hFull outCaps probe hCar_sub hProbe_sub hCresc_sub
      S1 hClear.1.1 hClear.2 c_out sph hSph_forCar G_all C0 B f₁ hf₁_c hf₁_b hf₁_d hf₁_s
  let G_base : ∀ l : Qv.Q.S.κ, Sub24TrimConvexBaseGuard Qv hLift S1 l
      (Set.range (sph l).sphere.core) (sph l).x_hit.1
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out)) :=
    fun l => sub24Trim_pass2A_to_convexBaseGuard outCaps probe hCar_sub hProbe_sub hCresc_sub
      S1 hClear.1.1 (G_all l)
  exact sub24Trim_pass2B_rawFamily_to_exact_sep Qv hLift hFull outCaps S1
    hCar_sub hCresc_sub hClear sph hcin_5120 hcin_le hLo_clear hHi_in_out G_base
    hZsl_cl hZsl_disj C0 B f₁₅ hf₁₅_c hf₁₅_b hf₁₅_d hf₁₅_s

end ThreePassDriver

#print axioms sub24Trim_pass2A_clear_all_retainedBases
#print axioms sub24Trim_pass2A_rawFamily
#print axioms sub24Trim_threePass_rawFamily_to_exact_sep

end Poincare4DModern.Core
