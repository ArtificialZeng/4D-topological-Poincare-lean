import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D2_StepFParam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` — Module 05D3: Exact `K_par = ∅` Step-C Driver (`K_ext ⊆ s24cStage1Obs ... ∅`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D3_StepCExactEmptyDriver4D`)

Provides the exact `K_par = ∅` two-pass Step-C driver where the `.parallelTorus` single-step
obligation **`Sub24ParTorStepEmptyExact`** receives the actual Pass-2 invariant
`K_ext ⊆ s24cStage1Obs Qv hLift S1 ∅` (rather than `s24cParTorusShellUnion Qv`), matching
`S24C_06B2.s24c_stepC_hParTor_step_empty` and `Cdx24_06.cdx24_exact_sweep_obstacle_split`
character-for-character!

Exports:
- **`Sub24ParTorStepEmptyExact`**: exact `K_par = ∅` `.parallelTorus` push-down step.
- **`sub24_stepC_clear_all_empty_exact`**: full two-pass Round-1 Step-C driver outputting
  literal `S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B ∅`.
- **`sub24_v3_closedLoc_noPar_of_parTorStepEmptyExact`**: end-to-end closure of
  `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar` from `Sub24ParTorStepEmptyExact` alone!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ExactEmptyStepCDriver

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact `K_par = ∅` `.parallelTorus` clearing step receiving the actual Pass-2 invariant
`K_ext ⊆ s24cStage1Obs Qv hLift S1 ∅` and `Φ_col` disjoint from `s24cStage1Obs Qv hLift S1 ∅`. -/
def Sub24ParTorStepEmptyExact
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅) : Prop :=
  ∀ (l : Qv.Q.S.κ) (j : Fin (S1.C l).g), S1.isParTorus l j →
    ∀ (p₀ : M) {ρ_c : ℝ} {Φ_col : Euc4 → M},
    0 < ρ_c → ρ_c < 1 / 4 →
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) →
    Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 ∅) →
    (∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) →
    (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} →
    Set.range (sph l).sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} →
    ∀ {K_ext : Set M}, IsClosed K_ext →
      s24cBaseObs Qv ∅ ∪ s24cLocalFillUnion S1 ⊆ K_ext →
      K_ext ⊆ s24cStage1Obs Qv hLift S1 ∅ →
      Disjoint K_ext (Set.range (sph l).sphere.core) →
      K_ext ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
        s24cBaseObs Qv ∅ ∪ s24cLocalFillAt S1 l ∪
          ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D →
      K_ext ∩ ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆ s24cBaseObs Qv ∅ →
      ∀ {f : Euc 2 → M}, ContinuousOn f parabLens2D →
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
        Disjoint (f '' parabLens2D) (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l) →
        (∀ p ∈ parabLens2D,
          dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) →
        ∃ f' : Euc 2 → M,
          ContinuousOn f' parabLens2D ∧
          (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
          Disjoint (f' '' parabLens2D)
            (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l ∪ (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
          (∀ p ∈ parabLens2D,
            dist (r p₀) (r (f' p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))

private lemma sub24_d3_stage1Obs_empty_sub_shell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    s24cStage1Obs Qv hLift S1 ∅ ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
  rintro y ((hb | hT) | hloc)
  · exact Or.inl (Or.inl (hb.imp_right fun hp => False.elim hp))
  · exact Or.inl (Or.inr hT)
  · exact Or.inr hloc

private lemma sub24_d3_localFillBall_in_3_10
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {p₀ y₁ : M} {l : Qv.Q.S.κ} {j : Fin (S1.C l).g}
    (hy₁ : y₁ ∈ s24cPunctureClosedBall S1 l j)
    (hy₁_sh : dist (r p₀) (r y₁) < (26 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    s24cPunctureClosedBall S1 l j ⊆
      {y : M | dist (r p₀) (r y) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  intro y hy
  set R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hη₁ := s24c_r1SlabClear_le_of_shell hy₁_sh
  have hd : dist (r y₁) (r y) < extra05_r1SlabClearRadius η_fill (r y₁) / 144 := by
    have h := (s24c_punctureClosedBall_small Qv hLift S1 l j y₁ hy₁ y hy).trans_le
      (sub24_twoRoundEta_le_preSlab2 η_fill (r y₁))
    rwa [s24c_r1PreSlab2_eq_div] at h
  have htri := dist_triangle (r p₀) (r y₁) (r y)
  change dist (r p₀) (r y) < (3 / 10 : ℝ) * R
  linarith

/-- Pass 1 (`K_par = ∅`) directly from `V0Stage1ClearV3_ClosedLoc` (no `hParTor` needed). -/
private theorem sub24_d3_pass1_clear_localFill_empty
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f_raw : Euc 2 → M}
    (hf_cont : ContinuousOn f_raw parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f_raw p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f_raw '' parabLens2D) (s24cBaseObs Qv ∅))
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f_raw p)) < (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₁ : Euc 2 → M,
      ContinuousOn f₁ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₁ '' parabLens2D) (s24cBaseObs Qv ∅ ∪ s24cLocalFillUnion S1) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₁ p)) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  have hCL := hClearV3.2
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (3 / 10)).toFinset
  let LocIdx := Σ l : Qv.Q.S.κ, Fin (S1.C l).g
  let S_loc : Finset LocIdx :=
    (L_fin.sigma fun l => (Finset.univ : Finset (Fin (S1.C l).g))).filter
      fun x => ¬ S1.isParTorus x.1 x.2
  have hSloc_notPar : ∀ x ∈ S_loc, ¬ S1.isParTorus x.1 x.2 := fun x hx =>
    (Finset.mem_filter.mp hx).2
  let ctr : LocIdx → M := fun x =>
    (S1.B.base x.1).F (S1.ρ x.1) (euc2ProdToEuc4 ((S1.C x.1).u x.2, 0))
  have hctr_in_ball : ∀ x : LocIdx, ctr x ∈ s24cPunctureClosedBall S1 x.1 x.2 := fun x =>
    ⟨euc2ProdToEuc4 ((S1.C x.1).u x.2, 0),
     ⟨(⟨(S1.C x.1).u x.2, mem_closedBall_zero_iff.mpr
         (by linarith [(S1.C x.1).size_pos (S1.δ x.1) x.2, (S1.C x.1).size_in (S1.δ x.1) x.2])⟩,
       ⟨0, mem_closedBall_self zero_le_one⟩),
      by simpa using ((S1.C x.1).size_pos (S1.δ x.1) x.2).le, rfl⟩, rfl⟩
  have hBall_in_union : ∀ x ∈ S_loc, s24cPunctureClosedBall S1 x.1 x.2 ⊆ s24cLocalFillUnion S1 := by
    intro x hx y hy
    refine Set.mem_iUnion.mpr ⟨x.1, Set.mem_iUnion.mpr ⟨x.2, ?_⟩⟩
    cases hk : S1.kind x.1 x.2 with
    | localFill => exact hy
    | parallelTorus =>
      exact False.elim (hSloc_notPar x hx (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
  let P_pts : Set M := (S_loc.image ctr : Set M)
  have hBase_sub_big : s24cBaseObs Qv ∅ ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) :=
    fun y hy => Or.inl (Or.inl (hy.imp_right fun hp => False.elim hp))
  have hΦ_disj_P : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) P_pts := by
    refine hΦ_disj.mono_right ?_
    rintro _ hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x, hxS, rfl⟩
    exact Or.inr (hBall_in_union x hxS (hctr_in_ball x))
  obtain ⟨f₀, hf₀_c, hf₀_b, hf₀_d, hf₀_s⟩ :=
    s24c_resmooth_miss_finite_pts P.continuous_r
      (by norm_num : (0 : ℝ) < 26 / 100) (by norm_num : (0 : ℝ) ≤ 1 / 12)
      (by norm_num : 2 * (26 / 100 : ℝ) + (26 / 100) * (1 / 12) ≤ 1)
      (s24c_r1SlabClear_lipschitz η_fill)
      (s24cBaseObs_isClosed Qv hLift hFull isClosed_empty) (Finset.finite_toSet _)
      hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
      (hΦ_disj.mono_right hBase_sub_big) hΦ_disj_P
      (fun y hy => (hΦ_shell y hy).trans (by linarith [(extra05_r1SlabClearRadius η_fill).pos (r p₀)]))
      hf_cont hf_bdry hf_disj
      (fun p hp => (hf_shell p hp).trans (by linarith [(extra05_r1SlabClearRadius η_fill).pos (r p₀)]))
  have hBall_cl : ∀ x : LocIdx, IsClosed (s24cPunctureClosedBall S1 x.1 x.2) := fun x => by
    have hK_cpt : IsCompact (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C x.1).u x.2‖ ≤ (S1.δ x.1).1 x.2}) := by
      have : CompactSpace StandardHandle :=
        @instCompactSpaceProd _ _ _ _
          (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1))
          (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1))
      exact (isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
        continuous_const).isCompact.image
        (euc2ProdToEuc4CLM.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
    exact (hK_cpt.image (s24c_baseF_continuous S1 x.1)).isClosed
  let U₃ : Set M := {y : M | dist (r p₀) (r y) < (3 / 10 : ℝ) * R}
  have hU₃_open : IsOpen U₃ := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hInd : ∀ done : Finset LocIdx, done ⊆ S_loc →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (s24cBaseObs Qv ∅ ∪ ⋃ x ∈ done, s24cPunctureClosedBall S1 x.1 x.2) ∧
        (∀ x ∈ S_loc \ done, ctr x ∉ f '' parabLens2D) ∧
        (∀ x ∈ S_loc \ done, ∀ y ∈ f '' parabLens2D ∩ s24cPunctureClosedBall S1 x.1 x.2,
          dist (r p₀) (r y) < (26 / 100 : ℝ) * R) ∧
        f '' parabLens2D ⊆ U₃ := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₀, hf₀_c, hf₀_b, ?_, fun x hx hmem => ?_, fun x _ y hy => ?_, ?_⟩
      · simpa using hf₀_d.mono_right Set.subset_union_left
      · exact Set.disjoint_left.mp hf₀_d hmem
          (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem ctr (Finset.mem_sdiff.mp hx).1)))
      · rcases hy.1 with ⟨p, hp, rfl⟩; exact hf₀_s p hp
      · rintro _ ⟨p, hp, rfl⟩; exact (hf₀_s p hp).trans (by dsimp only [R]; linarith)
    | @insert a s ha_not ih =>
      intro hsub
      have haS : a ∈ S_loc := hsub (Finset.mem_insert_self a s)
      have hsS : s ⊆ S_loc := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_ctr, hf_far, hf_u⟩ := ih hsS
      by_cases hAlready : Disjoint (f '' parabLens2D) (s24cPunctureClosedBall S1 a.1 a.2)
      · refine ⟨f, hf_c, hf_b, ?_, fun x hx => hf_ctr x (by
            have := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩),
          fun x hx => hf_far x (by
            have := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩), hf_u⟩
        rw [Set.disjoint_left]; rintro y hy (hb | hu)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl hb)
        · rcases Set.mem_iUnion₂.mp hu with ⟨x, hx, hyx⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Set.disjoint_left.mp hAlready hy hyx
          · exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_a⟩ := Set.not_disjoint_iff.mp hAlready
        have ha_sd : a ∈ S_loc \ s := Finset.mem_sdiff.mpr ⟨haS, ha_not⟩
        have hBa_sub_U : s24cPunctureClosedBall S1 a.1 a.2 ⊆ U₃ :=
          sub24_d3_localFillBall_in_3_10 Qv hLift S1 hy₁_a (hf_far a ha_sd y₁ ⟨hy₁_f, hy₁_a⟩)
        let K_rem_ctr : Set M := ((S_loc \ insert a s).image ctr : Set M)
        let K_rem_far : Set M :=
          (⋃ x ∈ S_loc \ insert a s, s24cPunctureClosedBall S1 x.1 x.2) ∩
            {y : M | (26 / 100 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_av : Set M :=
          (s24cBaseObs Qv ∅ ∪ ⋃ x ∈ s, s24cPunctureClosedBall S1 x.1 x.2) ∪
            (K_rem_ctr ∪ K_rem_far)
        have hKav_cl : IsClosed K_av :=
          ((s24cBaseObs_isClosed Qv hLift hFull isClosed_empty).union
            (s.finite_toSet.isClosed_biUnion fun x _ => hBall_cl x)).union
          ((Finset.finite_toSet _).isClosed.union
            (((S_loc \ insert a s).finite_toSet.isClosed_biUnion fun x _ => hBall_cl x).inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r))))
        have hBa_av : Disjoint (s24cPunctureClosedBall S1 a.1 a.2) K_av := by
          rw [Set.disjoint_left]; rintro y hya ((hb | hs') | (hc' | hfar'))
          · exact Set.disjoint_left.mp
              (sub24_stepC_hLoc_disj_baseObs_empty Qv hLift hCresc_sub S1 hClearV3.1.1 a.1 a.2 (hSloc_notPar a haS))
              hya hb
          · rcases Set.mem_iUnion₂.mp hs' with ⟨x, hxs, hyx⟩
            have hne : a ≠ x := fun h => ha_not (h ▸ hxs)
            exact Set.disjoint_left.mp
              (hCL.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS) (hSloc_notPar x (hsS hxs)) hne) hya hyx
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hc') with ⟨x, hx, rfl⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hne : a ≠ x := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
            exact Set.disjoint_left.mp
              (hCL.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS) (hSloc_notPar x hxsd.1) hne)
              hya (hctr_in_ball x)
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨x, hx, hyx⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hne : a ≠ x := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
            exact Set.disjoint_left.mp
              (hCL.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS) (hSloc_notPar x hxsd.1) hne) hya hyx
        have hf_av : Disjoint (f '' parabLens2D) K_av := by
          refine Disjoint.union_right hf_d (Disjoint.union_right ?_ ?_)
          · rw [Set.disjoint_left]; rintro _ hy hx
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x, hx', rfl⟩
            have hxsd := Finset.mem_sdiff.mp hx'
            exact hf_ctr x (Finset.mem_sdiff.mpr ⟨hxsd.1, fun h => hxsd.2 (Finset.mem_insert_of_mem h)⟩) hy
          · rw [Set.disjoint_left]; rintro y hy ⟨hxu, hge⟩
            rcases Set.mem_iUnion₂.mp hxu with ⟨x, hx, hyx⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hlt := hf_far x (Finset.mem_sdiff.mpr ⟨hxsd.1, fun h => hxsd.2 (Finset.mem_insert_of_mem h)⟩)
              y ⟨hy, hyx⟩
            change (26 / 100 : ℝ) * R ≤ dist (r p₀) (r y) at hge
            linarith
        have hf_bdy_disj : Disjoint (f '' parabLensBdry2D) (s24cPunctureClosedBall S1 a.1 a.2) := by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hya
          rw [hf_b p hp] at hya
          have hth : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_c parabLensBdry4D :=
            Metric.self_subset_thickening hρc0 parabLensBdry4D ⟨rfl, rfl, hp⟩
          exact Set.disjoint_left.mp hΦ_disj ⟨_, hth, rfl⟩ (Or.inr (hBall_in_union a haS hya))
        obtain ⟨U_loc, hUloc_open, hUloc_sub, hUloc_sm, hUloc_bij, hUloc_inj⟩ :=
          hCL.hLoc_chart a.1 a.2 (hSloc_notPar a haS)
        obtain ⟨_, f', _, hf'_c, hf'_b, hf'_d, hf'_u⟩ :=
          v0d_clear_localFill_puncture_noUF S1 a.1 a.2 (hSloc_notPar a haS)
            hUloc_open hUloc_sub hUloc_sm hUloc_bij hUloc_inj
            hKav_cl hU₃_open hBa_av hBa_sub_U
            hf_c hf_av hf_u hf_bdy_disj (hf_ctr a ha_sd)
        refine ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (hf_b p hp), ?_, ?_, ?_, hf'_u⟩
        · rw [Set.disjoint_left]; rintro y hy (hb | hu)
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl hb))))
          · rcases Set.mem_iUnion₂.mp hu with ⟨x, hx, hyx⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hyx))
            · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩)))))
        · intro x hx hmem
          exact Set.disjoint_left.mp hf'_d hmem
            (Or.inl (Or.inl (Or.inr (Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem ctr hx))))))
        · intro x hx y ⟨hyf, hyx⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hf'_d hyf
            (Or.inl (Or.inl (Or.inr (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨x, hx, hyx⟩, hge⟩))))
  obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, _, _, hf₁_u⟩ := hInd S_loc (Finset.Subset.refl _)
  refine ⟨f₁, hf₁_c, hf₁_b, ?_, fun p hp => hf₁_u ⟨p, hp, rfl⟩⟩
  rw [Set.disjoint_left]; rintro y hy (hb | hloc)
  · exact Set.disjoint_left.mp hf₁_d hy (Or.inl hb)
  · rcases Set.mem_iUnion.mp hloc with ⟨l, hl⟩
    rcases Set.mem_iUnion.mp hl with ⟨j, hj⟩
    cases hk : S1.kind l j with
    | parallelTorus => simp [hk] at hj
    | localFill =>
      simp only [hk] at hj
      have hnp : ¬ S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      have hlL : l ∈ L_fin := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (3 / 10)).mem_toFinset.mpr
        ⟨y, Or.inr (Set.mem_iUnion.mpr ⟨j, by simp only [hk]; exact hj⟩),
          (by
            rcases hy with ⟨p, hp, rfl⟩
            exact le_of_lt (show dist (r p₀) (r (f₁ p)) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)
              from hf₁_u ⟨p, hp, rfl⟩))⟩
      have hxS : (⟨l, j⟩ : LocIdx) ∈ S_loc :=
        Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hlL, Finset.mem_univ j⟩, hnp⟩
      exact Set.disjoint_left.mp hf₁_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨⟨l, j⟩, hxS, hj⟩))

/-- Pass 2 (`K_par = ∅`) preserving exact `K_ext ⊆ s24cStage1Obs Qv hLift S1 ∅`. -/
private theorem sub24_d3_pass2_clear_stage1_empty_exact
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (hParTor : Sub24ParTorStepEmptyExact η_fill Qv hLift S1 sph)
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f₁ : Euc 2 → M}
    (hf₁_cont : ContinuousOn f₁ parabLens2D)
    (hf₁_bdry : ∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₁_disj : Disjoint (f₁ '' parabLens2D) (s24cBaseObs Qv ∅ ∪ s24cLocalFillUnion S1))
    (hf₁_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f₁ p)) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₂ : Euc 2 → M,
      ContinuousOn f₂ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₂ '' parabLens2D) (s24cStage1Obs Qv hLift S1 ∅) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₂ p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  obtain ⟨ownProbe, hS1_own⟩ := hClearV3.1.2.2.2
  have hCL := hClearV3.2
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (2 / 5)).toFinset
  have hK0_cl : IsClosed (s24cBaseObs Qv ∅ ∪ s24cLocalFillUnion S1) :=
    (s24cBaseObs_isClosed Qv hLift hFull isClosed_empty).union (s24cLocalFillUnion_isClosed S1)
  have hK0_sub_emp : s24cBaseObs Qv ∅ ∪ s24cLocalFillUnion S1 ⊆ s24cStage1Obs Qv hLift S1 ∅ := by
    rintro y (hb | hl)
    · exact Or.inl (Or.inl hb)
    · exact Or.inr hl
  have hΦ_disj_emp : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 ∅) :=
    hΦ_disj.mono_right (sub24_d3_stage1Obs_empty_sub_shell Qv hLift S1)
  have hSph_disj_K0 : ∀ l : Qv.Q.S.κ,
      Disjoint (s24cBaseObs Qv ∅ ∪ s24cLocalFillUnion S1) (Set.range (sph l).sphere.core) := fun l => by
    rw [Set.disjoint_right]; rintro y hy (((hV | hCr) | hP) | hloc)
    · exact Set.disjoint_left.mp (sph l).clear_stage4Obs hy hV
    · rcases Set.mem_iUnion.mp hCr with ⟨m, hm⟩
      exact Set.disjoint_left.mp ((sph l).clear_crescent m) hy hm
    · exact False.elim hP
    · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
      cases hk : S1.kind m j with
      | parallelTorus => simp [hk] at hj
      | localFill =>
        simp only [hk] at hj
        exact Set.disjoint_left.mp ((sph l).clear_allLocalFill m j
          (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk])) hy hj
  have hSph_disj_T : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.T m).stage.toThickened.thickening (Set.range (sph l).sphere.core) := fun l m hne => by
    rw [S1.stage1_thickening_eq m, Set.disjoint_right]; rintro y hy (hret | htor)
    · exact Set.disjoint_left.mp ((sph l).clear_foreignRetBase m hne.symm) hy hret
    · rcases Set.mem_iUnion.mp htor with ⟨j, hj⟩
      exact Set.disjoint_left.mp ((sph l).clear_stage1Tor m j) hy hj
  have hT_cl : ∀ m : Qv.Q.S.κ, IsClosed (S1.T m).stage.toThickened.thickening := fun m =>
    (S1.T m).stage.toThickened.isCompact_thickening.isClosed
  have hTor_cl : ∀ l (j : Fin (S1.C l).g), IsClosed ((S1.t l).torusMap j '' modelPuncturedTorus4D) :=
    fun l j => (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  have hInd : ∀ done : Finset Qv.Q.S.κ, done ⊆ L_fin →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (s24cBaseObs Qv ∅ ∪ s24cLocalFillUnion S1 ∪
            ⋃ m ∈ done, (S1.T m).stage.toThickened.thickening) ∧
        (∀ m ∈ L_fin \ done, ∀ y ∈ f '' parabLens2D ∩ (S1.T m).stage.toThickened.thickening,
          dist (r p₀) (r y) < (7 / 20 : ℝ) * R) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * R) := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₁, hf₁_cont, hf₁_bdry, by simpa using hf₁_disj, fun m _ y hy => ?_, fun p hp => ?_⟩
      · rcases hy.1 with ⟨p, hp, rfl⟩
        exact (hf₁_shell p hp).trans (by dsimp only [R]; linarith)
      · exact (hf₁_shell p hp).trans (by dsimp only [R]; linarith)
    | @insert l s hl_not ih =>
      intro hsub
      have hlL : l ∈ L_fin := hsub (Finset.mem_insert_self l s)
      have hsL : s ⊆ L_fin := fun m hm => hsub (Finset.mem_insert_of_mem hm)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_far, hf_s⟩ := ih hsL
      by_cases hAlready : Disjoint (f '' parabLens2D) (S1.T l).stage.toThickened.thickening
      · refine ⟨f, hf_c, hf_b, ?_, fun m hm => hf_far m (by
            have := Finset.mem_sdiff.mp hm
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩), hf_s⟩
        rw [Set.disjoint_left]; rintro y hy (h0 | hu)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl h0)
        · rcases Set.mem_iUnion₂.mp hu with ⟨m, hm, hym⟩
          rcases Finset.mem_insert.mp hm with rfl | hms
          · exact Set.disjoint_left.mp hAlready hy hym
          · exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_T⟩ := Set.not_disjoint_iff.mp hAlready
        have hSh := s24c_stage1_localFill_and_sphere_in_shell Qv hLift S1 sph l
          ⟨y₁, Or.inl hy₁_T, hf_far l (Finset.mem_sdiff.mpr ⟨hlL, hl_not⟩) y₁ ⟨hy₁_f, hy₁_T⟩⟩
        let K_far : Set M :=
          (⋃ m ∈ L_fin \ insert l s, (S1.T m).stage.toThickened.thickening) ∩
            {y : M | (7 / 20 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_cur : Set M :=
          (s24cBaseObs Qv ∅ ∪ s24cLocalFillUnion S1 ∪
            ⋃ m ∈ s, (S1.T m).stage.toThickened.thickening) ∪ K_far
        have hKcur_cl : IsClosed K_cur :=
          (hK0_cl.union (s.finite_toSet.isClosed_biUnion fun m _ => hT_cl m)).union
            (((L_fin \ insert l s).finite_toSet.isClosed_biUnion fun m _ => hT_cl m).inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r)))
        have hKcur_sub_emp : K_cur ⊆ s24cStage1Obs Qv hLift S1 ∅ := by
          rintro y ((h0 | hs') | hfar')
          · exact hK0_sub_emp h0
          · rcases Set.mem_iUnion₂.mp hs' with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
        have hKcur_sub_big : K_cur ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) :=
          hKcur_sub_emp.trans (sub24_d3_stage1Obs_empty_sub_shell Qv hLift S1)
        have hKcur_sph : Disjoint K_cur (Set.range (sph l).sphere.core) := by
          refine Disjoint.union_left (Disjoint.union_left (hSph_disj_K0 l) ?_) ?_
          · exact disjoint_iUnion₂_left.mpr fun m hm => hSph_disj_T l m (fun h => hl_not (h ▸ hm))
          · exact (disjoint_iUnion₂_left.mpr fun m hm =>
              hSph_disj_T l m (fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s))).mono_left
              Set.inter_subset_left
        have hKcur_ret : K_cur ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
            s24cBaseObs Qv ∅ ∪ s24cLocalFillAt S1 l := by
          have hRet_T : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
            rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
          rintro y ⟨((hb | hloc) | hs') | hfar', hyR⟩
          · exact Or.inl hb
          · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
            by_cases hml : m = l
            · subst hml; exact Or.inr hm
            · rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
              cases hk : S1.kind m j with
              | parallelTorus => simp [hk] at hj
              | localFill =>
                simp only [hk] at hj
                have hnp : ¬ S1.isParTorus m j := by
                  simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
                exact False.elim (Set.disjoint_left.mp
                  (hCL.hLoc_disj_foreign_stage1 m j l hnp (Ne.symm hml)) hj (hRet_T hyR))
          · rcases Set.mem_iUnion₂.mp hs' with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => hl_not (h ▸ hm)
            exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) hym (hRet_T hyR))
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
            exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) hym (hRet_T hyR))
        have hf_kcur : Disjoint (f '' parabLens2D) K_cur := by
          refine Disjoint.union_right hf_d ?_
          rw [Set.disjoint_left]; rintro y hy ⟨hmu, hge⟩
          rcases Set.mem_iUnion₂.mp hmu with ⟨m, hm, hym⟩
          have hmsd := Finset.mem_sdiff.mp hm
          have hlt := hf_far m (Finset.mem_sdiff.mpr ⟨hmsd.1, fun h => hmsd.2 (Finset.mem_insert_of_mem h)⟩)
            y ⟨hy, hym⟩
          change (7 / 20 : ℝ) * R ≤ dist (r p₀) (r y) at hge
          linarith
        obtain ⟨fb, hfb_c, hfb_b, hfb_d, hfb_s⟩ :=
          sub24_stepC_hBase_step_empty Qv hLift outCaps probe ownProbe
            hCar_sub hProbe_sub hCresc_sub S1 hClearV3.1.1 hS1_own sph l
            (hCL.hLoc_disj_ret l) p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
            hSh.1 hSh.2.2 hKcur_cl (Set.subset_union_left.trans Set.subset_union_left)
            hKcur_sub_big hKcur_sph hKcur_ret hf_c hf_b hf_kcur hf_s
        have hTor_ind : ∀ n : ℕ, n ≤ (S1.C l).g →
            ∃ ft : Euc 2 → M,
              ContinuousOn ft parabLens2D ∧
              (∀ p ∈ parabLensBdry2D, ft p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
              Disjoint (ft '' parabLens2D)
                (K_cur ∪ S1.B.swarmRetainedBase S1.ρ l ∪
                  ⋃ (j : Fin (S1.C l).g) (_ : j.1 < n), (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
              (∀ p ∈ parabLens2D, dist (r p₀) (r (ft p)) < (2 / 5 : ℝ) * R) := by
          intro n
          induction n with
          | zero =>
            intro _; exact ⟨fb, hfb_c, hfb_b, by simpa using hfb_d, hfb_s⟩
          | succ n ihn =>
            intro hn
            obtain ⟨ft, hft_c, hft_b, hft_d, hft_s⟩ := ihn (Nat.le_of_succ_le hn)
            let j : Fin (S1.C l).g := ⟨n, hn⟩
            let K_ext_j : Set M := K_cur ∪
              ⋃ (j' : Fin (S1.C l).g) (_ : j'.1 < n), (S1.t l).torusMap j' '' modelPuncturedTorus4D
            by_cases hpar : S1.isParTorus l j
            · have hKej_cl : IsClosed K_ext_j :=
                hKcur_cl.union
                  (isClosed_iUnion_of_finite fun j' => isClosed_iUnion_of_finite fun _ => hTor_cl l j')
              have hKej_sub_emp : K_ext_j ⊆ s24cStage1Obs Qv hLift S1 ∅ := by
                rintro y (hk | ht)
                · exact hKcur_sub_emp hk
                · rcases Set.mem_iUnion₂.mp ht with ⟨j', _, hj'⟩
                  exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, by
                    rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j', hj'⟩)⟩))
              have hKej_sph : Disjoint K_ext_j (Set.range (sph l).sphere.core) :=
                Disjoint.union_left hKcur_sph
                  (disjoint_iUnion₂_left.mpr fun j' _ => ((sph l).clear_stage1Tor l j').symm)
              have hKej_ret : K_ext_j ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
                  s24cBaseObs Qv ∅ ∪ s24cLocalFillAt S1 l ∪
                    ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j},
                      (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D := by
                rintro y ⟨hk | ht, hyR⟩
                · exact Or.inl (hKcur_ret ⟨hk, hyR⟩)
                · rcases Set.mem_iUnion₂.mp ht with ⟨j', hj'lt, hj'⟩
                  exact Or.inr (Set.mem_iUnion.mpr
                    ⟨⟨j', fun h => by subst h; exact Nat.lt_irrefl _ hj'lt⟩, hj'⟩)
              have hTor_T : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆
                  (S1.T l).stage.toThickened.thickening := by
                rw [S1.stage1_thickening_eq l]
                exact fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
              have hKej_tor : K_ext_j ∩ ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆
                  s24cBaseObs Qv ∅ := by
                rintro y ⟨(((hb | hloc) | hs') | hfar') | ht, hyJ⟩
                · exact hb
                · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
                  rcases Set.mem_iUnion.mp hm with ⟨j', hj'⟩
                  cases hk : S1.kind m j' with
                  | parallelTorus => simp [hk] at hj'
                  | localFill =>
                    simp only [hk] at hj'
                    have hnp : ¬ S1.isParTorus m j' := by
                      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
                    by_cases hml : m = l
                    · subst hml
                      exact False.elim (Set.disjoint_left.mp
                        (hCL.hLoc_disj_own_parTor m j' j hnp hpar) hj' hyJ)
                    · exact False.elim (Set.disjoint_left.mp
                        (hCL.hLoc_disj_foreign_stage1 m j' l hnp (Ne.symm hml)) hj' (hTor_T hyJ))
                · rcases Set.mem_iUnion₂.mp hs' with ⟨m, hm, hym⟩
                  have hne : m ≠ l := fun h => hl_not (h ▸ hm)
                  exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) hym (hTor_T hyJ))
                · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨m, hm, hym⟩
                  have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
                  exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) hym (hTor_T hyJ))
                · rcases Set.mem_iUnion₂.mp ht with ⟨j', hj'lt, hyj'⟩
                  have hne : j' ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hj'lt
                  exact False.elim (Set.disjoint_left.mp ((S1.t l).htor_pw hne) hyj' hyJ)
              have hft_d' : Disjoint (ft '' parabLens2D) (K_ext_j ∪ S1.B.swarmRetainedBase S1.ρ l) := by
                refine hft_d.mono_right ?_
                rintro y ((hk | ht) | hr)
                · exact Or.inl (Or.inl hk)
                · exact Or.inr ht
                · exact Or.inl (Or.inr hr)
              obtain ⟨ft', hft'_c, hft'_b, hft'_d, hft'_s⟩ :=
                hParTor l j hpar p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj_emp hΦ_shell
                  hSh.1 hSh.2.2 hKej_cl
                  ((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left)
                  hKej_sub_emp hKej_sph hKej_ret hKej_tor hft_c hft_b hft_d' hft_s
              refine ⟨ft', hft'_c, hft'_b, ?_, hft'_s⟩
              rw [Set.disjoint_left]; rintro y hy ((hk | hr) | ht)
              · exact Set.disjoint_left.mp hft'_d hy (Or.inl (Or.inl (Or.inl hk)))
              · exact Set.disjoint_left.mp hft'_d hy (Or.inl (Or.inr hr))
              · rcases Set.mem_iUnion₂.mp ht with ⟨j', hj'lt, hyj'⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj'lt with hlt | heq
                · exact Set.disjoint_left.mp hft'_d hy
                    (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j', hlt, hyj'⟩))))
                · have hjeq : j' = j := Fin.ext heq; subst hjeq
                  exact Set.disjoint_left.mp hft'_d hy (Or.inr hyj')
            · have hsub_loc : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ s24cLocalFillUnion S1 := by
                cases hk : S1.kind l j with
                | parallelTorus =>
                  exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
                | localFill _ fill hteq _ _ _ _ _ =>
                  intro y hy; rw [hteq] at hy
                  refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
                  simp only [hk]; exact fill.htor_sub hy
              refine ⟨ft, hft_c, hft_b, ?_, hft_s⟩
              rw [Set.disjoint_left]; rintro y hy (h0 | ht)
              · exact Set.disjoint_left.mp hft_d hy (Or.inl h0)
              · rcases Set.mem_iUnion₂.mp ht with ⟨j', hj'lt, hyj'⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj'lt with hlt | heq
                · exact Set.disjoint_left.mp hft_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨j', hlt, hyj'⟩))
                · have hjeq : j' = j := Fin.ext heq; subst hjeq
                  exact Set.disjoint_left.mp hft_d hy
                    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hsub_loc hyj'))))))
        obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ := hTor_ind (S1.C l).g le_rfl
        refine ⟨f', hf'_c, hf'_b, ?_, ?_, hf'_s⟩
        · rw [Set.disjoint_left]; rintro y hy (h0 | hu)
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl h0))))
          · rcases Set.mem_iUnion₂.mp hu with ⟨m, hm, hym⟩
            rcases Finset.mem_insert.mp hm with rfl | hms
            · rw [S1.stage1_thickening_eq m] at hym
              rcases hym with hr | ht
              · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hr))
              · rcases Set.mem_iUnion.mp ht with ⟨j, hj⟩
                exact Set.disjoint_left.mp hf'_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨j, j.2, hj⟩))
            · exact Set.disjoint_left.mp hf'_d hy
                (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩)))))
        · intro m hm y ⟨hyf, hym⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hf'_d hyf
            (Or.inl (Or.inl (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨m, hm, hym⟩, hge⟩)))
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, _, hf₂_s⟩ := hInd L_fin (Finset.Subset.refl _)
  refine ⟨f₂, hf₂_c, hf₂_b, ?_, hf₂_s⟩
  rw [Set.disjoint_left]; rintro y hy ((hb | hT) | hloc)
  · exact Set.disjoint_left.mp hf₂_d hy (Or.inl (Or.inl hb))
  · rcases Set.mem_iUnion.mp hT with ⟨l, hl⟩
    have hlL : l ∈ L_fin := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (2 / 5)).mem_toFinset.mpr
      ⟨y, Or.inl hl, (by rcases hy with ⟨p, hp, rfl⟩; exact (hf₂_s p hp).le)⟩
    exact Set.disjoint_left.mp hf₂_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hlL, hl⟩))
  · exact Set.disjoint_left.mp hf₂_d hy (Or.inl (Or.inr hloc))

/-- **Exact `K_par = ∅` Full Step-C Driver (`sub24_stepC_clear_all_empty_exact`)**:
Outputs literal `S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B ∅` from
`Sub24ParTorStepEmptyExact`! -/
theorem sub24_stepC_clear_all_empty_exact
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (hParTor : Sub24ParTorStepEmptyExact η_fill Qv hLift S1 sph) :
    Nonempty (S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B ∅) := by
  have hEach : ∀ i : B.Idx, ∃ f : Euc 2 → M,
      ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D) (s24cStage1Obs Qv hLift S1 ∅) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := fun i => by
    have hth_sub : Metric.thickening (B.ρ_c i) parabLensBdry4D ⊆
        Metric.thickening (B.ρ_hi i) parabLensBdry4D :=
      Metric.thickening_mono (B.hρc_lt_hi i).le _
    have hρc1 : B.ρ_c i < 1 / 4 := (B.hρc_lt_hi i).trans (B.hρhi_lt i)
    have hR : 0 < extra05_r1SlabClearRadius η_fill
        (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) :=
      (extra05_r1SlabClearRadius η_fill).pos _
    obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, hf₁_s⟩ :=
      sub24_d3_pass1_clear_localFill_empty Qv hLift hFull hCresc_sub S1 hClearV3
        (B.hρc0 i) hρc1 ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
        (fun z hz => B.hΦ_bij i z (hth_sub hz))
        ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
        (fun y hy => B.hCol_shell i y (Set.image_mono hth_sub hy))
        (B.hf_raw_cont i) (B.hf_raw_bdry i)
        ((B.hf_raw_disj_bodyNeckSlab i).mono_right
          (s24cBaseObs_subset_bodyAndNeckSlab Qv hLift (Set.empty_subset _)))
        (B.hf_raw_shell i)
    obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩ :=
      sub24_d3_pass2_clear_stage1_empty_exact Qv hLift hFull outCaps probe
        hCar_sub hProbe_sub hCresc_sub S1 hClearV3 sph hParTor
        (B.hρc0 i) hρc1 ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
        (fun z hz => B.hΦ_bij i z (hth_sub hz))
        ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
        (fun y hy => (B.hCol_shell i y (Set.image_mono hth_sub hy)).trans (by linarith))
        hf₁_c hf₁_b hf₁_d hf₁_s
    exact ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩
  choose f_core hf_c hf_b hf_d hf_s using hEach
  exact ⟨{ f_core := f_core, hf_cont := hf_c, hf_bdry := hf_b, hf_disj := hf_d, hf_shell := hf_s }⟩

/-- **Exact End-to-End `Sub2.4` (`NoPar`) Closure from `Sub24ParTorStepEmptyExact` Alone**:
Plugs directly into `S24C_06B2.s24c_stepC_hParTor_step_empty` with ZERO adapter boilerplate! -/
theorem sub24_v3_closedLoc_noPar_of_parTorStepEmptyExact
    (hParTor :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv)
        (_hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
        (outCaps : Sub24OutwardCaps Qv hLift)
        (probe : Sub24ForeignBaseProbe Qv hLift)
        {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
        (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
        (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
        (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
        (_hClearV3 : V0Stage1ClearV3_ClosedLoc ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
            extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv) S1)
        (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅),
        Sub24ParTorStepEmptyExact η_fill Qv hLift S1 sph) :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe
  refine ⟨s24cAngZoneUnion Qv,
    s24cAngZoneUnion_isClosed Qv hFull.cornerChart_lf,
    fun k => s24cAngZoneUnion_disj_whitney Qv hLift k,
    fun k => s24cAngZoneUnion_disj_collar Qv hLift k, ?_⟩
  intro ε hε hεA S1 hClearV3 F pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  have hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hProbe_sub : probe.Z_probe ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hCresc_sub : extra05E_crescentUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_right.trans Set.subset_union_left
  have hAng_sub : s24cAngZoneUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_right
  have hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1 :=
    extra05E_stage1Clear_mono_Z hCar_sub hClearV3.1.1
  have hS1_f3s2 : F3S2Stage1ClearHyp outCaps.toF3S2.clean ε S1 := {
    par_bounds := hClear_car.1
    tor_exact_clear := hClear_car.2.1
    kind_clear := hClear_car.2.2.1
    extra_clear := hClear_car.2.2.2.1
    retained_disj_outCaps := hClear_car.2.2.2.2.1
    retained_disj_origCaps := hClear_car.2.2.2.2.2
  }
  have hS1_probe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe :=
    fun l => (hClearV3.1.1.2.2.2.2.1 l).mono_right hProbe_sub
  have hS1_ang : SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1 (s24cAngZoneUnion Qv) :=
    (extra05E_stage1Clear_mono_Z hAng_sub hClearV3.1.1).2.2.2.1
  -- Engine 1 (`S24C_01B`): global Round-1 contraction spheres `sph m`:
  obtain ⟨sph⟩ := s24c_exists_round1Spheres_all Qv hLift hFull outCaps probe S1
    hS1_f3s2 hS1_probe hS1_ang (fun _ => ∅)
    (fun _ => isClosed_empty) (fun _ => disjoint_empty _)
    (fun _ => disjoint_empty _) (fun _ => disjoint_empty _)
  -- Engine 2 (`Sub24_03A2`): Stage-0 clean parallel caps `C0`:
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull outCaps hε hεA S1
    hClear_car pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  -- Engine 3 (`S24C_03B2`): Round-1 Step-B raw collars & fills `B`:
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull outCaps S1 hClear_car C0
  -- Engine 4 (exact `K_par = ∅` Step C):
  obtain ⟨SC⟩ := sub24_stepC_clear_all_empty_exact Qv hLift hFull outCaps probe
    hCar_sub hProbe_sub hCresc_sub S1 hClearV3 C0 B sph
    (hParTor η_fill Qv hLift hFull outCaps probe hε hεA S1 hClearV3 sph)
  -- Engine 5 (`S24C_04B2`): Step D `FinWhitney` sweep at `K_par = ∅`:
  obtain ⟨SD⟩ := s24c_stepD_finWhitney_sweep Qv hLift hFull outCaps S1 C0 B isClosed_empty SC
  -- Engines 6–8 (`Sub24_05A` + `Sub24_05D1B` + `Sub24_05D2`): Steps E.1 + E.2 + F at `K_par = ∅`:
  exact sub24_stepE1_to_separatedCapsNoPar_param Qv hLift hFull outCaps S1
    hClear_car hZsl_cl hZsl_disj C0 B isClosed_empty (Set.empty_subset _) SD

end ExactEmptyStepCDriver

#print axioms sub24_stepC_clear_all_empty_exact
#print axioms sub24_v3_closedLoc_noPar_of_parTorStepEmptyExact

end Poincare4DModern.Core
