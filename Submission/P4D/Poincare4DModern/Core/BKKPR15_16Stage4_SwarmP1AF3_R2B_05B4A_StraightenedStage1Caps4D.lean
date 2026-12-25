import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3B_ParTorusWallPush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_04A1_LocalFillAndChartHitCap4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06A_Stage1UncondCapsAndTrimTorus4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module R2B_05B4A: Obstruction-14-Free Straightened Stage-1 Meridian Caps
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_05B4A_StraightenedStage1Caps4D`)

Combines compiled `S2B_03B.S2BOwnBaseProbe.exists_straightened_baseChart`,
`S24C_04A1.s24c_chart_hit_meridian_cap_trim`, `S32C_06A0.s32c_seam_radial_strip_avoids_torus`,
`R2B_05B3A.r2b_stage1_torus_normal_shell_avoids_self`, and `R2B_05B3A.r2bOrthoPathA/B` to provide
Obstruction-14-free Stage-1 base and torus meridian caps for `S' : V0SecondSphereFamilyGen`
avoiding ANY closed obstacle `K_ext` — **including ALL of `v0Stage4Obs_noCapBdy Qv` (even own-label
`swarmRound2ModelExactNeckAndSlab Qv l`!) and `v6StepDKbB Qv`**!

Exports:
1. `r2b_stage1_str_baseChart`: straightened base chart `F_str := F ∘ Φ.toEquiv` preserving
   `euc4SndCLM`, `S1.B.swarmRetainedBase S1.ρ l`, fixing outside `ball (x₀ l) (3 * δ₀ l) × ball 0 (7/4)`,
   and isolating `exactNeckAndSlab Qv l` onto the exact vertical fiber `{u = x₀ l}`.
2. `r2b_stage1_str_base_avoid_obs`: on `{u ∈ A_ret | ‖u‖ < 1 ∧ u ≠ x₀ l} × ClosedD2`, `F_str(u, v)`
   misses `v0Stage4Obs_noCapBdy Qv ∪ v0AllCapBdy Qv`.
3. `r2b_stage1_str_base_cap_uncond` & `r2b_stage1_str_base_cap_at_radius`: meridian cap around
   `F_str(u₀, (1 + ε) • ·)` for ANY `u₀ ∈ A_open \ {x₀ l}`.
4. `r2b_stage1_str_torus_cap_path_uncond` & `r2b_stage1_str_torus_cap_path_at_radius`: meridian cap
   around `(S1.t l).torusMap j (torusThickMap (γ 0).1 (γ 0).2 ((1 + ε) • ·))` along ANY clean path `γ`
   in `torusPunctured2D` ending on `torusPuncturedBdry`.
5. `r2b_stage1_str_ortho_cap_nobB_A` & `r2b_stage1_str_ortho_cap_nobB_B`: Obstruction-14-free,
   `v6StepDKbB Qv`-free Stage-1 meridian caps at `(r2bNegOrthoS1, torusBaseE0)` (`GA`) and
   `(torusBaseE0, s32cOrthoS1)` (`GB`) avoiding all Stage-1 thickenings AND all Stage-2 bodies!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace unitInterval Classical

section StraightenedStage1Caps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compactness of `A_ret := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j, δ_j ≤ ‖u - u_j‖}`. -/
lemma r2b_stage1_Aret_isCompact
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    IsCompact {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} := by
  have hcl : IsClosed {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} := by
    have hEq : {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} =
        {u : Euc 2 | ‖u‖ ≤ 1} ∩ ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} := by
      ext u; simp
    rw [hEq]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  exact (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl fun _ h => mem_closedBall_zero_iff.mpr h.1

/-- `handleToEuc4` image of retained `StandardHandle` equals `euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2)`. -/
lemma r2b_stage1_Kret_eq
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ×ˢ
        Metric.closedBall (0 : Euc 2) 1) =
      handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
  ext z; constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hret⟩, hv⟩, rfl⟩
    exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hret, rfl⟩
  · rintro ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hret, rfl⟩
    exact ⟨(u, v), ⟨⟨mem_closedBall_zero_iff.mp hu, hret⟩, hv⟩, rfl⟩

/-- **Straightened Retained-Base Chart (`r2b_stage1_str_baseChart`)**:
Packages `S2B_03B.S2BOwnBaseProbe.exists_straightened_baseChart` with domain/smoothness/injectivity
and exact setwise preservation of `A_ret ×ˢ ClosedD2` and `S1.B.swarmRetainedBase S1.ρ l`. -/
theorem r2b_stage1_str_baseChart
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (l : Qv.Q.S.κ) :
    let A_ret : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
    ∃ (Φ : SmoothEucDiffeo 4) (ε_max : ℝ),
      0 < ε_max ∧ ε_max ≤ 1 / 4 ∧
      (∀ z : Euc4, euc4SndCLM (Φ.toEquiv z) = euc4SndCLM z) ∧
      (∀ u v : Euc 2, ¬ (u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) ∧ ‖v‖ < 7 / 4) →
        Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) ∧
      (∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 + 2 * ε_max →
        ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔ u = (ownProbe.x₀ l).1)) ∧
      (∀ u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l),
        ‖u‖ < 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + ownProbe.δ₀ l < ‖u - (S1.C l).u j‖) ∧
      (∀ u v : Euc 2, ‖v‖ ≤ 1 → (u ∈ A_ret ↔ euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈ A_ret)) ∧
      (∀ u v : Euc 2, ‖v‖ ≤ 1 → (‖u‖ < 1 ↔ ‖euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v)))‖ < 1)) ∧
      (∀ u v : Euc 2, ‖v‖ ≤ 1 →
        ((∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) ↔
         (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v))) - (S1.C l).u j‖))) ∧
      (Φ.toEquiv '' (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) =
        euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) ∧
      IsOpen (Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l)) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv) (Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l)) ∧
      (∀ z ∈ Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l),
        Function.Bijective (fderiv ℝ (chartAt Euc4
          ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv z)) ∘ ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv)) z)) ∧
      euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆
        Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l) ∧
      Set.InjOn ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv)
        (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) ∧
      ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv) ''
          (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) =
        S1.B.swarmRetainedBase S1.ρ l := by
  intro A_ret
  obtain ⟨Φ, ε_max, hε0, hεle, hΦ_snd, hΦ_out, hΦ_iff⟩ :=
    ownProbe.exists_straightened_baseChart S1 hS1_own l
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  have hKeq := r2b_stage1_Kret_eq Qv hLift S1 l
  have hBall_in : ∀ u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l),
      ‖u‖ < 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + ownProbe.δ₀ l < ‖u - (S1.C l).u j‖ := by
    intro u hu
    have hdu : ‖u - (ownProbe.x₀ l).1‖ < 3 * ownProbe.δ₀ l := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu
    refine ⟨?_, fun j => ?_⟩
    · have h1 := norm_add_le (u - (ownProbe.x₀ l).1) (ownProbe.x₀ l).1
      rw [sub_add_cancel] at h1
      linarith [ownProbe.hx₀_band l, (S1.B.a_room l).1, (S1.B.a_room l).2, ownProbe.hδ₀_pos l]
    · have hle_rm : (S1.δ l).1 j ≤ (S1.C l).radiusMax j := ((S1.δ l).2 j).2
      have htri := norm_sub_norm_le ((ownProbe.x₀ l).1 - (S1.C l).u j) ((ownProbe.x₀ l).1 - u)
      rw [show ((ownProbe.x₀ l).1 - (S1.C l).u j) - ((ownProbe.x₀ l).1 - u) = u - (S1.C l).u j by abel,
          norm_sub_rev (ownProbe.x₀ l).1 u] at htri
      linarith [ownProbe.hx₀_punc l j]
  have hdecomp : ∀ z : Euc4, z = euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) := fun z => by
    ext i; fin_cases i <;> rfl
  have hBall_pres : ∀ z : Euc4,
      euc4FstCLM (Φ.toEquiv z) ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) ↔
        euc4FstCLM z ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) := fun z => by
    constructor
    · intro h'
      by_contra hnot
      have hfix : Φ.toEquiv z = z := by rw [hdecomp z]; exact hΦ_out _ _ fun h => hnot h.1
      rw [hfix] at h'; exact hnot h'
    · intro h
      by_contra hnot'
      have hfix : Φ.toEquiv (Φ.toEquiv z) = Φ.toEquiv z := by
        rw [hdecomp (Φ.toEquiv z)]; exact hΦ_out _ _ fun hm => hnot' hm.1
      exact hnot' (congrArg euc4FstCLM (Φ.toEquiv.injective hfix) ▸ h)
  have hf_fst : ∀ u v : Euc 2, euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := fun u v => by
    ext i; fin_cases i <;> rfl
  have hf_snd : ∀ u v : Euc 2, euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := fun u v => by
    ext i; fin_cases i <;> rfl
  have hpres_A : ∀ u v : Euc 2, ‖v‖ ≤ 1 →
      (u ∈ A_ret ↔ euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈ A_ret) := fun u v _ => by
    by_cases hb : u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l)
    · have hb' : euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) :=
        (hBall_pres _).mpr (by rwa [hf_fst])
      have h1 := hBall_in u hb; have h2 := hBall_in _ hb'
      exact iff_of_true ⟨h1.1.le, fun j => by linarith [h1.2 j, ownProbe.hδ₀_pos l]⟩
        ⟨h2.1.le, fun j => by linarith [h2.2 j, ownProbe.hδ₀_pos l]⟩
    · rw [hΦ_out u v (fun h => hb h.1), hf_fst]
  have hpres_lt1 : ∀ u v : Euc 2, ‖v‖ ≤ 1 →
      (‖u‖ < 1 ↔ ‖euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v)))‖ < 1) := fun u v _ => by
    by_cases hb : u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l)
    · exact iff_of_true (hBall_in u hb).1
        (hBall_in _ ((hBall_pres _).mpr (by rwa [hf_fst]))).1
    · rw [hΦ_out u v (fun h => hb h.1), hf_fst]
  have hpres_ret : ∀ u v : Euc 2, ‖v‖ ≤ 1 →
      ((∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) ↔
       (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v))) - (S1.C l).u j‖)) :=
    fun u v _ => by
      by_cases hb : u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l)
      · exact iff_of_true (fun j => by linarith [(hBall_in u hb).2 j, ownProbe.hδ₀_pos l])
          (fun j => by linarith [(hBall_in _ ((hBall_pres _).mpr (by rwa [hf_fst]))).2 j, ownProbe.hδ₀_pos l])
      · rw [hΦ_out u v (fun h => hb h.1), hf_fst]
  have hKret_eq_img : Φ.toEquiv '' (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) =
      euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) := by
    ext w; constructor
    · rintro ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      have hv1 := mem_closedBall_zero_iff.mp hv
      exact ⟨(euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v))), euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v)))),
        ⟨(hpres_A u v hv1).mp hu, by rw [hΦ_snd, hf_snd]; exact hv⟩, (hdecomp _).symm⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      let z := Φ.toEquiv.symm (euc2ProdToEuc4 (u, v))
      have hz_eq : Φ.toEquiv z = euc2ProdToEuc4 (u, v) := Φ.toEquiv.apply_symm_apply _
      have hzv : euc4SndCLM z = v := by rw [← hΦ_snd z, hz_eq, hf_snd]
      have hzv1 : ‖euc4SndCLM z‖ ≤ 1 := by rw [hzv]; exact mem_closedBall_zero_iff.mp hv
      have hzu : euc4FstCLM z ∈ A_ret := (hpres_A _ _ hzv1).mpr (by rw [← hdecomp z, hz_eq, hf_fst]; exact hu)
      exact ⟨z, ⟨(euc4FstCLM z, euc4SndCLM z), ⟨hzu, mem_closedBall_zero_iff.mpr hzv1⟩, (hdecomp z).symm⟩, hz_eq⟩
  have hUF_open : IsOpen (Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l)) :=
    hOK.1.preimage Φ.contDiff_toFun.continuous
  have hFstr_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv) (Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l)) :=
    hOK.2.1.comp Φ.contDiff_toFun.contMDiff.contMDiffOn (fun _ hz => hz)
  have hFstr_bij : ∀ z ∈ Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l),
      Function.Bijective (fderiv ℝ (chartAt Euc4
        ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv z)) ∘ ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv)) z) := by
    intro z hz
    have hF_at : DifferentiableAt ℝ (chartAt Euc4 ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv z)) ∘
        (S1.B.base l).F (S1.ρ l)) (Φ.toEquiv z) := by
      let e := chartAt Euc4 ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv z))
      have he_mem : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
        IsManifold.chart_mem_maximalAtlas _
      exact (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_of_mem_maximalAtlas he_mem |>.contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source _ _))).comp (Φ.toEquiv z)
          (hOK.2.1.contMDiffAt (hOK.1.mem_nhds hz)))).differentiableAt (by simp)
    have hΦ_at : DifferentiableAt ℝ Φ.toEquiv z := Φ.contDiff_toFun.differentiable (by simp) z
    have hΦ_bij : Function.Bijective (fderiv ℝ Φ.toEquiv z) := by
      have h1 := fderiv_comp z (Φ.contDiff_invFun.differentiable (by simp) (Φ.toEquiv z)) hΦ_at
      have h2 := fderiv_comp (Φ.toEquiv z)
        (Φ.contDiff_toFun.differentiable (by simp) (Φ.toEquiv.symm (Φ.toEquiv z)))
        (Φ.contDiff_invFun.differentiable (by simp) (Φ.toEquiv z))
      rw [show (Φ.toEquiv.symm ∘ Φ.toEquiv) = id from funext Φ.toEquiv.symm_apply_apply, fderiv_id] at h1
      rw [show (Φ.toEquiv ∘ Φ.toEquiv.symm) = id from funext Φ.toEquiv.apply_symm_apply, fderiv_id] at h2
      refine ⟨fun a b hab => ?_, fun y => ⟨fderiv ℝ Φ.toEquiv.symm (Φ.toEquiv z) y, ?_⟩⟩
      · have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) h1
        have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) h1
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
        rw [ha, hb, hab]
      · simpa [ContinuousLinearMap.comp_apply] using (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) h2).symm
    have hc : fderiv ℝ ((chartAt Euc4 ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv z)) ∘
        (S1.B.base l).F (S1.ρ l)) ∘ Φ.toEquiv) z =
        (fderiv ℝ (chartAt Euc4 ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv z)) ∘
          (S1.B.base l).F (S1.ρ l)) (Φ.toEquiv z)).comp (fderiv ℝ Φ.toEquiv z) :=
      fderiv_comp z hF_at hΦ_at
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv z)) ∘
      (S1.B.base l).F (S1.ρ l)) ∘ Φ.toEquiv) z)
    rw [hc]
    exact (hOK.2.2.1 (Φ.toEquiv z) hz).comp hΦ_bij
  have hKret_sub_UF : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆
      Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l) := fun z hz => by
    have : Φ.toEquiv z ∈ euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) :=
      hKret_eq_img ▸ ⟨z, hz, rfl⟩
    rw [hKeq] at this; exact hOK.2.2.2.1 this
  have hKret_inj : Set.InjOn ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv)
      (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hw₁ : Φ.toEquiv z₁ ∈ handleToEuc4 '' {p : StandardHandle |
        ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
      rw [← hKeq, ← hKret_eq_img]; exact ⟨z₁, hz₁, rfl⟩
    have hw₂ : Φ.toEquiv z₂ ∈ handleToEuc4 '' {p : StandardHandle |
        ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
      rw [← hKeq, ← hKret_eq_img]; exact ⟨z₂, hz₂, rfl⟩
    exact Φ.toEquiv.injective (hOK.2.2.2.2.1 hw₁ hw₂ hEq)
  have hImg_eq : ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv) ''
      (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) =
      S1.B.swarmRetainedBase S1.ρ l := by
    rw [Set.image_comp, hKret_eq_img, hKeq]; rfl
  exact ⟨Φ, ε_max, hε0, hεle, hΦ_snd, hΦ_out, hΦ_iff, hBall_in, hpres_A, hpres_lt1, hpres_ret,
    hKret_eq_img, hUF_open, hFstr_cd, hFstr_bij, hKret_sub_UF, hKret_inj, hImg_eq⟩

/-- **Base-Open Avoidance of `v0Stage4Obs_noCapBdy Qv` (minus own neck) and `v0AllCapBdy Qv`**:
For any `l`, any `u ∈ A_ret` with `‖u‖ < 1`, and any `v : ClosedD2`, `F (u, v)` avoids
`stage3WhitneyObstacle`, ALL `outerCollarClosedHalf`, ALL foreign `exactNeckAndSlab Qv m` (`m ≠ l`),
AND ALL `v0AllCapBdy Qv`! -/
lemma r2b_stage1_base_lt1_avoid_obs_noOwnNeck
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) {u : Euc 2} (hu1 : ‖u‖ < 1)
    (hret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖) (v : ClosedD2) :
    let y := (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1))
    y ∉ stage3WhitneyObstacle P Qv.Q.S.F' ∧
    (∀ m : Qv.Q.S.κ, y ∉ (Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∧
    (∀ m : Qv.Q.S.κ, m ≠ l → y ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∧
    y ∉ v0AllCapBdy Qv := by
  let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v)
  have hy_ret : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ S1.B.swarmRetainedBase S1.ρ l :=
    ⟨handleToEuc4 p, ⟨p, hret, rfl⟩, rfl⟩
  refine ⟨Set.disjoint_left.mp (S1.B.swarmRetainedBase_clear S1.ρ l) hy_ret, fun m => ?_,
    fun m hml => Set.disjoint_left.mp (W.hRetBase_clear_foreignNeckSlab m l hml) hy_ret, fun hmem => ?_⟩
  · by_cases hml : m = l
    · rw [hml]
      exact ((S1.B.base l).collarOK (S1.ρ l).1 (S1.ρ l).2.1 (S1.ρ l).2.2).1 p hu1
    · intro hm
      exact Set.disjoint_left.mp (S1.B.swarmRetainedBase_foreign S1.ρ l m (Ne.symm hml)) hy_ret
        (Set.image_subset_range _ _ hm)
  · rcases Set.mem_iUnion.mp hmem with ⟨m, hm⟩
    exact Set.disjoint_left.mp (W.hRetBase_clear_capBdy m l) hy_ret hm

set_option maxHeartbeats 1200000 in
/-- **Obstruction-14-Free Straightened Stage-1 Base Meridian Cap (`r2b_stage1_str_base_cap_uncond`)**:
Given `Φ` from `r2b_stage1_str_baseChart`, constructs for ALL small `0 < ε ≤ ε₀` a continuous
meridian cap `D_mer : C(ClosedD2, M)` around `F_str (u₀, (1 + ε) • ·)` for ANY `u₀ ∈ A_open \ {x₀ l}`,
avoiding `K_ext ∪ (S1.T l).stage.toThickened.thickening` inside `U_shell` — where `K_ext` may
contain ALL of `v0Stage4Obs_noCapBdy Qv` (including own `exactNeckAndSlab Qv l`!) and `v6StepDKbB Qv`! -/
theorem r2b_stage1_str_base_cap_uncond
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ)
    (Φ : SmoothEucDiffeo 4) (ε_max : ℝ) (hεmax0 : 0 < ε_max)
    (hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ.toEquiv z) = euc4SndCLM z)
    (hΦ_out : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) ∧ ‖v‖ < 7 / 4) →
      Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v))
    (hΦ_iff : ∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 + 2 * ε_max →
      ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔ u = (ownProbe.x₀ l).1))
    (hBall_in : ∀ u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l),
      ‖u‖ < 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + ownProbe.δ₀ l < ‖u - (S1.C l).u j‖)
    (hpres_A : ∀ u v : Euc 2, ‖v‖ ≤ 1 →
      ((‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖) ↔
       (‖euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v)))‖ ≤ 1 ∧
        ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v))) - (S1.C l).u j‖)))
    (hpres_lt1 : ∀ u v : Euc 2, ‖v‖ ≤ 1 → (‖u‖ < 1 ↔ ‖euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v)))‖ < 1))
    (hpres_ret : ∀ u v : Euc 2, ‖v‖ ≤ 1 →
      ((∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) ↔
       (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v))) - (S1.C l).u j‖)))
    (hUF_open : IsOpen (Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l)))
    (hFstr_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv) (Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l)))
    (hFstr_bij : ∀ z ∈ Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l),
      Function.Bijective (fderiv ℝ (chartAt Euc4
        ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv z)) ∘ ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv)) z))
    (hKret_sub : euc2ProdToEuc4 ''
      ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ×ˢ
        Metric.closedBall (0 : Euc 2) 1) ⊆ Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l))
    (hKret_inj : Set.InjOn ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv)
      (euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ×ˢ
        Metric.closedBall (0 : Euc 2) 1)))
    (hImg_eq : ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv) ''
      (euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ×ˢ
        Metric.closedBall (0 : Euc 2) 1)) = S1.B.swarmRetainedBase S1.ρ l)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hBase_avoid : ∀ u : Euc 2, ‖u‖ < 1 → u ≠ (ownProbe.x₀ l).1 →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) → ∀ v : ClosedD2,
      ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv) (euc2ProdToEuc4 (u, v.1)) ∉ K_ext)
    (hBase_shell : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) → ∀ v : ClosedD2,
      ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv) (euc2ProdToEuc4 (u, v.1)) ∈ U_shell)
    {u₀ : Euc 2} (hu₀_lt1 : ‖u₀‖ < 1) (hu₀_ne : u₀ ≠ (ownProbe.x₀ l).1)
    (hu₀_ret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u₀ - (S1.C l).u j‖) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_mer : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) =
            ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv) (euc2ProdToEuc4 (u₀, (1 + ε) • z.1))) ∧
          Disjoint (Set.range D_mer) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_mer ⊆ U_shell := by
  let _ := hΦ_out
  let F := (S1.B.base l).F (S1.ρ l)
  let F_str : Euc4 → M := F ∘ Φ.toEquiv
  let UF_str : Set Euc4 := Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l)
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
  have hAret_cpt : IsCompact A_ret := r2b_stage1_Aret_isCompact Qv hLift S1 l
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  let K_tor : Set M := ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D
  have hKtor_cl : IsClosed K_tor :=
    isClosed_iUnion_of_finite fun j =>
      (v0_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  have hKtot_cl : IsClosed (K_ext ∪ K_tor) := hK_cl.union hKtor_cl
  have hdecomp : ∀ z : Euc4, z = euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) := fun z => by
    ext i; fin_cases i <;> rfl
  have hf_snd : ∀ u v : Euc 2, euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := fun u v => by
    ext i; fin_cases i <;> rfl
  have hBase_ntor : ∀ u : Euc 2, ‖u‖ < 1 → (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) →
      ∀ v : ClosedD2, F_str (euc2ProdToEuc4 (u, v.1)) ∉ K_tor := fun u hu hret v hmem => by
    have hv1 := mem_closedBall_zero_iff.mp v.2
    let u' := euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v.1)))
    have hΦ_eq : Φ.toEquiv (euc2ProdToEuc4 (u, v.1)) = euc2ProdToEuc4 (u', v.1) := by
      have h := hdecomp (Φ.toEquiv (euc2ProdToEuc4 (u, v.1)))
      rwa [hΦ_snd, hf_snd] at h
    rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
    change F (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))) ∈ _ at hj
    rw [hΦ_eq] at hj
    exact s32c_baseOpen_disj_torus Qv hLift S1 l ((hpres_lt1 u v.1 hv1).mp hu)
      ((hpres_ret u v.1 hv1).mp hret) v j hj
  -- Zero-section diffeomorphism `φ₀, φ₀i : Euc 2 → Euc 2`:
  let φ₀ : Euc 2 → Euc 2 := fun u => euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, 0)))
  let φ₀i : Euc 2 → Euc 2 := fun u => euc4FstCLM (Φ.toEquiv.symm (euc2ProdToEuc4 (u, 0)))
  have hΦ_z0 : ∀ u : Euc 2, Φ.toEquiv (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (φ₀ u, 0) := fun u => by
    have h := hdecomp (Φ.toEquiv (euc2ProdToEuc4 (u, 0))); rwa [hΦ_snd, hf_snd] at h
  have hΦi_z0 : ∀ u : Euc 2, Φ.toEquiv.symm (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (φ₀i u, 0) := fun u => by
    have hs : euc4SndCLM (Φ.toEquiv.symm (euc2ProdToEuc4 (u, 0))) = 0 := by
      rw [← hΦ_snd, Φ.toEquiv.apply_symm_apply, hf_snd]
    have h := hdecomp (Φ.toEquiv.symm (euc2ProdToEuc4 (u, 0))); rwa [hs] at h
  have hφ₀_left : ∀ u : Euc 2, φ₀i (φ₀ u) = u := fun u => by
    dsimp only [φ₀i]; rw [← hΦ_z0 u, Φ.toEquiv.symm_apply_apply]; ext i; fin_cases i <;> rfl
  have hφ₀_right : ∀ u : Euc 2, φ₀ (φ₀i u) = u := fun u => by
    dsimp only [φ₀]; rw [← hΦi_z0 u, Φ.toEquiv.apply_symm_apply]; ext i; fin_cases i <;> rfl
  let x_hit_str : Euc 2 := φ₀i (S'.x_hit l).1
  have hx_lt1 : ‖x_hit_str‖ < 1 := (hpres_lt1 x_hit_str 0 (by simp)).mpr (by
    change ‖φ₀ x_hit_str‖ < 1; rw [hφ₀_right]; exact mem_ball_zero_iff.mp (S'.hx_open l))
  have hx_ret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖x_hit_str - (S1.C l).u j‖ :=
    (hpres_ret x_hit_str 0 (by simp)).mpr (by
      intro j; change (S1.δ l).1 j < ‖φ₀ x_hit_str - (S1.C l).u j‖
      rw [hφ₀_right]; exact S'.hx_retained l j)
  have hHit_str_eq : F_str (euc2ProdToEuc4 (x_hit_str, 0)) = (S'.sphere l).core (S'.u_hit l) := by
    change F (Φ.toEquiv (euc2ProdToEuc4 (x_hit_str, 0))) = _
    rw [hΦ_z0, hφ₀_right, S'.hHit_eq l]
    exact s32c_baseF_zero_eq_whitney_core Qv hLift S1 l (S'.x_hit l)
  have hx_ne : x_hit_str ≠ (ownProbe.x₀ l).1 := by
    intro heq
    have hns : F_str (euc2ProdToEuc4 (x_hit_str, 0)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l :=
      (hΦ_iff x_hit_str 0 hx_lt1.le (by simp; linarith)).mpr heq
    rw [hHit_str_eq] at hns
    exact Set.disjoint_left.mp (S'.hDisj_neckSlab l l) ⟨S'.u_hit l, rfl⟩ hns
  -- Build trimmed compact `A_in ⊆ A_ret` separating `x_hit_str` from `∂A_ret ∪ {x₀ l}` and missed by `S'.sphere l`:
  let B_bad : Set (Euc 2) :=
    {u ∈ A_ret | ‖u‖ = 1 ∨ u = (ownProbe.x₀ l).1 ∨ ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j}
  have hBbad_cl : IsClosed B_bad := by
    refine IsClosed.inter (s₂ := {u : Euc 2 | ‖u‖ = 1 ∨ u = (ownProbe.x₀ l).1 ∨
        ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j}) hAret_cpt.isClosed
      (IsClosed.union (s₁ := {u : Euc 2 | ‖u‖ = 1}) (isClosed_eq continuous_norm continuous_const)
        (IsClosed.union (s₁ := {u : Euc 2 | u = (ownProbe.x₀ l).1})
          (s₂ := {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j})
          (isClosed_eq continuous_id continuous_const) ?_))
    have : {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} =
        ⋃ j : Fin (S1.C l).g, {u : Euc 2 | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j} := by ext; simp
    change IsClosed {u : Euc 2 | ∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j}
    rw [this]
    exact isClosed_iUnion_of_finite fun j => isClosed_eq (continuous_id.sub continuous_const).norm continuous_const
  have hBbad_cpt : IsCompact B_bad := hAret_cpt.of_isClosed_subset hBbad_cl fun _ h => h.1
  have hBbad_ne : B_bad.Nonempty := ⟨(ownProbe.x₀ l).1, by
    have h0 := hBall_in (ownProbe.x₀ l).1 (Metric.mem_ball_self (by linarith [ownProbe.hδ₀_pos l]))
    exact ⟨⟨h0.1.le, fun j => by linarith [h0.2 j, ownProbe.hδ₀_pos l]⟩, Or.inr (Or.inl rfl)⟩⟩
  have hSph_cl : IsClosed (Set.range (S'.sphere l).core) := by
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    exact (isCompact_range (S'.sphere l).core.continuous).isClosed
  have hKbad_sub : euc2ProdToEuc4 '' (B_bad ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆
      UF_str ∩ F_str ⁻¹' (Set.range (S'.sphere l).core)ᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨huA, hbad⟩, hv⟩, rfl⟩
    refine ⟨hKret_sub ⟨(u, v), ⟨huA, hv⟩, rfl⟩, fun hS => ?_⟩
    have hv1 := mem_closedBall_zero_iff.mp hv
    rcases hbad with h1 | rfl | ⟨j, hj⟩
    · have h1' : ‖euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v)))‖ = 1 := by
        have hle := ((hpres_A u v hv1).mp huA).1
        by_contra hne
        exact (lt_irrefl 1) (h1 ▸ (hpres_lt1 u v hv1).mpr (lt_of_le_of_ne hle hne))
      have hΦ_eq : Φ.toEquiv (euc2ProdToEuc4 (u, v)) =
          euc2ProdToEuc4 (euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v))), v) := by
        have h := hdecomp (Φ.toEquiv (euc2ProdToEuc4 (u, v))); rwa [hΦ_snd, hf_snd] at h
      let q : attachingRegion :=
        ⟨(⟨_, mem_closedBall_zero_iff.mpr h1'.le⟩, ⟨v, hv⟩), mem_sphere_zero_iff_norm.mpr h1'⟩
      have hbw : F_str (euc2ProdToEuc4 (u, v)) = (Qv.Q.S.b_W l).map q := by
        change F (Φ.toEquiv (euc2ProdToEuc4 (u, v))) = _; rw [hΦ_eq]
        exact ((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.2.2.1 q
      have hcol : (Qv.Q.S.b_W l).map q ∈ Set.range (Qv.Q.S.outerCollar l).collarMap := by
        rw [← (Qv.Q.S.whitney l).agrees_boundary q]
        exact Qv.Q.protected_band_subset_collar l ⟨q.1, by
          change (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖; rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num, rfl⟩
      exact Set.disjoint_left.mp (S'.hDisj_collar l l) hS (hbw ▸ hcol)
    · exact Set.disjoint_left.mp (S'.hDisj_neckSlab l l) hS
        ((hΦ_iff _ v huA.1 (by linarith)).mpr rfl)
    · have hnot_in : ¬(∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) := fun h => by
        linarith [h j]
      have hnot_out : ¬(u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l)) := fun hb => by
        linarith [(hBall_in u hb).2 j, ownProbe.hδ₀_pos l]
      have hfix : Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) :=
        hΦ_out u v (fun h => hnot_out h.1)
      have htor : F (euc2ProdToEuc4 (u, v)) ∈ (S1.t l).torusMap j '' modelPuncturedTorus4D := by
        let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr huA.1⟩, ⟨v, hv⟩)
        have hmem : F (handleToEuc4 p) ∈ F '' (handleToEuc4 '' {q : StandardHandle |
            ‖(q.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) := ⟨handleToEuc4 p, ⟨p, hj, rfl⟩, rfl⟩
        rw [← (S1.t l).hbase_inter_torus j] at hmem; exact hmem.2
      exact Set.disjoint_left.mp (S'.hDisj_tor l l j) hS (by
        change F (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈ _; rw [hfix]; exact htor)
  obtain ⟨r_b, hrb0, hrb_sub⟩ :=
    ((hBbad_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (hFstr_cd.continuousOn.isOpen_inter_preimage hUF_open hSph_cl.isOpen_compl) hKbad_sub
  have hx_not_bad : x_hit_str ∉ B_bad := by
    rintro ⟨_, h1 | heq | ⟨j, hj⟩⟩
    · linarith
    · exact hx_ne heq
    · linarith [hx_ret j]
  have hdx_pos : 0 < Metric.infDist x_hit_str B_bad :=
    (hBbad_cl.notMem_iff_infDist_pos hBbad_ne).mp hx_not_bad
  let η_in : ℝ := min (r_b / 2) (Metric.infDist x_hit_str B_bad / 2)
  have hηin0 : 0 < η_in := lt_min (half_pos hrb0) (half_pos hdx_pos)
  let A_in : Set (Euc 2) := {u ∈ A_ret | η_in ≤ Metric.infDist u B_bad}
  have hAin_cpt : IsCompact A_in :=
    hAret_cpt.of_isClosed_subset
      (hAret_cpt.isClosed.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt B_bad))) fun _ h => h.1
  have hAin_open : ∀ u ∈ A_in, ‖u‖ < 1 ∧ u ≠ (ownProbe.x₀ l).1 ∧
      ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖ := fun u ⟨huA, hdi⟩ => by
    have hnb : u ∉ B_bad := fun hb => by rw [Metric.infDist_zero_of_mem hb] at hdi; linarith
    refine ⟨lt_of_le_of_ne huA.1 fun h => hnb ⟨huA, Or.inl h⟩,
      fun h => hnb ⟨huA, Or.inr (Or.inl h)⟩,
      fun j => lt_of_le_of_ne (huA.2 j) fun h => hnb ⟨huA, Or.inr (Or.inr ⟨j, h.symm⟩)⟩⟩
  have hx_int_Ain : x_hit_str ∈ interior A_in := by
    let U_x : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ < 1 ∧ (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) ∧
        η_in < Metric.infDist u B_bad}
    have hUx_open : IsOpen U_x := by
      have h1 : IsOpen {u : Euc 2 | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖} := by
        have : {u : Euc 2 | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖} =
            ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j < ‖u - (S1.C l).u j‖} := by ext; simp
        rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      exact (isOpen_lt continuous_norm continuous_const).inter
        (h1.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt B_bad)))
    exact mem_interior.mpr ⟨U_x, fun u ⟨h1, h2, h3⟩ => ⟨⟨h1.le, fun j => (h2 j).le⟩, h3.le⟩,
      hUx_open, ⟨hx_lt1, hx_ret, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩⟩
  have hSph_miss_rim : Disjoint (Set.range (S'.sphere l).core)
      (F_str '' (euc2ProdToEuc4 '' ((A_ret \ A_in) ×ˢ Metric.closedBall (0 : Euc 2) 1))) := by
    rw [Set.disjoint_left]; rintro y hS ⟨_, ⟨⟨u, v⟩, ⟨⟨huA, hnot⟩, hv⟩, rfl⟩, hEq⟩
    have hlt : Metric.infDist u B_bad < η_in := by
      by_contra hge; push Not at hge; exact hnot ⟨huA, hge⟩
    obtain ⟨ub, hub, hdu⟩ := hBbad_cpt.exists_infDist_eq_dist hBbad_ne u
    have hth : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_b
        (euc2ProdToEuc4 '' (B_bad ×ˢ Metric.closedBall (0 : Euc 2) 1)) :=
      Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (ub, v), ⟨(ub, v), ⟨hub, hv⟩, rfl⟩,
        (s24c_euc2Prod_dist_le u v ub v).trans_lt (by
          rw [dist_self, add_zero, ← hdu]; linarith [min_le_left (r_b / 2) (Metric.infDist x_hit_str B_bad / 2)])⟩
    exact (hrb_sub hth).2 (by change F_str (euc2ProdToEuc4 (u, v)) ∈ _; rw [hEq]; exact hS)
  have hHit_tr_str : IsManifoldTransverseAt 4 (fun u : Euc 2 => F_str (euc2ProdToEuc4 (u, 0)))
      (sphereLocalCoreMap4D (S'.sphere l) (S'.u_hit l))
      x_hit_str (sphereLocalCoord4D (S'.u_hit l)) := fun hmeet => by
    have hraw : IsManifoldTransverseAt 4 (discCoreMap4D (Qv.Q.S.whitney l))
        (sphereLocalCoreMap4D (S'.sphere l) (S'.u_hit l))
        (S'.x_hit l).1 (sphereLocalCoord4D (S'.u_hit l)) := by
      refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient ?_).mp (S'.hHit_transv l)
      rw [discCoreMap4D_eq_core _ (S'.x_hit l), ← S'.hHit_eq l]
      change (S'.sphere l).core (S'.u_hit l) =
        (S'.sphere l).extMap (sphereLocalParam4D _ (sphereLocalCoord4D _), 0)
      rw [sphereLocalParam4D_sphereLocalCoord4D]
      exact ((S'.sphere l).extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩).symm
    have hφ₀_cd : ContDiff ℝ ∞ φ₀ :=
      euc4FstCLM.contDiff.comp (Φ.contDiff_toFun.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)))
    have hφ₀i_cd : ContDiff ℝ ∞ φ₀i :=
      euc4FstCLM.contDiff.comp (Φ.contDiff_invFun.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)))
    have hφ₀_surj : Function.Surjective (fderiv ℝ φ₀ x_hit_str) := by
      have hc := fderiv_comp (φ₀ x_hit_str)
        (hφ₀_cd.differentiable (by simp) (φ₀i (φ₀ x_hit_str)))
        (hφ₀i_cd.differentiable (by simp) (φ₀ x_hit_str))
      rw [show φ₀ ∘ φ₀i = id from funext hφ₀_right, fderiv_id, hφ₀_left] at hc
      exact fun y => ⟨fderiv ℝ φ₀i (φ₀ x_hit_str) y, by
        simpa [ContinuousLinearMap.comp_apply] using (congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L y) hc).symm⟩
    have hev : (fun u : Euc 2 => F_str (euc2ProdToEuc4 (u, 0))) =ᶠ[𝓝 x_hit_str]
        discCoreMap4D (Qv.Q.S.whitney l) ∘ φ₀ := by
      filter_upwards [hφ₀_cd.continuous.continuousAt (Metric.isOpen_ball.mem_nhds (by
        rw [hφ₀_right]; exact S'.hx_open l))] with u hu
      change F (Φ.toEquiv (euc2ProdToEuc4 (u, 0))) = discCoreMap4D (Qv.Q.S.whitney l) (φ₀ u)
      rw [hΦ_z0 u, discCoreMap4D_eq_core _ ⟨φ₀ u, Metric.ball_subset_closedBall hu⟩]
      exact s32c_baseF_zero_eq_whitney_core Qv hLift S1 l ⟨φ₀ u, Metric.ball_subset_closedBall hu⟩
    have hraw_eq : discCoreMap4D (Qv.Q.S.whitney l) (S'.x_hit l).1 =
        F_str (euc2ProdToEuc4 (x_hit_str, 0)) := by
      rw [discCoreMap4D_eq_core _ (S'.x_hit l), ← S'.hHit_eq l, hHit_str_eq]
    have hsp := hraw (hraw_eq.trans hmeet)
    let e := chartAt Euc4 (F_str (euc2ProdToEuc4 (x_hit_str, 0)))
    have hW_diff : DifferentiableAt ℝ (e ∘ discCoreMap4D (Qv.Q.S.whitney l)) (S'.x_hit l).1 := by
      have hhe : (e ∘ discCoreMap4D (Qv.Q.S.whitney l)) =ᶠ[𝓝 (S'.x_hit l).1]
          (e ∘ fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (S'.hx_open l)] with u hu
        change e (discCoreMap4D (Qv.Q.S.whitney l) u) = e (F (euc2ProdToEuc4 (u, 0)))
        rw [discCoreMap4D_eq_core _ ⟨u, Metric.ball_subset_closedBall hu⟩,
            ← s32c_baseF_zero_eq_whitney_core Qv hLift S1 l ⟨u, Metric.ball_subset_closedBall hu⟩]; rfl
      have hOK := (S1.B.base l).chartOK (S1.ρ l)
      have he_mem : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
      have hFu : euc2ProdToEuc4 ((S'.x_hit l).1, 0) ∈ (S1.B.base l).UF (S1.ρ l) :=
        hOK.2.2.2.1 ⟨(S'.x_hit l, ⟨0, mem_closedBall_self zero_le_one⟩), fun j => (S'.hx_retained l j).le, rfl⟩
      have hcd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) (S'.x_hit l).1 :=
        ContMDiffAt.comp (S'.x_hit l).1 (g := F) (f := fun u : Euc 2 => euc2ProdToEuc4 (u, 0))
          (hOK.2.1.contMDiffAt (hOK.1.mem_nhds hFu))
          ((euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt)
      have heF : ContDiffAt ℝ ∞ (e ∘ fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) (S'.x_hit l).1 :=
        contMDiffAt_iff_contDiffAt.mp
          ((contMDiffOn_of_mem_maximalAtlas he_mem |>.contMDiffAt
            (e.open_source.mem_nhds (by
              have : F (euc2ProdToEuc4 ((S'.x_hit l).1, 0)) = F_str (euc2ProdToEuc4 (x_hit_str, 0)) := by
                change (S1.B.base l).F (S1.ρ l) (handleToEuc4 (S'.x_hit l, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
                rw [s32c_baseF_zero_eq_whitney_core Qv hLift S1 l (S'.x_hit l), ← S'.hHit_eq l, hHit_str_eq]
              rw [this]; exact mem_chart_source _ _))).comp _ hcd)
      exact (heF.differentiableAt (by simp)).congr_of_eventuallyEq hhe
    have hfd_eq : fderiv ℝ (e ∘ fun u : Euc 2 => F_str (euc2ProdToEuc4 (u, 0))) x_hit_str =
        (fderiv ℝ (e ∘ discCoreMap4D (Qv.Q.S.whitney l)) (S'.x_hit l).1).comp (fderiv ℝ φ₀ x_hit_str) := by
      have hev' : (e ∘ fun u : Euc 2 => F_str (euc2ProdToEuc4 (u, 0))) =ᶠ[𝓝 x_hit_str]
          (e ∘ discCoreMap4D (Qv.Q.S.whitney l)) ∘ φ₀ := hev.fun_comp e
      rw [hev'.fderiv_eq]
      have hfc := fderiv_comp x_hit_str (by rwa [show φ₀ x_hit_str = (S'.x_hit l).1 from hφ₀_right _])
        (hφ₀_cd.differentiable (by simp) x_hit_str)
      rwa [show φ₀ x_hit_str = (S'.x_hit l).1 from hφ₀_right _] at hfc
    have hrng : LinearMap.range (fderiv ℝ (e ∘ fun u : Euc 2 => F_str (euc2ProdToEuc4 (u, 0))) x_hit_str).toLinearMap =
        LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D (Qv.Q.S.whitney l)) (S'.x_hit l).1).toLinearMap := by
      rw [hfd_eq]; ext y; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
      exact ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨v, hv⟩ => by obtain ⟨x, rfl⟩ := hφ₀_surj v; exact ⟨x, hv⟩⟩
    change _ ⊔ _ = ⊤
    rw [show chartAt Euc4 (F_str (euc2ProdToEuc4 (x_hit_str, 0))) = e from rfl, hrng]
    simpa [e, hraw_eq] using hsp
  have hSph_avoid_tot : Disjoint (Set.range (S'.sphere l).core) (K_ext ∪ K_tor) :=
    hSph_avoid.union_right (Set.disjoint_iUnion_right.mpr fun j => S'.hDisj_tor l l j)
  obtain ⟨ε_hit, hεhit0, hDhit⟩ :=
    s24c_chart_hit_meridian_cap_trim hUF_open hFstr_cd hFstr_bij hAret_cpt hAin_cpt (fun _ h => h.1)
      hKret_sub hKret_inj (S'.sphere l) (S'.u_hit l) x_hit_str hx_int_Ain hHit_str_eq
      (fun y u huA hEq => by
        refine S'.hHit_unique l y ⟨⟨φ₀ u, mem_closedBall_zero_iff.mpr ((hpres_A u 0 (by simp)).mp huA).1⟩, ?_⟩
        rw [← s32c_baseF_zero_eq_whitney_core Qv hLift S1 l]
        change F (euc2ProdToEuc4 (φ₀ u, 0)) = _
        rw [← hΦ_z0 u]; exact hEq.symm)
      hHit_tr_str hKtot_cl hU_open hSph_avoid_tot hSph_shell
      (by rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hmem
          obtain ⟨h1, h2, h3⟩ := hAin_open u hu
          exact hmem.elim (hBase_avoid u h1 h2 h3 ⟨v, hv⟩) (hBase_ntor u h1 h3 ⟨v, hv⟩))
      (by rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
          obtain ⟨h1, _, h3⟩ := hAin_open u hu; exact hBase_shell u h1 h3 ⟨v, hv⟩)
      hSph_miss_rim
  -- Slide path `α` from `u₀` to `x_hit_str` in `A_open \ closedBall (x₀ l) r_q`:
  let r_q : ℝ := min (ownProbe.δ₀ l / 2) (min (‖u₀ - (ownProbe.x₀ l).1‖ / 2) (‖x_hit_str - (ownProbe.x₀ l).1‖ / 2))
  have hrq0 : 0 < r_q := lt_min (half_pos (ownProbe.hδ₀_pos l))
    (lt_min (half_pos (norm_sub_pos_iff.mpr hu₀_ne)) (half_pos (norm_sub_pos_iff.mpr hx_ne)))
  let g := (S1.C l).g
  let c : Fin (g + 1) → Euc 2 := Fin.snoc (fun j => (S1.C l).u j) (ownProbe.x₀ l).1
  let ρ : Fin (g + 1) → ℝ := Fin.snoc (fun j => (S1.δ l).1 j) r_q
  have hx₀_in : ‖(ownProbe.x₀ l).1‖ + r_q < 1 := by
    have h0 : r_q ≤ ownProbe.δ₀ l / 2 := min_le_left _ _
    linarith [ownProbe.hx₀_band l, (S1.B.a_room l).1, (S1.B.a_room l).2, ownProbe.hδ₀_pos l]
  have hgap : Pairwise fun i j : Fin (g + 1) => ρ i + ρ j < ‖c i - c j‖ := fun i j hij => by
    revert hij
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun h => (h rfl).elim) (fun j' _ => ?_) j
      simp only [c, ρ, Fin.snoc_last, Fin.snoc_castSucc]
      have h0 : r_q ≤ ownProbe.δ₀ l / 2 := min_le_left _ _
      have hrm : (S1.δ l).1 j' ≤ (S1.C l).radiusMax j' := ((S1.δ l).2 j').2
      linarith [ownProbe.hx₀_punc l j', ownProbe.hδ₀_pos l]
    · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
      · simp only [c, ρ, Fin.snoc_last, Fin.snoc_castSucc]; rw [norm_sub_rev]
        have h0 : r_q ≤ ownProbe.δ₀ l / 2 := min_le_left _ _
        have hrm : (S1.δ l).1 i' ≤ (S1.C l).radiusMax i' := ((S1.δ l).2 i').2
        linarith [ownProbe.hx₀_punc l i', ownProbe.hδ₀_pos l]
      · simp only [c, ρ, Fin.snoc_castSucc]
        exact (S1.C l).size_gap (S1.δ l) fun he => h (by rw [he])
  obtain ⟨α, hα0, hα1, hα_ok⟩ := s32c_puncturedDisk_path_avoiding_balls (R := 1) (c := c) (ρ := ρ)
    (Fin.lastCases (by simpa [ρ] using hrq0) fun j => by simpa [ρ] using (S1.C l).size_pos (S1.δ l) j)
    (Fin.lastCases (by simpa [c, ρ] using hx₀_in) fun j => by simpa [c, ρ] using (S1.C l).size_in (S1.δ l) j)
    hgap hu₀_lt1 hx_lt1
    (Fin.lastCases (by simp only [c, ρ, Fin.snoc_last]
                       have : r_q ≤ ‖u₀ - (ownProbe.x₀ l).1‖ / 2 := (min_le_right _ _).trans (min_le_left _ _)
                       linarith [norm_sub_pos_iff.mpr hu₀_ne])
      fun j => by simpa [c, ρ] using hu₀_ret j)
    (Fin.lastCases (by simp only [c, ρ, Fin.snoc_last]
                       have : r_q ≤ ‖x_hit_str - (ownProbe.x₀ l).1‖ / 2 := (min_le_right _ _).trans (min_le_right _ _)
                       linarith [norm_sub_pos_iff.mpr hx_ne])
      fun j => by simpa [c, ρ] using hx_ret j)
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ :=
    r2b_injOn_open_nhds_of_compact hUF_open hKret_cpt hKret_sub hFstr_cd hFstr_bij hKret_inj
  have hα_sub : euc2ProdToEuc4 '' (Set.range α ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆
      Metric.thickening r_inj K_ret ∩ F_str ⁻¹' (U_shell ∩ (K_ext ∪ K_tor)ᶜ) := by
    rintro _ ⟨⟨_, v⟩, ⟨⟨t, rfl⟩, hv⟩, rfl⟩
    have ht1 : ‖α t‖ < 1 := (hα_ok t).1
    have htr : ∀ j : Fin g, (S1.δ l).1 j < ‖α t - (S1.C l).u j‖ := fun j => by
      simpa [c, ρ] using (hα_ok t).2 j.castSucc
    have htne : α t ≠ (ownProbe.x₀ l).1 := fun he => by
      have := (hα_ok t).2 (Fin.last g); simp only [c, ρ, Fin.snoc_last, he, sub_self, norm_zero] at this; linarith
    refine ⟨Metric.self_subset_thickening hrinj0 _ ⟨(α t, v), ⟨⟨ht1.le, fun j => (htr j).le⟩, hv⟩, rfl⟩,
      hBase_shell _ ht1 htr ⟨v, hv⟩, fun hm => hm.elim (hBase_avoid _ ht1 htne htr ⟨v, hv⟩)
        (hBase_ntor _ ht1 htr ⟨v, hv⟩)⟩
  obtain ⟨r_s, hrs0, hrs_sub⟩ :=
    (((isCompact_range α.continuous).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      ((hFstr_cd.continuousOn.mono hrinj_sub).isOpen_inter_preimage Metric.isOpen_thickening
        (hU_open.inter hKtot_cl.isOpen_compl)) hα_sub
  refine ⟨min ε_hit (r_s / 2), lt_min hεhit0 (half_pos hrs0), fun ε hε0 hεle => ?_⟩
  obtain ⟨D_h, hDh_bdry, hDh_avoid, hDh_shell⟩ := hDhit ε hε0 (hεle.trans (min_le_left _ _))
  have htube : ∀ (t : unitInterval) (z : BoundaryS1),
      euc2ProdToEuc4 (α t, (1 + ε) • z.1) ∈ UF_str ∧
      F_str (euc2ProdToEuc4 (α t, (1 + ε) • z.1)) ∉ K_ext ∪ (S1.T l).stage.toThickened.thickening ∧
      F_str (euc2ProdToEuc4 (α t, (1 + ε) • z.1)) ∈ U_shell := fun t z => by
    have hz1 := norm_eq_one_of_boundaryS1 z
    have hth : euc2ProdToEuc4 (α t, (1 + ε) • z.1) ∈ Metric.thickening r_s
        (euc2ProdToEuc4 '' (Set.range α ×ˢ Metric.closedBall (0 : Euc 2) 1)) :=
      Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (α t, z.1),
        ⟨(α t, z.1), ⟨⟨t, rfl⟩, mem_closedBall_zero_iff.mpr hz1.le⟩, rfl⟩,
        (s24c_euc2Prod_dist_le _ _ _ _).trans_lt (by
          rw [dist_self, zero_add, dist_eq_norm, show (1 + ε) • z.1 - z.1 = ε • z.1 by module,
              norm_smul, Real.norm_of_nonneg hε0.le, hz1, mul_one]
          linarith [hεle.trans (min_le_right _ _)])⟩
    obtain ⟨hri, hsh, hnt⟩ := hrs_sub hth
    refine ⟨hrinj_sub hri, ?_, hsh⟩
    rintro (hKe | hS1)
    · exact hnt (Or.inl hKe)
    · rw [S1.stage1_thickening_eq l] at hS1
      rcases hS1 with hbase | htor
      · rw [← hImg_eq] at hbase
        rcases hbase with ⟨w, hwK, hweq⟩
        have hze := hrinj hri (Metric.self_subset_thickening hrinj0 _ hwK) hweq.symm
        rcases hwK with ⟨⟨_, v₂⟩, ⟨_, hv₂⟩, rfl⟩
        have hv_eq : (1 + ε) • z.1 = v₂ := by
          have := congrArg euc4SndCLM hze; rwa [hf_snd, hf_snd] at this
        have hn : ‖(1 + ε) • z.1‖ = 1 + ε := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hz1, mul_one]
        rw [hv_eq] at hn; linarith [mem_closedBall_zero_iff.mp hv₂]
      · exact hnt (Or.inr htor)
  let H_s : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F_str (euc2ProdToEuc4 (α p.1, (1 + ε) • p.2.1)),
     hFstr_cd.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((α.continuous.comp continuous_fst).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
       fun p => (htube p.1 p.2).1⟩
  let γ₀ : C(BoundaryS1, M) :=
    ⟨fun z => F_str (euc2ProdToEuc4 (u₀, (1 + ε) • z.1)),
     (H_s.continuous.comp (continuous_const.prodMk continuous_id)).congr fun z => by
       change F_str (euc2ProdToEuc4 (α 0, (1 + ε) • z.1)) = F_str (euc2ProdToEuc4 (u₀, (1 + ε) • z.1)); rw [hα0]⟩
  obtain ⟨D_mer, hDm_bdry, hDm_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_h γ₀ H_s
      (fun z => by change F_str (euc2ProdToEuc4 (α 0, (1 + ε) • z.1)) = F_str (euc2ProdToEuc4 (u₀, (1 + ε) • z.1)); rw [hα0])
      (fun z => by change F_str (euc2ProdToEuc4 (α 1, (1 + ε) • z.1)) = D_h (boundaryS1ToD2 z); rw [hα1, hDh_bdry z])
  refine ⟨D_mer, hDm_bdry, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
    rcases hDm_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · refine Set.disjoint_left.mp hDh_avoid ⟨w', hw'⟩ ?_
      rcases hK with hKe | hS1
      · exact Or.inl (Or.inl hKe)
      · rw [S1.stage1_thickening_eq l] at hS1
        rcases hS1 with hbase | htor
        · exact Or.inr (hImg_eq.symm ▸ hbase)
        · exact Or.inl (Or.inr htor)
    · rw [← hEq] at hK; exact (htube t z).2.1 hK
  · rintro _ ⟨w, rfl⟩
    rcases hDm_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · exact hDh_shell ⟨w', hw'⟩
    · rw [← hEq]; exact (htube t z).2.2

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Radial-collar lift of ANY `∃ ε₀, ∀ 0 < ε ≤ ε₀` meridian cap to a fixed radius `ε_target > 0`. -/
lemma r2b_lift_meridian_cap_radius
    {G_rad : ℝ → BoundaryS1 → M}
    (hG_cont : ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ ≤ ε₂ →
      Continuous (fun p : unitInterval × BoundaryS1 =>
        G_rad ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁)) p.2))
    {K_bad U_shell : Set M} {ε_target : ℝ} (hεt0 : 0 < ε_target)
    (hSmall : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ D : C(ClosedD2, M), (∀ w : BoundaryS1, D (boundaryS1ToD2 w) = G_rad (1 + ε) w) ∧
        Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell)
    (hCollar : ∀ s : ℝ, 1 < s → s ≤ 1 + ε_target → ∀ w : BoundaryS1,
      G_rad s w ∉ K_bad ∧ G_rad s w ∈ U_shell) :
    ∃ D : C(ClosedD2, M),
      (∀ w : BoundaryS1, D (boundaryS1ToD2 w) = G_rad (1 + ε_target) w) ∧
      Disjoint (Set.range D) K_bad ∧ Set.range D ⊆ U_shell := by
  obtain ⟨ε₀, hε₀0, hD⟩ := hSmall
  let ε₁ := min ε₀ ε_target
  have hε₁0 : 0 < ε₁ := lt_min hε₀0 hεt0
  have hε₁_le : ε₁ ≤ ε_target := min_le_right _ _
  obtain ⟨D₁, hD1_b, hD1_d, hD1_s⟩ := hD ε₁ hε₁0 (min_le_left _ _)
  let rad : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * (1 + ε_target) + (t : ℝ) * (1 + ε₁)
  have hrad_b : ∀ t : unitInterval, 1 < rad t ∧ rad t ≤ 1 + ε_target := fun t => by
    dsimp only [rad]; constructor <;> nlinarith [t.2.1, t.2.2]
  let H : C(unitInterval × BoundaryS1, M) := ⟨fun p => G_rad (rad p.1) p.2, hG_cont ε₁ ε_target hε₁0 hε₁_le⟩
  let γ_b : C(BoundaryS1, M) := ⟨fun w => G_rad (1 + ε_target) w,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).congr fun w => by
      change G_rad (rad 0) w = _; simp [rad]⟩
  obtain ⟨D, hDb, hDs⟩ := swarm_glue_disc_and_boundary_homotopy D₁ γ_b H
    (fun w => by change G_rad (rad 0) w = G_rad (1 + ε_target) w; simp [rad])
    (fun w => by change G_rad (rad 1) w = D₁ (boundaryS1ToD2 w); simp [rad, hD1_b w])
  refine ⟨D, hDb, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
    rcases hDs w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · exact Set.disjoint_left.mp hD1_d ⟨w', hw'⟩ hK
    · rw [← hEq] at hK; exact (hCollar (rad t) (hrad_b t).1 (hrad_b t).2 z).1 hK
  · rintro _ ⟨w, rfl⟩
    rcases hDs w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · exact hD1_s ⟨w', hw'⟩
    · rw [← hEq]; exact (hCollar (rad t) (hrad_b t).1 (hrad_b t).2 z).2

set_option maxHeartbeats 1200000 in
/-- **Seam-to-Interior Radial Strip Homotopy Bridge (`r2b_stage1_seam_strip_bridge`)**:
Given a seam point `(θ_s, φ_s) ∈ torusPuncturedBdry` on puncture `(l, j)` and ANY `t_cap > 0`,
produces `t₀ ∈ (0, t_cap]` and `ε_s > 0` such that `u₀ := u_s + t₀ • z_s ∈ A_open`, and for every
`0 < ε ≤ ε_s`, provides a continuous homotopy `H_tot` from `G (torusThickMap θ_s φ_s ((1 + ε) • w))`
to `F (u₀, (1 + ε) • w)` avoiding `K_ext ∪ (S1.T l).stage.toThickened.thickening` inside `U_shell`
— requiring `K_ext`-avoidance **ONLY along the short radial strip** `u_s + t • z_s` (`t ∈ [0, t_cap]`)! -/
theorem r2b_stage1_seam_strip_bridge
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {θ_s φ_s : BoundaryS1} (hseam : (θ_s, φ_s) ∈ torusPuncturedBdry)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    {t_cap : ℝ} (htcap0 : 0 < t_cap)
    (hStrip_clean : let z_s : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨(θ_s, φ_s), hseam⟩
      let u_s : Euc 2 := (S1.C l).u j + (S1.δ l).1 j • z_s.1
      ∀ t : ℝ, 0 ≤ t → t ≤ t_cap → ∀ v : ClosedD2,
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u_s + t • z_s.1, v.1)) ∉ K_ext ∧
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u_s + t • z_s.1, v.1)) ∈ U_shell) :
    let z_s : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨(θ_s, φ_s), hseam⟩
    let u_s : Euc 2 := (S1.C l).u j + (S1.δ l).1 j • z_s.1
    ∃ t₀ ε_s : ℝ, 0 < t₀ ∧ t₀ ≤ t_cap ∧ 0 < ε_s ∧
      ‖u_s + t₀ • z_s.1‖ < 1 ∧
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖(u_s + t₀ • z_s.1) - (S1.C l).u m‖) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_s →
        ∃ H_tot : C(unitInterval × BoundaryS1, M),
          (∀ w : BoundaryS1, H_tot (0, w) = (S1.t l).torusMap j (torusThickMap θ_s.1 φ_s.1 ((1 + ε) • w.1))) ∧
          (∀ w : BoundaryS1, H_tot (1, w) = (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u_s + t₀ • z_s.1, (1 + ε) • w.1))) ∧
          Disjoint (Set.range H_tot) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range H_tot ⊆ U_shell := by
  let F := (S1.B.base l).F (S1.ρ l)
  let UF := (S1.B.base l).UF (S1.ρ l)
  let G := (S1.t l).torusMap j
  let UG := (S1.t l).torusOpenDom j
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let z_s : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨(θ_s, φ_s), hseam⟩
  let u_s : Euc 2 := (S1.C l).u j + (S1.δ l).1 j • z_s.1
  have hz1 : ‖z_s.1‖ = 1 := norm_eq_one_of_boundaryS1 z_s
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖}
  have hAcpt := r2b_stage1_Aret_isCompact Qv hLift S1 l
  have hKeq := r2b_stage1_Kret_eq Qv hLift S1 l
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_cpt : IsCompact K_ret :=
    (hAcpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKret_sub : K_ret ⊆ UF := by dsimp only [K_ret]; rw [hKeq]; exact hOK.2.2.2.1
  have hKret_inj : Set.InjOn F K_ret := by dsimp only [K_ret]; rw [hKeq]; exact hOK.2.2.2.2.1
  obtain ⟨r_F, hrF0, hrF_sub, hrF_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hOK.1 hKret_cpt hKret_sub hOK.2.1 hOK.2.2.1 hKret_inj
  obtain ⟨r_G, hrG0, _, hrG_inj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t l).htor_open j) v0_isCompact_modelPuncturedTorus4D
      ((S1.t l).htor_dom j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j) ((S1.t l).htor_inj j)
  have hus_lt1 : ‖u_s‖ < 1 := by
    have := norm_add_le ((S1.C l).u j) ((S1.δ l).1 j • z_s.1)
    rw [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, hz1, mul_one] at this
    linarith [(S1.C l).size_in (S1.δ l) j]
  have hus_other : ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u_s - (S1.C l).u m‖ := fun m hmj => by
    have hgap := (S1.C l).size_gap (S1.δ l) hmj
    have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) ((S1.δ l).1 j • z_s.1)
    rw [show ((S1.C l).u m - (S1.C l).u j) - (S1.δ l).1 j • z_s.1 = (S1.C l).u m - u_s by dsimp only [u_s]; abel,
        norm_sub_rev ((S1.C l).u m) u_s, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, hz1, mul_one] at htri
    linarith
  let m_other : ℝ :=
    if h : (Finset.univ.filter (· ≠ j)).Nonempty then
      ((Finset.univ.filter (· ≠ j)).image fun m => ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m).min' (h.image _)
    else 1
  have hmo0 : 0 < m_other := by
    dsimp only [m_other]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨m, hmF, rfl⟩
      linarith [hus_other m (Finset.mem_filter.mp hmF).2]
    · exact zero_lt_one
  let t_max : ℝ := min t_cap (min ((1 - ‖u_s‖) / 2) (m_other / 2))
  have htmax0 : 0 < t_max := lt_min htcap0 (lt_min (by linarith) (half_pos hmo0))
  have hstrip_open : ∀ t : ℝ, 0 < t → t ≤ t_max →
      ‖u_s + t • z_s.1‖ < 1 ∧ ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖(u_s + t • z_s.1) - (S1.C l).u m‖ := by
    intro t ht0 htt
    have hnt : ‖t • z_s.1‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht0.le, hz1, mul_one]
    refine ⟨by linarith [norm_add_le u_s (t • z_s.1), htt.trans ((min_le_right _ _).trans (min_le_left _ _))], fun m => ?_⟩
    by_cases hmj : m = j
    · subst hmj
      rw [show u_s + t • z_s.1 - (S1.C l).u m = ((S1.δ l).1 m + t) • z_s.1 by dsimp only [u_s]; module,
          norm_smul, Real.norm_of_nonneg (by linarith [(S1.C l).size_pos (S1.δ l) m]), hz1, mul_one]; linarith
    · have hne : (Finset.univ.filter (· ≠ j)).Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj⟩⟩
      have hle : m_other ≤ ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m := by
        dsimp only [m_other]; simp only [hne, ↓reduceDIte]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun m => ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmj⟩))
      have htri := norm_sub_norm_le (u_s - (S1.C l).u m) (-(t • z_s.1))
      rw [sub_neg_eq_add, norm_neg, hnt, show u_s - (S1.C l).u m + t • z_s.1 = u_s + t • z_s.1 - (S1.C l).u m by abel] at htri
      linarith [htt.trans ((min_le_right _ _).trans (min_le_right _ _))]
  have hseam_all : ∀ (z : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 →
      euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • z.1, v) ∈ UF ∧
      F (euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • z.1, v)) =
        G (torusThickMap ((S1.t l).seamParam j z).1.1.1 ((S1.t l).seamParam j z).1.2.1 v) := fun z v hv => by
    have hz := norm_eq_one_of_boundaryS1 z
    have hu1 : ‖(S1.C l).u j + (S1.δ l).1 j • z.1‖ ≤ 1 := by
      have := norm_add_le ((S1.C l).u j) ((S1.δ l).1 j • z.1)
      rw [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, hz, mul_one] at this
      linarith [(S1.C l).size_in (S1.δ l) j]
    have hret : ∀ m, (S1.δ l).1 m ≤ ‖(S1.C l).u j + (S1.δ l).1 j • z.1 - (S1.C l).u m‖ := fun m => by
      by_cases hmj : m = j
      · subst hmj; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le, hz, mul_one]
      · have hgap := (S1.C l).size_gap (S1.δ l) hmj
        have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) ((S1.δ l).1 j • z.1)
        rw [show ((S1.C l).u m - (S1.C l).u j) - (S1.δ l).1 j • z.1 = (S1.C l).u m - ((S1.C l).u j + (S1.δ l).1 j • z.1) by abel,
            norm_sub_rev ((S1.C l).u m) ((S1.C l).u j + (S1.δ l).1 j • z.1),
            norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, hz, mul_one] at htri; linarith
    refine ⟨hKret_sub ⟨(_, v), ⟨⟨hu1, hret⟩, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩,
      (S1.t l).hseam_glue j ⟨(⟨z.1, Metric.sphere_subset_closedBall z.2⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), z.2⟩⟩
  obtain ⟨t₀, ε_rad, ht₀0, ht₀_le, hεrad0, hrad⟩ :=
    s32c_seam_radial_strip_avoids_torus hOK.1 ((S1.t l).htor_open j) hOK.2.1 ((S1.t l).htor_cd j)
      hOK.2.2.1 ((S1.t l).htor_bij j) ((S1.t l).htor_dom j) ((S1.t l).htor_inj j)
      ((S1.t l).seamParam j) ((S1.C l).size_pos (S1.δ l) j) hseam_all z_s htmax0
      (fun t ht0 htt v hv => by
        rw [show (S1.C l).u j + ((S1.δ l).1 j + t) • z_s.1 = u_s + t • z_s.1 by dsimp only [u_s]; module]
        have ho := hstrip_open t ht0 htt
        exact ⟨hKret_sub ⟨(_, v), ⟨⟨ho.1.le, fun m => (ho.2 m).le⟩, mem_closedBall_zero_iff.mpr hv.le⟩, rfl⟩,
          s32c_baseOpen_disj_torus Qv hLift S1 l ho.1 ho.2 ⟨v, mem_closedBall_zero_iff.mpr hv.le⟩ j⟩)
  let K_other : Set M := ⋃ m : {m : Fin (S1.C l).g // m ≠ j}, (S1.t l).torusMap m.1 '' modelPuncturedTorus4D
  have hKother_cl : IsClosed K_other := isClosed_iUnion_of_finite fun m =>
    (v0_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t l).htor_cd m.1).continuousOn.mono ((S1.t l).htor_dom m.1))).isClosed
  let K_strip : Set Euc4 :=
    euc2ProdToEuc4 '' (((fun t : ℝ => u_s + t • z_s.1) '' Set.Icc 0 t₀) ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKstrip_cpt : IsCompact K_strip :=
    ((isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))).prod
      (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKstrip_sub : K_strip ⊆ Metric.thickening r_F K_ret ∩ F ⁻¹' (U_shell ∩ (K_ext ∪ K_other)ᶜ) := by
    rintro _ ⟨⟨_, v⟩, ⟨⟨t, ht, rfl⟩, hv⟩, rfl⟩
    have hc := hStrip_clean t ht.1 (ht.2.trans (ht₀_le.trans (min_le_left _ _))) ⟨v, hv⟩
    by_cases ht0 : t = 0
    · subst ht0; simp only [zero_smul, add_zero] at hc ⊢
      have huA : u_s ∈ A_ret := ⟨hus_lt1.le, fun m => by
        by_cases hmj : m = j
        · subst hmj; dsimp only [u_s]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le, hz1, mul_one]
        · exact (hus_other m hmj).le⟩
      refine ⟨Metric.self_subset_thickening hrF0 _ ⟨(u_s, v), ⟨huA, hv⟩, rfl⟩, hc.2, fun hm => hm.elim hc.1 fun hO => ?_⟩
      rcases Set.mem_iUnion.mp hO with ⟨⟨m, hmj⟩, hTm⟩
      have hTj : F (euc2ProdToEuc4 (u_s, v)) ∈ G '' modelPuncturedTorus4D := by
        rw [(hseam_all z_s v (mem_closedBall_zero_iff.mp hv)).2]
        exact ⟨_, ⟨(((S1.t l).seamParam j z_s).1, ⟨v, hv⟩),
          ⟨le_of_eq ((S1.t l).seamParam j z_s).2.symm, trivial⟩, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp ((S1.t l).htor_pw hmj.symm) hTj hTm
    · have ho := hstrip_open t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (ht.2.trans ht₀_le)
      refine ⟨Metric.self_subset_thickening hrF0 _ ⟨(_, v), ⟨⟨ho.1.le, fun m => (ho.2 m).le⟩, hv⟩, rfl⟩,
        hc.2, fun hm => hm.elim hc.1 fun hO => ?_⟩
      rcases Set.mem_iUnion.mp hO with ⟨⟨m, _⟩, hTm⟩
      exact s32c_baseOpen_disj_torus Qv hLift S1 l ho.1 ho.2 ⟨v, hv⟩ m hTm
  obtain ⟨r_st, hrst0, hrst_sub⟩ := hKstrip_cpt.exists_thickening_subset_open
    ((hOK.2.1.continuousOn.mono hrF_sub).isOpen_inter_preimage Metric.isOpen_thickening
      (hU_open.inter (hK_cl.union hKother_cl).isOpen_compl)) hKstrip_sub
  have hsp_eq : ((S1.t l).seamParam j z_s).1 = (θ_s, φ_s) :=
    congrArg Subtype.val (((S1.t l).seamParam j).apply_symm_apply _)
  have hmatch : ∀ v : Euc 2, ‖v‖ ≤ 1 → euc2ProdToEuc4 (u_s, v) ∈ UF ∧
      torusThickMap θ_s.1 φ_s.1 v ∈ UG ∧ F (euc2ProdToEuc4 (u_s, v)) = G (torusThickMap θ_s.1 φ_s.1 v) :=
    fun v hv => by
      have h1 := hseam_all z_s v hv
      rw [show ((S1.t l).seamParam j z_s).1.1.1 = θ_s.1 from congrArg (fun p => p.1.1) hsp_eq,
          show ((S1.t l).seamParam j z_s).1.2.1 = φ_s.1 from congrArg (fun p => p.2.1) hsp_eq] at h1
      exact ⟨h1.1, (S1.t l).htor_dom j ⟨((θ_s, φ_s), ⟨v, mem_closedBall_zero_iff.mpr hv⟩),
        ⟨le_of_eq hseam.symm, trivial⟩, rfl⟩, h1.2⟩
  have hFinj_fib : Set.InjOn F ((fun v : Euc 2 => euc2ProdToEuc4 (u_s, v)) '' Metric.closedBall (0 : Euc 2) 1) :=
    hKret_inj.mono (by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨(u_s, v), ⟨⟨hus_lt1.le, fun m => by
        by_cases hmj : m = j
        · subst hmj; dsimp only [u_s]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le, hz1, mul_one]
        · exact (hus_other m hmj).le⟩, hv⟩, rfl⟩)
  let η_ang : ℝ := min (1 / 4) (r_G / 16)
  have hηang0 : 0 < η_ang := lt_min (by norm_num) (by positivity)
  obtain ⟨ε_tay, hεtay0, hTay⟩ := r2b_seam_normal_taylor hOK.1 ((S1.t l).htor_open j)
    hOK.2.1 ((S1.t l).htor_cd j) hOK.2.2.1 ((S1.t l).htor_bij j) hFinj_fib hmatch hηang0
  let ε_s : ℝ := min (min ε_rad ε_tay) (min (r_st / 4) (min (r_G / 16) (1 / 4)))
  have hεs0 : 0 < ε_s := lt_min (lt_min hεrad0 hεtay0) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have ho_t0 := hstrip_open t₀ ht₀0 ht₀_le
  refine ⟨t₀, ε_s, ht₀0, ht₀_le.trans (min_le_left _ _), hεs0, ho_t0.1, ho_t0.2, fun ε hε0 hεle => ?_⟩
  have hε_rad : ε ≤ ε_rad := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_tay : ε ≤ ε_tay := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_rst : 3 * ε < r_st := by
    have : ε ≤ r_st / 4 := hεle.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hε_rG : ε ≤ r_G / 16 := hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_qtr : ε ≤ 1 / 4 := hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hF_out_ret : ∀ u' v' : Euc 2, euc2ProdToEuc4 (u', v') ∈ Metric.thickening r_F K_ret →
      1 < ‖v'‖ → F (euc2ProdToEuc4 (u', v')) ∉ S1.B.swarmRetainedBase S1.ρ l := by
    intro u' v' hzF hv' ⟨w, hw, hweq⟩
    have hwK : w ∈ K_ret := by dsimp only [K_ret]; rwa [hKeq]
    have hze := hrF_inj hzF (Metric.self_subset_thickening hrF0 _ hwK) hweq.symm
    rcases hwK with ⟨⟨_, v₂⟩, ⟨_, hv₂⟩, rfl⟩
    have hve : v' = v₂ := by simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4SndCLM hze
    linarith [hve ▸ mem_closedBall_zero_iff.mp hv₂]
  obtain ⟨H_seam, hHs0, hHs1, hHs_prop⟩ := hTay ε hε0 hε_tay
  let H_rad : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • z_s.1, (1 + ε) • p.2.1)),
     hOK.2.1.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul continuous_const)).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
       fun p => (hrad _ (mul_nonneg p.1.2.1 ht₀0.le) (mul_le_of_le_one_left ht₀0.le p.1.2.2) ε hε0 hε_rad p.2).1⟩
  obtain ⟨H_tot, hHt0, hHt1, hHt_sub⟩ := r2b_homotopy_trans H_seam H_rad
    (fun w => by rw [hHs1 w]; change F _ = F _; simp)
  have hSeam_ok : ∀ t w, H_seam (t, w) ∉ K_ext ∪ (S1.T l).stage.toThickened.thickening ∧ H_seam (t, w) ∈ U_shell := by
    intro t w
    obtain ⟨⟨u', v', _, hFeq, hu_d, hv_lo, hv_hi⟩, ⟨zG, _, hzG_dom, hGeq, hvG_lo, hvG_hi, hθd, hφd⟩⟩ := hHs_prop t w
    have hv'pos : 0 < ‖v'‖ := by linarith
    let v_p : Euc 2 := ‖v'‖⁻¹ • v'
    have hvp_n : ‖v_p‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv'pos.le), inv_mul_cancel₀ hv'pos.ne']
    have hvp_d : ‖v' - v_p‖ < 2 * ε := by
      have h1 : v' - v_p = (1 - ‖v'‖⁻¹) • v' := by rw [sub_smul, one_smul]
      rw [h1, norm_smul, Real.norm_of_nonneg (by linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ ‖v'‖)]),
          sub_mul, one_mul, inv_mul_cancel₀ hv'pos.ne']; linarith
    have hzF_st : euc2ProdToEuc4 (u', v') ∈ Metric.thickening r_st K_strip :=
      Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_s, v_p),
        ⟨(u_s, v_p), ⟨⟨0, ⟨le_rfl, ht₀0.le⟩, by simp⟩, mem_closedBall_zero_iff.mpr hvp_n.le⟩, rfl⟩,
        (s24c_euc2Prod_dist_le _ _ _ _).trans_lt (by rw [dist_eq_norm, dist_eq_norm]; linarith)⟩
    obtain ⟨hzF_rF, hy_sh, hy_nKO⟩ := hrst_sub hzF_st
    refine ⟨?_, hFeq ▸ hy_sh⟩
    rintro (hKe | hS1)
    · rw [hFeq] at hKe; exact hy_nKO (Or.inl hKe)
    · rw [S1.stage1_thickening_eq l] at hS1
      rcases hS1 with hbase | htor
      · rw [hFeq] at hbase; exact hF_out_ret u' v' hzF_rF (by linarith) hbase
      · rcases Set.mem_iUnion.mp htor with ⟨m, hm⟩
        by_cases hmj : m = j
        · subst hmj; rcases hm with ⟨hz₀, hz₀_mod, heq⟩
          set vG := r2bTorusUnpackV zG
          have hvG_pos : 0 < ‖vG‖ := by linarith
          let vGp : Euc 2 := ‖vG‖⁻¹ • vG
          have hvGp_n : ‖vGp‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvG_pos.le), inv_mul_cancel₀ hvG_pos.ne']
          have hvGp_d : ‖vG - vGp‖ < 2 * ε := by
            have h1 : vG - vGp = (1 - ‖vG‖⁻¹) • vG := by rw [sub_smul, one_smul]
            rw [h1, norm_smul, Real.norm_of_nonneg (by linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ ‖vG‖)]),
                sub_mul, one_mul, inv_mul_cancel₀ hvG_pos.ne']; linarith
          have hzG_th : zG ∈ Metric.thickening r_G modelPuncturedTorus4D := by
            refine Metric.mem_thickening_iff.mpr ⟨torusThickMap θ_s.1 φ_s.1 vGp,
              ⟨((θ_s, φ_s), ⟨vGp, mem_closedBall_zero_iff.mpr hvGp_n.le⟩), ⟨le_of_eq hseam.symm, trivial⟩, rfl⟩, ?_⟩
            rw [← r2bTorusUnpack_reconstruct hzG_dom, torusThickMap, torusThickMap]
            have hstep : ∀ (a b : ℝ) (x y : Euc 2), |a| ≤ 2 → ‖y‖ = 1 →
                dist (a • x) (b • y) ≤ 2 * dist x y + |a - b| := fun a b x y ha hy => by
              rw [dist_eq_norm, dist_eq_norm, show a • x - b • y = a • (x - y) + (a - b) • y by module]
              calc ‖a • (x - y) + (a - b) • y‖
                  ≤ ‖a • (x - y)‖ + ‖(a - b) • y‖ := norm_add_le _ _
                _ = |a| * ‖x - y‖ + |a - b| * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
                _ ≤ 2 * ‖x - y‖ + |a - b| := by rw [hy, mul_one]; nlinarith [norm_nonneg (x - y)]
            have ha0 : |1 + (1 / 4 : ℝ) * vG 0| ≤ 2 := by
              have h0 : |vG 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vG 0).trans hvG_hi.le).trans (by linarith)
              rw [abs_le]; constructor <;> linarith [(abs_le.mp h0).1, (abs_le.mp h0).2]
            have ha1 : |1 + (1 / 4 : ℝ) * vG 1| ≤ 2 := by
              have h1 : |vG 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vG 1).trans hvG_hi.le).trans (by linarith)
              rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
            have hd0 : |(1 + (1 / 4 : ℝ) * vG 0) - (1 + (1 / 4 : ℝ) * vGp 0)| ≤ (1 / 4) * ‖vG - vGp‖ := by
              rw [show (1 + (1 / 4 : ℝ) * vG 0) - (1 + (1 / 4 : ℝ) * vGp 0) = (1 / 4) * (vG - vGp) 0 by
                simp [PiLp.sub_apply]; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
              have := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (vG - vGp) 0; linarith
            have hd1 : |(1 + (1 / 4 : ℝ) * vG 1) - (1 + (1 / 4 : ℝ) * vGp 1)| ≤ (1 / 4) * ‖vG - vGp‖ := by
              rw [show (1 + (1 / 4 : ℝ) * vG 1) - (1 + (1 / 4 : ℝ) * vGp 1) = (1 / 4) * (vG - vGp) 1 by
                simp [PiLp.sub_apply]; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
              have := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (vG - vGp) 1; linarith
            have h1 := hstep (1 + (1 / 4 : ℝ) * vG 0) (1 + (1 / 4 : ℝ) * vGp 0)
              (r2bTorusUnpackTheta zG) θ_s.1 ha0 (norm_eq_one_of_boundaryS1 θ_s)
            have h2 := hstep (1 + (1 / 4 : ℝ) * vG 1) (1 + (1 / 4 : ℝ) * vGp 1)
              (r2bTorusUnpackPhi zG) φ_s.1 ha1 (norm_eq_one_of_boundaryS1 φ_s)
            have hη : η_ang ≤ r_G / 16 := min_le_right _ _
            have htot := s24c_euc2Prod_dist_le ((1 + (1 / 4 : ℝ) * vG 0) • r2bTorusUnpackTheta zG)
              ((1 + (1 / 4 : ℝ) * vG 1) • r2bTorusUnpackPhi zG)
              ((1 + (1 / 4 : ℝ) * vGp 0) • θ_s.1) ((1 + (1 / 4 : ℝ) * vGp 1) • φ_s.1)
            linarith
          have hze := hrG_inj hzG_th (Metric.self_subset_thickening hrG0 _ hz₀_mod) (hGeq.symm.trans heq.symm)
          rcases hz₀_mod with ⟨⟨q₀, v₀⟩, ⟨_, _⟩, rfl⟩
          have hv0_le := mem_closedBall_zero_iff.mp v₀.2
          have hu0 := (r2bTorusUnpack_torusThickMap (θ := q₀.1) (φ := q₀.2) (v := v₀.1)
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀.1 0).trans hv0_le; linarith [(abs_le.mp this).1])
            (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀.1 1).trans hv0_le; linarith [(abs_le.mp this).1])).2.1
          have hveq : vG = v₀.1 := by dsimp only [vG]; rw [hze, hu0]
          linarith [hveq ▸ hv0_le]
        · rw [hFeq] at hm; exact hy_nKO (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hmj⟩, hm⟩))
  have hRad_ok : ∀ s w, H_rad (s, w) ∉ K_ext ∪ (S1.T l).stage.toThickened.thickening ∧ H_rad (s, w) ∈ U_shell := by
    intro s w
    let ts := (s : ℝ) * t₀
    have hts0 : 0 ≤ ts := mul_nonneg s.2.1 ht₀0.le
    have hts1 : ts ≤ t₀ := mul_le_of_le_one_left ht₀0.le s.2.2
    have hwn := norm_eq_one_of_boundaryS1 w
    have hzF_st : euc2ProdToEuc4 (u_s + ts • z_s.1, (1 + ε) • w.1) ∈ Metric.thickening r_st K_strip :=
      Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_s + ts • z_s.1, w.1),
        ⟨(u_s + ts • z_s.1, w.1), ⟨⟨ts, ⟨hts0, hts1⟩, rfl⟩, mem_closedBall_zero_iff.mpr hwn.le⟩, rfl⟩,
        (s24c_euc2Prod_dist_le _ _ _ _).trans_lt (by
          rw [dist_self, zero_add, dist_eq_norm, show (1 + ε) • w.1 - w.1 = ε • w.1 by module,
              norm_smul, Real.norm_of_nonneg hε0.le, hwn, mul_one]; linarith)⟩
    obtain ⟨hzF_rF, hy_sh, hy_nKO⟩ := hrst_sub hzF_st
    refine ⟨?_, hy_sh⟩
    rintro (hKe | hS1)
    · exact hy_nKO (Or.inl hKe)
    · rw [S1.stage1_thickening_eq l] at hS1
      rcases hS1 with hbase | htor
      · exact hF_out_ret _ _ hzF_rF (by rw [norm_smul, Real.norm_of_nonneg (by linarith), hwn, mul_one]; linarith) hbase
      · rcases Set.mem_iUnion.mp htor with ⟨m, hm⟩
        by_cases hmj : m = j
        · subst hmj; exact (hrad ts hts0 hts1 ε hε0 hε_rad w).2 hm
        · exact hy_nKO (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hmj⟩, hm⟩))
  refine ⟨H_tot, fun w => by rw [hHt0 w, hHs0 w],
    fun w => by
      rw [hHt1 w]
      change F (euc2ProdToEuc4 (u_s + (((1 : unitInterval) : ℝ) * t₀) • z_s.1, (1 + ε) • w.1)) =
        F (euc2ProdToEuc4 (u_s + t₀ • z_s.1, (1 + ε) • w.1))
      simp, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hK
    rcases hHt_sub ⟨p, rfl⟩ with ⟨⟨t, z⟩, hEq⟩ | ⟨⟨s, z⟩, hEq⟩
    · exact (hSeam_ok t z).1 (hEq ▸ hK)
    · exact (hRad_ok s z).1 (hEq ▸ hK)
  · rintro _ ⟨p, rfl⟩
    rcases hHt_sub ⟨p, rfl⟩ with ⟨⟨t, z⟩, hEq⟩ | ⟨⟨s, z⟩, hEq⟩
    · exact hEq ▸ (hSeam_ok t z).2
    · exact hEq ▸ (hRad_ok s z).2

/-- **Obstruction-14-Free Stage-1 Torus Meridian Cap Along Any Clean Path
(`r2b_stage1_str_torus_cap_path_uncond`)**:
Glues any continuous path `γ` in `torusPunctured2D` ending on `torusPuncturedBdry` onto
`r2b_stage1_seam_strip_bridge` (with `t_cap = ownProbe.δ₀ l / 2`, where `Φ = id`!) and
`r2b_stage1_str_base_cap_uncond`! -/
theorem r2b_stage1_str_torus_cap_path_uncond
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (γ : C(unitInterval, BoundaryS1 × BoundaryS1))
    (hγ_mem : ∀ s : unitInterval, γ s ∈ torusPunctured2D)
    (hγ1 : γ 1 ∈ torusPuncturedBdry)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_ext →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hγ_avoid : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∉ K_ext) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  obtain ⟨Φ, ε_max, hεmax0, _, hΦ_snd, hΦ_out, hΦ_iff, hBall_in, hpres_A, hpres_lt1, hpres_ret,
    _, hUF_open, hFstr_cd, hFstr_bij, hKret_sub, hKret_inj, hImg_eq⟩ :=
    r2b_stage1_str_baseChart Qv hLift ownProbe S1 hS1_own l
  let z_s : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨γ 1, hγ1⟩
  let u_s : Euc 2 := (S1.C l).u j + (S1.δ l).1 j • z_s.1
  have hz1 : ‖z_s.1‖ = 1 := norm_eq_one_of_boundaryS1 z_s
  have hstrip_out_ball : ∀ t : ℝ, 0 ≤ t → t ≤ ownProbe.δ₀ l / 2 →
      u_s + t • z_s.1 ∉ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) := fun t ht0 htt hb => by
    have hd : ‖(u_s + t • z_s.1) - (ownProbe.x₀ l).1‖ < 3 * ownProbe.δ₀ l := by
      simpa [Metric.mem_ball, dist_eq_norm] using hb
    have htri := norm_sub_norm_le ((ownProbe.x₀ l).1 - (S1.C l).u j) (((S1.δ l).1 j + t) • z_s.1)
    rw [show ((ownProbe.x₀ l).1 - (S1.C l).u j) - ((S1.δ l).1 j + t) • z_s.1 =
        (ownProbe.x₀ l).1 - (u_s + t • z_s.1) by dsimp only [u_s]; module,
        norm_sub_rev (ownProbe.x₀ l).1 (u_s + t • z_s.1),
        norm_smul, Real.norm_of_nonneg (by linarith [(S1.C l).size_pos (S1.δ l) j]),
        hz1, mul_one] at htri
    linarith [ownProbe.hx₀_punc l j, ((S1.δ l).2 j).2, ownProbe.hδ₀_pos l]
  have hus_lt1 : ‖u_s‖ < 1 := by
    have := norm_add_le ((S1.C l).u j) ((S1.δ l).1 j • z_s.1)
    rw [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, hz1, mul_one] at this
    linarith [(S1.C l).size_in (S1.δ l) j]
  have hus_other : ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u_s - (S1.C l).u m‖ := fun m hmj => by
    have hgap := (S1.C l).size_gap (S1.δ l) hmj
    have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) ((S1.δ l).1 j • z_s.1)
    rw [show ((S1.C l).u m - (S1.C l).u j) - (S1.δ l).1 j • z_s.1 = (S1.C l).u m - u_s by dsimp only [u_s]; abel,
        norm_sub_rev ((S1.C l).u m) u_s, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, hz1, mul_one] at htri; linarith
  let m_other : ℝ :=
    if h : (Finset.univ.filter (· ≠ j)).Nonempty then
      ((Finset.univ.filter (· ≠ j)).image fun m => ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m).min' (h.image _)
    else 1
  have hmo0 : 0 < m_other := by
    dsimp only [m_other]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨m, hmF, rfl⟩
      linarith [hus_other m (Finset.mem_filter.mp hmF).2]
    · exact zero_lt_one
  let t_cap : ℝ := min (ownProbe.δ₀ l / 2) (min ((1 - ‖u_s‖) / 2) (m_other / 2))
  have htcap0 : 0 < t_cap := lt_min (half_pos (ownProbe.hδ₀_pos l)) (lt_min (by linarith) (half_pos hmo0))
  have hsp_eq : ((S1.t l).seamParam j z_s).1 = γ 1 := congrArg Subtype.val (((S1.t l).seamParam j).apply_symm_apply _)
  obtain ⟨t₀, ε_s, ht₀0, ht₀_le, hεs0, hu₀_lt1, hu₀_ret, hBridge⟩ :=
    r2b_stage1_seam_strip_bridge Qv hLift S1 l j hγ1 hK_cl hU_open htcap0 (fun t ht0 htt v => by
      have hout := hstrip_out_ball t ht0 (htt.trans (min_le_left _ _))
      have hfix : Φ.toEquiv (euc2ProdToEuc4 (u_s + t • z_s.1, v.1)) = euc2ProdToEuc4 (u_s + t • z_s.1, v.1) :=
        hΦ_out _ _ fun h => hout h.1
      by_cases h0 : t = 0
      · subst h0; simp only [zero_smul, add_zero]
        have heq : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u_s, v.1)) =
            (S1.t l).torusMap j (torusThickMap (γ 1).1.1 (γ 1).2.1 v.1) := by
          rw [show (γ 1).1.1 = ((S1.t l).seamParam j z_s).1.1.1 from congrArg (fun p => p.1.1) hsp_eq.symm,
              show (γ 1).2.1 = ((S1.t l).seamParam j z_s).1.2.1 from congrArg (fun p => p.2.1) hsp_eq.symm]
          exact (S1.t l).hseam_glue j ⟨(⟨z_s.1, Metric.sphere_subset_closedBall z_s.2⟩, v), z_s.2⟩
        change (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u_s, v.1)) ∉ K_ext ∧
          (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u_s, v.1)) ∈ U_shell
        rw [heq]; refine ⟨hγ_avoid 1 v, hS1_shell ?_⟩
        rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, _, ⟨(γ 1, v), ⟨hγ_mem 1, trivial⟩, rfl⟩, rfl⟩)
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
        have hnt : ‖t • z_s.1‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht0, hz1, mul_one]
        have hlt1 : ‖u_s + t • z_s.1‖ < 1 := by
          linarith [norm_add_le u_s (t • z_s.1), htt.trans ((min_le_right _ _).trans (min_le_left _ _))]
        have hret : ∀ m, (S1.δ l).1 m < ‖u_s + t • z_s.1 - (S1.C l).u m‖ := fun m => by
          by_cases hmj : m = j
          · subst hmj; rw [show u_s + t • z_s.1 - (S1.C l).u m = ((S1.δ l).1 m + t) • z_s.1 by dsimp only [u_s]; module,
              norm_smul, Real.norm_of_nonneg (by linarith [(S1.C l).size_pos (S1.δ l) m]), hz1, mul_one]; linarith
          · have hne : (Finset.univ.filter (· ≠ j)).Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj⟩⟩
            have hle : m_other ≤ ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m := by
              dsimp only [m_other]; simp only [hne, ↓reduceDIte]
              exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun m => ‖u_s - (S1.C l).u m‖ - (S1.δ l).1 m)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmj⟩))
            have htri := norm_sub_norm_le (u_s - (S1.C l).u m) (-(t • z_s.1))
            rw [sub_neg_eq_add, norm_neg, hnt, show u_s - (S1.C l).u m + t • z_s.1 = u_s + t • z_s.1 - (S1.C l).u m by abel] at htri
            linarith [htt.trans ((min_le_right _ _).trans (min_le_right _ _))]
        refine ⟨fun hK => ?_, hS1_shell ?_⟩
        · have hns := hBase_avoid_noOwn _ hlt1 hret v hK
          rw [← hfix] at hns
          have heq := (hΦ_iff _ v.1 hlt1.le (by linarith [mem_closedBall_zero_iff.mp v.2])).mp hns
          exact hout (heq ▸ Metric.mem_ball_self (by linarith [ownProbe.hδ₀_pos l]))
        · rw [S1.stage1_thickening_eq l]; left
          exact ⟨handleToEuc4 (⟨_, mem_closedBall_zero_iff.mpr hlt1.le⟩, v),
            ⟨(⟨_, mem_closedBall_zero_iff.mpr hlt1.le⟩, v), fun m => (hret m).le, rfl⟩, rfl⟩)
  let u₀ := u_s + t₀ • z_s.1
  have hu₀_out : u₀ ∉ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) :=
    hstrip_out_ball t₀ ht₀0.le (ht₀_le.trans (min_le_left _ _))
  have hu₀_ne : u₀ ≠ (ownProbe.x₀ l).1 := fun he =>
    hu₀_out (he ▸ Metric.mem_ball_self (by linarith [ownProbe.hδ₀_pos l]))
  have hdecomp : ∀ z : Euc4, z = euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) := fun z => by
    ext i; fin_cases i <;> rfl
  have hf_snd : ∀ u v : Euc 2, euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := fun u v => by
    ext i; fin_cases i <;> rfl
  obtain ⟨ε_b, hεb0, hBaseCap⟩ := r2b_stage1_str_base_cap_uncond Qv hLift ownProbe S1 S2_r1 S' l
    Φ ε_max hεmax0 hΦ_snd hΦ_out hΦ_iff hBall_in hpres_A hpres_lt1 hpres_ret
    hUF_open hFstr_cd hFstr_bij hKret_sub hKret_inj hImg_eq hK_cl hU_open hSph_avoid hSph_shell
    (fun u hu hne hret v hK => by
      have hv1 := mem_closedBall_zero_iff.mp v.2
      have hΦ_eq : Φ.toEquiv (euc2ProdToEuc4 (u, v.1)) =
          euc2ProdToEuc4 (euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))), v.1) := by
        have h := hdecomp (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))); rwa [hΦ_snd, hf_snd] at h
      have hns : ((S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv) (euc2ProdToEuc4 (u, v.1)) ∈
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l := by
        change (S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))) ∈ _ at hK ⊢
        rw [hΦ_eq] at hK ⊢
        exact hBase_avoid_noOwn _ ((hpres_lt1 u v.1 hv1).mp hu) ((hpres_ret u v.1 hv1).mp hret) v hK
      exact hne ((hΦ_iff u v.1 hu.le (by linarith)).mp hns))
    (fun u hu hret v => hS1_shell (by
      rw [S1.stage1_thickening_eq l]; left; rw [← hImg_eq]
      exact ⟨_, ⟨(u, v.1), ⟨⟨hu.le, fun m => (hret m).le⟩, v.2⟩, rfl⟩, rfl⟩))
    hu₀_lt1 hu₀_ne hu₀_ret
  obtain ⟨ε_self, hεself0, _, hself⟩ := r2b_stage1_torus_normal_shell_avoids_self Qv hLift S1 l j
  let K_γ : Set Euc4 := (fun p : unitInterval × ClosedD2 => torusThickMap (γ p.1).1.1 (γ p.1).2.1 p.2.1) '' Set.univ
  have hKγ_cpt : IsCompact K_γ := isCompact_univ.image (s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
      (continuous_subtype_val.comp continuous_snd))))
  obtain ⟨r_γ, hrγ0, hrγ_sub⟩ := hKγ_cpt.exists_thickening_subset_open
    (((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
      (hU_open.inter hK_cl.isOpen_compl))
    (by rintro _ ⟨⟨s, v⟩, _, rfl⟩
        have hmod : torusThickMap (γ s).1.1 (γ s).2.1 v.1 ∈ modelPuncturedTorus4D :=
          ⟨(γ s, v), ⟨hγ_mem s, trivial⟩, rfl⟩
        exact ⟨(S1.t l).htor_dom j hmod, hS1_shell (by
          rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, _, hmod, rfl⟩)),
          hγ_avoid s v⟩)
  refine ⟨min (min ε_s ε_b) (min ε_self r_γ), lt_min (lt_min hεs0 hεb0) (lt_min hεself0 hrγ0),
    fun ε hε0 hεle => ?_⟩
  obtain ⟨H_br, hHbr0, hHbr1, hHbr_d, hHbr_s⟩ := hBridge ε hε0 (hεle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨D_b, hDb_bdry, hDb_d, hDb_s⟩ := hBaseCap ε hε0 (hεle.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hε_self : ε ≤ ε_self := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_rγ : ε ≤ r_γ := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
  let H_path : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => (S1.t l).torusMap j (torusThickMap (γ p.1).1.1 (γ p.1).2.1 ((1 + ε) • p.2.1)),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         (((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
           (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
       fun p => (hself (γ p.1) (hγ_mem p.1) p.2 ε hε0 hε_self).1⟩
  obtain ⟨H_all, hHa0, hHa1, hHa_sub⟩ := r2b_homotopy_trans H_path H_br (fun w => (hHbr0 w).symm)
  let γ_in : C(BoundaryS1, M) := ⟨fun w => H_path (0, w),
    H_path.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨D_tor, hDt_b, hDt_s⟩ := swarm_glue_disc_and_boundary_homotopy D_b γ_in H_all
    (fun w => hHa0 w) (fun w => by
      rw [hHa1 w, hHbr1 w, hDb_bdry w]
      change (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u₀, (1 + ε) • w.1)) =
        (S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u₀, (1 + ε) • w.1)))
      rw [hΦ_out u₀ ((1 + ε) • w.1) fun h => hu₀_out h.1])
  have hp_ok : ∀ s w, H_path (s, w) ∈ U_shell ∧ H_path (s, w) ∉ K_ext := fun s w => by
    have hwn := norm_eq_one_of_boundaryS1 w
    have hth : torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1) ∈ Metric.thickening r_γ K_γ :=
      Metric.mem_thickening_iff.mpr ⟨torusThickMap (γ s).1.1 (γ s).2.1 w.1,
        ⟨(s, ⟨w.1, mem_closedBall_zero_iff.mpr hwn.le⟩), trivial, rfl⟩, by
          unfold torusThickMap
          refine (s24c_euc2Prod_dist_le _ _ _ _).trans_lt ?_
          have h0 : dist ((1 + (1 / 4 : ℝ) * ((1 + ε) • w.1) 0) • (γ s).1.1)
              ((1 + (1 / 4 : ℝ) * w.1 0) • (γ s).1.1) ≤ (1 / 4 : ℝ) * ε := by
            rw [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_one_of_boundaryS1, mul_one, Real.norm_eq_abs,
                show (1 + (1 / 4 : ℝ) * ((1 + ε) • w.1) 0) - (1 + (1 / 4 : ℝ) * w.1 0) = (1 / 4) * ε * w.1 0 by
                  simp [PiLp.smul_apply]; ring,
                abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 4) * ε)]
            have hw0 : |w.1 0| ≤ 1 := by simpa [Real.norm_eq_abs, hwn] using PiLp.norm_apply_le w.1 0
            nlinarith
          have h1 : dist ((1 + (1 / 4 : ℝ) * ((1 + ε) • w.1) 1) • (γ s).2.1)
              ((1 + (1 / 4 : ℝ) * w.1 1) • (γ s).2.1) ≤ (1 / 4 : ℝ) * ε := by
            rw [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_one_of_boundaryS1, mul_one, Real.norm_eq_abs,
                show (1 + (1 / 4 : ℝ) * ((1 + ε) • w.1) 1) - (1 + (1 / 4 : ℝ) * w.1 1) = (1 / 4) * ε * w.1 1 by
                  simp [PiLp.smul_apply]; ring,
                abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 4) * ε)]
            have hw1 : |w.1 1| ≤ 1 := by simpa [Real.norm_eq_abs, hwn] using PiLp.norm_apply_le w.1 1
            nlinarith
          linarith⟩
    exact (hrγ_sub hth).2
  refine ⟨D_tor, hDt_b, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
    rcases hDt_s w with ⟨w', hw'⟩ | ⟨p, hEq⟩
    · exact Set.disjoint_left.mp hDb_d ⟨w', hw'⟩ hK
    · rcases hHa_sub ⟨p, rfl⟩ with ⟨⟨s, z⟩, hE⟩ | ⟨q, hE⟩
      · rcases (hE.trans hEq) ▸ hK with hKe | hS1
        · exact (hp_ok s z).2 hKe
        · exact (hself (γ s) (hγ_mem s) z ε hε0 hε_self).2 hS1
      · exact Set.disjoint_left.mp hHbr_d ⟨q, hE.trans hEq⟩ hK
  · rintro _ ⟨w, rfl⟩
    rcases hDt_s w with ⟨w', hw'⟩ | ⟨p, hEq⟩
    · exact hDb_s ⟨w', hw'⟩
    · rcases hHa_sub ⟨p, rfl⟩ with ⟨⟨s, z⟩, hE⟩ | ⟨q, hE⟩
      · exact (hE.trans hEq) ▸ (hp_ok s z).1
      · exact hHbr_s ⟨q, hE.trans hEq⟩

end StraightenedStage1Caps

#print axioms r2b_stage1_str_baseChart
#print axioms r2b_stage1_base_lt1_avoid_obs_noOwnNeck
#print axioms r2b_stage1_str_base_cap_uncond
#print axioms r2b_lift_meridian_cap_radius
#print axioms r2b_stage1_seam_strip_bridge
#print axioms r2b_stage1_str_torus_cap_path_uncond

end Poincare4DModern.Core
