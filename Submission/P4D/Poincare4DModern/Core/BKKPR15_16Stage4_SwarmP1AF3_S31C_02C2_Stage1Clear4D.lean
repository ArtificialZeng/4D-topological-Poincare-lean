import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B4B1_SmoothCoverAndParPush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_02A_StageBCollarAndRawFill4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06B1_VertCorridorKeepClosedEngine4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module S31C_02C2: Obstruction-14-Free, `b_B`-Free Full Stage-1 Clearing
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_02C2_Stage1Clear4D`)

Clears ALL Stage-1 thickenings `⋃ l, (S1.T l).stage.toThickened.thickening` off any continuous
`(1/10) * R`-shell raw Whitney disc `f_raw` (output of `S31C_02A`) inside the `(1/4) * R`-shell while
staying **100% DISJOINT** from:
- ALL of `v0Stage4Obs_noCapBdy Qv` (including own-label `swarmRound2ModelExactNeckAndSlab Qv l`,
  resolving Obstruction 14 via compiled `R2B_05B4A` + `S2BOwnBaseProbe`!),
- ALL of `v6StepDKbB Qv` (`b_B`-free wall pushout via compiled `R2B_05B3B` + `R2B_05B4B1`!), AND
- ALL far Stage-2 bodies `K_s2_far` (bodies not meeting `{dist (r p₀) (r y) < (11/100) * R}`, so every
  Stage-2 body hitting the cleared output `f_s1` satisfies `S32C_05.s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell`!).

Exports:
1. `s31c_trimmed_chart_transverse_pushdown_cap`: zero-gap trimmed-domain chart push-down + meridian
   cap engine clearing all of `Ψ '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))`.
2. `s31c_stage1_clear_retainedBase_one_nobB`: Obstruction-14-free, `b_B`-free clearing of
   `S1.B.swarmRetainedBase S1.ρ l`.
3. `s31c_stage1_clear_torus_one_nobB`: Obstruction-14-free, `b_B`-free clearing of
   `(S1.t l).torusMap j '' modelPuncturedTorus4D` (both `.localFill` and `.parallelTorus`).
4. `s31c_clear_all_stage1_nobB`: full Pass-1 Stage-1 clearing inside the `(1/4) * R`-shell,
   preserving `parabLensBdry2D`, `v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv`, and `K_s2_far`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace unitInterval Classical

private lemma s31c_parabLensBdry2D_subset_parabLens2D : parabLensBdry2D ⊆ parabLens2D := by
  intro p ⟨hp0, hor⟩
  have hsq : p 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0)]
  refine ⟨hp0, ?_, ?_⟩ <;> (rcases hor with h | h <;> linarith)

private lemma s31c_isCompact_parabLensBdry2D : IsCompact parabLensBdry2D := by
  have hp0 : Continuous (fun p : Euc 2 => p 0) := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hp1 : Continuous (fun p : Euc 2 => p 1) := (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  have hcl : IsClosed parabLensBdry2D :=
    (isClosed_le hp0.abs continuous_const).inter
      ((isClosed_eq hp1 ((hp0.pow 2).sub continuous_const)).union
        (isClosed_eq hp1 (continuous_const.sub (hp0.pow 2))))
  exact isCompact_parabLens2D.of_isClosed_subset hcl s31c_parabLensBdry2D_subset_parabLens2D

private lemma s31c_norm_torusThickMap_sub_v (θ φ : BoundaryS1) (v₁ v₂ : Euc 2) :
    ‖torusThickMap θ.1 φ.1 v₁ - torusThickMap θ.1 φ.1 v₂‖ ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖ := by
  have hθ : (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (θ : Euc 2)
    rw [Fin.sum_univ_two, norm_eq_one_of_boundaryS1 θ] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hφ : (φ.1 0) ^ 2 + (φ.1 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (φ : Euc 2)
    rw [Fin.sum_univ_two, norm_eq_one_of_boundaryS1 φ] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hsq : ‖torusThickMap θ.1 φ.1 v₁ - torusThickMap θ.1 φ.1 v₂‖ ^ 2 =
      (1 / 16 : ℝ) * ‖v₁ - v₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp only [torusThickMap, PiLp.sub_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Real.norm_eq_abs, sq_abs]
    calc ((1 + 1 / 4 * v₁ 0) * θ.1 0 - (1 + 1 / 4 * v₂ 0) * θ.1 0) ^ 2 +
          ((1 + 1 / 4 * v₁ 0) * θ.1 1 - (1 + 1 / 4 * v₂ 0) * θ.1 1) ^ 2 +
          ((1 + 1 / 4 * v₁ 1) * φ.1 0 - (1 + 1 / 4 * v₂ 1) * φ.1 0) ^ 2 +
          ((1 + 1 / 4 * v₁ 1) * φ.1 1 - (1 + 1 / 4 * v₂ 1) * φ.1 1) ^ 2
        = (1 / 16 : ℝ) * ((v₁ 0 - v₂ 0) ^ 2 * ((θ.1 0) ^ 2 + (θ.1 1) ^ 2) +
            (v₁ 1 - v₂ 1) ^ 2 * ((φ.1 0) ^ 2 + (φ.1 1) ^ 2)) := by ring
      _ = (1 / 16 : ℝ) * ((v₁ 0 - v₂ 0) ^ 2 + (v₁ 1 - v₂ 1) ^ 2) := by rw [hθ, hφ]; ring
  nlinarith [norm_nonneg (torusThickMap θ.1 φ.1 v₁ - torusThickMap θ.1 φ.1 v₂), norm_nonneg (v₁ - v₂)]

private lemma s31c_isCompact_closedBall_halfLine (x : HalfLine) (R : ℝ) :
    IsCompact (Metric.closedBall x R) := by
  let K_sub : Set HalfLine := {y : HalfLine | y.1 ∈ Set.Icc (0 : ℝ) (x.1 + max R 0)}
  have hK_cpt : IsCompact K_sub := by
    have hEq : K_sub = Subtype.val ⁻¹' Set.Icc (0 : ℝ) (x.1 + max R 0) := rfl
    rw [hEq]
    exact (Topology.IsInducing.subtypeVal'.isCompact_preimage_iff (by
      intro a ha; exact ⟨⟨a, ha.1⟩, rfl⟩)).mpr isCompact_Icc
  refine hK_cpt.of_isClosed_subset Metric.isClosed_closedBall fun y hy => ?_
  have hd : |y.1 - x.1| ≤ R := by simpa [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq] using hy
  exact ⟨y.2, by linarith [(abs_le.mp hd).2, le_max_left R 0]⟩

private lemma s31c_v6StepDKbB_isClosed
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : IsClosed (v6StepDKbB Qv) := by
  have hAtt_cpt : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  refine (Qv.Q.transverse_lf.subset fun m =>
    ((Qv.Q.transverseSurface m).body.basisB_subset _).trans
      (Set.subset_union_left.trans Set.subset_union_left)).isClosed_iUnion fun m => ?_
  exact (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).isEmbedding.continuous).isClosed

/-! ## Section 1: Zero-Gap Trimmed-Chart Transverse Push-Down Engine -/

section TrimmedChartPushDown

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
set_option maxHeartbeats 1200000 in
/-- **Zero-Gap Trimmed-Chart Transverse Push-Down & Meridian Cap
(`s31c_trimmed_chart_transverse_pushdown_cap`)**:
Given compact `A_trim ⊆ A_full` (`A_trim.Nonempty`) where `f` ALREADY avoids
`Ψ '' (euc2ProdToEuc4 '' ((A_full \ A_trim) ×ˢ ClosedD2))` and hits `Ψ '' (euc2ProdToEuc4 '' (A_trim ×ˢ {0}))`
transversely inside `interior A_trim`, pushes `f` radially off ALL of
`Ψ '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))` using `R2B_03B.r2b_chart_radial_pushout_box`
with **ZERO** gap between `A_trim` and `A_full \ A_trim`! -/
theorem s31c_trimmed_chart_transverse_pushdown_cap
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : ∀ z ∈ U_Ψ, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z))
    {A_full A_trim : Set (Euc 2)}
    (hAfull_cpt : IsCompact A_full) (hAtrim_cpt : IsCompact A_trim)
    (hAtrim_ne : A_trim.Nonempty) (hAtrim_sub : A_trim ⊆ A_full)
    {δ_u ε : ℝ} (hδu0 : 0 < δ_u) (hε0 : 0 < ε)
    (hFull_sub : euc2ProdToEuc4 '' (A_full ×ˢ Metric.closedBall (0 : Euc 2) 1) ∪
        euc2ProdToEuc4 '' (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ U_Ψ)
    (hFull_inj : Set.InjOn Ψ (euc2ProdToEuc4 '' (A_full ×ˢ Metric.closedBall (0 : Euc 2) 1) ∪
        euc2ProdToEuc4 '' (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    {K_avoid U_shell : Set M}
    (hf_avoid : Disjoint (f '' parabLens2D) K_avoid)
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hNtrim_avoid : Disjoint (Ψ '' (euc2ProdToEuc4 ''
        (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_avoid)
    (hNtrim_shell : Ψ '' (euc2ProdToEuc4 ''
        (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell)
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D)
      (Ψ '' (euc2ProdToEuc4 '' (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))))
    (hf_noOut : ∀ p ∈ parabLens2D, ∀ u ∈ A_full, u ∉ A_trim → ∀ v : ClosedD2,
      f p ≠ Ψ (euc2ProdToEuc4 (u, v.1)))
    (hHit_intA : ∀ p ∈ parabLens2D, ∀ x ∈ A_trim, f p = Ψ (euc2ProdToEuc4 (x, 0)) → x ∈ interior A_trim)
    (hHit_tr : ∀ p ∈ parabLens2D, ∀ x ∈ A_trim, f p = Ψ (euc2ProdToEuc4 (x, 0)) →
      IsManifoldTransverseAt 4 (fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) f x p)
    (hCap : ∀ x ∈ interior A_trim,
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = Ψ (euc2ProdToEuc4 (x, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) ∧
        Set.range D_mer ⊆ U_shell) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) ∧
      f' '' parabLens2D ⊆ U_shell := by
  classical
  let K_full4 : Set Euc4 := euc2ProdToEuc4 '' (A_full ×ˢ Metric.closedBall (0 : Euc 2) 1)
  let N_trim : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hNtrim_sub : N_trim ⊆ U_Ψ := subset_union_right.trans hFull_sub
  have hNtrim_inj : Set.InjOn Ψ N_trim := hFull_inj.mono subset_union_right
  have hAtrim_sub_cth : A_trim ⊆ Metric.cthickening δ_u A_trim := Metric.self_subset_cthickening A_trim
  have hmem_Ntrim : ∀ u ∈ A_trim, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε → euc2ProdToEuc4 (u, v) ∈ N_trim :=
    fun u hu v hv => ⟨(u, v), ⟨hAtrim_sub_cth hu, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
  have hA0_sub : euc2ProdToEuc4 '' (A_trim ×ˢ ({(0 : Euc 2)} : Set (Euc 2))) ⊆ N_trim := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, rfl⟩, rfl⟩; exact hmem_Ntrim u hu 0 (by simp; linarith)
  have hf_cont : ContinuousOn f parabLens2D := hf_cd.continuousOn.mono hLens_Uf
  let S_hit : Set (Euc 2) := {p ∈ parabLens2D | ∃ x ∈ A_trim, f p = Ψ (euc2ProdToEuc4 (x, 0))}
  have hShit_int : S_hit ⊆ parabLensInt2D := by
    intro p ⟨hpL, x, hxA, hfx⟩
    by_cases hbd : p ∈ parabLensBdry2D
    · exfalso
      exact Set.disjoint_left.mp hf_bdry_miss ⟨p, hbd, rfl⟩
        ⟨euc2ProdToEuc4 (x, 0), hmem_Ntrim x hxA 0 (by simp; linarith), hfx.symm⟩
    · refine ⟨lt_of_le_of_ne hpL.1 ?_, lt_of_le_of_ne hpL.2.1 ?_, lt_of_le_of_ne hpL.2.2 ?_⟩
      · intro habs
        have hsq : p 0 ^ 2 = 1 := by have := congrArg (· ^ 2) habs; simpa [sq_abs] using this
        exact hbd ⟨hpL.1, Or.inl (by linarith [hpL.2.1, hpL.2.2])⟩
      · intro hlow; exact hbd ⟨hpL.1, Or.inl hlow.symm⟩
      · intro hhi; exact hbd ⟨hpL.1, Or.inr hhi⟩
  have hShit_cl : IsClosed S_hit := by
    have hA0_cpt : IsCompact (euc2ProdToEuc4 '' (A_trim ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) :=
      (hAtrim_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
    have hCore_cl : IsClosed (Ψ '' (euc2ProdToEuc4 '' (A_trim ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) :=
      (hA0_cpt.image_of_continuousOn (hΨ_cd.continuousOn.mono (hA0_sub.trans hNtrim_sub))).isClosed
    have hEq : S_hit = parabLens2D ∩ f ⁻¹' (Ψ '' (euc2ProdToEuc4 '' (A_trim ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) := by
      ext p; simp only [S_hit, mem_inter_iff, mem_preimage, mem_image, mem_prod, mem_singleton_iff]
      constructor
      · rintro ⟨hp, x, hxA, hfx⟩; exact ⟨hp, euc2ProdToEuc4 (x, 0), ⟨(x, 0), ⟨hxA, rfl⟩, rfl⟩, hfx.symm⟩
      · rintro ⟨hp, _, ⟨⟨x, v⟩, ⟨hxA, rfl⟩, rfl⟩, hfx⟩; exact ⟨hp, x, hxA, hfx.symm⟩
    rw [hEq]
    exact hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hCore_cl
  have hShit_cpt : IsCompact S_hit := isCompact_parabLens2D.of_isClosed_subset hShit_cl fun _ h => h.1
  have hShit_iso : ∀ p ∈ S_hit, ∃ ρ > 0, Metric.ball p ρ ∩ S_hit ⊆ {p} := by
    intro p ⟨hpL, x, hxA, hfx⟩
    have hpInt := hShit_int ⟨hpL, x, hxA, hfx⟩
    have hxInt := hHit_intA p hpL x hxA hfx
    obtain ⟨rU, hrU0, hrUsub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D p hpInt
    obtain ⟨ρ, r₀, _, _, hρ0, _, _, hr₀1, _, _, _, huniq⟩ :=
      r2b_transverse_hit_to_meridian_circle hUΨ_open
        (hNtrim_sub (hmem_Ntrim x hxA 0 (by simp; linarith))) hΨ_cd
        (hΨ_bij _ (hNtrim_sub (hmem_Ntrim x hxA 0 (by simp; linarith))))
        hUf_open (hLens_Uf hpL) hf_cd hfx (hHit_tr p hpL x hxA hfx)
        isOpen_interior hxInt (half_pos hrU0) (show (0 : ℝ) < 1 / 2 by norm_num)
        (fun q hq => hLens_Uf (parabLensInt2D_subset_parabLens2D (hrUsub (lt_of_le_of_lt hq (half_lt_self hrU0)))))
        (fun u hu v hv => hNtrim_sub (hmem_Ntrim u (interior_subset hu) v (by linarith)))
    refine ⟨ρ, hρ0, fun q ⟨hqB, _, x', hx'A, hfq⟩ => ?_⟩
    by_contra hne
    obtain ⟨u, hu, v, hv0, hvr, hfqu⟩ := huniq q (Metric.ball_subset_closedBall hqB) hne
    have hEq := hNtrim_inj (hmem_Ntrim x' hx'A 0 (by simp; linarith))
      (hmem_Ntrim u (interior_subset hu) v (by linarith)) (hfq.symm.trans hfqu)
    have hvEq : (0 : Euc 2) = v := by
      have := congrArg euc4SndCLM hEq
      simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    rw [← hvEq, norm_zero] at hv0; exact lt_irrefl 0 hv0
  have hShit_fin : S_hit.Finite := by
    choose ρ hρ0 hρiso using hShit_iso
    obtain ⟨t, ht_sub, ht_cov⟩ := hShit_cpt.elim_nhds_subcover (fun p => if h : p ∈ S_hit then Metric.ball p (ρ p h) else ∅)
      (fun p hp => by simp only [hp, ↓reduceDIte]; exact Metric.ball_mem_nhds p (hρ0 p hp))
    refine (t.finite_toSet).subset fun q hq => ?_
    obtain ⟨p, hpt, hqp⟩ := Set.mem_iUnion₂.mp (ht_cov hq)
    have hpS : p ∈ S_hit := ht_sub p hpt
    simp only [hpS, ↓reduceDIte] at hqp
    have : q = p := hρiso p hpS ⟨hqp, hq⟩
    rwa [this]
  -- Enumerate `S_hit` as `p_hit : Fin N → Euc 2` with `x_hit : Fin N → Euc 2`:
  let N : ℕ := hShit_fin.toFinset.card
  let eFin : Fin N ≃ hShit_fin.toFinset := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let p_hit : Fin N → Euc 2 := fun a => (eFin a).1
  have hp_mem : ∀ a : Fin N, p_hit a ∈ S_hit := fun a => hShit_fin.mem_toFinset.mp (eFin a).2
  have hp_inj : Function.Injective p_hit := fun a b hab => eFin.injective (Subtype.ext hab)
  have hp_cov : ∀ p ∈ S_hit, ∃ a : Fin N, p_hit a = p := fun p hp =>
    ⟨eFin.symm ⟨p, hShit_fin.mem_toFinset.mpr hp⟩, congrArg Subtype.val (eFin.apply_symm_apply _)⟩
  choose x_hit hx_mem hx_eq using fun a => (hp_mem a).2
  have hx_int : ∀ a : Fin N, x_hit a ∈ interior A_trim := fun a => hHit_intA (p_hit a) (hp_mem a).1 (x_hit a) (hx_mem a) (hx_eq a)
  -- Pairwise-disjoint meridian-circle neighborhoods around each hit `p_hit a`:
  have hRad_ex : ∀ a : Fin N, ∃ r_a > 0, Metric.closedBall (p_hit a) r_a ⊆ parabLensInt2D ∧
      ∀ b : Fin N, b ≠ a → r_a < dist (p_hit a) (p_hit b) / 3 := fun a => by
    obtain ⟨r₁, hr₁0, hr₁_sub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D (p_hit a) (hShit_int (hp_mem a))
    by_cases hne : (Finset.univ.filter (· ≠ a)).Nonempty
    · let d_min : ℝ := ((Finset.univ.filter (· ≠ a)).image fun b => dist (p_hit a) (p_hit b)).min' (hne.image _)
      have hd0 : 0 < d_min := by
        rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨b, hbF, rfl⟩
        exact dist_pos.mpr fun h => (Finset.mem_filter.mp hbF).2 (hp_inj h.symm)
      refine ⟨min (r₁ / 2) (d_min / 4), lt_min (half_pos hr₁0) (by positivity),
        (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁0))).trans hr₁_sub, fun b hba => ?_⟩
      have hle : d_min ≤ dist (p_hit a) (p_hit b) :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hba⟩))
      have : min (r₁ / 2) (d_min / 4) ≤ d_min / 4 := min_le_right _ _
      linarith
    · refine ⟨r₁ / 2, half_pos hr₁0, (Metric.closedBall_subset_ball (half_lt_self hr₁0)).trans hr₁_sub, fun b hba =>
        False.elim (hne ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hba⟩⟩)⟩
  choose r_lim hr_lim0 hr_lim_int hr_lim_sep using hRad_ex
  have hHit_data : ∀ a : Fin N, ∃ (ρ r₀ : ℝ) (sgn : Bool) (H : C(unitInterval × BoundaryS1, M)),
      0 < ρ ∧ ρ < r_lim a ∧ 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧
      (∀ z : BoundaryS1, H (0, z) = f (p_hit a + ρ • z.1)) ∧
      (∀ z : BoundaryS1, H (1, z) = Ψ (euc2ProdToEuc4 (x_hit a, r₀ • (if sgn then z else r2bReflS1 z).1))) ∧
      (∀ (t : unitInterval) (z : BoundaryS1),
        ∃ u ∈ interior A_trim, ∃ v : Euc 2, 0 < ‖v‖ ∧ ‖v‖ ≤ r₀ ∧ H (t, z) = Ψ (euc2ProdToEuc4 (u, v))) := fun a => by
    obtain ⟨ρ, r₀, sgn, H, hρ0, hρl, hr0, hr1, hH0, hH1, hHimg, _⟩ :=
      r2b_transverse_hit_to_meridian_circle hUΨ_open
        (hNtrim_sub (hmem_Ntrim (x_hit a) (hx_mem a) 0 (by simp; linarith))) hΨ_cd
        (hΨ_bij _ (hNtrim_sub (hmem_Ntrim (x_hit a) (hx_mem a) 0 (by simp; linarith))))
        hUf_open (hLens_Uf (hp_mem a).1) hf_cd (hx_eq a) (hHit_tr (p_hit a) (hp_mem a).1 (x_hit a) (hx_mem a) (hx_eq a))
        isOpen_interior (hx_int a) (hr_lim0 a) (show (0 : ℝ) < 1 / 2 by norm_num)
        ((hr_lim_int a).trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf))
        (fun u hu v hv => hNtrim_sub (hmem_Ntrim u (interior_subset hu) v (by linarith)))
    exact ⟨ρ, r₀, sgn, H, hρ0, hρl, hr0, hr1, hH0, hH1, hHimg⟩
  choose ρ r₀ sgn H hρ0 hρ_lt hr₀0 hr₀_le hH0 hH1 hHimg using hHit_data
  have hBall_pw : Pairwise fun a b : Fin N => Disjoint (Metric.closedBall (p_hit a) (ρ a)) (Metric.closedBall (p_hit b) (ρ b)) := by
    intro a b hab
    rw [Set.disjoint_left]; intro q hqa hqb
    have h1 := dist_triangle (p_hit a) q (p_hit b)
    have hqa' : dist (p_hit a) q ≤ ρ a := by rw [dist_comm]; exact Metric.mem_closedBall.mp hqa
    have hqb' : dist q (p_hit b) ≤ ρ b := Metric.mem_closedBall.mp hqb
    have hs1 := hr_lim_sep a b hab.symm
    have hs2 := hr_lim_sep b a hab; rw [dist_comm] at hs2
    linarith [hρ0 a, hρ_lt a, hρ_lt b]
  -- Extract uniform `r_lo ∈ (0, 1)` below `‖v‖` on `f '' K_out ∪ ⋃ a, Set.range (H a)`:
  let K_out : Set (Euc 2) := parabLens2D \ ⋃ a : Fin N, Metric.ball (p_hit a) (ρ a)
  have hKout_cpt : IsCompact K_out :=
    isCompact_parabLens2D.diff (isOpen_iUnion fun a => Metric.isOpen_ball)
  let K_chk : Set M := f '' K_out ∪ ⋃ a : Fin N, Set.range (H a)
  have hKchk_cpt : IsCompact K_chk :=
    (hKout_cpt.image_of_continuousOn (hf_cont.mono Set.sdiff_subset)).union
      (isCompact_iUnion fun a => isCompact_range (H a).continuous)
  have hKchk_miss_core : Disjoint K_chk (Ψ '' (euc2ProdToEuc4 '' (A_trim ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) := by
    rw [Set.disjoint_left]; rintro y (⟨p, hpK, rfl⟩ | hH) ⟨_, ⟨⟨x, v⟩, ⟨hxA, rfl⟩, rfl⟩, hEq⟩
    · obtain ⟨a, ha⟩ := hp_cov p ⟨hpK.1, x, hxA, hEq.symm⟩
      exact hpK.2 (Set.mem_iUnion.mpr ⟨a, ha ▸ Metric.mem_ball_self (hρ0 a)⟩)
    · rcases Set.mem_iUnion.mp hH with ⟨a, ⟨⟨t, z⟩, rfl⟩⟩
      obtain ⟨u, hu, v, hv0, hv_le, hHu⟩ := hHimg a t z
      have hze := hNtrim_inj (hmem_Ntrim u (interior_subset hu) v (by linarith [hr₀_le a]))
        (hmem_Ntrim x hxA 0 (by simp; linarith)) (hHu.symm.trans hEq.symm)
      have hv0eq : v = 0 := by
        have := congrArg euc4SndCLM hze; simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [hv0eq, norm_zero] at hv0; exact lt_irrefl 0 hv0
  have hA0_cpt : IsCompact (euc2ProdToEuc4 '' (A_trim ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) :=
    (hAtrim_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r_th, hrth0, hrth_sub⟩ := hA0_cpt.exists_thickening_subset_open
    (hΨ_cd.continuousOn.isOpen_inter_preimage hUΨ_open hKchk_cpt.isClosed.isOpen_compl)
    (fun z hz => ⟨hNtrim_sub (hA0_sub hz), fun hm => Set.disjoint_left.mp hKchk_miss_core hm ⟨z, hz, rfl⟩⟩)
  let r_lo : ℝ := min (r_th / 2) (1 / 2)
  have hrlo0 : 0 < r_lo := lt_min (half_pos hrth0) (by norm_num)
  have hrlo1 : r_lo < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hrlo_disj : ∀ u ∈ A_trim, ∀ v : Euc 2, ‖v‖ < r_lo → Ψ (euc2ProdToEuc4 (u, v)) ∉ K_chk := by
    intro u hu v hv
    have hmem : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_th (euc2ProdToEuc4 '' (A_trim ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
      have hsq : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u, 0)) = ‖v‖ := by
        rw [dist_eq_norm]
        have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, v) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub]
        have hn2 : ‖euc2ProdToEuc4 (0, v)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4]
        nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v)), norm_nonneg v]
      rw [hsq]; linarith [min_le_left (r_th / 2) (1 / 2 : ℝ)]
    exact (hrth_sub hmem).2
  -- Build radial pushout `P` on `A_trim` via `R2B_03B.r2b_chart_radial_pushout_box`:
  let B_box : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.cthickening δ_u A_trim ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
  have hBbox_sub_N : B_box ⊆ N_trim := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, _, hv2⟩, rfl⟩; exact ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
  obtain ⟨P, hP_out, hP_push, hP_box, _⟩ :=
    r2b_chart_radial_pushout_box hUΨ_open hΨ_cd hΨ_bij hAtrim_cpt hAtrim_ne
      hδu0 hrlo0 hrlo1 hε0 hNtrim_sub hNtrim_inj
  -- Glue each meridian cap `D_patch a` onto `P ∘ H a`:
  have hPatch : ∀ a : Fin N, ∃ D_p : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_p (boundaryS1ToD2 z) = P (f (p_hit a + ρ a • z.1))) ∧
      Disjoint (Set.range D_p) (K_avoid ∪ Ψ '' K_full4) ∧
      Set.range D_p ⊆ U_shell := fun a => by
    obtain ⟨D_mer, hDm_b, hDm_d, hDm_s⟩ := hCap (x_hit a) (hx_int a)
    let PH : C(unitInterval × BoundaryS1, M) := P.comp (H a)
    have hPH_props : ∀ (t : unitInterval) (z : BoundaryS1),
        PH (t, z) ∉ K_avoid ∧ PH (t, z) ∉ Ψ '' K_full4 ∧ PH (t, z) ∈ U_shell := fun t z => by
      obtain ⟨u, hu, v, _, hvle, hHu⟩ := hHimg a t z
      have hge : r_lo ≤ ‖v‖ := by
        by_contra hlt; push Not at hlt
        exact hrlo_disj u (interior_subset hu) v hlt (Or.inr (Set.mem_iUnion.mpr ⟨a, ⟨(t, z), hHu⟩⟩))
      have hEq := hP_push u (interior_subset hu) v hge (by linarith [hr₀_le a])
      have hEq' : PH (t, z) = Ψ (euc2ProdToEuc4 (u, ((1 + ε) / ‖v‖) • v)) := by
        change P (H a (t, z)) = _; rw [hHu, hEq]
      have hvn : ‖((1 + ε) / ‖v‖) • v‖ = 1 + ε := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)), div_mul_cancel₀ _ (by linarith)]
      have hmemN : euc2ProdToEuc4 (u, ((1 + ε) / ‖v‖) • v) ∈ N_trim :=
        hmem_Ntrim u (interior_subset hu) _ (by rw [hvn]; linarith)
      refine ⟨by rw [hEq']; exact Set.disjoint_left.mp hNtrim_avoid ⟨_, hmemN, rfl⟩, ?_,
        by rw [hEq']; exact hNtrim_shell ⟨_, hmemN, rfl⟩⟩
      rw [hEq']; rintro ⟨w, hwF, hEw⟩
      have hze := hFull_inj (Or.inr hmemN) (Or.inl hwF) hEw.symm
      rcases hwF with ⟨⟨_, v₂⟩, ⟨_, hv₂⟩, rfl⟩
      have hveq : ((1 + ε) / ‖v‖) • v = v₂ := by
        have := congrArg euc4SndCLM hze; simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      linarith [hveq ▸ mem_closedBall_zero_iff.mp hv₂]
    have hPH1 : ∀ z : BoundaryS1,
        PH (1, z) = Ψ (euc2ProdToEuc4 (x_hit a, (1 + ε) • (if sgn a then z else r2bReflS1 z).1)) := fun z => by
      let w : BoundaryS1 := if sgn a then z else r2bReflS1 z
      have hwn : ‖w.1‖ = 1 := norm_eq_one_of_boundaryS1 w
      have hge : r_lo ≤ ‖r₀ a • w.1‖ := by
        by_contra hlt; push Not at hlt
        exact hrlo_disj (x_hit a) (hx_mem a) (r₀ a • w.1) hlt (Or.inr (Set.mem_iUnion.mpr ⟨a, ⟨(1, z), hH1 a z⟩⟩))
      have hnorm : ‖r₀ a • w.1‖ = r₀ a := by rw [norm_smul, Real.norm_of_nonneg (hr₀0 a).le, hwn, mul_one]
      change P (H a (1, z)) = _
      rw [hH1 a z, hP_push (x_hit a) (hx_mem a) (r₀ a • w.1) hge (by rw [hnorm]; linarith [hr₀_le a]),
        hnorm, smul_smul, div_mul_cancel₀ _ (hr₀0 a).ne']
    obtain ⟨D_p, hDp_b, hDp_sub⟩ := r2b_transverse_hit_meridian_cap_glue
      (Ψ := Ψ) (x₀ := x_hit a) (r₀ := 1 + ε) (sgn := sgn a) (f := P ∘ f) PH
      (fun z => by change P (H a (0, z)) = P (f (p_hit a + ρ a • z.1)); rw [hH0 a z]) hPH1 D_mer hDm_b
    refine ⟨D_p, hDp_b, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro y hy hBad
      rcases hDp_sub hy with hD | ⟨⟨t, z⟩, rfl⟩
      · exact Set.disjoint_left.mp hDm_d hD hBad
      · exact hBad.elim (hPH_props t z).1 (hPH_props t z).2.1
    · intro y hy; rcases hDp_sub hy with hD | ⟨⟨t, z⟩, rfl⟩
      · exact hDm_s hD
      · exact (hPH_props t z).2.2
  choose D_patch hDp_bdry hDp_disj hDp_shell using hPatch
  -- Simultaneous cut-and-cap on `P ∘ f`:
  obtain ⟨f', hf'_cont, _, hf'_bdry, hf'_sub⟩ := s32c_parabLens_cut_and_cap_many
    (P.continuous.comp_continuousOn hf_cont) hρ0
    (fun a => (Metric.closedBall_subset_closedBall (hρ_lt a).le).trans (hr_lim_int a))
    hBall_pw D_patch hDp_bdry
  refine ⟨f', hf'_cont, ?_, ?_, ?_⟩
  · intro p hpB
    rw [hf'_bdry p hpB]
    exact hP_out (f p) fun hm => Set.disjoint_left.mp hf_bdry_miss ⟨p, hpB, rfl⟩ (Set.image_mono hBbox_sub_N hm)
  · rw [Set.disjoint_left]; intro y hyf' hBad
    rcases hf'_sub hyf' with ⟨p, hpK, rfl⟩ | hD
    · change P (f p) ∈ _ at hBad
      rcases hBad with hA | hF
      · by_cases hB : f p ∈ Ψ '' B_box
        · rcases hB with ⟨z, hzB, hzeq⟩
          obtain ⟨t, _, htzB, hPeq⟩ := hP_box z hzB
          rw [← hzeq, hPeq] at hA
          exact Set.disjoint_left.mp hNtrim_avoid ⟨_, hBbox_sub_N htzB, rfl⟩ hA
        · rw [hP_out (f p) hB] at hA
          exact Set.disjoint_left.mp hf_avoid ⟨p, hpK.1, rfl⟩ hA
      · -- Zero-gap proof that `P (f p) ∉ Ψ '' K_full4` for `p ∈ K_out`:
        rcases hF with ⟨_, ⟨⟨u', v'⟩, ⟨hu'F, hv'1⟩, rfl⟩, hEq⟩
        by_cases hB : f p ∈ Ψ '' B_box
        · rcases hB with ⟨z, hzB, hzeq⟩
          obtain ⟨t, ht1, htzB, hPeq⟩ := hP_box z hzB
          rw [← hzeq, hPeq] at hEq
          have hze := hFull_inj (Or.inr (hBbox_sub_N htzB))
            (Or.inl ⟨(u', v'), ⟨hu'F, hv'1⟩, rfl⟩) hEq.symm
          rcases hzB with ⟨⟨u, v⟩, ⟨huC, hvlo, hvhi⟩, rfl⟩
          have hu_eq : u = u' := by
            have := congrArg euc4FstCLM hze; simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
          have hv_eq : t • v = v' := by
            have := congrArg euc4SndCLM hze; simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
          have hv1 : ‖v‖ ≤ 1 := by
            have h1 : t * ‖v‖ = ‖v'‖ := by
              rw [← hv_eq, norm_smul, Real.norm_of_nonneg (by linarith)]
            nlinarith [mem_closedBall_zero_iff.mp hv'1, norm_nonneg v]
          have hu_trim : u ∈ A_trim := by
            by_contra hnot
            exact hf_noOut p hpK.1 u (hu_eq ▸ hu'F) hnot ⟨v, mem_closedBall_zero_iff.mpr hv1⟩ hzeq.symm
          have hv_ge : r_lo ≤ ‖v‖ := by
            by_contra hlt; push Not at hlt
            exact hrlo_disj u hu_trim v hlt (Or.inl ⟨p, hpK, hzeq.symm⟩)
          have hP2 := hP_push u hu_trim v hv_ge (by linarith)
          rw [hPeq] at hP2
          have hze2 := hFull_inj (Or.inr (hBbox_sub_N htzB))
            (Or.inr (hmem_Ntrim u hu_trim (((1 + ε) / ‖v‖) • v) (by
              rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
                div_mul_cancel₀ _ (by linarith)]; linarith))) hP2
          have hvn2 : ‖t • v‖ = 1 + ε := by
            have hsn := congrArg (fun q => ‖euc4SndCLM q‖) hze2
            rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hsn
            change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, t • v))).2‖ =
              ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, ((1 + ε) / ‖v‖) • v))).2‖ at hsn
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hsn
            rw [hsn, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
              div_mul_cancel₀ _ (by linarith)]
          rw [hv_eq] at hvn2; linarith [mem_closedBall_zero_iff.mp hv'1]
        · rw [hP_out (f p) hB] at hEq
          have hu'_trim : u' ∈ A_trim := by
            by_contra hnot
            exact hf_noOut p hpK.1 u' hu'F hnot ⟨v', hv'1⟩ hEq.symm
          have hv'_ge : r_lo ≤ ‖v'‖ := by
            by_contra hlt; push Not at hlt
            exact hrlo_disj u' hu'_trim v' hlt (Or.inl ⟨p, hpK, hEq.symm⟩)
          exact hB ⟨euc2ProdToEuc4 (u', v'), ⟨(u', v'),
            ⟨hAtrim_sub_cth hu'_trim, by linarith, by linarith [mem_closedBall_zero_iff.mp hv'1]⟩, rfl⟩, hEq⟩
    · rcases Set.mem_iUnion.mp hD with ⟨a, ha⟩
      exact Set.disjoint_left.mp (hDp_disj a) ha hBad
  · intro y hyf'
    rcases hf'_sub hyf' with ⟨p, hpK, rfl⟩ | hD
    · change P (f p) ∈ U_shell
      by_cases hB : f p ∈ Ψ '' B_box
      · rcases hB with ⟨z, hzB, hzeq⟩
        obtain ⟨_, _, htzB, hPeq⟩ := hP_box z hzB
        rw [← hzeq, hPeq]; exact hNtrim_shell ⟨_, hBbox_sub_N htzB, rfl⟩
      · rw [hP_out (f p) hB]; exact hf_shell ⟨p, hpK.1, rfl⟩
    · rcases Set.mem_iUnion.mp hD with ⟨a, ha⟩
      exact hDp_shell a ha

end TrimmedChartPushDown

/-! ## Section 2: Obstruction-14-Free, `b_B`-Free Single-Label Stage-1 Base & Torus Clearing -/

section SingleStage1Clear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every Stage-1 torus `(S1.t l).torusMap j '' modelPuncturedTorus4D` avoids `v0Stage4Obs_noCapBdy Qv`. -/
lemma s31c_stage1_torus_avoid_obs_noCapBdy
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) (v0Stage4Obs_noCapBdy Qv) := by
  rw [Set.disjoint_left]; intro y hy hObs
  have hyS1 : y ∈ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  rcases hObs with (hW | hCol) | hNS
  · exact Set.disjoint_left.mp ((S1.t l).htor_K j) hy hW
  · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
    by_cases hml : m = l
    · subst hml; exact Set.disjoint_left.mp (S1.torus_own_collar m j) hy hm
    · exact Set.disjoint_left.mp (S1.torus_foreign_collar l m (Ne.symm hml) j) hy (Set.image_subset_range _ _ hm)
  · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
    exact Set.disjoint_left.mp (hTorNS m l j) hy hm

/-- Helper: `S1.B.swarmRetainedBase S1.ρ l` is compact (and hence closed). -/
lemma s31c_retainedBase_isCompact
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    IsCompact (S1.B.swarmRetainedBase S1.ρ l) := by
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  have hKeq := r2b_stage1_Kret_eq Qv hLift S1 l
  have hKret_cpt : IsCompact (euc2ProdToEuc4 ''
      ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ×ˢ
        Metric.closedBall (0 : Euc 2) 1)) :=
    ((r2b_stage1_Aret_isCompact Qv hLift S1 l).prod (isCompact_closedBall (0 : Euc 2) 1)).image
      euc2ProdToEuc4CLM.continuous
  have hEq : S1.B.swarmRetainedBase S1.ρ l =
      (S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 ''
        ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ×ˢ
          Metric.closedBall (0 : Euc 2) 1)) := by
    rw [hKeq]; rfl
  rw [hEq]
  exact hKret_cpt.image_of_continuousOn (hOK.2.1.continuousOn.mono (hKeq ▸ hOK.2.2.2.1))

/-- Helper: every Stage-1 torus `(S1.t l).torusMap j '' modelPuncturedTorus4D` is compact. -/
lemma s31c_stage1_torus_isCompact
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    IsCompact ((S1.t l).torusMap j '' modelPuncturedTorus4D) :=
  s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
    (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))

set_option maxHeartbeats 1800000 in
/-- **Obstruction-14-Free, `b_B`-Free Stage-1 Retained-Base Clearing (`s31c_stage1_clear_retainedBase_one_nobB`)**:
Clears `S1.B.swarmRetainedBase S1.ρ l` off continuous `f` on `parabLens2D` inside the `(1/4) * R`-shell,
preserving `K_cur` (which contains ALL of `v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv`!). -/
theorem s31c_stage1_clear_retainedBase_one_nobB
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W3.toV2.M_B)
    (l : Qv.Q.S.κ)
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    {K_cur : Set M} (hKcur_cl : IsClosed K_cur)
    (hObs_sub : v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ⊆ K_cur)
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (K_cur ∪ (S1.T l).stage.toThickened.thickening))
    (hSph_disj : Disjoint (Set.range (S'.sphere l).core) K_cur)
    (hSph_shell : Set.range (S'.sphere l).core ⊆
      {y : M | dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)})
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)})
    (hBase_onlyObs : ∀ y ∈ S1.B.swarmRetainedBase S1.ρ l, y ∈ K_cur →
      y ∈ (Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf ∨
      y ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D) K_cur)
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f p)) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D) (K_cur ∪ S1.B.swarmRetainedBase S1.ρ l) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f' p)) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) := by
  classical
  let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
  let U_s1 : Set M := {y : M | dist (r p₀) (r y) < (1 / 4 : ℝ) * R}
  have hUs1_open : IsOpen U_s1 := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
  have hAret_cpt : IsCompact A_ret := r2b_stage1_Aret_isCompact Qv hLift S1 l
  obtain ⟨Φ, ε_max, hεmax0, hεmax_le, hΦ_snd, hΦ_out, hΦ_iff, hBall_in, hpres_A, hpres_lt1, hpres_ret,
    hKret_eq_img, hUF_open, hFstr_cd, hFstr_bij, hKret_sub, hKret_inj, hImg_eq⟩ :=
    r2b_stage1_str_baseChart Qv hLift ownProbe S1 hS1_own l
  let F_str : Euc4 → M := (S1.B.base l).F (S1.ρ l) ∘ Φ.toEquiv
  let UF_str : Set Euc4 := Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l)
  -- Check that `F_str(u, v) ∈ K_cur` ONLY at `‖u‖ = 1 ∨ u = (ownProbe.x₀ l).1`:
  have hFstr_avoid_pt : ∀ u ∈ A_ret, ‖u‖ < 1 → u ≠ (ownProbe.x₀ l).1 → ∀ v : ClosedD2,
      F_str (euc2ProdToEuc4 (u, v.1)) ∉ K_cur := fun u hu hlt1 hne v hK => by
    have hy_ret : F_str (euc2ProdToEuc4 (u, v.1)) ∈ S1.B.swarmRetainedBase S1.ρ l := by
      rw [← hImg_eq]; exact ⟨_, ⟨(u, v.1), ⟨hu, v.2⟩, rfl⟩, rfl⟩
    rcases hBase_onlyObs _ hy_ret hK with hCol | hNS
    · have hv1 := mem_closedBall_zero_iff.mp v.2
      have hdecomp : Φ.toEquiv (euc2ProdToEuc4 (u, v.1)) =
          euc2ProdToEuc4 (euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))), v.1) := by
        have hsnd : euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))) = v.1 := by
          rw [hΦ_snd]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        ext i; fin_cases i
        · simp [euc2ProdToEuc4, euc4FstCLM, euc4ToEuc2Prod]
        · simp [euc2ProdToEuc4, euc4FstCLM, euc4ToEuc2Prod]
        · exact congrArg (fun x : Euc 2 => x 0) hsnd
        · exact congrArg (fun x : Euc 2 => x 1) hsnd
      have hlt1' := (hpres_lt1 u v.1 hv1).mp hlt1
      have hret' := (hpres_A u v.1 hv1).mp hu
      have hno := (r2b_stage1_base_lt1_avoid_obs_noOwnNeck Qv hLift S1 S2_r1 W3.toV2 l hlt1' hret'.2 v).2.1 l
      change (S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))) ∈ _ at hCol
      rw [hdecomp] at hCol; exact hno hCol
    · exact hne ((hΦ_iff u v.1 hlt1.le (by linarith [mem_closedBall_zero_iff.mp v.2])).mp hNS)
  -- Also check `F_str(u, v) ∈ K_cur` for EVERY `u ∈ A_ret` with `‖u‖ = 1 ∨ u = x₀ l` and `v : ClosedD2`:
  have hBad_in_Kcur : ∀ u ∈ A_ret, (‖u‖ = 1 ∨ u = (ownProbe.x₀ l).1) → ∀ v : ClosedD2,
      F_str (euc2ProdToEuc4 (u, v.1)) ∈ K_cur := fun u hu hor v => by
    apply hObs_sub; left
    rcases hor with h1 | hx0
    · left; right; refine Set.mem_iUnion.mpr ⟨l, ?_⟩
      have hout : u ∉ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) := fun hb =>
        (hBall_in u hb).1.ne h1
      have hfix : Φ.toEquiv (euc2ProdToEuc4 (u, v.1)) = euc2ProdToEuc4 (u, v.1) :=
        hΦ_out u v.1 fun h => hout h.1
      change (S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u, v.1))) ∈ _
      rw [hfix]
      let q : outerCollarAnnulus := ⟨(⟨(1 / 2 : ℝ) • u, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), h1]; norm_num)⟩, v), by
        change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • u‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), h1]; norm_num⟩
      have hq_le : ‖(q.1.1 : Euc 2)‖ ≤ 1 / 2 := by
        change ‖(1 / 2 : ℝ) • u‖ ≤ 1 / 2; rw [norm_smul, Real.norm_of_nonneg (by norm_num), h1]; norm_num
      have hcm := (S1.B.base l).closed_inward_match (S1.ρ l) (S1.B.a_room l).2 q hq_le
      have h2u : (2 : ℝ) • q.1.1.1 = u := by
        change (2 : ℝ) • ((1 / 2 : ℝ) • u) = u
        rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
      rw [h2u] at hcm
      exact ⟨q, by change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • u‖; rw [norm_smul, Real.norm_of_nonneg (by norm_num), h1]; norm_num, hcm⟩
    · right; refine Set.mem_iUnion.mpr ⟨l, ?_⟩
      exact (hΦ_iff u v.1 hu.1 (by linarith [mem_closedBall_zero_iff.mp v.2])).mpr hx0
  -- Find `δ_trim > 0` so `f '' parabLens2D` avoids `{1 - 2 * δ_trim ≤ ‖u‖ ∨ ‖u - x₀ l‖ ≤ 2 * δ_trim} ×ˢ ClosedD2`:
  let A_bad0 : Set (Euc 2) := {u ∈ A_ret | ‖u‖ = 1 ∨ u = (ownProbe.x₀ l).1}
  have hAbad0_cpt : IsCompact A_bad0 := by
    refine hAret_cpt.of_isClosed_subset (hAret_cpt.isClosed.inter
      ((isClosed_eq continuous_norm continuous_const).union isClosed_singleton)) fun _ h => h.1
  let K_bad0 : Set Euc4 := euc2ProdToEuc4 '' (A_bad0 ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKbad0_cpt : IsCompact K_bad0 :=
    (hAbad0_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hfimg_cl : IsClosed (f '' parabLens2D) :=
    (isCompact_parabLens2D.image_of_continuousOn hf_cont).isClosed
  obtain ⟨r_b0, hrb0_pos, hrb0_sub⟩ := hKbad0_cpt.exists_thickening_subset_open
    (hFstr_cd.continuousOn.isOpen_inter_preimage hUF_open hfimg_cl.isOpen_compl)
    (by
      rintro _ ⟨⟨u, v⟩, ⟨⟨huA, hor⟩, hv⟩, rfl⟩
      exact ⟨hKret_sub ⟨(u, v), ⟨huA, hv⟩, rfl⟩,
        fun hm => Set.disjoint_left.mp hf_disj hm (hBad_in_Kcur u huA hor ⟨v, hv⟩)⟩)
  -- Ensure `(S'.x_hit l).1` lies strictly inside `A_trim`:
  have hxhit_ne : (S'.x_hit l).1 ≠ (ownProbe.x₀ l).1 := fun hEq => by
    have hmem : (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 ((ownProbe.x₀ l).1, 0)) ∈
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l :=
      (ownProbe.hGraph_iff l (ownProbe.x₀ l).1 0 (mem_closedBall_zero_iff.mp (ownProbe.x₀ l).2)
        (by rw [norm_zero]; linarith [ownProbe.hρown_pos l])).mpr (ownProbe.ha_0 l).symm
    have hcore : (S'.sphere l).core (S'.u_hit l) =
        (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 ((ownProbe.x₀ l).1, 0)) := by
      rw [S'.hHit_eq l, Subtype.ext hEq]
      exact ((Qv.Q.S.whitney l).extMap_eq (ownProbe.x₀ l, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    exact Set.disjoint_left.mp (S'.hDisj_neckSlab l l) ⟨S'.u_hit l, rfl⟩ (hcore ▸ hmem)
  let δ_trim : ℝ := min (min (r_b0 / 8) (1 / 8))
    (min ((1 - ‖(S'.x_hit l).1‖) / 4) (‖(S'.x_hit l).1 - (ownProbe.x₀ l).1‖ / 4))
  have hδtrim0 : 0 < δ_trim :=
    lt_min (lt_min (by positivity) (by norm_num))
      (lt_min (by linarith [mem_ball_zero_iff.mp (S'.hx_open l)])
        (by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr hxhit_ne)]))
  let A_bad2 : Set (Euc 2) := {u ∈ A_ret | 1 - 2 * δ_trim ≤ ‖u‖ ∨ ‖u - (ownProbe.x₀ l).1‖ ≤ 2 * δ_trim}
  have hAbad2_cpt : IsCompact A_bad2 :=
    hAret_cpt.of_isClosed_subset (hAret_cpt.isClosed.inter
      ((isClosed_le continuous_const continuous_norm).union
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))) fun _ h => h.1
  let K_bad2 : Set M := F_str '' (euc2ProdToEuc4 '' (A_bad2 ×ˢ Metric.closedBall (0 : Euc 2) 1))
  have hKbad2_cpt : IsCompact K_bad2 :=
    ((hAbad2_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (hFstr_cd.continuousOn.mono fun _ ⟨p, ⟨hpA, hpv⟩, hEq⟩ => hKret_sub ⟨p, ⟨hpA.1, hpv⟩, hEq⟩)
  have hf_miss_Kbad2 : Disjoint (f '' parabLens2D) K_bad2 := by
    rw [Set.disjoint_left]; rintro y hyf ⟨_, ⟨⟨u, v⟩, ⟨⟨huA, hor⟩, hv⟩, rfl⟩, rfl⟩
    have hth : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_b0 K_bad0 := by
      rcases hor with h1 | hx
      · have hupos : 0 < ‖u‖ := by
          have : δ_trim ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _); linarith
        let u1 : Euc 2 := ‖u‖⁻¹ • u
        have hu1_n : ‖u1‖ = 1 := by
          dsimp only [u1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne']
        have hu1_ret : u1 ∈ A_ret := ⟨hu1_n.le, fun j => by
          have hhalf := (S1.C l).size_half (S1.δ l) j
          have htri := norm_sub_norm_le u1 ((S1.C l).u j)
          rw [hu1_n] at htri; linarith⟩
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u1, v),
          ⟨(u1, v), ⟨⟨hu1_ret, Or.inl hu1_n⟩, hv⟩, rfl⟩, ?_⟩
        have hdist : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u1, v)) = 1 - ‖u‖ := by
          rw [dist_eq_norm]
          have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u1, v) = euc2ProdToEuc4 (u - u1, 0) := by
            ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          rw [hsub]
          have hsq : ‖euc2ProdToEuc4 (u - u1, 0)‖ ^ 2 = ‖u - u1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [euc2ProdToEuc4]
          have hdu : ‖u - u1‖ = 1 - ‖u‖ := by
            have heq : u - u1 = -((1 - ‖u‖) * ‖u‖⁻¹) • u := by
              dsimp only [u1]; rw [neg_smul, sub_mul, one_mul, mul_inv_cancel₀ hupos.ne', sub_smul, one_smul]; abel
            rw [heq, norm_smul, norm_neg, Real.norm_of_nonneg (mul_nonneg (by linarith [huA.1]) (inv_nonneg.mpr hupos.le)),
              mul_assoc, inv_mul_cancel₀ hupos.ne', mul_one]
          nlinarith [norm_nonneg (euc2ProdToEuc4 (u - u1, 0)), norm_nonneg (u - u1)]
        have hδ_rb : δ_trim ≤ r_b0 / 8 := (min_le_left _ _).trans (min_le_left _ _)
        rw [hdist]; linarith
      · have hx0_ret : (ownProbe.x₀ l).1 ∈ A_ret := by
          have hb := hBall_in (ownProbe.x₀ l).1 (Metric.mem_ball_self (by linarith [ownProbe.hδ₀_pos l]))
          exact ⟨hb.1.le, fun j => by linarith [hb.2 j, ownProbe.hδ₀_pos l]⟩
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 ((ownProbe.x₀ l).1, v),
          ⟨((ownProbe.x₀ l).1, v), ⟨⟨hx0_ret, Or.inr rfl⟩, hv⟩, rfl⟩, ?_⟩
        have hdist : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 ((ownProbe.x₀ l).1, v)) = ‖u - (ownProbe.x₀ l).1‖ := by
          rw [dist_eq_norm]
          have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 ((ownProbe.x₀ l).1, v) =
              euc2ProdToEuc4 (u - (ownProbe.x₀ l).1, 0) := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          rw [hsub]
          have hsq : ‖euc2ProdToEuc4 (u - (ownProbe.x₀ l).1, 0)‖ ^ 2 = ‖u - (ownProbe.x₀ l).1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [euc2ProdToEuc4]
          nlinarith [norm_nonneg (euc2ProdToEuc4 (u - (ownProbe.x₀ l).1, 0)), norm_nonneg (u - (ownProbe.x₀ l).1)]
        have hδ_rb : δ_trim ≤ r_b0 / 8 := (min_le_left _ _).trans (min_le_left _ _)
        rw [hdist]; linarith
    exact (hrb0_sub hth).2 hyf
  -- Define compact nonempty `A_trim ⊆ A_ret`:
  let A_trim : Set (Euc 2) := {u ∈ A_ret | ‖u‖ ≤ 1 - δ_trim ∧ δ_trim ≤ ‖u - (ownProbe.x₀ l).1‖}
  have hAtrim_cpt : IsCompact A_trim :=
    hAret_cpt.of_isClosed_subset (hAret_cpt.isClosed.inter
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))) fun _ h => h.1
  have hAtrim_ne : A_trim.Nonempty := ⟨(S'.x_hit l).1,
    ⟨(mem_ball_zero_iff.mp (S'.hx_open l)).le, fun j => (S'.hx_retained l j).le⟩,
    by have : δ_trim ≤ (1 - ‖(S'.x_hit l).1‖) / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith [mem_ball_zero_iff.mp (S'.hx_open l)],
    by have : δ_trim ≤ ‖(S'.x_hit l).1 - (ownProbe.x₀ l).1‖ / 4 := (min_le_right _ _).trans (min_le_right _ _)
       linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hxhit_ne)]⟩
  -- Build smooth finite disc cover of `A_trim` and seam circle curves for `03D1B` resmooth:
  let g_base : Euc 2 → M := fun u => F_str (euc2ProdToEuc4 (u, 0))
  let U_g : Set (Euc 2) := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹' UF_str
  have hUg_open : IsOpen U_g := hUF_open.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hg_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g_base U_g :=
    hFstr_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn fun _ hu => hu
  obtain ⟨B_pr, surf, hsurf_sm, hsurf_tr⟩ :=
    r2b_chart_local_transv_cover hUg_open hAtrim_cpt
      (fun u hu => hKret_sub ⟨(u, 0), ⟨hu.1, mem_closedBall_self zero_le_one⟩, rfl⟩) hg_cd
  let seamCurve : Fin (S1.C l).g → Euc 1 → M := fun j t =>
    F_str (euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • (r2bUnitCircle (t 0)).1, 0))
  have hseam_sm : ∀ j : Fin (S1.C l).g, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (seamCurve j) := fun j => by
    have hpt_cd : ContDiff ℝ ∞ (fun t : Euc 1 =>
        euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • (r2bUnitCircle (t 0)).1, 0)) := by
      have huc : ContDiff ℝ ∞ (fun t : Euc 1 => (r2bUnitCircle (t 0)).1) := by
        have hEq : (fun t : Euc 1 => (r2bUnitCircle (t 0)).1) = fun t =>
            (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (t 0), Real.sin (t 0)] := by
          funext t; ext i; fin_cases i <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0]
        rw [hEq]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
        fin_cases i
        · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
        · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
      exact euc2ProdToEuc4CLM.contDiff.comp ((contDiff_const.add (huc.const_smul _)).prodMk contDiff_const)
    have hpt_mem : ∀ t : Euc 1,
        euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • (r2bUnitCircle (t 0)).1, 0) ∈ UF_str := fun t => by
      refine hKret_sub ⟨((S1.C l).u j + (S1.δ l).1 j • (r2bUnitCircle (t 0)).1, 0), ⟨⟨?_, fun m => ?_⟩,
        mem_closedBall_self zero_le_one⟩, rfl⟩
      · have h1 := norm_add_le ((S1.C l).u j) ((S1.δ l).1 j • (r2bUnitCircle (t 0)).1)
        rw [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, norm_eq_one_of_boundaryS1, mul_one] at h1
        linarith [(S1.C l).size_in (S1.δ l) j]
      · by_cases hmj : m = j
        · subst hmj; rw [add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le, norm_eq_one_of_boundaryS1, mul_one]
        · have hgap := (S1.C l).size_gap (S1.δ l) hmj
          have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) ((S1.δ l).1 j • (r2bUnitCircle (t 0)).1)
          rw [show ((S1.C l).u m - (S1.C l).u j) - (S1.δ l).1 j • (r2bUnitCircle (t 0)).1 =
                (S1.C l).u m - ((S1.C l).u j + (S1.δ l).1 j • (r2bUnitCircle (t 0)).1) by abel,
              norm_sub_rev ((S1.C l).u m) ((S1.C l).u j + (S1.δ l).1 j • (r2bUnitCircle (t 0)).1),
              norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, norm_eq_one_of_boundaryS1, mul_one] at htri
          linarith
    have hpt_cmd : ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞
        (fun t : Euc 1 => euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • (r2bUnitCircle (t 0)).1, 0)) :=
      hpt_cd.contMDiff
    intro t
    change ContMDiffAt (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞
      (F_str ∘ fun t : Euc 1 => euc2ProdToEuc4 ((S1.C l).u j + (S1.δ l).1 j • (r2bUnitCircle (t 0)).1, 0)) t
    exact (hFstr_cd.contMDiffAt (hUF_open.mem_nhds (hpt_mem t))).comp t (hpt_cmd t)
  -- Positive `C⁰` distance from `f '' parabLens2D` to `K_bad2`:
  obtain ⟨δ_C0, hδC0, hδC0_sep⟩ := s32c_compact_closed_pos_dist
    (isCompact_parabLens2D.image_of_continuousOn hf_cont) hKbad2_cpt.isClosed hf_miss_Kbad2
  -- Resmooth `f` via `03D1B` inside `(1/4) * R`:
  have hRet_cl : IsClosed (S1.B.swarmRetainedBase S1.ρ l) := (s31c_retainedBase_isCompact Qv hLift S1 l).isClosed
  have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := fun y hy => by
    rw [S1.stage1_thickening_eq l]; exact Or.inl hy
  obtain ⟨W, τ, hW_shell, _, _, _, _, htr, _, hcrv, hQband, hCol_tw, hC0⟩ :=
    v6attack_resmooth_tubed_whitney_band_margin_shell_c0 P.continuous_r
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 12)
      (by norm_num : 2 * (1 / 4 : ℝ) + (1 / 4 : ℝ) * (1 / 12 : ℝ) ≤ 1)
      (s32c_r2Whit_lipschitz η_fill)
      hKcur_cl hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
      (hΦ_disj.mono_right subset_union_left) hΦ_shell
      hf_cont hf_bdry hf_disj hf_shell hδC0
      hRet_cl (fun p _ hth hm => Set.disjoint_left.mp hΦ_disj ⟨_, hth, rfl⟩ (Or.inr (hRet_sub_S1 hm)))
      hsurf_sm Set.finite_empty
      (K_c := fun _ => Metric.closedBall (0 : Euc 1) Real.pi) (fun _ => isCompact_closedBall _ _)
      hseam_sm
  -- Properties of smooth `W.wCore`:
  obtain ⟨hUf_open, hLens_Uf, hW_cd⟩ := r2b_wCore_contMDiffOn W
  have hW_bdry : ∀ p ∈ parabLensBdry2D, W.wCore p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) :=
    fun p hp => r2b_wCore_bdry_eq W hp
  have hW_avoid : Disjoint (W.wCore '' parabLens2D) K_cur := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hK
    exact Set.disjoint_left.mp W.disj_K ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
      Metric.self_subset_thickening W.hrW_pos _ ⟨by simp, by simp, hp.1, hp.2.1, hp.2.2⟩, rfl⟩ hK
  have hW_shell' : W.wCore '' parabLens2D ⊆ U_s1 := by
    rintro _ ⟨p, hp, rfl⟩
    exact hW_shell _ ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
      Metric.self_subset_thickening W.hrW_pos _ ⟨by simp, by simp, hp.1, hp.2.1, hp.2.2⟩, rfl⟩
  have hW_miss_bad2 : Disjoint (W.wCore '' parabLens2D) K_bad2 := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hB2
    have h1 := hδC0_sep (f p) ⟨p, hp, rfl⟩ (W.wCore p) hB2
    have h2 := hC0 p hp; rw [dist_comm] at h2; linarith
  have hW_hit_in_tau : ∀ p ∈ parabLens2D, W.wCore p ∈ S1.B.swarmRetainedBase S1.ρ l →
      p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ := fun p hp hRet => by
    by_cases hball : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
    · by_contra hnot; exact hQband p hball hnot hRet
    · exfalso
      have hEq : W.wCore p = Φ_col (collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
        W.core_outer_eq_collarTwist p hp hball
      rw [hEq] at hRet
      exact Set.disjoint_left.mp hΦ_disj ⟨_, hCol_tw p hp hball, rfl⟩ (Or.inr (hRet_sub_S1 hRet))
  -- Choose tiny `(δ_u, ε)` for trimmed pushout on `A_trim`:
  let K_full4 : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKfull4_cpt : IsCompact K_full4 :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUF_open hKfull4_cpt hKret_sub hFstr_cd hFstr_bij hKret_inj
  let K_trim4 : Set Euc4 := euc2ProdToEuc4 '' (A_trim ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKtrim4_cpt : IsCompact K_trim4 :=
    (hAtrim_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hBdry_cl : IsClosed (W.wCore '' parabLensBdry2D) :=
    (s31c_isCompact_parabLensBdry2D.image_of_continuousOn
      (hW_cd.continuousOn.mono (s31c_parabLensBdry2D_subset_parabLens2D.trans hLens_Uf))).isClosed
  have hKtrim4_ok : K_trim4 ⊆ UF_str ∩ F_str ⁻¹' (U_s1 ∩ K_curᶜ ∩ (W.wCore '' parabLensBdry2D)ᶜ) := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨huA, hu1, hux⟩, hv⟩, rfl⟩
    refine ⟨hKret_sub ⟨(u, v), ⟨huA, hv⟩, rfl⟩,
      ⟨hS1_shell (hRet_sub_S1 (by rw [← hImg_eq]; exact ⟨_, ⟨(u, v), ⟨huA, hv⟩, rfl⟩, rfl⟩)),
       hFstr_avoid_pt u huA (by linarith) (fun he => by rw [he, sub_self, norm_zero] at hux; linarith) ⟨v, hv⟩⟩,
      fun ⟨p, hpB, hpEq⟩ => by
        rw [hW_bdry p hpB] at hpEq
        exact Set.disjoint_left.mp hΦ_disj
          ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0], Metric.self_subset_thickening hρc0 _
            ⟨by simp, by simp, hpB⟩, rfl⟩
          (Or.inr (hRet_sub_S1 (by rw [hpEq, ← hImg_eq]; exact ⟨_, ⟨(u, v), ⟨huA, hv⟩, rfl⟩, rfl⟩)))⟩
  obtain ⟨r_tr, hrtr0, hrtr_sub⟩ := hKtrim4_cpt.exists_thickening_subset_open
    (hFstr_cd.continuousOn.isOpen_inter_preimage hUF_open ((hUs1_open.inter hKcur_cl.isOpen_compl).inter hBdry_cl.isOpen_compl))
    hKtrim4_ok
  let δ_u : ℝ := min (min (r_inj / 8) (r_tr / 8)) (δ_trim / 8)
  let ε : ℝ := min (min (r_inj / 8) (r_tr / 8)) (1 / 8)
  have hδu0 : 0 < δ_u := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hNtrim_in_th : ∀ r_t : ℝ, δ_u + 2 * ε < r_t →
      euc2ProdToEuc4 '' (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
        Metric.thickening r_t K_trim4 := fun r_t hrt => by
    rintro _ ⟨⟨u, v⟩, ⟨huC, hv⟩, rfl⟩
    obtain ⟨u₀, hu₀A, hu₀_eq⟩ := hAtrim_cpt.exists_infDist_eq_dist hAtrim_ne u
    have hdu : dist u u₀ ≤ δ_u := by
      rw [← hu₀_eq]; exact ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp huC)
    let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hv₀_le : ‖v₀‖ ≤ 1 := by
      dsimp only [v₀]; split_ifs with h1
      · exact h1
      · push Not at h1; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
    have hdv : dist v v₀ ≤ 2 * ε := by
      dsimp only [v₀]; split_ifs with h1
      · rw [dist_self]; linarith
      · push Not at h1; rw [dist_eq_norm]
        have heq : v - ‖v‖⁻¹ • v = ((‖v‖ - 1) * ‖v‖⁻¹) • v := by
          rw [sub_mul, one_mul, mul_inv_cancel₀ (by linarith : ‖v‖ ≠ 0), sub_smul, one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr (by linarith))),
          mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]; linarith [mem_closedBall_zero_iff.mp hv]
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u₀, v₀),
      ⟨(u₀, v₀), ⟨hu₀A, mem_closedBall_zero_iff.mpr hv₀_le⟩, rfl⟩,
      (s24c_euc2Prod_dist_le u v u₀ v₀).trans_lt (by linarith)⟩
  have hNtrim_rinj : euc2ProdToEuc4 '' (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
      Metric.thickening r_inj K_full4 :=
    (hNtrim_in_th r_inj (by
      have h1 : δ_u ≤ r_inj / 8 := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : ε ≤ r_inj / 8 := (min_le_left _ _).trans (min_le_left _ _)
      linarith)).trans
      (Metric.thickening_subset_of_subset _ fun _ ⟨p, ⟨hpA, hpv⟩, hEq⟩ => ⟨p, ⟨hpA.1, hpv⟩, hEq⟩)
  have hNtrim_rtr : euc2ProdToEuc4 '' (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
      Metric.thickening r_tr K_trim4 :=
    hNtrim_in_th r_tr (by
      have h1 : δ_u ≤ r_tr / 8 := (min_le_left _ _).trans (min_le_right _ _)
      have h2 : ε ≤ r_tr / 8 := (min_le_left _ _).trans (min_le_right _ _)
      linarith)
  -- Apply `s31c_trimmed_chart_transverse_pushdown_cap`!
  obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ := s31c_trimmed_chart_transverse_pushdown_cap
    hUF_open hFstr_cd hFstr_bij hAret_cpt hAtrim_cpt hAtrim_ne (fun _ h => h.1) hδu0 hε0
    (Set.union_subset hKret_sub (hNtrim_rinj.trans hrinj_sub))
    (hrinj_inj.mono (Set.union_subset (Metric.self_subset_thickening hrinj0 _) hNtrim_rinj))
    hUf_open hLens_Uf hW_cd hW_avoid hW_shell'
    (Set.disjoint_left.mpr fun _ ⟨z, hz, hEq⟩ hK => (hrtr_sub (hNtrim_rtr hz)).2.1.2 (hEq ▸ hK))
    (fun _ ⟨z, hz, hEq⟩ => hEq ▸ (hrtr_sub (hNtrim_rtr hz)).2.1.1)
    (Set.disjoint_left.mpr fun _ hp ⟨z, hz, hEq⟩ => (hrtr_sub (hNtrim_rtr hz)).2.2 (hEq ▸ hp))
    (fun p hp u huA hnot v hEq => by
      have huBad : u ∈ A_bad2 := ⟨huA, by
        by_contra hnor; push Not at hnor
        exact hnot ⟨huA, by linarith, by linarith⟩⟩
      exact Set.disjoint_left.mp hW_miss_bad2 ⟨p, hp, rfl⟩
        ⟨_, ⟨(u, v.1), ⟨huBad, v.2⟩, rfl⟩, hEq.symm⟩)
    (fun p hp x hxT hfx => by
      -- Prove `x ∈ interior A_trim` (`‖x‖ < 1 - δ_trim`, `δ_trim < ‖x - x₀ l‖`, `∀ j, δ_j < ‖x - u_j‖`)!
      have hx_not_bad2 : x ∉ A_bad2 := fun hB =>
        Set.disjoint_left.mp hW_miss_bad2 ⟨p, hp, rfl⟩
          ⟨_, ⟨(x, 0), ⟨hB, mem_closedBall_self zero_le_one⟩, rfl⟩, hfx.symm⟩
      have hx_lt1 : ‖x‖ < 1 - 2 * δ_trim := by
        by_contra hge; push Not at hge; exact hx_not_bad2 ⟨hxT.1, Or.inl hge⟩
      have hx_far : 2 * δ_trim < ‖x - (ownProbe.x₀ l).1‖ := by
        by_contra hle; push Not at hle; exact hx_not_bad2 ⟨hxT.1, Or.inr hle⟩
      have hp_tau := hW_hit_in_tau p hp (by
        rw [hfx, ← hImg_eq]; exact ⟨_, ⟨(x, 0), ⟨hxT.1, mem_closedBall_self zero_le_one⟩, rfl⟩, rfl⟩)
      have hx_punc : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖x - (S1.C l).u j‖ := fun j => by
        refine lt_of_le_of_ne (hxT.1.2 j) (fun heq => ?_)
        let w_u : BoundaryS1 := ⟨((S1.δ l).1 j)⁻¹ • (x - (S1.C l).u j), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ((S1.C l).size_pos (S1.δ l) j).le),
            ← heq, inv_mul_cancel₀ ((S1.C l).size_pos (S1.δ l) j).ne']⟩
        obtain ⟨θ_s, hθ_lo, hθ_hi, hθ_eq⟩ := s32c_exists_angle_boundaryS1 w_u
        let t_e : Euc 1 := WithLp.toLp 2 ![θ_s]
        have ht_mem : t_e ∈ Metric.closedBall (0 : Euc 1) Real.pi := by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖t_e‖ ^ 2 = θ_s ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [t_e]
          have h2 : θ_s ^ 2 ≤ Real.pi ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ_s, abs_le.mpr ⟨hθ_lo, hθ_hi⟩]
          nlinarith [norm_nonneg t_e, Real.pi_pos]
        have hx_eq_s : (S1.C l).u j + (S1.δ l).1 j • (r2bUnitCircle (t_e 0)).1 = x := by
          have hrc : (r2bUnitCircle (t_e 0)).1 = w_u.1 := by
            have h1 := congrArg Subtype.val hθ_eq
            simpa [t_e, r2bUnitCircle] using h1
          rw [hrc]; dsimp only [w_u]
          rw [smul_smul, mul_inv_cancel₀ ((S1.C l).size_pos (S1.δ l) j).ne', one_smul, add_sub_cancel]
        exact hcrv j p hp_tau t_e ht_mem (hfx.trans (by dsimp only [seamCurve]; rw [hx_eq_s]))
      have hO_open : IsOpen {u : Euc 2 | ‖u‖ < 1 - δ_trim ∧ δ_trim < ‖u - (ownProbe.x₀ l).1‖ ∧
          ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖} := by
        have hEq : {u : Euc 2 | ‖u‖ < 1 - δ_trim ∧ δ_trim < ‖u - (ownProbe.x₀ l).1‖ ∧
            ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖} =
            {u : Euc 2 | ‖u‖ < 1 - δ_trim} ∩ ({u : Euc 2 | δ_trim < ‖u - (ownProbe.x₀ l).1‖} ∩
              ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j < ‖u - (S1.C l).u j‖}) := by
          ext u; simp
        rw [hEq]
        exact (isOpen_lt continuous_norm continuous_const).inter
          ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
            (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))
      have hO_sub : {u : Euc 2 | ‖u‖ < 1 - δ_trim ∧ δ_trim < ‖u - (ownProbe.x₀ l).1‖ ∧
          ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖} ⊆ A_trim :=
        fun u ⟨h1, h2, h3⟩ => ⟨⟨by linarith, fun j => (h3 j).le⟩, h1.le, h2.le⟩
      exact mem_interior.mpr ⟨_, hO_sub, hO_open, ⟨by linarith, by linarith, hx_punc⟩⟩)
    (fun p hp x hxT hfx => by
      have hp_tau := hW_hit_in_tau p hp (by
        rw [hfx, ← hImg_eq]; exact ⟨_, ⟨(x, 0), ⟨hxT.1, mem_closedBall_self zero_le_one⟩, rfl⟩, rfl⟩)
      exact hsurf_tr W.wCore p (fun b u hu => htr b p hp_tau u hu) x hxT)
    (fun x hxInt => by
      have hxT := interior_subset hxInt
      have hx_lt1 : ‖x‖ < 1 := by linarith [hxT.2.1]
      have hx_ne : x ≠ (ownProbe.x₀ l).1 := fun h => by
        have h2 : δ_trim ≤ ‖x - (ownProbe.x₀ l).1‖ := hxT.2.2
        rw [h, sub_self, norm_zero] at h2; linarith
      have hx_ret : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖x - (S1.C l).u j‖ := fun j => by
        obtain ⟨r_i, hri0, hri_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hxInt
        by_contra hle; push Not at hle
        have heq : ‖x - (S1.C l).u j‖ = (S1.δ l).1 j := le_antisymm hle (hxT.1.2 j)
        have hpos : 0 < (S1.δ l).1 j := (S1.C l).size_pos (S1.δ l) j
        let t_s : ℝ := min (r_i / 2) ((S1.δ l).1 j / 2)
        have hts0 : 0 < t_s := lt_min (half_pos hri0) (half_pos hpos)
        let u' : Euc 2 := (S1.C l).u j + ((S1.δ l).1 j - t_s) • (((S1.δ l).1 j)⁻¹ • (x - (S1.C l).u j))
        have hu'_d : dist u' x < r_i := by
          rw [dist_eq_norm]
          have hsub : u' - x = (-t_s * ((S1.δ l).1 j)⁻¹) • (x - (S1.C l).u j) := by
            dsimp only [u']; rw [smul_smul, sub_mul, mul_inv_cancel₀ hpos.ne', sub_smul, one_smul, neg_mul, neg_smul]; abel
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hts0,
            abs_of_pos (inv_pos.mpr hpos), heq, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
          linarith [min_le_left (r_i / 2) ((S1.δ l).1 j / 2)]
        have hu'_in := (interior_subset (hri_sub hu'_d)).1.2 j
        have hu'_n : ‖u' - (S1.C l).u j‖ = (S1.δ l).1 j - t_s := by
          dsimp only [u']; rw [add_sub_cancel_left, smul_smul, norm_smul,
            Real.norm_of_nonneg (mul_nonneg (by linarith [min_le_right (r_i / 2) ((S1.δ l).1 j / 2)])
              (inv_nonneg.mpr hpos.le)), heq, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
        linarith
      obtain ⟨ε₀, hε₀0, hDcap⟩ := r2b_stage1_str_base_cap_uncond Qv hLift ownProbe S1 S2_r1 S'.toV0SecondSphereFamilyGen l
        Φ ε_max hεmax0 hΦ_snd hΦ_out hΦ_iff hBall_in hpres_A hpres_lt1 hpres_ret
        hUF_open hFstr_cd hFstr_bij hKret_sub hKret_inj hImg_eq
        hKcur_cl hUs1_open hSph_disj hSph_shell
        (fun u hu hne hret v => hFstr_avoid_pt u ⟨hu.le, fun j => (hret j).le⟩ hu hne v)
        (fun u hu hret v => hS1_shell (hRet_sub_S1 (by
          rw [← hImg_eq]; exact ⟨_, ⟨(u, v.1), ⟨⟨hu.le, fun j => (hret j).le⟩, v.2⟩, rfl⟩, rfl⟩)))
        hx_lt1 hx_ne hx_ret
      -- Pass clamped `G_rad` with `min (max 0 s) (1 + ε)` so `hG_cont` holds for ALL `ε₁ ≤ ε₂`:
      let G_rad : ℝ → BoundaryS1 → M := fun s w => F_str (euc2ProdToEuc4 (x, (min (max 0 s) (1 + ε)) • w.1))
      have hGrad_eq : ∀ s : ℝ, 0 ≤ s → s ≤ 1 + ε → ∀ w : BoundaryS1,
          G_rad s w = F_str (euc2ProdToEuc4 (x, s • w.1)) := fun s hs0 hsle w => by
        dsimp only [G_rad]; rw [max_eq_right hs0, min_eq_left hsle]
      obtain ⟨D_mer, hDm_b, hDm_d, hDm_s⟩ := r2b_lift_meridian_cap_radius (G_rad := G_rad)
        (fun ε₁ ε₂ _ _ => hFstr_cd.continuousOn.comp_continuous
          (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk
            ((((continuous_const.max (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
              ((continuous_subtype_val.comp continuous_fst).mul continuous_const))).min continuous_const)).smul
              (continuous_subtype_val.comp continuous_snd))))
          fun p => (hNtrim_rinj.trans hrinj_sub) ⟨(x, _), ⟨Metric.self_subset_cthickening A_trim hxT,
            mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (le_min (le_max_left 0 _) (by linarith)),
                norm_eq_one_of_boundaryS1, mul_one]
              exact (min_le_right _ _).trans (by linarith))⟩, rfl⟩)
        hε0
        ⟨min ε₀ ε, lt_min hε₀0 hε0, fun ε' hε'0 hε'le => by
          obtain ⟨D, hDb, hDd, hDs⟩ := hDcap ε' hε'0 (hε'le.trans (min_le_left _ _))
          refine ⟨D, fun w => (hDb w).trans (hGrad_eq (1 + ε') (by linarith) (by linarith [hε'le.trans (min_le_right _ _)]) w).symm,
            hDd.mono_right (Set.union_subset_union_right _ fun y hy => by
              rw [S1.stage1_thickening_eq l]; exact Or.inl (hImg_eq ▸ hy)), hDs⟩⟩
        (fun s hs1 hsle w => by
          rw [hGrad_eq s (by linarith) hsle w]
          have hmemN : euc2ProdToEuc4 (x, s • w.1) ∈
              euc2ProdToEuc4 '' (Metric.cthickening δ_u A_trim ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) :=
            ⟨(x, s • w.1), ⟨Metric.self_subset_cthickening A_trim hxT, mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩
          have hok := hrtr_sub (hNtrim_rtr hmemN)
          refine ⟨fun hm => hm.elim hok.2.1.2 fun hF => ?_, hok.2.1.1⟩
          rcases hF with ⟨w2, hw2, hEq⟩
          have hze := hrinj_inj (hNtrim_rinj hmemN) (Metric.self_subset_thickening hrinj0 _ hw2) hEq.symm
          rcases hw2 with ⟨⟨_, v₂⟩, ⟨_, hv₂⟩, rfl⟩
          have hveq : s • w.1 = v₂ := by
            have := congrArg euc4SndCLM hze; simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
          have hvn : ‖s • w.1‖ = s := by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
          linarith [hvn ▸ hveq ▸ mem_closedBall_zero_iff.mp hv₂])
      exact ⟨D_mer, fun w => (hDm_b w).trans (hGrad_eq (1 + ε) (by linarith) le_rfl w), hDm_d, hDm_s⟩)
  exact ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (hW_bdry p hp), by rwa [hImg_eq] at hf'_d, fun p hp => hf'_s ⟨p, hp, rfl⟩⟩

/-- Helper: any `θ ∈ S¹` with `r2bThetaAbsAlphaClamped θ.1 < 1 / 4` satisfies `1 / 4 < ‖θ.1 - torusBaseE0‖`.
In particular `1 / 4 ≤ r2bThetaAbsAlphaClamped torusBaseE0` and `{r2bThetaAbsAlphaClamped θ ≤ a} × S¹ ⊆ torusPunctured2D`
for every `a < 1 / 4`. -/
private lemma s31c_absAlphaClamped_lt_quarter_norm_gt {θ : BoundaryS1}
    (hα : r2bThetaAbsAlphaClamped θ.1 < 1 / 4) :
    (1 / 4 : ℝ) < ‖θ.1 - torusBaseE0‖ := by
  by_contra hle; push Not at hle
  have hpi := Real.pi_gt_three
  obtain ⟨_, habs, heq_anti⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by norm_num : (1 / 4 : ℝ) < 1 / 2) hα.le
  have hθn : ‖(θ : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 θ
  have hsq : (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (θ : Euc 2); rw [Fin.sum_univ_two, hθn] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hd2 : (θ.1 0 - 1) ^ 2 + (θ.1 1) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq ((θ : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two] at h
    have h0 : ((θ : Euc 2) - torusBaseE0) 0 = θ.1 0 - 1 := by simp [torusBaseE0]
    have h1 : ((θ : Euc 2) - torusBaseE0) 1 = θ.1 1 := by simp [torusBaseE0]
    rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
    nlinarith [h, hle, norm_nonneg ((θ : Euc 2) - torusBaseE0)]
  have hθ0_pos : (0 : ℝ) < θ.1 0 := by nlinarith
  have hθ1_le : |θ.1 1| ≤ 1 / 4 := by
    have hsq1 : |θ.1 1| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (θ.1 0 - 1)]
    nlinarith [hsq1, abs_nonneg (θ.1 1)]
  set t : ℝ := Real.arcsin (θ.1 1)
  have hsin_t : Real.sin t = θ.1 1 :=
    Real.sin_arcsin (by linarith [(abs_le.mp hθ1_le).1]) (by linarith [(abs_le.mp hθ1_le).2])
  have hcos_t : Real.cos t = θ.1 0 := by
    have hnn : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hcs := Real.cos_sq_add_sin_sq t; rw [hsin_t] at hcs; nlinarith
  have hθ_eq : (θ : Euc 2) = rotAngle2D t torusBaseE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, hcos_t, hsin_t]
  have ht_abs : |t| ≤ 4412 / 10000 := by
    have ht_half : |t| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    by_contra hgt; push Not at hgt
    have habs_sin : |Real.sin t| = Real.sin |t| := by
      rcases le_or_gt 0 t with hnn | hneg
      · rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [(abs_le.mp ht_half).2]))]
      · rw [abs_of_neg hneg, Real.sin_neg, abs_of_nonpos (by linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -t) (by linarith [(abs_le.mp ht_half).1]), Real.sin_neg t])]
    have hmono : Real.sin (4412 / 10000) ≤ Real.sin |t| :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [abs_nonneg t], ht_half⟩ hgt.le
    have hcube := r2b_sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 4412 / 10000)
    rw [← habs_sin, hsin_t] at hmono; linarith
  have hpol : swarmPuncDiskDiffeo2D.toEquiv θ.1 =
      rotAngle2D ((swarmStepAngleC 1)^[swarmStepCount] (circlePinchAngle (1 / 64) t)) torusBaseE0 := by
    rw [hθ_eq]; exact r2b_swarmPuncDiskDiffeo2D_polar_small (ht_abs.trans (by norm_num))
  set γ : ℝ := (swarmStepAngleC 1)^[swarmStepCount] (circlePinchAngle (1 / 64) t)
  have hb := r2b_swarmStepAngleC_iter_bounds swarmStepCount (circlePinchAngle (1 / 64) t)
  have hNT : (swarmStepCount : ℝ) * swarmStepT = swarmParBeta := by
    unfold swarmStepT
    have hpos : (0 : ℝ) < swarmStepCount := Nat.cast_pos.mpr swarmStepCount_pos
    field_simp [hpos.ne']
  rw [hNT] at hb
  have hs0_hi : circlePinchAngle (1 / 64) t < 165 / 1000 :=
    r2b_circlePinchAngle_near_7_16_lt (abs_le.mp ht_abs).2
  have hs0_lo : -(1 : ℝ) ≤ circlePinchAngle (1 / 64) t := by
    have := (circlePinchAngle_strictMono (lam := 1 / 64) (by norm_num) (by norm_num)).monotone
      (show (-1 : ℝ) ≤ t by linarith [(abs_le.mp ht_abs).1])
    rwa [circlePinchAngle_eq_self (by norm_num : (3 / 4 : ℝ) ≤ |-1|)] at this
  have hphi := r2b_swarmParZeroAngle_lt
  have hγ_hi : γ < Real.pi - 1 / 4 := by unfold swarmParBeta at hb; linarith
  have hγ_lo : -(1 : ℝ) ≤ γ := by linarith
  have hEq : rotAngle2D γ torusBaseE0 = rotAngle2D (Real.pi + r2bThetaRawAlpha θ.1) torusBaseE0 := by
    rw [← hpol, heq_anti]
    ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add, Real.sin_add]
  have hγ_eq := r2b_rotAngle2D_base_eq_of_abs_sub_lt
    (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]) hEq
  linarith [(abs_le.mp habs).1]

private lemma s31c_absAlphaClamped_e0_ge {α₁ : ℝ} (hα₁_lt : α₁ < 1 / 4) :
    α₁ ≤ r2bThetaAbsAlphaClamped torusBaseE0 := by
  by_contra hlt; push Not at hlt
  have h := s31c_absAlphaClamped_lt_quarter_norm_gt (θ := r2bBaseE0S1) (hlt.trans hα₁_lt)
  change (1 / 4 : ℝ) < ‖torusBaseE0 - torusBaseE0‖ at h
  rw [sub_self, norm_zero] at h; norm_num at h

set_option maxHeartbeats 2400000 in
/-- **Obstruction-14-Free, `b_B`-Free Single Stage-1 Torus Clearing (`s31c_stage1_clear_torus_one_nobB`)**:
Given `f` already avoiding `K_ext_noRet ∪ S1.B.swarmRetainedBase S1.ρ l ∪ v6StepDKbB Qv` (where
closed `K_ext_noRet` contains `v0Stage4Obs_noCapBdy Qv` and is disjoint from `(S1.t l).torusMap j ''
modelPuncturedTorus4D`), clears `(S1.t l).torusMap j '' modelPuncturedTorus4D` inside the `(1/4) * R`-shell
while staying 100% `v6StepDKbB Qv`-free and Obstruction-14-free! -/
theorem s31c_stage1_clear_torus_one_nobB
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W3.toV2.M_B)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    {K_ext_noRet : Set M} (hKext_cl : IsClosed K_ext_noRet)
    (hObs_sub : v0Stage4Obs_noCapBdy Qv ⊆ K_ext_noRet)
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (K_ext_noRet ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening))
    (hSph_disj : Disjoint (Set.range (S'.sphere l).core) (K_ext_noRet ∪ v6StepDKbB Qv))
    (hSph_shell : Set.range (S'.sphere l).core ⊆
      {y : M | dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)})
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)})
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_ext_noRet ∪ v6StepDKbB Qv →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hTor_disj_Kext : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext_noRet)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D)
      (K_ext_noRet ∪ S1.B.swarmRetainedBase S1.ρ l ∪ v6StepDKbB Qv))
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f p)) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D)
        (K_ext_noRet ∪ S1.B.swarmRetainedBase S1.ρ l ∪ v6StepDKbB Qv ∪
          (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f' p)) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
  let U_s1 : Set M := {y : M | dist (r p₀) (r y) < (1 / 4 : ℝ) * R}
  have hUs1_open : IsOpen U_s1 := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  let G := (S1.t l).torusMap j
  let UG := (S1.t l).torusOpenDom j
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  have hKbB_cl : IsClosed (v6StepDKbB Qv) := s31c_v6StepDKbB_isClosed Qv
  have hRet_cl : IsClosed (S1.B.swarmRetainedBase S1.ρ l) := (s31c_retainedBase_isCompact Qv hLift S1 l).isClosed
  let K_no_bB : Set M := K_ext_noRet ∪ S1.B.swarmRetainedBase S1.ρ l
  have hKno_cl : IsClosed K_no_bB := hKext_cl.union hRet_cl
  have hKcur_cl : IsClosed (K_no_bB ∪ v6StepDKbB Qv) := hKno_cl.union hKbB_cl
  have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := fun y hy => by
    rw [S1.stage1_thickening_eq l]; exact Or.inl hy
  have hTor_cl : IsClosed (G '' modelPuncturedTorus4D) := (s31c_stage1_torus_isCompact Qv hLift S1 l j).isClosed
  have hTor_sub_S1 : G '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening := fun y hy => by
    rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  have hΦ_disj_cur : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_no_bB ∪ v6StepDKbB Qv) :=
    hΦ_disj.mono_right (by
      rintro y ((hE | hR) | hbB)
      · exact Or.inl (Or.inl hE)
      · exact Or.inr (hRet_sub_S1 hR)
      · exact Or.inl (Or.inr hbB))
  -- Key helper: any point `(θ, φ) ∈ torusPuncturedInt2D` avoids `S1.B.swarmRetainedBase S1.ρ l` (and hence `K_no_bB`)!
  have hInt_no_ret : ∀ θ φ : BoundaryS1, ∀ v : ClosedD2,
      (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      G (torusThickMap θ.1 φ.1 v.1) ∉ S1.B.swarmRetainedBase S1.ρ l := fun θ φ v hQ hRet => by
    have hT : G (torusThickMap θ.1 φ.1 v.1) ∈ G '' modelPuncturedTorus4D :=
      ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨hQ.le, trivial⟩, rfl⟩, rfl⟩
    have hinter : G (torusThickMap θ.1 φ.1 v.1) ∈
        (S1.B.base l).F (S1.ρ l) ''
          (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) := by
      rw [← (S1.t l).hbase_inter_torus j]; exact ⟨hRet, hT⟩
    rcases hinter with ⟨_, ⟨p, hpj, rfl⟩, hEq⟩
    have hpos := (S1.C l).size_pos (S1.δ l) j
    let z_u : BoundaryS1 := ⟨((S1.δ l).1 j)⁻¹ • ((p.1 : Euc 2) - (S1.C l).u j), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        show ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j from hpj, inv_mul_cancel₀ hpos.ne']⟩
    let p_att : attachingRegion := ⟨(⟨z_u.1, sphere_subset_closedBall z_u.2⟩, p.2), z_u.2⟩
    have hglue := (S1.t l).hseam_glue j p_att
    have hp_eq : (S1.C l).u j + (S1.δ l).1 j • z_u.1 = p.1.1 := by
      dsimp only [z_u]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]
    have hglue' : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) =
        G (torusThickMap ((S1.t l).seamParam j z_u).1.1.1 ((S1.t l).seamParam j z_u).1.2.1 p.2.1) := by
      convert hglue using 2; simp [handleToEuc4, hp_eq, p_att]
    rw [hglue'] at hEq
    have hmod_s : torusThickMap ((S1.t l).seamParam j z_u).1.1.1 ((S1.t l).seamParam j z_u).1.2.1 p.2.1 ∈ modelPuncturedTorus4D :=
      ⟨(((S1.t l).seamParam j z_u).1, p.2), ⟨le_of_eq ((S1.t l).seamParam j z_u).2.symm, trivial⟩, rfl⟩
    have hmod_p : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D :=
      ⟨((θ, φ), v), ⟨hQ.le, trivial⟩, rfl⟩
    have hze := (S1.t l).htor_inj j hmod_s hmod_p hEq
    have hQeq := congrArg r2bTorusQ hze
    have hQp : r2bTorusQ (torusThickMap θ.1 φ.1 v.1) = ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
      have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := v.1)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans (mem_closedBall_zero_iff.mp v.2); linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans (mem_closedBall_zero_iff.mp v.2); linarith [(abs_le.mp this).1])
      unfold r2bTorusQ; rw [hu.2.2.1, hu.2.2.2]
    have hQs : r2bTorusQ (torusThickMap ((S1.t l).seamParam j z_u).1.1.1 ((S1.t l).seamParam j z_u).1.2.1 p.2.1) = 1 / 16 := by
      have hu := r2bTorusUnpack_torusThickMap (θ := ((S1.t l).seamParam j z_u).1.1) (φ := ((S1.t l).seamParam j z_u).1.2) (v := p.2.1)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2); linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2); linarith [(abs_le.mp this).1])
      unfold r2bTorusQ; rw [hu.2.2.1, hu.2.2.2]; exact ((S1.t l).seamParam j z_u).2
    rw [hQs, hQp] at hQeq; linarith
  have hInt_no_Kno : ∀ θ φ : BoundaryS1, ∀ v : ClosedD2,
      (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      G (torusThickMap θ.1 φ.1 v.1) ∉ K_no_bB := fun θ φ v hQ hK =>
    hK.elim
      (fun hE => Set.disjoint_left.mp hTor_disj_Kext ⟨_, ⟨((θ, φ), v), ⟨hQ.le, trivial⟩, rfl⟩, rfl⟩ hE)
      (hInt_no_ret θ φ v hQ)
  -- Helper: given any `g` avoiding `S1.B.swarmRetainedBase S1.ρ l`, find `η_Q > 0` so `g` avoids `{Q ≤ 1/16 + 2 * η_Q}`:
  have hGetSeamGap : ∀ g : Euc 2 → M, ContinuousOn g parabLens2D →
      Disjoint (g '' parabLens2D) (S1.B.swarmRetainedBase S1.ρ l) →
      ∃ η_Q : ℝ, 0 < η_Q ∧ η_Q < 1 / 16 ∧
        ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : ClosedD2, (θ, φ) ∈ torusPunctured2D →
          ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q →
          g p ≠ G (torusThickMap θ.1 φ.1 v.1) := fun g hg_c hg_d => by
    let K_seam : Set Euc4 := mkT '' (torusPuncturedBdry ×ˢ Metric.closedBall (0 : Euc 2) 1)
    have hKseam_cpt : IsCompact K_seam := by
      have hB_cl : IsClosed torusPuncturedBdry :=
        isClosed_eq (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)) continuous_const
      exact (hB_cl.isCompact.prod (isCompact_closedBall (0 : Euc 2) 1)).image hmkT_c
    have hg_cl : IsClosed (g '' parabLens2D) := (isCompact_parabLens2D.image_of_continuousOn hg_c).isClosed
    have hSeam_sub_ret : G '' K_seam ⊆ S1.B.swarmRetainedBase S1.ρ l := by
      rintro _ ⟨_, ⟨⟨q, v⟩, ⟨hqB, hv⟩, rfl⟩, rfl⟩
      let z_s : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨q, hqB⟩
      have hsp : ((S1.t l).seamParam j z_s).1 = q := congrArg Subtype.val (((S1.t l).seamParam j).apply_symm_apply _)
      let p_att : attachingRegion := ⟨(⟨z_s.1, sphere_subset_closedBall z_s.2⟩, ⟨v, hv⟩), z_s.2⟩
      have hglue := (S1.t l).hseam_glue j p_att
      rw [show ((S1.t l).seamParam j z_s).1.1.1 = q.1.1 from congrArg (fun x => x.1.1) hsp,
          show ((S1.t l).seamParam j z_s).1.2.1 = q.2.1 from congrArg (fun x => x.2.1) hsp] at hglue
      dsimp only [G, mkT]; rw [← hglue]
      have hu_lt1 : ‖(S1.C l).u j + (S1.δ l).1 j • z_s.1‖ < 1 := by
        have h1 := norm_add_le ((S1.C l).u j) ((S1.δ l).1 j • z_s.1)
        rw [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, norm_eq_one_of_boundaryS1, mul_one] at h1
        linarith [(S1.C l).size_in (S1.δ l) j]
      refine ⟨handleToEuc4 (⟨_, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨v, hv⟩),
        ⟨(⟨_, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨v, hv⟩), fun m => ?_, rfl⟩, rfl⟩
      by_cases hmj : m = j
      · subst hmj; simp [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le, norm_eq_one_of_boundaryS1]
      · have hgap := (S1.C l).size_gap (S1.δ l) hmj
        have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) ((S1.δ l).1 j • z_s.1)
        rw [show ((S1.C l).u m - (S1.C l).u j) - (S1.δ l).1 j • z_s.1 = (S1.C l).u m - ((S1.C l).u j + (S1.δ l).1 j • z_s.1) by abel,
            norm_sub_rev ((S1.C l).u m) ((S1.C l).u j + (S1.δ l).1 j • z_s.1),
            norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le,
            norm_eq_one_of_boundaryS1, mul_one] at htri; linarith
    obtain ⟨r_s, hrs0, hrs_sub⟩ := hKseam_cpt.exists_thickening_subset_open
      (((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j) hg_cl.isOpen_compl)
      (fun z hz => ⟨(S1.t l).htor_dom j (by
          rcases hz with ⟨⟨q, v⟩, ⟨hqB, hv⟩, rfl⟩; exact ⟨(q, ⟨v, hv⟩), ⟨le_of_eq hqB.symm, trivial⟩, rfl⟩),
        fun hm => Set.disjoint_left.mp hg_d hm (hSeam_sub_ret ⟨z, hz, rfl⟩)⟩)
    let badQ : Set (BoundaryS1 × BoundaryS1) :=
      {q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧ ∃ v : ClosedD2, G (torusThickMap q.1.1 q.2.1 v.1) ∈ g '' parabLens2D}
    have hbadQ_cl : IsClosed badQ := by
      let S_prod : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
        (torusPunctured2D ×ˢ Set.univ) ∩ (fun p => G (torusThickMap p.1.1.1 p.1.2.1 p.2.1)) ⁻¹' (g '' parabLens2D)
      have htp_cl : IsClosed torusPunctured2D :=
        isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
      have hSp_cl : IsClosed S_prod := by
        have hcont_S : ContinuousOn (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
            G (torusThickMap p.1.1.1 p.1.2.1 p.2.1)) (torusPunctured2D ×ˢ Set.univ) :=
          ((S1.t l).htor_cd j).continuousOn.comp
            (hmkT_c.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).continuousOn
            fun p hp => (S1.t l).htor_dom j ⟨p, ⟨hp.1, trivial⟩, rfl⟩
        exact hcont_S.preimage_isClosed_of_isClosed (htp_cl.prod isClosed_univ) hg_cl
      have hEq : badQ = Prod.fst '' S_prod := by
        ext q
        simp only [badQ, S_prod, mem_image, mem_inter_iff, mem_prod, mem_univ, and_true,
          mem_preimage, Prod.exists, exists_and_right, exists_eq_right, mem_setOf_eq]
        exact ⟨fun ⟨hq, v, hv⟩ => ⟨v, hq, hv⟩, fun ⟨v, hq, hv⟩ => ⟨hq, v, hv⟩⟩
      rw [hEq]; exact (hSp_cl.isCompact.image continuous_fst).isClosed
    by_cases hne : badQ.Nonempty
    · let Qf : BoundaryS1 × BoundaryS1 → ℝ := fun q => ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
      have hQf_c : Continuous Qf :=
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)
      obtain ⟨q₀, hq₀_bad, hq₀_min⟩ := hbadQ_cl.isCompact.exists_isMinOn hne hQf_c.continuousOn
      have hQ0_gt : (1 / 16 : ℝ) < Qf q₀ := by
        refine lt_of_le_of_ne hq₀_bad.1 (fun hEq => ?_)
        rcases hq₀_bad.2 with ⟨v, hv⟩
        exact (hrs_sub (Metric.self_subset_thickening hrs0 _ ⟨(q₀, v.1), ⟨hEq.symm, v.2⟩, rfl⟩)).2 hv
      refine ⟨min ((Qf q₀ - 1 / 16) / 3) (1 / 32), lt_min (by linarith) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num), fun p hp θ φ v hq hQle hEq => ?_⟩
      have hle := hq₀_min (show (θ, φ) ∈ badQ from ⟨hq, v, hEq ▸ ⟨p, hp, rfl⟩⟩)
      have : min ((Qf q₀ - 1 / 16) / 3) (1 / 32) ≤ (Qf q₀ - 1 / 16) / 3 := min_le_left _ _
      change Qf q₀ ≤ Qf (θ, φ) at hle; dsimp only [Qf] at hle; linarith
    · refine ⟨1 / 32, by norm_num, by norm_num, fun p hp θ φ v hq _ hEq =>
        hne ⟨(θ, φ), hq, v, hEq ▸ ⟨p, hp, rfl⟩⟩⟩
  -- Shared injectivity radius around `modelPuncturedTorus4D`:
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj_inj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t l).htor_open j) s32c_isCompact_modelPuncturedTorus4D
      ((S1.t l).htor_dom j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j) ((S1.t l).htor_inj j)
  -- Shared radial-thickening helper:
  have hMkNfull_sub : ∀ ε : ℝ, 0 < ε → 2 * ε < r_inj →
      mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
        Metric.thickening r_inj modelPuncturedTorus4D := fun ε hε0 h2ε => by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
    let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hv₀_le : ‖v₀‖ ≤ 1 := by
      dsimp only [v₀]; split_ifs with h1
      · exact h1
      · push Not at h1; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
    refine Metric.mem_thickening_iff.mpr ⟨torusThickMap θ.1 φ.1 v₀, ⟨((θ, φ), ⟨v₀, mem_closedBall_zero_iff.mpr hv₀_le⟩), ⟨hq, trivial⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hdv : ‖v - v₀‖ ≤ 2 * ε := by
      dsimp only [v₀]; split_ifs with h1
      · rw [sub_self, norm_zero]; linarith
      · push Not at h1
        have heq : v - ‖v‖⁻¹ • v = ((‖v‖ - 1) * ‖v‖⁻¹) • v := by
          rw [sub_mul, one_mul, mul_inv_cancel₀ (by linarith : ‖v‖ ≠ 0), sub_smul, one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr (by linarith))),
          mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]; linarith [mem_closedBall_zero_iff.mp hv]
    exact (s31c_norm_torusThickMap_sub_v θ φ v v₀).trans_lt (by linarith)
  have hMkNtrim_sub : ∀ (S_c : Set (BoundaryS1 × BoundaryS1)) (ε r_t : ℝ), 0 < ε → 2 * ε < r_t →
      mkT '' (S_c ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
        Metric.thickening r_t (mkT '' (S_c ×ˢ Metric.closedBall (0 : Euc 2) 1)) := fun S_c ε r_t hε0 h2ε => by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
    let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hv₀_le : ‖v₀‖ ≤ 1 := by
      dsimp only [v₀]; split_ifs with h1
      · exact h1
      · push Not at h1; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
    refine Metric.mem_thickening_iff.mpr ⟨torusThickMap θ.1 φ.1 v₀, ⟨((θ, φ), v₀), ⟨hq, mem_closedBall_zero_iff.mpr hv₀_le⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hdv : ‖v - v₀‖ ≤ 2 * ε := by
      dsimp only [v₀]; split_ifs with h1
      · rw [sub_self, norm_zero]; linarith
      · push Not at h1
        have heq : v - ‖v‖⁻¹ • v = ((‖v‖ - 1) * ‖v‖⁻¹) • v := by
          rw [sub_mul, one_mul, mul_inv_cancel₀ (by linarith : ‖v‖ ≠ 0), sub_smul, one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr (by linarith))),
          mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]; linarith [mem_closedBall_zero_iff.mp hv]
    exact (s31c_norm_torusThickMap_sub_v θ φ v v₀).trans_lt (by linarith)
  -- Shared meridian-cap radial lifter for `(θ, φ) ∈ torusPunctured2D`:
  have hLiftTor : ∀ (θ φ : BoundaryS1) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
      (h2ε : 2 * ε < r_inj) (hqm : (θ, φ) ∈ torusPunctured2D)
      (hCollar_ok : ∀ s : ℝ, 1 < s → s ≤ 1 + ε → ∀ w : BoundaryS1,
        G (torusThickMap θ.1 φ.1 (s • w.1)) ∉ (K_no_bB ∪ v6StepDKbB Qv) ∧
        G (torusThickMap θ.1 φ.1 (s • w.1)) ∈ U_s1)
      (hSmallCap : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) = G (torusThickMap θ.1 φ.1 ((1 + ε') • w.1))) ∧
          Disjoint (Set.range D_tor) ((K_ext_noRet ∪ v6StepDKbB Qv) ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_s1),
      ∃ D_mer : C(ClosedD2, M),
        (∀ w : BoundaryS1, D_mer (boundaryS1ToD2 w) = G (torusThickMap θ.1 φ.1 ((1 + ε) • w.1))) ∧
        Disjoint (Set.range D_mer) (K_no_bB ∪ v6StepDKbB Qv ∪ G '' modelPuncturedTorus4D) ∧
        Set.range D_mer ⊆ U_s1 := fun θ φ ε hε0 hε1 h2ε hqm hCollar_ok hSmallCap => by
    let G_rad : ℝ → BoundaryS1 → M := fun s w => G (torusThickMap θ.1 φ.1 ((min (max 0 s) (1 + ε)) • w.1))
    have hGrad_eq : ∀ s : ℝ, 0 ≤ s → s ≤ 1 + ε → ∀ w : BoundaryS1,
        G_rad s w = G (torusThickMap θ.1 φ.1 (s • w.1)) := fun s hs0 hsle w => by
      dsimp only [G_rad]; rw [max_eq_right hs0, min_eq_left hsle]
    have hNfull_sub := hMkNfull_sub ε hε0 h2ε
    obtain ⟨D_mer, hDm_b, hDm_d, hDm_s⟩ := r2b_lift_meridian_cap_radius (G_rad := G_rad)
      (K_bad := K_no_bB ∪ v6StepDKbB Qv ∪ G '' modelPuncturedTorus4D) (U_shell := U_s1)
      (fun ε₁ ε₂ _ _ => by
        let radC : unitInterval × BoundaryS1 → ℝ := fun p =>
          min (max (0 : ℝ) ((1 - (p.1 : ℝ)) * (1 + ε₂) + (p.1 : ℝ) * (1 + ε₁))) (1 + ε)
        have hradC_c : Continuous radC :=
          (continuous_const.max (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const))).min continuous_const
        have harg_c : Continuous (fun p : unitInterval × BoundaryS1 => mkT ((θ, φ), radC p • p.2.1)) :=
          hmkT_c.comp ((continuous_const (y := (θ, φ))).prodMk (hradC_c.smul (continuous_subtype_val.comp continuous_snd)))
        exact ((S1.t l).htor_cd j).continuousOn.comp_continuous harg_c fun p =>
          hrinj_sub (hNfull_sub ⟨((θ, φ), radC p • p.2.1), ⟨hqm, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (le_min (le_max_left 0 _) (by linarith)),
              norm_eq_one_of_boundaryS1, mul_one]
            exact (min_le_right _ _).trans (by linarith))⟩, rfl⟩))
      hε0
      (by
        obtain ⟨ε₀, hε₀0, hD⟩ := hSmallCap
        refine ⟨min ε₀ ε, lt_min hε₀0 hε0, fun ε' hε'0 hε'le => ?_⟩
        obtain ⟨D, hDb, hDd, hDs⟩ := hD ε' hε'0 (hε'le.trans (min_le_left _ _))
        refine ⟨D, fun w => (hDb w).trans (hGrad_eq (1 + ε') (by linarith) (by linarith [hε'le.trans (min_le_right _ _)]) w).symm,
          hDd.mono_right (by
            rintro y (((hE | hR) | hbB) | hT)
            · exact Or.inl (Or.inl hE)
            · exact Or.inr (hRet_sub_S1 hR)
            · exact Or.inl (Or.inr hbB)
            · exact Or.inr (hTor_sub_S1 hT)), hDs⟩)
      (fun s hs1 hsle w => by
        rw [hGrad_eq s (by linarith) hsle w]
        refine ⟨fun hm => hm.elim (hCollar_ok s hs1 hsle w).1 fun ⟨z, hz, hEq⟩ => ?_, (hCollar_ok s hs1 hsle w).2⟩
        have hmem_s : torusThickMap θ.1 φ.1 (s • w.1) ∈ Metric.thickening r_inj modelPuncturedTorus4D :=
          hNfull_sub ⟨((θ, φ), s • w.1), ⟨hqm, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩
        have hze := hrinj_inj hmem_s (Metric.self_subset_thickening hrinj0 _ hz) hEq.symm
        rcases hz with ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, ⟨_, _⟩, rfl⟩
        have hs4 : -4 < (s • w.1) 0 ∧ -4 < (s • w.1) 1 := by
          have hn : ‖s • w.1‖ = s := by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
          have h0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (s • w.1) 0).trans_eq hn
          have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (s • w.1) 1).trans_eq hn
          exact ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h1).1]⟩
        have hv4 : -4 < v₂.1 0 ∧ -4 < v₂.1 1 := by
          have h0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂.1 0).trans (mem_closedBall_zero_iff.mp v₂.2)
          have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂.1 1).trans (mem_closedBall_zero_iff.mp v₂.2)
          exact ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h1).1]⟩
        have hveq : s • w.1 = v₂.1 := by
          have h1 := (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hs4.1 hs4.2).2.1
          have h2 := (r2bTorusUnpack_torusThickMap (θ := θ₂) (φ := φ₂) hv4.1 hv4.2).2.1
          rw [← h1, ← h2, hze]
        have hvn : ‖s • w.1‖ = s := by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
        linarith [hvn ▸ hveq ▸ mem_closedBall_zero_iff.mp v₂.2])
    exact ⟨D_mer, fun w => (hDm_b w).trans (hGrad_eq (1 + ε) (by linarith) le_rfl w), hDm_d, hDm_s⟩
  -- Case split on `S1.kind l j`:
  cases hk : S1.kind l j with
  | localFill V fill htor_eq hlr hlot hloc hfor hsm =>
    obtain ⟨ε_lf, hεlf0, _, hlf⟩ :=
      v0_stage1_localFill_collar_clear_capBdy Qv hLift S1 hKind l j V fill htor_eq hlr hlot hloc hfor hsm hk
    obtain ⟨η_Q, hηQ0, _, hNoSeam0⟩ := hGetSeamGap f hf_cont (hf_disj.mono_right (subset_union_right.trans subset_union_left))
    let K_seam2 : Set M := G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧
        ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q} ×ˢ
        Metric.closedBall (0 : Euc 2) 1))
    have hKseam2_cpt : IsCompact K_seam2 := by
      have hQ_cl : IsClosed {q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧
          ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q} :=
        (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).inter
        (isClosed_le (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)) continuous_const)
      exact ((hQ_cl.isCompact.prod (isCompact_closedBall (0 : Euc 2) 1)).image hmkT_c).image_of_continuousOn
        (((S1.t l).htor_cd j).continuousOn.mono fun _ ⟨⟨q, v⟩, ⟨hq, hv⟩, hEq⟩ =>
          (S1.t l).htor_dom j ⟨(q, ⟨v, hv⟩), ⟨hq.1, trivial⟩, hEq⟩)
    obtain ⟨δ_C0, hδC0, hδC0_sep⟩ := s32c_compact_closed_pos_dist
      (isCompact_parabLens2D.image_of_continuousOn hf_cont) hKseam2_cpt.isClosed
      (by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hq, hQle⟩, hv⟩, rfl⟩, hEq⟩
        exact hNoSeam0 p hp θ φ ⟨v, hv⟩ hq hQle hEq.symm)
    let S_cov : Set (BoundaryS1 × BoundaryS1) :=
      {q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
    have hScov_cpt : IsCompact S_cov :=
      (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
    obtain ⟨B_pr, surf, hsurf_sm, hsurf_tr⟩ := r2b_torus_local_transv_cover ((S1.t l).htor_open j)
      ((S1.t l).htor_cd j) hScov_cpt fun q hq =>
        (S1.t l).htor_dom j ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨by show (1 / 16 : ℝ) ≤ _; linarith [show 1 / 16 + η_Q / 2 ≤ _ from hq], trivial⟩, rfl⟩
    obtain ⟨W, τ, hW_shell, _, _, _, _, htr, _, _, hQband, hCol_tw, hC0⟩ :=
      v6attack_resmooth_tubed_whitney_band_margin_shell_c0 P.continuous_r
        (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 12)
        (by norm_num : 2 * (1 / 4 : ℝ) + (1 / 4 : ℝ) * (1 / 12 : ℝ) ≤ 1)
        (s32c_r2Whit_lipschitz η_fill)
        hKcur_cl hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj_cur hΦ_shell
        hf_cont hf_bdry hf_disj hf_shell hδC0
        hTor_cl (fun p _ hth hm => Set.disjoint_left.mp hΦ_disj ⟨_, hth, rfl⟩ (Or.inr (hTor_sub_S1 hm)))
        hsurf_sm Set.finite_empty
        (C_pr := 0) (K_c := Fin.elim0) (curve := Fin.elim0) (fun c => Fin.elim0 c) (fun c => Fin.elim0 c)
    obtain ⟨hUf_open, hLens_Uf, hW_cd⟩ := r2b_wCore_contMDiffOn W
    have hW_bdry : ∀ p ∈ parabLensBdry2D, W.wCore p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) :=
      fun p hp => r2b_wCore_bdry_eq W hp
    have hW_avoid : Disjoint (W.wCore '' parabLens2D) (K_no_bB ∪ v6StepDKbB Qv) := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hK
      exact Set.disjoint_left.mp W.disj_K ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
        Metric.self_subset_thickening W.hrW_pos _ ⟨by simp, by simp, hp.1, hp.2.1, hp.2.2⟩, rfl⟩ hK
    have hW_shell' : W.wCore '' parabLens2D ⊆ U_s1 := by
      rintro _ ⟨p, hp, rfl⟩
      exact hW_shell _ ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
        Metric.self_subset_thickening W.hrW_pos _ ⟨by simp, by simp, hp.1, hp.2.1, hp.2.2⟩, rfl⟩
    have hW_noSeam2 : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : ClosedD2, (θ, φ) ∈ torusPunctured2D →
        ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q →
        W.wCore p ≠ G (torusThickMap θ.1 φ.1 v.1) := fun p hp θ φ v hq hQle hEq => by
      have h1 := hδC0_sep (f p) ⟨p, hp, rfl⟩ (W.wCore p)
        (hEq ▸ ⟨_, ⟨((θ, φ), v.1), ⟨⟨hq, hQle⟩, v.2⟩, rfl⟩, rfl⟩)
      have h2 := hC0 p hp; rw [dist_comm] at h2; linarith
    let K_trim0 : Set Euc4 := mkT '' (S_cov ×ˢ Metric.closedBall (0 : Euc 2) 1)
    have hKtrim0_cpt : IsCompact K_trim0 := (hScov_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image hmkT_c
    have hBdry_cl : IsClosed (W.wCore '' parabLensBdry2D) :=
      (s31c_isCompact_parabLensBdry2D.image_of_continuousOn
        (hW_cd.continuousOn.mono (s31c_parabLensBdry2D_subset_parabLens2D.trans hLens_Uf))).isClosed
    have hKtrim0_ok : K_trim0 ⊆ UG ∩ G ⁻¹' (U_s1 ∩ (K_no_bB ∪ v6StepDKbB Qv)ᶜ ∩ (W.wCore '' parabLensBdry2D)ᶜ) := by
      rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv⟩, rfl⟩
      have hQgt : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
        change 1 / 16 + η_Q / 2 ≤ _ at hQ; linarith
      have hmod : torusThickMap θ.1 φ.1 v ∈ modelPuncturedTorus4D := ⟨((θ, φ), ⟨v, hv⟩), ⟨hQgt.le, trivial⟩, rfl⟩
      refine ⟨(S1.t l).htor_dom j hmod, ⟨hS1_shell (hTor_sub_S1 ⟨_, hmod, rfl⟩), fun hK => hK.elim
        (hInt_no_Kno θ φ ⟨v, hv⟩ hQgt) (fun hbB =>
          Set.disjoint_left.mp (hlf (ε_lf / 2) (half_pos hεlf0) (half_le_self hεlf0.le)).2.2
            ⟨_, ⟨((θ, φ), v), ⟨hQgt.le, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv])⟩, rfl⟩, rfl⟩
            (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hbB))⟩,
        fun ⟨p, hpB, hpEq⟩ => by
          rw [hW_bdry p hpB] at hpEq
          exact Set.disjoint_left.mp hΦ_disj
            ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0], Metric.self_subset_thickening hρc0 _ ⟨by simp, by simp, hpB⟩, rfl⟩
            (Or.inr (hTor_sub_S1 ⟨_, hmod, hpEq.symm⟩))⟩
    obtain ⟨r_tr, hrtr0, hrtr_sub⟩ := hKtrim0_cpt.exists_thickening_subset_open
      (((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
        ((hUs1_open.inter hKcur_cl.isOpen_compl).inter hBdry_cl.isOpen_compl)) hKtrim0_ok
    let ε : ℝ := min (min (r_inj / 4) (r_tr / 4)) (min (ε_lf / 4) (1 / 4))
    have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))
    have hε_lt_half : ε < 1 / 2 := by
      have : ε ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith
    have h2ε_inj : 2 * ε < r_inj := by
      have : ε ≤ r_inj / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
    have h2ε_tr : 2 * ε < r_tr := by
      have : ε ≤ r_tr / 4 := (min_le_left _ _).trans (min_le_right _ _); linarith
    have hNfull_rinj := hMkNfull_sub ε hε0 h2ε_inj
    have hNtrim_rtr := hMkNtrim_sub S_cov ε r_tr hε0 h2ε_tr
    obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s, _⟩ := s32c_trimmed_torus_transverse_pushdown_cap
      ((S1.t l).htor_open j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j) hηQ0 hε0 hε_lt_half
      (hNfull_rinj.trans hrinj_sub) (hrinj_inj.mono hNfull_rinj)
      hUf_open hLens_Uf hW_cd hW_avoid hW_shell'
      (Set.disjoint_left.mpr fun _ ⟨z, hz, hEq⟩ hK => (hrtr_sub (hNtrim_rtr hz)).2.1.2 (hEq ▸ hK))
      (fun _ ⟨z, hz, hEq⟩ => hEq ▸ (hrtr_sub (hNtrim_rtr hz)).2.1.1)
      (Set.disjoint_left.mpr fun _ hp ⟨z, hz, hEq⟩ => (hrtr_sub (hNtrim_rtr hz)).2.2 (hEq ▸ hp))
      (fun p hp θ φ v hq hQlt => hW_noSeam2 p hp θ φ v hq (by linarith))
      (fun p hp θ φ hq hEq => by
        by_contra hle; push Not at hle
        exact hW_noSeam2 p hp θ φ ⟨0, mem_closedBall_self zero_le_one⟩ hq (by linarith) hEq)
      (fun p hp θ φ hq hEq => by
        have hQgt : 1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
          by_contra hle; push Not at hle
          exact hW_noSeam2 p hp θ φ ⟨0, mem_closedBall_self zero_le_one⟩ hq (by linarith) hEq
        have hp_tau : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ := by
          have hT : W.wCore p ∈ G '' modelPuncturedTorus4D :=
            ⟨_, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩, hEq.symm⟩
          by_cases hball : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
          · by_contra hnot; exact hQband p hball hnot hT
          · exfalso
            have hE2 := W.core_outer_eq_collarTwist p hp hball
            change W.Ψ_W _ ∈ _ at hT; rw [hE2] at hT
            exact Set.disjoint_left.mp hΦ_disj ⟨_, hCol_tw p hp hball, rfl⟩ (Or.inr (hTor_sub_S1 hT))
        exact hsurf_tr W.wCore p (fun b u hu => htr b p hp_tau u hu) θ φ (by show 1 / 16 + η_Q / 2 ≤ _; linarith))
      (fun θ φ hQgt => by
        have hqm : (θ, φ) ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith
        obtain ⟨_, _, _, γ, _, _, _, _, _, _, _, _, _, hγ0, hγ1, hγ_mem⟩ := s32c_puncturedTorus_path_to_seam θ φ hqm
        refine hLiftTor θ φ ε hε0 hε_lt_half h2ε_inj hqm
          (fun s hs1 hsle w => by
            have hmem : torusThickMap θ.1 φ.1 (s • w.1) ∈ Metric.thickening r_tr K_trim0 :=
              hNtrim_rtr ⟨((θ, φ), s • w.1), ⟨by show 1 / 16 + η_Q / 2 ≤ _; linarith,
                mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by linarith),
                  norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩
            exact ⟨(hrtr_sub hmem).2.1.2, (hrtr_sub hmem).2.1.1⟩)
          (by
            obtain ⟨ε₀, hε₀0, hD⟩ := r2b_stage1_str_torus_cap_path_uncond Qv hLift ownProbe S1 hS1_own S2_r1
              S'.toV0SecondSphereFamilyGen l j γ hγ_mem hγ1 (hKext_cl.union hKbB_cl) hUs1_open
              hSph_disj hSph_shell hBase_avoid_noOwn hS1_shell
              (fun s v hK => hK.elim
                (fun hE => Set.disjoint_left.mp hTor_disj_Kext ⟨_, ⟨(γ s, v), ⟨hγ_mem s, trivial⟩, rfl⟩, rfl⟩ hE)
                (fun hbB => Set.disjoint_left.mp (hlf (ε_lf / 2) (half_pos hεlf0) (half_le_self hεlf0.le)).2.2
                  ⟨_, ⟨(γ s, v.1), ⟨hγ_mem s, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp v.2])⟩, rfl⟩, rfl⟩
                  (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hbB)))
            refine ⟨ε₀, hε₀0, fun ε' hε'0 hε'le => ?_⟩
            obtain ⟨D, hDb, hDd, hDs⟩ := hD ε' hε'0 hε'le
            exact ⟨D, fun w => (hDb w).trans (by rw [hγ0]), hDd, hDs⟩))
    exact ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (hW_bdry p hp), hf'_d, fun p hp => hf'_s ⟨p, hp, rfl⟩⟩
  | parallelTorus m sgn α_par ρ hα hρ0 hρ hA hB =>
    -- Step 1: Clear the narrow wall band `{r2bThetaAbsAlphaClamped θ < α_s} × S¹ × closedBall 0 (1 + ε_w)` `b_B`-freely:
    obtain ⟨α₁, α_s, ε_w, hα₁0, hα₁s, hαs_lt, hεw0, hεw_le, hWallFree, f_w, hfw_c, hfw_b, hfw_d, hfw_s, hfw_noWall, _⟩ :=
      r2b_parTorus_clear_wall_bB_free Qv hLift hCorner_pw S1 hKind hExt l j m sgn α_par ρ hα hρ0 hρ hA hB hk
        hKno_cl hUs1_open hf_cont hf_disj (by rintro _ ⟨p, hp, rfl⟩; exact hf_shell p hp)
        (fun θ φ v h7 => by
          have hQgt : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
            nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
          exact ⟨hInt_no_Kno θ φ v hQgt, hS1_shell (hTor_sub_S1 ⟨_, ⟨((θ, φ), v), ⟨hQgt.le, trivial⟩, rfl⟩, rfl⟩)⟩)
        (by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hT
          rw [hf_bdry p hp] at hT
          exact Set.disjoint_left.mp hΦ_disj
            ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0], Metric.self_subset_thickening hρc0 _ ⟨by simp, by simp, hp⟩, rfl⟩
            (Or.inr (hTor_sub_S1 hT)))
    have hfw_bdry_col : ∀ p ∈ parabLensBdry2D, f_w p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) :=
      fun p hp => (hfw_b p hp).trans (hf_bdry p hp)
    let α_mid : ℝ := (α₁ + α_s) / 2
    have hα₁_mid : α₁ < α_mid := by dsimp only [α_mid]; linarith
    have hαmid_s : α_mid < α_s := by dsimp only [α_mid]; linarith
    -- Step 2: Seam gap `η_Q` for `f_w` and trimmed push-out collar radius `ε` (using fixed `f '' parabLensBdry2D`):
    obtain ⟨η_Q, hηQ0, _, hNoSeam0⟩ := hGetSeamGap f_w hfw_c (hfw_d.mono_right (subset_union_right.trans subset_union_left))
    let S_cov : Set (BoundaryS1 × BoundaryS1) :=
      {q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
    have hScov_cpt : IsCompact S_cov :=
      (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
    let K_trim0 : Set Euc4 := mkT '' (S_cov ×ˢ Metric.closedBall (0 : Euc 2) 1)
    have hKtrim0_cpt : IsCompact K_trim0 := (hScov_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image hmkT_c
    have hBdry_cl : IsClosed (f_w '' parabLensBdry2D) :=
      (s31c_isCompact_parabLensBdry2D.image_of_continuousOn (hfw_c.mono s31c_parabLensBdry2D_subset_parabLens2D)).isClosed
    have hKtrim0_ok : K_trim0 ⊆ UG ∩ G ⁻¹' (U_s1 ∩ K_no_bBᶜ ∩ (f_w '' parabLensBdry2D)ᶜ) := by
      rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv⟩, rfl⟩
      have hQgt : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
        change 1 / 16 + η_Q / 2 ≤ _ at hQ; linarith
      have hmod : torusThickMap θ.1 φ.1 v ∈ modelPuncturedTorus4D := ⟨((θ, φ), ⟨v, hv⟩), ⟨hQgt.le, trivial⟩, rfl⟩
      refine ⟨(S1.t l).htor_dom j hmod, ⟨hS1_shell (hTor_sub_S1 ⟨_, hmod, rfl⟩), hInt_no_Kno θ φ ⟨v, hv⟩ hQgt⟩,
        fun ⟨p, hpB, hpEq⟩ => by
          rw [hfw_bdry_col p hpB] at hpEq
          exact Set.disjoint_left.mp hΦ_disj
            ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0], Metric.self_subset_thickening hρc0 _ ⟨by simp, by simp, hpB⟩, rfl⟩
            (Or.inr (hTor_sub_S1 ⟨_, hmod, hpEq.symm⟩))⟩
    obtain ⟨r_tr, hrtr0, hrtr_sub⟩ := hKtrim0_cpt.exists_thickening_subset_open
      (((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
        ((hUs1_open.inter hKno_cl.isOpen_compl).inter hBdry_cl.isOpen_compl)) hKtrim0_ok
    let ε : ℝ := min (min (r_inj / 4) (r_tr / 4)) (min (ε_w / 2) (1 / 4))
    have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))
    have h2ε_inj : 2 * ε < r_inj := by
      have : ε ≤ r_inj / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
    have h2ε_tr : 2 * ε < r_tr := by
      have : ε ≤ r_tr / 4 := (min_le_left _ _).trans (min_le_right _ _); linarith
    have h2ε_w : 2 * ε ≤ ε_w := by
      have : ε ≤ ε_w / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
    have hε_lt_half : ε < 1 / 2 := by
      have : ε ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith
    have hNfull_rinj := hMkNfull_sub ε hε0 h2ε_inj
    have hNtrim_rtr := hMkNtrim_sub S_cov ε r_tr hε0 h2ε_tr
    -- Step 3: Compact guard `K_seam2 ∪ K_wall_mid` disjoint from `f_w '' parabLens2D`, then `03D1B` resmooth!
    let K_seam2 : Set M := G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧
        ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q} ×ˢ
        Metric.closedBall (0 : Euc 2) 1))
    have hKseam2_cpt : IsCompact K_seam2 := by
      have hQ_cl : IsClosed {q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧
          ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q} :=
        (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).inter
        (isClosed_le (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)) continuous_const)
      exact ((hQ_cl.isCompact.prod (isCompact_closedBall (0 : Euc 2) 1)).image hmkT_c).image_of_continuousOn
        (((S1.t l).htor_cd j).continuousOn.mono fun _ ⟨⟨q, v⟩, ⟨hq, hv⟩, hEq⟩ =>
          (S1.t l).htor_dom j ⟨(q, ⟨v, hv⟩), ⟨hq.1, trivial⟩, hEq⟩)
    let K_wall_mid : Set M := G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α_mid} ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))
    have hWallMid_in_tp : ∀ q : BoundaryS1 × BoundaryS1, r2bThetaAbsAlphaClamped q.1.1 ≤ α_mid → q ∈ torusPunctured2D := fun q hq => by
      have hgt := s31c_absAlphaClamped_lt_quarter_norm_gt (hq.trans_lt (hαmid_s.trans hαs_lt))
      show (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖q.2.1 - torusBaseE0‖]
    have hKwallMid_cpt : IsCompact K_wall_mid := by
      have hW_cl : IsClosed {q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α_mid} :=
        isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp continuous_fst)
          continuous_const
      exact ((hW_cl.isCompact.prod (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε))).image hmkT_c).image_of_continuousOn
        (((S1.t l).htor_cd j).continuousOn.mono fun _ ⟨⟨q, v⟩, ⟨hq, hv⟩, hEq⟩ =>
          hrinj_sub (hNfull_rinj ⟨(q, v), ⟨hWallMid_in_tp q hq, hv⟩, hEq⟩))
    obtain ⟨δ_C0, hδC0, hδC0_sep⟩ := s32c_compact_closed_pos_dist
      (isCompact_parabLens2D.image_of_continuousOn hfw_c) (hKseam2_cpt.union hKwallMid_cpt).isClosed
      (by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hG
        rcases hG with ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hq, hQle⟩, hv⟩, rfl⟩, hEq⟩ | ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hαle, hv⟩, rfl⟩, hEq⟩
        · exact hNoSeam0 p hp θ φ ⟨v, hv⟩ hq hQle hEq.symm
        · exact hfw_noWall p hp θ φ v (hαle.trans_lt hαmid_s) (by linarith [mem_closedBall_zero_iff.mp hv]) hEq.symm)
    obtain ⟨B_pr, surf, hsurf_sm, hsurf_tr⟩ := r2b_torus_local_transv_cover ((S1.t l).htor_open j)
      ((S1.t l).htor_cd j) hScov_cpt fun q hq =>
        (S1.t l).htor_dom j ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨by show (1 / 16 : ℝ) ≤ _; linarith [show 1 / 16 + η_Q / 2 ≤ _ from hq], trivial⟩, rfl⟩
    obtain ⟨W, τ, hW_shell, _, _, _, _, htr, _, _, hQband, hCol_tw, hC0⟩ :=
      v6attack_resmooth_tubed_whitney_band_margin_shell_c0 P.continuous_r
        (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 12)
        (by norm_num : 2 * (1 / 4 : ℝ) + (1 / 4 : ℝ) * (1 / 12 : ℝ) ≤ 1)
        (s32c_r2Whit_lipschitz η_fill)
        hKcur_cl hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj_cur hΦ_shell
        hfw_c hfw_bdry_col hfw_d (fun p hp => hfw_s ⟨p, hp, rfl⟩) hδC0
        hTor_cl (fun p _ hth hm => Set.disjoint_left.mp hΦ_disj ⟨_, hth, rfl⟩ (Or.inr (hTor_sub_S1 hm)))
        hsurf_sm Set.finite_empty
        (C_pr := 0) (K_c := Fin.elim0) (curve := Fin.elim0) (fun c => Fin.elim0 c) (fun c => Fin.elim0 c)
    obtain ⟨hUf_open, hLens_Uf, hW_cd⟩ := r2b_wCore_contMDiffOn W
    have hW_bdry : ∀ p ∈ parabLensBdry2D, W.wCore p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) :=
      fun p hp => r2b_wCore_bdry_eq W hp
    have hW_bdry_eq_fw : W.wCore '' parabLensBdry2D = f_w '' parabLensBdry2D := by
      ext y; constructor <;> rintro ⟨p, hp, rfl⟩
      · exact ⟨p, hp, (hfw_bdry_col p hp).trans (hW_bdry p hp).symm⟩
      · exact ⟨p, hp, (hW_bdry p hp).trans (hfw_bdry_col p hp).symm⟩
    have hW_avoid : Disjoint (W.wCore '' parabLens2D) (K_no_bB ∪ v6StepDKbB Qv) := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hK
      exact Set.disjoint_left.mp W.disj_K ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
        Metric.self_subset_thickening W.hrW_pos _ ⟨by simp, by simp, hp.1, hp.2.1, hp.2.2⟩, rfl⟩ hK
    have hW_shell' : W.wCore '' parabLens2D ⊆ U_s1 := by
      rintro _ ⟨p, hp, rfl⟩
      exact hW_shell _ ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
        Metric.self_subset_thickening W.hrW_pos _ ⟨by simp, by simp, hp.1, hp.2.1, hp.2.2⟩, rfl⟩
    have hW_noSeam2 : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : ClosedD2, (θ, φ) ∈ torusPunctured2D →
        ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q →
        W.wCore p ≠ G (torusThickMap θ.1 φ.1 v.1) := fun p hp θ φ v hq hQle hEq => by
      have h1 := hδC0_sep (f_w p) ⟨p, hp, rfl⟩ (W.wCore p)
        (Or.inl (hEq ▸ ⟨_, ⟨((θ, φ), v.1), ⟨⟨hq, hQle⟩, v.2⟩, rfl⟩, rfl⟩))
      have h2 := hC0 p hp; rw [dist_comm] at h2; linarith
    have hW_noWall : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        r2bThetaAbsAlphaClamped θ.1 ≤ α_mid → ‖v‖ ≤ 1 + 2 * ε →
        W.wCore p ≠ G (torusThickMap θ.1 φ.1 v) := fun p hp θ φ v hαle hv hEq => by
      have h1 := hδC0_sep (f_w p) ⟨p, hp, rfl⟩ (W.wCore p)
        (Or.inr (hEq ▸ ⟨_, ⟨((θ, φ), v), ⟨hαle, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, rfl⟩))
      have h2 := hC0 p hp; rw [dist_comm] at h2; linarith
    -- Step 4: Wall-guarded trimmed-torus push-down via `R2B_05B4B1.r2b_parTorus_trimmed_pushdown_nobB`!
    obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ := r2b_parTorus_trimmed_pushdown_nobB
      ((S1.t l).htor_open j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j)
      hηQ0 hε0 hε_lt_half hα₁_mid
      (hNfull_rinj.trans hrinj_sub) (hrinj_inj.mono hNfull_rinj)
      hUf_open hLens_Uf hW_cd hW_avoid hW_shell'
      (Set.disjoint_left.mpr fun _ ⟨z, hz, hEq⟩ hK => (hrtr_sub (hNtrim_rtr hz)).2.1.2 (hEq ▸ hK))
      (fun _ ⟨z, hz, hEq⟩ => hEq ▸ (hrtr_sub (hNtrim_rtr hz)).2.1.1)
      (fun θ φ hα hq v hv => (hWallFree θ hα φ v hq (by linarith)).2)
      hW_noWall
      (by rw [hW_bdry_eq_fw]; exact Set.disjoint_left.mpr fun _ hp ⟨z, hz, hEq⟩ => (hrtr_sub (hNtrim_rtr hz)).2.2 (hEq ▸ hp))
      (fun p hp θ φ v hq hQlt => hW_noSeam2 p hp θ φ v hq (by linarith))
      (fun p hp θ φ hq hEq => by
        by_contra hle; push Not at hle
        exact hW_noSeam2 p hp θ φ ⟨0, mem_closedBall_self zero_le_one⟩ hq (by linarith) hEq)
      (fun p hp θ φ hq hEq => by
        have hQgt : 1 / 16 + η_Q < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
          by_contra hle; push Not at hle
          exact hW_noSeam2 p hp θ φ ⟨0, mem_closedBall_self zero_le_one⟩ hq (by linarith) hEq
        have hp_tau : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ := by
          have hT : W.wCore p ∈ G '' modelPuncturedTorus4D :=
            ⟨_, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩, hEq.symm⟩
          by_cases hball : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
          · by_contra hnot; exact hQband p hball hnot hT
          · exfalso
            have hE2 := W.core_outer_eq_collarTwist p hp hball
            change W.Ψ_W _ ∈ _ at hT; rw [hE2] at hT
            exact Set.disjoint_left.mp hΦ_disj ⟨_, hCol_tw p hp hball, rfl⟩ (Or.inr (hTor_sub_S1 hT))
        exact hsurf_tr W.wCore p (fun b u hu => htr b p hp_tau u hu) θ φ (by show 1 / 16 + η_Q / 2 ≤ _; linarith))
      (fun θ φ hQgt hαgt => by
        have hqm : (θ, φ) ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith
        obtain ⟨γ, hγ0, hγ1, hγ_props⟩ := r2b_parTorus_punctured_cyl_path_to_seam hα₁0
          (hα₁s.trans hαs_lt) (s31c_absAlphaClamped_e0_ge (hα₁s.trans hαs_lt)) θ φ hqm hαgt.le
        refine hLiftTor θ φ ε hε0 hε_lt_half h2ε_inj hqm
          (fun s hs1 hsle w => by
            have hmem : torusThickMap θ.1 φ.1 (s • w.1) ∈ Metric.thickening r_tr K_trim0 :=
              hNtrim_rtr ⟨((θ, φ), s • w.1), ⟨by show 1 / 16 + η_Q / 2 ≤ _; linarith,
                mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by linarith),
                  norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩
            refine ⟨fun hm => hm.elim (hrtr_sub hmem).2.1.2 ?_, (hrtr_sub hmem).2.1.1⟩
            exact (hWallFree θ hαgt.le φ (s • w.1) hqm (by
              rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)).2)
          (by
            obtain ⟨ε₀, hε₀0, hD⟩ := r2b_stage1_str_torus_cap_path_uncond Qv hLift ownProbe S1 hS1_own S2_r1
              S'.toV0SecondSphereFamilyGen l j γ (fun s => (hγ_props s).1) hγ1 (hKext_cl.union hKbB_cl) hUs1_open
              hSph_disj hSph_shell hBase_avoid_noOwn hS1_shell
              (fun s v hK => hK.elim
                (fun hE => Set.disjoint_left.mp hTor_disj_Kext ⟨_, ⟨(γ s, v), ⟨(hγ_props s).1, trivial⟩, rfl⟩, rfl⟩ hE)
                (fun hbB => (hWallFree (γ s).1 (hγ_props s).2 (γ s).2 v.1 (hγ_props s).1
                  (by linarith [mem_closedBall_zero_iff.mp v.2])).2 hbB))
            refine ⟨ε₀, hε₀0, fun ε' hε'0 hε'le => ?_⟩
            obtain ⟨D, hDb, hDd, hDs⟩ := hD ε' hε'0 hε'le
            exact ⟨D, fun w => (hDb w).trans (by rw [hγ0]), hDd, hDs⟩))
    exact ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (hW_bdry p hp), hf'_d, fun p hp => hf'_s ⟨p, hp, rfl⟩⟩

end SingleStage1Clear

/-! ## Section 3: Full Pass-1 Obstruction-14-Free, `b_B`-Free Stage-1 Clearing (`K_s2_far`-Preserving!) -/

section FullStage1Clear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Far Stage-2 body union: all Stage-2 branch bodies `(S2_r1.GA/GB k j).bodyCarrier` whose
entire carrier lies outside `{dist (r p₀) (r y) < (11 / 100) * extra05_r2WhitRadius η_fill (r p₀)}`. -/
def s31cFarStage2Bodies
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (p₀ : M) : Set M :=
  ⋃ k : Qv.Q.S.κ, ⋃ j : Fin (S1.T k).stage.toThickened.genus, ⋃ isB : Bool,
    ⋃ (_ : ∀ y ∈ (if isB then (S2_r1.GB k j).bodyCarrier else (S2_r1.GA k j).bodyCarrier),
      (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀) ≤ dist (r p₀) (r y)),
      (if isB then (S2_r1.GB k j).bodyCarrier else (S2_r1.GA k j).bodyCarrier)

lemma s31cFarStage2Bodies_isClosed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (p₀ : M) :
    IsClosed (s31cFarStage2Bodies Qv hLift S1 S2_r1 p₀) := by
  have hlf := s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1
  refine (hlf.subset fun k => ?_).isClosed_iUnion fun k => ?_
  · rintro y hy
    rcases Set.mem_iUnion.mp hy with ⟨j, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨isB, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨_, hy⟩
    cases isB
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩))
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  · refine isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun isB => isClosed_iUnion_of_finite fun _ => ?_
    have hstage {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} (S : SmoothModelGrope4D b' 1) :
        S.bodyCarrier = S.stage.toThickened.thickening :=
      subset_antisymm
        (union_subset (union_subset Subset.rfl (iUnion_subset S.stage.toThickened.basisA_subset))
          (iUnion_subset S.stage.toThickened.basisB_subset))
        (subset_union_left.trans subset_union_left)
    cases isB
    · rw [hstage (S2_r1.GA k j)]; exact (S2_r1.GA k j).stage.toThickened.isCompact_thickening.isClosed
    · rw [hstage (S2_r1.GB k j)]; exact (S2_r1.GB k j).stage.toThickened.isCompact_thickening.isClosed

lemma s31cFarStage2Bodies_dist_ge
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    {p₀ y : M} (hy : y ∈ s31cFarStage2Bodies Qv hLift S1 S2_r1 p₀) :
    (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀) ≤ dist (r p₀) (r y) := by
  rcases Set.mem_iUnion.mp hy with ⟨k, hy⟩
  rcases Set.mem_iUnion.mp hy with ⟨j, hy⟩
  rcases Set.mem_iUnion.mp hy with ⟨isB, hy⟩
  rcases Set.mem_iUnion.mp hy with ⟨hfar, hy⟩
  exact hfar y hy

set_option maxHeartbeats 1800000 in
/-- **Full Pass-1 Obstruction-14-Free, `b_B`-Free, `K_s2_far`-Preserving Stage-1 Clearing
(`s31c_clear_all_stage1_nobB`)**:
Given a continuous `(1/10) * R`-shell raw Whitney disc `f_raw` (from `S31C_02A`) with smooth collar
`Φ_col` avoiding `v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪ ⋃ l, (S1.T l).stage.toThickened.thickening`,
clears ALL Stage-1 thickenings `⋃ l, (S1.T l).stage.toThickened.thickening` inside the `(1/4) * R`-shell
while preserving:
- `parabLensBdry2D` (`f_s1 p = Φ_col !₄[0, p 0, p 1, 0]`),
- ALL of `v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv`, AND
- ALL far Stage-2 bodies `s31cFarStage2Bodies Qv hLift S1 S2_r1 p₀` (so every Stage-2 body meeting `f_s1`
  is guaranteed to lie in the `(11/100) * R` trigger zone of `s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell`!). -/
theorem s31c_clear_all_stage1_nobB
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W3.toV2.M_B)
    (hSph_capBdy : ∀ m, Disjoint (Set.range (S'.sphere m).core) (v6StepDKbB Qv))
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening)))
    {f_raw : Euc 2 → M} (hf_cont : ContinuousOn f_raw parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f_raw p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f_raw '' parabLens2D) (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv))
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f_raw p)) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) :
    ∃ f_s1 : Euc 2 → M,
      ContinuousOn f_s1 parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_s1 p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f_s1 '' parabLens2D)
        (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv ∪
          (⋃ l, (S1.T l).stage.toThickened.thickening) ∪
          s31cFarStage2Bodies Qv hLift S1 S2_r1 p₀) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f_s1 p)) < (1 / 4 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) := by
  classical
  let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
  have hRpos : 0 < R := ControlRadius.pos _ _
  have hr_proper : IsProperMap r := isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
  let K_ball : Set M := r ⁻¹' Metric.closedBall (r p₀) ((1 / 10 : ℝ) * R)
  have hKball_cpt : IsCompact K_ball := hr_proper.isCompact_preimage (s31c_isCompact_closedBall_halfLine _ _)
  have hS1_lf : LocallyFinite (fun l : Qv.Q.S.κ => (S1.T l).stage.toThickened.thickening) :=
    (s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1).subset fun _ => subset_union_left.trans subset_union_left
  let S_near : Set Qv.Q.S.κ :=
    {l : Qv.Q.S.κ | ∃ y ∈ (S1.T l).stage.toThickened.thickening, dist (r p₀) (r y) < (1 / 10 : ℝ) * R}
  have hSnear_fin : S_near.Finite :=
    (hS1_lf.finite_nonempty_inter_compact hKball_cpt).subset fun l ⟨y, hyS1, hyd⟩ =>
      ⟨y, hyS1, show dist (r y) (r p₀) ≤ (1 / 10 : ℝ) * R by rw [dist_comm]; exact hyd.le⟩
  let F_s1 : Finset Qv.Q.S.κ := hSnear_fin.toFinset
  have hmem_Fs1 : ∀ l : Qv.Q.S.κ, l ∈ F_s1 ↔
      ∃ y ∈ (S1.T l).stage.toThickened.thickening, dist (r p₀) (r y) < (1 / 10 : ℝ) * R := fun l =>
    hSnear_fin.mem_toFinset
  let K_s1_far : Set M := ⋃ l : Qv.Q.S.κ, ⋃ (_ : l ∉ F_s1), (S1.T l).stage.toThickened.thickening
  have hKs1_cl : IsClosed K_s1_far := by
    refine (hS1_lf.subset fun l => ?_).isClosed_iUnion fun l => isClosed_iUnion_of_finite fun _ =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed
    rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, hy⟩; exact hy
  have hKs1_dist : ∀ y ∈ K_s1_far, (1 / 10 : ℝ) * R ≤ dist (r p₀) (r y) := fun y hy => by
    rcases Set.mem_iUnion.mp hy with ⟨l, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨hl, hy⟩
    by_contra hlt; push Not at hlt
    exact hl ((hmem_Fs1 l).mpr ⟨y, hy, hlt⟩)
  let K_s2_far : Set M := s31cFarStage2Bodies Qv hLift S1 S2_r1 p₀
  have hKs2_cl : IsClosed K_s2_far := s31cFarStage2Bodies_isClosed Qv hLift S1 S2_r1 p₀
  let K_base : Set M := v0Stage4Obs_noCapBdy Qv ∪ K_s1_far ∪ K_s2_far
  have hKbase_cl : IsClosed K_base :=
    ((v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hKs1_cl).union hKs2_cl
  have hKbB_cl : IsClosed (v6StepDKbB Qv) := s31c_v6StepDKbB_isClosed Qv
  -- Shell containment for every `l ∈ F_s1`:
  have hNear_shells : ∀ l ∈ F_s1,
      (∀ y ∈ (S1.T l).stage.toThickened.thickening, dist (r p₀) (r y) < (101 / 1000 : ℝ) * R) ∧
      (∀ y ∈ Set.range (S'.sphere l).core, dist (r p₀) (r y) < (23 / 100 : ℝ) * R) := fun l hl => by
    obtain ⟨y₁, hy₁, hd₁⟩ := (hmem_Fs1 l).mp hl
    exact s32c_stage1_and_sphere_in_quarter_shell Qv hLift S1 S2_r1 S'.toV0SecondSphereFamilyGen l hy₁ hd₁
  -- `S'.sphere l` avoids `v0Stage4Obs_noCapBdy Qv`, `K_s1_far` (`l ∈ F_s1`), `K_s2_far`, foreign `S1.T l'`, own tori, and `v6StepDKbB Qv`:
  have hSph_disj_obs : ∀ l : Qv.Q.S.κ, Disjoint (Set.range (S'.sphere l).core) (v0Stage4Obs_noCapBdy Qv) := fun l => by
    rw [Set.disjoint_left]; intro y hy hObs
    rcases hObs with (hW | hCol) | hNS
    · exact Set.disjoint_left.mp (S'.sphere l).disjoint_K ((S'.sphere l).range_core_subset hy) hW
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (S'.hDisj_collar l m) hy (Set.image_subset_range _ _ hm)
    · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
      exact Set.disjoint_left.mp (S'.hDisj_neckSlab l m) hy hm
  have hSph_disj_foreignS1 : ∀ l l' : Qv.Q.S.κ, l' ≠ l →
      Disjoint (Set.range (S'.sphere l).core) (S1.T l').stage.toThickened.thickening := fun l l' hne => by
    rw [S1.stage1_thickening_eq l', Set.disjoint_union_right]
    exact ⟨S'.hDisj_foreignBase l l' hne.symm,
      Set.disjoint_iUnion_right.mpr fun j => S'.hDisj_tor l l' j⟩
  have hSph_disj_Ks2 : ∀ l : Qv.Q.S.κ, Disjoint (Set.range (S'.sphere l).core) K_s2_far := fun l => by
    rw [Set.disjoint_left]; intro y hy h2
    rcases Set.mem_iUnion.mp h2 with ⟨k, h2⟩
    rcases Set.mem_iUnion.mp h2 with ⟨j, h2⟩
    rcases Set.mem_iUnion.mp h2 with ⟨isB, h2⟩
    rcases Set.mem_iUnion.mp h2 with ⟨_, h2⟩
    cases isB
    · exact Set.disjoint_left.mp (S'.hDisj_s2Body l k j) hy (Or.inl h2)
    · exact Set.disjoint_left.mp (S'.hDisj_s2Body l k j) hy (Or.inr h2)
  have hΦ_disj_Ks2 : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_s2_far :=
    Set.disjoint_left.mpr fun y hy h2 => by
      linarith [hΦ_shell y hy, s31cFarStage2Bodies_dist_ge Qv hLift S1 S2_r1 h2, hRpos]
  have hΦ_shell_q : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D, dist (r p₀) (r y) < (1 / 4 : ℝ) * R :=
    fun y hy => by linarith [hΦ_shell y hy, hRpos]
  -- Finite induction over `S ⊆ F_s1`!
  have hInd : ∀ S : Finset Qv.Q.S.κ, S ⊆ F_s1 →
      ∃ f_S : Euc 2 → M,
        ContinuousOn f_S parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f_S p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f_S '' parabLens2D)
          (K_base ∪ v6StepDKbB Qv ∪ (⋃ l ∈ S, (S1.T l).stage.toThickened.thickening)) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f_S p)) < (1 / 4 : ℝ) * R) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f_raw, hf_cont, hf_bdry, ?_, fun p hp => by linarith [hf_shell p hp, hRpos]⟩
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hBad
      rcases hBad with (((hObs | hS1f) | hS2f) | hbB) | hEmp
      · exact Set.disjoint_left.mp hf_disj ⟨p, hp, rfl⟩ (Or.inl hObs)
      · linarith [hf_shell p hp, hKs1_dist _ hS1f, hRpos]
      · linarith [hf_shell p hp, s31cFarStage2Bodies_dist_ge Qv hLift S1 S2_r1 hS2f, hRpos]
      · exact Set.disjoint_left.mp hf_disj ⟨p, hp, rfl⟩ (Or.inr hbB)
      · simp at hEmp
    | @insert l S hlS ih =>
      intro hsub
      have hlF : l ∈ F_s1 := hsub (Finset.mem_insert_self l S)
      have hS_sub : S ⊆ F_s1 := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨f_S, hfS_c, hfS_b, hfS_d, hfS_s⟩ := ih hS_sub
      let K_S : Set M := K_base ∪ (⋃ l' ∈ S, (S1.T l').stage.toThickened.thickening)
      have hKS_cl : IsClosed K_S :=
        hKbase_cl.union (isClosed_biUnion_finset fun l' _ => (S1.T l').stage.toThickened.isCompact_thickening.isClosed)
      have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := fun y hy => by
        rw [S1.stage1_thickening_eq l]; exact Or.inl hy
      have hSph_disj_KS : Disjoint (Set.range (S'.sphere l).core) (K_S ∪ v6StepDKbB Qv) := by
        rw [Set.disjoint_left]; intro y hy hBad
        rcases hBad with (((hObs | hS1f) | hS2f) | hPrev) | hbB
        · exact Set.disjoint_left.mp (hSph_disj_obs l) hy hObs
        · rcases Set.mem_iUnion.mp hS1f with ⟨l', hS1f⟩
          rcases Set.mem_iUnion.mp hS1f with ⟨hl'F, hS1f⟩
          have hne : l' ≠ l := fun h => hl'F (h ▸ hlF)
          exact Set.disjoint_left.mp (hSph_disj_foreignS1 l l' hne) hy hS1f
        · exact Set.disjoint_left.mp (hSph_disj_Ks2 l) hy hS2f
        · rcases Set.mem_iUnion₂.mp hPrev with ⟨l', hl'S, hl'm⟩
          have hne : l' ≠ l := fun h => hlS (h ▸ hl'S)
          exact Set.disjoint_left.mp (hSph_disj_foreignS1 l l' hne) hy hl'm
        · exact Set.disjoint_left.mp (hSph_capBdy l) hy hbB
      have hΦ_disj_KS : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
          (K_S ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) := by
        rw [Set.disjoint_left]; intro y hy hBad
        rcases hBad with ((((hObs | hS1f) | hS2f) | hPrev) | hbB) | hOwn
        · exact Set.disjoint_left.mp hΦ_disj hy (Or.inl (Or.inl hObs))
        · rcases Set.mem_iUnion.mp hS1f with ⟨l', hS1f⟩
          rcases Set.mem_iUnion.mp hS1f with ⟨_, hS1f⟩
          exact Set.disjoint_left.mp hΦ_disj hy (Or.inr (Set.mem_iUnion.mpr ⟨l', hS1f⟩))
        · exact Set.disjoint_left.mp hΦ_disj_Ks2 hy hS2f
        · rcases Set.mem_iUnion₂.mp hPrev with ⟨l', _, hl'm⟩
          exact Set.disjoint_left.mp hΦ_disj hy (Or.inr (Set.mem_iUnion.mpr ⟨l', hl'm⟩))
        · exact Set.disjoint_left.mp hΦ_disj hy (Or.inl (Or.inr hbB))
        · exact Set.disjoint_left.mp hΦ_disj hy (Or.inr (Set.mem_iUnion.mpr ⟨l, hOwn⟩))
      have hSph_sh_q : Set.range (S'.sphere l).core ⊆ {y : M | dist (r p₀) (r y) < (1 / 4 : ℝ) * R} :=
        fun y hy => by show dist (r p₀) (r y) < (1 / 4 : ℝ) * R; have := (hNear_shells l hlF).2 y hy; linarith [hRpos]
      have hS1_sh_q : (S1.T l).stage.toThickened.thickening ⊆ {y : M | dist (r p₀) (r y) < (1 / 4 : ℝ) * R} :=
        fun y hy => by show dist (r p₀) (r y) < (1 / 4 : ℝ) * R; have := (hNear_shells l hlF).1 y hy; linarith [hRpos]
      have hBase_lt1_KS : ∀ u : Euc 2, ‖u‖ < 1 →
          (∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
          (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_S ∪ v6StepDKbB Qv →
          (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l := fun u hu hret v hK => by
        have hlt := r2b_stage1_base_lt1_avoid_obs_noOwnNeck Qv hLift S1 S2_r1 W3.toV2 l hu hret v
        have hy_ret : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ S1.B.swarmRetainedBase S1.ρ l :=
          ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
            ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), hret, rfl⟩, rfl⟩
        rcases hK with (((hObs | hS1f) | hS2f) | hPrev) | hbB
        · rcases hObs with (hW | hCol) | hNS
          · exact (hlt.1 hW).elim
          · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩; exact (hlt.2.1 m hm).elim
          · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
            by_cases hml : m = l
            · exact hml ▸ hm
            · exact (hlt.2.2.1 m hml hm).elim
        · rcases Set.mem_iUnion.mp hS1f with ⟨l', hS1f⟩
          rcases Set.mem_iUnion.mp hS1f with ⟨hl'F, hS1f⟩
          have hne : l' ≠ l := fun h => hl'F (h ▸ hlF)
          exact (Set.disjoint_left.mp (S1.stage1_pw hne) hS1f (hRet_sub_S1 hy_ret)).elim
        · exfalso; linarith [(hNear_shells l hlF).1 _ (hRet_sub_S1 hy_ret),
            s31cFarStage2Bodies_dist_ge Qv hLift S1 S2_r1 hS2f, hRpos]
        · rcases Set.mem_iUnion₂.mp hPrev with ⟨l', hl'S, hl'm⟩
          have hne : l' ≠ l := fun h => hlS (h ▸ hl'S)
          exact (Set.disjoint_left.mp (S1.stage1_pw hne) hl'm (hRet_sub_S1 hy_ret)).elim
        · exact (hlt.2.2.2 (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hbB)).elim
      -- Step A: Clear `S1.B.swarmRetainedBase S1.ρ l`:
      obtain ⟨f_b, hfb_c, hfb_b, hfb_d, hfb_s⟩ := s31c_stage1_clear_retainedBase_one_nobB Qv hLift hCorner_pw
        ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W3 S' l
        hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_shell_q (hKS_cl.union hKbB_cl)
        (fun y hy => hy.elim (fun h => Or.inl (Or.inl (Or.inl (Or.inl h)))) Or.inr)
        hΦ_disj_KS hSph_disj_KS hSph_sh_q hS1_sh_q
        (fun y hyRet hK => by
          rcases hyRet with ⟨_, ⟨p, hpRet, rfl⟩, rfl⟩
          by_cases hlt1 : ‖(p.1 : Euc 2)‖ < 1
          · exact Or.inr (hBase_lt1_KS p.1.1 hlt1 hpRet p.2 hK)
          · left
            have h1 : ‖(p.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt1)
            let q : outerCollarAnnulus := ⟨(⟨(1 / 2 : ℝ) • p.1.1, mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num), h1]; norm_num)⟩, p.2), by
              change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • p.1.1‖
              rw [norm_smul, Real.norm_of_nonneg (by norm_num), h1]; norm_num⟩
            have hq_le : ‖(q.1.1 : Euc 2)‖ ≤ 1 / 2 := by
              change ‖(1 / 2 : ℝ) • p.1.1‖ ≤ 1 / 2; rw [norm_smul, Real.norm_of_nonneg (by norm_num), h1]; norm_num
            have hcm := (S1.B.base l).closed_inward_match (S1.ρ l) (S1.B.a_room l).2 q hq_le
            have h2u : (2 : ℝ) • q.1.1.1 = p.1.1 := by
              change (2 : ℝ) • ((1 / 2 : ℝ) • p.1.1) = p.1.1
              rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
            rw [h2u] at hcm
            exact ⟨q, by change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • p.1.1‖; rw [norm_smul, Real.norm_of_nonneg (by norm_num), h1]; norm_num, hcm⟩)
        hfS_c hfS_b
        (hfS_d.mono_right (by rintro y (((hB | hPrev) | hbB)); exact Or.inl (Or.inl hB); exact Or.inr hPrev; exact Or.inl (Or.inr hbB)))
        hfS_s
      -- Step B: Inner induction on `n ≤ (S1.C l).g` clearing all tori `j.1 < n`:
      have hTorInd : ∀ n : ℕ, n ≤ (S1.C l).g →
          ∃ f_n : Euc 2 → M,
            ContinuousOn f_n parabLens2D ∧
            (∀ p ∈ parabLensBdry2D, f_n p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
            Disjoint (f_n '' parabLens2D)
              (K_S ∪ S1.B.swarmRetainedBase S1.ρ l ∪ v6StepDKbB Qv ∪
                (⋃ (j : Fin (S1.C l).g) (_ : j.1 < n), (S1.t l).torusMap j '' modelPuncturedTorus4D)) ∧
            (∀ p ∈ parabLens2D, dist (r p₀) (r (f_n p)) < (1 / 4 : ℝ) * R) := by
        intro n
        induction n with
        | zero =>
          intro _
          refine ⟨f_b, hfb_c, hfb_b, ?_, hfb_s⟩
          exact hfb_d.mono_right (by
            rintro y (((hK | hR) | hbB) | hT)
            · exact Or.inl (Or.inl hK)
            · exact Or.inr hR
            · exact Or.inl (Or.inr hbB)
            · rcases Set.mem_iUnion.mp hT with ⟨j, hT⟩; rcases Set.mem_iUnion.mp hT with ⟨hj, _⟩; omega)
        | succ n ihn =>
          intro hle
          obtain ⟨f_n, hfn_c, hfn_b, hfn_d, hfn_s⟩ := ihn (Nat.le_of_succ_le hle)
          let j : Fin (S1.C l).g := ⟨n, hle⟩
          let K_ext_n : Set M :=
            K_S ∪ (⋃ (j' : Fin (S1.C l).g) (_ : j'.1 < n), (S1.t l).torusMap j' '' modelPuncturedTorus4D)
          have hKextn_cl : IsClosed K_ext_n :=
            hKS_cl.union (isClosed_iUnion_of_finite fun j' => isClosed_iUnion_of_finite fun _ =>
              (s31c_stage1_torus_isCompact Qv hLift S1 l j').isClosed)
          obtain ⟨f_n', hfn'_c, hfn'_b, hfn'_d, hfn'_s⟩ := s31c_stage1_clear_torus_one_nobB Qv hLift hCorner_pw
            ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W3 S' l j
            hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_shell_q hKextn_cl
            (fun y hy => Or.inl (Or.inl (Or.inl (Or.inl hy))))
            (hΦ_disj_KS.mono_right (by
              rintro y (((hKS | hPrevT) | hbB) | hOwn)
              · exact Or.inl (Or.inl hKS)
              · rcases Set.mem_iUnion.mp hPrevT with ⟨j', hPrevT⟩
                rcases Set.mem_iUnion.mp hPrevT with ⟨_, hPrevT⟩
                exact Or.inr (by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j', hPrevT⟩))
              · exact Or.inl (Or.inr hbB)
              · exact Or.inr hOwn))
            (by
              rw [Set.disjoint_left]; intro y hy hBad
              rcases hBad with (hKS | hPrevT) | hbB
              · exact Set.disjoint_left.mp hSph_disj_KS hy (Or.inl hKS)
              · rcases Set.mem_iUnion.mp hPrevT with ⟨j', hPrevT⟩
                rcases Set.mem_iUnion.mp hPrevT with ⟨_, hPrevT⟩
                exact Set.disjoint_left.mp (S'.hDisj_tor l l j') hy hPrevT
              · exact Set.disjoint_left.mp hSph_disj_KS hy (Or.inr hbB))
            hSph_sh_q hS1_sh_q
            (fun u hu hret v hK => by
              rcases hK with (hKS | hPrevT) | hbB
              · exact hBase_lt1_KS u hu (fun m => (hret m).le) v (Or.inl hKS)
              · exfalso
                rcases Set.mem_iUnion.mp hPrevT with ⟨j', hPrevT⟩
                rcases Set.mem_iUnion.mp hPrevT with ⟨_, hPrevT⟩
                have hy_ret : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ S1.B.swarmRetainedBase S1.ρ l :=
                  ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
                    ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m => (hret m).le, rfl⟩, rfl⟩
                have hinter : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
                    (S1.B.base l).F (S1.ρ l) ''
                      (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j'‖ = (S1.δ l).1 j'}) := by
                  rw [← (S1.t l).hbase_inter_torus j']; exact ⟨hy_ret, hPrevT⟩
                rcases hinter with ⟨_, ⟨p, hpj', rfl⟩, hEq⟩
                have hOK := (S1.B.base l).chartOK (S1.ρ l)
                have hmem1 : handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v) ∈
                    handleToEuc4 '' {p : StandardHandle | ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} :=
                  ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m => (hret m).le, rfl⟩
                have hmem2 : handleToEuc4 p ∈
                    handleToEuc4 '' {p : StandardHandle | ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} :=
                  ⟨p, fun m => by
                    by_cases hmj : m = j'
                    · subst hmj; exact le_of_eq hpj'.symm
                    · have hgap := (S1.C l).size_gap (S1.δ l) hmj
                      have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j') (p.1.1 - (S1.C l).u j')
                      rw [show ((S1.C l).u m - (S1.C l).u j') - (p.1.1 - (S1.C l).u j') = (S1.C l).u m - p.1.1 by abel,
                          norm_sub_rev ((S1.C l).u m) p.1.1, show ‖p.1.1 - (S1.C l).u j'‖ = (S1.δ l).1 j' from hpj'] at htri
                      linarith, rfl⟩
                have hze := hOK.2.2.2.2.1 hmem2 hmem1 hEq
                have hu_eq : p.1.1 = u := by
                  have := congrArg euc4FstCLM hze
                  simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
                have hpj'' : ‖(p.1 : Euc 2) - (S1.C l).u j'‖ = (S1.δ l).1 j' := hpj'
                rw [hu_eq] at hpj''
                linarith [hret j']
              · exact hBase_lt1_KS u hu (fun m => (hret m).le) v (Or.inr hbB))
            (by
              rw [Set.disjoint_left]; intro y hy hBad
              have hyS1 : y ∈ (S1.T l).stage.toThickened.thickening := by
                rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
              rcases hBad with (((hObs | hS1f) | hS2f) | hPrev) | hPrevT
              · exact Set.disjoint_left.mp (s31c_stage1_torus_avoid_obs_noCapBdy Qv hLift S1 hTorNS l j) hy hObs
              · rcases Set.mem_iUnion.mp hS1f with ⟨l', hS1f⟩
                rcases Set.mem_iUnion.mp hS1f with ⟨hl'F, hS1f⟩
                have hne : l' ≠ l := fun h => hl'F (h ▸ hlF)
                exact Set.disjoint_left.mp (S1.stage1_pw hne) hS1f hyS1
              · linarith [(hNear_shells l hlF).1 y hyS1, s31cFarStage2Bodies_dist_ge Qv hLift S1 S2_r1 hS2f, hRpos]
              · rcases Set.mem_iUnion₂.mp hPrev with ⟨l', hl'S, hl'm⟩
                have hne : l' ≠ l := fun h => hlS (h ▸ hl'S)
                exact Set.disjoint_left.mp (S1.stage1_pw hne) hl'm hyS1
              · rcases Set.mem_iUnion.mp hPrevT with ⟨j', hPrevT⟩
                rcases Set.mem_iUnion.mp hPrevT with ⟨hj'lt, hPrevT⟩
                have hne : j ≠ j' := fun hEq => by
                  have : j.1 = j'.1 := congrArg Fin.val hEq
                  dsimp only [j] at this; omega
                exact Set.disjoint_left.mp ((S1.t l).htor_pw hne) hy hPrevT)
            hfn_c hfn_b
            (hfn_d.mono_right (by
              rintro y (((hKS | hPrevT) | hR) | hbB)
              · exact Or.inl (Or.inl (Or.inl hKS))
              · exact Or.inr hPrevT
              · exact Or.inl (Or.inl (Or.inr hR))
              · exact Or.inl (Or.inr hbB)))
            hfn_s
          refine ⟨f_n', hfn'_c, hfn'_b, hfn'_d.mono_right ?_, hfn'_s⟩
          rintro y (((hKS | hR) | hbB) | hT)
          · exact Or.inl (Or.inl (Or.inl (Or.inl hKS)))
          · exact Or.inl (Or.inl (Or.inr hR))
          · exact Or.inl (Or.inr hbB)
          · rcases Set.mem_iUnion.mp hT with ⟨j', hT⟩
            rcases Set.mem_iUnion.mp hT with ⟨hj'lt, hT⟩
            by_cases hlt : j'.1 < n
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j', Set.mem_iUnion.mpr ⟨hlt, hT⟩⟩))))
            · have heq : j' = j := Fin.ext (by dsimp only [j]; omega)
              exact Or.inr (heq ▸ hT)
      obtain ⟨f_all, hfall_c, hfall_b, hfall_d, hfall_s⟩ := hTorInd (S1.C l).g le_rfl
      refine ⟨f_all, hfall_c, hfall_b, hfall_d.mono_right ?_, hfall_s⟩
      rintro y ((hBase | hbB) | hIns)
      · exact Or.inl (Or.inl (Or.inl (Or.inl hBase)))
      · exact Or.inl (Or.inr hbB)
      · rcases Set.mem_iUnion₂.mp hIns with ⟨l', hl'Ins, hl'm⟩
        rcases Finset.mem_insert.mp hl'Ins with rfl | hl'S
        · rw [S1.stage1_thickening_eq l'] at hl'm
          rcases hl'm with hR | hT
          · exact Or.inl (Or.inl (Or.inr hR))
          · rcases Set.mem_iUnion.mp hT with ⟨j', hj'⟩
            exact Or.inr (Set.mem_iUnion.mpr ⟨j', Set.mem_iUnion.mpr ⟨j'.2, hj'⟩⟩)
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨l', hl'S, hl'm⟩))))
  obtain ⟨f_s1, hfs1_c, hfs1_b, hfs1_d, hfs1_s⟩ := hInd F_s1 Finset.Subset.rfl
  refine ⟨f_s1, hfs1_c, hfs1_b, hfs1_d.mono_right ?_, hfs1_s⟩
  rintro y (((hObs | hbB) | hS1) | hS2f)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hObs)))
  · exact Or.inl (Or.inr hbB)
  · rcases Set.mem_iUnion.mp hS1 with ⟨l, hl⟩
    by_cases hlF : l ∈ F_s1
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨l, hlF, hl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨hlF, hl⟩⟩))))
  · exact Or.inl (Or.inl (Or.inr hS2f))

end FullStage1Clear

#print axioms s31c_trimmed_chart_transverse_pushdown_cap
#print axioms s31c_stage1_clear_retainedBase_one_nobB
#print axioms s31c_stage1_clear_torus_one_nobB
#print axioms s31c_clear_all_stage1_nobB

end Poincare4DModern.Core
