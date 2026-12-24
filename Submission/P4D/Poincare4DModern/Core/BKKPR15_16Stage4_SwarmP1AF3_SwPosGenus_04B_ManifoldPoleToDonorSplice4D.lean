/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_04A_TransversePoleToDonorEuc4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04B0_DonorNormalExpandAndPoleMatch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08E_ActualTwoBankSplicedHandles4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Positive-Genus Link B Manifold Splice (`SwPosGenus_04B`): 4D Pole-to-Donor Framed Splice on `M`
(`BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_04B_ManifoldPoleToDonorSplice4D`)

Compact (`≤16 KB`) manifold lift of `SwPosGenus_04A` via `Sub24_08E` + `Sub24Prot_04B0`:
connects `Sub24Prot_04D`'s `s = 3/2` pole rim
  `(S1.B.base l).F (S1.ρ l) (z_pole.1 + ρ_pole • tgReflY2D b_w ξ, R_hi • θ)`
verbatim onto the literal unreflected (`b_w = true`) `d = 1/2` donor rim
  `((T.torusMap ∘ torusNormalScale (1/2)) ∘ torusChordMap) ((1/4) • tgReflX2D b_q θ, ξ)`
(ready for `SwRSplice_02/03/04` + `Sub24_08E`!), with:
- **ZERO `exp(-M)` radial shrinkage** (requires ONLY `R_hi * (S1.ρ l).1 < (59/64) * r_pole`),
- **ZERO global re-entry** (`A_splice.F '' cdx25B_openAnnulus` disjoint from `D_thin`),
- **full containment** `A_splice.F '' cdx25B_annulus ⊆ T.torusMap '' swarmFullThickTorus4D`,
- **full pole-room + chord-collar decomposition** clearing `S1.T m` and `Z_obs` and staying
  at `R_hi * (S1.ρ l).1 ≤ ‖v_raw‖` throughout the pole room!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

section ManifoldPoleToDonorSplice

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

omit [SecondCountableTopology M] in
private lemma sw04B_isOpen_image_of_bij {f : Euc4 → M} {V U : Set Euc4}
    (hU : IsOpen U) (hUV : U ⊆ V)
    (hcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f V)
    (hbij : ∀ x ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (f x) ∘ f) x)) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxU, rfl⟩
  let e := chartAt Euc4 (f x)
  let W₀ : Set Euc4 := U ∩ f ⁻¹' e.source
  have hW₀_open : IsOpen W₀ := (hcd.continuousOn.mono hUV).isOpen_inter_preimage hU e.open_source
  have hxW : x ∈ W₀ := ⟨hxU, mem_chart_source Euc4 (f x)⟩
  have hcdW : ContDiffOn ℝ ∞ (e ∘ f) W₀ :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
        (hcd.mono (inter_subset_left.trans hUV)) fun _ h => h.2)
  have hbx : Function.Bijective (fderiv ℝ (e ∘ f) x) := hbij x (hUV hxU)
  let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ f) x)
    (LinearMap.ker_eq_bot.mpr hbx.1) (LinearMap.range_eq_top.mpr hbx.2)
  have hsf : HasStrictFDerivAt (e ∘ f) (eL : Euc4 →L[ℝ] Euc4) x :=
    (hcdW.contDiffAt (hW₀_open.mem_nhds hxW)).hasStrictFDerivAt_fderiv (by simp)
  let loc := hsf.toOpenPartialHomeomorph (e ∘ f)
  have hT_open : IsOpen (loc.target ∩ loc.symm ⁻¹' W₀) :=
    loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hW₀_open
  have hN_open : IsOpen (e.source ∩ e ⁻¹' (loc.target ∩ loc.symm ⁻¹' W₀)) :=
    e.continuousOn.isOpen_inter_preimage e.open_source hT_open
  have hfx_N : f x ∈ e.source ∩ e ⁻¹' (loc.target ∩ loc.symm ⁻¹' W₀) := by
    refine ⟨mem_chart_source Euc4 (f x), loc.map_source hsf.mem_toOpenPartialHomeomorph_source, ?_⟩
    have hinv : loc.symm (e (f x)) = x := loc.left_inv hsf.mem_toOpenPartialHomeomorph_source
    change loc.symm (e (f x)) ∈ W₀; rw [hinv]; exact hxW
  refine Filter.mem_of_superset (hN_open.mem_nhds hfx_N) fun y hy => ?_
  let z := loc.symm (e y)
  have hzW : z ∈ W₀ := hy.2.2
  refine ⟨z, hzW.1, ?_⟩
  have heq : e (f z) = e y := loc.right_inv hy.2.1
  exact e.injOn hzW.2 hy.1 heq

private lemma sw04B_halfScale_mem_full {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    torusNormalScale (1 / 2) z ∈ swarmFullThickTorus4D := by
  obtain ⟨θ, φ, v, hθ, hφ, hv, rfl⟩ := hz
  rw [torusNormalScale_torusThickMap hθ hφ hv]
  exact ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ,
    by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith, rfl⟩

private lemma sw04B_donor_chord_props
    {l : Qv.Q.S.κ} {sgn : Bool} {α w : ℝ} {hα : |α| ≤ 1 / 16} {hw0 : 0 < w} {hw32 : w ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w hα hw0 hw32) :
    let F_don := T.torusMap ∘ torusNormalScale (1 / 2)
    let H_don := F_don ∘ torusChordMap
    ∃ U₁ : Set Euc4, IsOpen U₁ ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ H_don U₁ ∧
      (∀ z ∈ U₁, Function.Bijective (fderiv ℝ (chartAt Euc4 (H_don z) ∘ H_don) z)) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        z ∈ U₁ ∧ H_don z ∈ T.torusMap '' swarmFullThickTorus4D) ∧
      Set.InjOn H_don {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 / 4 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        H_don z ∉ F_don '' modelPuncturedTorus4D) := by
  intro F_don H_don
  let U₀ := torusThickOpenDom ∩ torusNormalScale (1 / 2) ⁻¹' T.torusOpenDom
  obtain ⟨hU₀, hFcd, hFbij⟩ := cdx25B2_precomp_regular isOpen_torusThickOpenDom T.htor_open
    T.htor_cd T.htor_bij (contDiffOn_torusNormalScale (1 / 2))
    (fun _ hz => torusNormalScale_bijective_fderiv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hz)
  let U₁ := chordDomA3 ∩ torusChordMap ⁻¹' U₀
  obtain ⟨hU₁, hHcd, hHbij⟩ := cdx25B2_precomp_regular isOpen_chordDomA3 hU₀
    hFcd hFbij chordMap_smooth_A3 chordMap_bijective_fderiv_A3
  have hfull : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      torusChordMap z ∈ swarmFullThickTorus4D := fun z hq hv => by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hq.trans (by norm_num)) hv
  refine ⟨U₁, hU₁, hHcd, hHbij, fun z hq hv => ?_, ?_, ?_⟩
  · have hf := hfull z hq hv
    exact ⟨⟨⟨by change ‖(euc4ToEuc2Prod z).1‖ < 1; linarith,
      by change ‖(euc4ToEuc2Prod z).2‖ < 3 / 2; linarith⟩,
      ⟨(swarmFullThickTorus4D_subset_openDom hf).1, T.htor_dom_full (sw04B_halfScale_mem_full hf)⟩⟩,
      ⟨_, sw04B_halfScale_mem_full hf, rfl⟩⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    have hf1 := hfull z₁ hz₁.1 hz₁.2; have hf2 := hfull z₂ hz₂.1 hz₂.2
    have hts := T.htor_inj_full (sw04B_halfScale_mem_full hf1) (sw04B_halfScale_mem_full hf2) hEq
    have hcm := torusNormalScale_injOn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (swarmFullThickTorus4D_subset_openDom hf1).1 (swarmFullThickTorus4D_subset_openDom hf2).1 hts
    have h1 := (torusChordInv_torusChordMap (by linarith [hz₁.1]) (by linarith [hz₁.2])).2
    have h2 := (torusChordInv_torusChordMap (by linarith [hz₂.1]) (by linarith [hz₂.2])).2
    rw [← h1, ← h2, hcm]
  · intro z hq hv ⟨y, hy, hEq⟩
    have hf1 := hfull z hq.le hv
    have hf2 := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hy
    have hts := T.htor_inj_full (sw04B_halfScale_mem_full hf2) (sw04B_halfScale_mem_full hf1) hEq
    have hcm := torusNormalScale_injOn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (swarmFullThickTorus4D_subset_openDom hf2).1 (swarmFullThickTorus4D_subset_openDom hf1).1 hts
    rcases hy with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hge, _⟩, rfl⟩
    have hq0 : |(euc4ToEuc2Prod z).1 0| ≤ 2 := by
      have h0 : |(euc4ToEuc2Prod z).1 0| ≤ ‖(euc4ToEuc2Prod z).1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4ToEuc2Prod z).1 0
      linarith
    have hq1 : |(euc4ToEuc2Prod z).1 1| ≤ 2 := by
      have h1' : |(euc4ToEuc2Prod z).1 1| ≤ ‖(euc4ToEuc2Prod z).1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4ToEuc2Prod z).1 1
      linarith
    have h1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
    have h2 := torusThickInv_leftInverse (norm_chordS1 hq0) (norm_chordS1 hq1) hv
    unfold torusChordMap at hcm; dsimp only at hcm
    have hθ : θ.1 = chordS1 ((euc4ToEuc2Prod z).1 0) := by
      rw [← h1.1, hcm]; exact h2.1
    have hφ : φ.1 = chordS1 ((euc4ToEuc2Prod z).1 1) := by
      rw [← h1.2.1, hcm]; exact h2.2.1
    change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 at hge
    rw [hθ, hφ, norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1] at hge
    have hsq : (euc4ToEuc2Prod z).1 0 ^ 2 + (euc4ToEuc2Prod z).1 1 ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 := by
      have h := (EuclideanSpace.norm_sq_eq (euc4ToEuc2Prod z).1).symm
      rw [Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h
    rw [hsq] at hge; nlinarith [norm_nonneg (euc4ToEuc2Prod z).1]

/-- **4D Manifold Transverse Pole-to-Donor Framed Splice (`swPosGenus04B_transverse_pole_to_donor_splice`)**:
For any Stage-1 base `l`, strict retained pole `z_pole` (`‖z_pole.1‖ < Qv.Q.bandStart l`), and
reserved donor `T` hitting `z_pole` at `torusChordMap 0`, constructs ONE `A_splice : Cdx25B2RegularAnnulus M`
connecting `Sub24Prot_04D`'s `s = 3/2` pole rim verbatim onto the unreflected (`b_w = true`) `d = 1/2`
donor rim `H_don ((1/4) • tgReflX2D b_q θ, ξ)` whenever `R_hi * (S1.ρ l).1 < (59/64) * r_pole`
(ZERO `exp(-M)` shrinkage, ZERO re-entry into `D_thin`, full `swarmFullThickTorus4D` containment). -/
theorem swPosGenus04B_transverse_pole_to_donor_splice
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    (z_pole : ClosedD2) (hz_band : ‖(z_pole : Euc 2)‖ < Qv.Q.bandStart l)
    (hStrict : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖(z_pole : Euc 2) - (S1.C l).u j‖)
    (sgn : Bool) {α w : ℝ} (hα : |α| ≤ 1 / 16) (hw0 : 0 < w) (hw32 : w ≤ 1 / 32)
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w hα hw0 hw32)
    (hHit : (Qv.Q.S.whitney l).core z_pole = T.torusMap (torusChordMap 0))
    {U_open Z_obs : Set M} (hUopen : IsOpen U_open)
    (hUmem : (Qv.Q.S.whitney l).core z_pole ∈ U_open)
    (hZcl : IsClosed Z_obs) (hZmiss : (Qv.Q.S.whitney l).core z_pole ∉ Z_obs) :
    let F_don := T.torusMap ∘ torusNormalScale (1 / 2)
    let H_don := F_don ∘ torusChordMap
    ∃ (b_q b_w : Bool) (r_pole r_1 ρ_pole_max : ℝ),
      0 < r_pole ∧ 0 < r_1 ∧ r_1 < 1 / 4 ∧ 0 < ρ_pole_max ∧
      ∀ {R_hi ρ_pole : ℝ},
        1 < R_hi → R_hi * (S1.ρ l).1 < (59 / 64 : ℝ) * r_pole →
        0 < ρ_pole → ρ_pole ≤ ρ_pole_max →
        ∃ A_splice : Cdx25B2RegularAnnulus M,
          (∀ q : attachingRegion,
            A_splice.F (handleToEuc4 q.1) =
              (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4
                (z_pole.1 + ρ_pole • tgReflY2D b_w q.1.2.1, R_hi • q.1.1.1))) ∧
          (∀ q : attachingRegion,
            A_splice.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              H_don (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1, q.1.2.1))) ∧
          A_splice.F '' cdx25B_annulus ⊆ T.torusMap '' swarmFullThickTorus4D ∧
          A_splice.F '' cdx25B_annulus ⊆
            (interior (S1.B.N l) ∩ U_open) ∪
              H_don '' {z : Euc4 | r_1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
                ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ∧
          Disjoint (A_splice.F '' cdx25B_openAnnulus) (F_don '' modelPuncturedTorus4D) ∧
          (∀ S_bad : Set M,
            S_bad ⊆ Z_obs ∪ (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) →
            Disjoint (H_don '' {z : Euc4 | r_1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
              ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) S_bad →
            Disjoint (A_splice.F '' cdx25B_annulus) S_bad) ∧
          (∀ x ∈ A_splice.F '' cdx25B_annulus,
            (∃ z ∈ Metric.ball (euc2ProdToEuc4 (z_pole.1, 0)) (S1.B.a l - ‖z_pole.1‖),
              R_hi * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ x = (Qv.Q.S.whitney l).extMap z) ∨
            x ∈ H_don '' {z : Euc4 | r_1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
              ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
  classical
  intro F_don H_don
  let W := Qv.Q.S.whitney l
  let z₀ : Euc4 := euc2ProdToEuc4 (z_pole.1, 0)
  have hz_open : ‖(z_pole : Euc 2)‖ < 1 := hz_band.trans ((S1.B.a_room l).1.trans ((S1.B.a_room l).2.trans (by norm_num)))
  have hba0 : 0 < S1.B.a l - ‖z_pole.1‖ := sub_pos.mpr (hz_band.trans (S1.B.a_room l).1)
  obtain ⟨U₁, hU₁_open, hHdon_cd, hHdon_bij, hHdon_mem, hHdon_inj, hHdon_notD⟩ := sw04B_donor_chord_props T
  have hHdon0_eq : H_don 0 = W.core z_pole := by
    have hch0 : torusChordMap (0 : Euc4) = torusThickMap torusBaseE0 torusBaseE0 0 := by
      rw [← sw04A_euc2ProdToEuc4_zero, torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hc0 : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
      simp [hc0]
    change T.torusMap (torusNormalScale (1 / 2) (torusChordMap 0)) = W.core z_pole
    rw [hch0, torusNormalScale_torusThickMap norm_torusBaseE0 norm_torusBaseE0 (by simp), smul_zero, ← hch0]
    exact hHit.symm
  -- Step 1: Local donor chart `Ψ_loc` via `Sub24_08E` + shift `H_loc z := Ψ_loc z - z₀`.
  obtain ⟨Ψ_loc, r_Ψ, hrΨ0, hΨ0, hΨ_cd, hΨ_bij, hΨ_eq, hΨ_trans⟩ :=
    sub24_08E_whitney_donor_localChart_and_transversality hLift l z_pole hz_open sgn hα hw0 hw32 T hHit
  let H_loc : Euc4 → Euc4 := fun z => Ψ_loc z - z₀
  have hHloc_cd : ContDiffOn ℝ ∞ H_loc (Metric.ball (0 : Euc4) r_Ψ) := hΨ_cd.sub contDiffOn_const
  have hHloc0 : H_loc 0 = 0 := by simp [H_loc, z₀, hΨ0]
  have hHloc_fd0 : fderiv ℝ H_loc 0 = fderiv ℝ Ψ_loc 0 := by
    have hd := (hΨ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrΨ0))).differentiableAt (by simp)
    exact (hd.hasFDerivAt.sub_const z₀).fderiv
  have hHloc_bij0 : Function.Bijective (fderiv ℝ H_loc 0) := hHloc_fd0 ▸ hΨ_bij
  have hHloc_trans : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ H_loc 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) := hHloc_fd0 ▸ hΨ_trans
  let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ H_loc 0)
    (LinearMap.ker_eq_bot.mpr hHloc_bij0.1) (LinearMap.range_eq_top.mpr hHloc_bij0.2)
  have hsfH : HasStrictFDerivAt H_loc (eL : Euc4 →L[ℝ] Euc4) 0 :=
    (hHloc_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hrΨ0))).hasStrictFDerivAt_fderiv (by simp)
  let locH := hsfH.toOpenPartialHomeomorph H_loc
  have hball8_open : IsOpen (Metric.ball (0 : Euc4) (1 / 8)) := Metric.isOpen_ball
  obtain ⟨r_H, hrH0, hrH_sub⟩ := Metric.isOpen_iff.mp
    ((Metric.isOpen_ball.inter locH.open_source).inter hball8_open) 0
    ⟨⟨mem_ball_self hrΨ0, hsfH.mem_toOpenPartialHomeomorph_source⟩, mem_ball_self (by norm_num)⟩
  have hHloc_cdH : ContDiffOn ℝ ∞ H_loc (Metric.ball (0 : Euc4) r_H) := hHloc_cd.mono fun _ hx => (hrH_sub hx).1.1
  have hHloc_injH : Set.InjOn H_loc (Metric.ball (0 : Euc4) r_H) := fun _ hx _ hy hEq =>
    locH.injOn (hrH_sub hx).1.2 (hrH_sub hy).1.2 hEq
  have hTgt_open : IsOpen (locH.target ∩ locH.symm ⁻¹' Metric.ball (0 : Euc4) r_H) :=
    locH.continuousOn_symm.isOpen_inter_preimage locH.open_target Metric.isOpen_ball
  have h0_src : (0 : Euc4) ∈ locH.source := hsfH.mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : Euc4) ∈ locH.target ∩ locH.symm ⁻¹' Metric.ball (0 : Euc4) r_H := by
    refine ⟨hHloc0 ▸ locH.map_source h0_src, ?_⟩
    have hinv : locH.symm (H_loc 0) = 0 := locH.left_inv h0_src
    rw [hHloc0] at hinv
    change locH.symm 0 ∈ Metric.ball (0 : Euc4) r_H
    rw [hinv]; exact mem_ball_self hrH0
  obtain ⟨δ_full, hδfull0, hδfull_sub⟩ := Metric.isOpen_iff.mp hTgt_open 0 h0_tgt
  -- Step 2: Run `SwPosGenus_04A` FIRST to fix `(b_q, b_w, r_lin)` BEFORE choosing `δ_pole`!
  obtain ⟨b_q, b_w, r_lin, hrlin0, hrlin_H2, hrlin_c, hPoleA⟩ :=
    swPosGenus04A_transverse_pole_to_donor_euc hrH0 (by norm_num : (0 : ℝ) < 1 / 8)
      hHloc_cdH hHloc0 hHloc_bij0 hHloc_injH hHloc_trans
  -- Step 3: Build closed `K_far` & `D_thin` avoiding `W.core z_pole`, then get Whitney pole room `r_room`!
  let S_far : Set Euc4 := {z : Euc4 | r_lin ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let K_far : Set M := H_don '' S_far
  let D_thin : Set M := F_don '' modelPuncturedTorus4D
  have hSfar_cpt : IsCompact S_far := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
    ((Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]; linarith [sw04A_norm_le_add z, hz.2.1, hz.2.2])
  have hKfar_cl : IsClosed K_far :=
    (hSfar_cpt.image_of_continuousOn (hHdon_cd.continuousOn.mono fun z hz => (hHdon_mem z hz.2.1 hz.2.2).1)).isClosed
  have hKfar_miss : W.core z_pole ∉ K_far := by
    rintro ⟨z, hz, hEq⟩
    have h0eq := hHdon_inj ⟨hz.2.1, hz.2.2⟩ ⟨by simp [sw04A_euc4ToEuc2Prod_zero], by simp [sw04A_euc4ToEuc2Prod_zero]⟩
      (hEq.trans hHdon0_eq.symm)
    have h1 := hz.1; rw [h0eq, sw04A_euc4ToEuc2Prod_zero, norm_zero] at h1; linarith
  have hDthin_cl : IsClosed D_thin := by
    have hsub : modelPuncturedTorus4D ⊆ torusThickOpenDom ∩ torusNormalScale (1 / 2) ⁻¹' T.torusOpenDom := fun x hx =>
      have hf := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hx
      ⟨(swarmFullThickTorus4D_subset_openDom hf).1, T.htor_dom_full (sw04B_halfScale_mem_full hf)⟩
    have hcdF := (cdx25B2_precomp_regular isOpen_torusThickOpenDom T.htor_open T.htor_cd T.htor_bij
      (contDiffOn_torusNormalScale (1 / 2))
      (fun _ hz => torusNormalScale_bijective_fderiv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hz)).2.1
    exact (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn (hcdF.continuousOn.mono hsub)).isClosed
  have hDthin_miss : W.core z_pole ∉ D_thin := by
    rw [← hHdon0_eq]
    exact hHdon_notD 0 (by simp [sw04A_euc4ToEuc2Prod_zero]) (by simp [sw04A_euc4ToEuc2Prod_zero])
  obtain ⟨r_room, hrroom0, hroom_bd, hroom_bij, hroom_inj, hroom_sub, hroom_disj, hroom_S1, hroom_lift⟩ :=
    sub24_08E_whitney_poleRoom_and_lift S1 l z_pole hz_band hStrict hUopen hUmem
      ((hZcl.union hDthin_cl).union hKfar_cl)
      (by rintro ((h | h) | h); exacts [hZmiss h, hDthin_miss h, hKfar_miss h])
  let δ_pole : ℝ := min (min r_room δ_full) (S1.B.a l - ‖z_pole.1‖)
  have hδp0 : 0 < δ_pole := lt_min (lt_min hrroom0 hδfull0) hba0
  have hW_ball_full : ∀ x ∈ Metric.ball (0 : Euc4) δ_pole,
      W.extMap (z₀ + x) ∈ T.torusMap '' swarmFullThickTorus4D := fun x hx => by
    have hxd : x ∈ Metric.ball (0 : Euc4) δ_full :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx
    have ht := hδfull_sub hxd
    let q := locH.symm x
    have hqH : q ∈ Metric.ball (0 : Euc4) r_H := ht.2
    have hqΨ : q ∈ Metric.ball (0 : Euc4) r_Ψ := (hrH_sub hqH).1.1
    have hq8 : q ∈ Metric.ball (0 : Euc4) (1 / 8) := (hrH_sub hqH).2
    have hHqx : H_loc q = x := locH.right_inv ht.1
    have hΨq : Ψ_loc q = z₀ + x := by dsimp only [H_loc] at hHqx; rw [← hHqx, add_sub_cancel]
    rw [← hΨq, hΨ_eq q hqΨ]
    have h1 := (sw04A_norm_split q).1.trans_lt (mem_ball_zero_iff.mp hq8)
    have h2 := (sw04A_norm_split q).2.trans_lt (mem_ball_zero_iff.mp hq8)
    exact (hHdon_mem q (by linarith) (by linarith)).2
  -- Step 4: Get pole-splice parameters `(r_pole, r_1, ρ_pole_max, ρ_w_max)` for `δ_pole`!
  obtain ⟨r_pole, r_1, ρ_pole_max, ρ_w_max, hrp0, hr10, hr1_rlin, hρpmax0, hρwmax0, hρwmax1, hApole_fn⟩ :=
    hPoleA hδp0
  refine ⟨b_q, b_w, r_pole, r_1, min ρ_pole_max ((S1.B.a l - ‖z_pole.1‖) / 2),
    hrp0, hr10, hr1_rlin.trans (hrlin_c.trans_lt (by norm_num)), lt_min hρpmax0 (half_pos hba0), ?_⟩
  intro R_hi ρ_pole hRhi1 hRhi_rp hρp0 hρp_le
  let R_lo : ℝ := R_hi * (S1.ρ l).1
  have hρl0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
  have hRlo_gt_ρ : (S1.ρ l).1 < R_lo := by dsimp only [R_lo]; nlinarith
  let ρ_w : ℝ := min (ρ_w_max / 2) (r_H / 4)
  have hρw0 : 0 < ρ_w := lt_min (half_pos hρwmax0) (by positivity)
  have hρw_le : ρ_w ≤ ρ_w_max := (min_le_left _ _).trans (half_le_self hρwmax0.le)
  have hρw_lt1 : ρ_w < 1 := by
    have h1 : ρ_w ≤ ρ_w_max / 2 := min_le_left _ _
    linarith
  have hρw_H4 : ρ_w ≤ r_H / 4 := min_le_right _ _
  -- Piece 1 (`A_pole`): lift `SwPosGenus_04A` through `x ↦ W.extMap (z₀ + x)` via `Sub24_08E`!
  obtain ⟨A_euc, hAe_in, hAe_out, hAe_lo, hAe_out_gt, hAe_ball, hAe_disj_tail⟩ :=
    hApole_fn (hρl0.trans hRlo_gt_ρ) hRhi_rp hρp0 (hρp_le.trans (min_le_left _ _)) hρw0 hρw_le
  let shift : Euc4 → Euc4 := fun x => z₀ + x
  have hshift_bij : ∀ x : Euc4, Function.Bijective (fderiv ℝ shift x) := fun x => by
    have hfd : HasFDerivAt shift (ContinuousLinearMap.id ℝ Euc4) x := (hasFDerivAt_id x).const_add z₀
    rw [hfd.fderiv]; exact Function.bijective_id
  let A_shift : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular A_euc isOpen_univ (contDiff_const.add contDiff_id).contMDiff.contMDiffOn
      (fun x _ => by rw [chartAt_self_eq]; exact hshift_bij x) (fun _ _ _ _ h => add_left_cancel h) (subset_univ _)
  have hShift_snd : ∀ x : Euc4, (euc4ToEuc2Prod (z₀ + x)).2 = (euc4ToEuc2Prod x).2 := fun x => by
    change euc4SndCLM (z₀ + x) = euc4SndCLM x
    rw [map_add]
    have h0 : euc4SndCLM z₀ = 0 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (z_pole.1, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h0, zero_add]
  have hShift_sub_δ : A_shift.F '' cdx25B_annulus ⊆ Metric.ball z₀ δ_pole := by
    rintro _ ⟨w, hw, rfl⟩
    change z₀ + A_euc.F w ∈ Metric.ball z₀ δ_pole
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact mem_ball_zero_iff.mp (hAe_ball ⟨w, hw, rfl⟩)
  have hShift_sub_room : A_shift.F '' cdx25B_annulus ⊆ Metric.ball z₀ r_room :=
    hShift_sub_δ.trans (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨A_pole, hAp_eq, hAp_sub_NU, hAp_disj_ZDK, hAp_disj_S1⟩ :=
    hroom_lift A_shift hShift_sub_room fun w hw => by
      change (S1.ρ l).1 < ‖(euc4ToEuc2Prod (z₀ + A_euc.F w)).2‖
      rw [hShift_snd]; exact hRlo_gt_ρ.trans_le (hAe_lo w hw)
  have hAp_in : ∀ q : attachingRegion, A_pole.F (handleToEuc4 q.1) =
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4
        (z_pole.1 + ρ_pole • tgReflY2D b_w q.1.2.1, R_hi • q.1.1.1)) := fun q => by
    rw [hAp_eq]; change W.extMap (z₀ + A_euc.F (handleToEuc4 q.1)) = _; rw [hAe_in q]
    have hsum : z₀ + euc2ProdToEuc4 (ρ_pole • tgReflY2D b_w q.1.2.1, R_lo • q.1.1.1) =
        euc2ProdToEuc4 (z_pole.1 + ρ_pole • tgReflY2D b_w q.1.2.1, (S1.ρ l).1 • (R_hi • q.1.1.1)) := by
      change euc2ProdToEuc4CLM (z_pole.1, 0) + euc2ProdToEuc4CLM _ = _
      rw [← map_add]; simp only [Prod.mk_add_mk, zero_add, smul_smul, mul_comm (S1.ρ l).1 R_hi]; rfl
    have hu_le : ‖z_pole.1 + ρ_pole • tgReflY2D b_w q.1.2.1‖ ≤ S1.B.a l := by
      have h1 := norm_add_le z_pole.1 (ρ_pole • tgReflY2D b_w q.1.2.1)
      rw [norm_smul, Real.norm_of_nonneg hρp0.le, tgReflY2D_norm] at h1
      have h2 : ρ_pole * ‖q.1.2.1‖ ≤ ρ_pole := mul_le_of_le_one_right hρp0.le (mem_closedBall_zero_iff.mp q.1.2.2)
      have h3 : ρ_pole ≤ (S1.B.a l - ‖z_pole.1‖) / 2 := hρp_le.trans (min_le_right _ _)
      linarith
    rw [hsum, sub24_08E_baseF_eq_whitneyExt_linear S1 l hu_le]
  have hAp_out : ∀ q : attachingRegion,
      A_pole.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        H_don (euc2ProdToEuc4 (r_1 • tgReflX2D b_q q.1.1.1, ρ_w • q.1.2.1)) := fun q => by
    rw [hAp_eq]; change W.extMap (z₀ + A_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [hAe_out q]; dsimp only [H_loc]; rw [add_sub_cancel]
    have hqΨ : euc2ProdToEuc4 (r_1 • tgReflX2D b_q q.1.1.1, ρ_w • q.1.2.1) ∈ Metric.ball (0 : Euc4) r_Ψ := by
      refine (hrH_sub ?_).1.1
      rw [mem_ball_zero_iff]
      have h1 := sw04A_norm_prod (r_1 • tgReflX2D b_q q.1.1.1) (ρ_w • q.1.2.1)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hr10.le, Real.norm_of_nonneg hρw0.le,
        tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one] at h1
      have h2 : ρ_w * ‖q.1.2.1‖ ≤ ρ_w := mul_le_of_le_one_right hρw0.le (mem_closedBall_zero_iff.mp q.1.2.2)
      linarith [hr1_rlin, hrlin_H2, hρw_H4]
    exact hΨ_eq _ hqΨ
  -- Piece 2 (`A_4a`): `r_1 → r_lin` at constant `ρ_w`, `b_q`, `b_w = true` via `sub24Prot_04B0_normal_scale_annulus_euc`!
  obtain ⟨A_4a_euc, h4a_in, h4a_out, h4a_bd⟩ :=
    sub24Prot_04B0_normal_scale_annulus_euc hr10 hr1_rlin hρw0 hρw0 b_q true
  let S_tail : Set Euc4 := {z : Euc4 | r_1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ r_lin ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ_w}
  have h4a_sub_tail : A_4a_euc.F '' cdx25B_annulus ⊆ S_tail := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, _, h3⟩ := h4a_bd z hz
    exact ⟨h1, h2, by simpa using h3⟩
  let U₁_4a : Set Euc4 := U₁ ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hU14a_open : IsOpen U₁_4a :=
    hU₁_open.inter ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hU14a_inj : Set.InjOn H_don U₁_4a := fun _ hz₁ _ hz₂ hEq =>
    hHdon_inj ⟨hz₁.2.1.le, hz₁.2.2.le⟩ ⟨hz₂.2.1.le, hz₂.2.2.le⟩ hEq
  let A_4a : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular A_4a_euc hU14a_open (hHdon_cd.mono inter_subset_left)
      (fun z hz => hHdon_bij z hz.1) hU14a_inj
      (h4a_sub_tail.trans fun z hz =>
        ⟨(hHdon_mem z (hz.2.1.trans (hrlin_c.trans (by norm_num))) (hz.2.2.trans hρw_lt1.le)).1,
         hz.2.1.trans_lt (hrlin_c.trans_lt (by norm_num)), hz.2.2.trans_lt hρw_lt1⟩)
  -- Piece 3 (`A_4b`): `r_lin → 1/4`, `ρ_w → 1`, `b_q`, `b_w = true` via `sub24Prot_04B0_donor_collar_expand`!
  obtain ⟨A_4b, h4b_in, h4b_out, h4b_sub_far, h4b_sub_full, h4b_disj_D⟩ :=
    sub24Prot_04B0_donor_collar_expand T hrlin0 (hrlin_c.trans_lt (by norm_num)) hρw0 hρw_lt1.le b_q true
  -- Join `A_pole` + `A_4a` → `A_p4a` inside open room `V₁ := W.extMap '' (ball z₀ δ_pole ∩ {R_lo < ‖z.2‖})`!
  let U_V1 : Set Euc4 := Metric.ball z₀ δ_pole ∩ {z : Euc4 | R_lo < ‖(euc4ToEuc2Prod z).2‖}
  have hUV1_open : IsOpen U_V1 := Metric.isOpen_ball.inter (isOpen_lt continuous_const euc4SndCLM.continuous.norm)
  have hUV1_room : U_V1 ⊆ Metric.ball z₀ r_room :=
    inter_subset_left.trans (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
  let V₁ : Set M := W.extMap '' U_V1
  have hV1_open : IsOpen V₁ := sw04B_isOpen_image_of_bij hUV1_open hUV1_room W.contMDiff_extMap.contMDiffOn hroom_bij
  have hSeam1 : ∀ q : attachingRegion,
      A_pole.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_4a.F (handleToEuc4 q.1) := fun q => by
    rw [hAp_out q]; change _ = H_don (A_4a_euc.F (handleToEuc4 q.1)); rw [h4a_in q]
    have htr : tgReflX2D true q.1.2.1 = q.1.2.1 := by ext i; fin_cases i <;> simp [tgReflX2D]
    rw [htr]
  have hDisj_p_4a : Disjoint (A_pole.F '' cdx25B_openAnnulus) (A_4a.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hEq⟩
    have h4m : A_4a_euc.F w₂ ∈ S_tail := h4a_sub_tail ⟨w₂, hw₂, rfl⟩
    have hw1_ann : w₁ ∈ cdx25B_annulus := ⟨hw₁.1, hw₁.2.1.le, hw₁.2.2⟩
    have hx1_δ : A_euc.F w₁ ∈ Metric.ball (0 : Euc4) δ_full :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) (hAe_ball ⟨w₁, hw1_ann, rfl⟩)
    have ht1 := hδfull_sub hx1_δ
    let q₁ := locH.symm (A_euc.F w₁)
    have hq₁H : q₁ ∈ Metric.ball (0 : Euc4) r_H := ht1.2
    have hq₁8 : q₁ ∈ Metric.ball (0 : Euc4) (1 / 8) := (hrH_sub hq₁H).2
    have hHq₁ : H_loc q₁ = A_euc.F w₁ := locH.right_inv ht1.1
    have hΨq₁ : Ψ_loc q₁ = z₀ + A_euc.F w₁ := by dsimp only [H_loc] at hHq₁; rw [← hHq₁, add_sub_cancel]
    have hW1_eq : A_pole.F w₁ = H_don q₁ := by
      rw [hAp_eq]; change W.extMap (z₀ + A_euc.F w₁) = _
      rw [← hΨq₁, hΨ_eq q₁ (hrH_sub hq₁H).1.1]; rfl
    have hq₁_1 : ‖(euc4ToEuc2Prod q₁).1‖ ≤ 1 / 4 := by
      linarith [(sw04A_norm_split q₁).1.trans_lt (mem_ball_zero_iff.mp hq₁8)]
    have hq₁_2 : ‖(euc4ToEuc2Prod q₁).2‖ ≤ 1 := by
      linarith [(sw04A_norm_split q₁).2.trans_lt (mem_ball_zero_iff.mp hq₁8)]
    have hq_eq : A_4a_euc.F w₂ = q₁ :=
      hHdon_inj ⟨h4m.2.1.trans (hrlin_c.trans (by norm_num)), h4m.2.2.trans hρw_lt1.le⟩ ⟨hq₁_1, hq₁_2⟩
        (hEq.trans hW1_eq)
    have hsub : H_loc (A_4a_euc.F w₂) = A_euc.F w₁ := by rw [hq_eq, hHq₁]
    exact Set.disjoint_left.mp hAe_disj_tail ⟨w₁, hw₁, rfl⟩ ⟨A_4a_euc.F w₂, h4m, hsub⟩
  have hRoom1 : ∀ q : attachingRegion, A_4a.F (handleToEuc4 q.1) ∈ V₁ := fun q => by
    rw [← hSeam1 q, hAp_eq]
    have hz32 : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        mem_sphere_zero_iff_norm.mp q.2, mem_closedBall_zero_iff.mp q.1.2.2] ; norm_num
    refine ⟨A_shift.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)),
      ⟨hShift_sub_δ ⟨_, hz32, rfl⟩, ?_⟩, rfl⟩
    change R_lo < ‖(euc4ToEuc2Prod (z₀ + A_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))).2‖
    rw [hShift_snd]; linarith [hAe_out_gt q]
  obtain ⟨A_p4a, hAp4a_in, hAp4a_out, hAp4a_sub, hAp4a_open⟩ :=
    cdx25B2_join_annuli A_pole A_4a hV1_open hSeam1 hDisj_p_4a hRoom1
  -- Join `A_p4a` + `A_4b` → `A_splice` inside open room `V₂`!
  let U_V2 : Set Euc4 := {z : Euc4 | (r_1 + r_lin) / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ < (r_lin + 1 / 4) / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hUV2_open : IsOpen U_V2 :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hUV2_U1 : U_V2 ⊆ U₁ := fun z hz =>
    (hHdon_mem z (by linarith [hz.2.1, hrlin_c]) hz.2.2.le).1
  let V₂ : Set M := H_don '' U_V2
  have hV2_open : IsOpen V₂ := sw04B_isOpen_image_of_bij hUV2_open hUV2_U1 hHdon_cd hHdon_bij
  have hSeam2 : ∀ q : attachingRegion,
      A_p4a.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_4b.F (handleToEuc4 q.1) := fun q => by
    rw [hAp4a_out q, h4b_in q]; change H_don (A_4a_euc.F _) = _; rw [h4a_out q]
  have hDisj_p4a_4b : Disjoint (A_p4a.F '' cdx25B_openAnnulus) (A_4b.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    have hxfar : x ∈ K_far := h4b_sub_far hx2
    rcases hAp4a_open hx1 with (hp | hv1) | ⟨w, hw, hEq⟩
    · exact Set.disjoint_left.mp hAp_disj_ZDK hp (Or.inr hxfar)
    · rcases hv1 with ⟨z, hz, rfl⟩
      exact Set.disjoint_left.mp hroom_disj ⟨z, hUV1_room hz, rfl⟩ (Or.inr hxfar)
    · rcases hxfar with ⟨z₂, hz₂, hEq2⟩
      have h4m := h4a_bd w ⟨hw.1, hw.2.1.le, hw.2.2⟩
      have hlt : ‖(euc4ToEuc2Prod (A_4a_euc.F w)).1‖ < r_lin := h4m.2.2.1 hw
      have harg := hHdon_inj ⟨hlt.le.trans (hrlin_c.trans (by norm_num)), (by simpa using h4m.2.2.2 : _ ≤ ρ_w).trans hρw_lt1.le⟩
        ⟨hz₂.2.1, hz₂.2.2⟩ (hEq.trans hEq2.symm)
      rw [harg] at hlt; linarith [hz₂.1]
  have hRoom2 : ∀ q : attachingRegion, A_4b.F (handleToEuc4 q.1) ∈ V₂ := fun q => by
    rw [h4b_in q]
    refine ⟨euc2ProdToEuc4 (r_lin • tgReflX2D b_q q.1.1.1, ρ_w • tgReflX2D true q.1.2.1), ?_, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
      Real.norm_of_nonneg hrlin0.le, Real.norm_of_nonneg hρw0.le, tgReflX2D_norm,
      mem_sphere_zero_iff_norm.mp q.2, mul_one]
    · linarith
    · linarith [hrlin_c]
    · exact (mul_le_of_le_one_right hρw0.le (mem_closedBall_zero_iff.mp q.1.2.2)).trans_lt hρw_lt1
  obtain ⟨A_splice, hAs_in, hAs_out, hAs_sub, hAs_open⟩ :=
    cdx25B2_join_annuli A_p4a A_4b hV2_open hSeam2 hDisj_p4a_4b hRoom2
  -- Classify EVERY point of `A_splice` into pole-room vs chord-collar!
  let S_col : Set Euc4 := {z : Euc4 | r_1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hV1_full : V₁ ⊆ T.torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z, hz, rfl⟩
    have hx : z - z₀ ∈ Metric.ball (0 : Euc4) δ_pole := by
      rw [mem_ball_zero_iff]; simpa [Metric.mem_ball, dist_eq_norm] using hz.1
    simpa [add_sub_cancel] using hW_ball_full (z - z₀) hx
  have hAp_full : A_pole.F '' cdx25B_annulus ⊆ T.torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨w, hw, rfl⟩; rw [hAp_eq]
    exact hW_ball_full (A_euc.F w) (hAe_ball ⟨w, hw, rfl⟩)
  have hScol_full : H_don '' S_col ⊆ T.torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z, hz, rfl⟩; exact (hHdon_mem z hz.2.1 hz.2.2).2
  have h4a_sub_col : A_4a.F '' cdx25B_annulus ⊆ H_don '' S_col := by
    rintro _ ⟨w, hw, rfl⟩
    have hm := h4a_sub_tail ⟨w, hw, rfl⟩
    exact ⟨A_4a_euc.F w, ⟨hm.1, hm.2.1.trans (hrlin_c.trans (by norm_num)), hm.2.2.trans hρw_lt1.le⟩, rfl⟩
  have hV2_sub_col : V₂ ⊆ H_don '' S_col := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ⟨by linarith [hz.1], by linarith [hz.2.1, hrlin_c], hz.2.2.le⟩, rfl⟩
  have h4b_sub_col : A_4b.F '' cdx25B_annulus ⊆ H_don '' S_col := by
    rintro x hx; rcases h4b_sub_far hx with ⟨z, hz, rfl⟩
    exact ⟨z, ⟨by linarith [hz.1], hz.2.1, hz.2.2⟩, rfl⟩
  refine ⟨A_splice, fun q => by rw [hAs_in q, hAp4a_in q, hAp_in q],
    fun q => by
      rw [hAs_out q, h4b_out q]
      have htr : tgReflX2D true q.1.2.1 = q.1.2.1 := by ext i; fin_cases i <;> simp [tgReflX2D]
      rw [htr], ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hAs_sub hx with ((hp4a | hv2) | h4b)
    · rcases hAp4a_sub hp4a with ((hp | hv1) | h4a)
      · exact hAp_full hp
      · exact hV1_full hv1
      · exact hScol_full (h4a_sub_col h4a)
    · exact hScol_full (hV2_sub_col hv2)
    · exact h4b_sub_full h4b
  · intro x hx
    rcases hAs_sub hx with ((hp4a | hv2) | h4b)
    · rcases hAp4a_sub hp4a with ((hp | hv1) | h4a)
      · exact Or.inl (hAp_sub_NU hp)
      · rcases hv1 with ⟨z, hz, rfl⟩; exact Or.inl (hroom_sub ⟨z, hUV1_room hz, rfl⟩)
      · exact Or.inr (h4a_sub_col h4a)
    · exact Or.inr (hV2_sub_col hv2)
    · exact Or.inr (h4b_sub_col h4b)
  · rw [Set.disjoint_left]; intro x hx hxD
    rcases hAs_open hx with ((hp4a | hv2) | h4bo)
    · rcases hAp4a_sub hp4a with ((hp | hv1) | h4a)
      · exact Set.disjoint_left.mp hAp_disj_ZDK hp (Or.inl (Or.inr hxD))
      · rcases hv1 with ⟨z, hz, rfl⟩
        exact Set.disjoint_left.mp hroom_disj ⟨z, hUV1_room hz, rfl⟩ (Or.inl (Or.inr hxD))
      · rcases h4a with ⟨w, hw, rfl⟩
        have hm := h4a_sub_tail ⟨w, hw, rfl⟩
        exact hHdon_notD _ (hm.2.1.trans_lt (hrlin_c.trans_lt (by norm_num))) (hm.2.2.trans hρw_lt1.le) hxD
    · rcases hv2 with ⟨z, hz, rfl⟩
      exact hHdon_notD z (by linarith [hz.2.1, hrlin_c]) hz.2.2.le hxD
    · exact Set.disjoint_left.mp h4b_disj_D h4bo hxD
  · intro S_bad hSbad hCol_disj
    rw [Set.disjoint_left]; intro x hx hxB
    rcases hAs_sub hx with ((hp4a | hv2) | h4b)
    · rcases hAp4a_sub hp4a with ((hp | hv1) | h4a)
      · rcases hSbad hxB with hZ | hS1
        · exact Set.disjoint_left.mp hAp_disj_ZDK hp (Or.inl (Or.inl hZ))
        · rcases mem_iUnion.mp hS1 with ⟨m, hm⟩
          exact Set.disjoint_left.mp (hAp_disj_S1 m) hp hm
      · rcases hv1 with ⟨z, hz, rfl⟩
        rcases hSbad hxB with hZ | hS1
        · exact Set.disjoint_left.mp hroom_disj ⟨z, hUV1_room hz, rfl⟩ (Or.inl (Or.inl hZ))
        · rcases mem_iUnion.mp hS1 with ⟨m, hm⟩
          exact hroom_S1 z (hUV1_room hz) (hRlo_gt_ρ.trans hz.2) m hm
      · exact Set.disjoint_left.mp hCol_disj (h4a_sub_col h4a) hxB
    · exact Set.disjoint_left.mp hCol_disj (hV2_sub_col hv2) hxB
    · exact Set.disjoint_left.mp hCol_disj (h4b_sub_col h4b) hxB
  · intro x hx
    rcases hAs_sub hx with ((hp4a | hv2) | h4b)
    · rcases hAp4a_sub hp4a with ((⟨w, hw, rfl⟩ | ⟨z, hz, rfl⟩) | h4a)
      · refine Or.inl ⟨A_shift.F w, Metric.ball_subset_ball (min_le_right _ _) (hShift_sub_δ ⟨w, hw, rfl⟩), ?_, ?_⟩
        · change R_lo ≤ ‖(euc4ToEuc2Prod (z₀ + A_euc.F w)).2‖
          rw [hShift_snd]; exact hAe_lo w hw
        · rw [hAp_eq]; rfl
      · exact Or.inl ⟨z, Metric.ball_subset_ball (min_le_right _ _) hz.1, hz.2.le, rfl⟩
      · exact Or.inr (h4a_sub_col h4a)
    · exact Or.inr (hV2_sub_col hv2)
    · exact Or.inr (h4b_sub_col h4b)

#print axioms swPosGenus04B_transverse_pole_to_donor_splice

end ManifoldPoleToDonorSplice

end Poincare4DModern.Core
