/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08D_LinkBEndToEndPoleAndFlankJoin4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_01B_RhoCapAndExtAngularSupply4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_02_ArbitraryReflAndPoleToHandleClosure4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` — Module `08E`: Manifold-Level Whitney Pole Chart, 4D Pole Transversality & Simultaneous Two-Bank Spliced Handles
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_08E_ActualTwoBankSplicedHandles4D`)

Strictly compiled-`.olean`-only manifold-level Link-B engine (zero overlap with
`SwPosGenus_04A1`, `SwP1MidJ_01A/02A`, `SwRSplice_02/03`, `SwP1Wire_02`, `Sub24Prot_04F1/04F2`,
`SwV3BGlue_06`, `SwP1LinkB_02`):

1. **`sub24_08E_baseF_eq_whitneyExt_linear`**:
   Proves exact linear thinning `(S1.B.base l).F (S1.ρ l) (u, v) = (Qv.Q.S.whitney l).extMap (u, (S1.ρ l).1 • v)`
   across the entire inner band `‖u‖ ≤ S1.B.a l` (containing `‖u‖ < Qv.Q.bandStart l`).
2. **`sub24_08E_whitney_poleRoom_and_lift`**:
   At ANY strict retained pole `z_pole` (`‖z_pole.1‖ < Qv.Q.bandStart l`, `∀ j, δ j < ‖z_pole - u j‖`),
   builds an open Whitney ball `ball (z_pole.1, 0) r_room` where `(Qv.Q.S.whitney l).extMap` is regular
   and injective, maps into `interior (S1.B.N l) ∩ U_open`, clears all Stage-1 tori, all foreign `S1.T m`,
   any closed obstacle `Z_obs` avoiding the pole, AND clears `S1.B.swarmRetainedBase S1.ρ l` on the entire
   upper slice `(S1.ρ l).1 < ‖v_raw‖` — lifting ANY Euclidean pole-transition annulus `A_euc` directly
   onto a `Cdx25B2RegularAnnulus M` matching `Sub24Prot_04D`'s `s = 3/2` pole rim verbatim!
3. **`sub24_08E_whitney_donor_localChart_and_transversality`**:
   Constructs the explicit `C^∞` local 4D transition chart `Ψ_loc = (whitney l).extMap⁻¹ ∘ H_don` at ANY
   assigned lifted donor pole and proves **literal 4D pole transversality**
   `Function.Bijective (euc4SndCLM ∘ fderiv ℝ Ψ_loc 0 ∘ ι₁)` (ready to plug straight into
   `Sub24Prot_04B0.sub24Prot_04B0_transverse_pole_collar_euc` / `SwPosGenus_04A1` / `SwP1MidJ_02A`!).
4. **`sub24_08E_actualTwoBank_splicedHandles_of_fourSegments`**:
   Simultaneously lifts Euclidean pole bridges across ALL `Bool × S2BPuncIdx Sel` (no `[Finite]`!),
   joins all 4 Link-B segments (`A_flank → A_ext → A_pole → A_rec`) via `Sub24_08D` + `SwRSplice_02`,
   and outputs pairwise-disjoint spliced donor handles `(torMap i, torDom i)` + reframed top caps
   `(CA_bw i, CB_bw i)` ready for `Sub24_08D` / `SwV3BSub32_02` / `CdxSolUltra_04C`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

open private disc_exists_open_bij_fderiv from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PreparedBase4D
open private exists_open_bij_fderiv_euc4 glue_contDiffAt_localInverse_euc4 from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusNeckGlue4D_V5

section WhitneyPoleEngine

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Exact Linear Thinning on the Inner Band (`sub24_08E_baseF_eq_whitneyExt_linear`)**:
For every `u, v : Euc 2` with `‖u‖ ≤ S1.B.a l` (in particular every `‖u‖ ≤ Qv.Q.bandStart l`),
`(S1.B.base l).F (S1.ρ l) (u, v) = (Qv.Q.S.whitney l).extMap (u, (S1.ρ l).1 • v)`. -/
theorem sub24_08E_baseF_eq_whitneyExt_linear
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    {u v : Euc 2} (hu : ‖u‖ ≤ S1.B.a l) :
    (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) =
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, (S1.ρ l).1 • v)) := by
  change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (u, v))) = _
  rw [preparedThinMap_product_eq_v3,
    thinNormalScale_eq_rho (by linarith [(S1.B.a_room l).2] : 2 * S1.B.a l < 1) (by linarith)]

private lemma sub24_08E_whitney_local_inj_and_bij
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (l : Qv.Q.S.κ)
    (z_pole : ClosedD2) :
    let W := Qv.Q.S.whitney l
    let z₀ : Euc4 := euc2ProdToEuc4 (z_pole.1, 0)
    ∃ r_inj : ℝ, 0 < r_inj ∧
      (∀ z ∈ Metric.ball z₀ r_inj,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (W.extMap z) ∘ W.extMap) z)) ∧
      Set.InjOn W.extMap (Metric.ball z₀ r_inj) := by
  intro W z₀
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := disc_exists_open_bij_fderiv W (Qv.Q.S.whitney_bij_fderiv l)
  have hz₀_mem : z₀ ∈ U_bij := hUbij_sub (by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (z_pole.1, 0))).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (z_pole.1, 0))).2‖ ≤ 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨mem_closedBall_zero_iff.mp z_pole.2, by simp⟩)
  let e := chartAt Euc4 (W.extMap z₀)
  let V₀ : Set Euc4 := U_bij ∩ W.extMap ⁻¹' e.source
  have hV₀_open : IsOpen V₀ := hUbij_open.inter (e.open_source.preimage W.contMDiff_extMap.continuous)
  have hz₀_V₀ : z₀ ∈ V₀ := ⟨hz₀_mem, mem_chart_source Euc4 _⟩
  have hcd : ContDiffOn ℝ ∞ (e ∘ W.extMap) V₀ :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
        W.contMDiff_extMap.contMDiffOn fun _ hx => hx.2)
  have hbij0 : Function.Bijective (fderiv ℝ (e ∘ W.extMap) z₀) := hUbij z₀ hz₀_mem
  let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ W.extMap) z₀)
    (LinearMap.ker_eq_bot.mpr hbij0.1) (LinearMap.range_eq_top.mpr hbij0.2)
  have hsf : HasStrictFDerivAt (e ∘ W.extMap) (eL : Euc4 →L[ℝ] Euc4) z₀ :=
    (hcd.contDiffAt (hV₀_open.mem_nhds hz₀_V₀)).hasStrictFDerivAt_fderiv (by simp)
  let loc := hsf.toOpenPartialHomeomorph (e ∘ W.extMap)
  have hopen : IsOpen (V₀ ∩ loc.source) := hV₀_open.inter loc.open_source
  obtain ⟨r_inj, hr_inj, hball⟩ :=
    Metric.isOpen_iff.mp hopen z₀ ⟨hz₀_V₀, hsf.mem_toOpenPartialHomeomorph_source⟩
  refine ⟨r_inj, hr_inj, fun z hz => hUbij z (hball hz).1.1, fun z₁ hz₁ z₂ hz₂ hEq => ?_⟩
  exact loc.injOn (hball hz₁).2 (hball hz₂).2 (congrArg e hEq)

/-- **Manifold-Level Whitney Pole Room & Stage-1-Clear Lift (`sub24_08E_whitney_poleRoom_and_lift`)**:
At any strict retained pole `z_pole` (`‖z_pole.1‖ < Qv.Q.bandStart l`, `∀ j, δ j < ‖z_pole.1 - u j‖`),
constructs an open Whitney ball `ball (z_pole.1, 0) r_room` clearing ALL Stage-1 tori, all foreign `S1.T m`,
and any closed `Z_obs` avoiding the pole, AND clearing `S1.B.swarmRetainedBase S1.ρ l` whenever
`(S1.ρ l).1 < ‖v_raw‖` — automatically lifting any Euclidean pole-transition annulus `A_euc` inside that
ball onto a literal `Cdx25B2RegularAnnulus M` matching `(S1.B.base l).F (S1.ρ l)` verbatim! -/
theorem sub24_08E_whitney_poleRoom_and_lift
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    (z_pole : ClosedD2) (hz_band : ‖(z_pole : Euc 2)‖ < Qv.Q.bandStart l)
    (hStrict : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖(z_pole : Euc 2) - (S1.C l).u j‖)
    {U_open Z_obs : Set M} (hUopen : IsOpen U_open)
    (hUmem : (Qv.Q.S.whitney l).core z_pole ∈ U_open)
    (hZcl : IsClosed Z_obs) (hZmiss : (Qv.Q.S.whitney l).core z_pole ∉ Z_obs) :
    let W := Qv.Q.S.whitney l
    let z₀ : Euc4 := euc2ProdToEuc4 (z_pole.1, 0)
    ∃ r_room : ℝ, 0 < r_room ∧
      (∀ z ∈ Metric.ball z₀ r_room,
        ‖(euc4ToEuc2Prod z).1‖ < S1.B.a l ∧ ‖(euc4ToEuc2Prod z).2‖ < 1) ∧
      (∀ z ∈ Metric.ball z₀ r_room,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (W.extMap z) ∘ W.extMap) z)) ∧
      Set.InjOn W.extMap (Metric.ball z₀ r_room) ∧
      (W.extMap '' Metric.ball z₀ r_room ⊆ interior (S1.B.N l) ∩ U_open) ∧
      Disjoint (W.extMap '' Metric.ball z₀ r_room) Z_obs ∧
      (∀ z ∈ Metric.ball z₀ r_room, (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
        ∀ m : Qv.Q.S.κ, W.extMap z ∉ (S1.T m).stage.toThickened.thickening) ∧
      (∀ (A_euc : Cdx25B2RegularAnnulus Euc4),
        A_euc.F '' cdx25B_annulus ⊆ Metric.ball z₀ r_room →
        (∀ w ∈ cdx25B_annulus, (S1.ρ l).1 < ‖(euc4ToEuc2Prod (A_euc.F w)).2‖) →
        ∃ A_pole : Cdx25B2RegularAnnulus M,
          A_pole.F = W.extMap ∘ A_euc.F ∧
          A_pole.F '' cdx25B_annulus ⊆ interior (S1.B.N l) ∩ U_open ∧
          Disjoint (A_pole.F '' cdx25B_annulus) Z_obs ∧
          (∀ m : Qv.Q.S.κ, Disjoint (A_pole.F '' cdx25B_annulus) (S1.T m).stage.toThickened.thickening)) := by
  classical
  intro W z₀
  let p₀ : StandardHandle := (z_pole, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩)
  have hp₀_eq : handleToEuc4 p₀ = z₀ := rfl
  have hpt₀_W : W.extMap z₀ = W.core z_pole := W.extMap_eq p₀
  have hpt₀_F : (S1.B.base l).F (S1.ρ l) z₀ = W.core z_pole := by
    rw [sub24_08E_baseF_eq_whitneyExt_linear S1 l (hz_band.le.trans (S1.B.a_room l).1.le), smul_zero]
    exact hpt₀_W
  have hp₀_ret : p₀ ∈ {p : StandardHandle | ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} :=
    fun j => (hStrict j).le
  have hpt₀_ret : W.core z_pole ∈ S1.B.swarmRetainedBase S1.ρ l := by
    rw [← hpt₀_F]; exact ⟨z₀, ⟨p₀, hp₀_ret, hp₀_eq⟩, rfl⟩
  have hpt₀_N : W.core z_pole ∈ interior (S1.B.N l) :=
    S1.B.base_sub l (S1.ρ l) hpt₀_ret
  obtain ⟨r_inj0, hr_inj0, hbij_inj, hinj0⟩ := sub24_08E_whitney_local_inj_and_bij Qv l z_pole
  have hband_a : ‖(z_pole : Euc 2)‖ < S1.B.a l := hz_band.trans (S1.B.a_room l).1
  let r_inj : ℝ := min r_inj0 (min (S1.B.a l - ‖(z_pole : Euc 2)‖) 1)
  have hr_inj : 0 < r_inj := lt_min hr_inj0 (lt_min (sub_pos.mpr hband_a) zero_lt_one)
  have hr_inj_sub : Metric.ball z₀ r_inj ⊆ Metric.ball z₀ r_inj0 := Metric.ball_subset_ball (min_le_left _ _)
  have hball_coords : ∀ z ∈ Metric.ball z₀ r_inj,
      ‖(euc4ToEuc2Prod z).1‖ < S1.B.a l ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 := fun z hz => by
    have hd : ‖z - z₀‖ < r_inj := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have h1 : ‖(euc4ToEuc2Prod z).1 - z_pole.1‖ ≤ ‖z - z₀‖ := by
      have h : ‖euc4FstCLM (z - z₀)‖ ≤ ‖z - z₀‖ := norm_fst_euc4ToEuc2Prod_le (z - z₀)
      rw [map_sub] at h
      have hfz₀ : euc4FstCLM z₀ = z_pole.1 := congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (z_pole.1, 0))
      rwa [hfz₀] at h
    have h2 : ‖(euc4ToEuc2Prod z).2‖ ≤ ‖z - z₀‖ := by
      have h : ‖euc4SndCLM (z - z₀)‖ ≤ ‖z - z₀‖ := norm_snd_euc4ToEuc2Prod_le (z - z₀)
      rw [map_sub] at h
      have hsz₀ : euc4SndCLM z₀ = 0 := congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (z_pole.1, 0))
      rwa [hsz₀, sub_zero] at h
    have ha' : r_inj ≤ S1.B.a l - ‖z_pole.1‖ := (min_le_right _ _).trans (min_le_left _ _)
    have h1' : r_inj ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [norm_le_norm_sub_add (euc4ToEuc2Prod z).1 z_pole.1], by linarith⟩
  -- Compact far part of `swarmRetainedBase S1.ρ l` whose thinned coordinates leave `ball z₀ r_inj`:
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let S_far : Set StandardHandle :=
    {p : StandardHandle | (∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖) ∧
      preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p) ∉ Metric.ball z₀ r_inj}
  have hPrep_cont : Continuous (fun p : StandardHandle => preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p)) := by
    have hthin : Continuous (preparedThinMap (S1.ρ l).1 (S1.B.a l)) := by
      unfold preparedThinMap
      exact (contDiff_affDisc4DInv 0 2).continuous.comp
        ((contDiff_thinNormalMap4D (by linarith [(S1.B.a_room l).1, Qv.Q.bandStart_pos l])
          (by linarith [(S1.B.a_room l).2])).continuous.comp (contDiff_affDisc4D 0 2).continuous)
    have hhd : Continuous (handleToEuc4 : StandardHandle → Euc4) :=
      contDiff_euc2ProdToEuc4.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    exact hthin.comp hhd
  have hSfar_cl : IsClosed S_far := by
    have hEq : S_far = (⋂ j : Fin (S1.C l).g, {p : StandardHandle | (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖}) ∩
        (fun p : StandardHandle => preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p)) ⁻¹' (Metric.ball z₀ r_inj)ᶜ := by
      ext p; simp [S_far]
    rw [hEq]
    exact (isClosed_iInter fun j => isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)).inter
      (Metric.isOpen_ball.isClosed_compl.preimage hPrep_cont)
  let K_far : Set M := (fun p : StandardHandle => (S1.B.base l).F (S1.ρ l) (handleToEuc4 p)) '' S_far
  have hKfar_cl : IsClosed K_far :=
    (hSfar_cl.isCompact.image (W.contMDiff_extMap.continuous.comp hPrep_cont)).isClosed
  have hpt₀_not_Kfar : W.core z_pole ∉ K_far := by
    rintro ⟨p, ⟨hp_ret, hp_out⟩, hp_eq⟩
    have hInj_base := ((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.1
    have hEq := hInj_base ⟨p, hp_ret, rfl⟩ ⟨p₀, hp₀_ret, hp₀_eq⟩ (hp_eq.trans hpt₀_F.symm)
    have hth : preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p) = z₀ := by
      rw [hEq]
      change preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (z_pole.1, 0)) = euc2ProdToEuc4 (z_pole.1, 0)
      rw [preparedThinMap_product_eq_v3, smul_zero]
    exact hp_out (hth ▸ Metric.mem_ball_self hr_inj)
  -- Closed obstacle unions: own Stage-1 tori + foreign Stage-1 thickenings + `Z_obs`:
  let K_tor : Set M := ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D
  have hKtor_cl : IsClosed K_tor := isClosed_iUnion_of_finite fun j =>
    (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((S1.t l).htor_cd j |>.continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  have hpt₀_not_Ktor : W.core z_pole ∉ K_tor := by
    rintro ⟨_, ⟨j, rfl⟩, hj⟩
    have hinter : W.core z_pole ∈ (S1.B.base l).F (S1.ρ l) ''
        (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) := by
      rw [← (S1.t l).hbase_inter_torus j]
      exact ⟨hpt₀_ret, hj⟩
    rcases hinter with ⟨_, ⟨p, hp_eq_δ, rfl⟩, hFp⟩
    change ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j at hp_eq_δ
    have hp_ret' : p ∈ {q : StandardHandle | ∀ j' : Fin (S1.C l).g, (S1.δ l).1 j' ≤ ‖(q.1 : Euc 2) - (S1.C l).u j'‖} := by
      intro j'
      by_cases hjj : j' = j
      · subst hjj; exact hp_eq_δ.ge
      · have hsep : (S1.C l).radiusMax j + (S1.C l).radiusMax j' < ‖(S1.C l).u j - (S1.C l).u j'‖ :=
          (S1.C l).gap (Ne.symm hjj)
        have hlt1 : (S1.δ l).1 j ≤ (S1.C l).radiusMax j := ((S1.δ l).2 j).2
        have hlt2 : (S1.δ l).1 j' ≤ (S1.C l).radiusMax j' := ((S1.δ l).2 j').2
        have htri := norm_sub_le ((S1.C l).u j - p.1.1) ((S1.C l).u j' - p.1.1)
        have hrew : (S1.C l).u j - p.1.1 - ((S1.C l).u j' - p.1.1) = (S1.C l).u j - (S1.C l).u j' := by abel
        rw [hrew, norm_sub_rev ((S1.C l).u j) p.1.1, norm_sub_rev ((S1.C l).u j') p.1.1, hp_eq_δ] at htri
        linarith
    have hInj_base := ((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.1
    have hEq := hInj_base ⟨p, hp_ret', rfl⟩ ⟨p₀, hp₀_ret, hp₀_eq⟩ (hFp.trans hpt₀_F.symm)
    have hp1 : (p.1 : Euc 2) = z_pole.1 := by
      have h := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
      simpa [handleToEuc4, z₀, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    rw [hp1] at hp_eq_δ; linarith [hStrict j]
  let K_for : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ l}, (S1.T m.1).stage.toThickened.thickening
  have hKfor_cl : IsClosed K_for :=
    ((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
      (S1.T m.1).stage.toThickened.isCompact_thickening.isClosed
  have hpt₀_not_Kfor : W.core z_pole ∉ K_for := by
    rintro ⟨_, ⟨m, rfl⟩, hm⟩
    have hself : W.core z_pole ∈ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]; exact Or.inl hpt₀_ret
    exact Set.disjoint_left.mp (S1.stage1_pw m.2) hm hself
  let V_good : Set M := interior (S1.B.N l) ∩ U_open ∩ Z_obsᶜ ∩ K_farᶜ ∩ K_torᶜ ∩ K_forᶜ
  have hVgood_open : IsOpen V_good :=
    (((((isOpen_interior.inter hUopen).inter hZcl.isOpen_compl).inter hKfar_cl.isOpen_compl).inter
      hKtor_cl.isOpen_compl).inter hKfor_cl.isOpen_compl)
  have hpt₀_Vgood : W.extMap z₀ ∈ V_good := by
    rw [hpt₀_W]
    exact ⟨⟨⟨⟨⟨hpt₀_N, hUmem⟩, hZmiss⟩, hpt₀_not_Kfar⟩, hpt₀_not_Ktor⟩, hpt₀_not_Kfor⟩
  have hpre_open : IsOpen (Metric.ball z₀ r_inj ∩ W.extMap ⁻¹' V_good) :=
    Metric.isOpen_ball.inter (hVgood_open.preimage W.contMDiff_extMap.continuous)
  obtain ⟨r_room, hr_room, hroom_sub⟩ :=
    Metric.isOpen_iff.mp hpre_open z₀ ⟨Metric.mem_ball_self hr_inj, hpt₀_Vgood⟩
  have hroom_inj : Metric.ball z₀ r_room ⊆ Metric.ball z₀ r_inj := fun z hz => (hroom_sub hz).1
  have hroom_V : ∀ z ∈ Metric.ball z₀ r_room, W.extMap z ∈ V_good := fun z hz => (hroom_sub hz).2
  have hAvoid_all : ∀ z ∈ Metric.ball z₀ r_room, (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
      ∀ m : Qv.Q.S.κ, W.extMap z ∉ (S1.T m).stage.toThickened.thickening := by
    intro z hz hvn m hm
    by_cases hml : m = l
    · subst hml
      rw [S1.stage1_thickening_eq m] at hm
      rcases hm with ⟨_, ⟨p, hp_ret, rfl⟩, hFp⟩ | ⟨_, ⟨j, rfl⟩, hj⟩
      · by_cases hin : preparedThinMap (S1.ρ m).1 (S1.B.a m) (handleToEuc4 p) ∈ Metric.ball z₀ r_inj
        · have hEq_z := hinj0 (hr_inj_sub (hroom_inj hz)) (hr_inj_sub hin) hFp.symm
          have hcoords := hball_coords z (hroom_inj hz)
          have hfst : (euc4ToEuc2Prod z).1 = p.1.1 := by
            have h := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq_z
            simpa [preparedThinMap_product_eq_v3, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h
          have hsnd : (euc4ToEuc2Prod z).2 =
              thinNormalScale (S1.ρ m).1 (2 * S1.B.a m) (2 * ‖p.1.1‖) • p.2.1 := by
            have h := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq_z
            simpa [preparedThinMap_product_eq_v3, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h
          have hsc : thinNormalScale (S1.ρ m).1 (2 * S1.B.a m) (2 * ‖p.1.1‖) = (S1.ρ m).1 :=
            thinNormalScale_eq_rho (by linarith [(S1.B.a_room m).2]) (by linarith [hfst ▸ hcoords.1])
          rw [hsc] at hsnd
          have hle : ‖(euc4ToEuc2Prod z).2‖ ≤ (S1.ρ m).1 := by
            rw [hsnd, norm_smul, Real.norm_of_nonneg (S1.ρ m).2.1.le]
            exact mul_le_of_le_one_right (S1.ρ m).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
          linarith
        · exact (hroom_V z hz).1.1.2 ⟨p, ⟨hp_ret, hin⟩, hFp⟩
      · exact (hroom_V z hz).1.2 (Set.mem_iUnion.mpr ⟨j, hj⟩)
    · exact (hroom_V z hz).2 (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, hm⟩)
  refine ⟨r_room, hr_room,
    fun z hz => hball_coords z (hroom_inj hz),
    fun z hz => hbij_inj z (hr_inj_sub (hroom_inj hz)),
    hinj0.mono (hroom_inj.trans hr_inj_sub),
    by rintro _ ⟨z, hz, rfl⟩; exact (hroom_V z hz).1.1.1.1,
    Set.disjoint_left.mpr (by rintro _ ⟨z, hz, rfl⟩; exact (hroom_V z hz).1.1.1.2),
    hAvoid_all,
    fun A_euc hA_sub hA_gt => ?_⟩
  let A_pole : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular A_euc Metric.isOpen_ball W.contMDiff_extMap.contMDiffOn
      (fun z hz => hbij_inj z (hr_inj_sub (hroom_inj hz)))
      (hinj0.mono (hroom_inj.trans hr_inj_sub)) hA_sub
  refine ⟨A_pole, rfl, ?_, ?_, fun m => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; exact (hroom_V (A_euc.F w) (hA_sub ⟨w, hw, rfl⟩)).1.1.1.1
  · exact Set.disjoint_left.mpr fun _ ⟨w, hw, hEq⟩ =>
      hEq ▸ (hroom_V (A_euc.F w) (hA_sub ⟨w, hw, rfl⟩)).1.1.1.2
  · exact Set.disjoint_left.mpr fun _ ⟨w, hw, hEq⟩ =>
      hEq ▸ hAvoid_all (A_euc.F w) (hA_sub ⟨w, hw, rfl⟩) (hA_gt w hw) m

private lemma sub24_08E_const_coord_deriv_zero
    {g : Euc 2 → Euc4} {L : Euc 2 →L[ℝ] Euc4} {x₀ : Euc 2} {i : Fin 4}
    (hg : HasFDerivAt g L x₀) (hconst : ∀ᶠ x in 𝓝 x₀, g x i = 0) (ξ : Euc 2) :
    (L ξ) i = 0 := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i : Euc4 →L[ℝ] ℝ).hasFDerivAt.comp x₀ hg
  have h0 : HasFDerivAt (fun x : Euc 2 => g x i) (0 : Euc 2 →L[ℝ] ℝ) x₀ :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x₀).congr_of_eventuallyEq hconst
  simpa using congrArg (fun M : Euc 2 →L[ℝ] ℝ => M ξ) (h1.unique h0)

private lemma sub24_08E_const_norm_deriv_inner_zero
    {g : Euc 2 → Euc 2} {L : Euc 2 →L[ℝ] Euc 2} {c : ℝ}
    (hg : HasFDerivAt g L 0)
    (hconst : ∀ᶠ x in 𝓝 (0 : Euc 2), ‖g x‖ = c) (q : Euc 2) :
    ⟪g 0, L q⟫ = 0 := by
  have hsq := hg.inner ℝ hg
  have h0 : HasFDerivAt (fun x : Euc 2 => ⟪g x, g x⟫) (0 : Euc 2 →L[ℝ] ℝ) 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (c ^ 2) (0 : Euc 2)).congr_of_eventuallyEq
      (hconst.mono fun x hx => by dsimp only; rw [real_inner_self_eq_norm_sq, hx])
  have hEq := congrArg (fun M : Euc 2 →L[ℝ] ℝ => M q) (hsq.unique h0)
  simp only [zero_apply, ContinuousLinearMap.comp_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply] at hEq
  rw [real_inner_comm (g 0) (L q)] at hEq
  linarith

/-- **Exact `C^∞` Local Transition Chart & Literal 4D Pole Transversality (`sub24_08E_whitney_donor_localChart_and_transversality`)**:
Constructs `Ψ_loc = (whitney l).extMap⁻¹ ∘ (T.torusMap ∘ torusNormalScale (1/2) ∘ torusChordMap)` near `0`
and proves **literal 4D pole transversality** `Function.Bijective (euc4SndCLM ∘ fderiv ℝ Ψ_loc 0 ∘ ι₁)`
directly from `Qv.body_own_whitney_model` (`ModelWhitneyQuarter ⊆ {x₁ = 0 ∧ x₃ = 0}`) and constant
radial norms of `swarmParTorusMap` along the donor core (`Im(d f_T ∘ ι₁) ⊆ {x₀ = 0 ∧ x₂ = 0}`)! -/
theorem sub24_08E_whitney_donor_localChart_and_transversality
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (z_pole : ClosedD2) (hz_open : ‖(z_pole : Euc 2)‖ < 1)
    (sgn : Bool) {α w : ℝ} (hα : |α| ≤ 1 / 16) (hw0 : 0 < w) (hw32 : w ≤ 1 / 32)
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w hα hw0 hw32)
    (hHit : (Qv.Q.S.whitney l).core z_pole = T.torusMap (torusChordMap 0)) :
    let W := Qv.Q.S.whitney l
    let H_don := T.torusMap ∘ torusNormalScale (1 / 2) ∘ torusChordMap
    let ι₁ : Euc 2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
    ∃ (Ψ_loc : Euc4 → Euc4) (r_Ψ : ℝ), 0 < r_Ψ ∧
      Ψ_loc 0 = euc2ProdToEuc4 (z_pole.1, 0) ∧
      ContDiffOn ℝ ∞ Ψ_loc (Metric.ball 0 r_Ψ) ∧
      Function.Bijective (fderiv ℝ Ψ_loc 0) ∧
      (∀ z ∈ Metric.ball 0 r_Ψ, W.extMap (Ψ_loc z) = H_don z) ∧
      Function.Bijective (euc4SndCLM.comp ((fderiv ℝ Ψ_loc 0).comp ι₁)) := by
  intro W H_don ι₁
  let z₀ : Euc4 := euc2ProdToEuc4 (z_pole.1, 0)
  let cChart := (Qv.Q.cornerChart l).chart
  let F_mod : Euc4 → Euc4 := swarmParTorusMap sgn α w ∘ torusNormalScale (1 / 2) ∘ torusChordMap
  have hzero : euc2ProdToEuc4 ((0 : Euc 2), 0) = (0 : Euc4) := euc2ProdToEuc4CLM.map_zero
  have hch0 : torusChordMap (0 : Euc4) = torusThickMap torusBaseE0 torusBaseE0 0 := by
    rw [← hzero, torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hc0 : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
    simp [hc0]
  have hns0 : torusNormalScale (1 / 2) (torusChordMap 0) = torusChordMap 0 := by
    rw [hch0, torusNormalScale_torusThickMap norm_torusBaseE0 norm_torusBaseE0 (by simp), smul_zero]
  have hFmod0_eq : H_don 0 = cChart.scaledEmbed (F_mod 0) := by
    dsimp only [H_don, F_mod, cChart, Function.comp_apply]; rw [T.torusMap_eq]
  have hW0_eq : W.extMap z₀ = cChart.scaledEmbed (F_mod 0) := by
    have hp₀ : W.extMap z₀ = W.core z_pole :=
      W.extMap_eq (z_pole, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩)
    rw [hp₀, hHit, ← hns0]; exact hFmod0_eq
  -- Compute exact norms & `cliffRhoSq < cliffR0 ^ 2` at `F_mod 0` (so `ball (F_mod 0) ε ⊆ swarmClosedTorusCarrier l`!):
  have hflip0 : swarmParFlipV1 sgn 0 = (0 : Euc 2) := by
    cases sgn <;> ext i <;> fin_cases i <;> simp [swarmParFlipV1]
  have hstrip0 : normalStripMap α w 0 = WithLp.toLp 2 ![(0 : ℝ), Real.sin α] := by
    have hsa0 : stripAngle 0 = 0 := intervalIntegral.integral_same
    ext i; fin_cases i <;> simp [normalStripMap, hsa0]
  have hsin_lt : |Real.sin α| ≤ 1 / 16 := (Real.abs_sin_le_abs).trans hα
  have hr1_pos : 0 < 1 + Real.sin α / 64 := by linarith [(abs_le.mp hsin_lt).1]
  have hr2_pos : 0 < 1 - Real.sin α / 64 := by linarith [(abs_le.mp hsin_lt).2]
  have hFmod_core : ∀ q : Euc 2, ‖q‖ ≤ 1 →
      ‖euc4FstCLM (F_mod (euc2ProdToEuc4 (q, 0)))‖ = 1 + Real.sin α / 64 ∧
      ‖euc4SndCLM (F_mod (euc2ProdToEuc4 (q, 0)))‖ = 1 - Real.sin α / 64 := fun q hq => by
    have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq).trans (by norm_num)
    have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq).trans (by norm_num)
    have hθ : ‖chordS1 (q 0)‖ = 1 := norm_chordS1 hq0
    have hφ : ‖chordS1 (q 1)‖ = 1 := norm_chordS1 hq1
    have hns : torusNormalScale (1 / 2) (torusChordMap (euc2ProdToEuc4 (q, 0))) =
        torusThickMap (chordS1 (q 0)) (chordS1 (q 1)) 0 := by
      unfold torusChordMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4,
        torusNormalScale_torusThickMap hθ hφ (by simp), smul_zero]
    have hval : F_mod (euc2ProdToEuc4 (q, 0)) =
        euc2ProdToEuc4
          ((1 + Real.sin α / 64) • swarmAngleShift2D (-(swarmNarrowPinchMap (thetaPinchScale w 0)
            (swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 0))))),
          (1 - Real.sin α / 64) • swarmAngleShift2D (-(swarmNarrowPinchMap (phiPinchScale w 0)
            (swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 1)))))) := by
      dsimp only [F_mod, Function.comp_apply]
      rw [hns]; unfold swarmParTorusMap
      rw [swarmParStrip4D_on_thick sgn α w hθ hφ (by simp), hflip0, hstrip0]
      have hθ' : ‖swarmNarrowPinchMap (thetaPinchScale w 0) (swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 0)))‖ = 1 := by
        rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ]
      have hφ' : ‖swarmNarrowPinchMap (phiPinchScale w 0) (swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 1)))‖ = 1 := by
        rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hφ]
      rw [a4CliffordTwist_torusThickMap hθ' hφ' (by simp)
        (by simp; linarith [(abs_le.mp hsin_lt).1, (abs_le.mp hsin_lt).2])]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, zero_sub, neg_div]
      rw [← sub_eq_add_neg]
      unfold swarmPsiShift
      simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [swarmAngleShift2D_smul_pos hr1_pos, swarmAngleShift2D_smul_pos hr2_pos]
    have hθ' : ‖swarmNarrowPinchMap (thetaPinchScale w 0) (swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 0)))‖ = 1 := by
      rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ]
    have hφ' : ‖swarmNarrowPinchMap (phiPinchScale w 0) (swarmPuncDiskDiffeo2D.toEquiv (chordS1 (q 1)))‖ = 1 := by
      rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hφ]
    rw [hval]
    constructor
    · simp only [euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr1_pos.le,
        norm_swarmAngleShift2D, norm_neg, hθ', mul_one]
    · simp only [euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr2_pos.le,
        norm_swarmAngleShift2D, norm_neg, hφ', mul_one]
  have hFmod0_wq : F_mod 0 ∈ DiffTop.ModelWhitneyQuarter := by
    dsimp only [F_mod, Function.comp_apply]
    rw [hns0, hch0]
    exact (swarmParTorusMap_mem_whitneyQuarter_iff sgn hα hw0 hw32 norm_torusBaseE0 norm_torusBaseE0
      (by simp)).2 ⟨rfl, rfl⟩
  have hFmod0_norm := hFmod_core 0 (by simp)
  rw [hzero] at hFmod0_norm
  have hFmod0_rho : SwarmV5Geom.cliffRhoSq (F_mod 0) < SwarmV5Geom.cliffR0 ^ 2 := by
    rw [SwarmV5Geom.cliffRhoSq, SwarmV5Geom.cliffR0_sq, hFmod0_norm.1, hFmod0_norm.2]
    have hsq : Real.sin α ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [abs_le.mp hsin_lt]
    nlinarith
  have hFmod0_ball4 : F_mod 0 ∈ Metric.ball (0 : Euc4) 4 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖F_mod 0‖ ^ 2 = ‖euc4FstCLM (F_mod 0)‖ ^ 2 + ‖euc4SndCLM (F_mod 0)‖ ^ 2 := by
      have h := SwarmV5Close.euc4_norm_sq_eq_fst_snd (F_mod 0); exact h
    rw [hFmod0_norm.1, hFmod0_norm.2] at hsq
    nlinarith [norm_nonneg (F_mod 0), abs_le.mp hsin_lt]
  -- Pull back `W.extMap` into `cChart` (so `f_W = cChart.scaledEmbed⁻¹ ∘ W.extMap` is `C^∞` near `z₀`!):
  have hSc_open : IsOpen (Metric.ball (0 : Euc4) 4) := Metric.isOpen_ball
  have hSc_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ cChart.scaledEmbed (Metric.ball 0 4) :=
    cChart.scaledEmbed_contMDiffOn (Qv.Q.cornerChart l).scale_four.le |>.mono Metric.ball_subset_closedBall
  have hSc_bij : ∀ z ∈ Metric.ball (0 : Euc4) 4,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (cChart.scaledEmbed z) ∘ cChart.scaledEmbed) z) :=
    fun z hz => (OpenChart4D_A4.ofSmoothChart4D cChart (Qv.Q.cornerChart l).scale_four).regular z hz
  -- Use `chartAt Euc4 (W.extMap z₀)` to form smooth local inverses of BOTH `cChart.scaledEmbed` and `W.extMap`!
  let e := chartAt Euc4 (W.extMap z₀)
  have he_F0 : cChart.scaledEmbed (F_mod 0) ∈ e.source := by rw [← hW0_eq]; exact mem_chart_source Euc4 _
  let V_c : Set Euc4 := Metric.ball 0 4 ∩ cChart.scaledEmbed ⁻¹' e.source
  have hVc_open' : IsOpen V_c :=
    (hSc_cd.continuousOn).isOpen_inter_preimage hSc_open e.open_source
  have hVc_cd : ContDiffOn ℝ ∞ (e ∘ cChart.scaledEmbed) V_c :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
        (hSc_cd.mono inter_subset_left) fun _ hx => hx.2)
  have hSc_bij0 : Function.Bijective (fderiv ℝ (e ∘ cChart.scaledEmbed) (F_mod 0)) := by
    have h := hSc_bij (F_mod 0) hFmod0_ball4
    rwa [← hW0_eq] at h
  let eSc : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ cChart.scaledEmbed) (F_mod 0))
    (LinearMap.ker_eq_bot.mpr hSc_bij0.1) (LinearMap.range_eq_top.mpr hSc_bij0.2)
  have hsf_c : HasStrictFDerivAt (e ∘ cChart.scaledEmbed) (eSc : Euc4 →L[ℝ] Euc4) (F_mod 0) :=
    (hVc_cd.contDiffAt (hVc_open'.mem_nhds ⟨hFmod0_ball4, he_F0⟩)).hasStrictFDerivAt_fderiv (by simp)
  let loc_c := hsf_c.toOpenPartialHomeomorph (e ∘ cChart.scaledEmbed)
  -- Local inverse of `e ∘ W.extMap` at `z₀`:
  obtain ⟨r_W0, hrW0, hW_bij, _⟩ := sub24_08E_whitney_local_inj_and_bij Qv l z_pole
  let V_W : Set Euc4 := Metric.ball z₀ r_W0 ∩ W.extMap ⁻¹' e.source
  have hVW_open : IsOpen V_W := Metric.isOpen_ball.inter (e.open_source.preimage W.contMDiff_extMap.continuous)
  have hVW_cd : ContDiffOn ℝ ∞ (e ∘ W.extMap) V_W :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
        W.contMDiff_extMap.contMDiffOn fun _ hx => hx.2)
  have hW_bij0 : Function.Bijective (fderiv ℝ (e ∘ W.extMap) z₀) := hW_bij z₀ (Metric.mem_ball_self hrW0)
  let eW : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ W.extMap) z₀)
    (LinearMap.ker_eq_bot.mpr hW_bij0.1) (LinearMap.range_eq_top.mpr hW_bij0.2)
  have hsf_W : HasStrictFDerivAt (e ∘ W.extMap) (eW : Euc4 →L[ℝ] Euc4) z₀ :=
    (hVW_cd.contDiffAt (hVW_open.mem_nhds ⟨Metric.mem_ball_self hrW0, mem_chart_source Euc4 _⟩)).hasStrictFDerivAt_fderiv (by simp)
  let loc_W := hsf_W.toOpenPartialHomeomorph (e ∘ W.extMap)
  -- Smoothness & bijective derivative of `F_mod` at `0`:
  have hch_cd : ContDiffAt ℝ ∞ torusChordMap 0 :=
    SwarmV5.contDiffOn_torusChordMap.contDiffAt
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds (by simp))
  have hch0_dom : torusChordMap (0 : Euc4) ∈ torusThickOpenDom :=
    (swarmFullThickTorus4D_subset_openDom (hzero ▸ SwarmV5.torusChordMap_mem_swarmFullThickTorus4D
      (by simp) (by simp))).1
  have hns_cd : ContDiffAt ℝ ∞ (torusNormalScale (1 / 2)) (torusChordMap 0) :=
    (contDiffOn_torusNormalScale (1 / 2)).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hch0_dom)
  have hpar0_dom : torusNormalScale (1 / 2) (torusChordMap 0) ∈ swarmParTorusOpenDom := by
    rw [hns0, hch0]; exact torusThickMap_mem_swarmParTorusOpenDom norm_torusBaseE0 norm_torusBaseE0 (by simp)
  have hpar_cd : ContDiffAt ℝ ∞ (swarmParTorusMap sgn α w) (torusNormalScale (1 / 2) (torusChordMap 0)) :=
    (contDiffOn_swarmParTorusMap sgn hα hw0 hw32).contDiffAt (isOpen_swarmParTorusOpenDom.mem_nhds hpar0_dom)
  have hFmod_cd0 : ContDiffAt ℝ ∞ F_mod 0 := hpar_cd.comp 0 (hns_cd.comp 0 hch_cd)
  have hFmod_bij0 : Function.Bijective (fderiv ℝ F_mod 0) := by
    have hd1 := hch_cd.differentiableAt (by simp)
    have hd2 := hns_cd.differentiableAt (by simp)
    have hd3 := hpar_cd.differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (swarmParTorusMap sgn α w ∘ (torusNormalScale (1 / 2) ∘ torusChordMap)) 0)
    rw [fderiv_comp 0 hd3 (hd2.comp 0 hd1), fderiv_comp 0 hd2 hd1]
    exact (swarmParTorusMap_bijective_fderiv sgn hα hw0 hw32 hpar0_dom).comp
      ((torusNormalScale_bijective_fderiv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hch0_dom).comp
        (swarmNeckGlue_torusChordMap_bijective_fderiv
          (by rw [← hzero, euc4ToEuc2Prod_euc2ProdToEuc4]; simp)
          (by rw [← hzero, euc4ToEuc2Prod_euc2ProdToEuc4]; simp)))
  -- Define `f_W := loc_c.symm ∘ e ∘ W.extMap` near `z₀` and `Ψ_loc := loc_W.symm ∘ e ∘ cChart.scaledEmbed ∘ F_mod` near `0`:
  have hloc_c_inv_cd : ContDiffAt ℝ ∞ loc_c.symm (e (cChart.scaledEmbed (F_mod 0))) :=
    (hVc_cd.contDiffAt (hVc_open'.mem_nhds ⟨hFmod0_ball4, he_F0⟩)).to_localInverse hsf_c.hasFDerivAt (by simp)
  have hloc_W_inv_cd : ContDiffAt ℝ ∞ loc_W.symm (e (W.extMap z₀)) :=
    (hVW_cd.contDiffAt (hVW_open.mem_nhds ⟨Metric.mem_ball_self hrW0, mem_chart_source Euc4 _⟩)).to_localInverse
      hsf_W.hasFDerivAt (by simp)
  let f_W : Euc4 → Euc4 := fun z => loc_c.symm (e (W.extMap z))
  let Ψ_loc : Euc4 → Euc4 := fun z => loc_W.symm (e (cChart.scaledEmbed (F_mod z)))
  have heW_cd0 : ContDiffAt ℝ ∞ (e ∘ W.extMap) z₀ :=
    hVW_cd.contDiffAt (hVW_open.mem_nhds ⟨Metric.mem_ball_self hrW0, mem_chart_source Euc4 _⟩)
  have hec_cd0 : ContDiffAt ℝ ∞ (e ∘ cChart.scaledEmbed) (F_mod 0) :=
    hVc_cd.contDiffAt (hVc_open'.mem_nhds ⟨hFmod0_ball4, he_F0⟩)
  have hloc_c_inv_cd' : ContDiffAt ℝ ∞ loc_c.symm (e (W.extMap z₀)) := by
    simpa only [← hW0_eq] using hloc_c_inv_cd
  have hfW_cd0 : ContDiffAt ℝ ∞ f_W z₀ := hloc_c_inv_cd'.comp z₀ heW_cd0
  have hloc_W_inv_cd' : ContDiffAt ℝ ∞ loc_W.symm (e (cChart.scaledEmbed (F_mod 0))) := by
    simpa only [hW0_eq] using hloc_W_inv_cd
  have hΨ_cd0 : ContDiffAt ℝ ∞ Ψ_loc 0 := hloc_W_inv_cd'.comp 0 (hec_cd0.comp 0 hFmod_cd0)
  have hfW0 : f_W z₀ = F_mod 0 := by
    dsimp only [f_W]; rw [hW0_eq]; exact loc_c.left_inv hsf_c.mem_toOpenPartialHomeomorph_source
  have hΨ0 : Ψ_loc 0 = z₀ := by
    dsimp only [Ψ_loc]; rw [← hW0_eq]; exact loc_W.left_inv hsf_W.mem_toOpenPartialHomeomorph_source
  -- Open ball `ball 0 r_Ψ` where `Ψ_loc` is `C^∞` and `W.extMap (Ψ_loc z) = H_don z`:
  let U_Fmod : Set Euc4 :=
    {z : Euc4 | ‖euc4FstCLM z‖ < 2} ∩
      torusChordMap ⁻¹' (torusThickOpenDom ∩ torusNormalScale (1 / 2) ⁻¹' swarmParTorusOpenDom)
  have hUFmod_open : IsOpen U_Fmod :=
    (SwarmV5.contDiffOn_torusChordMap.continuousOn).isOpen_inter_preimage
      (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
      ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.isOpen_inter_preimage
        isOpen_torusThickOpenDom isOpen_swarmParTorusOpenDom)
  have h0_UFmod : (0 : Euc4) ∈ U_Fmod := ⟨by simp, hch0_dom, hpar0_dom⟩
  have hFmod_on : ContDiffOn ℝ ∞ F_mod U_Fmod :=
    (contDiffOn_swarmParTorusMap sgn hα hw0 hw32).comp
      ((contDiffOn_torusNormalScale (1 / 2)).comp
        (SwarmV5.contDiffOn_torusChordMap.mono inter_subset_left) fun _ hz => hz.2.1)
      fun _ hz => hz.2.2
  obtain ⟨W_W, hWW_open, hz0_WW, hWW_sub, hWW_bij⟩ :=
    exists_open_bij_fderiv_euc4 hVW_open hVW_cd ⟨Metric.mem_ball_self hrW0, mem_chart_source Euc4 _⟩ hW_bij0
  let V_tgt : Set Euc4 := loc_W.target ∩ loc_W.symm ⁻¹' (W_W ∩ loc_W.source)
  have hVtgt_open : IsOpen V_tgt :=
    loc_W.continuousOn_symm.isOpen_inter_preimage loc_W.open_target (hWW_open.inter loc_W.open_source)
  let U_Ψ : Set Euc4 := (U_Fmod ∩ F_mod ⁻¹' V_c) ∩ (e ∘ cChart.scaledEmbed ∘ F_mod) ⁻¹' V_tgt
  have hUΨ_open : IsOpen U_Ψ :=
    ((hVc_cd.comp (hFmod_on.mono inter_subset_left) fun _ hz => hz.2).continuousOn).isOpen_inter_preimage
      (hFmod_on.continuousOn.isOpen_inter_preimage hUFmod_open hVc_open') hVtgt_open
  have h0_UΨ : (0 : Euc4) ∈ U_Ψ := by
    refine ⟨⟨h0_UFmod, hFmod0_ball4, he_F0⟩, ?_, ?_⟩
    · change e (cChart.scaledEmbed (F_mod 0)) ∈ loc_W.target
      rw [← hW0_eq]; exact loc_W.map_source hsf_W.mem_toOpenPartialHomeomorph_source
    · change Ψ_loc 0 ∈ W_W ∩ loc_W.source
      rw [hΨ0]; exact ⟨hz0_WW, hsf_W.mem_toOpenPartialHomeomorph_source⟩
  have hUΨ_nhds : U_Ψ ∈ 𝓝 (0 : Euc4) := hUΨ_open.mem_nhds h0_UΨ
  have hUΨ_cd : ContDiffOn ℝ ∞ Ψ_loc U_Ψ := by
    intro z hz
    have hloc_y : ContDiffAt ℝ ∞ loc_W.symm (e (cChart.scaledEmbed (F_mod z))) :=
      glue_contDiffAt_localInverse_euc4 hVW_open hVW_cd (fun _ _ => rfl)
        hz.2.1 (hWW_sub hz.2.2.1) (hWW_bij _ hz.2.2.1)
    have hec_z : ContDiffAt ℝ ∞ (e ∘ cChart.scaledEmbed) (F_mod z) :=
      hVc_cd.contDiffAt (hVc_open'.mem_nhds hz.1.2)
    have hF_z : ContDiffAt ℝ ∞ F_mod z :=
      hFmod_on.contDiffAt (hUFmod_open.mem_nhds hz.1.1)
    exact (hloc_y.comp z (hec_z.comp z hF_z)).contDiffWithinAt
  have hgood_nhds : {z : Euc4 | z ∈ U_Ψ ∧ F_mod z ∈ V_c ∧
      e (cChart.scaledEmbed (F_mod z)) ∈ loc_W.target ∧
      loc_W.symm (e (cChart.scaledEmbed (F_mod z))) ∈ V_W ∧
      e (W.extMap (Ψ_loc z)) ∈ loc_c.target ∧
      F_mod z ∈ loc_c.source ∧
      (torusNormalScale (1 / 2) (torusChordMap z)) ∈ swarmParTorusOpenDom} ∈ 𝓝 (0 : Euc4) := by
    refine Filter.Eventually.and hUΨ_nhds (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_
      (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)))))
    · exact hFmod_cd0.continuousAt (hVc_open'.mem_nhds ⟨hFmod0_ball4, he_F0⟩)
    · exact (hec_cd0.comp 0 hFmod_cd0).continuousAt (loc_W.open_target.mem_nhds (by
        dsimp only [Function.comp_apply]; rw [← hW0_eq]
        exact loc_W.map_source hsf_W.mem_toOpenPartialHomeomorph_source))
    · exact hΨ_cd0.continuousAt (hVW_open.mem_nhds (by rw [hΨ0]; exact ⟨Metric.mem_ball_self hrW0, mem_chart_source Euc4 _⟩))
    · have heW_at_Ψ0 : ContDiffAt ℝ ∞ (e ∘ W.extMap) (Ψ_loc 0) := by rw [hΨ0]; exact heW_cd0
      exact (heW_at_Ψ0.comp 0 hΨ_cd0).continuousAt (loc_c.open_target.mem_nhds (by
        dsimp only [Function.comp_apply]; rw [hΨ0, hW0_eq]
        exact loc_c.map_source hsf_c.mem_toOpenPartialHomeomorph_source))
    · exact hFmod_cd0.continuousAt (loc_c.open_source.mem_nhds hsf_c.mem_toOpenPartialHomeomorph_source)
    · exact (hns_cd.comp 0 hch_cd).continuousAt (isOpen_swarmParTorusOpenDom.mem_nhds hpar0_dom)
  obtain ⟨r_Ψ, hrΨ0, hrΨ_sub⟩ := Metric.mem_nhds_iff.mp hgood_nhds
  have hMatch : ∀ z ∈ Metric.ball (0 : Euc4) r_Ψ, W.extMap (Ψ_loc z) = H_don z := fun z hz => by
    have hg := hrΨ_sub hz
    have hEq_e : e (W.extMap (Ψ_loc z)) = e (cChart.scaledEmbed (F_mod z)) :=
      loc_W.right_inv hg.2.2.1
    have hEq_M : W.extMap (Ψ_loc z) = cChart.scaledEmbed (F_mod z) :=
      e.injOn hg.2.2.2.1.2 hg.2.1.2 hEq_e
    rw [hEq_M]; dsimp only [H_don, F_mod, cChart, Function.comp_apply]
    rw [T.torusMap_eq]
  have hfW_comp_Ψ : (f_W ∘ Ψ_loc) =ᶠ[𝓝 (0 : Euc4)] F_mod := by
    filter_upwards [Metric.ball_mem_nhds 0 hrΨ0] with z hz
    have hg := hrΨ_sub hz
    change loc_c.symm (e (W.extMap (Ψ_loc z))) = F_mod z
    have hEq_e : e (W.extMap (Ψ_loc z)) = e (cChart.scaledEmbed (F_mod z)) := loc_W.right_inv hg.2.2.1
    rw [hEq_e]; exact loc_c.left_inv hg.2.2.2.2.2.1
  have hChain : (fderiv ℝ f_W z₀).comp (fderiv ℝ Ψ_loc 0) = fderiv ℝ F_mod 0 := by
    have hfW_fd : HasFDerivAt f_W (fderiv ℝ f_W z₀) (Ψ_loc 0) := by
      rw [hΨ0]; exact (hfW_cd0.differentiableAt (by simp)).hasFDerivAt
    have h1 := hfW_fd.comp (0 : Euc4) (hΨ_cd0.differentiableAt (by simp)).hasFDerivAt
    exact (h1.congr_of_eventuallyEq hfW_comp_Ψ.symm).unique (hFmod_cd0.differentiableAt (by simp)).hasFDerivAt
  have hΨ_bij0 : Function.Bijective (fderiv ℝ Ψ_loc 0) := by
    have hinj : Function.Injective (fderiv ℝ Ψ_loc 0) := fun x y hxy => by
      apply hFmod_bij0.1
      have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hChain
      have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hChain
      change fderiv ℝ f_W z₀ (fderiv ℝ Ψ_loc 0 x) = _ at hx
      change fderiv ℝ f_W z₀ (fderiv ℝ Ψ_loc 0 y) = _ at hy
      rw [← hx, ← hy, hxy]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Step A: `Im(fderiv f_W z₀ ∘ ι₁) ⊆ {x₁ = 0 ∧ x₃ = 0}` via `Qv.body_own_whitney_model l`:
  have hfW_core_wq : ∀ᶠ u in 𝓝 z_pole.1,
      (f_W (euc2ProdToEuc4 (u, 0))) 1 = 0 ∧ (f_W (euc2ProdToEuc4 (u, 0))) 3 = 0 := by
    have hcont_u : ContinuousAt (fun u : Euc 2 => f_W (euc2ProdToEuc4 (u, 0))) z_pole.1 :=
      hfW_cd0.continuousAt.comp (f := fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ι₁.continuous.continuousAt
    have hcont_eW : ContinuousAt (fun u : Euc 2 => e (W.extMap (euc2ProdToEuc4 (u, 0)))) z_pole.1 :=
      heW_cd0.continuousAt.comp (f := fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ι₁.continuous.continuousAt
    have hcont_W : ContinuousAt (fun u : Euc 2 => W.extMap (euc2ProdToEuc4 (u, 0))) z_pole.1 :=
      (W.contMDiff_extMap.continuous.continuousAt (x := z₀)).comp
        (f := fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ι₁.continuous.continuousAt
    have hnhds_u : {u : Euc 2 | ‖u‖ < 1 ∧ f_W (euc2ProdToEuc4 (u, 0)) ∈ Metric.ball 0 4 ∧
        SwarmV5Geom.cliffRhoSq (f_W (euc2ProdToEuc4 (u, 0))) < SwarmV5Geom.cliffR0 ^ 2 ∧
        f_W (euc2ProdToEuc4 (u, 0)) ∈ V_c ∧
        W.extMap (euc2ProdToEuc4 (u, 0)) ∈ e.source ∧
        e (W.extMap (euc2ProdToEuc4 (u, 0))) ∈ loc_c.target} ∈ 𝓝 z_pole.1 := by
      refine Filter.Eventually.and ((isOpen_lt continuous_norm continuous_const).mem_nhds hz_open)
        (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))))
      · exact hcont_u (Metric.isOpen_ball.mem_nhds (by change f_W z₀ ∈ Metric.ball 0 4; rw [hfW0]; exact hFmod0_ball4))
      · exact (SwarmV5Geom.continuous_cliffRhoSq.continuousAt.comp hcont_u)
          ((isOpen_lt continuous_id continuous_const).mem_nhds (by
            change SwarmV5Geom.cliffRhoSq (f_W z₀) < SwarmV5Geom.cliffR0 ^ 2; rw [hfW0]; exact hFmod0_rho))
      · exact hcont_u (hVc_open'.mem_nhds (by change f_W z₀ ∈ V_c; rw [hfW0]; exact ⟨hFmod0_ball4, he_F0⟩))
      · exact hcont_W (e.open_source.mem_nhds (mem_chart_source Euc4 _))
      · exact hcont_eW (loc_c.open_target.mem_nhds (by
          change e (W.extMap z₀) ∈ loc_c.target; rw [hW0_eq]
          exact loc_c.map_source hsf_c.mem_toOpenPartialHomeomorph_source))
    filter_upwards [hnhds_u] with u hu
    set y := f_W (euc2ProdToEuc4 (u, 0))
    have hEq_e : e (cChart.scaledEmbed y) = e (W.extMap (euc2ProdToEuc4 (u, 0))) :=
      loc_c.right_inv hu.2.2.2.2.2
    have hEq_M : cChart.scaledEmbed y = W.extMap (euc2ProdToEuc4 (u, 0)) :=
      e.injOn hu.2.2.2.1.2 hu.2.2.2.2.1 hEq_e
    have hCore : W.extMap (euc2ProdToEuc4 (u, 0)) ∈ Set.range W.core :=
      ⟨⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩, (W.extMap_eq (⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩,
        ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩)).symm⟩
    have hCarrier : W.extMap (euc2ProdToEuc4 (u, 0)) ∈
        (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing := by
      rw [← hEq_M]
      rcases SwarmV5Geom.cliffRhoSq_le_mem_stage_union_puncture hu.2.2.1.le with hB | ⟨p, hp⟩
      · exact Or.inl (by rw [hLift.body_thickening_eq l]; exact ⟨y, hB, rfl⟩)
      · exact Or.inr ⟨p, by rw [hLift.puncture_framing_eq l p, hp]⟩
    obtain ⟨w, ⟨hwQ, hw4⟩, hwEq⟩ := Qv.body_own_whitney_model l ⟨hCore, hCarrier⟩
    have hyw : y = w :=
      cChart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le (Metric.ball_subset_closedBall hu.2.1) hw4
        (hEq_M.trans hwEq.symm)
    rw [hyw]; exact ⟨hwQ.2.1, hwQ.2.2.2⟩
  have hfW_deriv_13 : ∀ ξ : Euc 2,
      (fderiv ℝ f_W z₀ (ι₁ ξ)) 1 = 0 ∧ (fderiv ℝ f_W z₀ (ι₁ ξ)) 3 = 0 := fun ξ => by
    have hcomp : HasFDerivAt (f_W ∘ (ι₁ : Euc 2 → Euc4))
        ((fderiv ℝ f_W z₀).comp ι₁) z_pole.1 :=
      (hfW_cd0.differentiableAt (by simp)).hasFDerivAt.comp z_pole.1 (ι₁.hasFDerivAt (x := z_pole.1))
    exact ⟨sub24_08E_const_coord_deriv_zero hcomp (hfW_core_wq.mono fun _ h => h.1) ξ,
      sub24_08E_const_coord_deriv_zero hcomp (hfW_core_wq.mono fun _ h => h.2) ξ⟩
  -- Step B: `Im(fderiv F_mod 0 ∘ ι₁) ⊆ {x₀ = 0 ∧ x₂ = 0}` via constant radial norms of `F_mod (q, 0)`:
  have hFmod_deriv_02 : ∀ q : Euc 2,
      (fderiv ℝ F_mod 0 (ι₁ q)) 0 = 0 ∧ (fderiv ℝ F_mod 0 (ι₁ q)) 2 = 0 := fun q => by
    have hι_eq : ∀ x : Euc 2, ι₁ x = euc2ProdToEuc4 (x, 0) := fun _ => rfl
    have hcomp : HasFDerivAt (F_mod ∘ (ι₁ : Euc 2 → Euc4))
        ((fderiv ℝ F_mod 0).comp ι₁) 0 := by
      have h1 : HasFDerivAt F_mod (fderiv ℝ F_mod 0) (ι₁ 0) := by
        rw [map_zero]; exact (hFmod_cd0.differentiableAt (by simp)).hasFDerivAt
      exact h1.comp (0 : Euc 2) ι₁.hasFDerivAt
    have hF0_0 : (F_mod 0) 0 = 1 + Real.sin α / 64 := by
      have hsq : ‖euc4FstCLM (F_mod 0)‖ ^ 2 = (F_mod 0 0) ^ 2 + (F_mod 0 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      rw [hFmod0_norm.1, hFmod0_wq.2.1] at hsq
      nlinarith [hFmod0_wq.1, hr1_pos]
    have hF0_2 : (F_mod 0) 2 = 1 - Real.sin α / 64 := by
      have hsq : ‖euc4SndCLM (F_mod 0)‖ ^ 2 = (F_mod 0 2) ^ 2 + (F_mod 0 3) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      rw [hFmod0_norm.2, hFmod0_wq.2.2.2] at hsq
      nlinarith [hFmod0_wq.2.2.1, hr2_pos]
    constructor
    · have hf1 : HasFDerivAt (fun x : Euc 2 => euc4FstCLM (F_mod (ι₁ x)))
          (euc4FstCLM.comp ((fderiv ℝ F_mod 0).comp ι₁)) 0 :=
        euc4FstCLM.hasFDerivAt.comp (0 : Euc 2) hcomp
      have hEq := sub24_08E_const_norm_deriv_inner_zero hf1
        (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Euc 2) zero_lt_one) fun x hx => by
          rw [hι_eq]; exact (hFmod_core x (mem_ball_zero_iff.mp hx).le).1) q
      simp only [ContinuousLinearMap.comp_apply, map_zero] at hEq
      have hinn : ⟪euc4FstCLM (F_mod 0), euc4FstCLM (fderiv ℝ F_mod 0 (ι₁ q))⟫ =
          (1 + Real.sin α / 64) * (fderiv ℝ F_mod 0 (ι₁ q)) 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [euc4FstCLM, euc4ToEuc2Prod, hF0_0, hFmod0_wq.2.1, mul_comm]
      rw [hinn] at hEq; nlinarith [hr1_pos]
    · have hf2 : HasFDerivAt (fun x : Euc 2 => euc4SndCLM (F_mod (ι₁ x)))
          (euc4SndCLM.comp ((fderiv ℝ F_mod 0).comp ι₁)) 0 :=
        euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) hcomp
      have hEq := sub24_08E_const_norm_deriv_inner_zero hf2
        (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Euc 2) zero_lt_one) fun x hx => by
          rw [hι_eq]; exact (hFmod_core x (mem_ball_zero_iff.mp hx).le).2) q
      simp only [ContinuousLinearMap.comp_apply, map_zero] at hEq
      have hinn : ⟪euc4SndCLM (F_mod 0), euc4SndCLM (fderiv ℝ F_mod 0 (ι₁ q))⟫ =
          (1 - Real.sin α / 64) * (fderiv ℝ F_mod 0 (ι₁ q)) 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [euc4SndCLM, euc4ToEuc2Prod, hF0_2, hFmod0_wq.2.2.2, mul_comm]
      rw [hinn] at hEq; nlinarith [hr2_pos]
  -- Step C: Combine Step A & Step B to deduce literal 4D transversality!
  have hTrans : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ Ψ_loc 0).comp ι₁)) := by
    have hinj : Function.Injective (euc4SndCLM.comp ((fderiv ℝ Ψ_loc 0).comp ι₁)) := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      let v : Euc4 := fderiv ℝ Ψ_loc 0 (ι₁ q)
      let ξ : Euc 2 := euc4FstCLM v
      have hv_eq : v = ι₁ ξ := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod v]
        have hq0 : euc4SndCLM v = 0 := hq
        change euc2ProdToEuc4 (euc4FstCLM v, euc4SndCLM v) = euc2ProdToEuc4 (euc4FstCLM v, 0)
        rw [hq0]
      have hImg : fderiv ℝ F_mod 0 (ι₁ q) = fderiv ℝ f_W z₀ (ι₁ ξ) := by
        have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L (ι₁ q)) hChain
        change fderiv ℝ f_W z₀ v = fderiv ℝ F_mod 0 (ι₁ q) at h
        rw [← h, hv_eq]
      have h02 := hFmod_deriv_02 q
      have h13 := hfW_deriv_13 ξ
      have hzero_vec : fderiv ℝ F_mod 0 (ι₁ q) = 0 := by
        ext i; fin_cases i
        · exact h02.1
        · rw [hImg]; exact h13.1
        · exact h02.2
        · rw [hImg]; exact h13.2
      have hιq : ι₁ q = 0 := hFmod_bij0.1 (by rw [hzero_vec, map_zero])
      have hq' := congrArg euc4FstCLM hιq
      rw [map_zero] at hq'
      simpa [ι₁, euc2ProdToEuc4CLM, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hq'
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  refine ⟨Ψ_loc, r_Ψ, hrΨ0, hΨ0, hUΨ_cd.mono fun z hz => (hrΨ_sub hz).1, hΨ_bij0, hMatch, hTrans⟩

end WhitneyPoleEngine

section TwoBankChainClosure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- **Simultaneous 4-Segment Two-Bank Spliced Handles (`sub24_08E_actualTwoBank_splicedHandles_of_fourSegments`)**:
Across ALL `i : Bool × S2BPuncIdx Sel` simultaneously (NO `[Finite]` assumption!), constructs
locally-finite pairwise-disjoint obstacle-clearing smoothing rooms (`swRSplice_pairwise_disjoint_open_nhds` +
`exists_locallyFinite_open_expansion`), joins all 4 Link-B segments (`A_flank i → A_ext i → A_pole i → A_rec i`)
via `Sub24_08D.sub24_08D_join_three_regular_annuli` + `sub24_08D_join_two_regular_annuli`, and runs
`SwRSplice_02.swRSplice02_twoBank_torusSide_to_disjoint_handles_and_topCaps` to emit simultaneous
pairwise-disjoint spliced donor handles `(torMap i, torDom i)` starting **verbatim** on
`(A_flank i).F (handleToEuc4 q.1)` + reframed both-sides top caps `(CA_bw i, CB_bw i)`! -/
theorem sub24_08E_actualTwoBank_splicedHandles_of_fourSegments
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (hR_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    (hR_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (hTop_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing))
    (hCA_good : ∀ i, CdxUltra25TopCapGood (sep := sep) (CA_ext i))
    (hCB_good : ∀ i, CdxUltra25TopCapGood (sep := sep) (CB_ext i))
    (hCA_fin : ∀ i, (CA_ext i).disc.doublePoints.Finite)
    (hCB_fin : ∀ i, (CB_ext i).disc.doublePoints.Finite)
    (hCA_disj_allD : ∀ (i j : Bool × S2BPuncIdx Sel), Disjoint
      ((CA_ext i).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hCB_disj_allD : ∀ (i j : Bool × S2BPuncIdx Sel), Disjoint
      ((CB_ext i).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
    (A_flank A_ext A_pole A_rec : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hMatch12 : ∀ i (q : attachingRegion),
      (A_flank i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_ext i).F (handleToEuc4 q.1))
    (hMatch23 : ∀ i (q : attachingRegion),
      (A_ext i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_pole i).F (handleToEuc4 q.1))
    (hMatch34 : ∀ i (q : attachingRegion),
      (A_pole i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_rec i).F (handleToEuc4 q.1))
    (hOut4 : ∀ i (q : attachingRegion),
      (A_rec i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q i) q.1.1.1, tgReflX2D (b_w i) q.1.2.1)))
    (h12_disj : ∀ i, Disjoint ((A_flank i).F '' cdx25B_openAnnulus) ((A_ext i).F '' cdx25B_annulus))
    (h12_3_disj : ∀ i, Disjoint ((A_flank i).F '' cdx25B_annulus ∪ (A_ext i).F '' cdx25B_openAnnulus)
      ((A_pole i).F '' cdx25B_annulus))
    (h123_4_disj : ∀ i, Disjoint
      ((A_flank i).F '' cdx25B_annulus ∪ (A_ext i).F '' cdx25B_annulus ∪ (A_pole i).F '' cdx25B_openAnnulus)
      ((A_rec i).F '' cdx25B_annulus))
    (hChain_pw : Pairwise (Disjoint on fun i =>
      (A_flank i).F '' cdx25B_annulus ∪ (A_ext i).F '' cdx25B_annulus ∪
      (A_pole i).F '' cdx25B_annulus ∪ (A_rec i).F '' cdx25B_annulus))
    (hChain_lf : LocallyFinite (fun i =>
      (A_flank i).F '' cdx25B_annulus ∪ (A_ext i).F '' cdx25B_annulus ∪
      (A_pole i).F '' cdx25B_annulus ∪ (A_rec i).F '' cdx25B_annulus))
    (hOwnD_123 : ∀ i, Disjoint
      ((A_flank i).F '' cdx25B_annulus ∪ (A_ext i).F '' cdx25B_annulus ∪ (A_pole i).F '' cdx25B_annulus)
      ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hOwnD_4 : ∀ i, Disjoint ((A_rec i).F '' cdx25B_openAnnulus)
      ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hOtherD : ∀ i j, j ≠ i → Disjoint
      ((A_flank i).F '' cdx25B_annulus ∪ (A_ext i).F '' cdx25B_annulus ∪
       (A_pole i).F '' cdx25B_annulus ∪ (A_rec i).F '' cdx25B_annulus)
      ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hTop_disj : ∀ i j, Disjoint
      (Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing)
      ((A_flank j).F '' cdx25B_annulus ∪ (A_ext j).F '' cdx25B_annulus ∪
       (A_pole j).F '' cdx25B_annulus ∪ (A_rec j).F '' cdx25B_annulus))
    (N_room : Bool × S2BPuncIdx Sel → Set M)
    (hN_open : ∀ i, IsOpen (N_room i))
    (hN_small : ∀ i, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (N_room i))
    (hChain_N : ∀ i,
      (A_flank i).F '' cdx25B_annulus ∪ (A_ext i).F '' cdx25B_annulus ∪
      (A_pole i).F '' cdx25B_annulus ∪ (A_rec i).F '' cdx25B_annulus ⊆ N_room i)
    (hD_N : ∀ i, (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆ N_room i)
    {Z_obs : Set M} (hZ_cl : IsClosed Z_obs)
    (hChain_Z : ∀ i, Disjoint
      ((A_flank i).F '' cdx25B_annulus ∪ (A_ext i).F '' cdx25B_annulus ∪
       (A_pole i).F '' cdx25B_annulus ∪ (A_rec i).F '' cdx25B_annulus)
      (v0AllCapBdy Qv ∪ Z_obs))
    (hD_Z : ∀ i : Bool × S2BPuncIdx Sel, Disjoint
      ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) Z_obs) :
    let J := Bool × S2BPuncIdx Sel
    ∃ (torMap : J → Euc4 → M) (torDom : J → Set Euc4),
      Pairwise (Disjoint on fun i : J => torMap i '' modelPuncturedTorus4D) ∧
      ∀ i : J,
        let T := (R i.1).torus i.2
        let CA_bw := swRSpliceReflCap (CA_ext i) (b_w i)
        let CB_bw := swRSpliceReflCap (CB_ext i) (b_w i)
        IsOpen (torDom i) ∧
        modelPuncturedTorus4D ⊆ torDom i ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torMap i) (torDom i) ∧
        (∀ z ∈ torDom i, Function.Bijective (fderiv ℝ (chartAt Euc4 (torMap i z) ∘ torMap i) z)) ∧
        Set.InjOn (torMap i) modelPuncturedTorus4D ∧
        (∀ q : attachingRegion,
          (A_flank i).F (handleToEuc4 q.1) =
            torMap i (torusThickMap
              (SwarmV5.swarmNeckSeamParam (b_q i) ⟨q.1.1.1, q.2⟩).1.1.1
              (SwarmV5.swarmNeckSeamParam (b_q i) ⟨q.1.1.1, q.2⟩).1.2.1 q.1.2.1)) ∧
        (∀ q : attachingRegion,
          (swRSpliceReflBoundary (sub25BInj_thinDonorBoundary T (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) false) (b_w i)).map q = torMap i (torusBasisAMap q)) ∧
        (∀ q : attachingRegion,
          (swRSpliceReflBoundary (sub25BInj_thinDonorBoundary T (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) true) (b_w i)).map q = torMap i (torusBasisBMap q)) ∧
        Disjoint (torMap i '' modelPuncturedTorus4D) (v6StepDKbB Qv) ∧
        Disjoint (torMap i '' modelPuncturedTorus4D) Z_obs ∧
        HasControlDiameter r (extra05E_r1BodyRadius η_fill) (torMap i '' modelPuncturedTorus4D) ∧
        CdxUltra25TopCapGood (sep := sep) CA_bw ∧
        CdxUltra25TopCapGood (sep := sep) CB_bw ∧
        CA_bw.disc.doublePoints.Finite ∧
        CB_bw.disc.doublePoints.Finite ∧
        (∀ j : J,
          Disjoint (CA_bw.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
            (torMap j '' modelPuncturedTorus4D) ∧
          Disjoint (CB_bw.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
            (torMap j '' modelPuncturedTorus4D)) := by
  classical
  let J := Bool × S2BPuncIdx Sel
  let D_thin (i : J) : Set M := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
  let C_slot (i : J) : Set M :=
    (A_flank i).F '' cdx25B_annulus ∪ (A_ext i).F '' cdx25B_annulus ∪
    (A_pole i).F '' cdx25B_annulus ∪ (A_rec i).F '' cdx25B_annulus
  have hAnn_cl (A : Cdx25B2RegularAnnulus M) : IsClosed (A.F '' cdx25B_annulus) :=
    (cdx25B_regular_annulus_compact A).isClosed
  have hC_cl (i : J) : IsClosed (C_slot i) :=
    (((hAnn_cl (A_flank i)).union (hAnn_cl (A_ext i))).union (hAnn_cl (A_pole i))).union (hAnn_cl (A_rec i))
  have hD_cl (i : J) : IsClosed (D_thin i) :=
    (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((R i.1).torus i.2).htor_cd.continuousOn.comp
        ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
        fun _ hz => ((R i.1).torus i.2).htor_dom_full
          (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz)))).isClosed
  have hD_sub_full (i : J) : D_thin i ⊆ ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let TopAll : Set M := ⋃ j : J, Set.range (CA_ext j).disc.framing ∪ Set.range (CB_ext j).disc.framing
  have hTopAll_cl : IsClosed TopAll := hTop_lf.isClosed_iUnion fun j =>
    (isCompact_range (CA_ext j).disc.framing.continuous).isClosed.union
      (isCompact_range (CB_ext j).disc.framing.continuous).isClosed
  -- Locally-finite pairwise-disjoint open neighborhoods of `C_slot i`:
  obtain ⟨U_sep0, hUsep0_open, hC_sub_Usep0, hUsep0_pw⟩ :=
    swRSplice_pairwise_disjoint_open_nhds hC_cl hChain_pw hChain_lf
  obtain ⟨W_lf, hWlf_open, hC_sub_Wlf, hWlf_lf⟩ := exists_locallyFinite_open_expansion C_slot hChain_lf
  let U_sep (i : J) : Set M := U_sep0 i ∩ W_lf i
  have hUsep_open (i : J) : IsOpen (U_sep i) := (hUsep0_open i).inter (hWlf_open i)
  have hC_sub_Usep (i : J) : C_slot i ⊆ U_sep i := subset_inter (hC_sub_Usep0 i) (hC_sub_Wlf i)
  have hUsep_pw : Pairwise (Disjoint on U_sep) := fun i j hij =>
    (hUsep0_pw hij).mono inter_subset_left inter_subset_left
  have hUsep_lf : LocallyFinite U_sep := hWlf_lf.subset fun _ => inter_subset_right
  have hD_all_cl : IsClosed (⋃ j : J, D_thin j) :=
    (hR_lf.subset hD_sub_full).isClosed_iUnion hD_cl
  have hRim_in_U (i : J) (A : Cdx25B2RegularAnnulus M) (hA_sub : A.F '' cdx25B_annulus ⊆ C_slot i)
      (hA_disjD : Disjoint (A.F '' cdx25B_annulus) (D_thin i)) (q : attachingRegion) :
      A.F (handleToEuc4 q.1) ∈ U_sep i ∩ N_room i ∩ (v0AllCapBdy Qv ∪ Z_obs)ᶜ ∩ TopAllᶜ ∩ (⋃ j : J, D_thin j)ᶜ := by
    have hq_mem : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q
    have hA_pt : A.F (handleToEuc4 q.1) ∈ A.F '' cdx25B_annulus := ⟨_, hq_mem, rfl⟩
    have hC_pt : A.F (handleToEuc4 q.1) ∈ C_slot i := hA_sub hA_pt
    refine ⟨⟨⟨⟨hC_sub_Usep i hC_pt, hChain_N i hC_pt⟩,
      Set.disjoint_left.mp (hChain_Z i) hC_pt⟩, ?_⟩, ?_⟩
    · rintro ⟨_, ⟨j, rfl⟩, hj⟩; exact Set.disjoint_left.mp (hTop_disj j i) hj hC_pt
    · rintro ⟨_, ⟨j, rfl⟩, hj⟩
      by_cases hji : j = i
      · subst hji; exact Set.disjoint_left.mp hA_disjD hA_pt hj
      · exact Set.disjoint_left.mp (hOtherD i j hji) hC_pt hj
  have hJoin : ∀ i : J,
      ∃ A_full : Cdx25B2RegularAnnulus M,
        (∀ q : attachingRegion, A_full.F (handleToEuc4 q.1) = (A_flank i).F (handleToEuc4 q.1)) ∧
        (∀ q : attachingRegion, A_full.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
            (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q i) q.1.1.1, tgReflX2D (b_w i) q.1.2.1))) ∧
        A_full.F '' cdx25B_annulus ⊆ U_sep i ∩ N_room i ∩ (v0AllCapBdy Qv ∪ Z_obs)ᶜ ∩ TopAllᶜ ∧
        Disjoint (A_full.F '' cdx25B_openAnnulus) (D_thin i) ∧
        (∀ j : J, j ≠ i → Disjoint (A_full.F '' cdx25B_annulus) (D_thin j)) := by
    intro i
    let V_base : Set M := U_sep i ∩ N_room i ∩ (v0AllCapBdy Qv ∪ Z_obs)ᶜ ∩ TopAllᶜ ∩ (⋃ j : J, D_thin j)ᶜ
    have hVbase_open : IsOpen V_base :=
      ((((hUsep_open i |>.inter (hN_open i)).inter ((v0AllCapBdy_isClosed Qv).union hZ_cl).isOpen_compl).inter
        hTopAll_cl.isOpen_compl).inter hD_all_cl.isOpen_compl)
    let V_12 : Set M := V_base ∩ ((A_pole i).F '' cdx25B_annulus)ᶜ ∩ ((A_rec i).F '' cdx25B_annulus)ᶜ
    let V_23 : Set M := V_base ∩ ((A_rec i).F '' cdx25B_annulus)ᶜ
    have hV12_open : IsOpen V_12 := (hVbase_open.inter (hAnn_cl (A_pole i)).isOpen_compl).inter (hAnn_cl (A_rec i)).isOpen_compl
    have hV23_open : IsOpen V_23 := hVbase_open.inter (hAnn_cl (A_rec i)).isOpen_compl
    have hR12 : ∀ q : attachingRegion, (A_ext i).F (handleToEuc4 q.1) ∈ V_12 := fun q => by
      have hF_pt : (A_ext i).F (handleToEuc4 q.1) ∈ (A_flank i).F '' cdx25B_annulus :=
        ⟨_, cdx25B2_param_mem (by norm_num) (by norm_num) q, hMatch12 i q⟩
      refine ⟨⟨hRim_in_U i (A_ext i) (subset_union_right.trans (subset_union_left.trans subset_union_left))
        ((hOwnD_123 i).mono_left (subset_union_right.trans subset_union_left)) q, ?_⟩, ?_⟩
      · exact Set.disjoint_left.mp (h12_3_disj i) (Or.inl hF_pt)
      · exact Set.disjoint_left.mp (h123_4_disj i) (Or.inl (Or.inl hF_pt))
    have hR23 : ∀ q : attachingRegion, (A_pole i).F (handleToEuc4 q.1) ∈ V_23 := fun q => by
      have hE_pt : (A_pole i).F (handleToEuc4 q.1) ∈ (A_ext i).F '' cdx25B_annulus :=
        ⟨_, cdx25B2_param_mem (by norm_num) (by norm_num) q, hMatch23 i q⟩
      exact ⟨hRim_in_U i (A_pole i) (subset_union_right.trans subset_union_left)
        ((hOwnD_123 i).mono_left subset_union_right) q,
        Set.disjoint_left.mp (h123_4_disj i) (Or.inl (Or.inr hE_pt))⟩
    obtain ⟨A_123, h123_in, h123_out, h123_sub, h123_open, _⟩ :=
      sub24_08D_join_three_regular_annuli (A_flank i) (A_ext i) (A_pole i) hV12_open hV23_open
        (hMatch12 i) (hMatch23 i) (h12_disj i)
        (((h12_3_disj i).mono_left subset_union_left).union_left (Set.disjoint_left.mpr fun _ hV => hV.1.2))
        ((h12_3_disj i).mono_left subset_union_right) hR12 hR23
    have h123_disj4 : Disjoint (A_123.F '' cdx25B_openAnnulus) ((A_rec i).F '' cdx25B_annulus) :=
      (((h123_4_disj i).union_left (Set.disjoint_left.mpr fun _ (hV : _ ∈ V_12) => hV.2)).union_left
        (Set.disjoint_left.mpr fun _ (hV : _ ∈ V_23) => hV.2)).mono_left
        (h123_open.trans (by
          rintro x ((((hF | hV1) | hE) | hV2) | hP)
          · exact Or.inl (Or.inl (Or.inl (Or.inl hF)))
          · exact Or.inl (Or.inr hV1)
          · exact Or.inl (Or.inl (Or.inl (Or.inr hE)))
          · exact Or.inr hV2
          · exact Or.inl (Or.inl (Or.inr hP))))
    have hR34 : ∀ q : attachingRegion, (A_rec i).F (handleToEuc4 q.1) ∈ V_base := fun q => by
      have hP_pt : (A_rec i).F (handleToEuc4 q.1) ∈ (A_pole i).F '' cdx25B_annulus :=
        ⟨_, cdx25B2_param_mem (by norm_num) (by norm_num) q, hMatch34 i q⟩
      have hC_pt : (A_rec i).F (handleToEuc4 q.1) ∈ C_slot i := Or.inl (Or.inr hP_pt)
      refine ⟨⟨⟨⟨hC_sub_Usep i hC_pt, hChain_N i hC_pt⟩,
        Set.disjoint_left.mp (hChain_Z i) hC_pt⟩, ?_⟩, ?_⟩
      · rintro ⟨_, ⟨j, rfl⟩, hj⟩; exact Set.disjoint_left.mp (hTop_disj j i) hj hC_pt
      · rintro ⟨_, ⟨j, rfl⟩, hj⟩
        by_cases hji : j = i
        · rcases hji with rfl
          exact Set.disjoint_left.mp ((hOwnD_123 j).mono_left subset_union_right) hP_pt hj
        · exact Set.disjoint_left.mp (hOtherD i j hji) hC_pt hj
    obtain ⟨A_full, hF_in, hF_out, hF_sub, hF_open, _⟩ :=
      sub24_08D_join_two_regular_annuli A_123 (A_rec i) hVbase_open
        (fun q => (h123_out q).trans (hMatch34 i q)) h123_disj4 hR34
    have hC_in_room : C_slot i ⊆ U_sep i ∩ N_room i ∩ (v0AllCapBdy Qv ∪ Z_obs)ᶜ ∩ TopAllᶜ := fun x hx =>
      ⟨⟨⟨hC_sub_Usep i hx, hChain_N i hx⟩, Set.disjoint_left.mp (hChain_Z i) hx⟩,
        fun ⟨_, ⟨j, rfl⟩, hj⟩ => Set.disjoint_left.mp (hTop_disj j i) hj hx⟩
    have h123_room : A_123.F '' cdx25B_annulus ⊆ U_sep i ∩ N_room i ∩ (v0AllCapBdy Qv ∪ Z_obs)ᶜ ∩ TopAllᶜ :=
      h123_sub.trans (by
        rintro x ((((hF | hV1) | hE) | hV2) | hP)
        · exact hC_in_room (Or.inl (Or.inl (Or.inl hF)))
        · exact hV1.1.1.1
        · exact hC_in_room (Or.inl (Or.inl (Or.inr hE)))
        · exact hV2.1.1
        · exact hC_in_room (Or.inl (Or.inr hP)))
    have h123_disjD_all : ∀ j : J, Disjoint (A_123.F '' cdx25B_annulus) (D_thin j) := fun j => by
      refine Set.disjoint_left.mpr fun x hx hDj => ?_
      rcases h123_sub hx with ((((hF | hV1) | hE) | hV2) | hP)
      · by_cases hji : j = i
        · subst hji; exact Set.disjoint_left.mp (hOwnD_123 j) (Or.inl (Or.inl hF)) hDj
        · exact Set.disjoint_left.mp (hOtherD i j hji) (Or.inl (Or.inl (Or.inl hF))) hDj
      · exact hV1.1.1.2 (Set.mem_iUnion.mpr ⟨j, hDj⟩)
      · by_cases hji : j = i
        · subst hji; exact Set.disjoint_left.mp (hOwnD_123 j) (Or.inl (Or.inr hE)) hDj
        · exact Set.disjoint_left.mp (hOtherD i j hji) (Or.inl (Or.inl (Or.inr hE))) hDj
      · exact hV2.1.2 (Set.mem_iUnion.mpr ⟨j, hDj⟩)
      · by_cases hji : j = i
        · subst hji; exact Set.disjoint_left.mp (hOwnD_123 j) (Or.inr hP) hDj
        · exact Set.disjoint_left.mp (hOtherD i j hji) (Or.inl (Or.inr hP)) hDj
    refine ⟨A_full, fun q => (hF_in q).trans (h123_in q), fun q => (hF_out q).trans (hOut4 i q), ?_, ?_, ?_⟩
    · exact hF_sub.trans (by
        rintro x ((h1 | hV) | hR)
        · exact h123_room h1
        · exact hV.1
        · exact hC_in_room (Or.inr hR))
    · refine ((h123_disjD_all i).union_left
        (Set.disjoint_left.mpr (by exact fun _ hV hDi => hV.2 (Set.mem_iUnion.mpr ⟨i, hDi⟩))) |>.union_left
        (hOwnD_4 i)).mono_left hF_open
    · intro j hji
      exact ((h123_disjD_all j).union_left
        (Set.disjoint_left.mpr (by exact fun _ hV hDj => hV.2 (Set.mem_iUnion.mpr ⟨j, hDj⟩))) |>.union_left
        ((hOtherD i j hji).mono_left subset_union_right)).mono_left hF_sub
  choose A_full hAF_in hAF_out hAF_room hAF_ownD hAF_othD using hJoin
  have hAF_pw : Pairwise (Disjoint on fun i : J => (A_full i).F '' cdx25B_annulus) := fun i j hij =>
    (hUsep_pw hij).mono ((hAF_room i).trans fun _ h => h.1.1.1) ((hAF_room j).trans fun _ h => h.1.1.1)
  have hAF_lf : LocallyFinite (fun i : J => (A_full i).F '' cdx25B_annulus) :=
    hUsep_lf.subset fun i => (hAF_room i).trans fun _ h => h.1.1.1
  obtain ⟨torMap, torDom, hTor_pw, hTor_props⟩ :=
    swRSplice02_twoBank_torusSide_to_disjoint_handles_and_topCaps R hR_pw hR_lf CA_ext CB_ext hTop_lf
      hCA_good hCB_good hCA_fin hCB_fin hCA_disj_allD hCB_disj_allD b_q b_w A_full hAF_pw hAF_lf
      hAF_out hAF_ownD hAF_othD
      (fun i j => Set.disjoint_right.mpr fun _ hA hT =>
        (hAF_room j hA).2 (Set.mem_iUnion.mpr ⟨i, hT.imp (fun ⟨q, _, hq⟩ => ⟨q, hq⟩) (fun ⟨q, _, hq⟩ => ⟨q, hq⟩)⟩))
      N_room hN_open hN_small (fun i => (hAF_room i).trans fun _ h => h.1.1.2) hD_N hZ_cl
      (fun i => Set.disjoint_left.mpr fun _ hA => (hAF_room i hA).1.2) hD_Z
  refine ⟨torMap, torDom, hTor_pw, fun i => ?_⟩
  obtain ⟨hO, hM, hCD, hBij, hInj, hSm, _, hBA, hBB, hWall, hZ, hSmall, hGA, hGB, hFA, hFB, hOp⟩ := hTor_props i
  exact ⟨hO, hM, hCD, hBij, hInj, fun q => (hAF_in i q).symm.trans (hSm q),
    hBA, hBB, hWall, hZ, hSmall, hGA, hGB, hFA, hFB, hOp⟩

end TwoBankChainClosure

#print axioms sub24_08E_baseF_eq_whitneyExt_linear
#print axioms sub24_08E_whitney_poleRoom_and_lift
#print axioms sub24_08E_whitney_donor_localChart_and_transversality
#print axioms sub24_08E_actualTwoBank_splicedHandles_of_fourSegments

end Poincare4DModern.Core
