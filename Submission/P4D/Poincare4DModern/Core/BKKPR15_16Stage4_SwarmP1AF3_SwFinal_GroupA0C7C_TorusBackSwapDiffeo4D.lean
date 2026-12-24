/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7C1_BackSwapSets4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B6A_BackSwapEuc4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C7C: Manifold-Level Back-Arc Swap Diffeomorphism Family (`swA0C7C_backSwap_diffeo_family`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7C_TorusBackSwapDiffeo4D`)

Lifts `swFinalGroupA0B6A_curved_backSwap_euc4` via `exists_smoothDiffeo4D_of_compact_supported`
along `swA0C7PsiBack` for every crossing `p` with `τ_u p = true` (`SmoothDiffeo4D.refl` / `∅` for
`τ_u p = false`), exporting `Φ_back`, compact globally pairwise-disjoint locally-finite supports
`S_back`, tight flank set `Z_flank_tight`, full exterior/core/`v6StepDKbB` clearance, wide `O_17w`
avoidance preservation, and exact rigid `±1/2` flank swap.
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
open scoped Manifold ContDiff Classical

section GroupA0C7C

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

private abbrev A0C7CCap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

/-- **Main Theorem (`swA0C7C_backSwap_diffeo_family`)**:
Exports manifold-level back-arc swap diffeomorphisms `Φ_back p`, compact globally pairwise-disjoint
locally-finite supports `S_back p`, and tight closed flank set `Z_flank_tight` satisfying all 7
requirements of `#712` (with closed flank endpoint inequalities `15/32 ≤ |w 1| ≤ 21/32` required by
compactness of `S_back p`). -/
theorem swA0C7C_backSwap_diffeo_family
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, A0C7CCap R false i} {CB_ext : ∀ i, A0C7CCap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_out_env : Set M} {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {a k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    {W_cross : S2BPuncIdx Sel → Set M} {Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M}
    {Z_flank : Set M} {D_1 : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {τ_u σ_n : S2BPuncIdx Sel → Bool} {scale_1 : S2BPuncIdx Sel → ℝ}
    (hZout_cl : IsClosed Z_out_env)
    (B1 : SwFinalA0B5Stage1Bundle (sep := sep) (R := R) (CA_ext := CA_ext) (CB_ext := CB_ext)
      Z_out_env R_src a k_exp t_p lam c_tot W_cross Φ_sub Φ_ch Z_flank D_1 τ_u σ_n scale_1)
    {Z_core : Set M} (hZcore_cl : IsClosed Z_core)
    (hZcore_S1 : ∀ l : Qv.Q.S.κ, Disjoint Z_core (S1.T l).stage.toThickened.thickening) :
    let O_17w : Set Euc4 := {w ∈ swFinalGroupA4Usub | 17 / 16 < ‖euc4SndCLM w‖ ∨ (5 / 8 < |w 1| ∧ 1 < ‖euc4SndCLM w‖)}
    ∃ (Φ_back : S2BPuncIdx Sel → SmoothDiffeo4D M)
      (S_back : S2BPuncIdx Sel → Set M)
      (Z_flank_tight : Set M),
      Z_flank_tight ⊆ Z_flank ∧ IsClosed Z_flank_tight ∧
      (∀ p, ∀ w ∈ swFinalGroupA4Usub, 3 / 8 < |w 1| → |w 1| < 5 / 8 →
        1 < ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ < 17 / 16 → Φ_sub p w ∈ Z_flank_tight) ∧
      (∀ p, IsCompact (S_back p)) ∧
      Pairwise (Disjoint on S_back) ∧
      LocallyFinite S_back ∧
      (∀ p y, y ∉ S_back p → Φ_back p y = y) ∧
      (∀ p, MapsTo (Φ_back p) (S_back p) (S_back p)) ∧
      (∀ p, τ_u p = false → S_back p = ∅ ∧ Φ_back p = SmoothDiffeo4D.refl M) ∧
      (∀ p, S_back p ⊆ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env (swFinalGroupF_owner Sel (true, p))) ∧
      (∀ p, Disjoint (S_back p) (v6StepDKbB Qv)) ∧
      (∀ p l, Disjoint (S_back p) ((S1.T l).stage.toThickened.thickening)) ∧
      (∀ p z, Disjoint (S_back p) (Set.range (G.C z).disc.core)) ∧
      (∀ p, ∀ y ∈ S_back p,
        (y ∉ Z_core ∧ y ∉ Z_flank_tight ∧ y ∉ Φ_sub p '' {w ∈ swFinalGroupA4Usub | |w 1| ≤ 5 / 8}) ∨
        (∃ w ∈ swFinalGroupA4Usub, y = Φ_sub p w ∧ |w 0| ≤ 1 / 16 ∧ 15 / 32 ≤ |w 1| ∧ |w 1| ≤ 21 / 32 ∧
          1 < ‖euc4SndCLM w‖ ∧ ‖euc4SndCLM w‖ < 145 / 128)) ∧
      (∀ p, ∀ y ∈ S_back p ∩ Z_core,
        (∀ w ∈ swFinalGroupA4Usub, y = Φ_sub p w → 17 / 16 < ‖euc4SndCLM w‖) →
        Φ_back p y ∉ Z_flank_tight ∩ (⋃ q, Φ_ch q '' O_17w)ᶜ) ∧
      (∀ p (s₁ t w₂ w₃ : ℝ), τ_u p = true → |s₁| ≤ 1 / 1024 → |t| ≤ 1 / 256 →
        (17 / 16 : ℝ) ≤ ‖WithLp.toLp 2 ![w₂, w₃]‖ →
        ‖WithLp.toLp 2 ![w₂, w₃]‖ ≤ (17 / 16 : ℝ) * (1 + 1 / 512) →
        Φ_back p (Φ_sub p (WithLp.toLp 2 ![s₁, 1 / 2 + t, w₂, w₃])) = Φ_sub p (WithLp.toLp 2 ![s₁, -(1 / 2) + t, w₂, w₃]) ∧
        Φ_back p (Φ_sub p (WithLp.toLp 2 ![s₁, -(1 / 2) + t, w₂, w₃])) = Φ_sub p (WithLp.toLp 2 ![s₁, 1 / 2 + t, w₂, w₃])) := by
  classical
  intro O_17w
  let Z_flank_tight : Set M := Z_flank ∩ ⋃ q : S2BPuncIdx Sel, swA0C7CStripMap S1 Sel t_p lam c_tot q '' swA0C7CStripDomEuc
  obtain ⟨hZft_sub, hZft_cl, hZft_in, hZft_arc⟩ := swA0C7C_zflankTight_props B1
  obtain ⟨δ_back, hδ_bd, hMid_cl, hMid_pw, hMid_lf⟩ :=
    swA0C7C_twoStep_delta_back hFull h04A hZout_cl B1 hZft_cl hZft_arc hZcore_cl hZcore_S1
  have htp_half (p : S2BPuncIdx Sel) :
      if ((Sel.partner p.1 p.2).1).2.1.isLeft then -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4) := by
    have h := B1.htp p; split_ifs at h ⊢; exact ⟨h.1, by linarith [h.2]⟩; exact h
  have hReg := swA0C7_psiBack_regular_and_overlap B1.hlam B1.hct htp_half B1.hEval B1.hParEq
  let s_lo (p : S2BPuncIdx Sel) : ℝ := 1 + δ_back p / 4
  let s_hi (p : S2BPuncIdx Sel) : ℝ := 2 * (1132 / 1000 : ℝ) - s_lo p
  let B_supp (p : S2BPuncIdx Sel) : Set Euc4 :=
    {z : Euc4 | |z 0| < 1 / 16 ∧ |z 1| < swA0C7BackL (swFinalGroupA4IsB Sel p) + 1 / 32 ∧
      s_lo p < ‖euc4SndCLM z‖ ^ 2 ∧ ‖euc4SndCLM z‖ ^ 2 < s_hi p}
  let K_supp (p : S2BPuncIdx Sel) : Set Euc4 :=
    {z : Euc4 | |z 0| ≤ 1 / 16 ∧ |z 1| ≤ swA0C7BackL (swFinalGroupA4IsB Sel p) + 1 / 32 ∧
      s_lo p ≤ ‖euc4SndCLM z‖ ^ 2 ∧ ‖euc4SndCLM z‖ ^ 2 ≤ s_hi p}
  let K_act (p : S2BPuncIdx Sel) : Set Euc4 :=
    K_supp p ∩ ({z : Euc4 | swA0C7BackL (swFinalGroupA4IsB Sel p) - 5 / 32 ≤ |z 1|} ∪
      {z : Euc4 | ‖euc4SndCLM z‖ ^ 2 ≤ 1 + 2 * δ_back p})
  have hKsupp_cpt (p : S2BPuncIdx Sel) : IsCompact (K_supp p) := by
    have hcl : IsClosed (K_supp p) :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
          ((isClosed_le continuous_const (euc4SndCLM.continuous.norm.pow 2)).inter
            (isClosed_le (euc4SndCLM.continuous.norm.pow 2) continuous_const)))
    refine (isCompact_closedBall (0 : Euc4) 5).of_isClosed_subset hcl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
    have hL : swA0C7BackL (swFinalGroupA4IsB Sel p) ≤ 4 := by
      unfold swA0C7BackL; cases swFinalGroupA4IsB Sel p <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [Real.pi_lt_four]
    have h0 : (z 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
    have h1 : (z 1) ^ 2 ≤ 20 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1, swA0C7BackL_ge_quarter (swFinalGroupA4IsB Sel p)]
    have hshi : s_hi p ≤ 2 := by dsimp only [s_hi, s_lo]; linarith [(hδ_bd p).1]
    nlinarith [norm_nonneg z, hz.2.2.2]
  have hKsupp_sub_U (p : S2BPuncIdx Sel) : K_supp p ⊆ swA0C7Uback (swA0C7BackL (swFinalGroupA4IsB Sel p)) := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2.1],
     by have := hz.2.2.1; dsimp only [s_lo] at this; nlinarith [(hδ_bd p).1, norm_nonneg (euc4SndCLM z)],
     by have := hz.2.2.2; dsimp only [s_hi, s_lo] at this; nlinarith [(hδ_bd p).1, norm_nonneg (euc4SndCLM z)]⟩
  have hKact_cpt (p : S2BPuncIdx Sel) : IsCompact (K_act p) :=
    (hKsupp_cpt p).of_isClosed_subset ((hKsupp_cpt p).isClosed.inter
      ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs).union
        (isClosed_le (euc4SndCLM.continuous.norm.pow 2) continuous_const))) inter_subset_left
  have hLiftEx (p : S2BPuncIdx Sel) :
      ∃ (Θ : SmoothEucDiffeo 4) (Φ : SmoothDiffeo4D M),
        (∀ z ∈ K_supp p, Φ (swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z) =
          swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) (Θ.toEquiv z)) ∧
        (∀ y, y ∉ swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) '' K_act p → Φ y = y) ∧
        MapsTo Φ (swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) '' K_act p)
          (swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) '' K_act p) ∧
        (∀ z, Θ.toEquiv z ≠ z → z ∈ B_supp p ∧ Θ.toEquiv z ∈ B_supp p ∧
          (|(Θ.toEquiv z) 1| ≤ swA0C7BackL (swFinalGroupA4IsB Sel p) - 5 / 32 → ‖euc4SndCLM (Θ.toEquiv z)‖ ^ 2 < 1 + 2 * δ_back p)) ∧
        (∀ z, swA0C7BackL (swFinalGroupA4IsB Sel p) - 1 / 8 ≤ |(Θ.toEquiv z) 1| →
          (17 / 16 : ℝ) < ‖euc4SndCLM z‖ → (17 / 16 : ℝ) < ‖euc4SndCLM (Θ.toEquiv z)‖) ∧
        (∀ (s₁ t w₂ w₃ : ℝ), |s₁| ≤ 1 / 1024 → |t| ≤ 1 / 256 →
          (17 / 16 : ℝ) ≤ ‖euc4SndCLM (WithLp.toLp 2 ![s₁, -swA0C7BackL (swFinalGroupA4IsB Sel p) + t, w₂, w₃])‖ →
          ‖euc4SndCLM (WithLp.toLp 2 ![s₁, -swA0C7BackL (swFinalGroupA4IsB Sel p) + t, w₂, w₃])‖ ≤ (17 / 16 : ℝ) * (1 + 1 / 512) →
          Θ.toEquiv (WithLp.toLp 2 ![s₁, -swA0C7BackL (swFinalGroupA4IsB Sel p) + t, w₂, w₃]) =
            WithLp.toLp 2 ![s₁, swA0C7BackL (swFinalGroupA4IsB Sel p) + t, w₂, w₃] ∧
          Θ.toEquiv (WithLp.toLp 2 ![s₁, swA0C7BackL (swFinalGroupA4IsB Sel p) + t, w₂, w₃]) =
            WithLp.toLp 2 ![s₁, -swA0C7BackL (swFinalGroupA4IsB Sel p) + t, w₂, w₃]) := by
    obtain ⟨Θ, hΘ_out, hΘ_mid, hΘ_ne, hΘ_17, hΘ_swap⟩ :=
      swFinalGroupA0B6A_curved_backSwap_euc4 (swA0C7BackL_ge_quarter (swFinalGroupA4IsB Sel p)) (hδ_bd p).1 (hδ_bd p).2
    have hB_open : IsOpen (B_supp p) :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
          ((isOpen_lt continuous_const (euc4SndCLM.continuous.norm.pow 2)).inter
            (isOpen_lt (euc4SndCLM.continuous.norm.pow 2) continuous_const)))
    have hBK : B_supp p ⊆ K_supp p := fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
    have hΘ_id : ∀ z, z ∉ B_supp p → Θ.toEquiv z = z := fun z hz => (hΘ_out z (by
      by_contra h; push Not at h; exact hz ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩)).1
    obtain ⟨Φ, hΦ_on, hΦ_out, _⟩ := exists_smoothDiffeo4D_of_compact_supported
      (swA0C7Uback_isOpen _) hB_open (hKsupp_cpt p) hBK (hKsupp_sub_U p)
      (hReg p).1 (hReg p).2.1 (hReg p).2.2.1 Θ hΘ_id
    refine ⟨Θ, Φ, hΦ_on, fun y hy => ?_, ?_, fun z hne => ?_, fun z hge h17 => (hΘ_17 z hge).2 h17, hΘ_swap⟩
    · by_cases hyB : y ∈ swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) '' B_supp p
      · rcases hyB with ⟨z, hzB, rfl⟩
        have hzNot : z ∉ K_act p := fun hzA => hy ⟨z, hzA, rfl⟩
        have h1 : |z 1| < swA0C7BackL (swFinalGroupA4IsB Sel p) - 5 / 32 ∧ 1 + 2 * δ_back p < ‖euc4SndCLM z‖ ^ 2 := by
          by_contra h; push Not at h
          exact hzNot ⟨hBK hzB, if hle : swA0C7BackL (swFinalGroupA4IsB Sel p) - 5 / 32 ≤ |z 1| then Or.inl hle
            else Or.inr (h (not_le.mp hle))⟩
        rw [hΦ_on z (hBK hzB), (hΘ_mid z h1.1.le h1.2.le).1]
      · exact hΦ_out y hyB
    · rintro _ ⟨z, hzA, rfl⟩
      rw [hΦ_on z hzA.1]
      by_cases hne : Θ.toEquiv z = z
      · rw [hne]; exact ⟨z, hzA, rfl⟩
      · have h3 := hΘ_ne z hne
        refine ⟨Θ.toEquiv z, ⟨hBK ⟨h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.1⟩, ?_⟩, rfl⟩
        by_cases hle : swA0C7BackL (swFinalGroupA4IsB Sel p) - 5 / 32 ≤ |(Θ.toEquiv z) 1|
        · exact Or.inl hle
        · exact Or.inr (h3.2.2.2.2.2.2.2.2 (not_le.mp hle).le).le
    · have h3 := hΘ_ne z hne
      exact ⟨⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1⟩, ⟨h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.1⟩, h3.2.2.2.2.2.2.2.2⟩
  choose Θ_raw Φ_raw hΦ_on hΦ_out hΦ_maps hΘ_ne hΘ_17 hΘ_swap using hLiftEx
  let S_back (p : S2BPuncIdx Sel) : Set M := if τ_u p then swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) '' K_act p else ∅
  let Φ_back (p : S2BPuncIdx Sel) : SmoothDiffeo4D M := if τ_u p then Φ_raw p else SmoothDiffeo4D.refl M
  have hKact_split (p : S2BPuncIdx Sel) {z : Euc4} (hz : z ∈ K_act p) :
      z ∈ swA0C7BackShellDom (swFinalGroupA4IsB Sel p) (δ_back p) ∨
      (∃ w ∈ swFinalGroupA4Usub, swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z = Φ_sub p w ∧
        |w 0| ≤ 1 / 16 ∧ 15 / 32 ≤ |w 1| ∧ |w 1| ≤ 21 / 32 ∧ 1 < ‖euc4SndCLM w‖ ∧ ‖euc4SndCLM w‖ < 145 / 128 ∧
        1 + δ_back p / 4 ≤ ‖euc4SndCLM w‖ ^ 2 ∧ ‖euc4SndCLM w‖ = ‖euc4SndCLM z‖) := by
    have hr1 : 1 < ‖euc4SndCLM z‖ := by
      have := hz.1.2.2.1; dsimp only [s_lo] at this; nlinarith [(hδ_bd p).1, norm_nonneg (euc4SndCLM z)]
    have hr145 : ‖euc4SndCLM z‖ < 145 / 128 := by
      have := hz.1.2.2.2; dsimp only [s_hi, s_lo] at this; nlinarith [(hδ_bd p).1, norm_nonneg (euc4SndCLM z)]
    by_cases hmid : |z 1| ≤ swA0C7BackL (swFinalGroupA4IsB Sel p) - 5 / 32 ∧ ‖euc4SndCLM z‖ ^ 2 ≤ 1 + 2 * δ_back p
    · exact Or.inl ⟨hz.1.1, hmid.1, by nlinarith, hmid.2⟩
    · have hfl : swA0C7BackL (swFinalGroupA4IsB Sel p) - 5 / 32 ≤ |z 1| := by
        rcases hz.2 with h | h; exact h
        by_contra hlt; exact hmid ⟨(not_le.mp hlt).le, h⟩
      obtain ⟨hwU, hEq, hw0, h15, h21, hnr, _⟩ := swA0C7C_psiBack_flank_eq_phiSub B1.hEval p hz.1.1 hfl hz.1.2.1 hr1 hr145
      exact Or.inr ⟨_, hwU, hEq, hw0, h15, h21, hnr.symm ▸ hr1, hnr.symm ▸ hr145, by rw [hnr]; exact hz.1.2.2.1, hnr⟩
  have hS_sub_mid_or_U (p : S2BPuncIdx Sel) : S_back p ⊆
      (swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) '' swA0C7BackShellDom (swFinalGroupA4IsB Sel p) (δ_back p)) ∪
      (Φ_sub p '' swFinalGroupA4Usub) := by
    intro y hy; dsimp only [S_back] at hy; split_ifs at hy with hτ
    · rcases hy with ⟨z, hz, rfl⟩
      rcases hKact_split p hz with hm | ⟨w, hwU, hEq, _⟩
      · exact Or.inl ⟨z, hm, rfl⟩
      · exact Or.inr ⟨w, hwU, hEq.symm⟩
    · exact hy.elim
  refine ⟨Φ_back, S_back, Z_flank_tight, hZft_sub, hZft_cl, hZft_in, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; dsimp only [S_back]; split_ifs
    · exact (hKact_cpt p).image_of_continuousOn ((hReg p).1.continuousOn.mono (inter_subset_left.trans (hKsupp_sub_U p)))
    · exact isCompact_empty
  · intro p q hpq; dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro y hyp hyq
    dsimp only [S_back] at hyp hyq; split_ifs at hyp with hτp; swap; exact hyp
    split_ifs at hyq with hτq; swap; exact hyq
    rcases hyp with ⟨zp, hzp, rfl⟩; rcases hyq with ⟨zq, hzq, hEq⟩
    rcases hKact_split p hzp with hmp | ⟨wp, hwpU, hEqp, hwp0, hwp15, hwp21, hwp1, hwp145, hwpδ, _⟩
    · rcases hKact_split q hzq with hmq | ⟨wq, _, hEqq, hwq0, hwq15, hwq21, hwq1, hwq145, hwqδ, _⟩
      · exact Set.disjoint_left.mp (hMid_pw hpq) ⟨zp, hmp, rfl⟩ ⟨zq, hmq, hEq⟩
      · have hcl := hMid_cl p zp hmp
        by_cases hAB : swFinalGroupA4IsB Sel q = false ∨ swFinalGroupA4IsB Sel p = true
        · exact hcl.2.2.2.2.2.2.2.2.1 q hpq.symm hAB ⟨wq, ⟨hwq0, hwq15, hwq21, hwq1.le, by linarith⟩, hEqq.symm.trans hEq⟩
        · push Not at hAB
          have hBq : swFinalGroupA4IsB Sel q = true := Bool.eq_true_of_not_eq_false hAB.1
          have hBp : swFinalGroupA4IsB Sel p = false := Bool.eq_false_of_not_eq_true hAB.2
          exact hcl.2.2.2.2.2.2.2.2.2 hBp q hBq ⟨wq, ⟨hwq0, hwq15, hwq21, hwqδ, by linarith⟩, hEqq.symm.trans hEq⟩
    · rcases hKact_split q hzq with hmq | ⟨wq, hwqU, hEqq, _⟩
      · have hcl := hMid_cl q zq hmq
        by_cases hAB : swFinalGroupA4IsB Sel p = false ∨ swFinalGroupA4IsB Sel q = true
        · exact hcl.2.2.2.2.2.2.2.2.1 p hpq hAB ⟨wp, ⟨hwp0, hwp15, hwp21, hwp1.le, by linarith⟩, hEqp.symm.trans hEq.symm⟩
        · push Not at hAB
          have hBp : swFinalGroupA4IsB Sel p = true := Bool.eq_true_of_not_eq_false hAB.1
          have hBq : swFinalGroupA4IsB Sel q = false := Bool.eq_false_of_not_eq_true hAB.2
          exact hcl.2.2.2.2.2.2.2.2.2 hBq p hBp ⟨wp, ⟨hwp0, hwp15, hwp21, hwpδ, by linarith⟩, hEqp.symm.trans hEq.symm⟩
      · exact Set.disjoint_left.mp (B1.hpw hpq) ⟨wp, hwpU, hEqp.symm⟩ ⟨wq, hwqU, hEqq.symm.trans hEq⟩
  · intro x
    obtain ⟨U, hU, hfin1⟩ := hMid_lf x
    obtain ⟨V, hV, hfin2⟩ := B1.hlf x
    refine ⟨U ∩ V, Filter.inter_mem hU hV, (hfin1.union hfin2).subset fun p ⟨y, hyS, hyU, hyV⟩ => ?_⟩
    rcases hS_sub_mid_or_U p hyS with hm | hu
    · exact Or.inl ⟨y, hm, hyU⟩
    · exact Or.inr ⟨y, hu, hyV⟩
  · intro p y hy; dsimp only [Φ_back, S_back] at hy ⊢; split_ifs at hy ⊢; exact hΦ_out p y hy; rfl
  · intro p y hy; dsimp only [Φ_back, S_back] at hy ⊢; split_ifs at hy ⊢; exact hΦ_maps p hy; exact hy
  · intro p hτ; simp [S_back, Φ_back, hτ]
  · intro p y hy; dsimp only [S_back] at hy; split_ifs at hy with hτ; swap; exact hy.elim
    rcases hy with ⟨z, hz, rfl⟩
    rcases hKact_split p hz with hm | ⟨w, hwU, hEq, hw0, h15, h21, h1, h145, _⟩
    · exact (hMid_cl p z hm).1
    · rw [hEq]
      exact (B1.hExt p w hwU h1).2 (B1.hRampClear p w hwU (by linarith) (by linarith) h21 h1 (by linarith))
  · intro p; rw [Set.disjoint_left]; intro y hy; dsimp only [S_back] at hy; split_ifs at hy with hτ; swap; exact hy.elim
    rcases hy with ⟨z, hz, rfl⟩
    rcases hKact_split p hz with hm | ⟨w, hwU, hEq, _, h15, _, h1, _⟩
    · exact (hMid_cl p z hm).2.2.1
    · rw [hEq, ← B1.hΦch_eq p w hwU (Or.inr (Or.inl (by linarith)))]
      exact B1.hΦch_wall5 p w hwU h1 (by rcases le_abs.mp h15 with h | h; exact Or.inr (Or.inl (by linarith)); exact Or.inl (by linarith))
  · intro p l; rw [Set.disjoint_left]; intro y hy; dsimp only [S_back] at hy; split_ifs at hy with hτ; swap; exact hy.elim
    rcases hy with ⟨z, hz, rfl⟩
    rcases hKact_split p hz with hm | ⟨w, hwU, hEq, _, _, _, h1, _⟩
    · exact (hMid_cl p z hm).2.2.2.1 l
    · rw [hEq]; exact (B1.hExt p w hwU h1).1 l
  · intro p z_c; rw [Set.disjoint_left]; intro y hy; dsimp only [S_back] at hy; split_ifs at hy with hτ; swap; exact hy.elim
    rcases hy with ⟨z, hz, rfl⟩
    rcases hKact_split p hz with hm | ⟨w, hwU, hEq, hw0, h15, h21, h1, h145, _⟩
    · by_cases hzeq : z_c = (Sel.partner p.1 p.2).1
      · subst hzeq; exact (hMid_cl p z hm).2.2.2.2.1
      · exact fun hC => (hMid_cl p z hm).2.1.2 (Or.inr (Or.inr (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨z_c, hzeq⟩, hC⟩)))))
    · rw [hEq]
      by_cases hzeq : z_c = (Sel.partner p.1 p.2).1
      · subst hzeq; exact B1.hRampClear p w hwU (by linarith) (by linarith) h21 h1 (by linarith)
      · exact fun hC => (B1.hW_base p (B1.hΦW p ⟨w, hwU, rfl⟩)).2
          (Or.inr (Or.inr (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨z_c, hzeq⟩, hC⟩)))))
  · intro p y hy; dsimp only [S_back] at hy; split_ifs at hy with hτ; swap; exact hy.elim
    rcases hy with ⟨z, hz, rfl⟩
    rcases hKact_split p hz with hm | ⟨w, hwU, hEq, hw0, h15, h21, h1, h145, _⟩
    · have h := hMid_cl p z hm; exact Or.inl ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
    · exact Or.inr ⟨w, hwU, hEq, hw0, h15, h21, h1, h145⟩
  · intro p y ⟨hyS, hyC⟩ h17 ⟨hyFt, hyNotO⟩
    dsimp only [S_back] at hyS; dsimp only [Φ_back] at hyFt hyNotO; split_ifs at hyS with hτ; swap; exact hyS.elim
    simp only [hτ, ↓reduceIte] at hyFt hyNotO
    rcases hyS with ⟨z, hzA, rfl⟩
    rcases hKact_split p hzA with hm | ⟨w, hwU, hEq, _, _, _, _, _, _, hnr⟩
    · exact (hMid_cl p z hm).2.2.2.2.2.1 hyC
    · have hz17 : 17 / 16 < ‖euc4SndCLM z‖ := hnr ▸ h17 w hwU hEq
      rw [hΦ_on p z hzA.1] at hyFt hyNotO
      set z' := (Θ_raw p).toEquiv z
      by_cases hne : z' = z
      · rw [hne, hEq] at hyNotO
        have hw17 : 17 / 16 < ‖euc4SndCLM w‖ := h17 w hwU hEq
        have hch : Φ_ch p w = Φ_sub p w := B1.hΦch_eq p w hwU (Or.inr (Or.inl (by
          rcases hKact_split p hzA with hm | ⟨w', hw'U, hEq', _, h15', _, _, _, _, _⟩
          · exact ((hMid_cl p z hm).2.2.2.2.2.1 hyC).elim
          · rw [B1.hinj p hwU hw'U (hEq.symm.trans hEq')]; linarith)))
        exact hyNotO (Set.mem_iUnion.mpr ⟨p, w, ⟨hwU, Or.inl hw17⟩, hch⟩)
      · obtain ⟨_, hz'B, hz'mid⟩ := hΘ_ne p z hne
        have hr'1 : 1 < ‖euc4SndCLM z'‖ := by
          have := hz'B.2.2.1; dsimp only [s_lo] at this; nlinarith [(hδ_bd p).1, norm_nonneg (euc4SndCLM z')]
        have hr'145 : ‖euc4SndCLM z'‖ < 145 / 128 := by
          have := hz'B.2.2.2; dsimp only [s_hi, s_lo] at this; nlinarith [(hδ_bd p).1, norm_nonneg (euc4SndCLM z')]
        by_cases hle532 : |z' 1| ≤ swA0C7BackL (swFinalGroupA4IsB Sel p) - 5 / 32
        · have hz'sh : z' ∈ swA0C7BackShellDom (swFinalGroupA4IsB Sel p) (δ_back p) :=
            ⟨hz'B.1.le, hle532, by nlinarith, (hz'mid hle532).le⟩
          exact (hMid_cl p z' hz'sh).2.2.2.2.2.2.1 hyFt
        · push Not at hle532
          obtain ⟨hw'U, hEq', _, h15', _, hnr', h58'⟩ :=
            swA0C7C_psiBack_flank_eq_phiSub B1.hEval p hz'B.1.le hle532.le hz'B.2.1.le hr'1 hr'145
          have hch' : Φ_ch p _ = Φ_sub p _ := B1.hΦch_eq p _ hw'U (Or.inr (Or.inl (by linarith)))
          rw [hEq'] at hyNotO
          by_cases h18 : swA0C7BackL (swFinalGroupA4IsB Sel p) - 1 / 8 ≤ |z' 1|
          · exact hyNotO (Set.mem_iUnion.mpr ⟨p, _, ⟨hw'U, Or.inl (hnr'.symm ▸ hΘ_17 p z h18 hz17)⟩, hch'⟩)
          · exact hyNotO (Set.mem_iUnion.mpr ⟨p, _, ⟨hw'U, Or.inr ⟨h58' (not_le.mp h18), hnr'.symm ▸ hr'1⟩⟩, hch'⟩)
  · intro p s₁ t w₂ w₃ hτ hs₁ ht hlo hhi
    dsimp only [Φ_back]; simp only [hτ, ↓reduceIte]
    let L_p := swA0C7BackL (swFinalGroupA4IsB Sel p)
    let zL : Euc4 := WithLp.toLp 2 ![s₁, -L_p + t, w₂, w₃]
    let zR : Euc4 := WithLp.toLp 2 ![s₁, L_p + t, w₂, w₃]
    have hsndL : euc4SndCLM zL = WithLp.toLp 2 ![w₂, w₃] := by ext i; fin_cases i <;> rfl
    have hsndR : euc4SndCLM zR = WithLp.toLp 2 ![w₂, w₃] := by ext i; fin_cases i <;> rfl
    have hL_in : zL ∈ K_supp p := by
      refine ⟨by change |s₁| ≤ 1 / 16; linarith, by change |-L_p + t| ≤ L_p + 1 / 32; rw [abs_le]; constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2, swA0C7BackL_ge_quarter (swFinalGroupA4IsB Sel p)],
        by rw [hsndL]; dsimp only [s_lo]; nlinarith [(hδ_bd p).2],
        by rw [hsndL]; dsimp only [s_hi, s_lo]; nlinarith [(hδ_bd p).2]⟩
    have hR_in : zR ∈ K_supp p := by
      refine ⟨by change |s₁| ≤ 1 / 16; linarith, by change |L_p + t| ≤ L_p + 1 / 32; rw [abs_le]; constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2, swA0C7BackL_ge_quarter (swFinalGroupA4IsB Sel p)],
        by rw [hsndR]; dsimp only [s_lo]; nlinarith [(hδ_bd p).2],
        by rw [hsndR]; dsimp only [s_hi, s_lo]; nlinarith [(hδ_bd p).2]⟩
    have hOv := (hReg p).2.2.2 s₁ t w₂ w₃ (by linarith) (by linarith) (by linarith) (by linarith)
    have hSw := hΘ_swap p s₁ t w₂ w₃ hs₁ ht (by rw [hsndL]; exact hlo) (by rw [hsndL]; exact hhi)
    constructor
    · rw [← hOv.1, hΦ_on p zL hL_in, hSw.1, hOv.2]
    · rw [← hOv.2, hΦ_on p zR hR_in, hSw.2, hOv.1]

end GroupA0C7C

#print axioms Poincare4DModern.Core.swA0C7C_backSwap_diffeo_family

end Poincare4DModern.Core
