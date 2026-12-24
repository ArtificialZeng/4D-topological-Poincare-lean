/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5B_BPartnerWallSpecCombine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushB2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0B5F0: Single-Branch Collar-Shrink & Strip-Point Helpers -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section CollarClearHelper

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- Explicit torus-chart point on a dock strip (defined up to `|s₁| ≤ 3/16` for closed strip-boundary bounds). -/
def swA0B5F1StripPt (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G) (t_p lam c_tot : S2BPuncIdx Sel → ℝ)
    (q : S2BPuncIdx Sel) (s₁ s₂ r : ℝ) (u : Euc 2) : M :=
  (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2
    (if swFinalGroupA4IsB Sel q then
      torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
        (rotAngle2D (lam q * s₁) (rotAngle2D (t_p q) torusBaseE0)) ((1 + c_tot q * (r - 1)) • tgReflX2D false u)
    else
      torusThickMap (rotAngle2D (lam q * s₁) (rotAngle2D (t_p q) torusBaseE0))
        (rotAngle2D s₂ torusAntiE0) ((1 + c_tot q * (r - 1)) • u))

lemma swA0B5F_snd_ge_z2 (w : Euc4) : w 2 ≤ ‖euc4SndCLM w‖ := by
  have hsq := s1bp_snd_norm_sq w; nlinarith [norm_nonneg (euc4SndCLM w), sq_nonneg (w 3)]

/-- Single-branch collar-fiber shrink clearing an arbitrary closed `Z_x` across `G.r_col x.1 ≤ ‖p_h.1‖`. -/
theorem swA0B5F_singleBranch_collar_clear
    {Sel : Extra05EPunctureSelection G} (x : SwFinalGroupFPosIdx Sel)
    {Z_x : Set M} (hZx_cl : IsClosed Z_x)
    (hZx_bdy : Disjoint Z_x (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x.1).map))
    (Dx : SmoothCap4D (extra05E_sub25_parBdry x.1))
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ y, Fin (swFinalGroupF_g Sel y) → Euc 2} {δ ε_p : ∀ y, Fin (swFinalGroupF_g Sel y) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p) (hR_rcol : R_src x < G.r_col x.1)
    (hD_inj : Set.InjOn Dx.disc.extMap (handleToEuc4 '' {p : StandardHandle | ∀ j, δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hD_col_fib : ∀ p_h : StandardHandle, G.r_col x.1 ≤ ‖p_h.1.1‖ → ∃ v' : ClosedD2, Dx.disc.framing p_h = (G.C x.1).disc.framing (p_h.1, v'))
    (hCore_Zx : ∀ u' : ClosedD2, (∀ j, δ x j ≤ ‖u'.1 - u x j‖) → Dx.disc.core u' ∉ Z_x)
    (hKeep_Zx : ∀ (j : Fin (swFinalGroupF_g Sel x)) (p_h : StandardHandle),
      p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) → (∀ l, δ x l ≤ ‖p_h.1.1 - u x l‖) → Dx.disc.framing p_h ∉ Z_x) :
    ∃ D' : SmoothCap4D (extra05E_sub25_parBdry x.1),
      (∀ u' : ClosedD2, D'.disc.core u' = Dx.disc.core u') ∧
      (∀ p_h : StandardHandle, (∃ j, p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)) →
        D'.disc.framing p_h = Dx.disc.framing p_h) ∧
      (∀ (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        D'.disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
          Dx.disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      Set.InjOn D'.disc.extMap (handleToEuc4 '' {p : StandardHandle | ∀ j, δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}) ∧
      (∀ p_h : StandardHandle, G.r_col x.1 ≤ ‖p_h.1.1‖ → ∃ v' : ClosedD2, D'.disc.framing p_h = (G.C x.1).disc.framing (p_h.1, v')) ∧
      (∀ p_h : StandardHandle, G.r_col x.1 ≤ ‖p_h.1.1‖ → ∃ v₁ : ClosedD2, D'.disc.framing p_h = Dx.disc.framing (p_h.1, v₁)) ∧
      (∀ p_h : StandardHandle, G.r_col x.1 ≤ ‖p_h.1.1‖ → D'.disc.framing p_h ∉ Z_x) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hr1Ex : ∃ r₁ : ℝ, G.r_col x.1 ≤ r₁ ∧ r₁ < 1 ∧ ∀ p_h : StandardHandle, r₁ ≤ ‖p_h.1.1‖ → Dx.disc.framing p_h ∉ Z_x := by
    let S_bad : Set StandardHandle := Dx.disc.framing ⁻¹' Z_x
    have hS_cl : IsClosed S_bad := hZx_cl.preimage Dx.disc.framing.continuous
    by_cases hne : S_bad.Nonempty
    · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hS_cl.isCompact.exists_isMinOn hne
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst).norm).continuousOn
      have hlt1 : ‖p₀.1.1‖ < 1 := by
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp p₀.1.2) with h | h
        · exact h
        · exfalso; have hp_att : p₀ ∈ attachingRegion := mem_sphere_zero_iff_norm.mpr h
          exact Set.disjoint_left.mp hZx_bdy hp₀_mem ⟨⟨p₀, hp_att⟩, (Dx.disc.agrees_boundary ⟨p₀, hp_att⟩).symm⟩
      refine ⟨max (G.r_col x.1) ((1 + ‖p₀.1.1‖) / 2), le_max_left _ _, max_lt (G.hr_col x.1).2 (by linarith), fun p_h hge hZ => ?_⟩
      have hle : 1 - ‖p₀.1.1‖ ≤ 1 - ‖p_h.1.1‖ := hp₀_min hZ
      linarith [(le_max_right _ _).trans hge]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨G.r_col x.1, le_rfl, (G.hr_col x.1).2, fun p_h _ hZ => by have : p_h ∈ S_bad := hZ; rw [hne] at this; exact this⟩
  obtain ⟨r₁, _, hr1_lt1, hr1_clear⟩ := hr1Ex
  let E_punc : Set (Euc 2) := {u' : Euc 2 | ∀ j, δ x j ≤ ‖u' - u x j‖}
  have hE_cl : IsClosed E_punc := by
    rw [show E_punc = ⋂ j, {u' : Euc 2 | δ x j ≤ ‖u' - u x j‖} by ext; simp [E_punc]]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  obtain ⟨D', σ, _, hσ_bd, _, hD'_ext, hD'_core, hD'_fr, _, hD'_cl⟩ :=
    swP1LinkB02_selective_exterior_same_native_collar_gen Dx hZx_cl hE_cl
      (isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall) hr1_lt1
      (fun u' hu _ => hCore_Zx u' hu)
      (fun p_h hpP hpE _ => by rcases Set.mem_iUnion.mp hpP with ⟨j, hj⟩; exact hKeep_Zx j p_h hj hpE)
      (fun p_h hlo _ => hr1_clear p_h hlo)
  have hScale_pt (p_h : StandardHandle) : ∃ v' : ClosedD2, v'.1 = σ p_h.1.1 • p_h.2.1 ∧ D'.disc.framing p_h = Dx.disc.framing (p_h.1, v') := by
    have hv_le : ‖σ p_h.1.1 • p_h.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (hσ_bd p_h.1.1).1.le]
      exact (mul_le_of_le_one_right (hσ_bd p_h.1.1).1.le (mem_closedBall_zero_iff.mp p_h.2.2)).trans (hσ_bd p_h.1.1).2
    refine ⟨⟨σ p_h.1.1 • p_h.2.1, mem_closedBall_zero_iff.mpr hv_le⟩, rfl, ?_⟩
    rw [← D'.disc.extMap_eq, hD'_ext, ← Dx.disc.extMap_eq]; congr 1
    unfold swP1LinkB02Scale4 handleToEuc4
    have hf : euc4FstCLM (euc2ProdToEuc4 (p_h.1.1, p_h.2.1)) = p_h.1.1 := by ext k; fin_cases k <;> rfl
    have hs : euc4SndCLM (euc2ProdToEuc4 (p_h.1.1, p_h.2.1)) = p_h.2.1 := by ext k; fin_cases k <;> rfl
    rw [hf, hs]
  refine ⟨D', hD'_core, fun p_h hp => hD'_fr p_h (Or.inl (Set.mem_iUnion.mpr hp)), ?_, ?_, ?_,
    fun p_h _ => let ⟨v₁, _, hf₁⟩ := hScale_pt p_h; ⟨v₁, hf₁⟩, ?_⟩
  · intro j q
    have hu_in : u x j + δ x j • q.1.1.1 ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]; have htri := norm_add_le (u x j) (δ x j • q.1.1.1)
      rw [norm_smul, Real.norm_of_nonneg (hCollar.hδ0 x j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one] at htri
      nlinarith [hCollar.hu_col_in x j, hCollar.hRsrc1 x, hCollar.hδ0 x j, hCollar.hε0 x j]
    let pH : StandardHandle := (⟨u x j + δ x j • q.1.1.1, hu_in⟩, q.1.2)
    change D'.disc.extMap (handleToEuc4 pH) = Dx.disc.extMap (handleToEuc4 pH)
    rw [D'.disc.extMap_eq, Dx.disc.extMap_eq]
    refine hD'_fr pH (Or.inl (Set.mem_iUnion.mpr ⟨j, Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm]; change ‖u x j + δ x j • q.1.1.1 - u x j‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hCollar.hδ0 x j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
      nlinarith [hCollar.hδ0 x j, hCollar.hε0 x j])⟩))
  · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    obtain ⟨v₁, hv₁, hf₁⟩ := hScale_pt p₁; obtain ⟨v₂, hv₂, hf₂⟩ := hScale_pt p₂
    rw [D'.disc.extMap_eq, D'.disc.extMap_eq, hf₁, hf₂, ← Dx.disc.extMap_eq, ← Dx.disc.extMap_eq] at hEq
    have hH := hD_inj ⟨(p₁.1, v₁), hp₁, rfl⟩ ⟨(p₂.1, v₂), hp₂, rfl⟩ hEq
    have hp1_eq : p₁.1 = p₂.1 := Subtype.ext (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4FstCLM hH)
    have hv_eq : σ p₁.1.1 • p₁.2.1 = σ p₂.1.1 • p₂.2.1 := by simpa [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, hv₁, hv₂] using congrArg euc4SndCLM hH
    rw [hp1_eq] at hv_eq; simp [handleToEuc4, hp1_eq, Subtype.ext (smul_right_injective (Euc 2) (hσ_bd p₂.1.1).1.ne' hv_eq)]
  · intro p_h hrc; obtain ⟨v₁, _, hf₁⟩ := hScale_pt p_h; obtain ⟨v₂, hf₂⟩ := hD_col_fib (p_h.1, v₁) hrc; exact ⟨v₂, hf₁.trans hf₂⟩
  · intro p_h hrc
    by_cases hlt1 : ‖p_h.1.1‖ < 1
    · rw [← D'.disc.extMap_eq]; refine hD'_cl p_h.1.1 (fun j => ?_) hlt1 p_h.2
      have htri := norm_add_le (p_h.1.1 - u x j) (u x j); rw [sub_add_cancel] at htri
      nlinarith [hCollar.hu_col_in x j, hR_rcol, hCollar.hδ0 x j, hCollar.hε0 x j]
    · have := le_antisymm (mem_closedBall_zero_iff.mp p_h.1.2) (not_lt.mp hlt1)
      rw [hD'_fr p_h (Or.inr (by linarith [hr1_lt1]))]; exact hr1_clear p_h (by linarith [hr1_lt1])

end CollarClearHelper

#print axioms Poincare4DModern.Core.swA0B5F_singleBranch_collar_clear

end Poincare4DModern.Core
