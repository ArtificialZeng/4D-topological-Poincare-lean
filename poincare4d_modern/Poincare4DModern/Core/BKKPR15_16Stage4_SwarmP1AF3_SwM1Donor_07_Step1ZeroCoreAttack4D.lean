/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_ChainDAGToHP1Av34D

/-!
# Step 1 Attack (`CLAUDE-CMD-42`): Refutation of Frozen `SwFinal_99B.SwFinal99BStep1InstAPack` When Any Crossing Partner Is a Zero-Branch

Proves that `SwFinal99BStep1InstAPack` (specifically `hDock_A4` L207–208 requiring
`Disjoint (Φ_sub p '' Usub) (... ∪ swFinalZeroCores G Sel ∪ Z_out_env)` together with L211–218
`hformA / hformB`) is unsatisfiable (`False`) whenever `∃ p : S2BPuncIdx Sel, Sel.P (Sel.partner p.1 p.2).1 = ∅`.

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

section Step1ZeroCoreAttack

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
  {Sel : Extra05EPunctureSelection G}

/-- Refutation of frozen `SwFinal99BStep1InstAPack` whenever any crossing `p : S2BPuncIdx Sel` has a
zero-puncture partner branch `Sel.P (Sel.partner p.1 p.2).1 = ∅`. -/
theorem swM1Donor07_refute_step1InstAPack_of_zeroPartner
    {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : SwFinal99BThinCap R false} {CB_ext : SwFinal99BThinCap R true}
    {Z_out_env : Set M}
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    {t_p lam c_tot scale dv_fac : S2BPuncIdx Sel → ℝ}
    {σ_n : S2BPuncIdx Sel → Bool}
    {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    {A_bend : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (p : S2BPuncIdx Sel)
    (hZeroPartner : Sel.P (Sel.partner p.1 p.2).1 = ∅) :
    ¬ SwFinal99BStep1InstAPack R CA_ext CB_ext Z_out_env C R_src u δ ε_p
        t_p lam c_tot scale dv_fac σ_n Φ_sub A_bend := by
  intro hPack
  let y := (Sel.partner p.1 p.2).1
  let u_p : BoundaryS1 := ⟨rotAngle2D (t_p p) torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
  let q_att : attachingRegion :=
    ⟨(⟨u_p.1, Metric.sphere_subset_closedBall u_p.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩), u_p.2⟩
  let s₂₀ : ℝ := if swFinalGroupA4IsB Sel p then 57 / 200 else 0
  let z₀ : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), s₂₀], (1 : ℝ) • torusBaseE0)
  have hz₀_mem : z₀ ∈ swFinalGroupA4Usub := by
    refine ⟨?_, ?_, ?_⟩
    · change |(0 : ℝ)| < 3 / 16; norm_num
    · change |s₂₀| < 11 / 16
      dsimp only [s₂₀]; cases swFinalGroupA4IsB Sel p <;> norm_num
    · have hsnd : euc4SndCLM z₀ = (1 : ℝ) • torusBaseE0 := by ext i; fin_cases i <;> rfl
      rw [hsnd, one_smul, norm_torusBaseE0]; norm_num
  have hDisj := hPack.hDock_A4.2.2.2.2.2.2.2.2.1 p
  have hForm := hPack.hDock_A4.2.2.2.2.2.2.2.2.2.2.2 p 0 s₂₀ 1 torusBaseE0 (by norm_num) norm_torusBaseE0
  have hBdry := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) y q_att
  have hΦ_eq_bdry : Φ_sub p z₀ = (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map q_att := by
    cases hB : swFinalGroupA4IsB Sel p
    · have hs₂ : s₂₀ = 0 := by simp [s₂₀, hB]
      have hA := hForm.1 hB
      have hEqB := hBdry.1 hB
      rw [hEqB]
      change Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![0, s₂₀], (1 : ℝ) • torusBaseE0)) = _
      rw [hA, hs₂]
      unfold torusBasisAMap
      simp only [mul_zero, sub_self, one_smul, add_zero, rotAngle2D_zero, q_att, u_p, PiLp.zero_apply]
      rfl
    · have hs₂ : s₂₀ = 57 / 200 := by simp [s₂₀, hB]
      have hBt := hForm.2 hB
      have hEqB := hBdry.2 hB
      rw [hEqB]
      change Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![0, s₂₀], (1 : ℝ) • torusBaseE0)) = _
      rw [hBt, hs₂]
      unfold torusBasisBMap
      have hth : swV3BGlue06ThetaAng (57 / 200) = 0 := by norm_num [swV3BGlue06ThetaAng]
      have hrefl : tgReflX2D false torusBaseE0 = torusAntiE0 := by
        ext i; fin_cases i <;> simp [tgReflX2D, torusBaseE0, torusAntiE0]
      simp only [hth, mul_zero, sub_self, one_smul, add_zero, rotAngle2D_zero, hrefl, q_att, u_p, PiLp.zero_apply]
      rfl
  have hMemZero : Φ_sub p z₀ ∈ swFinalZeroCores G Sel := by
    rw [hΦ_eq_bdry, ← (G.C y).disc.agrees_boundary q_att]
    exact Set.mem_iUnion.mpr ⟨⟨y, hZeroPartner⟩, ⟨q_att.1.1, rfl⟩⟩
  exact Set.disjoint_left.mp hDisj ⟨z₀, hz₀_mem, rfl⟩ (Or.inl (Or.inr hMemZero))

/-- Existential Step 1 refutation: whenever `∃ p : S2BPuncIdx Sel, Sel.P (Sel.partner p.1 p.2).1 = ∅`,
no tuple `(C, R_src, u, δ, ε_p, t_p, lam, c_tot, scale, dv_fac, σ_n, Φ_sub, A_bend)` can satisfy
`SwFinal99BStep1InstAPack` (the conclusion of frozen `SwFinal_99B.hStep1`). -/
theorem swM1Donor07_refute_step1_exists_of_zeroPartner
    {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : SwFinal99BThinCap R false} {CB_ext : SwFinal99BThinCap R true}
    {Z_out_env : Set M}
    (hExZero : ∃ p : S2BPuncIdx Sel, Sel.P (Sel.partner p.1 p.2).1 = ∅) :
    ¬ ∃ (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
        (R_src : SwFinalGroupFPosIdx Sel → ℝ)
        (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
        (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
        (t_p lam c_tot scale dv_fac : S2BPuncIdx Sel → ℝ)
        (σ_n : S2BPuncIdx Sel → Bool)
        (Φ_sub : S2BPuncIdx Sel → Euc4 → M)
        (A_bend : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M),
      SwFinal99BStep1InstAPack R CA_ext CB_ext Z_out_env C R_src u δ ε_p
        t_p lam c_tot scale dv_fac σ_n Φ_sub A_bend := by
  rcases hExZero with ⟨p, hp⟩
  rintro ⟨C, R_src, u, δ, ε_p, t_p, lam, c_tot, scale, dv_fac, σ_n, Φ_sub, A_bend, hPack⟩
  exact swM1Donor07_refute_step1InstAPack_of_zeroPartner p hp hPack

end Step1ZeroCoreAttack

#print axioms Poincare4DModern.Core.swM1Donor07_refute_step1InstAPack_of_zeroPartner
#print axioms Poincare4DModern.Core.swM1Donor07_refute_step1_exists_of_zeroPartner

end Poincare4DModern.Core
