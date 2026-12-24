import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01A2_BaseTurn3D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Exterior Annulus — Module 01A: 4D Lifted Framing-Turn + Base-Strip Model
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01A_BaseTurnModel4D`)

Lifts `childBAnn_model_framingBridge3D` via `childBAnn_baseLift4D_regular` onto `cdx25B_annulus`,
preserving exact linear collar tails at `‖u‖ ∈ [1, 1 + 1/128]` and `‖u‖ ∈ [3/2 - η_end, 3/2]`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section FramingBridgeModel4D

/-- **4D Lifted Euclidean Framing-Turn + Base-Strip Model (`childBAnn_model_framingBridge4D`)**:
Lifts `childBAnn_model_framingBridge3D` via `childBAnn_baseLift4D_regular` onto `cdx25B_annulus`,
preserving both exact linear collar tails at `‖u‖ ∈ [1, 1 + 1/128]` and `‖u‖ ∈ [3/2 - η_end, 3/2]`. -/
theorem childBAnn_model_framingBridge4D
    (Ψ : SmoothEucDiffeo 2) (y : ℝ) {d ρ_punc R_base R_top ε_band : ℝ}
    (hd : 0 < d) (hρ : 0 < ρ_punc) (hε : 0 < ε_band)
    (hRlo : 1 < R_base - ε_band) (hRhi : R_base + 2 * ε_band < R_top)
    (flipW : Bool) :
    let x_hit := Ψ.toEquiv (WithLp.toLp 2 ![(1 / 4 : ℝ), y])
    ∃ (Ψ_adj : SmoothEucDiffeo 2) (δ_w c_in c_end η_end : ℝ) (U_4 : Set Euc4) (Φ : Euc4 → Euc4),
      0 < δ_w ∧ δ_w ≤ min (d / 4) (ε_band / 4) ∧ 0 < c_in ∧ 0 < c_end ∧
      0 < η_end ∧ η_end < 1 / 16 ∧
      Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ), y]) =
        Ψ.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ), y]) ∧
      Ψ_adj.toEquiv (WithLp.toLp 2 ![(1 / 4 : ℝ), y]) = x_hit ∧
      0 < LinearMap.det ((fderiv ℝ Ψ_adj.toEquiv (WithLp.toLp 2 ![(1 / 4 : ℝ), y])).comp
        (tgReflY2D flipW)).toLinearMap ∧
      IsOpen U_4 ∧ cdx25B_annulus ⊆ U_4 ∧
      ContDiffOn ℝ ∞ Φ U_4 ∧
      (∀ z ∈ U_4, Function.Bijective (fderiv ℝ Φ z)) ∧
      Set.InjOn Φ cdx25B_annulus ∧
      (∀ s : ℝ, 1 ≤ s → s ≤ 1 + 1 / 128 → ∀ q : attachingRegion,
        Φ (euc2ProdToEuc4 (s • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 (x_hit + ρ_punc • tgReflY2D flipW q.1.2.1,
            (R_top - c_in * (s - 1)) • q.1.1.1)) ∧
      (∀ s : ℝ, 3 / 2 - η_end ≤ s → s ≤ 3 / 2 → ∀ q : attachingRegion,
        Φ (euc2ProdToEuc4 (s • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 (Ψ_adj.toEquiv (WithLp.toLp 2
              ![-(1 / 4 : ℝ) - c_end * (s - 3 / 2), y + δ_w * q.1.2.1 1]),
            (R_base - δ_w * q.1.2.1 0) • q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus, ‖(euc4ToEuc2Prod z).1‖ ≤ 9 / 8 →
        (euc4ToEuc2Prod (Φ z)).1 ∈ Metric.closedBall x_hit ρ_punc ∧
        R_base + 2 * δ_w < ‖(euc4ToEuc2Prod (Φ z)).2‖ ∧ ‖(euc4ToEuc2Prod (Φ z)).2‖ ≤ R_top) ∧
      (∀ z ∈ cdx25B_annulus, 9 / 8 ≤ ‖(euc4ToEuc2Prod z).1‖ →
        (euc4ToEuc2Prod (Φ z)).1 ∈ Ψ.toEquiv '' {v : Euc 2 | |v 0| ≤ 1 / 4 + d ∧ |v 1 - y| ≤ d} ∧
        R_base - ε_band ≤ ‖(euc4ToEuc2Prod (Φ z)).2‖ ∧
        ‖(euc4ToEuc2Prod (Φ z)).2‖ ≤ R_base + ε_band ∧
        (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → -(1 / 4 : ℝ) <
          (Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Φ z)).1) 0)) := by
  intro x_hit
  obtain ⟨Ψ_adj, δ_w, c_in, c_end, η_end, U_3, G, hδw0, hδw_le, hcin0, hcend0, hηend0, hηend_lt,
    hΨa, hΨb, hdet, hU3_open, hU3_sub, hG_cd, hG_bij, hG_inj, hG_pos, hCol1, hCol32, hC1, hC2⟩ :=
    childBAnn_model_framingBridge3D Ψ y hd hρ hε hRlo hRhi flipW
  obtain ⟨hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj⟩ :=
    childBAnn_baseLift4D_regular (a := 1) (b := 3 / 2) zero_lt_one (by norm_num)
      hU3_open hU3_sub hG_cd hG_bij hG_inj hG_pos
  let toP3 : Euc4 → Euc 3 := fun z =>
    WithLp.toLp 2 ![‖(euc4ToEuc2Prod z).1‖, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1]
  let Φ : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let g := G (toP3 z)
    euc2ProdToEuc4 (WithLp.toLp 2 ![g 0, g 1], ((g 2) / ‖u‖) • u)
  let U_4 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ toP3 ⁻¹' U_3
  have hP3_mem : ∀ z ∈ cdx25B_annulus, 1 ≤ (toP3 z) 0 ∧ (toP3 z) 0 ≤ 3 / 2 ∧
      ((toP3 z) 1) ^ 2 + ((toP3 z) 2) ^ 2 ≤ 1 := fun z hz => by
    refine ⟨hz.1, hz.2.1, ?_⟩
    have hsq := EuclideanSpace.norm_sq_eq (euc4ToEuc2Prod z).2
    rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    change ((euc4ToEuc2Prod z).2 0) ^ 2 + ((euc4ToEuc2Prod z).2 1) ^ 2 ≤ 1
    nlinarith [hz.2.2, norm_nonneg (euc4ToEuc2Prod z).2]
  have hΦ_norm : ∀ z ∈ cdx25B_annulus, ‖(euc4ToEuc2Prod (Φ z)).2‖ = (G (toP3 z)) 2 := fun z hz => by
    have hzU := hU4_sub hz
    have hgpos := hG_pos (toP3 z) hzU.2
    have hupos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    dsimp only [Φ]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (div_nonneg hgpos.le hupos.le),
      div_mul_cancel₀ _ hupos.ne']
  have hEval : ∀ s : ℝ, 0 < s → ∀ q : attachingRegion,
      Φ (euc2ProdToEuc4 (s • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![(G (WithLp.toLp 2 ![s, q.1.2.1 0, q.1.2.1 1])) 0,
            (G (WithLp.toLp 2 ![s, q.1.2.1 0, q.1.2.1 1])) 1],
          (G (WithLp.toLp 2 ![s, q.1.2.1 0, q.1.2.1 1])) 2 • q.1.1.1) := fun s hs q => by
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hus : ‖s • q.1.1.1‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, hu1, mul_one]
    have hP : toP3 (euc2ProdToEuc4 (s • q.1.1.1, q.1.2.1)) =
        WithLp.toLp 2 ![s, q.1.2.1 0, q.1.2.1 1] := by
      ext i; fin_cases i <;> simp [toP3, euc4ToEuc2Prod_euc2ProdToEuc4, hus]
    dsimp only [Φ]; rw [hP]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hus, smul_smul, div_mul_cancel₀ _ hs.ne']
  refine ⟨Ψ_adj, δ_w, c_in, c_end, η_end, U_4, Φ, hδw0, hδw_le, hcin0, hcend0, hηend0, hηend_lt,
    hΨa, hΨb, hdet, hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj, ?_, ?_, ?_, ?_⟩
  · intro s hs1 hs2 q
    rw [hEval s (by linarith) q, hCol1 s hs1 hs2 q.1.2]
    congr 1; apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  · intro s hs1 hs2 q
    rw [hEval s (by linarith) q, hCol32 s hs1 hs2 q.1.2]
    congr 1; apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  · intro z hz hle
    have hmem := hP3_mem z hz
    have hc := hC1 (toP3 z) hmem.1 hle hmem.2.2
    rw [hΦ_norm z hz]
    exact ⟨by dsimp only [Φ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hc.1, hc.2⟩
  · intro z hz hge
    have hmem := hP3_mem z hz
    have hc := hC2 (toP3 z) hge hmem.2.1 hmem.2.2
    rw [hΦ_norm z hz]
    exact ⟨by simpa [Φ, euc4ToEuc2Prod_euc2ProdToEuc4] using hc.1, hc.2.1, hc.2.2.1,
      fun hlt => by simpa [Φ, euc4ToEuc2Prod_euc2ProdToEuc4] using hc.2.2.2 hlt⟩

end FramingBridgeModel4D

#print axioms childBAnn_model_framingBridge4D

end Poincare4DModern.Core
