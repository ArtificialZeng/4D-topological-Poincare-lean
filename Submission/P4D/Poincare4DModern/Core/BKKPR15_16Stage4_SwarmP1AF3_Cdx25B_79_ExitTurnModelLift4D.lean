import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_78_CommonNativeSeamChart4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01B_ExitTurnModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Export the compiled 3D-to-4D exit-turn lift independently of
the selected chart. A later seam-constrained chart can use exactly
this model without redoing the lift. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
theorem cdx25B_exit_turn_model4D :
    ∀ (Ψ_adj : SmoothEucDiffeo 2) (y : ℝ) {d_exit R_base R_out δ_w ρ_max : ℝ},
      0 < d_exit → 0 < δ_w → 1 < R_out → R_out+2*δ_w < R_base → 0 < ρ_max →
      0 < LinearMap.det ((fderiv ℝ Ψ_adj.toEquiv (WithLp.toLp 2 ![(1/4:ℝ),y])).comp
        (tgReflY2D true)).toLinearMap →
      ∃ (p_turn : Euc 2) (δ_out : ℝ) (U : Set Euc4) (Ξ : Euc4 → Euc4),
        |p_turn 0+1/4| ≤ d_exit/2 ∧ p_turn 1 = y ∧
        0 < δ_out ∧ δ_out ≤ min δ_w ρ_max ∧
        IsOpen U ∧ cdx25B_annulus ⊆ U ∧ ContDiffOn ℝ ∞ Ξ U ∧
        (∀ p ∈ U, Function.Bijective (fderiv ℝ Ξ p)) ∧ InjOn Ξ cdx25B_annulus ∧
        (∀ q : attachingRegion, Ξ (handleToEuc4 q.1) =
          euc2ProdToEuc4 (Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1/4:ℝ),y+δ_w*q.1.2.1 1]),
            (R_base-δ_w*q.1.2.1 0) • q.1.1.1)) ∧
        (∀ q : attachingRegion, Ξ (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
          euc2ProdToEuc4 (Ψ_adj.toEquiv p_turn+δ_out • tgReflY2D true q.1.2.1,R_out • q.1.1.1)) ∧
        (∀ p ∈ cdx25B_annulus,
          -(1/4:ℝ)-d_exit ≤ (Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Ξ p)).1) 0 ∧
          (Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Ξ p)).1) 0 ≤ -(1/4:ℝ) ∧
          |(Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Ξ p)).1) 1-y| ≤ δ_w ∧
          R_out ≤ ‖(euc4ToEuc2Prod (Ξ p)).2‖ ∧ ‖(euc4ToEuc2Prod (Ξ p)).2‖ ≤ R_base+δ_w ∧
          (‖(euc4ToEuc2Prod p).1‖ < 3/2 → R_out < ‖(euc4ToEuc2Prod (Ξ p)).2‖)) := by
  intro Ψ_adj y d_exit R_base R_out δ_w ρ_max hd hδ hRo hGap hρ hdet
  obtain ⟨p_turn,δ_out,c_out,U3,G,hpt,hpty,hδout,hδout_le,hc,hU3,hsub3,hcd3,hbij3,hinj3,hpos3,hb1,hb2,hRange⟩ :=
    childBAnn_model_exitTurn3D Ψ_adj y hd hδ hRo hGap hρ true hdet
  let π (p : Euc4) : Euc 3 := WithLp.toLp 2
    ![‖(euc4ToEuc2Prod p).1‖,(euc4ToEuc2Prod p).2 0,(euc4ToEuc2Prod p).2 1]
  let Ξ (p : Euc4) : Euc4 :=
    euc2ProdToEuc4 (WithLp.toLp 2 ![(G (π p)) 0,(G (π p)) 1],
      ((G (π p)) 2 / ‖(euc4ToEuc2Prod p).1‖) • (euc4ToEuc2Prod p).1)
  let U := {p : Euc4 | (euc4ToEuc2Prod p).1 ≠ 0} ∩ π ⁻¹' U3
  obtain ⟨hU,hSub,hcd,hbij,hinj⟩ :=
    childBAnn_baseLift4D_regular zero_lt_one (by norm_num : (1:ℝ) ≤ 3/2)
      hU3 hsub3 hcd3 hbij3 hinj3 hpos3
  have hEval (s : ℝ) (hs : 0 < s) (q : attachingRegion) :
      Ξ (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
        let v := G (WithLp.toLp 2 ![s,q.1.2.1 0,q.1.2.1 1])
        euc2ProdToEuc4 (WithLp.toLp 2 ![v 0,v 1],v 2 • q.1.1.1) := by
    have hns : ‖s • q.1.1.1‖ = s := by
      rw [norm_smul,Real.norm_of_nonneg hs.le,mem_sphere_zero_iff_norm.mp q.2,mul_one]
    have hp : π (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
        WithLp.toLp 2 ![s,q.1.2.1 0,q.1.2.1 1] := by
      ext i; fin_cases i <;> simp [π,euc4ToEuc2Prod_euc2ProdToEuc4,hns]
    dsimp only [Ξ]
    rw [hp,euc4ToEuc2Prod_euc2ProdToEuc4,hns,smul_smul,div_mul_cancel₀ _ hs.ne']
  refine ⟨p_turn,δ_out,U,Ξ,hpt,hpty,hδout,hδout_le,hU,hSub,hcd,hbij,hinj,?_,?_,?_⟩
  · intro q
    have hh := hEval 1 zero_lt_one q
    simp only [one_smul] at hh
    change Ξ (euc2ProdToEuc4 (q.1.1.1,q.1.2.1)) = _
    rw [hh,hb1 q.1.2]
    congr 1
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  · intro q
    rw [hEval (3/2) (by norm_num) q,hb2 q.1.2]
    congr 1
  · intro p hp
    have hπ : (π p) 1 ^ 2 + (π p) 2 ^ 2 ≤ 1 := by
      have hs := EuclideanSpace.norm_sq_eq (euc4ToEuc2Prod p).2
      rw [Fin.sum_univ_two] at hs
      simp only [Real.norm_eq_abs,sq_abs] at hs
      change (euc4ToEuc2Prod p).2 0 ^ 2+(euc4ToEuc2Prod p).2 1 ^ 2 ≤ 1
      nlinarith only [hs,hp.2.2,norm_nonneg (euc4ToEuc2Prod p).2]
    have hc := hRange (π p) hp.1 hp.2.1 hπ
    have hp0 : 0 < ‖(euc4ToEuc2Prod p).1‖ := by linarith [hp.1]
    have hn : ‖(euc4ToEuc2Prod (Ξ p)).2‖ = (G (π p)) 2 := by
      have hpU : p ∈ U := hSub hp
      dsimp only [Ξ]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg
        (div_nonneg (hpos3 _ hpU.2).le hp0.le),div_mul_cancel₀ _ hp0.ne']
    rw [hn]
    simpa [Ξ,π,euc4ToEuc2Prod_euc2ProdToEuc4] using hc

#print axioms cdx25B_exit_turn_model4D
end Poincare4DModern.Core
