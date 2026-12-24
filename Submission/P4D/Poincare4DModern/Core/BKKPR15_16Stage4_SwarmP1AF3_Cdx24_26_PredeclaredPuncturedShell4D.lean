import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_25_PuncturedAngularMargin4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

lemma cdx24HalfDefect_smul {a : ℝ} (ha : 0 ≤ a) (u : Euc 2) :
    cdx24HalfDefect (a • u) = a * cdx24HalfDefect u := by
  unfold cdx24HalfDefect
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha]
  rw [show -(a * u 0) = a * (-u 0) by ring]
  by_cases h : 0 ≤ u 0
  · rw [max_eq_left (neg_nonpos.mpr h), max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha (neg_nonpos.mpr h))]
    ring
  · have h' : 0 ≤ -u 0 := by linarith
    rw [max_eq_right h', max_eq_right (mul_nonneg ha h')]
    ring

lemma cdx24QuarterDefect_prod (u v : Euc 2) :
    cdx24QuarterDefect (euc2ProdToEuc4 (u, v)) = cdx24HalfDefect u + cdx24HalfDefect v := by
  simp [cdx24QuarterDefect, cdx24HalfDefect, euc2ProdToEuc4]
  ring

/-- Separate the exact angular transport from the positive radii in the model map. -/
lemma cdx24_parTorusMap_angular_formula (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {θ φ v : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    let vf := swarmParFlipV1 sgn v
    let vn := normalStripMap α ρ vf
    swarmParTorusMap sgn α ρ (torusThickMap θ φ v) =
      euc2ProdToEuc4
        ((1 + (vn 0 + vn 1) / 64) • cdx24AngularTransport (thetaPinchScale ρ vf, θ),
         (1 + (vn 0 - vn 1) / 64) • cdx24AngularTransport (phiPinchScale ρ vf, φ)) := by
  intro vf vn
  have hvn : ‖vn‖ ≤ 1 := normalStripMap_maps_closedD2 hα hρ0 hρ (by rw [norm_swarmParFlipV1]; exact hv)
  have hvn0 : |vn 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 0).trans hvn
  have hvn1 : |vn 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 1).trans hvn
  have hp1 : 0 < 1 + (vn 0 + vn 1) / 64 := by linarith [(abs_le.mp hvn0).1, (abs_le.mp hvn1).1]
  have hp2 : 0 < 1 + (vn 0 - vn 1) / 64 := by linarith [(abs_le.mp hvn0).1, (abs_le.mp hvn1).2]
  let θ' := swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ)
  let φ' := swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv φ)
  have hθ' : ‖θ'‖ = 1 := by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ]
  have hφ' : ‖φ'‖ = 1 := by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hφ]
  change swarmParTorusMap sgn α ρ (torusThickMap θ φ v) =
      euc2ProdToEuc4
        ((1 + (vn 0 + vn 1) / 64) • swarmAngleShift2D (-θ'),
         (1 + (vn 0 - vn 1) / 64) • swarmAngleShift2D (-φ'))
  unfold swarmParTorusMap
  rw [swarmParStrip4D_on_thick sgn α ρ hθ hφ hv,
    a4CliffordTwist_torusThickMap hθ' hφ' (by linarith) (by linarith)]
  unfold swarmPsiShift
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [swarmAngleShift2D_smul_pos hp1, swarmAngleShift2D_smul_pos hp2]

/-- All permitted *punctured* model parallel tori have one universal positive
quarter margin, independent of alpha, rho, sign and point. Unlike the full torus,
the compactification does not touch the Whitney quarter. -/
theorem cdx24_uniform_punctured_par_margin :
    ∃ d : ℝ, 0 < d ∧ ∀ (sgn : Bool) {α ρ : ℝ},
      0 < α → α ≤ 1 / 200 → 0 < ρ → ρ ≤ α / 8 →
      ∀ z ∈ modelPuncturedTorus4D,
        swarmParTorusMap sgn α ρ z ∈ cdx24ModelParFarQuarter d := by
  obtain ⟨d, hd, hm⟩ := cdx24_uniform_angular_margin
  refine ⟨d / 2, half_pos hd, ?_⟩
  intro sgn α ρ hα0 hα hρ0 hρ z hz
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, -⟩, rfl⟩
  have hθ : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hφ : ‖(φ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
  have hv : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  have hα' := extra05_abs_le_16_of_le hα0 hα
  have hρ' := extra05_rho_le_32_of_le hα hρ
  have hfull : torusThickMap θ.1 φ.1 v.1 ∈ swarmFullThickTorus4D := ⟨_, _, _, hθ, hφ, hv, rfl⟩
  refine ⟨s24c_parTorus_subset_modelParTorusShell sgn hα0 hα hρ0 hρ ⟨_, hfull, rfl⟩, ?_⟩
  change d / 2 ≤ cdx24QuarterDefect (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v.1))
  let vf := swarmParFlipV1 sgn v.1
  let vn := normalStripMap α ρ vf
  let a := 1 + (vn 0 + vn 1) / 64
  let b := 1 + (vn 0 - vn 1) / 64
  have hvn : ‖vn‖ ≤ 1 := normalStripMap_maps_closedD2 hα' hρ0 hρ' (by rw [norm_swarmParFlipV1]; exact hv)
  have hvn0 : |vn 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 0).trans hvn
  have hvn1 : |vn 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 1).trans hvn
  have ha : (1 / 2 : ℝ) ≤ a := by dsimp [a]; linarith [(abs_le.mp hvn0).1, (abs_le.mp hvn1).1]
  have hb : (1 / 2 : ℝ) ≤ b := by dsimp [b]; linarith [(abs_le.mp hvn0).1, (abs_le.mp hvn1).2]
  rw [cdx24_parTorusMap_angular_formula sgn hα' hρ0 hρ' hθ hφ hv, cdx24QuarterDefect_prod]
  change d / 2 ≤ cdx24HalfDefect (a • cdx24AngularTransport (thetaPinchScale ρ vf, θ.1)) +
    cdx24HalfDefect (b • cdx24AngularTransport (phiPinchScale ρ vf, φ.1))
  rw [cdx24HalfDefect_smul (by linarith : 0 ≤ a), cdx24HalfDefect_smul (by linarith : 0 ≤ b)]
  have hθsc := thetaPinchScale_bounds hρ0 (by linarith : ρ ≤ 1) vf
  have hφsc := phiPinchScale_bounds hρ0 (by linarith : ρ ≤ 1) vf
  have hθnn := cdx24HalfDefect_nonneg (cdx24AngularTransport (thetaPinchScale ρ vf, θ.1))
  have hφnn := cdx24HalfDefect_nonneg (cdx24AngularTransport (phiPinchScale ρ vf, φ.1))
  change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 at hq
  by_cases hh : (1 / 8 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖
  · have h := hm _ θ.1 (hρ0.le.trans hθsc.1) hθsc.2 hθ hh
    nlinarith [mul_nonneg (show 0 ≤ a - 1 / 2 by linarith)
      (show 0 ≤ cdx24HalfDefect (cdx24AngularTransport (thetaPinchScale ρ vf, θ.1)) by exact hθnn),
      mul_nonneg (show 0 ≤ b by linarith) hφnn]
  · have hh' : (1 / 8 : ℝ) ≤ ‖(φ : Euc 2) - torusBaseE0‖ := by
      by_contra h
      have h1 := lt_of_not_ge hh
      have h2 := lt_of_not_ge h
      nlinarith [mul_nonneg (show 0 ≤ 1 / 8 - ‖(θ : Euc 2) - torusBaseE0‖ by linarith)
          (show 0 ≤ 1 / 8 + ‖(θ : Euc 2) - torusBaseE0‖ by positivity),
        mul_nonneg (show 0 ≤ 1 / 8 - ‖(φ : Euc 2) - torusBaseE0‖ by linarith)
          (show 0 ≤ 1 / 8 + ‖(φ : Euc 2) - torusBaseE0‖ by positivity)]
    have h := hm _ φ.1 (hρ0.le.trans hφsc.1) hφsc.2 hφ hh'
    nlinarith [mul_nonneg (show 0 ≤ b - 1 / 2 by linarith) hφnn,
      mul_nonneg (show 0 ≤ a by linarith) hθnn]

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- A *predeclared* closed Whitney/collar-clear obstacle containing every punctured
model parallel torus, for all allowable positive offsets. This is not possible for
the full tori, whose puncture centers lie on the Whitney quarter. -/
theorem cdx24_exists_admissible_punctured_shell
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) :
    ∃ Z : Set M, IsClosed Z ∧ Z ⊆ s24cParTorusShellUnion Qv ∧
      (∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z) ∧
      (∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) ∧
      ∀ l (sgn : Bool) {α ρ : ℝ}
        (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
        ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
          (extra05_abs_le_16_of_le hα0 hα) hρ0
          (extra05_rho_le_32_of_le hα hρ)).torusMap '' modelPuncturedTorus4D) ⊆ Z := by
  obtain ⟨d, hd, hm⟩ := cdx24_uniform_punctured_par_margin
  obtain ⟨hcl, hw, hc⟩ := cdx24_parFarQuarter_admissible Qv hLift hFull (fun _ => d) (fun _ => hd)
  refine ⟨cdx24ParFarQuarterUnion Qv (fun _ => d), hcl,
    cdx24_parFarQuarter_sub_shell Qv _, hw, hc, ?_⟩
  intro l sgn α ρ hα0 hα hρ0 hρ
  rintro y ⟨z, hz, rfl⟩
  rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn (extra05_abs_le_16_of_le hα0 hα) hρ0
    (extra05_rho_le_32_of_le hα hρ)).torusMap_eq]
  exact Set.mem_iUnion.mpr ⟨l, swarmParTorusMap sgn α ρ z, hm sgn hα0 hα hρ0 hρ z hz, rfl⟩

end
#print axioms cdx24_parTorusMap_angular_formula
#print axioms cdx24_uniform_punctured_par_margin
#print axioms cdx24_exists_admissible_punctured_shell
#print axioms cdx24HalfDefect_smul
#print axioms cdx24QuarterDefect_prod
end Poincare4DModern.Core
