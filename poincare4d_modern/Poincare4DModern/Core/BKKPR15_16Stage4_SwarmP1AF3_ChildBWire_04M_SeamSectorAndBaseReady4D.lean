import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_03_CloseDualSpherePieceV2_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04A0_Torus3DHelpers4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A1_SeamBlendAndTaylor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_49A_JointReservedPlanAndGN4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_40_NativeSeamBox4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_43_SeamModelParameters4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_45_FarTorusBodyClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_46_FullFrameAnnulusFlip4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_75_JoinNativeRadialExit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_79_ExitTurnModelLift4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_84_FullBaseExitFace4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_88_BudgetedNativeTurnChart4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_90_LinearSeamBudget4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_92_SphereClearDescentEntry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_93_ActualBudgetedSeamReady4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_01_EndgameRootAdapters4D

/-!
# ChildB Wire — Module 04M: Seam Inward Sector Bound, Corridor-Avoiding Base Exit, Box4 Clearance & Thinned Exit
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04M_SeamSectorAndBaseReady4D`)

Manifold-level geometric lemmas preparing the 4-annulus ChildB splice (`A_base' + C_seam + T_tor + E_thinned`):
1. `childBWire_seam_inward_kappa`: uniform positive inward derivative constant `κ_min > 0` and
   two-sided Taylor bounds on `inner ℝ (euc4FstCLM (Ttr (q, v)) - a) z.1` across `childBAnnProdBox p₀ δ₀ (1+ε₀)`.
2. `childBWire_budgeted_seam_ready_avoiding`: constructs `(Sph', A')` and the seam product box
   simultaneously avoiding any closed corridor reserve `Z_cor` (disjoint from exact dual cores and
   retained bases) AND the far low torus foot `K_far_foot`.
3. `childBWire_box4_clear_all_obs`: proves that the low-torus final leg `Box4` of `04T` clears
   `cdxUltra25_directChildCarrierObs B x` (via a 3-case partition of `[2, α_seam + (5/4)*L_push + δ_w]`
   against `swarmRetainedBase`), `Kobs ∪ Zexact`, `Set.range Sph'.D_sph.disc.framing`, and `A'.F '' cdx25B_annulus`.
4. `childBWire_actual_thinned_exit_for_connector`: wraps `cdx25B_wide_exit_clear_sphere` and
   `cdxUltra25_relative_regularMeridianThin` with explicit `σ = min d (4 * δ_desc)` satisfying all
   top-adapter smallness inequalities (`hAng`, `hPhi`, `hCos`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Uniform Inward Seam Derivative Bound (`κ_min > 0`) -/

section SeamInwardKappa

private lemma childBWire_prodBox_mono {p₀ : Euc 2} {δ₁ δ₂ R₁ R₂ : ℝ} {z : Euc4}
    (hz : z ∈ childBAnnProdBox p₀ δ₁ R₁) (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂) :
    z ∈ childBAnnProdBox p₀ δ₂ R₂ := by
  rcases hz with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  exact ⟨(u, v), ⟨Metric.closedBall_subset_closedBall hδ hu,
    Metric.closedBall_subset_closedBall hR hv⟩, rfl⟩

private lemma childBWire_prodBox_convex (p₀ : Euc 2) (δ R : ℝ) :
    Convex ℝ (childBAnnProdBox p₀ δ R) :=
  childBAnnProdBox_convex p₀ δ R

private lemma childBWire_euc2_basis_decomp (d : Euc 2) :
    d = d 0 • WithLp.toLp 2 ![(1 : ℝ), 0] + d 1 • WithLp.toLp 2 ![(0 : ℝ), 1] := by
  ext i; fin_cases i <;> simp

/-- Uniform positive inward derivative constant `κ_min > 0` and two-sided Taylor estimates on
`inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a) z.1` from `Cdx25B2_38`'s seam Jacobian. -/
theorem childBWire_seam_inward_kappa
    (T : Euc4 → Euc4) {W : Set Euc4} (hW : IsOpen W)
    {p₀ a : Euc 2} (z : BoundaryS1)
    (Est : Cdx25B2SeamEstimateData T W p₀ a)
    (hcd : ContDiffOn ℝ ∞ T W)
    (hJac : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v)) (WithLp.toLp 2 ![0, 1])) z.1 = 0 ∧
      0 < inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v)) (WithLp.toLp 2 ![1, 0])) z.1) :
    ∃ κ_min : ℝ, 0 < κ_min ∧
      ∀ (q v : Euc 2), q ∈ Metric.closedBall p₀ Est.δ₀ →
        v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) →
        (q 0 ≤ p₀ 0 →
          inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a) z.1 ≤
            κ_min * (q 0 - p₀ 0) +
              Est.M_T * (‖q - p₀‖ + max 0 (‖v‖ - 1)) * ‖q - p₀‖ +
              2 * Est.M_T * (max 0 (‖v‖ - 1)) ^ 2) ∧
        (p₀ 0 ≤ q 0 →
          κ_min * (q 0 - p₀ 0) -
            Est.M_T * (‖q - p₀‖ + max 0 (‖v‖ - 1)) * ‖q - p₀‖ -
            2 * Est.M_T * (max 0 (‖v‖ - 1)) ^ 2 ≤
          inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a) z.1) := by
  let e₀ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₁ : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  let φ : Euc 2 → ℝ := fun v => inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v)) e₀) z.1
  have hTfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ T) W := hcd.fderiv_of_isOpen hW (m := ∞) (by simp)
  have hMap_sub : ∀ v ∈ ClosedD2, euc2ProdToEuc4 (p₀, v) ∈ W := fun v hv =>
    Est.hBox ⟨(p₀, v), ⟨mem_closedBall_self (by linarith [Est.hδ]),
      Metric.closedBall_subset_closedBall (by linarith [Est.hε]) hv⟩, rfl⟩
  have hφ_cont : ContinuousOn φ ClosedD2 := by
    have hcomp : ContinuousOn (fun v : Euc 2 => fderiv ℝ T (euc2ProdToEuc4 (p₀, v))) ClosedD2 :=
      hTfd_cd.continuousOn.comp
        (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        hMap_sub
    have happ : ContinuousOn (fun v : Euc 2 => (fderiv ℝ T (euc2ProdToEuc4 (p₀, v))) (childBAnnInl4 e₀)) ClosedD2 :=
      (ContinuousLinearMap.apply ℝ Euc4 (childBAnnInl4 e₀)).continuous.comp_continuousOn hcomp
    have hfst : ContinuousOn (fun v : Euc 2 => s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v)) e₀) ClosedD2 :=
      euc4FstCLM.continuous.comp_continuousOn happ
    exact hfst.inner continuousOn_const
  have hCpt : IsCompact ClosedD2 := isCompact_closedBall (0 : Euc 2) 1
  have hNe : ClosedD2.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨v_min, hv_min, hmin⟩ := hCpt.exists_isMinOn hNe hφ_cont
  let κ_min : ℝ := φ v_min
  have hκ0 : 0 < κ_min := (hJac v_min (mem_closedBall_zero_iff.mp hv_min)).2
  have hMT0 : 0 < Est.M_T := by linarith [Est.hM]
  have hz1 : ‖z.1‖ = 1 := norm_eq_one_of_boundaryS1 z
  refine ⟨κ_min, hκ0, fun q v hq hv => ?_⟩
  let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
  have hv₀_le : ‖v₀‖ ≤ 1 := by
    dsimp only [v₀]
    split_ifs with h
    · exact h
    · have hvpos : 0 < ‖v‖ := by linarith [not_le.mp h]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
  have hv_diff : ‖v - v₀‖ = max 0 (‖v‖ - 1) := by
    dsimp only [v₀]
    split_ifs with h
    · rw [sub_self, norm_zero, max_eq_left (by linarith)]
    · have hv1 : 1 < ‖v‖ := not_le.mp h
      have hvpos : 0 < ‖v‖ := by linarith
      have heq : v - ‖v‖⁻¹ • v = ((‖v‖ - 1) / ‖v‖) • v := by
        rw [sub_div, div_self hvpos.ne', sub_smul, one_smul, one_div]
      rw [heq, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hvpos.le),
        div_mul_cancel₀ _ hvpos.ne', max_eq_right (by linarith)]
  have hv₀_mem : v₀ ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) :=
    mem_closedBall_zero_iff.mpr (by linarith [Est.hε])
  have hp0v0_box : euc2ProdToEuc4 (p₀, v₀) ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) :=
    ⟨(p₀, v₀), ⟨mem_closedBall_self Est.hδ.le, hv₀_mem⟩, rfl⟩
  let L0 : Euc 2 →L[ℝ] Euc 2 := s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v₀))
  have hDiff_fderiv : ∀ x ∈ Metric.closedBall p₀ ‖q - p₀‖,
      ‖fderiv ℝ T (euc2ProdToEuc4 (x, v)) - fderiv ℝ T (euc2ProdToEuc4 (p₀, v₀))‖ ≤
        Est.M_T * (‖q - p₀‖ + max 0 (‖v‖ - 1)) := by
    intro x hx
    have hxq : ‖x - p₀‖ ≤ ‖q - p₀‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hxδ : x ∈ Metric.closedBall p₀ Est.δ₀ :=
      Metric.closedBall_subset_closedBall (by simpa [Metric.mem_closedBall, dist_eq_norm] using hq) hx
    have hxv_box : euc2ProdToEuc4 (x, v) ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) :=
      ⟨(x, v), ⟨hxδ, hv⟩, rfl⟩
    have hm := (childBWire_prodBox_convex p₀ Est.δ₀ (1 + Est.ε₀)).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ T) (C := Est.M_T)
      (fun u hu => (hTfd_cd.contDiffAt (hW.mem_nhds (Est.hBox
        (childBWire_prodBox_mono hu (by linarith [Est.hδ]) (by linarith [Est.hε]))))).differentiableAt (by simp))
      (fun u hu => (Est.hBlock u hu).2.2.2) hp0v0_box hxv_box
    have hnd : ‖euc2ProdToEuc4 (x, v) - euc2ProdToEuc4 (p₀, v₀)‖ ≤ ‖q - p₀‖ + max 0 (‖v‖ - 1) := by
      have h1 := norm_euc2ProdToEuc4_sub_le x v p₀ v₀
      linarith only [h1, hxq, hv_diff]
    exact hm.trans (mul_le_mul_of_nonneg_left hnd hMT0.le)
  have hRem1 : ‖euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) -
      L0 (q - p₀)‖ ≤ Est.M_T * (‖q - p₀‖ + max 0 (‖v‖ - 1)) * ‖q - p₀‖ := by
    let g : Euc 2 → Euc 2 := fun x => euc4FstCLM (T (euc2ProdToEuc4 (x, v))) - L0 x
    have hgd : ∀ x ∈ Metric.closedBall p₀ ‖q - p₀‖,
        HasFDerivAt g (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (x, v)) -
          fderiv ℝ T (euc2ProdToEuc4 (p₀, v₀))).comp childBAnnInl4)) x := by
      intro x hx
      have hxδ : x ∈ Metric.closedBall p₀ Est.δ₀ :=
        Metric.closedBall_subset_closedBall (by simpa [Metric.mem_closedBall, dist_eq_norm] using hq) hx
      have hxW : euc2ProdToEuc4 (x, v) ∈ W :=
        Est.hBox (childBWire_prodBox_mono ⟨(x, v), ⟨hxδ, hv⟩, rfl⟩
          (by linarith [Est.hδ]) (by linarith [Est.hε]))
      have hlin : HasFDerivAt (fun y : Euc 2 => euc2ProdToEuc4 (y, v)) childBAnnInl4 x := by
        simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 v x
      have hTd := ((hcd.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp)).hasFDerivAt
      have h1 := (euc4FstCLM.hasFDerivAt.comp x (hTd.comp x hlin)).sub L0.hasFDerivAt
      refine h1.congr_fderiv ?_
      ext h; simp [L0, s31cSeamBlockU, childBAnnInl4]
    have hm := (convex_closedBall p₀ ‖q - p₀‖).norm_image_sub_le_of_norm_fderiv_le
      (f := g) (C := Est.M_T * (‖q - p₀‖ + max 0 (‖v‖ - 1)))
      (fun x hx => (hgd x hx).differentiableAt)
      (fun x hx => by
        rw [(hgd x hx).fderiv]
        exact (childBAnn_opNorm_fst_inl _).trans (hDiff_fderiv x hx))
      (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall.mpr (by rw [dist_eq_norm]))
    have hgeq : g q - g p₀ = euc4FstCLM (T (euc2ProdToEuc4 (q, v))) -
        euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - L0 (q - p₀) := by
      dsimp only [g]; rw [map_sub]; abel
    rwa [hgeq] at hm
  have hRem2 : ‖euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - a‖ ≤
      2 * Est.M_T * (max 0 (‖v‖ - 1)) ^ 2 := by
    have hT := (Est.hTaylor p₀ (mem_closedBall_self Est.hδ.le) v hv).2.2.1
    simpa only [sub_self, norm_zero, zero_add] using hT
  have hLin_inner : inner ℝ (L0 (q - p₀)) z.1 = (q 0 - p₀ 0) * φ v₀ := by
    have hdec := childBWire_euc2_basis_decomp (q - p₀)
    have h0 : (q - p₀) 0 = q 0 - p₀ 0 := rfl
    have h1 : (q - p₀) 1 = q 1 - p₀ 1 := rfl
    conv_lhs => rw [hdec, map_add, map_smul, map_smul]
    rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
      (hJac v₀ hv₀_le).1, mul_zero, add_zero, h0]
  have hSplit : euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a =
      L0 (q - p₀) +
        (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - L0 (q - p₀)) +
        (euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - a) := by abel
  have hErr1_inn : |inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) -
      euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - L0 (q - p₀)) z.1| ≤
      Est.M_T * (‖q - p₀‖ + max 0 (‖v‖ - 1)) * ‖q - p₀‖ := by
    have hcs := abs_real_inner_le_norm
      (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - L0 (q - p₀)) z.1
    rw [hz1, mul_one] at hcs
    exact hcs.trans hRem1
  have hErr2_inn : |inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - a) z.1| ≤
      2 * Est.M_T * (max 0 (‖v‖ - 1)) ^ 2 := by
    have hcs := abs_real_inner_le_norm (euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - a) z.1
    rw [hz1, mul_one] at hcs
    exact hcs.trans hRem2
  have hκ_le : κ_min ≤ φ v₀ := hmin (mem_closedBall_zero_iff.mpr hv₀_le)
  have hInner_eq : inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a) z.1 =
      (q 0 - p₀ 0) * φ v₀ +
        inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - L0 (q - p₀)) z.1 +
        inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (p₀, v))) - a) z.1 := by
    conv_lhs => rw [hSplit]
    rw [inner_add_left, inner_add_left, hLin_inner]
  constructor
  · intro hle
    have hterm : (q 0 - p₀ 0) * φ v₀ ≤ κ_min * (q 0 - p₀ 0) := by nlinarith only [hle, hκ_le]
    linarith only [hInner_eq, hterm, (abs_le.mp hErr1_inn).2, (abs_le.mp hErr2_inn).2]
  · intro hge
    have hterm : κ_min * (q 0 - p₀ 0) ≤ (q 0 - p₀ 0) * φ v₀ := by nlinarith only [hge, hκ_le]
    linarith only [hInner_eq, hterm, (abs_le.mp hErr1_inn).1, (abs_le.mp hErr2_inn).1]

end SeamInwardKappa

/-! ## Section 2: Low-Torus Foot & Corridor-Avoiding Budgeted Base Exit -/

section CorridorAvoidingBase

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

lemma childBWire_sin_seamAngle_gt_eighth : (1 / 8 : ℝ) < Real.sin s31cMerTubeSeamAngle := by
  have hb := s31cMerTubeSeamAngle_bounds
  have hsin_pos : 0 < Real.sin s31cMerTubeSeamAngle :=
    Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2, Real.pi_pos])
  have hcos : Real.cos s31cMerTubeSeamAngle = 31 / 32 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hsq := Real.sin_sq_add_cos_sq s31cMerTubeSeamAngle
  nlinarith only [hsin_pos, hcos, hsq]

lemma childBWire_seamAlpha_gt_two : (2 : ℝ) < s31cMerTubeSeamAlpha := by
  unfold s31cMerTubeSeamAlpha
  linarith only [s31cMerTubeSeamAngle_bounds.2, Real.pi_gt_three]

lemma childBWire_rotAnti_dist_sq_eq (α : ℝ) :
    ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos α := by
  rw [rotAngle2D_torusAntiE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, sub_zero]
  have hsc := Real.sin_sq_add_cos_sq α
  linear_combination hsc

lemma childBWire_torusBox_subset_lowDescentFoot {α_hi : ℝ}
    (hα_lo : (2 : ℝ) ≤ α_hi) (hα_hi : α_hi ≤ s31cMerTubeSeamAlpha) :
    cdx25B2_torusBox4D 2 α_hi (1 / 8) 0 1 ⊆ cdxUltra25_lowDescentFoot s31cMerTubeSeamAngle := by
  intro z hz
  obtain ⟨α, ψ, v, h2, hα, hψ, _, hv2, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
  have hv_le : ‖v‖ ≤ 1 := hv2
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hα_lt_pi : α < Real.pi := by
    unfold s31cMerTubeSeamAlpha at hα_hi
    linarith only [hα, hα_hi, s31cMerTubeSeamAngle_bounds.1]
  have hcos_ge : Real.cos s31cMerTubeSeamAlpha ≤ Real.cos α :=
    Real.strictAntiOn_cos.antitoneOn ⟨by linarith, hα_lt_pi.le⟩
      ⟨by linarith [childBWire_seamAlpha_gt_two], by unfold s31cMerTubeSeamAlpha; linarith [s31cMerTubeSeamAngle_bounds.1]⟩
      (hα.trans hα_hi)
  have hcos_seam : Real.cos s31cMerTubeSeamAlpha = -(31 / 32 : ℝ) := by
    unfold s31cMerTubeSeamAlpha
    rw [Real.cos_pi_sub, show s31cMerTubeSeamAngle = Real.arccos (31 / 32 : ℝ) from rfl,
      Real.cos_arccos (by norm_num) (by norm_num)]
  have hdist_ge : (1 / 16 : ℝ) ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [childBWire_rotAnti_dist_sq_eq]; linarith only [hcos_ge, hcos_seam]
  let Θ : BoundaryS1 := ⟨rotAngle2D α torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
  let Φ : BoundaryS1 := ⟨rotAngle2D ψ torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
  have hMod : torusThickMap Θ.1 Φ.1 v ∈ modelPuncturedTorus4D := by
    refine ⟨((Θ, Φ), ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 + ‖Φ.1 - torusBaseE0‖ ^ 2
    nlinarith only [hdist_ge, sq_nonneg ‖Φ.1 - torusBaseE0‖]
  have hInv := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 Θ) (norm_eq_one_of_boundaryS1 Φ) hv_le
  have hsin_ge : Real.sin s31cMerTubeSeamAngle ≤ Real.sin α := by
    have hα_ge_half : Real.pi / 2 ≤ α := by linarith only [h2, Real.pi_lt_four]
    have hseam_ge_half : Real.pi / 2 ≤ s31cMerTubeSeamAlpha := by
      unfold s31cMerTubeSeamAlpha; linarith only [s31cMerTubeSeamAngle_bounds.2, Real.pi_pos]
    have h1 : Real.sin (Real.pi - s31cMerTubeSeamAlpha) ≤ Real.sin (Real.pi - α) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by unfold s31cMerTubeSeamAlpha; linarith [s31cMerTubeSeamAngle_bounds.1, Real.pi_pos],
         by linarith only [hseam_ge_half]⟩
        ⟨by linarith only [hα_lt_pi, Real.pi_pos], by linarith only [hα_ge_half]⟩
        (by linarith only [hα, hα_hi])
    rw [show Real.pi - s31cMerTubeSeamAlpha = s31cMerTubeSeamAngle by unfold s31cMerTubeSeamAlpha; ring,
      Real.sin_pi_sub] at h1
    exact h1
  have hcos_ψ : 0 ≤ Real.cos ψ :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hψ).1, hpi3],
      by linarith [(abs_le.mp hψ).2, hpi3]⟩).le
  refine ⟨hMod, ?_, ?_⟩
  · change (torusThickInvTheta (torusThickMap Θ.1 Φ.1 v)) 1 ≤ -Real.sin s31cMerTubeSeamAngle
    rw [hInv.1]; simpa [Θ, rotAngle2D_torusAntiE0] using neg_le_neg hsin_ge
  · change 0 ≤ (torusThickInvPhi (torusThickMap Θ.1 Φ.1 v)) 0
    rw [hInv.2.1]; simpa [Φ, rotAngle2D_torusBaseE0] using hcos_ψ

lemma childBWire_farFoot_clear_retainedBase (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    {η₀ : ℝ} (hη0 : 0 < η₀) (_hη_lt : η₀ < s31cMerTubeSeamAlpha - 2) :
    Disjoint ((S1.t k).torusMap j '' cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - η₀) (1 / 8) 0 1)
      (S1.B.swarmRetainedBase S1.ρ k) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hzret
  obtain ⟨α, ψ, v, h2, hα, _, _, hv2, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
  have hα_lt : α < s31cMerTubeSeamAlpha := by linarith only [hα, hη0]
  have hseam_le_pi : s31cMerTubeSeamAlpha ≤ Real.pi := by
    unfold s31cMerTubeSeamAlpha; linarith only [s31cMerTubeSeamAngle_bounds.1]
  have hcos_gt : Real.cos s31cMerTubeSeamAlpha < Real.cos α :=
    Real.strictAntiOn_cos ⟨by linarith only [h2], by linarith only [hα_lt, hseam_le_pi]⟩
      ⟨by linarith only [childBWire_seamAlpha_gt_two], hseam_le_pi⟩ hα_lt
  have hcos_seam : Real.cos s31cMerTubeSeamAlpha = -(31 / 32 : ℝ) := by
    unfold s31cMerTubeSeamAlpha
    rw [Real.cos_pi_sub, show s31cMerTubeSeamAngle = Real.arccos (31 / 32 : ℝ) from rfl,
      Real.cos_arccos (by norm_num) (by norm_num)]
  have hgt : (1 / 16 : ℝ) < ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2 := by
    rw [childBWire_rotAnti_dist_sq_eq]
    nlinarith only [hcos_gt, hcos_seam, sq_nonneg ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖]
  let Θ : BoundaryS1 := ⟨rotAngle2D α torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
  let Φ : BoundaryS1 := ⟨rotAngle2D ψ torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
  let vD : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv2⟩
  change (S1.t k).torusMap j (torusThickMap Θ.1 Φ.1 vD.1) ∈ S1.B.swarmRetainedBase S1.ρ k at hzret
  exact s32c_stage1_torus_gt_sixteenth_not_mem_base Qv hLift S1 k j (θ := Θ) (φ := Φ) hgt vD hzret

private lemma childBWire_join_radial_exit_avoiding
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {k : Qv.Q.S.κ} {Z_cor : Set M} (hZcor_cl : IsClosed Z_cor)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep ((⋃ y, (B.branch y).bodyEnv) ∪ Z_cor) k)
    {Room : Set M} (hRoom : IsOpen Room)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) Room)
    (hMeet : (Room ∩ (Qv.Q.cornerChart k).chart.imgBall).Nonempty)
    (C E : Cdx25B2RegularAnnulus M)
    (hCin : ∀ q : attachingRegion, C.F (handleToEuc4 q.1) = Sph.b_punc.map q)
    (hSeam : ∀ q : attachingRegion,
      C.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = E.F (handleToEuc4 q.1))
    (hSep : Disjoint (C.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus))
    (hCW : C.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart k).chart.imgBall)
    (hEW : E.F '' cdx25B_annulus ⊆ Room)
    (hCSphere : Disjoint (C.F '' cdx25B_annulus)
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
    (hESphere : Disjoint (E.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing))
    (hObs : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ((⋃ y, (B.branch y).bodyEnv) ∪ Z_cor) ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))))
    {R_out : ℝ} {U_nat : Set Euc4} (hU_nat : IsOpen U_nat)
    (hU_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k)) U_nat)
    (hU_bij : ∀ p ∈ U_nat, Function.Bijective (fderiv ℝ
      (chartAt Euc4 ((S1.B.base k).F (S1.ρ k) p) ∘ (S1.B.base k).F (S1.ρ k)) p))
    (hC_above : C.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) ''
      (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}))
    (hE_above : E.F '' cdx25B_openAnnulus ⊆ (S1.B.base k).F (S1.ρ k) ''
      (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}))
    (hE_closed : E.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) ''
      (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}))
    (hExt : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
      (s2bLocalFillGropeUnion S1 ∪ ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap)) :
    ∃ A : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      A.F '' cdx25B_openAnnulus ⊆ (S1.B.base k).F (S1.ρ k) ''
        (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}) ∧
      A.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) ''
        (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}) ∧
      A.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart k).chart.imgBall ∧
      Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (A.F '' cdx25B_annulus) Z_cor ∧
      Disjoint (A.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) := by
  let Z := cdxUltra25_directChildCarrierObs B x ∪ Z_cor
  let Kex := stage3WhitneyObstacle P Qv.Q.S.F' ∪
    ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Sq := Set.range Sph.D_sph.disc.framing
  have hKex : IsClosed Kex := by
    apply Qv.Q.S.isClosed_obstacleW.union
    simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]
    rw [Set.iUnion_union_distrib]
    exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        (fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed))
  have hSq : IsClosed Sq := (isCompact_range Sph.D_sph.disc.framing.continuous).isClosed
  have hCar0 : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
      (cdxUltra25_directChildCarrierObs B x) := by
    unfold cdxUltra25_directChildCarrierObs
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (hObs.mono_right (subset_union_left.trans (subset_union_right.trans
        (subset_union_left.trans subset_union_left))))
      (hObs.mono_right (subset_union_right.trans subset_union_left)))
      (hExt.mono_right subset_union_left))
      (hExt.mono_right ?_)) (hExt.mono_right ?_)
    · intro p hp; exact Or.inr (mem_iUnion.mpr ⟨x.1, Set.image_subset_range _ _ hp⟩)
    · rintro p hp; obtain ⟨l, hl⟩ := mem_iUnion.mp hp; exact Or.inr (mem_iUnion.mpr ⟨l.1, hl⟩)
  have hCor0 : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) Z_cor :=
    hObs.mono_right (subset_union_right.trans (subset_union_right.trans
      (subset_union_left.trans subset_union_left)))
  have hCar : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) Z :=
    hCar0.union_right hCor0
  have hEx : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) Kex :=
    Disjoint.union_right (hObs.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (hObs.mono_right subset_union_right)
  let Hi := (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖})
  have hHi : IsOpen Hi :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hU_nat hU_cd hU_bij
      (hU_nat.inter (isOpen_lt continuous_const euc4SndCLM.continuous.norm)) inter_subset_left
  let V := (Room ∩ (Z ∪ Kex ∪ Sq)ᶜ) ∩ Hi
  have hV : IsOpen V :=
    (hRoom.inter ((((cdxUltra25_directChildCarrierObs_isClosed B x).union hZcor_cl).union hKex).union hSq).isOpen_compl).inter hHi
  have hVclear : Disjoint V (Z ∪ Kex ∪ Sq) := Set.disjoint_left.mpr fun _ hp => hp.1.2
  have hSeamV (q : attachingRegion) : E.F (handleToEuc4 q.1) ∈ V := by
    have he : E.F (handleToEuc4 q.1) ∈ E.F '' cdx25B_annulus :=
      ⟨_, by simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q, rfl⟩
    refine ⟨⟨hEW he, ?_⟩, hC_above ⟨_, cdx25B2_param_mem (by norm_num) le_rfl q, hSeam q⟩⟩
    rintro ((hz | hk) | hs)
    · exact Set.disjoint_left.mp hCar (Or.inr he) hz
    · exact Set.disjoint_left.mp hEx (Or.inr he) hk
    · exact Set.disjoint_left.mp hESphere he hs
  obtain ⟨A, hAin, hAout, hSub, hOpenSub⟩ := cdx25B2_join_annuli C E hV hSeam hSep hSeamV
  have hAW : A.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart k).chart.imgBall :=
    hSub.trans (union_subset (union_subset hCW ((inter_subset_left.trans inter_subset_left).trans subset_union_left))
      (hEW.trans subset_union_left))
  have split {S : Set M}
      (h₁ : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) S)
      (h₂ : Disjoint V S) : Disjoint (A.F '' cdx25B_annulus) S :=
    (Disjoint.union_left (Disjoint.union_left (h₁.mono_left subset_union_left) h₂)
      (h₁.mono_left subset_union_right)).mono_left hSub
  have hSphere : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) :=
    hCSphere.union_left (hESphere.mono_right (Set.image_subset_range _ _))
  let Lo := (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖})
  have hHiLo : Hi ⊆ Lo := Set.image_mono fun p hp =>
    ⟨hp.1, le_of_lt (show R_out < ‖(euc4ToEuc2Prod p).2‖ from hp.2)⟩
  have hAopen : A.F '' cdx25B_openAnnulus ⊆ Hi :=
    hOpenSub.trans (union_subset (union_subset hC_above inter_subset_right) hE_above)
  have hAclosed : A.F '' cdx25B_annulus ⊆ Lo :=
    hSub.trans (union_subset (union_subset (hC_above.trans hHiLo)
      (inter_subset_right.trans hHiLo)) hE_closed)
  refine ⟨A, fun q => (hAin q).trans (hCin q), hAout, hAopen, hAclosed, hAW,
    split hCar0 (hVclear.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left))),
    split hCor0 (hVclear.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))),
    split hEx (hVclear.mono_right (subset_union_right.trans subset_union_left)),
    split hSphere (hVclear.mono_right ((Set.image_subset_range _ _).trans subset_union_right)), ?_⟩
  exact (cdx25B_two_native_segments_small η_fill hSmall (s31c_sub25_cball_props Qv sep k).1 hMeet).mono hAW

/-- **Corridor-Avoiding Budgeted Seam-Ready Base Exit**:
Builds `Sph'`, `A'`, the native chart `U`, control room `Room`, seam transition `(Wtr, Ttr, Est, κ_min, η₀)`,
and product box `childBAnnProdBox a d_box (1 + d_box)` simultaneously avoiding any closed corridor
reserve `Z_cor` (disjoint from exact dual cores and all retained bases) AND the far low torus foot
`K_far_foot`. -/
theorem childBWire_budgeted_seam_ready_avoiding
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g) {C : ℝ} (hC : 0 < C)
    {Room : Set M} (hRoom : IsOpen Room)
    (hRoomSub : (S1.T (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).stage.toThickened.thickening ⊆ Room)
    (hRoomSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) Room)
    {Z_cor : Set M} (hZcor_cl : IsClosed Z_cor)
    (hZcor_dual : ∀ m : Qv.Q.S.κ, Disjoint Z_cor (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hZcor_ret : ∀ l : Qv.Q.S.κ, Disjoint Z_cor (S1.B.swarmRetainedBase S1.ρ l)) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z.1
    let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
    let F := (S1.B.base t.1).F (S1.ρ t.1)
    ∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) t.1)
      (A : Cdx25B2RegularAnnulus M)
      (U : Set Euc4) (d_box : ℝ) (Wtr : Set Euc4) (Ttr : Euc4 → Euc4)
      (Est : Cdx25B2SeamEstimateData Ttr Wtr p₀ a)
      (κ_min η₀ src : ℝ) (a_exit : Euc 2) (δ_out R_out : ℝ),
      IsOpen U ∧
      cdx25B_nativeRetProduct (S1 := S1) t.1 (1 + 2 * Sph.ε_punc) ⊆ U ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U ∧
      (∀ p ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F p) ∘ F) p)) ∧
      InjOn F U ∧
      0 < d_box ∧
      childBAnnProdBox a d_box (1 + d_box) ⊆ U ∧
      F '' childBAnnProdBox a d_box (1 + d_box) ⊆ Room ∧
      Disjoint (F '' childBAnnProdBox a d_box (1 + d_box)) (cdx25B2_seamFixedObs B t.1 Sph) ∧
      Disjoint (F '' childBAnnProdBox a d_box (1 + d_box)) Z_cor ∧
      Disjoint (F '' childBAnnProdBox a d_box (1 + d_box))
        ((S1.t t.1).torusMap t.2.1 '' cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - η₀) (1 / 8) 0 1) ∧
      Disjoint (F '' childBAnnProdBox a d_box (1 + d_box))
        (⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1}, (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D) ∧
      (∀ p_b ∈ childBAnnProdBox a d_box (1 + d_box),
        F p_b ∈ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D →
        ∃ p_t ∈ Wtr,
          ‖euc4FstCLM p_t - p₀‖ <
            min (Est.δ₀ / 2) (min (s31cMerTubeSeamAngle / 2)
              (min (Est.c_A / (2 * Est.M_T))
                ((min (3 / 5 : ℝ) (κ_min / (12 * Est.M_T)) / 2) * Est.c_A / (10 * Est.M_T)))) ∧
          ‖euc4SndCLM p_t‖ < 3 / 2 ∧
          s31cMerTubeChart4D false p_t ∈ V.V_inj t ∧
          F p_b = F (Ttr p_t)) ∧
      IsOpen Wtr ∧ s31cSeamDisc4D ⊆ Wtr ∧
      ContDiffOn ℝ ∞ Ttr Wtr ∧ (∀ p ∈ Wtr, Function.Bijective (fderiv ℝ Ttr p)) ∧ InjOn Ttr Wtr ∧
      (∀ p ∈ Wtr, Ttr p ∈ U ∧ F (Ttr p) = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false p)) ∧
      (∀ v : Euc 2, ‖v‖ ≤ 1 → Ttr (euc2ProdToEuc4 (p₀, v)) = euc2ProdToEuc4 (a, v)) ∧
      (∀ v : Euc 2, ‖v‖ ≤ 1 →
        inner ℝ (euc4FstCLM ((fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, v)))
          (childBAnnInl4 (WithLp.toLp 2 ![0, 1])))) z.1 = 0 ∧
        0 < inner ℝ (euc4FstCLM ((fderiv ℝ Ttr (euc2ProdToEuc4 (p₀, v)))
          (childBAnnInl4 (WithLp.toLp 2 ![1, 0])))) z.1) ∧
      0 < κ_min ∧
      (∀ (q v : Euc 2), q ∈ Metric.closedBall p₀ Est.δ₀ →
        v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) →
        (q 0 ≤ p₀ 0 →
          inner ℝ (euc4FstCLM (Ttr (euc2ProdToEuc4 (q, v))) - a) z.1 ≤
            κ_min * (q 0 - p₀ 0) +
              Est.M_T * (‖q - p₀‖ + max 0 (‖v‖ - 1)) * ‖q - p₀‖ +
              2 * Est.M_T * (max 0 (‖v‖ - 1)) ^ 2) ∧
        (p₀ 0 ≤ q 0 →
          κ_min * (q 0 - p₀ 0) -
            Est.M_T * (‖q - p₀‖ + max 0 (‖v‖ - 1)) * ‖q - p₀‖ -
            2 * Est.M_T * (max 0 (‖v‖ - 1)) ^ 2 ≤
          inner ℝ (euc4FstCLM (Ttr (euc2ProdToEuc4 (q, v))) - a) z.1)) ∧
      0 < η₀ ∧ η₀ < s31cMerTubeSeamAlpha - 2 ∧ η₀ ≤ Est.δ₀ / 2 ∧
      η₀ ≤ κ_min / (16 * Est.M_T) ∧ η₀ ≤ (S1.δ t.1).1 t.2.1 * κ_min / (32 * Est.M_T ^ 2) ∧
      0 < src ∧ src < d_box / 2 ∧ 0 < δ_out ∧
      1 < R_out ∧ R_out < 1 + d_box / 2 ∧ R_out < 1 + Est.ε₀ / 2 ∧ R_out < 1 + src / C ∧
      (∀ w : Euc 2, ‖w‖ ≤ 1 → a_exit + δ_out • w ∈ Metric.ball (a + src • z.1) (src / 4)) ∧
      (∀ q : attachingRegion,
        euc2ProdToEuc4 (a_exit + δ_out • q.1.2.1, R_out • q.1.1.1) ∈ childBAnnProdBox a d_box (1 + d_box)) ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        F (euc2ProdToEuc4 (a_exit + δ_out • q.1.2.1, R_out • q.1.1.1))) ∧
      A.F '' cdx25B_openAnnulus ⊆ F '' (U ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}) ∧
      A.F '' cdx25B_annulus ⊆ F '' (U ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}) ∧
      Disjoint (Set.range Sph.D_sph.disc.framing) Z_cor ∧
      Disjoint (A.F '' cdx25B_annulus) Z_cor ∧
      Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) := by
  intro t z a p₀ F
  let Z_big : Set M := (⋃ y, (B.branch y).bodyEnv) ∪ Z_cor
  have hZbig_cl : IsClosed Z_big := B.hBody_union_cl.union hZcor_cl
  have hZbig_dual (m : Qv.Q.S.κ) : Disjoint Z_big (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    (disjoint_iUnion_left.mpr fun y => ((B.branch y).hBody_clear_MA1_exact m).mono_right subset_union_right).union_left
      (hZcor_dual m)
  have hZbig_ret (l : Qv.Q.S.κ) : Disjoint Z_big (S1.B.swarmRetainedBase S1.ρ l) :=
    (cdx25B_wide_body_clear_retained B l).union_left (hZcor_ret l)
  obtain ⟨own, hOwn⟩ := hClear.2.2.2
  have hNS (m l : Qv.Q.S.κ) (hml : m ≠ l) :
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3 probe hClear m l hml
  obtain ⟨Sph_big⟩ := childBWire_dualSpherePieceV2_uncond η_fill Qv hLift hFull outCaps own S1 hOwn hNS sep
    Z_big hZbig_cl hZbig_dual hZbig_ret t.1
  let Sph0 := cdx25B2_sphereV2_mono_body subset_union_left Sph_big
  obtain ⟨U, hU, hUsub, hUcd, hUbij, hUinj⟩ := cdx25B_native_chart_of_sphere Sph0
  have hRet : cdx25B_nativeRetProduct (S1 := S1) t.1 1 ⊆ U :=
    (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [Sph0.hε_pos])))).trans hUsub
  obtain ⟨Wtr, Ttr, d_tr, hW, hdtr, hBoxTr, hTcd, hTbij, hTinj, hCompat, hSeam, hJac⟩ :=
    cdx25B2_native_seam_transition t.1 t.2.1 false hU hRet
  have hWsub : s31cSeamDisc4D ⊆ Wtr :=
    (Set.image_mono (Set.prod_mono (singleton_subset_iff.mpr (mem_closedBall_self hdtr.le))
      (Metric.closedBall_subset_closedBall (by linarith)))).trans hBoxTr
  obtain ⟨Est⟩ := cdx25B2_seam_estimate_data Ttr hW p₀ a hWsub hTcd hTbij
    (fun v hv => hSeam v (mem_closedBall_zero_iff.mp hv))
  obtain ⟨κ_min, hκ0, hKappa⟩ := childBWire_seam_inward_kappa Ttr hW z Est hTcd
    (fun v hv => ⟨(hJac v hv).2.2.1, (hJac v hv).2.2.2⟩)
  have hδj0 : 0 < (S1.δ t.1).1 t.2.1 := (S1.C t.1).size_pos (S1.δ t.1) t.2.1
  have hMT0 : 0 < Est.M_T := by linarith [Est.hM]
  let η₀ : ℝ := min (Est.δ₀ / 2)
    (min ((s31cMerTubeSeamAlpha - 2) / 2)
      (min (κ_min / (16 * Est.M_T)) ((S1.δ t.1).1 t.2.1 * κ_min / (32 * Est.M_T ^ 2))))
  have hη0 : 0 < η₀ := lt_min (half_pos Est.hδ)
    (lt_min (half_pos (sub_pos.mpr childBWire_seamAlpha_gt_two))
      (lt_min (div_pos hκ0 (by positivity)) (div_pos (mul_pos hδj0 hκ0) (by positivity))))
  have hη_δ : η₀ ≤ Est.δ₀ / 2 := min_le_left _ _
  have hη_ang : η₀ < s31cMerTubeSeamAlpha - 2 := by
    have h1 : η₀ ≤ (s31cMerTubeSeamAlpha - 2) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h1, childBWire_seamAlpha_gt_two]
  have hη_κ1 : η₀ ≤ κ_min / (16 * Est.M_T) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_κ2 : η₀ ≤ (S1.δ t.1).1 t.2.1 * κ_min / (32 * Est.M_T ^ 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- Build `d_box` avoiding `cdx25B2_seamFixedObs B t.1 Sph0 ∪ Z_cor ∪ K_far_foot`:
  let K_far_foot : Set M :=
    (S1.t t.1).torusMap t.2.1 '' cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - η₀) (1 / 8) 0 1
  have hKfar_sub_dom : cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - η₀) (1 / 8) 0 1 ⊆
      (S1.t t.1).torusOpenDom t.2.1 :=
    (childBWire_torusBox_subset_lowDescentFoot (by linarith only [hη_ang]) (by linarith only [hη0])).trans
      (inter_subset_left.trans ((S1.t t.1).htor_dom t.2.1))
  have hKfar_cl : IsClosed K_far_foot :=
    ((cdx25B2_torusBox4D_compact _ _ _ _ _).image_of_continuousOn
      (((S1.t t.1).htor_cd t.2.1).continuousOn.mono hKfar_sub_dom)).isClosed
  have hKfar_ret : Disjoint K_far_foot (S1.B.swarmRetainedBase S1.ρ t.1) :=
    childBWire_farFoot_clear_retainedBase t.1 t.2.1 hη0 hη_ang
  obtain ⟨d_box0, hdbox0, hBoxSub0, hBoxRoom0, hBoxClear0⟩ :=
    cdx25B2_native_seam_clear_box B t.1 Sph0 hFull probe hClear t.2.1 z hU hRet hUcd hRoom hRoomSub
  let Z_forTor : Set M :=
    ⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1}, (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D
  have hZfor_cl : IsClosed Z_forTor :=
    isClosed_iUnion_of_finite fun i =>
      (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t t.1).htor_cd i.1).continuousOn.mono ((S1.t t.1).htor_dom i.1))).isClosed
  let θ_sec : ℝ := min (3 / 5 : ℝ) (κ_min / (12 * Est.M_T)) / 2
  have hθsec0 : 0 < θ_sec := half_pos (lt_min (by norm_num) (div_pos hκ0 (by positivity)))
  let δ_cone : ℝ := min (Est.δ₀ / 2) (min (s31cMerTubeSeamAngle / 2)
    (min (Est.c_A / (2 * Est.M_T)) (θ_sec * Est.c_A / (10 * Est.M_T))))
  have hδcone0 : 0 < δ_cone :=
    lt_min (half_pos Est.hδ) (lt_min (half_pos s31cMerTubeSeamAngle_bounds.1)
      (lt_min (div_pos Est.hc (by positivity)) (div_pos (mul_pos hθsec0 Est.hc) (by positivity))))
  let W_cone : Set Euc4 :=
    Wtr ∩ (s31cMerTubeChart4D false ⁻¹' V.V_inj t) ∩
      {p : Euc4 | ‖euc4FstCLM p - p₀‖ < δ_cone} ∩ {p : Euc4 | ‖euc4SndCLM p‖ < 3 / 2}
  have hWcone_open : IsOpen W_cone :=
    ((hW.inter ((V.hVinj_open t).preimage (s31cMerTubeChart4D_contDiff false).continuous)).inter
      (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const)).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hWcone_sub : W_cone ⊆ Wtr := fun _ hp => hp.1.1.1
  have hTtr_Wcone_open : IsOpen (Ttr '' W_cone) :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hW hTcd.contMDiffOn hTbij hWcone_open hWcone_sub
  have hTtr_Wcone_sub : Ttr '' W_cone ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩; exact (hCompat p (hWcone_sub hp)).1
  let O_M : Set M := F '' (Ttr '' W_cone)
  have hOM_open : IsOpen O_M :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hU hUcd hUbij hTtr_Wcone_open hTtr_Wcone_sub
  let K_away_M : Set M := ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) \ O_M
  have hKaway_cl : IsClosed K_away_M :=
    ((s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t t.1).htor_cd t.2.1).continuousOn.mono ((S1.t t.1).htor_dom t.2.1))).isClosed).inter
      hOM_open.isClosed_compl
  let V_box : Set Euc4 := U ∩ F ⁻¹' (Z_cor ∪ K_far_foot ∪ Z_forTor ∪ K_away_M)ᶜ
  have hVbox_open : IsOpen V_box :=
    hUcd.continuousOn.isOpen_inter_preimage hU (((hZcor_cl.union hKfar_cl).union hZfor_cl).union hKaway_cl).isOpen_compl
  have ha_dist : ‖a - (S1.C t.1).u t.2.1‖ = (S1.δ t.1).1 t.2.1 := by
    dsimp only [a]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z, mul_one]
  have ha1 : ‖a‖ ≤ 1 := by
    calc ‖a‖ ≤ ‖(S1.C t.1).u t.2.1‖ + ‖(S1.δ t.1).1 t.2.1 • z.1‖ := norm_add_le _ _
      _ = ‖(S1.C t.1).u t.2.1‖ + (S1.δ t.1).1 t.2.1 := by
          rw [norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z, mul_one]
      _ ≤ 1 := by linarith [(S1.C t.1).size_half (S1.δ t.1) t.2.1]
  have haRet (l : Fin (S1.C t.1).g) : (S1.δ t.1).1 l ≤ ‖a - (S1.C t.1).u l‖ := by
    by_cases hl : l = t.2.1
    · subst l; exact ha_dist.ge
    · have hh := norm_add_le ((S1.C t.1).u t.2.1 - a) (a - (S1.C t.1).u l)
      rw [sub_add_sub_cancel, show ‖(S1.C t.1).u t.2.1 - a‖ = (S1.δ t.1).1 t.2.1 by rw [norm_sub_rev, ha_dist]] at hh
      linarith [(S1.C t.1).size_gap (S1.δ t.1) (Ne.symm hl)]
  have hDisc_Vbox : euc2ProdToEuc4 '' ({a} ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ V_box := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hu' : u = a := hu; subst u
    refine ⟨hRet ⟨(a, v), ⟨⟨ha1, haRet⟩, hv⟩, rfl⟩, ?_⟩
    let p : StandardHandle := (⟨a, mem_closedBall_zero_iff.mpr ha1⟩, ⟨v, hv⟩)
    have hMemRet : F (euc2ProdToEuc4 (a, v)) ∈ S1.B.swarmRetainedBase S1.ρ t.1 :=
      ⟨handleToEuc4 p, ⟨p, haRet, rfl⟩, rfl⟩
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    let p_t : Euc4 := euc2ProdToEuc4 (p₀, v)
    have hpt_W : p_t ∈ Wtr := hWsub ⟨(p₀, v), ⟨rfl, hv⟩, rfl⟩
    have hChart_mod : s31cMerTubeChart4D false p_t ∈ modelPuncturedTorus4D := by
      have hbox_mem : s31cMerTubeChart4D false p_t ∈ cdx25B2_torusBox4D 2 s31cMerTubeSeamAlpha (1 / 8) 0 1 :=
        cdx25B2_torusBox4D_mem_iff.mpr
          ⟨s31cMerTubeSeamAlpha, 0, v, childBWire_seamAlpha_gt_two.le, le_rfl, by norm_num, norm_nonneg v, hv1, by
            dsimp only [p_t, p₀]; rw [s31cMerTubeChart4D_apply]; rfl⟩
      exact (childBWire_torusBox_subset_lowDescentFoot childBWire_seamAlpha_gt_two.le le_rfl hbox_mem).1
    have hpt_cone : p_t ∈ W_cone :=
      ⟨⟨⟨hpt_W, V.hMod_Vinj t hChart_mod⟩, by
        change ‖euc4FstCLM (euc2ProdToEuc4 (p₀, v)) - p₀‖ < δ_cone
        rw [childBAnn_euc4Fst_mk, sub_self, norm_zero]; exact hδcone0⟩, by
        change ‖euc4SndCLM (euc2ProdToEuc4 (p₀, v))‖ < 3 / 2
        rw [childBAnn_euc4Snd_mk]; linarith only [hv1]⟩
    have hFav_eq : F (euc2ProdToEuc4 (a, v)) = F (Ttr p_t) := by rw [← hSeam v hv1]
    rintro (((hc | hf) | hfor) | haway)
    · exact Set.disjoint_left.mp (hZcor_ret t.1) hc hMemRet
    · exact Set.disjoint_left.mp hKfar_ret hf hMemRet
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hfor
      have hOwn : F (euc2ProdToEuc4 (a, v)) ∈ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D := by
        rw [hFav_eq]; dsimp only [F]; rw [(hCompat p_t hpt_W).2]; exact ⟨_, hChart_mod, rfl⟩
      exact Set.disjoint_left.mp ((S1.t t.1).htor_pw (Ne.symm i.2)) hOwn hi
    · exact haway.2 ⟨Ttr p_t, ⟨p_t, hpt_cone, rfl⟩, hFav_eq.symm⟩
  obtain ⟨d_box1, hdbox1, hBox1⟩ := cdx25B2_prod_box_subset_open a hVbox_open hDisc_Vbox
  let d_box : ℝ := min d_box0 d_box1
  have hdbox : 0 < d_box := lt_min hdbox0 hdbox1
  have hBox_sub0 : childBAnnProdBox a d_box (1 + d_box) ⊆ childBAnnProdBox a d_box0 (1 + d_box0) :=
    fun _ hz => childBWire_prodBox_mono hz (min_le_left _ _) (by linarith [min_le_left d_box0 d_box1])
  have hBox_sub1 : childBAnnProdBox a d_box (1 + d_box) ⊆ childBAnnProdBox a d_box1 (1 + d_box1) :=
    fun _ hz => childBWire_prodBox_mono hz (min_le_right _ _) (by linarith [min_le_right d_box0 d_box1])
  have hBoxSub : childBAnnProdBox a d_box (1 + d_box) ⊆ U := hBox_sub0.trans hBoxSub0
  have hBoxRoom : F '' childBAnnProdBox a d_box (1 + d_box) ⊆ Room := (Set.image_mono hBox_sub0).trans hBoxRoom0
  have hBoxClear_fix : Disjoint (F '' childBAnnProdBox a d_box (1 + d_box)) (cdx25B2_seamFixedObs B t.1 Sph0) :=
    hBoxClear0.mono_left (Set.image_mono hBox_sub0)
  have hBoxClear_cor : Disjoint (F '' childBAnnProdBox a d_box (1 + d_box)) Z_cor := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hc; exact (hBox1 (hBox_sub1 hp)).2 (Or.inl (Or.inl (Or.inl hc)))
  have hBoxClear_far : Disjoint (F '' childBAnnProdBox a d_box (1 + d_box)) K_far_foot := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hf; exact (hBox1 (hBox_sub1 hp)).2 (Or.inl (Or.inl (Or.inr hf)))
  have hBoxClear_forTor : Disjoint (F '' childBAnnProdBox a d_box (1 + d_box)) Z_forTor := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hfor; exact (hBox1 (hBox_sub1 hp)).2 (Or.inl (Or.inr hfor))
  have hBoxAway : ∀ p_b ∈ childBAnnProdBox a d_box (1 + d_box),
      F p_b ∈ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D →
      ∃ p_t ∈ Wtr, ‖euc4FstCLM p_t - p₀‖ < δ_cone ∧ ‖euc4SndCLM p_t‖ < 3 / 2 ∧
        s31cMerTubeChart4D false p_t ∈ V.V_inj t ∧ F p_b = F (Ttr p_t) := by
    intro p_b hpb hmem
    have hnot : F p_b ∉ K_away_M := fun ha => (hBox1 (hBox_sub1 hpb)).2 (Or.inr ha)
    have hOM : F p_b ∈ O_M := by by_contra hno; exact hnot ⟨hmem, hno⟩
    rcases hOM with ⟨_, ⟨p_t, hpt, rfl⟩, hEq⟩
    exact ⟨p_t, hpt.1.1.1, hpt.1.2, hpt.2, hpt.1.1.2, hEq.symm⟩
  -- Budgeted radial base exit on `Z_big = bodyEnv ∪ Z_cor`:
  let bd (v : ℝ) : ℝ := min (d_box / 2) (min (Est.ε₀ / 2) (v / C))
  have hbd : ∀ v > 0, 0 < bd v := fun v hv =>
    lt_min (half_pos hdbox) (lt_min (half_pos Est.hε) (div_pos hv hC))
  have hRetRoom : S1.B.swarmRetainedBase S1.ρ t.1 ⊆ Room :=
    (show S1.B.swarmRetainedBase S1.ρ t.1 ⊆ (S1.T t.1).stage.toThickened.thickening from
      by rw [S1.stage1_thickening_eq]; exact subset_union_left).trans hRoomSub
  have hSeg : Cdx25BCarrierBudgetedBaseSegment Z_big t.1 Sph_big t.2.1 z (d_box / 2) Room bd :=
    cdx25B_carrier_base_annulus_radius_budget Z_big t.1 Sph_big hZbig_cl (hZbig_ret t.1).symm
      hFull own hOwn (fun m hm => hNS m t.1 hm) t.2.1 z (half_pos hdbox) bd hbd
      (cdx25B_carrierLocalAndCollar_closed S1 t.1)
      (cdx25B_straight_carrier_patch_clear Sph_big.toS31CSub25PuncturedDualSphere)
      hRoom hRetRoom hRoomSmall
  obtain ⟨Sph_big', _, _, hε_eq, hRange, At, hAt, hBound, hHsnd, hHfix, hNative⟩ :=
    cdx25B_carrier_turn_ready_budgeted_native Z_big t.1 Sph_big t.2.1 z (d_box / 2) Room bd hSeg
  have hU_small : cdx25B_nativeRetProduct (S1 := S1) t.1 (1 + Sph_big'.ε_punc) ⊆ U := by
    have hε0 : Sph_big'.ε_punc = Sph0.ε_punc := hε_eq
    rw [hε0]
    exact (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [Sph0.hε_pos])))).trans hUsub
  have ht0 : 0 < At.t := hAt.2.1
  obtain ⟨a_exit, δ_out0, R_out, C_p, E_p, hδout0, hRout1, hRlt, hPos,
      hC_above, hE_above, hE_closed, hCin, hSeamCE, hEout, hSep, hCW, hEW, hMeet,
      hCSphere, hESphere, hObs, hExt⟩ :=
    cdx25B_carrier_radial_exit_pieces_of_model cdx25B_exit_turn_model4D At hAt hHsnd hHfix hNative
      (mul_pos (by norm_num : (0 : ℝ) < 1 / 8) ht0)
  obtain ⟨A_j, hAj_in, hAj_out, hAj_open, hAj_closed, _, hAj_car, hAj_cor, hAj_exact, hAj_sph, hAj_small⟩ :=
    childBWire_join_radial_exit_avoiding B x hZcor_cl Sph_big' hRoom hRoomSmall hMeet C_p E_p
      hCin hSeamCE hSep hCW hEW hCSphere hESphere hObs hU hUcd hUbij
      (hC_above.trans (Set.image_mono (Set.inter_subset_inter hU_small Subset.rfl)))
      (hE_above.trans (Set.image_mono (Set.inter_subset_inter hU_small Subset.rfl)))
      (hE_closed.trans (Set.image_mono (Set.inter_subset_inter hU_small Subset.rfl))) hExt
  obtain ⟨_, _, ht_hi, _, he_pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hAt
  have hRbd : R_out < 1 + bd At.t := by linarith only [hRlt, hBound, he_pos]
  let b := a + At.t • z.1
  have hb : b = (S1.C t.1).u t.2.1 + ((S1.δ t.1).1 t.2.1 + At.t) • z.1 := by dsimp [b, a]; rw [add_smul]; abel
  have hPos' : dist a_exit b < (At.t / 4) / 2 := by rw [hb]; linarith
  obtain ⟨δ_out, A', hδout, _, _, hcl, hop, hAin, hAout, hFace⟩ :=
    cdx25B_full_base_exit_face_in_ball A_j F a_exit b hδout0 (show 0 < At.t / 4 by positivity) hPos'
      (fun q => (hAj_out q).trans (hEout q))
  have hRbox : R_out < 1 + d_box / 2 := hRbd.trans_le (by dsimp [bd]; linarith [min_le_left (d_box / 2) (min (Est.ε₀ / 2) (At.t / C))])
  have hRε : R_out < 1 + Est.ε₀ / 2 := hRbd.trans_le (by dsimp [bd]; linarith [min_le_left (Est.ε₀ / 2) (At.t / C), min_le_right (d_box / 2) (min (Est.ε₀ / 2) (At.t / C))])
  have hRsrc : R_out < 1 + At.t / C := hRbd.trans_le (by dsimp [bd]; linarith [min_le_right (Est.ε₀ / 2) (At.t / C), min_le_right (d_box / 2) (min (Est.ε₀ / 2) (At.t / C))])
  have hFaceBox (q : attachingRegion) :
      euc2ProdToEuc4 (a_exit + δ_out • q.1.2.1, R_out • q.1.1.1) ∈ childBAnnProdBox a d_box (1 + d_box) := by
    have hdist : dist b a = At.t := by
      dsimp [b]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, norm_eq_one_of_boundaryS1 z, mul_one]
    have hq := Metric.mem_ball.mp (hFace q.1.2.1 (mem_closedBall_zero_iff.mp q.1.2.2))
    refine ⟨_, ⟨mem_closedBall.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
    · linarith [dist_triangle (a_exit + δ_out • q.1.2.1) b a]
    · rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]; linarith
  let Sph' := cdx25B2_sphereV2_mono_body subset_union_left Sph_big'
  have hFixedSub : cdx25B2_seamFixedObs B t.1 Sph' ⊆ cdx25B2_seamFixedObs B t.1 Sph0 :=
    union_subset_union Subset.rfl hRange
  have hUsub' : cdx25B_nativeRetProduct (S1 := S1) t.1 (1 + 2 * Sph'.ε_punc) ⊆ U := by
    have hε0 : Sph'.ε_punc = Sph0.ε_punc := hε_eq
    rw [hε0]; exact hUsub
  refine ⟨Sph', A', U, d_box, Wtr, Ttr, Est, κ_min, η₀, At.t, a_exit, δ_out, R_out,
    hU, hUsub', hUcd, hUbij, hUinj,
    hdbox, hBoxSub, hBoxRoom, hBoxClear_fix.mono_right hFixedSub, hBoxClear_cor, hBoxClear_far,
    hBoxClear_forTor, hBoxAway,
    hW, hWsub, hTcd, hTbij, hTinj, hCompat, hSeam, fun v hv => ⟨(hJac v hv).2.2.1, (hJac v hv).2.2.2⟩,
    hκ0, hKappa, hη0, hη_ang, hη_δ, hη_κ1, hη_κ2,
    ht0, ht_hi, hδout, hRout1, hRbox, hRε, hRsrc, hFace, hFaceBox,
    fun q => (hAin q).trans (hAj_in q), hAout, hop.trans hAj_open, hcl.trans hAj_closed,
    Sph_big'.hFraming_disj_body.mono_right subset_union_right,
    hAj_cor.mono_left hcl, hAj_car.mono_left hcl, hAj_exact.mono_left hcl, hAj_sph.mono_left hcl,
    hAj_small.mono hcl⟩

end CorridorAvoidingBase

/-! ## Section 3: Low-Torus Final Leg `Box4` Complete Obstacle Clearance -/

section Box4Clearance

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

private lemma childBWire_box4_fixed_margin
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)
    (A : Cdx25B2RegularAnnulus M)
    (hACar : Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x))
    {Room : Set M} (hRoom : IsOpen Room)
    (hRoomSub : (S1.T (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).stage.toThickened.thickening ⊆ Room)
    {η₀ : ℝ} (hη0 : 0 < η₀) (hη_ang : η₀ < s31cMerTubeSeamAlpha - 2) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    let Z_noBase : Set M :=
      (⋃ y, (B.branch y).bodyEnv) ∪
      (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, (S1.T l.1).stage.toThickened.thickening) ∪
      (⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1}, (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D) ∪
      s2bLocalFillGropeUnion S1 ∪
      ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf ∪
        ⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) ∪
      stage3WhitneyObstacle P Qv.Q.S.F' ∪
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∪
      Set.range Sph.D_sph.disc.framing ∪
      A.F '' cdx25B_annulus
    ∃ e_foot : ℝ, 0 < e_foot ∧
      (∀ z ∈ cdx25B2_torusBox4D 2 s31cMerTubeSeamAlpha (1 / 8) 1 (1 + 2 * e_foot),
        z ∈ V.V_inj t ∧
        (S1.t t.1).torusMap t.2.1 z ∈ Room ∧
        (S1.t t.1).torusMap t.2.1 z ∉ Z_noBase) ∧
      (∀ z ∈ cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - η₀) (1 / 8) 1 (1 + 2 * e_foot),
        (S1.t t.1).torusMap t.2.1 z ∉ S1.B.swarmRetainedBase S1.ρ t.1) := by
  intro t Z_noBase
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hZ_cl : IsClosed Z_noBase := by
    have h1 := B.hBody_union_cl
    have h2 := ((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      fun l : {l : Qv.Q.S.κ // l ≠ t.1} => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed
    have h3 : IsClosed (⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1},
        (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun i =>
        (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((S1.t t.1).htor_cd i.1).continuousOn.mono ((S1.t t.1).htor_dom i.1))).isClosed
    have h4 := s2bLocalFillGropeUnion_isClosed S1
    have h5a : IsClosed ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf) :=
      (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar t.1).isEmbedding.continuous).isClosed
    have h5b : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) :=
      (Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed
    have h5 := h5a.union h5b
    have h6 := Qv.Q.S.isClosed_obstacleW
    have h7 : IsClosed (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
      simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]
      rw [Set.iUnion_union_distrib]
      exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
        (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
          fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
    have h8 := (isCompact_range Sph.D_sph.disc.framing.continuous).isClosed
    have h9 := (cdx25B_regular_annulus_compact A).isClosed
    exact (((((((h1.union h2).union h3).union h4).union h5).union h6).union h7).union h8).union h9
  have hFoot_sub_low : cdx25B2_torusBox4D 2 s31cMerTubeSeamAlpha (1 / 8) 0 1 ⊆
      cdxUltra25_lowDescentFoot s31cMerTubeSeamAngle :=
    childBWire_torusBox_subset_lowDescentFoot childBWire_seamAlpha_gt_two.le le_rfl
  have hFoot_sub_stage : (S1.t t.1).torusMap t.2.1 '' cdx25B2_torusBox4D 2 s31cMerTubeSeamAlpha (1 / 8) 0 1 ⊆
      (S1.T t.1).stage.toThickened.thickening := by
    rintro _ ⟨z, hz, rfl⟩
    exact S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, z, (hFoot_sub_low hz).1, rfl⟩)
  have hDisj_Z : Disjoint ((S1.t t.1).torusMap t.2.1 '' cdx25B2_torusBox4D 2 s31cMerTubeSeamAlpha (1 / 8) 0 1)
      Z_noBase := by
    have h1 : Disjoint _ (⋃ y, (B.branch y).bodyEnv) :=
      (cdx25B2_far_torus_foot_clear_body B t.1 t.2.1 childBWire_sin_seamAngle_gt_eighth).mono_left
        (Set.image_mono hFoot_sub_low)
    have h2 : Disjoint _ (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, (S1.T l.1).stage.toThickened.thickening) :=
      disjoint_iUnion_right.mpr fun l => (S1.stage1_pw (Ne.symm l.2)).mono_left hFoot_sub_stage
    have h3 : Disjoint _ (⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1},
        (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D) :=
      disjoint_iUnion_right.mpr fun i =>
        ((S1.t t.1).htor_pw (Ne.symm i.2)).mono_left
          (Set.image_mono (hFoot_sub_low.trans inter_subset_left))
    have h4 : Disjoint _ (s2bLocalFillGropeUnion S1) :=
      (s2b_stage1ParTorus_clear_localFillGrope S1 t.2.2).mono_left
        (Set.image_mono (hFoot_sub_low.trans inter_subset_left))
    have h5 : Disjoint _ ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf ∪
        ⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) :=
      ((S1.torus_own_collar t.1 t.2.1).mono_left
        (Set.image_mono (hFoot_sub_low.trans inter_subset_left))).union_right
        (disjoint_iUnion_right.mpr fun l =>
          (S1.torus_foreign_collar t.1 l.1 (Ne.symm l.2) t.2.1).mono_left
            (Set.image_mono (hFoot_sub_low.trans inter_subset_left)))
    have h6 : Disjoint _ (stage3WhitneyObstacle P Qv.Q.S.F') :=
      ((S1.T t.1).stage.toThickened.disjoint_K).mono_left hFoot_sub_stage
    have h7 : Disjoint _ (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
      disjoint_iUnion_right.mpr fun m =>
        ((sep.hM1_clear_stage1Tor m t.1 t.2.1).mono_right subset_union_right).mono_left
          (Set.image_mono (hFoot_sub_low.trans inter_subset_left))
    have h8 : Disjoint _ (Set.range Sph.D_sph.disc.framing) :=
      (Sph.hFraming_disj_stage1 t.1).symm.mono_left hFoot_sub_stage
    have h9 : Disjoint ((S1.t t.1).torusMap t.2.1 '' cdx25B2_torusBox4D 2 s31cMerTubeSeamAlpha (1 / 8) 0 1)
        (A.F '' cdx25B_annulus) := by
      have hStageSub : (S1.T t.1).stage.toThickened.thickening ⊆ cdxUltra25_directChildCarrierObs B x :=
        fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨t.1, h⟩))))
      exact (hACar.symm.mono_left hStageSub).mono_left hFoot_sub_stage
    exact (((((((h1.union_right h2).union_right h3).union_right h4).union_right h5).union_right h6).union_right h7).union_right h8).union_right h9
  let U1 : Set Euc4 := V.V_inj t ∩ (S1.t t.1).torusMap t.2.1 ⁻¹' (Room ∩ Z_noBaseᶜ)
  have hU1 : IsOpen U1 := (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (V.hVinj_dom t)).isOpen_inter_preimage
    (V.hVinj_open t) (hRoom.inter hZ_cl.isOpen_compl)
  have hSub1 : cdx25B2_torusBox4D 2 s31cMerTubeSeamAlpha (1 / 8) 0 1 ⊆ U1 := fun z hz =>
    ⟨V.hMod_Vinj t (hFoot_sub_low hz).1,
     hRoomSub (hFoot_sub_stage ⟨z, hz, rfl⟩),
     fun h => Set.disjoint_left.mp hDisj_Z ⟨z, hz, rfl⟩ h⟩
  obtain ⟨e1, he1, hThick1⟩ :=
    (cdx25B2_torusBox4D_compact 2 s31cMerTubeSeamAlpha (1 / 8) 0 1).exists_thickening_subset_open hU1 hSub1
  let U2 : Set Euc4 := (S1.t t.1).torusOpenDom t.2.1 ∩
    (S1.t t.1).torusMap t.2.1 ⁻¹' (S1.B.swarmRetainedBase S1.ρ t.1)ᶜ
  have hU2 : IsOpen U2 := ((S1.t t.1).htor_cd t.2.1).continuousOn.isOpen_inter_preimage
    ((S1.t t.1).htor_open t.2.1) (s2b_isCompact_swarmRetainedBase S1 t.1).isClosed.isOpen_compl
  have hSub2 : cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - η₀) (1 / 8) 0 1 ⊆ U2 := fun z hz =>
    ⟨(S1.t t.1).htor_dom t.2.1
      ((childBWire_torusBox_subset_lowDescentFoot (by linarith only [hη_ang]) (by linarith only [hη0])) hz).1,
     fun h => Set.disjoint_left.mp (childBWire_farFoot_clear_retainedBase t.1 t.2.1 hη0 hη_ang) ⟨z, hz, rfl⟩ h⟩
  obtain ⟨e2, he2, hThick2⟩ :=
    (cdx25B2_torusBox4D_compact 2 (s31cMerTubeSeamAlpha - η₀) (1 / 8) 0 1).exists_thickening_subset_open hU2 hSub2
  let e_foot : ℝ := min (min e1 e2) (1 / 8) / 4
  have he_foot : 0 < e_foot := by
    have : 0 < min (min e1 e2) (1 / 8) := lt_min (lt_min he1 he2) (by norm_num)
    dsimp only [e_foot]; linarith only [this]
  have hproj : ∀ {α_hi : ℝ} {z : Euc4},
      z ∈ cdx25B2_torusBox4D 2 α_hi (1 / 8) 1 (1 + 2 * e_foot) →
      ∃ z₀ ∈ cdx25B2_torusBox4D 2 α_hi (1 / 8) 0 1, dist z z₀ ≤ 2 * e_foot := by
    intro α_hi z hz
    obtain ⟨α, ψ, v, h2, hα, hψ, _, hv2, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    let Θ : BoundaryS1 := ⟨rotAngle2D α torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let Φ : BoundaryS1 := ⟨rotAngle2D ψ torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    obtain ⟨v₀, hv₀_le, hDist⟩ := r2b_torusThickMap_dist_v_proj (θ := Θ) (φ := Φ) he_foot.le hv2
    refine ⟨torusThickMap Θ.1 Φ.1 v₀, cdx25B2_torusBox4D_mem_iff.mpr
      ⟨α, ψ, v₀, h2, hα, hψ, norm_nonneg v₀, hv₀_le, rfl⟩, hDist.trans (by linarith only [he_foot])⟩
  refine ⟨e_foot, he_foot, ?_, ?_⟩
  · intro z hz
    obtain ⟨z₀, hz₀, hdist⟩ := hproj hz
    have hmem := hThick1 (Metric.mem_thickening_iff.mpr
      ⟨z₀, hz₀, hdist.trans_lt (by dsimp [e_foot]; linarith [min_le_left e1 e2, min_le_left (min e1 e2) (1 / 8 : ℝ)])⟩)
    exact ⟨hmem.1, hmem.2.1, hmem.2.2⟩
  · intro z hz
    obtain ⟨z₀, hz₀, hdist⟩ := hproj hz
    have hmem := hThick2 (Metric.mem_thickening_iff.mpr
      ⟨z₀, hz₀, hdist.trans_lt (by dsimp [e_foot]; linarith [min_le_right e1 e2, min_le_left (min e1 e2) (1 / 8 : ℝ)])⟩)
    exact hmem.2

/-- **Complete `Box4` Obstacle Clearance**:
For sufficiently small `e_seam` (with `L_push ≤ e_seam / (32 * Est.M_T)` and `δ_w ≤ e_seam / (32 * Est.M_T)`),
the entire final low-torus leg `Box4` of `04T` lies inside `torusOpenDom`, maps into `Room`, and clears
`cdxUltra25_directChildCarrierObs B x`, `Kobs ∪ Zexact`, `Set.range Sph.D_sph.disc.framing`, and
`A.F '' cdx25B_annulus`! -/
theorem childBWire_box4_clear_all_obs
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)
    (A : Cdx25B2RegularAnnulus M)
    {U : Set Euc4} {Room : Set M} {d_box : ℝ} {Wtr : Set Euc4} {Ttr : Euc4 → Euc4}
    (Est : Cdx25B2SeamEstimateData Ttr Wtr
      (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0])
      ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
        (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
        (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
          (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
          (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
            (s31cMerTubeSeamPt false)).1))
    {κ_min η₀ R_out : ℝ}
    (hUsub : cdx25B_nativeRetProduct (S1 := S1)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1 (1 + 2 * Sph.ε_punc) ⊆ U)
    (hUinj : InjOn ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
      (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)) U)
    (hRoom : IsOpen Room)
    (hRoomSub : (S1.T (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).stage.toThickened.thickening ⊆ Room)
    (hdbox : 0 < d_box)
    (hBoxRoom : (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
      (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1) ''
      childBAnnProdBox
        ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
          (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
          (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
            (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
              (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
              (s31cMerTubeSeamPt false)).1)
        d_box (1 + d_box) ⊆ Room)
    (hBoxClear : Disjoint
      ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1) ''
        childBAnnProdBox
          ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
            (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
              (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
              (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
                (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
                (s31cMerTubeSeamPt false)).1)
          d_box (1 + d_box))
      (cdx25B2_seamFixedObs B (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1 Sph))
    (hCompat : ∀ p ∈ Wtr, Ttr p ∈ U ∧
      (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1) (Ttr p) =
      (S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1
        (s31cMerTubeChart4D false p))
    (hκ0 : 0 < κ_min)
    (hKappa_le : ∀ (q v : Euc 2),
      q ∈ Metric.closedBall (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) Est.δ₀ →
      v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) →
      q 0 ≤ s31cMerTubeSeamAlpha →
      inner ℝ (euc4FstCLM (Ttr (euc2ProdToEuc4 (q, v))) -
        ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).u
          (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 +
          (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
            (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 •
            (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
              (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
              (s31cMerTubeSeamPt false)).1))
        (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).seamParam
          (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1).symm
          (s31cMerTubeSeamPt false)).1 ≤
        κ_min * (q 0 - s31cMerTubeSeamAlpha) +
          Est.M_T * (‖q - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ + max 0 (‖v‖ - 1)) *
            ‖q - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ +
          2 * Est.M_T * (max 0 (‖v‖ - 1)) ^ 2)
    (hη0 : 0 < η₀) (hη_ang : η₀ < s31cMerTubeSeamAlpha - 2) (hη_δ : η₀ ≤ Est.δ₀ / 2)
    (hη_κ1 : η₀ ≤ κ_min / (16 * Est.M_T))
    (hη_κ2 : η₀ ≤ (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).1
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).2.1 * κ_min / (32 * Est.M_T ^ 2))
    (hRout : 1 < R_out)
    (hAclosed : A.F '' cdx25B_annulus ⊆
      (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1) ''
        (U ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}))
    (hACar : Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x)) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    ∃ e_box4 : ℝ, 0 < e_box4 ∧
      ∀ {e_seam L_push r_end δ_w : ℝ},
        0 < e_seam → e_seam < e_box4 →
        0 < L_push → L_push ≤ e_seam / (32 * Est.M_T) →
        1 + (3 / 2 : ℝ) * e_seam ≤ r_end → r_end ≤ 1 + 2 * e_seam →
        0 < δ_w → δ_w ≤ e_seam / (32 * Est.M_T) → δ_w ≤ L_push / 8 →
        let Box4 := cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
          δ_w (1 + e_seam / 2) r_end
        Box4 ⊆ V.V_inj t ∧
        (S1.t t.1).torusMap t.2.1 '' Box4 ⊆ Room ∧
        Disjoint ((S1.t t.1).torusMap t.2.1 '' Box4) (cdxUltra25_directChildCarrierObs B x) ∧
        Disjoint ((S1.t t.1).torusMap t.2.1 '' Box4)
          (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
        Disjoint ((S1.t t.1).torusMap t.2.1 '' Box4) (Set.range Sph.D_sph.disc.framing) ∧
        Disjoint ((S1.t t.1).torusMap t.2.1 '' Box4) (A.F '' cdx25B_annulus) := by
  intro t
  let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
  let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z.1
  let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
  let F := (S1.B.base t.1).F (S1.ρ t.1)
  have hMT0 : 0 < Est.M_T := by linarith [Est.hM]
  have hδj0 : 0 < (S1.δ t.1).1 t.2.1 := (S1.C t.1).size_pos (S1.δ t.1) t.2.1
  obtain ⟨e_foot, he_foot, hFoot1, hFoot2⟩ :=
    childBWire_box4_fixed_margin B hFull hClear (probe := probe) x j Sph A hACar hRoom hRoomSub hη0 hη_ang
  -- Also ensure `s31cMerTubeChart4D false '' childBAnnProdBox p₀ d_dom (1 + d_dom)` lies in
  -- `(S1.t t.1).torusOpenDom t.2.1` and avoids foreign `torusMap i '' modelPuncturedTorus4D` (`i ≠ t.2.1`):
  let Z_forTor : Set M := ⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1},
    (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D
  have hZfor_cl : IsClosed Z_forTor :=
    isClosed_iUnion_of_finite fun i =>
      (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t t.1).htor_cd i.1).continuousOn.mono ((S1.t t.1).htor_dom i.1))).isClosed
  let U_sm : Set Euc4 := (s31cMerTubeChart4D false) ⁻¹'
    (V.V_inj t ∩ (S1.t t.1).torusMap t.2.1 ⁻¹' Z_forTorᶜ)
  have hUsm_open : IsOpen U_sm :=
    ((((S1.t t.1).htor_cd t.2.1).continuousOn.mono (V.hVinj_dom t)).isOpen_inter_preimage (V.hVinj_open t)
      hZfor_cl.isOpen_compl).preimage (s31cMerTubeChart4D_contDiff false).continuous
  have hSeam_Usm : euc2ProdToEuc4 '' ({p₀} ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U_sm := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hu' : u = p₀ := hu; subst u
    have hMem : s31cMerTubeChart4D false (euc2ProdToEuc4 (p₀, v)) ∈ modelPuncturedTorus4D := by
      rw [s31cMerTubeChart4D_apply]
      let Θ : BoundaryS1 := ⟨rotAngle2D s31cMerTubeSeamAlpha torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      let Φ : BoundaryS1 := ⟨rotAngle2D 0 torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      refine ⟨((Θ, Φ), ⟨v, hv⟩), ⟨?_, trivial⟩, rfl⟩
      change (1 / 16 : ℝ) ≤ ‖rotAngle2D s31cMerTubeSeamAlpha torusAntiE0 - torusBaseE0‖ ^ 2 + ‖Φ.1 - torusBaseE0‖ ^ 2
      rw [s31cMerTubeSeamAlpha_dist_sq]; nlinarith only [sq_nonneg ‖Φ.1 - torusBaseE0‖]
    refine ⟨V.hMod_Vinj t hMem, ?_⟩
    intro hfor; obtain ⟨i, hi⟩ := mem_iUnion.mp hfor
    exact Set.disjoint_left.mp ((S1.t t.1).htor_pw (Ne.symm i.2)) ⟨_, hMem, rfl⟩ hi
  obtain ⟨d_sm, hdsm, hBox_sm⟩ := cdx25B2_prod_box_subset_open p₀ hUsm_open hSeam_Usm
  let e_box4 : ℝ := min (min e_foot (min (d_sm / 4) (min (Est.δ₀ / 4) (Est.ε₀ / 4))))
    (min (min (d_box / 8) ((R_out - 1) / 4))
      (min (min (1 / (256 * Est.M_T)) (κ_min / (1024 * Est.M_T ^ 2)))
        (min (η₀ / 4) (1 / 16))))
  have he_box4 : 0 < e_box4 :=
    lt_min (lt_min he_foot (lt_min (by positivity) (lt_min (by positivity [Est.hδ]) (by positivity [Est.hε]))))
      (lt_min (lt_min (by positivity) (by linarith only [hRout]))
        (lt_min (lt_min (by positivity) (div_pos hκ0 (by positivity)))
          (lt_min (by positivity) (by norm_num))))
  refine ⟨e_box4, he_box4, ?_⟩
  intro e_seam L_push r_end δ_w he0 he_lt hLp0 hLp_le hr_lo hr_hi hδw0 hδw_le hδw_Lp Box4
  have he_foot' : e_seam < e_foot := he_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have he_dsm : e_seam < d_sm / 4 :=
    he_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he_δ0 : e_seam < Est.δ₀ / 4 :=
    he_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have he_ε0 : e_seam < Est.ε₀ / 4 :=
    he_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have he_dbox : e_seam < d_box / 8 :=
    he_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have he_Rout : e_seam < (R_out - 1) / 4 :=
    he_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have he_MT : e_seam < 1 / (256 * Est.M_T) :=
    he_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have he_κ : e_seam < κ_min / (1024 * Est.M_T ^ 2) :=
    he_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have he_η : e_seam < η₀ / 4 :=
    he_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have he_16 : e_seam < 1 / 16 :=
    he_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hMT1 : 1 ≤ Est.M_T := Est.hM
  have hδw_8 : δ_w ≤ 1 / 8 := by
    have : e_seam / (32 * Est.M_T) ≤ e_seam / 32 := by
      exact div_le_div_of_nonneg_left he0.le (by norm_num) (by linarith only [hMT1])
    linarith only [hδw_le, this, he_16]
  have hL_e : L_push ≤ e_seam / 32 := hLp_le.trans (div_le_div_of_nonneg_left he0.le (by norm_num) (by linarith only [hMT1]))
  have hδw_e : δ_w ≤ e_seam / 32 := hδw_le.trans (div_le_div_of_nonneg_left he0.le (by norm_num) (by linarith only [hMT1]))
  have hMT_e : Est.M_T * e_seam < 1 / 256 := by
    have h := (lt_div_iff₀ (show 0 < 256 * Est.M_T by positivity)).mp he_MT
    nlinarith only [h]
  have hMT2_e : Est.M_T ^ 2 * e_seam < κ_min / 1024 := by
    have h := (lt_div_iff₀ (show 0 < 1024 * Est.M_T ^ 2 by positivity)).mp he_κ
    nlinarith only [h]
  -- Helper: any point `s31cMerTubeChart4D false (q, v)` with `|α - α_seam| ≤ η₀`, `|ψ| ≤ δ_w`, `1 + e_seam/2 ≤ ‖v‖ ≤ r_end`
  -- lies in `Wtr`, satisfies `torusMap (chart (q, v)) = F (Ttr (q, v))`, and `Ttr (q, v) ∈ U`.
  have hNear_seam : ∀ {α ψ : ℝ} {v : Euc 2},
      |α - s31cMerTubeSeamAlpha| ≤ η₀ → |ψ| ≤ δ_w →
      1 + e_seam / 2 ≤ ‖v‖ → ‖v‖ ≤ r_end →
      let q : Euc 2 := WithLp.toLp 2 ![α, ψ]
      q ∈ Metric.closedBall p₀ Est.δ₀ ∧
      v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) ∧
      euc2ProdToEuc4 (q, v) ∈ Wtr ∧
      Ttr (euc2ProdToEuc4 (q, v)) ∈ U ∧
      (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (q, v))) = F (Ttr (euc2ProdToEuc4 (q, v))) ∧
      ‖q - p₀‖ ≤ |α - s31cMerTubeSeamAlpha| + δ_w := by
    intro α ψ v hα hψ hv1 hv2 q
    have hq_norm : ‖q - p₀‖ ≤ |α - s31cMerTubeSeamAlpha| + δ_w := by
      have hsq : ‖q - p₀‖ ^ 2 = (α - s31cMerTubeSeamAlpha) ^ 2 + ψ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [q, p₀, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          sub_zero, Real.norm_eq_abs, sq_abs]
      have hψsq : ψ ^ 2 ≤ δ_w ^ 2 := by nlinarith only [sq_abs ψ, hψ, abs_nonneg ψ, hδw0]
      nlinarith only [hsq, hψsq, sq_abs (α - s31cMerTubeSeamAlpha), abs_nonneg (α - s31cMerTubeSeamAlpha), hδw0, norm_nonneg (q - p₀)]
    have hq_mem : q ∈ Metric.closedBall p₀ Est.δ₀ :=
      mem_closedBall.mpr (by rw [dist_eq_norm]; linarith only [hq_norm, hα, hη_δ, hδw_e, he_δ0, Est.hδ])
    have hv_mem : v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) :=
      mem_closedBall_zero_iff.mpr (by linarith only [hv2, hr_hi, he_ε0, Est.hε])
    have hWmem : euc2ProdToEuc4 (q, v) ∈ Wtr :=
      Est.hBox (childBWire_prodBox_mono ⟨(q, v), ⟨hq_mem, hv_mem⟩, rfl⟩
        (by linarith [Est.hδ]) (by linarith [Est.hε]))
    exact ⟨hq_mem, hv_mem, hWmem, (hCompat _ hWmem).1, (hCompat _ hWmem).2.symm, hq_norm⟩
  -- Helper: Half 2 (`s31cMerTubeSeamAlpha ≤ α ≤ s31cMerTubeSeamAlpha + (5/4)*L_push + δ_w`) maps into `childBAnnProdBox a d_box (1+d_box)` and `U_sm`!
  have hHalf2 : ∀ {α ψ : ℝ} {v : Euc 2},
      s31cMerTubeSeamAlpha ≤ α → α ≤ s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w →
      |ψ| ≤ δ_w → 1 + e_seam / 2 ≤ ‖v‖ → ‖v‖ ≤ r_end →
      let z_pt := torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v
      let q : Euc 2 := WithLp.toLp 2 ![α, ψ]
      z_pt ∈ V.V_inj t ∧
      (S1.t t.1).torusMap t.2.1 z_pt = F (Ttr (euc2ProdToEuc4 (q, v))) ∧
      Ttr (euc2ProdToEuc4 (q, v)) ∈ childBAnnProdBox a d_box (1 + d_box) ∧
      Ttr (euc2ProdToEuc4 (q, v)) ∈ U ∧
      1 < ‖euc4SndCLM (Ttr (euc2ProdToEuc4 (q, v)))‖ ∧
      ‖euc4SndCLM (Ttr (euc2ProdToEuc4 (q, v)))‖ < R_out ∧
      (S1.t t.1).torusMap t.2.1 z_pt ∉ Z_forTor := by
    intro α ψ v hα1 hα2 hψ hv1 hv2 z_pt q
    have hα_abs : |α - s31cMerTubeSeamAlpha| ≤ (5 / 4 : ℝ) * L_push + δ_w :=
      abs_le.mpr ⟨by linarith only [hα1, hLp0, hδw0], by linarith only [hα2]⟩
    have hα_η : |α - s31cMerTubeSeamAlpha| ≤ η₀ := by linarith only [hα_abs, hL_e, hδw_e, he_η, hη0]
    obtain ⟨hq_mem, hv_mem, hWmem, hTU, hEqF, hq_norm⟩ := hNear_seam hα_η hψ hv1 hv2
    have hq_small : ‖q - p₀‖ ≤ e_seam / (16 * Est.M_T) := by
      have h1 : (5 / 4 : ℝ) * L_push + 2 * δ_w ≤ (3 / 2 : ℝ) * (e_seam / (32 * Est.M_T)) := by
        linarith only [hδw_Lp, hLp_le]
      have h2 : (3 / 2 : ℝ) * (e_seam / (32 * Est.M_T)) ≤ e_seam / (16 * Est.M_T) := by
        have hpos : 0 < e_seam / (32 * Est.M_T) := by positivity
        have heq : e_seam / (16 * Est.M_T) = 2 * (e_seam / (32 * Est.M_T)) := by ring
        linarith only [hpos, heq]
      linarith only [hq_norm, hα_abs, h1, h2]
    have hq_dsm : ‖q - p₀‖ ≤ d_sm := by
      have : e_seam / (16 * Est.M_T) ≤ e_seam := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hMT1, he0]
      linarith only [hq_small, this, he_dsm, hdsm]
    have hv_dsm : ‖v‖ ≤ 1 + d_sm := by linarith only [hv2, hr_hi, he_dsm, hdsm]
    have hUsm_mem : euc2ProdToEuc4 (q, v) ∈ U_sm :=
      hBox_sm ⟨(q, v), ⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact hq_dsm), mem_closedBall_zero_iff.mpr hv_dsm⟩, rfl⟩
    have hChart_eq : s31cMerTubeChart4D false (euc2ProdToEuc4 (q, v)) = z_pt := by
      rw [s31cMerTubeChart4D_apply]; rfl
    have hTay := Est.hTaylor q hq_mem v hv_mem
    have hmax_le : max 0 (‖v‖ - 1) ≤ 2 * e_seam := max_le (by linarith only [he0]) (by linarith only [hv2, hr_hi])
    have hErr : 2 * Est.M_T * (‖q - p₀‖ + (max 0 (‖v‖ - 1)) ^ 2) ≤ e_seam / 4 := by
      have h1 : 2 * Est.M_T * ‖q - p₀‖ ≤ e_seam / 8 := by
        have h' := (le_div_iff₀ (show 0 < 16 * Est.M_T by positivity)).mp hq_small
        nlinarith only [h']
      have h2 : 2 * Est.M_T * (max 0 (‖v‖ - 1)) ^ 2 ≤ e_seam / 16 := by
        have hsq : (max 0 (‖v‖ - 1)) ^ 2 ≤ 4 * e_seam ^ 2 := by
          nlinarith only [hmax_le, le_max_left (0 : ℝ) (‖v‖ - 1), he0]
        nlinarith only [hsq, hMT_e, he0, hMT0]
      have hdist : 2 * Est.M_T * (‖q - p₀‖ + (max 0 (‖v‖ - 1)) ^ 2) =
          2 * Est.M_T * ‖q - p₀‖ + 2 * Est.M_T * (max 0 (‖v‖ - 1)) ^ 2 := by ring
      linarith only [h1, h2, hdist, he0]
    have hFst_le : ‖euc4FstCLM (Ttr (euc2ProdToEuc4 (q, v))) - a‖ ≤ d_box :=
      hTay.2.2.1.trans (hErr.trans (by linarith only [he_dbox, hdbox]))
    have hSnd_lo : 1 < ‖euc4SndCLM (Ttr (euc2ProdToEuc4 (q, v)))‖ := by
      have htri := norm_sub_norm_le v (euc4SndCLM (Ttr (euc2ProdToEuc4 (q, v))))
      rw [norm_sub_rev] at htri
      linarith only [htri, hTay.2.2.2, hErr, hv1, he0]
    have hSnd_hi : ‖euc4SndCLM (Ttr (euc2ProdToEuc4 (q, v)))‖ ≤ 1 + 3 * e_seam := by
      have htri := norm_add_le (euc4SndCLM (Ttr (euc2ProdToEuc4 (q, v))) - v) v
      rw [sub_add_cancel] at htri
      linarith only [htri, hTay.2.2.2, hErr, hv2, hr_hi, he0]
    have hInBox : Ttr (euc2ProdToEuc4 (q, v)) ∈ childBAnnProdBox a d_box (1 + d_box) := by
      refine ⟨euc4ToEuc2Prod (Ttr (euc2ProdToEuc4 (q, v))), ⟨?_, ?_⟩, euc2ProdToEuc4_euc4ToEuc2Prod _⟩
      · exact mem_closedBall.mpr (by rw [dist_eq_norm]; exact hFst_le)
      · exact mem_closedBall_zero_iff.mpr (by change ‖euc4SndCLM _‖ ≤ _; linarith only [hSnd_hi, he_dbox, hdbox])
    exact ⟨hChart_eq ▸ hUsm_mem.1, by rwa [← hChart_eq], hInBox, hTU, hSnd_lo,
      by linarith only [hSnd_hi, he_Rout, hRout], by rw [← hChart_eq]; exact hUsm_mem.2⟩
  -- Helper: own `torusMap t.2.1 '' modelPuncturedTorus4D` is cleared by `1 < ‖v‖ < 2` and `htor_inj`:
  have hClear_ownTor : ∀ z ∈ Box4, z ∈ V.V_inj t →
      (S1.t t.1).torusMap t.2.1 z ∉ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D := by
    intro z hz hzdom ⟨w, hw, hEq⟩
    have hzw := V.hVinj_inj t (V.hMod_Vinj t hw) hzdom hEq
    rw [hzw] at hw
    obtain ⟨α, ψ, v, _, _, _, hv1, hv2, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    rcases hw with ⟨⟨⟨θ₀, φ₀⟩, w₀⟩, _, hEq'⟩
    have hv2' (i' : Fin 2) : |v i'| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i').trans_lt (by linarith only [hv2, hr_hi, he_16])
    have hI1 := (torusThickInv_leftInverse_open
      (θ := rotAngle2D α torusAntiE0) (φ := rotAngle2D ψ torusBaseE0)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hv2' 0) (hv2' 1)).2.2.1
    have hI2 := (torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ₀)
      (norm_eq_one_of_boundaryS1 φ₀) (mem_closedBall_zero_iff.mp w₀.2)).2.2
    change torusThickMap θ₀.1 φ₀.1 w₀.1 = torusThickMap _ _ v at hEq'
    rw [hEq', hI1] at hI2
    have hw1 : ‖w₀.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w₀.2
    rw [← hI2] at hw1; linarith only [hw1, hv1, he0]
  -- Helper: own `S1.B.swarmRetainedBase S1.ρ t.1` is cleared on ALL of `Box4` by the 3-case partition!
  have hClear_ownBase : ∀ z ∈ Box4, (S1.t t.1).torusMap t.2.1 z ∉ S1.B.swarmRetainedBase S1.ρ t.1 := by
    intro z hz hRetMem
    obtain ⟨α, ψ, v, h2, hα, hψ, hv1, hv2, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    have hRet_U : ∀ y ∈ S1.B.swarmRetainedBase S1.ρ t.1,
        ∃ u' v' : Euc 2, ‖u'‖ ≤ 1 ∧ (∀ l, (S1.δ t.1).1 l ≤ ‖u' - (S1.C t.1).u l‖) ∧
          ‖v'‖ ≤ 1 ∧ euc2ProdToEuc4 (u', v') ∈ U ∧ F (euc2ProdToEuc4 (u', v')) = y := by
      rintro y ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p.1.1, p.2.1, mem_closedBall_zero_iff.mp p.1.2, hp, mem_closedBall_zero_iff.mp p.2.2, ?_, rfl⟩
      exact hUsub ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩,
        mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp p.2.2, Sph.hε_pos])⟩, rfl⟩
    by_cases hC1 : α ≤ s31cMerTubeSeamAlpha - η₀
    · -- Case C: `2 ≤ α ≤ α_seam - η₀` → compact foot margin `hFoot2`!
      exact hFoot2 _ (cdx25B2_torusBox4D_mem_iff.mpr
        ⟨α, ψ, v, h2, hC1, hψ.trans hδw_8, by linarith only [hv1, he0], by linarith only [hv2, hr_hi, he_foot'], rfl⟩) hRetMem
    · push Not at hC1
      by_cases hC2 : α ≤ s31cMerTubeSeamAlpha - e_seam / (8 * Est.M_T)
      · -- Case B: `α_seam - η₀ < α ≤ α_seam - e_seam / (8 * M_T)` → `‖Ttr_1 - u_j‖ < δ_j`!
        let s_α : ℝ := s31cMerTubeSeamAlpha - α
        have hsα_lo : e_seam / (8 * Est.M_T) ≤ s_α := by dsimp [s_α]; linarith only [hC2]
        have hsα_hi : s_α ≤ η₀ := by dsimp [s_α]; linarith only [hC1]
        have hsα_pos : 0 < s_α := lt_of_lt_of_le (div_pos he0 (by positivity)) hsα_lo
        have hα_abs : |α - s31cMerTubeSeamAlpha| ≤ η₀ :=
          abs_le.mpr ⟨by linarith only [hC1], by linarith only [hC2, div_pos he0 (show 0 < 8 * Est.M_T by positivity), hη0]⟩
        obtain ⟨hq_mem, hv_mem, _, hTU, hEqF, hq_norm⟩ := hNear_seam hα_abs hψ hv1 hv2
        let q : Euc 2 := WithLp.toLp 2 ![α, ψ]
        have hChart_eq : s31cMerTubeChart4D false (euc2ProdToEuc4 (q, v)) =
            torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v := by
          rw [s31cMerTubeChart4D_apply]; rfl
        rw [← hChart_eq, hEqF] at hRetMem
        obtain ⟨u', v', _, hu'_ret, _, hU', hEq'⟩ := hRet_U _ hRetMem
        have hEqT : Ttr (euc2ProdToEuc4 (q, v)) = euc2ProdToEuc4 (u', v') := hUinj hTU hU' hEq'.symm
        have hu'_eq : u' = euc4FstCLM (Ttr (euc2ProdToEuc4 (q, v))) := by
          rw [hEqT]; exact (childBAnn_euc4Fst_mk u' v').symm
        have hδw_sα : δ_w ≤ s_α / 4 := by
          have hdiv : e_seam / (32 * Est.M_T) = (e_seam / (8 * Est.M_T)) / 4 := by ring
          linarith only [hδw_le, hsα_lo, hdiv]
        have hq_sα : ‖q - p₀‖ ≤ (5 / 4 : ℝ) * s_α := by
          have h1 : |α - s31cMerTubeSeamAlpha| = s_α := by
            have heq : α - s31cMerTubeSeamAlpha = -s_α := by dsimp [s_α]; ring
            rw [heq, abs_neg, abs_of_pos hsα_pos]
          linarith only [hq_norm, h1, hδw_sα]
        have hmax_le : max 0 (‖v‖ - 1) ≤ 2 * e_seam := max_le (by linarith only [he0]) (by linarith only [hv2, hr_hi])
        have hInn := hKappa_le q v hq_mem hv_mem (by change α ≤ _; dsimp [s_α] at hsα_pos; linarith only [hsα_pos])
        have hInn_neg : inner ℝ (euc4FstCLM (Ttr (euc2ProdToEuc4 (q, v))) - a) z.1 ≤ -(κ_min / 2) * s_α := by
          have ht1 : Est.M_T * ‖q - p₀‖ ^ 2 ≤ (5 / 32 : ℝ) * (κ_min * s_α) := by
            have h1 : Est.M_T * s_α ≤ κ_min / 16 := by
              have h' := (le_div_iff₀ (show 0 < 16 * Est.M_T by positivity)).mp (hsα_hi.trans hη_κ1)
              nlinarith only [h']
            have h2 : ‖q - p₀‖ ^ 2 ≤ (25 / 16 : ℝ) * s_α ^ 2 := by nlinarith only [hq_sα, norm_nonneg (q - p₀), hsα_pos]
            nlinarith only [h1, h2, hMT0, hsα_pos]
          have ht2 : Est.M_T * max 0 (‖v‖ - 1) * ‖q - p₀‖ ≤ (1 / 64 : ℝ) * (κ_min * s_α) := by
            have h1 : Est.M_T * (2 * e_seam) ≤ κ_min / 512 := by
              have hMT_sq : Est.M_T ≤ Est.M_T ^ 2 := by nlinarith only [hMT1]
              have h2 : Est.M_T * e_seam ≤ Est.M_T ^ 2 * e_seam := mul_le_mul_of_nonneg_right hMT_sq he0.le
              nlinarith only [h2, hMT2_e]
            have h2 : max 0 (‖v‖ - 1) * ‖q - p₀‖ ≤ (2 * e_seam) * ((5 / 4 : ℝ) * s_α) :=
              mul_le_mul hmax_le hq_sα (norm_nonneg _) (by linarith only [he0])
            calc Est.M_T * max 0 (‖v‖ - 1) * ‖q - p₀‖
                = Est.M_T * (max 0 (‖v‖ - 1) * ‖q - p₀‖) := by ring
              _ ≤ Est.M_T * ((2 * e_seam) * ((5 / 4 : ℝ) * s_α)) := mul_le_mul_of_nonneg_left h2 hMT0.le
              _ = (Est.M_T * (2 * e_seam)) * ((5 / 4 : ℝ) * s_α) := by ring
              _ ≤ (κ_min / 512) * ((5 / 4 : ℝ) * s_α) := mul_le_mul_of_nonneg_right h1 (by positivity)
              _ ≤ (1 / 64 : ℝ) * (κ_min * s_α) := by nlinarith only [hκ0, hsα_pos]
          have ht3 : 2 * Est.M_T * (max 0 (‖v‖ - 1)) ^ 2 ≤ (1 / 16 : ℝ) * (κ_min * s_α) := by
            have hsq : (max 0 (‖v‖ - 1)) ^ 2 ≤ 4 * e_seam ^ 2 := by
              nlinarith only [hmax_le, le_max_left (0 : ℝ) (‖v‖ - 1), he0]
            have h1 : 8 * Est.M_T * e_seam ^ 2 ≤ (κ_min / 16) * (e_seam / (8 * Est.M_T)) := by
              rw [mul_div_assoc', le_div_iff₀ (show 0 < 8 * Est.M_T by positivity)]
              nlinarith only [hMT2_e, he0]
            nlinarith only [hsq, h1, hMT0, hsα_lo, hκ0]
          have hq0 : q 0 - s31cMerTubeSeamAlpha = -s_α := by change α - _ = _; dsimp [s_α]; ring
          rw [hq0] at hInn
          have hκs : κ_min * (-s_α) = -(κ_min * s_α) := by ring
          have hgoal : -(κ_min / 2) * s_α = -(1 / 2 : ℝ) * (κ_min * s_α) := by ring
          rw [hκs] at hInn
          rw [hgoal]
          have hsplit : Est.M_T * (‖q - p₀‖ + max 0 (‖v‖ - 1)) * ‖q - p₀‖ =
              Est.M_T * ‖q - p₀‖ ^ 2 + Est.M_T * max 0 (‖v‖ - 1) * ‖q - p₀‖ := by ring
          have hκs_pos : 0 < κ_min * s_α := mul_pos hκ0 hsα_pos
          linarith only [hInn, ht1, ht2, ht3, hsplit, hκs_pos]
        have hFst_bd : ‖euc4FstCLM (Ttr (euc2ProdToEuc4 (q, v))) - a‖ ≤ 3 * Est.M_T * s_α := by
          have hT := (Est.hTaylor q hq_mem v hv_mem).2.2.1
          have hsq : (max 0 (‖v‖ - 1)) ^ 2 ≤ s_α / 4 := by
            have h1 : (max 0 (‖v‖ - 1)) ^ 2 ≤ 4 * e_seam ^ 2 := by
              nlinarith only [hmax_le, le_max_left (0 : ℝ) (‖v‖ - 1), he0]
            have h2 : 4 * e_seam ^ 2 ≤ (e_seam / (8 * Est.M_T)) / 4 := by
              rw [div_div, le_div_iff₀ (show 0 < 8 * Est.M_T * 4 by positivity)]
              nlinarith only [hMT_e, he0]
            linarith only [h1, h2, hsα_lo]
          nlinarith only [hT, hq_sα, hsq, hMT0]
        have hNorm_lt : ‖u' - (S1.C t.1).u t.2.1‖ ^ 2 < ((S1.δ t.1).1 t.2.1) ^ 2 := by
          have hdec : u' - (S1.C t.1).u t.2.1 =
              (euc4FstCLM (Ttr (euc2ProdToEuc4 (q, v))) - a) + (S1.δ t.1).1 t.2.1 • z.1 := by
            rw [hu'_eq]; dsimp [a]; abel
          rw [hdec, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hδj0.le,
            norm_eq_one_of_boundaryS1 z, mul_one, inner_smul_right]
          have hsq_bd : ‖euc4FstCLM (Ttr (euc2ProdToEuc4 (q, v))) - a‖ ^ 2 ≤
              (9 / 32 : ℝ) * (S1.δ t.1).1 t.2.1 * κ_min * s_α := by
            have h1 : ‖euc4FstCLM (Ttr (euc2ProdToEuc4 (q, v))) - a‖ ^ 2 ≤ 9 * Est.M_T ^ 2 * s_α ^ 2 := by
              nlinarith only [hFst_bd, norm_nonneg (euc4FstCLM (Ttr (euc2ProdToEuc4 (q, v))) - a), hMT0, hsα_pos]
            have h2 : Est.M_T ^ 2 * s_α ≤ (S1.δ t.1).1 t.2.1 * κ_min / 32 := by
              have h' := (le_div_iff₀ (show 0 < 32 * Est.M_T ^ 2 by positivity)).mp (hsα_hi.trans hη_κ2)
              nlinarith only [h']
            nlinarith only [h1, h2, hsα_pos]
          have hmul := mul_le_mul_of_nonneg_left hInn_neg (by linarith only [hδj0] : (0 : ℝ) ≤ 2 * (S1.δ t.1).1 t.2.1)
          have hpos : 0 < (S1.δ t.1).1 t.2.1 * κ_min * s_α := by positivity
          linarith only [hsq_bd, hmul, hpos]
        have hge := hu'_ret t.2.1
        nlinarith only [hNorm_lt, hge, hδj0]
      · -- Case A: `α_seam - e_seam / (8 * M_T) < α ≤ α_seam + (5/4)*L_push + δ_w` → `‖Ttr_2‖ > 1`!
        push Not at hC2
        have hα_abs : |α - s31cMerTubeSeamAlpha| ≤ e_seam / (8 * Est.M_T) := by
          have hdiv : (5 / 4 : ℝ) * (e_seam / (32 * Est.M_T)) + e_seam / (32 * Est.M_T) ≤ e_seam / (8 * Est.M_T) := by
            have hpos : 0 < e_seam / (32 * Est.M_T) := by positivity
            have heq : e_seam / (8 * Est.M_T) = 4 * (e_seam / (32 * Est.M_T)) := by ring
            linarith only [hpos, heq]
          exact abs_le.mpr ⟨by linarith only [hC2], by linarith only [hα, hLp_le, hδw_le, hdiv]⟩
        have hα_η : |α - s31cMerTubeSeamAlpha| ≤ η₀ := by
          have : e_seam / (8 * Est.M_T) ≤ e_seam := by
            rw [div_le_iff₀ (by positivity)]; nlinarith only [hMT1, he0]
          linarith only [hα_abs, this, he_η, hη0]
        obtain ⟨hq_mem, hv_mem, _, hTU, hEqF, hq_norm⟩ := hNear_seam hα_η hψ hv1 hv2
        let q : Euc 2 := WithLp.toLp 2 ![α, ψ]
        have hChart_eq : s31cMerTubeChart4D false (euc2ProdToEuc4 (q, v)) =
            torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v := by
          rw [s31cMerTubeChart4D_apply]; rfl
        rw [← hChart_eq, hEqF] at hRetMem
        obtain ⟨u', v', _, _, hv'_le, hU', hEq'⟩ := hRet_U _ hRetMem
        have hEqT : Ttr (euc2ProdToEuc4 (q, v)) = euc2ProdToEuc4 (u', v') := hUinj hTU hU' hEq'.symm
        have hv'_eq : v' = euc4SndCLM (Ttr (euc2ProdToEuc4 (q, v))) := by
          rw [hEqT]; exact (childBAnn_euc4Snd_mk u' v').symm
        have hTay := (Est.hTaylor q hq_mem v hv_mem).2.2.2
        have hmax_le : max 0 (‖v‖ - 1) ≤ 2 * e_seam := max_le (by linarith only [he0]) (by linarith only [hv2, hr_hi])
        have hErr : 2 * Est.M_T * (‖q - p₀‖ + (max 0 (‖v‖ - 1)) ^ 2) < e_seam / 2 := by
          have h1 : 2 * Est.M_T * ‖q - p₀‖ ≤ (5 / 16 : ℝ) * e_seam := by
            have hq' : ‖q - p₀‖ ≤ (5 / 32 : ℝ) * (e_seam / Est.M_T) := by
              have hdiv : e_seam / (8 * Est.M_T) + e_seam / (32 * Est.M_T) = (5 / 32 : ℝ) * (e_seam / Est.M_T) := by
                field_simp [hMT0.ne']; ring
              linarith only [hq_norm, hα_abs, hδw_le, hdiv]
            have h' := mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ 2 * Est.M_T)
            have hsimp : 2 * Est.M_T * ((5 / 32 : ℝ) * (e_seam / Est.M_T)) = (5 / 16 : ℝ) * e_seam := by
              field_simp [hMT0.ne']; ring
            linarith only [h', hsimp]
          have h2 : 2 * Est.M_T * (max 0 (‖v‖ - 1)) ^ 2 < e_seam / 16 := by
            have hsq : (max 0 (‖v‖ - 1)) ^ 2 ≤ 4 * e_seam ^ 2 := by
              nlinarith only [hmax_le, le_max_left (0 : ℝ) (‖v‖ - 1), he0]
            nlinarith only [hsq, hMT_e, he0, hMT0]
          have hdist : 2 * Est.M_T * (‖q - p₀‖ + (max 0 (‖v‖ - 1)) ^ 2) =
              2 * Est.M_T * ‖q - p₀‖ + 2 * Est.M_T * (max 0 (‖v‖ - 1)) ^ 2 := by ring
          linarith only [h1, h2, hdist, he0]
        have htri : ‖v‖ - ‖v'‖ ≤ ‖euc4SndCLM (Ttr (euc2ProdToEuc4 (q, v))) - v‖ := by
          rw [hv'_eq, norm_sub_rev]; exact norm_sub_norm_le v _
        linarith only [htri, hTay, hErr, hv1, hv'_le]
  -- Now combine Half 1 (`2 ≤ α ≤ α_seam`) and Half 2 (`α_seam ≤ α ≤ α_seam + (5/4)*L_push + δ_w`) for all 6 conclusions!
  have hDom : Box4 ⊆ V.V_inj t := by
    intro z hz
    obtain ⟨α, ψ, v, h2, hα, hψ, hv1, hv2, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    by_cases hle : α ≤ s31cMerTubeSeamAlpha
    · exact (hFoot1 _ (cdx25B2_torusBox4D_mem_iff.mpr
        ⟨α, ψ, v, h2, hle, hψ.trans hδw_8, by linarith only [hv1, he0], by linarith only [hv2, hr_hi, he_foot'], rfl⟩)).1
    · exact (hHalf2 (le_of_not_ge hle) hα hψ hv1 hv2).1
  have hRm : (S1.t t.1).torusMap t.2.1 '' Box4 ⊆ Room := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨α, ψ, v, h2, hα, hψ, hv1, hv2, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    by_cases hle : α ≤ s31cMerTubeSeamAlpha
    · exact (hFoot1 _ (cdx25B2_torusBox4D_mem_iff.mpr
        ⟨α, ψ, v, h2, hle, hψ.trans hδw_8, by linarith only [hv1, he0], by linarith only [hv2, hr_hi, he_foot'], rfl⟩)).2.1
    · have h2' := hHalf2 (le_of_not_ge hle) hα hψ hv1 hv2
      rw [h2'.2.1]; exact hBoxRoom ⟨_, h2'.2.2.1, rfl⟩
  have hNot_noBase : ∀ z ∈ Box4,
      (S1.t t.1).torusMap t.2.1 z ∉
        ((⋃ y, (B.branch y).bodyEnv) ∪
         (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, (S1.T l.1).stage.toThickened.thickening) ∪
         (⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1}, (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D) ∪
         s2bLocalFillGropeUnion S1 ∪
         ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf ∪
          ⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) ∪
         stage3WhitneyObstacle P Qv.Q.S.F' ∪
         (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∪
         Set.range Sph.D_sph.disc.framing ∪
         A.F '' cdx25B_annulus) := by
    intro z hz hbad
    obtain ⟨α, ψ, v, h2, hα, hψ, hv1, hv2, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    by_cases hle : α ≤ s31cMerTubeSeamAlpha
    · exact (hFoot1 _ (cdx25B2_torusBox4D_mem_iff.mpr
        ⟨α, ψ, v, h2, hle, hψ.trans hδw_8, by linarith only [hv1, he0], by linarith only [hv2, hr_hi, he_foot'], rfl⟩)).2.2 hbad
    · have h2' := hHalf2 (le_of_not_ge hle) hα hψ hv1 hv2
      have hFx_clear := fun h => Set.disjoint_left.mp hBoxClear ⟨_, h2'.2.2.1, rfl⟩ h
      rcases hbad with ((((((((hBody | hForSt) | hForTor) | hLoc) | hCol) | hKobs) | hEx) | hSph) | hA)
      · rw [h2'.2.1] at hBody
        exact hFx_clear (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hBody)))))))
      · rw [h2'.2.1] at hForSt
        exact hFx_clear (Or.inl (Or.inr hForSt))
      · exact h2'.2.2.2.2.2.2 hForTor
      · rw [h2'.2.1] at hLoc
        exact hFx_clear (Or.inl (Or.inl (Or.inr (Or.inl hLoc))))
      · rw [h2'.2.1] at hCol
        rcases hCol with hOwnCol | hForCol
        · exact hFx_clear (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hOwnCol)))))
        · exact hFx_clear (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hForCol)))))
      · rw [h2'.2.1] at hKobs
        exact hFx_clear (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hKobs)))))))
      · rw [h2'.2.1] at hEx
        obtain ⟨m, hm⟩ := mem_iUnion.mp hEx
        rw [cdx25B2_exactDualCore_eq (sep := sep)] at hm
        rcases hm with hns | hmb
        · by_cases hmt : m = t.1
          · subst m
            exact hFx_clear (Or.inl (Or.inl (Or.inl (Or.inr hns))))
          · exact hFx_clear (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hmt⟩, hns⟩))))))
        · exact hFx_clear (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr hmb⟩)))))))
      · rw [h2'.2.1] at hSph
        exact hFx_clear (Or.inr hSph)
      · rw [h2'.2.1] at hA
        obtain ⟨p_a, hp_a, hEqA⟩ := hAclosed hA
        have hEqT := hUinj h2'.2.2.2.1 hp_a.1 hEqA.symm
        have hlt := h2'.2.2.2.2.2.1
        rw [hEqT] at hlt
        exact not_lt_of_ge hp_a.2 hlt
  refine ⟨hDom, hRm, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hCar
    have hnb := hNot_noBase z hz
    unfold cdxUltra25_directChildCarrierObs at hCar
    rcases hCar with ((((hBody | hSt) | hLoc) | hOwnC) | hForC)
    · exact hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hBody))))))))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hSt
      by_cases hlt : l = t.1
      · subst l
        rw [S1.stage1_thickening_eq t.1] at hl
        rcases hl with hBase | hTors
        · exact hClear_ownBase z hz hBase
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hTors
          by_cases hit : i = t.2.1
          · subst i; exact hClear_ownTor z hz (hDom hz) hi
          · exact hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hit⟩, hi⟩))))))))
      · exact hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlt⟩, hl⟩)))))))))
    · exact hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hLoc))))))
    · by_cases hxt : x.1 = t.1
      · rw [hxt] at hOwnC
        exact hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl hOwnC))))))
      · exact hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr
          (mem_iUnion.mpr ⟨⟨x.1, hxt⟩, Set.image_subset_range _ _ hOwnC⟩)))))))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hForC
      by_cases hlt : l.1 = t.1
      · rw [hlt] at hl
        rcases s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 t.1 hl with hHalf | hRet
        · exact hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl hHalf))))))
        · exact hClear_ownBase z hz hRet
      · exact hnb (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨l.1, hlt⟩, hl⟩)))))))
  · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ (hK | hE)
    · exact hNot_noBase z hz (Or.inl (Or.inl (Or.inl (Or.inr hK))))
    · exact hNot_noBase z hz (Or.inl (Or.inl (Or.inr hE)))
  · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hS
    exact hNot_noBase z hz (Or.inl (Or.inr hS))
  · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hA
    exact hNot_noBase z hz (Or.inr hA)

end Box4Clearance

/-! ## Section 4: Thinned Wide Exit with Explicit Top-Adapter Smallness Bounds -/

section ThinnedExitForConnector

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- Wraps `cdx25B_wide_exit_clear_sphere` and `cdxUltra25_relative_regularMeridianThin` with
`σ := min d (4 * δ_desc)` so the resulting regular exit annulus `E` matches `04T`'s outer boundary
(after `cdxUltra25_radialTaperTwist`) AND stays inside `(cdxUltra25_widePlanTEnd ∘ meridianExitAnnulusModel d) '' cdx25B_annulus`! -/
theorem childBWire_actual_thinned_exit_for_connector
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g) {δ_desc : ℝ} (hδdesc : 0 < δ_desc)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_disj : Disjoint (Set.range ((B.branch x).bB j).map) Z_extra)
    (hWideV_full : cdxUltra25_widePinchedA
      (W.old.τ_star ⟨x, (B.branch x).puncEquiv j⟩)
      (W.old.φ_star ⟨x, (B.branch x).puncEquiv j⟩)
      (W.old.s_star ⟨x, (B.branch x).puncEquiv j⟩)
      (W.old.ε_s ⟨x, (B.branch x).puncEquiv j⟩)
      (W.old.ε_t0 ⟨x, (B.branch x).puncEquiv j⟩)
      (W.old.ε_t1 ⟨x, (B.branch x).puncEquiv j⟩)
      (GN.glued ⟨x, (B.branch x).puncEquiv j⟩).sgnV1 '' swarmFullThickTorus4D ⊆
      V.V_inj (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1)) :
    let p : S2BPuncIdx Sel := ⟨x, (B.branch x).puncEquiv j⟩
    ∃ (d σ : ℝ) (E : Cdx25B2RegularAnnulus M),
      0 < d ∧ d ≤ 1 / 16 ∧ 0 < σ ∧ σ ≤ 1 ∧
      W.old.ε_t1 p * (1 + (5 / 4 : ℝ) * d) * (σ / 8) < δ_desc ∧
      σ / 8 < δ_desc ∧
      (σ / 8) ^ 2 / 2 < d / 16 ∧
      (∀ q : attachingRegion, E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((B.branch x).bB j).map q) ∧
      (∀ q : attachingRegion, E.F (handleToEuc4 q.1) =
        cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
          (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
            q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
      E.F '' cdx25B_annulus ⊆
        (cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1 ∘
          cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus ∧
      (cdxUltra25_widePinchedA (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
        (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) (GN.glued p).sgnV1 ∘
        cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus ⊆
        V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) ∧
      Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (E.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (E.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) ∧
      Disjoint (E.F '' cdx25B_annulus) Z_extra ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E.F '' cdx25B_annulus) := by
  intro p
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
  let F_mod := cdxUltra25_widePinchedA (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
    (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) (GN.glued p).sgnV1
  obtain ⟨d0, hd0, hd0', hOpen0, hClear0, hSphere0, hSmall0⟩ :=
    cdx25B_wide_exit_clear_sphere B x j Sph
  have hSeam (q : attachingRegion) : F (torusBasisBMap q) = ((B.branch x).bB j).map q := by
    rw [(B.branch x).hbB_eq j q]
    exact ((GN.glued p).hbasisB_eq (B.branch x).hρx0
      (((B.branch x).hρx_le j).trans (GN.hρcap_le_max p)) q).symm
  have hClearZ : Disjoint (Set.range (F ∘ torusBasisBMap)) Z_extra := by
    refine hZ_disj.mono_left ?_
    rintro _ ⟨q, rfl⟩; exact ⟨q, (hSeam q).symm⟩
  obtain ⟨eZ, heZ, _, hAvoidZ⟩ := cdxUltra25_wide_framed_exit_shrink_closed F
    (W.regular p (GN.glued p).sgnV1).1.continuousOn Z_extra hZ_cl hClearZ
  have hClearV : Disjoint (Set.range (F_mod ∘ torusBasisBMap)) (V.V_inj t)ᶜ := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ hnot
    exact hnot (hWideV_full ⟨torusBasisBMap q,
      ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0, q.1.1.1,
        rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0,
        by rw [norm_rotAngle2D, norm_torusAntiE0], mem_sphere_zero_iff_norm.mp q.2,
        le_of_eq (by rw [norm_rotAngle2D, norm_torusAntiE0]), rfl⟩, rfl⟩)
  obtain ⟨eV, heV, _, hAvoidV⟩ := cdxUltra25_wide_framed_exit_shrink_closed F_mod
    (cdxUltra25_widePinchedA_smooth (W.old.hp_params p) (GN.glued p).sgnV1).continuousOn
    (V.V_inj t)ᶜ (V.hVinj_open t).isClosed_compl hClearV
  let d : ℝ := min (min d0 eZ) eV
  have hd : 0 < d := lt_min (lt_min hd0 heZ) heV
  have hd_d0 : d ≤ d0 := (min_le_left _ _).trans (min_le_left _ _)
  have hd_eZ : d ≤ eZ := (min_le_left _ _).trans (min_le_right _ _)
  have hd_eV : d ≤ eV := min_le_right _ _
  have hd' : d ≤ 1 / 16 := hd_d0.trans hd0'
  obtain ⟨hMono, hMonoOpen⟩ := cdx25B_exit_image_mono hd0 hd0' hd hd_d0
  have hSubD : (F ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus ⊆
      (F ∘ cdxUltra25_meridianExitAnnulusModel d0) '' cdx25B_annulus := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, heq⟩ := hMono ⟨z, hz, rfl⟩
    exact ⟨w, hw, congrArg F heq⟩
  have hSubOpenD : (F ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_openAnnulus ⊆
      (F ∘ cdxUltra25_meridianExitAnnulusModel d0) '' cdx25B_openAnnulus := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, heq⟩ := hMonoOpen ⟨z, hz, rfl⟩
    exact ⟨w, hw, congrArg F heq⟩
  have hOpen := hOpen0.mono_left hSubOpenD
  have hClear := hClear0.mono_left hSubD
  have hSphere := hSphere0.mono_left hSubD
  have hSmall := hSmall0.mono hSubD
  have hExtra : Disjoint ((F ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus) Z_extra := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ h
    obtain ⟨u, _, hu⟩ := cdx25B_exit_annulus_param hd hd' z hz
    obtain ⟨v, _, hv⟩ := cdxUltra25_direct_exit_rescale heZ hd hd_eZ u
    apply hAvoidZ v
    change F (cdxUltra25_meridianExitAnnulusModel d z) ∈ Z_extra at h
    rwa [← hv, ← hu]
  have hModV : (F_mod ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus ⊆ V.V_inj t := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, _, hu⟩ := cdx25B_exit_annulus_param hd hd' z hz
    obtain ⟨v, _, hv⟩ := cdxUltra25_direct_exit_rescale heV hd hd_eV u
    by_contra hnot
    apply hAvoidV v
    change F_mod (cdxUltra25_meridianExitAnnulusModel d z) ∉ V.V_inj t at hnot
    rwa [← hv, ← hu]
  obtain ⟨hU, hSub, hcd, hbij, hinj, hOut, hIn, _, _, _, _⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus GN B x j hd hd'
  let A : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom
    F := F ∘ cdxUltra25_meridianExitAnnulusModel d
    hU := hU, hSub := hSub, hcd := hcd, hbij := hbij, hinj := hinj.mono hSub }
  let σ : ℝ := min d (4 * δ_desc)
  have hσ0 : 0 < σ := lt_min hd (by positivity)
  have hσ_d : σ ≤ d := min_le_left _ _
  have hσ_1 : σ ≤ 1 := hσ_d.trans (by linarith only [hd'])
  have hσ_δ : σ ≤ 4 * δ_desc := min_le_right _ _
  have hPhi : σ / 8 < δ_desc := by linarith only [hσ_δ, hδdesc]
  have hAng : W.old.ε_t1 p * (1 + (5 / 4 : ℝ) * d) * (σ / 8) < δ_desc := by
    have hp := W.old.hp_params p
    have hε1 : W.old.ε_t1 p ≤ 1 / 64 := by linarith only [hp.hεt1_le, hp.hεs_le]
    have hε1_nn : 0 ≤ W.old.ε_t1 p := hp.hεt1_pos.le
    have hd_bd : 1 + (5 / 4 : ℝ) * d ≤ 2 := by linarith only [hd']
    have hprod : W.old.ε_t1 p * (1 + (5 / 4 : ℝ) * d) ≤ 1 / 32 := by nlinarith only [hε1, hε1_nn, hd_bd, hd]
    nlinarith only [hprod, hPhi, hσ0]
  have hCos : (σ / 8) ^ 2 / 2 < d / 16 := by nlinarith only [hσ0, hσ_d, hd, hd']
  obtain ⟨E, hFull, hOpenSub, hOuter, hInner⟩ := cdxUltra25_relative_regularMeridianThin A hσ0 hσ_1
  have hInnerEq (q : attachingRegion) :
      E.F (handleToEuc4 q.1) =
        cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
          (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
            q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0)) := by
    let q' : attachingRegion := ⟨(q.1.1, ⟨σ • q.1.2.1,
      mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hσ0.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hσ_1).trans
          (mem_closedBall_zero_iff.mp q.1.2.2))⟩), q.2⟩
    rw [hInner]
    change A.F (handleToEuc4 q'.1) = _
    change (F ∘ cdxUltra25_meridianExitAnnulusModel d) (handleToEuc4 q'.1) = _
    rw [hIn q']
    simp [cdxUltra25_wideExitRawFramed, q']
    rfl
  exact ⟨d, σ, E, hd, hd', hσ0, hσ_1, hAng, hPhi, hCos,
    fun q => (hOuter q).trans (hOut q), hInnerEq, hFull, hModV,
    hOpen.mono_left hOpenSub, hClear.mono_left hFull, hSphere.mono_left hFull,
    hExtra.mono_left hFull, hSmall.mono hFull⟩

end ThinnedExitForConnector

#print axioms childBWire_seam_inward_kappa
#print axioms childBWire_budgeted_seam_ready_avoiding
#print axioms childBWire_box4_clear_all_obs
#print axioms childBWire_actual_thinned_exit_for_connector

end Poincare4DModern.Core
