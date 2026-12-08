/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01_ActualRealChartPatchBridge4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_05_AutoPullback2DCoreToV3B4D

/-!
# Path Alpha `V3B` Pure-2D-Core Pre-Wall Saucer → Dual Real-Chart Wall Patches & Flanks (`SwFPatch_02`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_02_Pure2DCoreTwoWallBridge4D`)

Compact (`<16 KB`) zero-normal-hypothesis wrapper uniting compiled
`SwBBPush_05.swBBPush05_reframe_of_pure2DCore_injChart` +
`SwFPatch_01.swFPatch_preWallSaucer_to_twoRealWallPatches_and_flanks`:

Given ANY `C : SmoothCap4D b` (`IsClosed L`) whose **2D core ALONE** matches a pre-wall affine
saucer in `SwCaseAAlt_05.swCaseAAltRealWallChart Qv l θ θ₀ e` on `ball c₀ R_out` (`r_s < R_mid < R_out < (3/2) * r_s`,
`‖c₀‖ + R_out < R_bdy < 1`), with **ZERO 4D normal-framing, pullback `G`, `r_G`, `sgn_n`, `φ₀`, or
`ε_v` hypotheses**, produces `C' : SmoothCap4D b` with ALL `SwCaseAAlt_05` L535 / `SwRootWire_05`
pointwise `hPatch_realChart`, convex wall segments, full-`ClosedD2` `hOutside_full` across all of
`closedBall c₀ R_mid \ (P_+ ∪ P_-)`, exterior fiberwise & boundary preservation, `Z_avoid` clearance,
and TWO mutually disjoint full-framed regular flank exit collars `A₀, A₁`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Pure2DCoreBridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **Pure-2D-Core Pre-Wall Saucer → Dual Real-Chart Wall Patches & Flanks
(`swFPatch_2DCoreSaucer_to_twoRealWallPatches_and_flanks`)**:
Requires ONLY **2D-core** agreement on `ball c₀ R_out` (ZERO 4D normal hypotheses!). -/
theorem swFPatch_2DCoreSaucer_to_twoRealWallPatches_and_flanks
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {L : Set M} (hL_cl : IsClosed L) {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    (l : Qv.Q.S.κ) {θ θ₀ e s₀ δ a_w a_n : ℝ}
    (hθ : |θ| ≤ 1 / 2) (he0 : e ≠ 0) (he8 : |e| ≤ 1 / 8)
    (hs0 : 0 < s₀) (hs4 : s₀ ≤ 1 / 4) (hδ0 : 0 < δ) (hδs : δ < s₀ / 64) (hδ20 : δ ≤ 1 / 20)
    (haw0 : 0 < a_w) (haw1 : a_w < 1) (han0 : 0 < a_n) (hans : a_n < s₀)
    {c₀ : Euc 2} {r_s R_mid R_out R_bdy : ℝ}
    (hrs0 : 0 < r_s) (hrM : r_s < R_mid) (hMR : R_mid < R_out) (hRout_le : R_out ≤ (3 / 2 : ℝ) * r_s)
    (hR_in : ‖c₀‖ + R_out < R_bdy) (hRb1 : R_bdy < 1)
    (hCore_saucer : ∀ u : Euc 2, ‖u - c₀‖ < R_out →
      C.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        swCaseAAltRealWallChart Qv l θ θ₀ e
          (WithLp.toLp 2 ![1 - 4 * δ, a_w * ((u - c₀) 0 / r_s), 0, a_n * ((u - c₀) 1 / r_s)]))
    {Z_avoid : Set M} (hZ_cl : IsClosed Z_avoid)
    (hL_sub : L ⊆ Z_avoid) (hBdy_sub : Set.range b.map ⊆ Z_avoid)
    (hBox_clear : ∀ z : Euc4,
      1 - 6 * δ ≤ z 0 → z 0 ≤ 1 + 3 * δ → |z 1| < 2 → |z 2| ≤ δ → |z 3| ≤ 3 * s₀ →
        swCaseAAltRealWallChart Qv l θ θ₀ e z ∉ Z_avoid) :
    let r_in := (7 / 8 : ℝ) * r_s
    let r₀ := δ / (16 * s₀)
    let r_p := (3 * r₀ / 4) * r_in
    let c_pos : Euc 2 := c₀ + WithLp.toLp 2 ![(0 : ℝ), r_in / 8]
    let c_neg : Euc 2 := c₀ + WithLp.toLp 2 ![(0 : ℝ), -(r_in / 8)]
    let θ_pos := θ + e * s₀
    let θ_neg := θ - e * s₀
    let sw_pos := (3 / (2 * r₀)) * (Real.cos θ_pos / Real.cos θ) / r_in
    let sw_neg := (3 / (2 * r₀)) * (Real.cos θ_neg / Real.cos θ) / r_in
    ∃ (C' : SmoothCap4D b) (σ₀ ε_eff : ℝ),
      (σ₀ = 1 ∨ σ₀ = -1) ∧ 0 < ε_eff ∧ ε_eff ≤ δ / 2 ∧
      let e_p := e * ε_eff
      -- (1) Exterior fiberwise preservation on `R_mid ≤ ‖u - c₀‖` & verbatim on `R_bdy ≤ ‖u‖`:
      (∀ u : ClosedD2, R_mid ≤ ‖u.1 - c₀‖ → ∀ v : ClosedD2,
        ∃ v' : ClosedD2, C'.disc.framing (u, v) = C.disc.framing (u, v')) ∧
      (∀ p : StandardHandle, R_bdy ≤ ‖(p.1 : Euc 2)‖ → C'.disc.framing p = C.disc.framing p) ∧
      -- (2) Full `Z_avoid` clearance on ALL of `closedBall c₀ R_mid × ClosedD2`:
      (∀ p : StandardHandle, (p.1 : Euc 2) ∈ Metric.closedBall c₀ R_mid → C'.disc.framing p ∉ Z_avoid) ∧
      -- (3) Crossing deletion against `{r_u ≤ 1 ∧ w = 0 ∧ n₁ = 0}` inside `ball c₀ r_s`:
      (∀ u : ClosedD2, u.1 ∈ Metric.ball c₀ r_s →
        ∀ z ∈ sub24Seal06WallBox, z 0 ≤ 1 → z 1 = 0 → z 3 = 0 →
          C'.disc.core u ≠ swCaseAAltRealWallChart Qv l θ θ₀ e z) ∧
      -- (4) Admissible parameters & disjointness of `P_± ⊂ ball c₀ r_s`:
      (|θ_pos| ≤ 3 / 4 ∧ |θ_neg| ≤ 3 / 4 ∧ e_p ≠ 0 ∧ |e_p| ≤ 1 / 4 ∧
        Disjoint (Metric.closedBall c_pos r_p) (Metric.closedBall c_neg r_p) ∧
        Metric.closedBall c_pos r_p ⊆ Metric.ball c₀ r_s ∧
        Metric.closedBall c_neg r_p ⊆ Metric.ball c₀ r_s) ∧
      -- (5) Exact pointwise `SwCaseAAlt_05` L535 / `SwRootWire_05` signed-wall equality on `P_+` & `P_-`:
      (∀ u ∈ Metric.closedBall c_pos r_p, ∀ v : ClosedD2,
        ∃ n : ClosedD2, n.1 = WithLp.toLp 2 ![σ₀ * v.1 0, v.1 1] ∧
          0 < 1 - (8 * s₀ / r_in) * (u 1 - c_pos 1) ∧
          1 - (8 * s₀ / r_in) * (u 1 - c_pos 1) ≤ 3 / 2 ∧
          |sw_pos * (u 0 - c_pos 0)| ≤ 2 ∧
          C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
            swCaseAAltRealWallChart Qv l θ_pos θ₀ e_p
              (WithLp.toLp 2 ![1 - (8 * s₀ / r_in) * (u 1 - c_pos 1),
                sw_pos * (u 0 - c_pos 0), n.1 0, n.1 1])) ∧
      (∀ u ∈ Metric.closedBall c_neg r_p, ∀ v : ClosedD2,
        ∃ n : ClosedD2, n.1 = WithLp.toLp 2 ![σ₀ * v.1 0, -(v.1 1)] ∧
          0 < 1 + (8 * s₀ / r_in) * (u 1 - c_neg 1) ∧
          1 + (8 * s₀ / r_in) * (u 1 - c_neg 1) ≤ 3 / 2 ∧
          |sw_neg * (u 0 - c_neg 0)| ≤ 2 ∧
          C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
            swCaseAAltRealWallChart Qv l θ_neg θ₀ e_p
              (WithLp.toLp 2 ![1 + (8 * s₀ / r_in) * (u 1 - c_neg 1),
                sw_neg * (u 0 - c_neg 0), n.1 0, n.1 1])) ∧
      -- (6) Convex 1D wall-segment footprints:
      (Convex ℝ {u : Euc 2 | u ∈ Metric.closedBall c_pos r_p ∧
          1 - (8 * s₀ / r_in) * (u 1 - c_pos 1) = 1 ∧ (sw_pos * (u 0 - c_pos 0)) ^ 2 + Real.sin θ_pos ^ 2 ≤ 1} ∧
       Convex ℝ {u : Euc 2 | u ∈ Metric.closedBall c_neg r_p ∧
          1 + (8 * s₀ / r_in) * (u 1 - c_neg 1) = 1 ∧ (sw_neg * (u 0 - c_neg 0)) ^ 2 + Real.sin θ_neg ^ 2 ≤ 1}) ∧
      -- (7) Full-`ClosedD2` `hOutside_full` on ALL of `closedBall c₀ R_mid \ (P_+ ∪ P_-)`:
      (∀ u : ClosedD2, u.1 ∈ Metric.closedBall c₀ R_mid →
        u.1 ∉ Metric.closedBall c_pos r_p → u.1 ∉ Metric.closedBall c_neg r_p →
        ∀ v : ClosedD2, C'.disc.framing (u, v) ∉ v6StepDKbB Qv) ∧
      -- (8) Two mutually disjoint regular flank exit collars strictly off `P_± ∪ v6StepDKbB ∪ Z_avoid`:
      (∃ (q₀ q₁ : ℝ) (A₀ A₁ : Cdx25B2RegularAnnulus M),
        0 < q₀ ∧ q₀ ≤ 1 / 2 ∧ 0 < q₁ ∧ q₁ ≤ 1 / 2 ∧
        let u_f0 : Euc 2 := c₀ + WithLp.toLp 2 ![(0 : ℝ), r_in / 32]
        let u_f1 : Euc 2 := c₀ + WithLp.toLp 2 ![(0 : ℝ), -(r_in / 32)]
        let d_f : ℝ := r_p / 4
        A₀.F = C'.disc.extMap ∘ affDisc4D u_f0 d_f ∘ scaleV4D q₀ ∧
        A₁.F = C'.disc.extMap ∘ affDisc4D u_f1 d_f ∘ scaleV4D q₁ ∧
        Disjoint (Metric.closedBall u_f0 ((3 / 2) * d_f) ∪ Metric.closedBall u_f1 ((3 / 2) * d_f))
          (Metric.closedBall c_pos r_p ∪ Metric.closedBall c_neg r_p) ∧
        Metric.closedBall u_f0 ((3 / 2) * d_f) ∪ Metric.closedBall u_f1 ((3 / 2) * d_f) ⊆ Metric.ball c₀ r_s ∧
        Disjoint (A₀.F '' cdx25B_annulus) (A₁.F '' cdx25B_annulus) ∧
        Disjoint (A₀.F '' cdx25B_annulus ∪ A₁.F '' cdx25B_annulus) (v6StepDKbB Qv ∪ Z_avoid)) := by
  intro r_in r₀ r_p c_pos c_neg θ_pos θ_neg sw_pos sw_neg
  have hθ34 : |θ| ≤ 3 / 4 := hθ.trans (by norm_num)
  have he4 : |e| ≤ 1 / 4 := he8.trans (by norm_num)
  obtain ⟨hFw_cd, hFw_bij, hFw_inj, _, hFw_mem⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw l (θ₀ := θ₀) hθ34 he0 he4
  -- Regular injective pre-wall affine chart `(U_pre, F_pre)` matching `hCore_saucer` on `v = 0`:
  let A_pre : Euc4 → Euc4 := fun z =>
    WithLp.toLp 2 ![1 - 4 * δ + δ * z 3, a_w * ((z 0 - c₀ 0) / r_s), δ * z 2, a_n * ((z 1 - c₀ 1) / r_s)]
  let A_inv : Euc4 → Euc4 := fun y =>
    WithLp.toLp 2 ![(y 1 / a_w) * r_s + c₀ 0, (y 3 / a_n) * r_s + c₀ 1, y 2 / δ, (y 0 - (1 - 4 * δ)) / δ]
  have hA_cd : ContDiff ℝ ∞ A_pre := by
    have hc (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.add (contDiff_const.mul (hc 3))
    · exact contDiff_const.mul (((hc 0).sub contDiff_const).div_const r_s)
    · exact contDiff_const.mul (hc 2)
    · exact contDiff_const.mul (((hc 1).sub contDiff_const).div_const r_s)
  have hAinv_cd : ContDiff ℝ ∞ A_inv := by
    have hc (i : Fin 4) : ContDiff ℝ ∞ (fun y : Euc4 => y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (((hc 1).div_const a_w).mul contDiff_const).add contDiff_const
    · exact (((hc 3).div_const a_n).mul contDiff_const).add contDiff_const
    · exact (hc 2).div_const δ
    · exact ((hc 0).sub contDiff_const).div_const δ
  have hA_left : A_inv ∘ A_pre = id := by
    funext z; ext i; fin_cases i
    · change (a_w * ((z 0 - c₀ 0) / r_s) / a_w) * r_s + c₀ 0 = z 0
      field_simp [haw0.ne', hrs0.ne']; ring
    · change (a_n * ((z 1 - c₀ 1) / r_s) / a_n) * r_s + c₀ 1 = z 1
      field_simp [han0.ne', hrs0.ne']; ring
    · change (δ * z 2) / δ = z 2; field_simp [hδ0.ne']
    · change ((1 - 4 * δ + δ * z 3) - (1 - 4 * δ)) / δ = z 3; field_simp [hδ0.ne']; ring
  have hA_bij (z : Euc4) : Function.Bijective (fderiv ℝ A_pre z) := by
    have hcomp : (fderiv ℝ A_inv (A_pre z)).comp (fderiv ℝ A_pre z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hAinv_cd.differentiable (by simp) _) (hA_cd.differentiable (by simp) z),
        hA_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ A_pre z) := fun x y hxy => by
      have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hcomp
      have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
      rw [hxy] at hx; exact hx.symm.trans hy
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hA_inj : Function.Injective A_pre := fun x y hxy => by
    have := congrArg A_inv hxy
    simpa [Function.comp] using (congrFun hA_left x).symm.trans (this.trans (congrFun hA_left y))
  let U_pre : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z - c₀‖ < R_out ∧ |z 2| < 3 / 2 ∧ |z 3| < 3 / 2}
  have hUpre_open : IsOpen U_pre :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const))
  have hA_box : ∀ z ∈ U_pre, A_pre z ∈ sub24Seal06WallBox := fun z hz => by
    have hz0 : |z 0 - c₀ 0| < R_out :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4FstCLM z - c₀) (0 : Fin 2)).trans_lt hz.1
    have hz1 : |z 1 - c₀ 1| < R_out :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4FstCLM z - c₀) (1 : Fin 2)).trans_lt hz.1
    have hq0 : |(z 0 - c₀ 0) / r_s| < 3 / 2 := by
      rw [abs_div, abs_of_pos hrs0, div_lt_iff₀ hrs0]; linarith
    have hq1 : |(z 1 - c₀ 1) / r_s| < 3 / 2 := by
      rw [abs_div, abs_of_pos hrs0, div_lt_iff₀ hrs0]; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change 0 < 1 - 4 * δ + δ * z 3; nlinarith [(abs_le.mp hz.2.2.le).1]
    · change 1 - 4 * δ + δ * z 3 < 3 / 2; nlinarith [(abs_le.mp hz.2.2.le).2]
    · change |a_w * ((z 0 - c₀ 0) / r_s)| < 2
      rw [abs_mul, abs_of_pos haw0]; nlinarith [abs_nonneg ((z 0 - c₀ 0) / r_s)]
    · have hz2 : |z 2| < 3 / 2 := hz.2.1
      change |δ * z 2| < 3 / 2; rw [abs_mul, abs_of_pos hδ0]; nlinarith [abs_nonneg (z 2)]
    · change |a_n * ((z 1 - c₀ 1) / r_s)| < 3 / 2
      rw [abs_mul, abs_of_pos han0]; nlinarith [abs_nonneg ((z 1 - c₀ 1) / r_s)]
  let F_pre : Euc4 → M := swCaseAAltRealWallChart Qv l θ θ₀ e ∘ A_pre
  have hFpre_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_pre U_pre :=
    hFw_cd.comp hA_cd.contMDiff.contMDiffOn hA_box
  have hFpre_bij : ∀ z ∈ U_pre, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_pre z) ∘ F_pre) z) := fun z hz => by
    have hD1 : DifferentiableAt ℝ (chartAt Euc4 (swCaseAAltRealWallChart Qv l θ θ₀ e (A_pre z)) ∘
        swCaseAAltRealWallChart Qv l θ θ₀ e) (A_pre z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hFw_cd.contMDiffAt (sub24Seal06WallBox_isOpen.mem_nhds (hA_box z hz))))).differentiableAt (by simp)
    change Function.Bijective
      (fderiv ℝ ((chartAt Euc4 (swCaseAAltRealWallChart Qv l θ θ₀ e (A_pre z)) ∘
        swCaseAAltRealWallChart Qv l θ θ₀ e) ∘ A_pre) z)
    rw [fderiv_comp z hD1 (hA_cd.differentiable (by simp) z)]
    exact (hFw_bij _ (hA_box z hz)).comp (hA_bij z)
  have hFpre_inj : Set.InjOn F_pre U_pre := fun x hx y hy hxy =>
    hA_inj (hFw_inj (hA_box x hx) (hA_box y hy) hxy)
  -- Collar wall + `Z_avoid` clearance on `closedBall c₀ R_mid \ ball c₀ r_s`:
  have hCollar_clear : ∀ u : ClosedD2, u.1 ∈ Metric.closedBall c₀ R_mid \ Metric.ball c₀ r_s →
      C.disc.core u ∉ v6StepDKbB Qv ∪ Z_avoid := fun u hu => by
    have hu_out : ‖u.1 - c₀‖ < R_out :=
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1 : ‖u.1 - c₀‖ ≤ R_mid).trans_lt hMR
    have hcore_eq : C.disc.core u = swCaseAAltRealWallChart Qv l θ θ₀ e
        (WithLp.toLp 2 ![1 - 4 * δ, a_w * ((u.1 - c₀) 0 / r_s), 0, a_n * ((u.1 - c₀) 1 / r_s)]) := by
      let v0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
      change C.disc.framing (u, v0) = _
      rw [← C.disc.extMap_eq (u, v0)]
      exact hCore_saucer u.1 hu_out
    rw [hcore_eq]
    have hq0 : |(u.1 - c₀) 0 / r_s| < 3 / 2 := by
      rw [abs_div, abs_of_pos hrs0, div_lt_iff₀ hrs0]
      exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u.1 - c₀) (0 : Fin 2)).trans_lt hu_out).trans_le hRout_le
    have hq1 : |(u.1 - c₀) 1 / r_s| < 3 / 2 := by
      rw [abs_div, abs_of_pos hrs0, div_lt_iff₀ hrs0]
      exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u.1 - c₀) (1 : Fin 2)).trans_lt hu_out).trans_le hRout_le
    rintro (hKbB | hZ)
    · have hn_mem : (WithLp.toLp 2 ![(0 : ℝ), a_n * ((u.1 - c₀) 1 / r_s)] : Euc 2) ∈
          Metric.closedBall (0 : Euc 2) 1 := by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), a_n * ((u.1 - c₀) 1 / r_s)] : Euc 2)‖ ^ 2 =
            (a_n * ((u.1 - c₀) 1 / r_s)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        have habs : |a_n * ((u.1 - c₀) 1 / r_s)| ≤ 3 / 8 := by
          rw [abs_mul, abs_of_pos han0]; nlinarith [abs_nonneg ((u.1 - c₀) 1 / r_s)]
        have h2 : (a_n * ((u.1 - c₀) 1 / r_s)) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (a_n * ((u.1 - c₀) 1 / r_s))]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), a_n * ((u.1 - c₀) 1 / r_s)] : Euc 2)]
      let n : ClosedD2 := ⟨WithLp.toLp 2 ![(0 : ℝ), a_n * ((u.1 - c₀) 1 / r_s)], hn_mem⟩
      have hnEq : (WithLp.toLp 2 ![1 - 4 * δ, a_w * ((u.1 - c₀) 0 / r_s), 0, a_n * ((u.1 - c₀) 1 / r_s)] : Euc4) =
          WithLp.toLp 2 ![1 - 4 * δ, a_w * ((u.1 - c₀) 0 / r_s), n.1 0, n.1 1] := by
        ext i; fin_cases i <;> rfl
      rw [hnEq] at hKbB
      obtain ⟨h1eq, _⟩ := (hFw_mem (1 - 4 * δ) (a_w * ((u.1 - c₀) 0 / r_s)) n
        (by linarith) (by linarith)
        (by rw [abs_mul, abs_of_pos haw0]; nlinarith [abs_nonneg ((u.1 - c₀) 0 / r_s)])).mp hKbB
      linarith
    · exact hBox_clear _ (by change 1 - 6 * δ ≤ 1 - 4 * δ; linarith)
        (by change 1 - 4 * δ ≤ 1 + 3 * δ; linarith)
        (by change |a_w * ((u.1 - c₀) 0 / r_s)| < 2; rw [abs_mul, abs_of_pos haw0]; nlinarith [abs_nonneg ((u.1 - c₀) 0 / r_s)])
        (by change |(0 : ℝ)| ≤ δ; rw [abs_zero]; exact hδ0.le)
        (by change |a_n * ((u.1 - c₀) 1 / r_s)| ≤ 3 * s₀; rw [abs_mul, abs_of_pos han0]; nlinarith [abs_nonneg ((u.1 - c₀) 1 / r_s)]) hZ
  -- Step 1: Auto-reframe `C`'s 4D normal bundle onto `F_pre` via compiled `SwBBPush_05`:
  obtain ⟨C_ref, sgn_n, ε, ρ, hsgn, hε0, hε1, _, _, hρ_bdy, _, hAlign, hCol, hExtMid, hExtOut⟩ :=
    swBBPush05_reframe_of_pure2DCore_injChart hL_cl C hrs0 hrM hMR hR_in hRb1
      hUpre_open hFpre_cd hFpre_bij hFpre_inj
      (fun u hu => ⟨by simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hu,
        by change |(0 : ℝ)| < 3 / 2; norm_num, by change |(0 : ℝ)| < 3 / 2; norm_num⟩)
      (fun u hu => by
        rw [hCore_saucer u hu]
        dsimp only [F_pre, Function.comp, A_pre]
        congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4])
      ((bdyV2_v6StepDKbB_isClosed Qv).union hZ_cl) hCollar_clear
  -- Step 2: Run `SwFPatch_01` source-locally inside `ball c₀ r_s` on `C_ref`:
  have hBall_open : Metric.closedBall c₀ r_s ⊆ OpenD2 := fun u hu => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have htri : ‖u‖ ≤ ‖c₀‖ + ‖u - c₀‖ := by simpa [add_sub_cancel] using norm_add_le c₀ (u - c₀)
    simpa [OpenD2, Metric.mem_ball, dist_eq_norm] using (show ‖u‖ < 1 by linarith)
  have hSaucer_ref : ∀ u ∈ Metric.ball c₀ r_s, ∀ v : ClosedD2,
      C_ref.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
        swCaseAAltRealWallChart Qv l θ θ₀ e
          (WithLp.toLp 2 ![1 - 4 * δ + (δ * ε) * v.1 1, a_w * ((u - c₀) 0 / r_s),
            sgn_n * (δ * ε) * v.1 0, a_n * ((u - c₀) 1 / r_s)]) := fun u hu v => by
    have hu_lt : ‖u‖ < 1 := by
      simpa [OpenD2, Metric.mem_ball, dist_eq_norm] using hBall_open (Metric.ball_subset_closedBall hu)
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu_lt.le⟩
    have h1 := hAlign uD (Metric.ball_subset_closedBall hu) v
    rw [← C_ref.disc.extMap_eq (uD, v)] at h1
    change C_ref.disc.extMap (euc2ProdToEuc4 (u, v.1)) = _ at h1
    rw [h1]
    dsimp only [F_pre, Function.comp, A_pre, euc2ProdToEuc4]
    congr 1; ext i; fin_cases i
    · change 1 - 4 * δ + δ * (ε * v.1 1) = 1 - 4 * δ + δ * ε * v.1 1; ring
    · rfl
    · change δ * (sgn_n * (ε * v.1 0)) = sgn_n * (δ * ε) * v.1 0; ring
    · rfl
  obtain ⟨C', ε_eff, hεeff0, hεeff_half, hOut_s, hZ_s, hNoHit, hPar, hPpos, hPneg, hCvx, hOutWall_s, hFlanks⟩ :=
    swFPatch_preWallSaucer_to_twoRealWallPatches_and_flanks Qv hLift hCorner_pw C_ref l
      hθ he0 he8 hs0 hs4 hδ0 hδs hδ20 haw0 haw1 han0 hans hsgn (mul_pos hδ0 hε0)
      (by nlinarith : δ * ε ≤ 2 * δ) hrs0 hBall_open hSaucer_ref hZ_cl hL_sub hBdy_sub
      (fun z h0lo h0hi h1lt h2le h3le => hBox_clear z h0lo h0hi h1lt (h2le.trans (by nlinarith)) h3le)
  refine ⟨C', sgn_n, ε_eff, hsgn, hεeff0, hεeff_half.trans (by nlinarith), ?_, ?_, ?_, hNoHit, hPar,
    hPpos, hPneg, hCvx, ?_, hFlanks⟩
  · intro u hu v
    have hout : u.1 ∉ Metric.ball c₀ r_s := by
      simp only [Metric.mem_ball, dist_eq_norm, not_lt]; linarith
    rw [hOut_s (u, v) hout]
    exact hExtMid u hu v
  · intro p hp
    have hout_out : R_out ≤ ‖(p.1 : Euc 2) - c₀‖ := by
      have htri : ‖(p.1 : Euc 2)‖ ≤ ‖c₀‖ + ‖(p.1 : Euc 2) - c₀‖ := by
        simpa [add_sub_cancel] using norm_add_le c₀ ((p.1 : Euc 2) - c₀)
      linarith
    have hout_s : (p.1 : Euc 2) ∉ Metric.ball c₀ r_s := by
      simp only [Metric.mem_ball, dist_eq_norm, not_lt]; linarith
    rw [hOut_s p hout_s, ← C_ref.disc.extMap_eq p,
      hExtOut (handleToEuc4 p) (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hout_out)]
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hρ_bdy _ hp, one_smul]
    exact C.disc.extMap_eq p
  · intro p hp
    by_cases hs : (p.1 : Euc 2) ∈ Metric.ball c₀ r_s
    · exact hZ_s p hs
    · rw [hOut_s p hs]
      exact fun hZ => hCol p.1 ⟨hp, hs⟩ p.2 (Or.inr hZ)
  · intro u hu hup hun v
    by_cases hs : u.1 ∈ Metric.ball c₀ r_s
    · rw [← C'.disc.extMap_eq (u, v)]
      exact hOutWall_s u.1 hs hup hun v
    · rw [hOut_s (u, v) hs]
      exact fun hW => hCol u ⟨hu, hs⟩ v (Or.inl hW)

end Pure2DCoreBridge

#print axioms swFPatch_2DCoreSaucer_to_twoRealWallPatches_and_flanks

end Poincare4DModern.Core
