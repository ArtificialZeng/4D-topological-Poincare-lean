import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_90_LinearSeamBudget4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2A1_TorusChartAndStaircase4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B1_SeamTransitionChart4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_74_NativeRadialExitPieces4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_78_CommonNativeSeamChart4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A1_SeamBlendAndTaylor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01_FramingBridge4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D

/-!
# Slot 3 Same-`D` Middle Segment `J` — Module SwMidJ_02A1: Torus-Hole Cone, Seam Transition & Taylor Bounds
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_02A1_SeamConeAndSector_4D`)

Self-contained seam-geometry module (zero dependency on `SwMidJ_01`):
1. Torus-hole exclusion (`swMidJ_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one`,
   `swMidJ_merTube_not_mem_modelPuncturedTorus_of_cone`, `swMidJ_merTube_mem_modelPuncturedTorus_of_le_seamAlpha`)
   and common-chart Stage-1 seam transition with uniform forward-sector clearance
   (`swMidJ_stage1_seamTransition_and_sector_in_chart`).
2. Uniform Taylor `T₁` approximation (`swMidJ_seam_T1_taylor_approx`, `swMidJ_seam_T1_inner_bounds`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Torus-Hole Exclusion & Stage-1 Seam Transition + Forward-Sector Clearance -/

section SeamConeAndSector

private lemma swMidJ_merTube_torusThick_eq
    (isB : Bool) (α ψ : ℝ) {v : Euc 2} (hv2 : ‖v‖ < 2)
    {θ φ : BoundaryS1} {w : ClosedD2}
    (hEq : torusThickMap θ.1 φ.1 w.1 = s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) :
    (s31cMerTubeTorusPt isB α ψ).1 = θ.1 ∧ (s31cMerTubeTorusPt isB α ψ).2 = φ.1 ∧ v = w.1 := by
  rw [s31cMerTubeChart4D_apply] at hEq
  have hlt2 : ∀ x : Euc 2, ‖x‖ < 2 → |x 0| < 2 ∧ |x 1| < 2 := fun x hx =>
    ⟨lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0) hx,
     lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1) hx⟩
  have hv := hlt2 v hv2
  have hw := hlt2 w.1 (lt_of_le_of_lt (mem_closedBall_zero_iff.mp w.2) one_lt_two)
  have hn1 : ‖(s31cMerTubeTorusPt isB α ψ).1‖ = 1 ∧ ‖(s31cMerTubeTorusPt isB α ψ).2‖ = 1 := by
    cases isB <;> simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
  obtain ⟨ht1, hp1, hv1, _⟩ := torusThickInv_leftInverse_open hn1.1 hn1.2 hv.1 hv.2
  obtain ⟨ht2, hp2, hw1, _⟩ := torusThickInv_leftInverse_open
    (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ) hw.1 hw.2
  exact ⟨by rw [← ht1, ← ht2]; exact congrArg torusThickInvTheta hEq.symm,
    by rw [← hp1, ← hp2]; exact congrArg torusThickInvPhi hEq.symm,
    by rw [← hv1, ← hw1]; exact congrArg torusThickInvV hEq.symm⟩

lemma swMidJ_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one
    (isB : Bool) (α ψ : ℝ) {v : Euc 2} (hv1 : 1 < ‖v‖) (hv2 : ‖v‖ < 2) :
    s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∉ modelPuncturedTorus4D := by
  rintro ⟨⟨⟨θ, φ⟩, w⟩, _, hEq⟩
  have hvw := (swMidJ_merTube_torusThick_eq isB α ψ hv2 hEq).2.2
  have hle : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2; rw [← hvw] at hle; linarith

lemma swMidJ_merTube_not_mem_modelPuncturedTorus_of_cone
    (isB : Bool) {α ψ : ℝ} {v : Euc 2}
    (hα_gt : s31cMerTubeSeamAlpha < α)
    (hα_le : α ≤ s31cMerTubeSeamAlpha + s31cMerTubeSeamAngle / 2)
    (hψ_cone : ψ ^ 2 < 2 * Real.sin (s31cMerTubeSeamAngle / 2) * (α - s31cMerTubeSeamAlpha))
    (hv2 : ‖v‖ < 2) :
    s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∉ modelPuncturedTorus4D := by
  have hbd := s31cMerTubeSeamAngle_bounds
  have hnorm_base : ∀ u : ℝ, ‖rotAngle2D u torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos u := fun u => by
    rw [rotAngle2D_torusBaseE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, sub_zero]
    linarith [Real.cos_sq_add_sin_sq u, show (Real.cos u - 1) ^ 2 + Real.sin u ^ 2 = (Real.cos u ^ 2 + Real.sin u ^ 2) + 1 - 2 * Real.cos u by ring]
  have hrot : rotAngle2D α torusAntiE0 = rotAngle2D (-(Real.pi - α)) torusBaseE0 := by
    rw [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> simp
  let θ := Real.pi - α; let θ₀ := s31cMerTubeSeamAngle
  have hθ_lt : θ < θ₀ := by dsimp only [θ, θ₀]; unfold s31cMerTubeSeamAlpha at hα_gt; linarith
  have hθ_lo : θ₀ / 2 ≤ θ := by dsimp only [θ, θ₀]; unfold s31cMerTubeSeamAlpha at hα_le; linarith
  obtain ⟨c, ⟨hc_lo, hc_hi⟩, hslope⟩ := exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x) hθ_lt
    Real.continuous_cos.continuousOn (fun x _ => Real.hasDerivAt_cos x)
  have hsin_le : Real.sin (θ₀ / 2) ≤ Real.sin c :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hbd.1]) (by linarith [hbd.2]) (by linarith)
  have hcos_diff : Real.sin (θ₀ / 2) * (α - s31cMerTubeSeamAlpha) ≤ Real.cos θ - Real.cos θ₀ := by
    have hdiff_eq : θ₀ - θ = α - s31cMerTubeSeamAlpha := by dsimp only [θ, θ₀]; unfold s31cMerTubeSeamAlpha; ring
    have h1 : Real.cos θ₀ - Real.cos θ = (-Real.sin c) * (θ₀ - θ) :=
      (div_eq_iff (sub_pos.mpr hθ_lt).ne').mp hslope.symm
    rw [show Real.cos θ - Real.cos θ₀ = Real.sin c * (α - s31cMerTubeSeamAlpha) by rw [← hdiff_eq]; linarith]
    exact mul_le_mul_of_nonneg_right hsin_le (by linarith)
  have hcos_θ₀ : Real.cos θ₀ = 31 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hψ_bd : 2 - 2 * Real.cos ψ ≤ ψ ^ 2 := by
    have h1 : 1 - Real.cos ψ = 2 * (Real.sin (ψ / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul' (ψ / 2); rw [show 2 * (ψ / 2) = ψ by ring] at h2
      nlinarith only [h2, Real.cos_sq_add_sin_sq (ψ / 2)]
    have h2 : (Real.sin (ψ / 2)) ^ 2 ≤ (ψ / 2) ^ 2 := by
      have ha := Real.abs_sin_le_abs (x := ψ / 2)
      nlinarith only [ha, sq_abs (Real.sin (ψ / 2)), sq_abs (ψ / 2), abs_nonneg (Real.sin (ψ / 2)), abs_nonneg (ψ / 2)]
    linarith
  have hdist_lt : ‖(s31cMerTubeTorusPt isB α ψ).1 - torusBaseE0‖ ^ 2 +
      ‖(s31cMerTubeTorusPt isB α ψ).2 - torusBaseE0‖ ^ 2 < 1 / 16 := by
    have hA : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos θ := by rw [hrot, hnorm_base, Real.cos_neg]
    cases isB <;> simp only [s31cMerTubeTorusPt, ↓reduceIte, Bool.false_eq_true] <;>
      linarith [hA, hnorm_base ψ, hcos_diff, hcos_θ₀, hψ_bd, hψ_cone]
  rintro ⟨⟨⟨θ', φ'⟩, w⟩, ⟨hq_mem, _⟩, hEq⟩
  obtain ⟨hθeq, hφeq, _⟩ := swMidJ_merTube_torusThick_eq isB α ψ hv2 hEq
  rw [hθeq, hφeq] at hdist_lt; exact not_lt_of_ge hq_mem hdist_lt

lemma swMidJ_merTube_mem_modelPuncturedTorus_of_le_seamAlpha
    {α : ℝ} {v : Euc 2} (hα_lo : (2 : ℝ) ≤ α) (hα_hi : α ≤ s31cMerTubeSeamAlpha) (hv : ‖v‖ ≤ 1) :
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, 0], v)) ∈ modelPuncturedTorus4D := by
  have hbd := s31cMerTubeSeamAngle_bounds
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  let θ_v : BoundaryS1 := ⟨rotAngle2D α torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
  let φ_v : BoundaryS1 := ⟨torusBaseE0, by rw [mem_sphere_zero_iff_norm, norm_torusBaseE0]⟩
  have hnorm_base : ∀ u : ℝ, ‖rotAngle2D u torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos u := fun u => by
    rw [rotAngle2D_torusBaseE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, sub_zero]
    linarith [Real.cos_sq_add_sin_sq u, show (Real.cos u - 1) ^ 2 + Real.sin u ^ 2 = (Real.cos u ^ 2 + Real.sin u ^ 2) + 1 - 2 * Real.cos u by ring]
  have hrot : rotAngle2D α torusAntiE0 = rotAngle2D (-(Real.pi - α)) torusBaseE0 := by
    rw [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> simp
  have hcos_le : Real.cos (Real.pi - α) ≤ Real.cos s31cMerTubeSeamAngle := by
    apply Real.strictAntiOn_cos.antitoneOn
    · exact ⟨by unfold s31cMerTubeSeamAlpha at hα_hi; linarith [hbd.1], by linarith⟩
    · exact ⟨by unfold s31cMerTubeSeamAlpha at hα_hi; linarith [hbd.1], by linarith⟩
    · unfold s31cMerTubeSeamAlpha at hα_hi; linarith
  have hcos_θ₀ : Real.cos s31cMerTubeSeamAngle = 31 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hge : (1 / 16 : ℝ) ≤ ‖θ_v.1 - torusBaseE0‖ ^ 2 + ‖φ_v.1 - torusBaseE0‖ ^ 2 := by
    have hA : ‖θ_v.1 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos (Real.pi - α) := by
      dsimp only [θ_v]; rw [hrot, hnorm_base, Real.cos_neg]
    have hB : ‖φ_v.1 - torusBaseE0‖ ^ 2 = 0 := by simp [φ_v]
    linarith [hA, hB, hcos_le, hcos_θ₀]
  refine ⟨((θ_v, φ_v), ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hge, trivial⟩, ?_⟩
  rw [s31cMerTubeChart4D_apply]
  have hφ0 : rotAngle2D 0 torusBaseE0 = torusBaseE0 := by
    rw [rotAngle2D_torusBaseE0]; ext i; fin_cases i <;> simp [torusBaseE0]
  simp [s31cMerTubeTorusPt, θ_v, φ_v, hφ0]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 2500000 in
/-- Stage-1 seam transition inside a given open injective native base chart `U_nat`, carrying
uniform `C²` estimates, uniform inward normal derivative `κ_sec > 0`, and uniform forward-sector
clearance from BOTH `S1.B.swarmRetainedBase S1.ρ k` and `(S1.t k).torusMap j '' modelPuncturedTorus4D`. -/
theorem swMidJ_stage1_seamTransition_and_sector_in_chart
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (isB : Bool)
    {U_nat : Set Euc4} (hUnat_open : IsOpen U_nat)
    (hRet_Unat : cdx25B_nativeRetProduct (S1 := S1) k 1 ⊆ U_nat)
    (hUnat_inj : Set.InjOn ((S1.B.base k).F (S1.ρ k)) U_nat) :
    let F_base : Euc4 → M := (S1.B.base k).F (S1.ρ k)
    let G_tor : Euc4 → M := (S1.t k).torusMap j ∘ s31cMerTubeChart4D isB
    let z_seam : BoundaryS1 := ((S1.t k).seamParam j).symm (s31cMerTubeSeamPt isB)
    let u_seam : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • z_seam.1
    let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
    ∃ (W_tr : Set Euc4) (Φ_tr : Euc4 → Euc4)
      (δ_0 ε_0 c_A M_T κ_sec : ℝ),
      IsOpen W_tr ∧ s31cSeamDisc4D ⊆ W_tr ∧
      ContDiffOn ℝ ∞ Φ_tr W_tr ∧
      (∀ q ∈ W_tr, Function.Bijective (fderiv ℝ Φ_tr q)) ∧
      Set.InjOn Φ_tr W_tr ∧
      (∀ q ∈ W_tr, Φ_tr q ∈ U_nat ∧ F_base (Φ_tr q) = G_tor q) ∧
      (∀ v ∈ ClosedD2, Φ_tr (euc2ProdToEuc4 (p_0, v)) = euc2ProdToEuc4 (u_seam, v)) ∧
      0 < δ_0 ∧ 0 < ε_0 ∧ ε_0 ≤ 1 / 4 ∧ 0 < c_A ∧ 1 ≤ M_T ∧ 0 < κ_sec ∧
      childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_tr ∧
      (∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
        (∀ h : Euc 2, c_A * ‖h‖ ≤ ‖euc4FstCLM ((fderiv ℝ Φ_tr q) (childBAnnInl4 h))‖) ∧
        Function.Bijective (euc4FstCLM.comp ((fderiv ℝ Φ_tr q).comp childBAnnInl4)) ∧
        ‖fderiv ℝ Φ_tr q‖ ≤ M_T ∧ ‖fderiv ℝ (fderiv ℝ Φ_tr) q‖ ≤ M_T) ∧
      (∀ q_1 ∈ Metric.closedBall p_0 δ_0, ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
        ‖euc4FstCLM.comp ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (q_1, v))).comp childBAnnInr4)‖ ≤
          M_T * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)) ∧
        ‖euc4SndCLM.comp ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (q_1, v))).comp childBAnnInr4) -
          ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ M_T * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)) ∧
        ‖euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_1, v))) - u_seam‖ ≤
          2 * M_T * (‖q_1 - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2) ∧
        ‖euc4SndCLM (Φ_tr (euc2ProdToEuc4 (q_1, v))) - v‖ ≤
          2 * M_T * (‖q_1 - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2)) ∧
      (∀ v ∈ ClosedD2,
        κ_sec ≤ inner ℝ (euc4FstCLM ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v))) (childBAnnInl4 (WithLp.toLp 2 ![1, 0])))) z_seam.1 ∧
        inner ℝ (euc4FstCLM ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v))) (childBAnnInl4 (WithLp.toLp 2 ![0, 1])))) z_seam.1 = 0) ∧
      (∀ θ_sec : ℝ, 0 < θ_sec → θ_sec ≤ 1 →
        ∃ (r_half ε_sec : ℝ), 0 < r_half ∧ 0 < ε_sec ∧ ε_sec ≤ ε_0 ∧
          childBAnnProdBox u_seam r_half (1 + ε_sec) ⊆ U_nat ∧
          (∀ u : Euc 2, 0 < ‖u - u_seam‖ → ‖u - u_seam‖ ≤ r_half →
            θ_sec * ‖u - u_seam‖ ≤ inner ℝ z_seam.1 (u - u_seam) →
            u ∈ cdx25B_strictBase S1 k ∧
            ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_sec →
              F_base (euc2ProdToEuc4 (u, v)) ∉ S1.B.swarmRetainedBase S1.ρ k ∧
              F_base (euc2ProdToEuc4 (u, v)) ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D)) := by
  classical
  intro F_base G_tor z_seam u_seam p_0
  obtain ⟨_, W_tr0, Φ_tr, _, _, _, _, hWtr0_open, hDisc_sub0,
    hΦtr_cd0, hΦtr_bij0, hΦtr_inj0, hΦtr_compat0, hΦtr_seam, hΦtr_jac⟩ :=
    s31c_seam_transition_chart S1 k j isB
  obtain ⟨r_G, hrG0, hrG_sub, hrG_inj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t k).htor_open j) s32c_isCompact_modelPuncturedTorus4D
      ((S1.t k).htor_dom j) ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) ((S1.t k).htor_inj j)
  let V_G : Set Euc4 := Metric.thickening r_G modelPuncturedTorus4D
  have hVG_open : IsOpen V_G := Metric.isOpen_thickening
  let W_tr : Set Euc4 := (W_tr0 ∩ Φ_tr ⁻¹' U_nat) ∩ {z : Euc4 | ‖euc4SndCLM z‖ < 2} ∩
    (s31cMerTubeChart4D isB) ⁻¹' V_G
  have hWtr_open : IsOpen W_tr :=
    ((hΦtr_cd0.continuousOn.isOpen_inter_preimage hWtr0_open hUnat_open).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)).inter
      (hVG_open.preimage (s31cMerTubeChart4D_contDiff isB).continuous)
  have hWtr_sub0 : W_tr ⊆ W_tr0 :=
    (inter_subset_left.trans inter_subset_left).trans inter_subset_left
  have hDisc_sub : s31cSeamDisc4D ⊆ W_tr := by
    rintro _ ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩
    refine ⟨⟨⟨hDisc_sub0 ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩, ?_⟩, ?_⟩, ?_⟩
    · change Φ_tr (euc2ProdToEuc4 (p_0, v)) ∈ U_nat
      rw [hΦtr_seam v (mem_closedBall_zero_iff.mp hv)]
      exact hRet_Unat (cdx25B_native_seam_retProduct (S1 := S1) k j z_seam (mem_closedBall_zero_iff.mp hv))
    · change ‖euc4SndCLM (euc2ProdToEuc4 (p_0, v))‖ < 2
      rw [childBAnn_euc4Snd_mk]; linarith [mem_closedBall_zero_iff.mp hv]
    · refine Metric.self_subset_thickening hrG0 _ ?_
      rw [s31cMerTubeChart4D_apply]
      let q_s := s31cMerTubeSeamPt isB
      exact ⟨(q_s.1, ⟨v, hv⟩), ⟨le_of_eq q_s.2.symm, trivial⟩, rfl⟩
  have hEst := childBAnn_seamTransition_estimates Φ_tr hWtr_open p_0 u_seam hDisc_sub
    (hΦtr_cd0.mono hWtr_sub0) (fun q hq => hΦtr_bij0 q (hWtr_sub0 hq))
    (fun v hv => hΦtr_seam v (mem_closedBall_zero_iff.mp hv))
  obtain ⟨_, δ_0, ε_0, c_A, M_T, hδ0, hε0, hε0_le, hcA, hMT1, hBox_Wtr, hBox_est, hDeriv_est⟩ := hEst
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e1 : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  let f_in : Euc 2 → ℝ := fun v => inner ℝ (euc4FstCLM ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v))) (childBAnnInl4 e0))) z_seam.1
  have hfin_cont : ContinuousOn f_in ClosedD2 := by
    have hfd_cont : ContinuousOn (fderiv ℝ Φ_tr) W_tr :=
      ((hΦtr_cd0.mono hWtr_sub0).fderiv_of_isOpen hWtr_open (m := 1) (by simp)).continuousOn
    have h1 : ContinuousOn (fun v : Euc 2 => fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v)) (childBAnnInl4 e0)) ClosedD2 :=
      (ContinuousLinearMap.apply ℝ Euc4 (childBAnnInl4 e0)).continuous.comp_continuousOn
        (hfd_cont.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          fun v hv => hDisc_sub ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩)
    exact ((innerSL ℝ z_seam.1).continuous.comp_continuousOn (euc4FstCLM.continuous.comp_continuousOn h1)).congr
      fun v _ => real_inner_comm _ _
  obtain ⟨v_min, hvmin_mem, hvmin⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hfin_cont
  let κ_sec : ℝ := f_in v_min
  have hκ_pos : 0 < κ_sec := (hΦtr_jac v_min (mem_closedBall_zero_iff.mp hvmin_mem)).2.2.2
  have hκ_ge : ∀ v ∈ ClosedD2, κ_sec ≤ f_in v := fun v hv => isMinOn_iff.mp hvmin v hv
  obtain ⟨e_tr, he_max, he_src, he_tgt, he_symm, he_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv hWtr_open (hΦtr_cd0.mono hWtr_sub0).contMDiffOn
      (hΦtr_inj0.mono hWtr_sub0) (fun z hz => by simpa using hΦtr_bij0 z (hWtr_sub0 hz))
  let W_b : Set Euc4 := e_tr.source
  let T_inv : Euc4 → Euc4 := e_tr
  have hWb_open : IsOpen W_b := e_tr.open_source
  have hTinv_cd : ContDiffOn ℝ ∞ T_inv W_b :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas he_max)
  have hTinv_map : ∀ q ∈ W_b, T_inv q ∈ W_tr ∧ Φ_tr (T_inv q) = q := fun q hq => by
    have hmem : T_inv q ∈ W_tr := by rw [← he_tgt]; exact e_tr.map_source hq
    exact ⟨hmem, by rw [← he_symm _ hmem]; exact e_tr.left_inv hq⟩
  have hTinv_bij : ∀ q ∈ W_b, Function.Bijective (fderiv ℝ T_inv q) := fun q hq => by
    have h1 := hTinv_map q hq
    have hfd_comp : (fderiv ℝ Φ_tr (T_inv q)).comp (fderiv ℝ T_inv q) = ContinuousLinearMap.id ℝ Euc4 :=
      ((((hΦtr_cd0.mono hWtr_sub0).contDiffAt (hWtr_open.mem_nhds h1.1)).differentiableAt (by simp)).hasFDerivAt.comp q
        ((hTinv_cd.contDiffAt (hWb_open.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt).unique
        ((hasFDerivAt_id q).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hWb_open.mem_nhds hq) fun x hx => (hTinv_map x hx).2))
    have hinj : Function.Injective (fderiv ℝ T_inv q) := fun a b hab => by
      have h3 : ∀ x, fderiv ℝ Φ_tr (T_inv q) (fderiv ℝ T_inv q x) = x := fun x => congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd_comp
      simpa only [h3] using congrArg (fderiv ℝ Φ_tr (T_inv q)) hab
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hDisc_b : euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2) ⊆ W_b := by
    rintro _ ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩; rw [show W_b = Φ_tr '' W_tr from he_src]
    exact ⟨euc2ProdToEuc4 (p_0, v), hDisc_sub ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩, hΦtr_seam v (mem_closedBall_zero_iff.mp hv)⟩
  have hTinv_seam : ∀ v ∈ ClosedD2, T_inv (euc2ProdToEuc4 (u_seam, v)) = euc2ProdToEuc4 (p_0, v) := fun v hv => by
    rw [← hΦtr_seam v (mem_closedBall_zero_iff.mp hv)]; exact he_apply _ (hDisc_sub ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩)
  obtain ⟨_, δ_inv, ε_inv, _, M_inv, hδinv0, hεinv0, _, _, hMinv1, hBox_Wb, hBox_inv_est, hDeriv_inv⟩ :=
    childBAnn_seamTransition_estimates T_inv hWb_open u_seam p_0 hDisc_b hTinv_cd hTinv_bij hTinv_seam
  have hAinv_coord0 : ∀ v ∈ ClosedD2, ∀ w : Euc 2,
      (euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v)) (childBAnnInl4 w))) 0 =
        inner ℝ z_seam.1 w / f_in v := fun v hv w => by
    let q_b := euc2ProdToEuc4 (u_seam, v); let q_t := euc2ProdToEuc4 (p_0, v)
    have hqb : q_b ∈ W_b := hDisc_b ⟨(u_seam, v), ⟨rfl, hv⟩, rfl⟩
    have hqt : q_t ∈ W_tr := hDisc_sub ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩
    have hfd_comp : (fderiv ℝ Φ_tr q_t).comp (fderiv ℝ T_inv q_b) = ContinuousLinearMap.id ℝ Euc4 := by
      have hT_eq : T_inv q_b = q_t := hTinv_seam v hv
      have hΦ_diff : DifferentiableAt ℝ Φ_tr (T_inv q_b) :=
        hT_eq.symm ▸ ((hΦtr_cd0.mono hWtr_sub0).contDiffAt (hWtr_open.mem_nhds hqt)).differentiableAt (by simp)
      have h1 := (hΦ_diff.hasFDerivAt.comp q_b
        ((hTinv_cd.contDiffAt (hWb_open.mem_nhds hqb)).differentiableAt (by simp)).hasFDerivAt).unique
        ((hasFDerivAt_id q_b).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hWb_open.mem_nhds hqb) fun x hx => (hTinv_map x hx).2))
      rwa [hT_eq] at h1
    let d := euc4FstCLM (fderiv ℝ T_inv q_b (childBAnnInl4 w))
    let k_v := euc4SndCLM (fderiv ℝ T_inv q_b (childBAnnInl4 w))
    have hsplit : fderiv ℝ T_inv q_b (childBAnnInl4 w) = childBAnnInl4 d + childBAnnInr4 k_v := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (fderiv ℝ T_inv q_b (childBAnnInl4 w))]
      change euc2ProdToEuc4CLM (d, k_v) = euc2ProdToEuc4CLM (d, 0) + euc2ProdToEuc4CLM (0, k_v)
      rw [← map_add]; congr 1; exact Prod.ext (add_zero _).symm (zero_add _).symm
    have hAw : euc4FstCLM (fderiv ℝ Φ_tr q_t (childBAnnInl4 d)) = w := by
      have h1 : fderiv ℝ Φ_tr q_t (fderiv ℝ T_inv q_b (childBAnnInl4 w)) = childBAnnInl4 w :=
        congrArg (fun L : Euc4 →L[ℝ] Euc4 => L (childBAnnInl4 w)) hfd_comp
      rw [hsplit, map_add, show fderiv ℝ Φ_tr q_t (childBAnnInr4 k_v) = childBAnnInr4 k_v from
        (hΦtr_jac v (mem_closedBall_zero_iff.mp hv)).1 k_v] at h1
      have h3 := congrArg euc4FstCLM h1
      rwa [map_add, show euc4FstCLM (childBAnnInr4 k_v) = 0 from childBAnn_euc4Fst_mk 0 k_v, add_zero,
        show euc4FstCLM (childBAnnInl4 w) = w from childBAnn_euc4Fst_mk w 0] at h3
    have hd_decomp : d = d 0 • e0 + d 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
    have hinner : inner ℝ w z_seam.1 = d 0 * f_in v := by
      have he1_zero : inner ℝ (euc4FstCLM (fderiv ℝ Φ_tr q_t (childBAnnInl4 e1))) z_seam.1 = 0 :=
        (hΦtr_jac v (mem_closedBall_zero_iff.mp hv)).2.2.1
      conv_lhs => rw [← hAw, hd_decomp]
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
        inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      rw [he1_zero, mul_zero, add_zero]
    change d 0 = inner ℝ z_seam.1 w / f_in v
    rw [real_inner_comm w z_seam.1, hinner, mul_div_cancel_right₀ _ (lt_of_lt_of_le hκ_pos (hκ_ge v hv)).ne']
  refine ⟨W_tr, Φ_tr, δ_0, ε_0, c_A, M_T, κ_sec, hWtr_open, hDisc_sub, hΦtr_cd0.mono hWtr_sub0,
    fun q hq => hΦtr_bij0 q (hWtr_sub0 hq), hΦtr_inj0.mono hWtr_sub0,
    fun q hq => ⟨hq.1.1.2, (hΦtr_compat0 q (hWtr_sub0 hq)).2⟩,
    fun v hv => hΦtr_seam v (mem_closedBall_zero_iff.mp hv),
    hδ0, hε0, hε0_le, hcA, hMT1, hκ_pos, hBox_Wtr, hBox_est, hDeriv_est,
    fun v hv => ⟨hκ_ge v hv, (hΦtr_jac v (mem_closedBall_zero_iff.mp hv)).2.2.1⟩, ?_⟩
  intro θ_sec hθ0 hθ1
  have hδj0 : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
  have hu_norm : ‖u_seam‖ < 1 := by
    calc ‖u_seam‖ ≤ ‖(S1.C k).u j‖ + ‖(S1.δ k).1 j • z_seam.1‖ := norm_add_le _ _
      _ = ‖(S1.C k).u j‖ + (S1.δ k).1 j := by rw [norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one]
      _ < 1 := (S1.C k).size_in (S1.δ k) j
  have hgap_ex : ∃ ρ_punc > 0, ∀ m : Fin (S1.C k).g, m ≠ j → (S1.δ k).1 m + ρ_punc < ‖u_seam - (S1.C k).u m‖ := by
    by_cases hne : (Finset.univ.filter (fun m : Fin (S1.C k).g => m ≠ j)).Nonempty
    · let f : Fin (S1.C k).g → ℝ := fun m => ‖u_seam - (S1.C k).u m‖ - (S1.δ k).1 m
      let ρ_0 := (Finset.univ.filter (fun m : Fin (S1.C k).g => m ≠ j)).inf' hne f
      have hρ0_pos : 0 < ρ_0 := by
        obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_inf' hne f
        have hmj : m ≠ j := (Finset.mem_filter.mp hm).2
        have hgap := (S1.C k).size_gap (S1.δ k) hmj.symm
        dsimp only at hgap
        have htri := norm_add_le ((S1.C k).u j - u_seam) (u_seam - (S1.C k).u m)
        rw [sub_add_sub_cancel, norm_sub_rev ((S1.C k).u j) u_seam] at htri
        have hdj : ‖u_seam - (S1.C k).u j‖ = (S1.δ k).1 j := by
          dsimp only [u_seam]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le,
            norm_eq_one_of_boundaryS1 z_seam, mul_one]
        dsimp only [ρ_0]; rw [hm_eq]; dsimp only [f]; linarith
      refine ⟨ρ_0 / 2, half_pos hρ0_pos, fun m hm => ?_⟩
      have hle : ρ_0 ≤ f m := Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)
      dsimp only [f] at hle; linarith
    · refine ⟨1, zero_lt_one, fun m hm => False.elim (hne ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩)⟩
  obtain ⟨ρ_punc, hρpunc0, hρpunc⟩ := hgap_ex
  let c_0 : ℝ := 1 / (8 * M_inv); have hc0_pos : 0 < c_0 := by positivity
  have hsin_pos : 0 < Real.sin (s31cMerTubeSeamAngle / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos s31cMerTubeSeamAngle_bounds.1) (by linarith [s31cMerTubeSeamAngle_bounds.2, Real.pi_pos])
  let C_inv_2 : ℝ := M_inv * (1 + 2 / c_0 + 2 / c_0 ^ 2); have hCinv2_pos : 0 < C_inv_2 := by positivity
  let C_ψ : ℝ := 2 * M_inv * (1 + 1 / c_0 ^ 2); have hCψ_pos : 0 < C_ψ := by positivity
  let r_half : ℝ := min (min (δ_inv / 2) ((1 - ‖u_seam‖) / 2))
    (min (ρ_punc / 2) (min (θ_sec / (8 * M_T * C_inv_2))
      (min (s31cMerTubeSeamAngle / (8 * M_inv * (1 + 1 / c_0 ^ 2)))
        (Real.sin (s31cMerTubeSeamAngle / 2) * θ_sec / (4 * M_T * C_ψ ^ 2)))))
  let ε_sec : ℝ := min ε_0 (min ε_inv (1 / (8 * M_inv)))
  have hrh0 : 0 < r_half := lt_min (lt_min (by positivity) (by linarith))
    (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (div_pos s31cMerTubeSeamAngle_bounds.1 (by positivity))
        (div_pos (mul_pos hsin_pos hθ0) (by positivity)))))
  have hεsec0 : 0 < ε_sec := lt_min hε0 (lt_min hεinv0 (by positivity))
  have hBox_sub_Wb : childBAnnProdBox u_seam r_half (1 + ε_sec) ⊆ W_b := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    refine hBox_Wb ⟨(u, v), ⟨Metric.closedBall_subset_closedBall (by have : r_half ≤ δ_inv / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith) hu,
      Metric.closedBall_subset_closedBall (by have : ε_sec ≤ ε_inv := (min_le_right _ _).trans (min_le_left _ _); linarith) hv⟩, rfl⟩
  have hBox_sub_Unat : childBAnnProdBox u_seam r_half (1 + ε_sec) ⊆ U_nat := fun q hq => by
    have h1 := hTinv_map q (hBox_sub_Wb hq); rw [← h1.2]; exact h1.1.1.1.2
  refine ⟨r_half, ε_sec, hrh0, hεsec0, min_le_left _ _, hBox_sub_Unat, fun u hu_pos hu_le hcone => ?_⟩
  have hu_strict : u ∈ cdx25B_strictBase S1 k := by
    refine ⟨?_, fun m => ?_⟩
    · have h1 : r_half ≤ (1 - ‖u_seam‖) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have htri := norm_add_le (u - u_seam) u_seam; rw [sub_add_cancel] at htri; linarith
    · by_cases hmj : m = j
      · subst hmj
        have hsq : ‖u - (S1.C k).u m‖ ^ 2 = ((S1.δ k).1 m) ^ 2 +
            2 * (S1.δ k).1 m * inner ℝ z_seam.1 (u - u_seam) + ‖u - u_seam‖ ^ 2 := by
          rw [show u - (S1.C k).u m = (S1.δ k).1 m • z_seam.1 + (u - u_seam) by dsimp only [u_seam]; abel,
            norm_add_sq_real, norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z_seam,
            mul_one, inner_smul_left]; simp; ring
        nlinarith only [hsq, hδj0, hcone, mul_pos hθ0 hu_pos, hu_pos, norm_nonneg (u - (S1.C k).u m)]
      · have h1 : r_half ≤ ρ_punc / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have htri' := norm_add_le (u_seam - u) (u - (S1.C k).u m)
        rw [sub_add_sub_cancel, norm_sub_rev u_seam u] at htri'
        linarith [hρpunc m hmj]
  refine ⟨hu_strict, fun v hv1 hv2 => ?_⟩
  have hqv_box : euc2ProdToEuc4 (u, v) ∈ childBAnnProdBox u_seam r_half (1 + ε_sec) :=
    ⟨(u, v), ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_le, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
  have hqv_Unat : euc2ProdToEuc4 (u, v) ∈ U_nat := hBox_sub_Unat hqv_box
  have hqv_Wb : euc2ProdToEuc4 (u, v) ∈ W_b := hBox_sub_Wb hqv_box
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, hEq⟩
    have hp_Unat : handleToEuc4 p ∈ U_nat :=
      hRet_Unat ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
    have hz_eq : handleToEuc4 p = euc2ProdToEuc4 (u, v) := hUnat_inj hp_Unat hqv_Unat hEq
    have hv_eq : p.2.1 = v := by simpa only [handleToEuc4, childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hz_eq
    have hpv : ‖v‖ ≤ 1 := hv_eq ▸ mem_closedBall_zero_iff.mp p.2.2
    linarith
  · have hT_map := hTinv_map _ hqv_Wb
    have hF_eq : F_base (euc2ProdToEuc4 (u, v)) = G_tor (T_inv (euc2ProdToEuc4 (u, v))) := by
      conv_lhs => rw [← hT_map.2]
      exact (hΦtr_compat0 _ (hWtr_sub0 hT_map.1)).2
    rw [hF_eq]
    rintro ⟨y, hy_mod, hEq⟩
    have hy_VG : y ∈ V_G := Metric.self_subset_thickening hrG0 _ hy_mod
    have hchart_eq : s31cMerTubeChart4D isB (T_inv (euc2ProdToEuc4 (u, v))) = y :=
      hrG_inj hT_map.1.2 hy_VG hEq.symm
    have hnot_mod : s31cMerTubeChart4D isB (T_inv (euc2ProdToEuc4 (u, v))) ∉ modelPuncturedTorus4D := by
      let q_out := T_inv (euc2ProdToEuc4 (u, v))
      let α_out := (euc4FstCLM q_out) 0
      let ψ_out := (euc4FstCLM q_out) 1
      let v_out := euc4SndCLM q_out
      have hq_rew : q_out = euc2ProdToEuc4 (WithLp.toLp 2 ![α_out, ψ_out], v_out) := by
        ext i; fin_cases i <;> rfl
      have hvout_lt2 : ‖v_out‖ < 2 := hT_map.1.1.2
      have hu_dinv : u ∈ Metric.closedBall u_seam δ_inv := by
        have : r_half ≤ δ_inv / 2 := (min_le_left _ _).trans (min_le_left _ _)
        simpa [Metric.mem_closedBall, dist_eq_norm] using hu_le.trans (by linarith)
      have hv_einv : v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_inv) := by
        have hε_le_inv : ε_sec ≤ ε_inv := (min_le_right _ _).trans (min_le_left _ _)
        exact mem_closedBall_zero_iff.mpr (by linarith)
      have hEst_q := hDeriv_inv u hu_dinv v hv_einv
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ ‖v‖ - 1)] at hEst_q
      change s31cMerTubeChart4D isB q_out ∉ modelPuncturedTorus4D
      rw [hq_rew]
      by_cases hcase : ‖u - u_seam‖ ≤ c_0 * (‖v‖ - 1)
      · refine swMidJ_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one isB α_out ψ_out ?_ hvout_lt2
        have hε_c0 : ε_sec ≤ 1 / (8 * M_inv) := (min_le_right _ _).trans (min_le_right _ _)
        have h1 : 2 * M_inv * (‖u - u_seam‖ + (‖v‖ - 1) ^ 2) ≤ (1 / 2 : ℝ) * (‖v‖ - 1) := by
          have h2 : (‖v‖ - 1) ^ 2 ≤ (1 / (8 * M_inv)) * (‖v‖ - 1) := by nlinarith only [hv1, hv2, hε_c0]
          have h3 : ‖u - u_seam‖ + (‖v‖ - 1) ^ 2 ≤ (1 / (4 * M_inv)) * (‖v‖ - 1) := by
            have hinv_add : 1 / (8 * M_inv) + 1 / (8 * M_inv) = 1 / (4 * M_inv) := by
              field_simp [show M_inv ≠ 0 by linarith]; ring
            dsimp only [c_0] at hcase
            calc ‖u - u_seam‖ + (‖v‖ - 1) ^ 2
                ≤ (1 / (8 * M_inv)) * (‖v‖ - 1) + (1 / (8 * M_inv)) * (‖v‖ - 1) := add_le_add hcase h2
              _ = (1 / (4 * M_inv)) * (‖v‖ - 1) := by rw [← add_mul, hinv_add]
          calc 2 * M_inv * (‖u - u_seam‖ + (‖v‖ - 1) ^ 2)
              ≤ 2 * M_inv * ((1 / (4 * M_inv)) * (‖v‖ - 1)) := mul_le_mul_of_nonneg_left h3 (by linarith)
            _ = (1 / 2 : ℝ) * (‖v‖ - 1) := by field_simp [show M_inv ≠ 0 by linarith]; ring
        have htri := norm_add_le v_out (v - v_out); rw [add_sub_cancel, norm_sub_rev] at htri
        linarith [hEst_q.2.2.2]
      · have hv_u : ‖v‖ - 1 < ‖u - u_seam‖ / c_0 := (lt_div_iff₀ hc0_pos).mpr (by linarith [lt_of_not_ge hcase])
        let v_p : Euc 2 := ‖v‖⁻¹ • v
        have hvp_mem : v_p ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
            inv_mul_cancel₀ (by linarith)]
        have hdv_p : ‖v - v_p‖ = ‖v‖ - 1 := by
          have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
          rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1.le)),
            sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
        have hMain : (θ_sec / M_T) * ‖u - u_seam‖ ≤
            (euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam)))) 0 := by
          rw [hAinv_coord0 v_p hvp_mem (u - u_seam)]
          have hfin_le : f_in v_p ≤ M_T := by
            have h1 := abs_real_inner_le_norm (euc4FstCLM ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v_p))) (childBAnnInl4 e0))) z_seam.1
            rw [norm_eq_one_of_boundaryS1 z_seam, mul_one] at h1
            have he0 : ‖e0‖ = 1 := by
              have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0]
              nlinarith only [hsq, norm_nonneg e0]
            have h2 : ‖euc4FstCLM ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v_p))) (childBAnnInl4 e0))‖ ≤ M_T := by
              have hp_box : euc2ProdToEuc4 (p_0, v_p) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
                ⟨(p_0, v_p), ⟨mem_closedBall_self hδ0.le, Metric.closedBall_subset_closedBall (by linarith) hvp_mem⟩, rfl⟩
              exact (ContinuousLinearMap.le_opNorm (euc4FstCLM.comp ((fderiv ℝ Φ_tr _).comp childBAnnInl4)) e0).trans
                ((mul_le_mul ((childBAnn_opNorm_fst_inl _).trans (hBox_est _ hp_box).2.2.1) he0.le (norm_nonneg _) (by linarith)).trans_eq (mul_one _))
            exact (le_abs_self _).trans (h1.trans h2)
          have hfin_pos : 0 < f_in v_p := lt_of_lt_of_le hκ_pos (hκ_ge v_p hvp_mem)
          calc (θ_sec / M_T) * ‖u - u_seam‖ = (θ_sec * ‖u - u_seam‖) / M_T := by ring
            _ ≤ inner ℝ z_seam.1 (u - u_seam) / M_T := div_le_div_of_nonneg_right hcone (by linarith)
            _ ≤ inner ℝ z_seam.1 (u - u_seam) / f_in v_p :=
                div_le_div_of_nonneg_left (by nlinarith only [hcone, hθ0, hu_pos]) hfin_pos hfin_le
        have hErr_u : ‖(euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))) - p_0) -
            euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam)))‖ ≤
            M_inv * ‖u - u_seam‖ ^ 2 := by
          let g : Euc 2 → Euc 2 := fun x =>
            euc4FstCLM (T_inv (euc2ProdToEuc4 (x, v_p))) -
              euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (x - u_seam)))
          have hbox_x : ∀ x ∈ segment ℝ u_seam u, euc2ProdToEuc4 (x, v_p) ∈ childBAnnProdBox u_seam δ_inv (1 + ε_inv) := fun x hx => by
            refine ⟨(x, v_p), ⟨?_, Metric.closedBall_subset_closedBall (by linarith) hvp_mem⟩, rfl⟩
            exact (convex_closedBall u_seam δ_inv).segment_subset (mem_closedBall_self hδinv0.le) hu_dinv hx
          have hbox_sub_inv : childBAnnProdBox u_seam δ_inv (1 + ε_inv) ⊆ W_b := by
            rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
            exact hBox_Wb ⟨(a, b), ⟨Metric.closedBall_subset_closedBall (by linarith) ha,
              Metric.closedBall_subset_closedBall (by linarith) hb⟩, rfl⟩
          have hfd_inv_lip : ∀ a ∈ childBAnnProdBox u_seam δ_inv (1 + ε_inv),
              ∀ b ∈ childBAnnProdBox u_seam δ_inv (1 + ε_inv),
                ‖fderiv ℝ T_inv a - fderiv ℝ T_inv b‖ ≤ M_inv * ‖a - b‖ := fun a ha b hb =>
            (childBAnnProdBox_convex u_seam δ_inv (1 + ε_inv)).norm_image_sub_le_of_norm_fderiv_le
              (fun q hq => ((hTinv_cd.fderiv_of_isOpen hWb_open (m := ∞) (by simp)).contDiffAt
                (hWb_open.mem_nhds (hbox_sub_inv hq))).differentiableAt (by simp))
              (fun q hq => (hBox_inv_est q hq).2.2.2) hb ha
          have hg_d : ∀ x ∈ segment ℝ u_seam u, HasFDerivAt g
              (euc4FstCLM.comp ((fderiv ℝ T_inv (euc2ProdToEuc4 (x, v_p)) -
                fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p))).comp childBAnnInl4)) x := fun x hx => by
            have hTd := ((hTinv_cd.contDiffAt (hWb_open.mem_nhds (hbox_sub_inv (hbox_x x hx)))).differentiableAt (by simp)).hasFDerivAt
            have h1 := euc4FstCLM.hasFDerivAt.comp x (hTd.comp x (by simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 v_p x))
            have h2 := (euc4FstCLM.comp ((fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p))).comp childBAnnInl4)).hasFDerivAt.comp
              x ((hasFDerivAt_id x).sub_const u_seam)
            exact (h1.sub h2).congr_fderiv (by ext h; simp [sub_apply])
          have hm := (convex_segment u_seam u).norm_image_sub_le_of_norm_fderiv_le (C := M_inv * ‖u - u_seam‖)
            (fun x hx => (hg_d x hx).differentiableAt)
            (fun x hx => by
              rw [(hg_d x hx).fderiv]
              have h0b : euc2ProdToEuc4 (u_seam, v_p) ∈ childBAnnProdBox u_seam δ_inv (1 + ε_inv) :=
                hbox_x u_seam (left_mem_segment ℝ u_seam u)
              refine (childBAnn_opNorm_fst_inl _).trans ((hfd_inv_lip _ (hbox_x x hx) _ h0b).trans ?_)
              have hd_x : ‖euc2ProdToEuc4 (x, v_p) - euc2ProdToEuc4 (u_seam, v_p)‖ = ‖x - u_seam‖ := by
                have := childBAnn_euc4_dist_inl u_seam (x - u_seam) v_p; rwa [add_sub_cancel] at this
              have hx_le : ‖x - u_seam‖ ≤ ‖u - u_seam‖ := by
                rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
                have ha_eq : a = 1 - b := by linarith
                have : a • u_seam + b • u - u_seam = b • (u - u_seam) := by rw [ha_eq]; module
                rw [this, norm_smul, Real.norm_of_nonneg hb]; exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
              rw [hd_x]; exact mul_le_mul_of_nonneg_left hx_le (by linarith))
            (left_mem_segment ℝ u_seam u) (right_mem_segment ℝ u_seam u)
          have hg0 : g u_seam = p_0 := by
            dsimp only [g]; rw [sub_self, map_zero, map_zero, map_zero, sub_zero, hTinv_seam v_p hvp_mem, childBAnn_euc4Fst_mk]
          rw [hg0] at hm; dsimp only [g] at hm
          have hrew : (euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))) -
              euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam)))) - p_0 =
              (euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))) - p_0) -
              euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam))) := by abel
          rw [hrew] at hm; nlinarith only [hm]
        have hErr_v : ‖euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v))) - euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p)))‖ ≤
            M_inv * (‖u - u_seam‖ + (‖v‖ - 1)) * (‖v‖ - 1) := by
          have hseg_w : ∀ w ∈ segment ℝ v_p v, ‖w‖ ≤ 1 + ε_inv ∧ max 0 (‖w‖ - 1) ≤ ‖v‖ - 1 := fun w hw => by
            rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
            have h1 : ‖a • v_p + b • v‖ ≤ ‖v‖ := by
              calc ‖a • v_p + b • v‖ ≤ a * ‖v_p‖ + b * ‖v‖ := by
                    refine (norm_add_le _ _).trans ?_; rw [norm_smul a v_p, norm_smul b v, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
                _ ≤ a * ‖v‖ + b * ‖v‖ := add_le_add (mul_le_mul_of_nonneg_left (by linarith [mem_closedBall_zero_iff.mp hvp_mem]) ha) le_rfl
                _ = ‖v‖ := by rw [← add_mul, hab, one_mul]
            exact ⟨h1.trans (mem_closedBall_zero_iff.mp hv_einv), max_le (by linarith) (by linarith)⟩
          have hg_d : ∀ w ∈ segment ℝ v_p v, HasFDerivAt (fun x => euc4FstCLM (T_inv (euc2ProdToEuc4 (u, x))))
              (euc4FstCLM.comp ((fderiv ℝ T_inv (euc2ProdToEuc4 (u, w))).comp childBAnnInr4)) w := fun w hw => by
            have hmem : euc2ProdToEuc4 (u, w) ∈ W_b :=
              hBox_Wb ⟨(u, w), ⟨Metric.closedBall_subset_closedBall (by linarith) hu_dinv,
                mem_closedBall_zero_iff.mpr (by linarith [(hseg_w w hw).1])⟩, rfl⟩
            exact euc4FstCLM.hasFDerivAt.comp w
              ((((hTinv_cd.contDiffAt (hWb_open.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt).comp w (childBAnn_hasFDerivAt_prod_inr u w))
          have hm := (convex_segment v_p v).norm_image_sub_le_of_norm_fderiv_le
            (fun w hw => (hg_d w hw).differentiableAt)
            (fun w hw => by
              rw [(hg_d w hw).fderiv]
              exact ((hDeriv_inv u hu_dinv w (mem_closedBall_zero_iff.mpr (hseg_w w hw).1)).1).trans
                (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hseg_w w hw).2) (by linarith)))
            (left_mem_segment ℝ v_p v) (right_mem_segment ℝ v_p v)
          rwa [hdv_p] at hm
        have hErr_tot : ‖(euc4FstCLM q_out - p_0) -
            euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam)))‖ ≤
            C_inv_2 * ‖u - u_seam‖ ^ 2 := by
          have htri := norm_add_le (euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v))) - euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))))
            ((euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))) - p_0) -
              euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam))))
          have hrew : (euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v))) - euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p)))) +
              ((euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v_p))) - p_0) -
                euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam)))) =
              (euc4FstCLM q_out - p_0) -
                euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam))) := by abel
          rw [hrew] at htri
          have hvu_le : ‖v‖ - 1 ≤ ‖u - u_seam‖ / c_0 := hv_u.le
          have hsq_v : (‖u - u_seam‖ + (‖v‖ - 1)) * (‖v‖ - 1) ≤ (1 / c_0 + 1 / c_0 ^ 2) * ‖u - u_seam‖ ^ 2 := by
            have h1 : ‖u - u_seam‖ + (‖v‖ - 1) ≤ (1 + 1 / c_0) * ‖u - u_seam‖ := by
              linarith [hvu_le, show (1 + 1 / c_0) * ‖u - u_seam‖ = ‖u - u_seam‖ + ‖u - u_seam‖ / c_0 by ring]
            have h2 := mul_le_mul h1 hvu_le (by linarith) (by positivity)
            have h3 : (1 + 1 / c_0) * ‖u - u_seam‖ * (‖u - u_seam‖ / c_0) = (1 / c_0 + 1 / c_0 ^ 2) * ‖u - u_seam‖ ^ 2 := by
              ring
            linarith
          have hC : M_inv * (1 + 1 / c_0 + 1 / c_0 ^ 2) ≤ C_inv_2 := by
            dsimp only [C_inv_2]
            exact mul_le_mul_of_nonneg_left
              (by linarith [div_pos one_pos hc0_pos, div_pos one_pos (sq_pos_of_pos hc0_pos),
                show 2 / c_0 = 2 * (1 / c_0) by ring, show 2 / c_0 ^ 2 = 2 * (1 / c_0 ^ 2) by ring])
              (by linarith)
          nlinarith only [htri, hErr_u, hErr_v, hsq_v, hC, hMinv1, sq_nonneg ‖u - u_seam‖]
        have hErr_coord0 : |(α_out - s31cMerTubeSeamAlpha) -
            (euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam)))) 0| ≤
            C_inv_2 * ‖u - u_seam‖ ^ 2 := by
          have hle := (PiLp.norm_apply_le ((euc4FstCLM q_out - p_0) -
            euc4FstCLM (fderiv ℝ T_inv (euc2ProdToEuc4 (u_seam, v_p)) (childBAnnInl4 (u - u_seam)))) (0 : Fin 2)).trans hErr_tot
          simpa [Real.norm_eq_abs, α_out, p_0] using hle
        have hr_C : C_inv_2 * r_half ≤ θ_sec / (8 * M_T) :=
          (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
            hCinv2_pos.le).trans_eq (by field_simp [hCinv2_pos.ne', show M_T ≠ 0 by linarith])
        have hα_lo : (θ_sec / (2 * M_T)) * ‖u - u_seam‖ ≤ α_out - s31cMerTubeSeamAlpha := by
          have h1 : C_inv_2 * ‖u - u_seam‖ ^ 2 ≤ (θ_sec / (8 * M_T)) * ‖u - u_seam‖ := by
            have h1a : C_inv_2 * ‖u - u_seam‖ ≤ θ_sec / (8 * M_T) :=
              (mul_le_mul_of_nonneg_left hu_le hCinv2_pos.le).trans hr_C
            nlinarith only [h1a, hu_pos]
          have h2 : (θ_sec / (2 * M_T)) * ‖u - u_seam‖ + (θ_sec / (8 * M_T)) * ‖u - u_seam‖ ≤ (θ_sec / M_T) * ‖u - u_seam‖ := by
            have hpos_q : 0 < θ_sec / M_T := div_pos hθ0 (by linarith)
            have hrew1 : θ_sec / (2 * M_T) = (1 / 2) * (θ_sec / M_T) := by ring
            have hrew2 : θ_sec / (8 * M_T) = (1 / 8) * (θ_sec / M_T) := by ring
            rw [hrew1, hrew2]; nlinarith only [hpos_q, hu_pos]
          linarith [(abs_le.mp hErr_coord0).1, hMain, h1, h2]
        have hq_norm_bd : ‖euc4FstCLM q_out - p_0‖ ≤ C_ψ * ‖u - u_seam‖ := by
          have hvu_sq : (‖v‖ - 1) ^ 2 ≤ (1 / c_0 ^ 2) * ‖u - u_seam‖ ^ 2 := by
            rw [sq]
            exact (mul_le_mul hv_u.le hv_u.le (by linarith) (by positivity)).trans_eq (by ring)
          have hu_le1 : ‖u - u_seam‖ ≤ 1 := by
            have : r_half ≤ (1 - ‖u_seam‖) / 2 := (min_le_left _ _).trans (min_le_right _ _)
            linarith [norm_nonneg u_seam]
          have hsq_le : ‖u - u_seam‖ ^ 2 ≤ ‖u - u_seam‖ := by nlinarith only [hu_pos, hu_le1]
          have hvu_lin : (‖v‖ - 1) ^ 2 ≤ (1 / c_0 ^ 2) * ‖u - u_seam‖ :=
            hvu_sq.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))
          have hsum_le : ‖u - u_seam‖ + (‖v‖ - 1) ^ 2 ≤ (1 + 1 / c_0 ^ 2) * ‖u - u_seam‖ := by
            linarith [hvu_lin, show (1 + 1 / c_0 ^ 2) * ‖u - u_seam‖ = ‖u - u_seam‖ + (1 / c_0 ^ 2) * ‖u - u_seam‖ by ring]
          change ‖euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v))) - p_0‖ ≤ C_ψ * ‖u - u_seam‖
          calc ‖euc4FstCLM (T_inv (euc2ProdToEuc4 (u, v))) - p_0‖
              ≤ 2 * M_inv * (‖u - u_seam‖ + (‖v‖ - 1) ^ 2) := hEst_q.2.2.1
            _ ≤ 2 * M_inv * ((1 + 1 / c_0 ^ 2) * ‖u - u_seam‖) := mul_le_mul_of_nonneg_left hsum_le (by linarith)
            _ = C_ψ * ‖u - u_seam‖ := by dsimp only [C_ψ]; ring
        have hα_hi : α_out ≤ s31cMerTubeSeamAlpha + s31cMerTubeSeamAngle / 2 := by
          have ha : |α_out - s31cMerTubeSeamAlpha| ≤ C_ψ * ‖u - u_seam‖ :=
            (show |(euc4FstCLM q_out - p_0) 0| ≤ ‖euc4FstCLM q_out - p_0‖ from
              Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans hq_norm_bd
          have h2 : C_ψ * r_half ≤ s31cMerTubeSeamAngle / 4 :=
            (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
              hCψ_pos.le).trans_eq (by dsimp only [C_ψ]; field_simp [show M_inv ≠ 0 by linarith, show (1 + 1 / c_0 ^ 2 : ℝ) ≠ 0 by positivity]; ring)
          linarith [(abs_le.mp ha).2, mul_le_mul_of_nonneg_left hu_le hCψ_pos.le, h2, s31cMerTubeSeamAngle_bounds.1]
        have hψ_cone : ψ_out ^ 2 < 2 * Real.sin (s31cMerTubeSeamAngle / 2) * (α_out - s31cMerTubeSeamAlpha) := by
          have hb : |ψ_out| ≤ C_ψ * ‖u - u_seam‖ := by
            simpa [ψ_out, p_0] using (show |(euc4FstCLM q_out - p_0) 1| ≤ ‖euc4FstCLM q_out - p_0‖ from
              Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans hq_norm_bd
          have hψ_sq : ψ_out ^ 2 ≤ C_ψ ^ 2 * ‖u - u_seam‖ ^ 2 := by nlinarith only [hb, sq_abs ψ_out, abs_nonneg ψ_out, hCψ_pos, hu_pos]
          have h2 : C_ψ ^ 2 * r_half ≤ Real.sin (s31cMerTubeSeamAngle / 2) * θ_sec / (4 * M_T) :=
            (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
              (sq_nonneg C_ψ)).trans_eq (by field_simp [hCψ_pos.ne', show M_T ≠ 0 by linarith])
          have h3 : C_ψ ^ 2 * ‖u - u_seam‖ ^ 2 ≤ (Real.sin (s31cMerTubeSeamAngle / 2) * θ_sec / (4 * M_T)) * ‖u - u_seam‖ := by
            have h3a : C_ψ ^ 2 * ‖u - u_seam‖ ≤ Real.sin (s31cMerTubeSeamAngle / 2) * θ_sec / (4 * M_T) :=
              (mul_le_mul_of_nonneg_left hu_le (sq_nonneg C_ψ)).trans h2
            nlinarith only [h3a, hu_pos]
          have h4 : (Real.sin (s31cMerTubeSeamAngle / 2) * θ_sec / M_T) * ‖u - u_seam‖ ≤
              2 * Real.sin (s31cMerTubeSeamAngle / 2) * (α_out - s31cMerTubeSeamAlpha) :=
            le_trans (le_of_eq (by field_simp [show M_T ≠ 0 by linarith]))
              (mul_le_mul_of_nonneg_left hα_lo (by positivity : (0 : ℝ) ≤ 2 * Real.sin (s31cMerTubeSeamAngle / 2)))
          have hpos_rhs : 0 < (Real.sin (s31cMerTubeSeamAngle / 2) * θ_sec / (4 * M_T)) * ‖u - u_seam‖ := by positivity
          have h4_eq : Real.sin (s31cMerTubeSeamAngle / 2) * θ_sec / M_T = 4 * (Real.sin (s31cMerTubeSeamAngle / 2) * θ_sec / (4 * M_T)) := by ring
          rw [h4_eq] at h4; linarith
        exact swMidJ_merTube_not_mem_modelPuncturedTorus_of_cone isB
          (by linarith [hα_lo, show 0 < (θ_sec / (2 * M_T)) * ‖u - u_seam‖ by positivity])
          hα_hi hψ_cone hvout_lt2
    exact hnot_mod (hchart_eq ▸ hy_mod)

end SeamConeAndSector

/-! ## Section 2: Uniform `T₁` Linear Approximation & Forward / Inward Inner Bounds -/

section SeamTaylorBounds

/-- Second-order Taylor approximation of `T₁(q, v)` around `(p_0, v / ‖v‖)` for `‖v‖ ≥ 1`. -/
theorem swMidJ_seam_T1_taylor_approx
    {Φ_tr : Euc4 → Euc4} {W_tr : Set Euc4} {p_0 u_seam : Euc 2} {δ_0 ε_0 M_T : ℝ}
    (hW_open : IsOpen W_tr) (hΦ_cd : ContDiffOn ℝ ∞ Φ_tr W_tr)
    (hδ0 : 0 < δ_0) (hε0 : 0 < ε_0) (hMT1 : 1 ≤ M_T)
    (hBox : childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_tr)
    (hSeam : ∀ v ∈ ClosedD2, Φ_tr (euc2ProdToEuc4 (p_0, v)) = euc2ProdToEuc4 (u_seam, v))
    (hHess : ∀ z ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0), ‖fderiv ℝ (fderiv ℝ Φ_tr) z‖ ≤ M_T)
    (hInr : ∀ q ∈ Metric.closedBall p_0 δ_0, ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
      ‖euc4FstCLM.comp ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (q, v))).comp childBAnnInr4)‖ ≤
        M_T * (‖q - p_0‖ + max 0 (‖v‖ - 1)))
    {q v : Euc 2} (hq : q ∈ Metric.closedBall p_0 δ_0) (hv1 : 1 ≤ ‖v‖) (hv2 : ‖v‖ ≤ 1 + ε_0) :
    let v_p : Euc 2 := ‖v‖⁻¹ • v
    v_p ∈ ClosedD2 ∧
    ‖(euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam) -
      euc4FstCLM (fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v_p)) (childBAnnInl4 (q - p_0)))‖ ≤
      M_T * ‖q - p_0‖ ^ 2 + M_T * (‖q - p_0‖ + (‖v‖ - 1)) * (‖v‖ - 1) := by
  intro v_p
  have hv_pos : 0 < ‖v‖ := by linarith
  have hvp_mem : v_p ∈ ClosedD2 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  have hdv_p : ‖v - v_p‖ = ‖v‖ - 1 := by
    have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1)),
      sub_mul, one_mul, inv_mul_cancel₀ hv_pos.ne']
  have hbox_sub : childBAnnProdBox p_0 δ_0 (1 + ε_0) ⊆ W_tr := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact hBox ⟨(a, b), ⟨Metric.closedBall_subset_closedBall (by linarith) ha,
      Metric.closedBall_subset_closedBall (by linarith) hb⟩, rfl⟩
  have hErr_q : ‖(euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v_p))) - u_seam) -
      euc4FstCLM (fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v_p)) (childBAnnInl4 (q - p_0)))‖ ≤
      M_T * ‖q - p_0‖ ^ 2 := by
    let g : Euc 2 → Euc 2 := fun x =>
      euc4FstCLM (Φ_tr (euc2ProdToEuc4 (x, v_p))) -
        euc4FstCLM (fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v_p)) (childBAnnInl4 (x - p_0)))
    have hbox_x : ∀ x ∈ segment ℝ p_0 q, euc2ProdToEuc4 (x, v_p) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) := fun x hx =>
      ⟨(x, v_p), ⟨(convex_closedBall p_0 δ_0).segment_subset (mem_closedBall_self hδ0.le) hq hx,
        Metric.closedBall_subset_closedBall (by linarith) hvp_mem⟩, rfl⟩
    have hfd_lip : ∀ a ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0), ∀ b ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
        ‖fderiv ℝ Φ_tr a - fderiv ℝ Φ_tr b‖ ≤ M_T * ‖a - b‖ := fun a ha b hb =>
      (childBAnnProdBox_convex p_0 δ_0 (1 + ε_0)).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => ((hΦ_cd.fderiv_of_isOpen hW_open (m := ∞) (by simp)).contDiffAt
          (hW_open.mem_nhds (hbox_sub hz))).differentiableAt (by simp))
        hHess hb ha
    have hg_d : ∀ x ∈ segment ℝ p_0 q, HasFDerivAt g
        (euc4FstCLM.comp ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (x, v_p)) -
          fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v_p))).comp childBAnnInl4)) x := fun x hx => by
      have hTd := ((hΦ_cd.contDiffAt (hW_open.mem_nhds (hbox_sub (hbox_x x hx)))).differentiableAt (by simp)).hasFDerivAt
      have h1 := euc4FstCLM.hasFDerivAt.comp x (hTd.comp x (by simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 v_p x))
      have h2 := (euc4FstCLM.comp ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v_p))).comp childBAnnInl4)).hasFDerivAt.comp
        x ((hasFDerivAt_id x).sub_const p_0)
      exact (h1.sub h2).congr_fderiv (by ext h; simp [sub_apply])
    have hm := (convex_segment p_0 q).norm_image_sub_le_of_norm_fderiv_le (C := M_T * ‖q - p_0‖)
      (fun x hx => (hg_d x hx).differentiableAt)
      (fun x hx => by
        rw [(hg_d x hx).fderiv]
        have h0b : euc2ProdToEuc4 (p_0, v_p) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
          hbox_x p_0 (left_mem_segment ℝ p_0 q)
        refine (childBAnn_opNorm_fst_inl _).trans ((hfd_lip _ (hbox_x x hx) _ h0b).trans ?_)
        have hd_x : ‖euc2ProdToEuc4 (x, v_p) - euc2ProdToEuc4 (p_0, v_p)‖ = ‖x - p_0‖ := by
          have := childBAnn_euc4_dist_inl p_0 (x - p_0) v_p; rwa [add_sub_cancel] at this
        have hx_le : ‖x - p_0‖ ≤ ‖q - p_0‖ := by
          rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
          have ha_eq : a = 1 - b := by linarith
          have : a • p_0 + b • q - p_0 = b • (q - p_0) := by rw [ha_eq]; module
          rw [this, norm_smul, Real.norm_of_nonneg hb]; exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
        rw [hd_x]; exact mul_le_mul_of_nonneg_left hx_le (by linarith))
      (left_mem_segment ℝ p_0 q) (right_mem_segment ℝ p_0 q)
    have hg0 : g p_0 = u_seam := by
      dsimp only [g]; rw [sub_self, map_zero, map_zero, map_zero, sub_zero, hSeam v_p hvp_mem, childBAnn_euc4Fst_mk]
    rw [hg0] at hm; dsimp only [g] at hm
    have hrew : (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v_p))) -
        euc4FstCLM (fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v_p)) (childBAnnInl4 (q - p_0)))) - u_seam =
        (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v_p))) - u_seam) -
        euc4FstCLM (fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v_p)) (childBAnnInl4 (q - p_0))) := by abel
    rw [hrew] at hm; nlinarith only [hm]
  have hErr_v : ‖euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v_p)))‖ ≤
      M_T * (‖q - p_0‖ + (‖v‖ - 1)) * (‖v‖ - 1) := by
    have hseg_w : ∀ w ∈ segment ℝ v_p v, ‖w‖ ≤ 1 + ε_0 ∧ max 0 (‖w‖ - 1) ≤ ‖v‖ - 1 := fun w hw => by
      rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
      have h1 : ‖a • v_p + b • v‖ ≤ ‖v‖ := by
        calc ‖a • v_p + b • v‖ ≤ a * ‖v_p‖ + b * ‖v‖ := by
              refine (norm_add_le _ _).trans ?_; rw [norm_smul a v_p, norm_smul b v, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ a * ‖v‖ + b * ‖v‖ := add_le_add (mul_le_mul_of_nonneg_left (by linarith [mem_closedBall_zero_iff.mp hvp_mem]) ha) le_rfl
          _ = ‖v‖ := by rw [← add_mul, hab, one_mul]
      exact ⟨h1.trans hv2, max_le (by linarith) (by linarith)⟩
    have hg_d : ∀ w ∈ segment ℝ v_p v, HasFDerivAt (fun x => euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, x))))
        (euc4FstCLM.comp ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (q, w))).comp childBAnnInr4)) w := fun w hw => by
      have hmem : euc2ProdToEuc4 (q, w) ∈ W_tr :=
        hbox_sub ⟨(q, w), ⟨hq, mem_closedBall_zero_iff.mpr (hseg_w w hw).1⟩, rfl⟩
      exact euc4FstCLM.hasFDerivAt.comp w
        ((((hΦ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt).comp w
          (childBAnn_hasFDerivAt_prod_inr q w))
    have hm := (convex_segment v_p v).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hg_d w hw).differentiableAt)
      (fun w hw => by
        rw [(hg_d w hw).fderiv]
        exact (hInr q hq w (mem_closedBall_zero_iff.mpr (hseg_w w hw).1)).trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hseg_w w hw).2) (by linarith)))
      (left_mem_segment ℝ v_p v) (right_mem_segment ℝ v_p v)
    rwa [hdv_p] at hm
  refine ⟨hvp_mem, ?_⟩
  have htri := norm_add_le
    (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v_p))))
    ((euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v_p))) - u_seam) -
      euc4FstCLM (fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v_p)) (childBAnnInl4 (q - p_0))))
  have hrew : (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v_p)))) +
      ((euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v_p))) - u_seam) -
        euc4FstCLM (fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v_p)) (childBAnnInl4 (q - p_0)))) =
      (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam) -
        euc4FstCLM (fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v_p)) (childBAnnInl4 (q - p_0))) := by abel
  rw [hrew] at htri
  linarith

/-- Forward (`α ≥ α_seam`) and inward (`α ≤ α_seam`) inner-product bounds on `T₁(q, v) - u_seam`
along the outward unit normal `z_seam`. -/
lemma swMidJ_seam_T1_inner_bounds
    {Φ_tr : Euc4 → Euc4} {W_tr : Set Euc4} {u_seam : Euc 2} {z_seam : BoundaryS1}
    {δ_0 ε_0 M_T κ_sec : ℝ}
    (hW_open : IsOpen W_tr) (hΦ_cd : ContDiffOn ℝ ∞ Φ_tr W_tr)
    (hδ0 : 0 < δ_0) (hε0 : 0 < ε_0) (hMT1 : 1 ≤ M_T)
    (hBox : childBAnnProdBox (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) (2 * δ_0) (1 + 2 * ε_0) ⊆ W_tr)
    (hSeam : ∀ v ∈ ClosedD2,
      Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)) = euc2ProdToEuc4 (u_seam, v))
    (hHess : ∀ z ∈ childBAnnProdBox (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) δ_0 (1 + ε_0),
      ‖fderiv ℝ (fderiv ℝ Φ_tr) z‖ ≤ M_T)
    (hInr : ∀ q ∈ Metric.closedBall (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) δ_0,
      ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
      ‖euc4FstCLM.comp ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (q, v))).comp childBAnnInr4)‖ ≤
        M_T * (‖q - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ + max 0 (‖v‖ - 1)))
    (hκ : ∀ v ∈ ClosedD2,
      κ_sec ≤ inner ℝ (euc4FstCLM ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)))
        (childBAnnInl4 (WithLp.toLp 2 ![1, 0])))) z_seam.1 ∧
      inner ℝ (euc4FstCLM ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)))
        (childBAnnInl4 (WithLp.toLp 2 ![0, 1])))) z_seam.1 = 0)
    {α ψ : ℝ} {v : Euc 2}
    (hq : WithLp.toLp 2 ![α, ψ] ∈ Metric.closedBall (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) δ_0)
    (hv1 : 1 ≤ ‖v‖) (hv2 : ‖v‖ ≤ 1 + ε_0) :
    let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
    let q : Euc 2 := WithLp.toLp 2 ![α, ψ]
    let err : ℝ := M_T * ‖q - p_0‖ ^ 2 + M_T * (‖q - p_0‖ + (‖v‖ - 1)) * (‖v‖ - 1)
    (s31cMerTubeSeamAlpha ≤ α →
      κ_sec * (α - s31cMerTubeSeamAlpha) - err ≤ inner ℝ z_seam.1 (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam)) ∧
    (α ≤ s31cMerTubeSeamAlpha →
      inner ℝ z_seam.1 (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam) ≤
        -(κ_sec * (s31cMerTubeSeamAlpha - α)) + err) := by
  intro p_0 q err
  obtain ⟨hvp_mem, hApprox⟩ :=
    swMidJ_seam_T1_taylor_approx hW_open hΦ_cd hδ0 hε0 hMT1 hBox hSeam hHess hInr hq hv1 hv2
  let v_p : Euc 2 := ‖v‖⁻¹ • v
  let lin : Euc 2 := euc4FstCLM (fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v_p)) (childBAnnInl4 (q - p_0)))
  have hdecomp : q - p_0 = (α - s31cMerTubeSeamAlpha) • (WithLp.toLp 2 ![(1 : ℝ), 0]) +
      ψ • (WithLp.toLp 2 ![(0 : ℝ), 1]) := by
    ext i; fin_cases i <;> simp [q, p_0]
  have hlin_in : inner ℝ z_seam.1 lin = (α - s31cMerTubeSeamAlpha) *
      inner ℝ (euc4FstCLM ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, v_p)))
        (childBAnnInl4 (WithLp.toLp 2 ![1, 0])))) z_seam.1 := by
    rw [real_inner_comm]
    dsimp only [lin]
    rw [hdecomp, map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    rw [(hκ v_p hvp_mem).2, mul_zero, add_zero]
  have hdiff_in : |inner ℝ z_seam.1 (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam) -
      inner ℝ z_seam.1 lin| ≤ err := by
    rw [← inner_sub_right]
    calc |inner ℝ z_seam.1 ((euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam) - lin)|
        ≤ ‖z_seam.1‖ * ‖(euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam) - lin‖ := abs_real_inner_le_norm _ _
      _ = ‖(euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q, v))) - u_seam) - lin‖ := by rw [norm_eq_one_of_boundaryS1 z_seam, one_mul]
      _ ≤ err := hApprox
  have hκ_vp := (hκ v_p hvp_mem).1
  refine ⟨fun hge => ?_, fun hle => ?_⟩
  · have h1 : κ_sec * (α - s31cMerTubeSeamAlpha) ≤ inner ℝ z_seam.1 lin := by
      rw [hlin_in, mul_comm κ_sec]; exact mul_le_mul_of_nonneg_left hκ_vp (sub_nonneg.mpr hge)
    linarith [(abs_le.mp hdiff_in).1, h1]
  · have h1 : inner ℝ z_seam.1 lin ≤ -(κ_sec * (s31cMerTubeSeamAlpha - α)) := by
      rw [hlin_in]
      have h2 := mul_le_mul_of_nonneg_left hκ_vp (sub_nonneg.mpr hle)
      linarith
    linarith [(abs_le.mp hdiff_in).2, h1]

end SeamTaylorBounds


#print axioms Poincare4DModern.Core.swMidJ_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one
#print axioms Poincare4DModern.Core.swMidJ_merTube_not_mem_modelPuncturedTorus_of_cone
#print axioms Poincare4DModern.Core.swMidJ_merTube_mem_modelPuncturedTorus_of_le_seamAlpha
#print axioms Poincare4DModern.Core.swMidJ_stage1_seamTransition_and_sector_in_chart
#print axioms Poincare4DModern.Core.swMidJ_seam_T1_taylor_approx
#print axioms Poincare4DModern.Core.swMidJ_seam_T1_inner_bounds

end Poincare4DModern.Core
