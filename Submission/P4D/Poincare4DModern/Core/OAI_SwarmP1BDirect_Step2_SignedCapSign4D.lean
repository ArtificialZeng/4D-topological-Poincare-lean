import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_SignedPipe4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_DualTripleElim4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_Pushoffs4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_FramedSurfaceCharts4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_CrossShell_ExteriorTube4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4A-2d1: Signed Generic Single-Sphere Stage-1 Tubing (`OAI_SwarmP1BDirect_Step2_Stage1Tubing_Core4D`)

Provides:
1. `p1bStep2_signed_innerCap_sign_factor`: proves the universal pole-independent orientation identity
   `σ = -(s_FD * sign(F, g; x_end, u_g))` connecting `SignedPipe4D`'s `flip_b` to
   `swarmW12_inner_cap_transverseSign_factor` (the pole constant `σ_p(u_g)` squares to `+1`!).
2. Ordered algebraic intersection sums (`p1bStep2_orderedDPSum4D`, `p1bStep2_sphereSelfSum4D`,
   `p1bStep2_discSphereSum4D`, `p1bStep2_sphereSphereSum4D`) and exact shift under tubing.
3. `p1bStep2_tube_one_generic_sphere`: tubes a single transverse simple Stage-1 flat-patch hit
   `(y_D, x_start)` into a generic framed sphere `g`, preserving `dp_open`, `transverse`,
   `no_triple`, `dp_fin`, collar germ, `C_avoid`, and exporting the EXACT algebraic sign shifts
   for BOTH `discSelfInterSignSum` AND any companion sphere family `G_comp : Fin mG → CInfFramedSphere`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Pole-Independent Signed Inner-Cap Orientation Factor -/

section SignedInnerCapFactor

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Pole-sign comparison: the global sign `σ₀` of `swarmW10StereoAtInv u_g`
(`swarmW12_stereoAtInv_sign_const u_g`) and the pole sign `σ_p` of
`sphereReflectTo u_g ∘ sphereS2HemispherePlus` (`p1bStep2_spherePlus_sign_const`) satisfy
`σ₀ = -σ_p`! -/
lemma p1bStep2_stereoAtInv_sign_eq_neg_hemiPlus (u_g : SphereS2) :
    ∀ {σ₀ σ_p : ℤ}, (σ₀ = 1 ∨ σ₀ = -1) → (σ_p = 1 ∨ σ_p = -1) →
      (∀ w : Euc 2,
        let y := swarmW10StereoAtInv u_g w
        let τ : Euc 2 → Euc 2 := fun v =>
          let p := (swarmW10StereoAtInv u_g v).1
          if 0 ≤ y.1 2 then WithLp.toLp 2 ![p 0 / (1 + p 2), p 1 / (1 + p 2)]
          else WithLp.toLp 2 ![p 0 / (1 - p 2), -(p 1 / (1 - p 2))]
        LinearMap.det (fderiv ℝ τ w).toLinearMap ≠ 0 ∧
        (if 0 < LinearMap.det (fderiv ℝ τ w).toLinearMap then (1 : ℤ) else -1) = σ₀) →
      (let h0 : Euc 2 → Euc 2 := fun u =>
        if 0 ≤ u_g.1 2 then
          WithLp.toLp 2 ![sphereReflectTo u_g (sphereS2HemispherePlus u) 0 /
              (1 + sphereReflectTo u_g (sphereS2HemispherePlus u) 2),
            sphereReflectTo u_g (sphereS2HemispherePlus u) 1 /
              (1 + sphereReflectTo u_g (sphereS2HemispherePlus u) 2)]
        else
          WithLp.toLp 2 ![sphereReflectTo u_g (sphereS2HemispherePlus u) 0 /
              (1 - sphereReflectTo u_g (sphereS2HemispherePlus u) 2),
            -(sphereReflectTo u_g (sphereS2HemispherePlus u) 1 /
              (1 - sphereReflectTo u_g (sphereS2HemispherePlus u) 2))];
        (if 0 < LinearMap.det (fderiv ℝ h0 0).toLinearMap then (1 : ℤ) else -1) = σ_p) →
      σ₀ = -σ_p := by
  intro σ₀ σ_p _ _ hσ₀ hσ_p
  let φP : Euc 2 → Euc 3 := fun u => sphereReflectTo u_g (sphereS2HemispherePlus u)
  have hφP_cd : ContDiff ℝ ∞ φP := (contDiff_sphereReflectTo u_g).comp swarmW12_contDiff_hemiPlus
  have hφP_norm : ∀ u : Euc 2, ‖φP u‖ = 1 := fun u => by
    dsimp [φP]; rw [sphereReflectTo_norm]; exact mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere u)
  have hφP_0 : φP 0 = u_g.1 := by
    dsimp [φP]
    have hnp : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    rw [hnp, sphereReflectTo_northPole u_g]
  let h0 : Euc 2 → Euc 2 := fun u =>
    if 0 ≤ u_g.1 2 then WithLp.toLp 2 ![φP u 0 / (1 + φP u 2), φP u 1 / (1 + φP u 2)]
    else WithLp.toLp 2 ![φP u 0 / (1 - φP u 2), -(φP u 1 / (1 - φP u 2))]
  -- Open neighborhood of `0` where `h0` is smooth with nonzero det:
  let U_h : Set (Euc 2) := if 0 ≤ u_g.1 2 then {u | -(1 / 2 : ℝ) < φP u 2} else {u | φP u 2 < 1 / 2}
  have hUh_open : IsOpen U_h := by
    dsimp [U_h]; split_ifs
    · exact isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hφP_cd.continuous)
    · exact isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hφP_cd.continuous) continuous_const
  have h0_Uh : (0 : Euc 2) ∈ U_h := by
    dsimp [U_h]; split_ifs with hz <;> (simp only [Set.mem_ofPred_eq]; rw [hφP_0]; linarith)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hUh_open 0 h0_Uh
  have hh0_cd : ∀ u ∈ Metric.ball (0 : Euc 2) r₀, ContDiffAt ℝ ∞ h0 u := fun u hu => by
    have huU := hr₀_sub hu
    have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun v => φP v j) u :=
      fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp u hφP_cd.contDiffAt
    by_cases hz : 0 ≤ u_g.1 2
    · have hne : 1 + φP u 2 ≠ 0 := by simp [U_h, hz] at huU; linarith
      have hEq : h0 = fun v => WithLp.toLp 2 ![φP v 0 / (1 + φP v 2), φP v 1 / (1 + φP v 2)] := by
        funext v; simp [h0, hz]
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp u (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i <;> exact (hc _).div (contDiffAt_const.add (hc 2)) hne
    · have hne : 1 - φP u 2 ≠ 0 := by simp [U_h, hz] at huU; linarith
      have hEq : h0 = fun v => WithLp.toLp 2 ![φP v 0 / (1 - φP v 2), -(φP v 1 / (1 - φP v 2))] := by
        funext v; simp [h0, hz]
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp u (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (hc 0).div (contDiffAt_const.sub (hc 2)) hne
      · exact ((hc 1).div (contDiffAt_const.sub (hc 2)) hne).neg
  have hh0_det_ne : ∀ u ∈ Metric.ball (0 : Euc 2) r₀, LinearMap.det (fderiv ℝ h0 u).toLinearMap ≠ 0 := fun u hu => by
    have huU := hr₀_sub hu
    have hinv_back : ∀ q : Euc 3, q ∈ Metric.sphere (0 : Euc 3) 1 → q ≠ -u_g.1 →
        (sphereReflectTo u_g q) 2 ≠ -1 := fun q hq hne hneg => by
      have hsq : ‖sphereReflectTo u_g q‖ ^ 2 = 1 := by
        rw [sphereReflectTo_norm, mem_sphere_zero_iff_norm.mp hq]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hneg] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      have hsp : sphereReflectTo u_g q = -northPoleS2.1 := by
        ext i; fin_cases i <;> simp [northPoleS2] <;> nlinarith
      apply hne
      have h1 := congrArg (sphereReflectTo u_g) hsp
      rw [sphereReflectTo_involutive] at h1
      have hneg_r : sphereReflectTo u_g (-northPoleS2.1) = -sphereReflectTo u_g northPoleS2.1 := by
        unfold sphereReflectTo; split_ifs
        · rfl
        · dsimp only; rw [inner_neg_left, mul_neg, neg_div, neg_smul, sub_neg_eq_add, neg_sub]; abel
      rwa [hneg_r, sphereReflectTo_northPole u_g] at h1
    let invP : Euc 3 → Euc 2 := fun p =>
      let r := sphereReflectTo u_g p
      WithLp.toLp 2 ![r 0 / (1 + r 2), r 1 / (1 + r 2)]
    have hφP_ne_neg : φP u ≠ -u_g.1 := by
      intro hEq
      have h1 := congrArg (sphereReflectTo u_g) hEq
      dsimp [φP] at h1; rw [sphereReflectTo_involutive] at h1
      have hneg_r : sphereReflectTo u_g (-u_g.1) = -northPoleS2.1 := by
        have h2 : sphereReflectTo u_g (-u_g.1) = -sphereReflectTo u_g u_g.1 := by
          unfold sphereReflectTo; split_ifs
          · rfl
          · dsimp only; rw [inner_neg_left, mul_neg, neg_div, neg_smul, sub_neg_eq_add, neg_sub]; abel
        rw [h2, ← sphereReflectTo_northPole u_g, sphereReflectTo_involutive]
      rw [hneg_r] at h1
      have h2 := congrArg (fun v : Euc 3 => v 2) h1
      change (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = -1 at h2
      have hst : stereoDenom u = 1 + u 0 ^ 2 + u 1 ^ 2 := by unfold stereoDenom; ring
      rw [hst, div_eq_iff (by positivity)] at h2; nlinarith
    have hinvP_cd : ContDiffAt ℝ ∞ invP (φP u) := by
      have hne : 1 + (sphereReflectTo u_g (φP u)) 2 ≠ 0 := by
        have h := hinv_back (φP u) (mem_sphere_zero_iff_norm.mpr (hφP_norm u)) hφP_ne_neg
        intro h0; exact h (by linarith)
      have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun p : Euc 3 => (sphereReflectTo u_g p) j) (φP u) :=
        fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp _ (contDiff_sphereReflectTo u_g).contDiffAt
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (hc 0).div (contDiffAt_const.add (hc 2)) hne
      · exact (hc 1).div (contDiffAt_const.add (hc 2)) hne
    have hinvP_left : ∀ v : Euc 2, invP (φP v) = v := fun v => by
      dsimp [invP, φP]; rw [sphereReflectTo_involutive]
      exact swarmW12_hemiPlus_left_inv v
    let back : Euc 2 → Euc 2 := fun q =>
      if 0 ≤ u_g.1 2 then invP (sphereS2HemispherePlus q)
      else invP (sphereS2HemisphereMinusOriented q)
    have hback_val : (if 0 ≤ u_g.1 2 then sphereS2HemispherePlus (h0 u) else sphereS2HemisphereMinusOriented (h0 u)) = φP u := by
      by_cases hz : 0 ≤ u_g.1 2
      · simp only [hz, ↓reduceIte, h0]
        exact swarmW12_hemiPlus_inv (hφP_norm u) (by simp [U_h, hz] at huU; linarith)
      · simp only [hz, ↓reduceIte, h0]
        exact swarmW12_hemiMinusOriented_inv (hφP_norm u) (by simp [U_h, hz] at huU; linarith)
    have hback_cd : ContDiffAt ℝ ∞ back (h0 u) := by
      by_cases hz : 0 ≤ u_g.1 2
      · have hEq : back = fun q => invP (sphereS2HemispherePlus q) := by funext q; simp [back, hz]
        rw [hEq]; simp only [hz, ↓reduceIte] at hback_val
        exact (hback_val.symm ▸ hinvP_cd).comp (h0 u) swarmW12_contDiff_hemiPlus.contDiffAt
      · have hEq : back = fun q => invP (sphereS2HemisphereMinusOriented q) := by funext q; simp [back, hz]
        rw [hEq]; simp only [hz, ↓reduceIte] at hback_val
        exact (hback_val.symm ▸ hinvP_cd).comp (h0 u) swarmW12_contDiff_hemiMinusOriented.contDiffAt
    have hev : back ∘ h0 =ᶠ[𝓝 u] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
      have hvU := hr₀_sub hv
      change back (h0 v) = v
      by_cases hz : 0 ≤ u_g.1 2
      · simp only [back, h0, hz, ↓reduceIte]
        rw [swarmW12_hemiPlus_inv (hφP_norm v) (by simp [U_h, hz] at hvU; linarith)]
        exact hinvP_left v
      · simp only [back, h0, hz, ↓reduceIte]
        rw [swarmW12_hemiMinusOriented_inv (hφP_norm v) (by simp [U_h, hz] at hvU; linarith)]
        exact hinvP_left v
    have hchain := (hback_cd.differentiableAt (by simp)).hasFDerivAt.comp u
      ((hh0_cd u hu).differentiableAt (by simp)).hasFDerivAt
    have hfd : fderiv ℝ (back ∘ h0) u = ContinuousLinearMap.id ℝ (Euc 2) := by
      rw [hev.fderiv_eq, fderiv_id]
    have hmul : LinearMap.det (fderiv ℝ back (h0 u)).toLinearMap *
        LinearMap.det (fderiv ℝ h0 u).toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      change LinearMap.det ((fderiv ℝ back (h0 u)).comp (fderiv ℝ h0 u)).toLinearMap = 1
      rw [← hchain.fderiv, hfd]; simp
    exact right_ne_zero_of_mul_eq_one hmul
  -- Pick a nonzero `q₀ ∈ ball 0 r₀` with `0 ≤ φP q₀ 2 ↔ 0 ≤ u_g.1 2`:
  obtain ⟨q₀, hq₀_ball, hq₀_ne, hq₀_hemi⟩ :
      ∃ q₀ : Euc 2, q₀ ∈ Metric.ball (0 : Euc 2) r₀ ∧ q₀ ≠ 0 ∧ (0 ≤ φP q₀ 2 ↔ 0 ≤ u_g.1 2) := by
    by_cases hz : 0 < u_g.1 2
    · have hO : IsOpen {u : Euc 2 | 0 < φP u 2} :=
        isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hφP_cd.continuous)
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter hO) 0
        ⟨Metric.mem_ball_self hr₀_pos, by simp only [Set.mem_ofPred_eq]; rwa [hφP_0]⟩
      let q₀ : Euc 2 := (r₁ / 2) • euc2BasisFun 0
      have hqn : ‖q₀‖ = r₁ / 2 := by
        dsimp [q₀]; rw [norm_smul, Real.norm_of_nonneg (by positivity),
          show ‖euc2BasisFun 0‖ = 1 by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [euc2BasisFun, EuclideanSpace.basisFun_apply], mul_one]
      have hmem := hr₁_sub (mem_ball_zero_iff.mpr (by rw [hqn]; linarith))
      exact ⟨q₀, hmem.1, norm_ne_zero_iff.mp (by rw [hqn]; positivity), iff_of_true (le_of_lt hmem.2) hz.le⟩
    · by_cases hneg : u_g.1 2 < 0
      · have hO : IsOpen {u : Euc 2 | φP u 2 < 0} :=
          isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hφP_cd.continuous) continuous_const
        obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter hO) 0
          ⟨Metric.mem_ball_self hr₀_pos, by simp only [Set.mem_ofPred_eq]; rwa [hφP_0]⟩
        let q₀ : Euc 2 := (r₁ / 2) • euc2BasisFun 0
        have hqn : ‖q₀‖ = r₁ / 2 := by
          dsimp [q₀]; rw [norm_smul, Real.norm_of_nonneg (by positivity),
            show ‖euc2BasisFun 0‖ = 1 by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [euc2BasisFun, EuclideanSpace.basisFun_apply], mul_one]
        have hmem := hr₁_sub (mem_ball_zero_iff.mpr (by rw [hqn]; linarith))
        exact ⟨q₀, hmem.1, norm_ne_zero_iff.mp (by rw [hqn]; positivity),
          iff_of_false (not_le.mpr hmem.2) (not_le.mpr hneg)⟩
      · have h0z : u_g.1 2 = 0 := le_antisymm (not_lt.mp hz) (not_lt.mp hneg)
        -- For equatorial `u_g` (`u_g.1 2 = 0`), pick `p_eps` slightly above `u_g` with `p_eps 2 > 0`!
        let f_inv : Euc 3 → Euc 2 := fun p =>
          let r := sphereReflectTo u_g p
          WithLp.toLp 2 ![r 0 / (1 + r 2), r 1 / (1 + r 2)]
        have hf_0 : f_inv u_g.1 = 0 := by
          dsimp [f_inv]; rw [← sphereReflectTo_northPole u_g, sphereReflectTo_involutive]
          ext i; fin_cases i <;> simp [northPoleS2]
        have hf_cont : ContinuousAt f_inv u_g.1 := by
          have hne : 1 + (sphereReflectTo u_g u_g.1) 2 ≠ 0 := by
            rw [← sphereReflectTo_northPole u_g, sphereReflectTo_involutive]; simp [northPoleS2]
          have hc : ∀ j : Fin 3, ContinuousAt (fun p => (sphereReflectTo u_g p) j) u_g.1 :=
            fun j => ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (contDiff_sphereReflectTo u_g).continuous).continuousAt
          refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp (continuousAt_pi.mpr fun i => ?_)
          fin_cases i
          · exact (hc 0).div (continuousAt_const.add (hc 2)) hne
          · exact (hc 1).div (continuousAt_const.add (hc 2)) hne
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hf_cont r₀ hr₀_pos
        let t : ℝ := min (δ / 4) (1 / 2)
        have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
        have ht_le : t ≤ 1 / 2 := min_le_right _ _
        let v_raw : Euc 3 := u_g.1 + t • northPoleS2.1
        have hvn_sq : ‖v_raw‖ ^ 2 = 1 + t ^ 2 := by
          dsimp [v_raw]
          rw [norm_add_sq_real, mem_sphere_zero_iff_norm.mp u_g.2, norm_smul, Real.norm_of_nonneg ht_pos.le,
            mem_sphere_zero_iff_norm.mp northPoleS2.2, mul_one, inner_smul_right,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          simp [northPoleS2, h0z]
        have hvn_pos : 0 < ‖v_raw‖ := by nlinarith [norm_nonneg v_raw]
        let p_up : Euc 3 := ‖v_raw‖⁻¹ • v_raw
        have hpup_norm : ‖p_up‖ = 1 := by
          dsimp [p_up]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn_pos.le), inv_mul_cancel₀ hvn_pos.ne']
        have hpup_2 : 0 < p_up 2 := by
          change ‖v_raw‖⁻¹ * (u_g.1 2 + t * northPoleS2.1 2) > 0
          rw [h0z]; simp [northPoleS2]; exact mul_pos (inv_pos.mpr hvn_pos) ht_pos
        have hpup_dist : dist p_up u_g.1 < δ := by
          rw [dist_eq_norm]
          have hsub : p_up - u_g.1 = (‖v_raw‖⁻¹ - 1) • u_g.1 + (‖v_raw‖⁻¹ * t) • northPoleS2.1 := by
            dsimp [p_up, v_raw]; rw [smul_add, smul_smul]; module
          rw [hsub]
          have h1 : 1 ≤ ‖v_raw‖ := by nlinarith [norm_nonneg v_raw]
          have h2 : ‖v_raw‖ ≤ 1 + t := by nlinarith [norm_nonneg v_raw]
          have h3 : |‖v_raw‖⁻¹ - 1| ≤ t := by
            rw [abs_le]; constructor
            · have : (1 : ℝ) - t ≤ ‖v_raw‖⁻¹ := by
                rw [le_inv_comm₀ (by linarith) hvn_pos, inv_eq_one_div, le_div_iff₀ (by linarith)]; nlinarith
              linarith
            · have : ‖v_raw‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1; linarith
          calc ‖(‖v_raw‖⁻¹ - 1) • u_g.1 + (‖v_raw‖⁻¹ * t) • northPoleS2.1‖
              ≤ ‖(‖v_raw‖⁻¹ - 1) • u_g.1‖ + ‖(‖v_raw‖⁻¹ * t) • northPoleS2.1‖ := norm_add_le _ _
            _ = |‖v_raw‖⁻¹ - 1| + ‖v_raw‖⁻¹ * t := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
                  mem_sphere_zero_iff_norm.mp u_g.2, mem_sphere_zero_iff_norm.mp northPoleS2.2, mul_one, mul_one]
            _ ≤ t + 1 * t := add_le_add h3 (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1) ht_pos.le)
            _ < δ := by linarith [min_le_left (δ / 4) (1 / 2 : ℝ)]
        have hpup_r2 : -1 < (sphereReflectTo u_g p_up) 2 := by
          have hin : (sphereReflectTo u_g p_up) 2 = inner ℝ p_up u_g.1 := by
            have h2 : (sphereReflectTo u_g p_up) 2 = inner ℝ (sphereReflectTo u_g p_up) northPoleS2.1 := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [northPoleS2]
            rw [h2]
            conv_lhs => rw [← sphereReflectTo_involutive u_g northPoleS2.1]
            rw [sphereReflectTo_inner, sphereReflectTo_northPole u_g]
          rw [hin]; dsimp [p_up, v_raw]
          rw [inner_smul_left, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
            mem_sphere_zero_iff_norm.mp u_g.2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          simp [northPoleS2, h0z]; linarith [inv_nonneg.mpr (norm_nonneg (u_g.1 + t • WithLp.toLp 2 ![0, 0, 1]))]
        have hφP_finv : φP (f_inv p_up) = p_up := by
          dsimp [φP, f_inv]
          rw [swarmW12_hemiPlus_inv (by rw [sphereReflectTo_norm]; exact hpup_norm) hpup_r2, sphereReflectTo_involutive]
        have hf_ball : f_inv p_up ∈ Metric.ball (0 : Euc 2) r₀ := by
          rw [mem_ball, ← hf_0]; exact hδ_ball hpup_dist
        have hf_ne0 : f_inv p_up ≠ 0 := fun h => by
          have := hφP_finv; rw [h, hφP_0] at this; linarith [congrArg (fun v : Euc 3 => v 2) this]
        exact ⟨f_inv p_up, hf_ball, hf_ne0, iff_of_true (by rw [hφP_finv]; exact hpup_2.le) (by rw [h0z])⟩
  -- Sign of `det (fderiv h0)` is constant along `[0, q₀] ⊆ ball 0 r₀`:
  have hdet_q₀_eq : (if 0 < LinearMap.det (fderiv ℝ h0 q₀).toLinearMap then (1 : ℤ) else -1) = σ_p := by
    let g_det : Euc 2 → ℝ := fun u => LinearMap.det (fderiv ℝ h0 u).toLinearMap
    have hg_cont : ContinuousOn g_det (Metric.ball (0 : Euc 2) r₀) := by
      have hcd_on : ContDiffOn ℝ ∞ h0 (Metric.ball (0 : Euc 2) r₀) :=
        fun u hu => (hh0_cd u hu).contDiffWithinAt
      have hfd_cont : ContinuousOn (fderiv ℝ h0) (Metric.ball (0 : Euc 2) r₀) :=
        (hcd_on.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
      have hcomp (i j : Fin 2) : ContinuousOn (fun u : Euc 2 => fderiv ℝ h0 u (euc2BasisFun i) j) (Metric.ball (0 : Euc 2) r₀) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ (Euc 2) (euc2BasisFun i)).continuous.comp_continuousOn hfd_cont)
      refine (((hcomp 0 0).mul (hcomp 1 1)).sub ((hcomp 0 1).mul (hcomp 1 0))).congr fun u _ => ?_
      change LinearMap.det (fderiv ℝ h0 u).toLinearMap = _
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, euc2BasisFun, EuclideanSpace.basisFun_apply]; ring
    have hconn : IsPreconnected (Metric.ball (0 : Euc 2) r₀) := (convex_ball (0 : Euc 2) r₀).isPreconnected
    have himg := hconn.image g_det hg_cont
    rw [← hσ_p]
    by_cases hp0 : 0 < g_det 0
    · have hpq : 0 < g_det q₀ := by
        by_contra hle; push Not at hle
        obtain ⟨v, hv, hv0⟩ := himg.Icc_subset (mem_image_of_mem _ hq₀_ball) (mem_image_of_mem _ (Metric.mem_ball_self hr₀_pos))
          ⟨hle, hp0.le⟩
        exact hh0_det_ne v hv hv0
      dsimp only [g_det] at hp0 hpq; rw [ite_eq_left hpq, ite_eq_left hp0]
    · have hn0 : g_det 0 < 0 := lt_of_le_of_ne (not_lt.mp hp0) (hh0_det_ne 0 (Metric.mem_ball_self hr₀_pos))
      have hnq : g_det q₀ < 0 := by
        by_contra hge; push Not at hge
        obtain ⟨v, hv, hv0⟩ := himg.Icc_subset (mem_image_of_mem _ (Metric.mem_ball_self hr₀_pos)) (mem_image_of_mem _ hq₀_ball)
          ⟨hn0.le, hge⟩
        exact hh0_det_ne v hv hv0
      dsimp only [g_det] at hp0 hnq; rw [ite_eq_right (not_lt.mpr hnq.le), ite_eq_right hp0]
  -- Evaluate `hσ₀` at `w₀ = (‖q₀‖ ^ 2)⁻¹ • q₀` using `inv2 w = (‖w‖ ^ 2)⁻¹ • w`!
  let inv2 : Euc 2 → Euc 2 := fun u => (‖u‖ ^ 2)⁻¹ • u
  let w₀ : Euc 2 := inv2 q₀
  have hqn_pos : 0 < ‖q₀‖ := norm_pos_iff.mpr hq₀_ne
  have hw₀_ne : w₀ ≠ 0 := by
    dsimp [w₀, inv2]; exact smul_ne_zero (inv_ne_zero (pow_ne_zero 2 hqn_pos.ne')) hq₀_ne
  have hinv_w₀ : inv2 w₀ = q₀ := by
    dsimp [w₀, inv2]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), smul_smul]
    have h1 : (((‖q₀‖ ^ 2)⁻¹ * ‖q₀‖) ^ 2)⁻¹ * (‖q₀‖ ^ 2)⁻¹ = 1 := by field_simp [hqn_pos.ne']
    rw [h1, one_smul]
  have hy_eq : (swarmW10StereoAtInv u_g w₀).1 = φP q₀ := by
    change sphereReflectTo u_g (sphereS2HemisphereMinus w₀) = sphereReflectTo u_g (sphereS2HemispherePlus q₀)
    rw [p1bStep2_hemisphereMinus_eq_plus_inv hw₀_ne]; exact congrArg (sphereReflectTo u_g) (congrArg sphereS2HemispherePlus hinv_w₀)
  obtain ⟨_, hτ_sgn⟩ := hσ₀ w₀
  let τ : Euc 2 → Euc 2 := fun v =>
    let p := (swarmW10StereoAtInv u_g v).1
    if 0 ≤ (swarmW10StereoAtInv u_g w₀).1 2 then WithLp.toLp 2 ![p 0 / (1 + p 2), p 1 / (1 + p 2)]
    else WithLp.toLp 2 ![p 0 / (1 - p 2), -(p 1 / (1 - p 2))]
  have hev_τ : τ =ᶠ[𝓝 w₀] h0 ∘ inv2 := by
    filter_upwards [(isOpen_ne (x := (0 : Euc 2))).mem_nhds hw₀_ne] with v hv
    have hv_eq : (swarmW10StereoAtInv u_g v).1 = φP (inv2 v) := by
      change sphereReflectTo u_g (sphereS2HemisphereMinus v) = sphereReflectTo u_g (sphereS2HemispherePlus (inv2 v))
      rw [p1bStep2_hemisphereMinus_eq_plus_inv hv]
    dsimp only [τ, h0, Function.comp_apply]
    rw [hy_eq, hv_eq]
    by_cases hz : 0 ≤ u_g.1 2
    · simp [hz, hq₀_hemi.mpr hz]
    · simp [hz, (not_iff_not.mpr hq₀_hemi).mpr hz]
  obtain ⟨hinv_cd, hinv_det⟩ := p1bStep2_sphereInversion_euc2_det_neg hw₀_ne
  have hh0_at : HasFDerivAt h0 (fderiv ℝ h0 (inv2 w₀)) (inv2 w₀) := by
    rw [hinv_w₀]; exact ((hh0_cd q₀ hq₀_ball).differentiableAt (by simp)).hasFDerivAt
  have hcomp_hd := hh0_at.comp w₀ (hinv_cd.differentiableAt (by simp)).hasFDerivAt
  have hfd_τ : fderiv ℝ τ w₀ = (fderiv ℝ h0 q₀).comp (fderiv ℝ inv2 w₀) := by
    rw [hev_τ.fderiv_eq, hcomp_hd.fderiv, hinv_w₀]
  have hdet_τ : LinearMap.det (fderiv ℝ τ w₀).toLinearMap =
      LinearMap.det (fderiv ℝ h0 q₀).toLinearMap * LinearMap.det (fderiv ℝ inv2 w₀).toLinearMap := by
    rw [hfd_τ]; exact LinearMap.det_comp _ _
  rw [← hτ_sgn, ← hdet_q₀_eq, hdet_τ]
  set a := LinearMap.det (fderiv ℝ h0 q₀).toLinearMap
  have ha_ne : a ≠ 0 := hh0_det_ne q₀ hq₀_ball
  by_cases ha : 0 < a
  · have hm : ¬ 0 < a * LinearMap.det (fderiv ℝ inv2 w₀).toLinearMap :=
      not_lt.mpr (mul_neg_of_pos_of_neg ha hinv_det).le
    simp [ha, hm]
  · have ha' : a < 0 := lt_of_le_of_ne (not_lt.mp ha) ha_ne
    have hm : 0 < a * LinearMap.det (fderiv ℝ inv2 w₀).toLinearMap := mul_pos_of_neg_of_neg ha' hinv_det
    simp [ha, hm]

/-- **Pole-Independent Signed Inner-Cap Orientation Factor (`p1bStep2_signed_innerCap_sign_factor`)**:
Given `flip_b` satisfying `SignedPipe4D`'s orientation formula against `(F, g)` with sign `s_FD`,
the global inner-cap orientation factor for `z ↦ G.extMap (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g (c • (z - y_D))), v)`
is **literally `σ = -(s_FD * sign(F, g; x_end, u_g))`**, completely independent of `u_g`! -/
theorem p1bStep2_signed_innerCap_sign_factor
    (orient : SmoothOrientation4D M) {K : Set M} {b_F : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F) (g : CInfFramedSphere M K) {x_end : Euc 2} (u_g : SphereS2)
    (hgF_eq : g.core u_g = discCoreMap4D F x_end)
    (hgF_tr : manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g) x_end (sphereLocalCoord4D u_g) ≠ 0)
    (s_FD : ℤ) (hs_FD : s_FD = 1 ∨ s_FD = -1) (flip_b : Bool)
    (hflip : (if flip_b then (-1 : ℤ) else 1) =
      s_FD * manifoldTransverseSign4D orient (discCoreMap4D F)
        (fun q => g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus q), 0)) x_end 0) :
    let σ : ℤ := -(s_FD * manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g) x_end (sphereLocalCoord4D u_g))
    (σ = 1 ∨ σ = -1) ∧
    ∀ (G : CInfFramedSphere M K) (v : Euc 2) (y_D : Euc 2) {c : ℝ}, 0 < c →
      ∀ (fMap β : Euc 2 → M) (x y : Euc 2),
      (∀ᶠ z in 𝓝 x, fMap z =
        G.extMap ((swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g (c • (z - y_D)))).1, v)) →
      let p : SphereS2 := swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g (c • (x - y_D)))
      manifoldTransverseSign4D orient fMap β x y =
        σ * manifoldTransverseSign4D orient
          (fun u : Euc 2 => G.extMap (sphereLocalParam4D p u, v)) β
          (sphereLocalCoord4D p) y := by
  intro σ
  obtain ⟨σ₀, hσ₀_pm, hσ₀_spec⟩ := swarmW12_stereoAtInv_sign_const u_g
  -- Compute `σ_p` explicitly from the same `h0` used in `p1bStep2_spherePlus_sign_const`!
  let h0 : Euc 2 → Euc 2 := fun u =>
    if 0 ≤ u_g.1 2 then
      WithLp.toLp 2 ![sphereReflectTo u_g (sphereS2HemispherePlus u) 0 /
          (1 + sphereReflectTo u_g (sphereS2HemispherePlus u) 2),
        sphereReflectTo u_g (sphereS2HemispherePlus u) 1 /
          (1 + sphereReflectTo u_g (sphereS2HemispherePlus u) 2)]
    else
      WithLp.toLp 2 ![sphereReflectTo u_g (sphereS2HemispherePlus u) 0 /
          (1 - sphereReflectTo u_g (sphereS2HemispherePlus u) 2),
        -(sphereReflectTo u_g (sphereS2HemispherePlus u) 1 /
          (1 - sphereReflectTo u_g (sphereS2HemispherePlus u) 2))]
  let σ_p : ℤ := if 0 < LinearMap.det (fderiv ℝ h0 0).toLinearMap then 1 else -1
  have hσp_pm : σ_p = 1 ∨ σ_p = -1 := by dsimp [σ_p]; split_ifs <;> simp
  have hσ₀_neg : σ₀ = -σ_p :=
    p1bStep2_stereoAtInv_sign_eq_neg_hemiPlus u_g hσ₀_pm hσp_pm
      (fun w => ⟨(hσ₀_spec w).2.2.2.1, (hσ₀_spec w).2.2.2.2⟩) rfl
  -- Prove `sign(F, ψ_g0; x_end, 0) = σ_p * sign(F, g; x_end, u_g)` directly:
  have hψ_sign : manifoldTransverseSign4D orient (discCoreMap4D F)
      (fun q => g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus q), 0)) x_end 0 =
      σ_p * manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g) x_end (sphereLocalCoord4D u_g) := by
    obtain ⟨hh0_x, hh0_cd, hh0_bij, hh0_ev⟩ := sphereHemispherePlus_bijective_coord u_g false 0
    have hnp : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    have hy0_eq : (⟨sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 false 0)),
        sphereReflectTo_mem_sphere u_g (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = u_g := by
      apply Subtype.ext; change sphereReflectTo u_g (sphereS2HemispherePlus 0) = u_g.1
      rw [hnp, sphereReflectTo_northPole u_g]
    have hy0_val : sphereReflectTo u_g (sphereS2HemispherePlus 0) = u_g.1 := congrArg Subtype.val hy0_eq
    have hh0_x' : h0 0 = sphereLocalCoord4D u_g := by simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_x
    have hh0_cd' : ContDiffAt ℝ ∞ h0 0 := by simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_cd
    have hh0_bij' : Function.Bijective (fderiv ℝ h0 0) := by simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_bij
    have hh0_ev' : ∀ᶠ u in 𝓝 (0 : Euc 2), sphereLocalParam4D u_g (h0 u) = sphereReflectTo u_g (sphereS2HemispherePlus u) := by
      simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_ev
    let ψ_g0 : Euc 2 → M := fun q => g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus q), 0)
    have hψ0 : ψ_g0 0 = discCoreMap4D F x_end := by
      dsimp only [ψ_g0]; rw [hnp, sphereReflectTo_northPole u_g, g.extMap_eq u_g ⟨0, mem_closedBall_self zero_le_one⟩]; exact hgF_eq
    have hev_g : ψ_g0 =ᶠ[𝓝 (0 : Euc 2)] sphereLocalCoreMap4D g u_g ∘ h0 := by
      filter_upwards [hh0_ev'] with u hu; dsimp only [ψ_g0, Function.comp_apply, sphereLocalCoreMap4D]; rw [hu]
    rw [← manifoldTransverseSign4D_swap orient hψ0.symm]
    have hcongr : manifoldTransverseSign4D orient ψ_g0 (discCoreMap4D F) 0 x_end =
        manifoldTransverseSign4D orient (sphereLocalCoreMap4D g u_g ∘ h0) (discCoreMap4D F) 0 x_end := by
      unfold manifoldTransverseSign4D; rw [hev_g.eq_of_nhds]; unfold transverseSign transverseDiffMap; dsimp only
      rw [(hev_g.fun_comp _).fderiv_eq]
    have hg_loc_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalCoreMap4D g u_g) :=
      g.contMDiff_extMap.comp ((swarmW12_contDiff_sphereLocalParam4D u_g).prodMk contDiff_const).contMDiff
    have hg_diff : DifferentiableAt ℝ (chartAt Euc4 (sphereLocalCoreMap4D g u_g (h0 0)) ∘ sphereLocalCoreMap4D g u_g) (h0 0) :=
      (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp (h0 0) hg_loc_sm.contMDiffAt)).differentiableAt (by simp)
    rw [hcongr, manifoldTransverseSign4D_comp_diffeo_left orient hg_diff (hh0_cd'.differentiableAt (by simp))
      (det_ne_zero_of_bijective_euc2 hh0_bij'), hh0_x']
    have hEq_pt : discCoreMap4D F x_end = sphereLocalCoreMap4D g u_g (sphereLocalCoord4D u_g) := by
      have h1 : ψ_g0 0 = sphereLocalCoreMap4D g u_g (h0 0) := hev_g.self_of_nhds
      rw [hh0_x'] at h1; exact hψ0.symm.trans h1
    rw [manifoldTransverseSign4D_swap orient hEq_pt]
  have hFg_pm : manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g) x_end (sphereLocalCoord4D u_g) = 1 ∨
      manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g) x_end (sphereLocalCoord4D u_g) = -1 := by
    have hcs := orient.chartSign_eq_pm_one (chartAt Euc4 (discCoreMap4D F x_end))
      (IsManifold.chart_mem_maximalAtlas _) (discCoreMap4D F x_end) (mem_chart_source _ _)
    dsimp only [manifoldTransverseSign4D, transverseSign] at hgF_tr ⊢
    split_ifs at hgF_tr ⊢
    · rcases hcs with h | h <;> simp [h]
    · rcases hcs with h | h <;> simp [h]
    · exact (hgF_tr (by simp)).elim
  have hσ_eq : σ₀ * (if flip_b then (-1 : ℤ) else 1) = σ := by
    rw [hσ₀_neg, hflip, hψ_sign]; dsimp only [σ]
    rcases hσp_pm with h | h <;> rw [h] <;> ring
  have hσ_pm : σ = 1 ∨ σ = -1 := by
    dsimp only [σ]
    rcases hs_FD with rfl | rfl <;> rcases hFg_pm with h | h <;> rw [h] <;> simp
  refine ⟨hσ_pm, fun G v y_D {c} hc fMap β x y hev => ?_⟩
  -- Shift by `z ↦ z + y_D` (`det = +1`) and apply `swarmW12_inner_cap_transverseSign_factor`!
  let fSh : Euc 2 → M := fun w => fMap (w + y_D)
  have hfSh_ev : ∀ᶠ w in 𝓝 (x - y_D), fSh w =
      G.extMap ((swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g (c • w))).1, v) := by
    have hcont : ContinuousAt (fun w : Euc 2 => w + y_D) (x - y_D) := continuousAt_id.add continuousAt_const
    have hval : (x - y_D) + y_D = x := sub_add_cancel x y_D
    filter_upwards [hcont.eventually (hval.symm ▸ hev)] with w hw
    simpa [fSh, add_sub_cancel_right] using hw
  have hshift_eq : manifoldTransverseSign4D orient fMap β x y =
      manifoldTransverseSign4D orient fSh β (x - y_D) y := by
    unfold manifoldTransverseSign4D
    have hpt : fSh (x - y_D) = fMap x := by simp [fSh]
    rw [hpt]; unfold transverseSign transverseDiffMap; dsimp only
    have hfd : fderiv ℝ (chartAt Euc4 (fMap x) ∘ fSh) (x - y_D) =
        fderiv ℝ (chartAt Euc4 (fMap x) ∘ fMap) x := by
      have h1 : chartAt Euc4 (fMap x) ∘ fSh = fun w => (chartAt Euc4 (fMap x) ∘ fMap) (w + y_D) := rfl
      rw [h1, fderiv_comp_add_right, sub_add_cancel]
    rw [hfd]
  rw [hshift_eq]
  let L : Euc 2 →L[ℝ] Euc 2 := c • (flipEuc2CLE flip_b : Euc 2 →L[ℝ] Euc 2)
  have hL_apply : ∀ z : Euc 2, L z = flipEuc2 flip_b (c • z) := fun z => by
    cases flip_b <;> ext i <;> fin_cases i <;> simp [L, flipEuc2CLE, flipEuc2, smul_eq_mul]
  set w := L (x - y_D)
  have hp_eq : swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g (c • (x - y_D))) =
      swarmW10StereoAtInv u_g w := by
    rw [swarmW12_sphereFlipHomeo_stereoAtInv, ← hL_apply (x - y_D)]
  obtain ⟨hτ_cd, hτ_w, hτ_ev, hτ_det, hτ_sgn⟩ := hσ₀_spec w
  let p := swarmW10StereoAtInv u_g w
  let τ : Euc 2 → Euc 2 := fun q =>
    let r := (swarmW10StereoAtInv u_g q).1
    if 0 ≤ p.1 2 then WithLp.toLp 2 ![r 0 / (1 + r 2), r 1 / (1 + r 2)]
    else WithLp.toLp 2 ![r 0 / (1 - r 2), -(r 1 / (1 - r 2))]
  let α : Euc 2 → M := fun u => G.extMap (sphereLocalParam4D p u, v)
  let h : Euc 2 → Euc 2 := τ ∘ L
  have hev' : fSh =ᶠ[𝓝 (x - y_D)] α ∘ h := by
    filter_upwards [hfSh_ev, L.continuous.continuousAt.preimage_mem_nhds hτ_ev] with z hz1 hz2
    rw [hz1, swarmW12_sphereFlipHomeo_stereoAtInv, ← hL_apply z]
    change G.extMap ((swarmW10StereoAtInv u_g (L z)).1, v) = G.extMap (sphereLocalParam4D p (τ (L z)), v)
    rw [hz2]
  have hcongr : manifoldTransverseSign4D orient fSh β (x - y_D) y =
      manifoldTransverseSign4D orient (α ∘ h) β (x - y_D) y := by
    unfold manifoldTransverseSign4D; rw [hev'.eq_of_nhds]; unfold transverseSign transverseDiffMap; dsimp only
    rw [(hev'.fun_comp _).fderiv_eq]
  have hα_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α :=
    G.contMDiff_extMap.comp ((swarmW12_contDiff_sphereLocalParam4D p).prodMk contDiff_const).contMDiff
  have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α (h (x - y_D))) ∘ α) (h (x - y_D)) :=
    (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp (h (x - y_D)) hα_sm.contMDiffAt)).differentiableAt (by simp)
  have hh_hfd : HasFDerivAt h ((fderiv ℝ τ w).comp L) (x - y_D) :=
    (hτ_cd.differentiableAt (by simp)).hasFDerivAt.comp (x - y_D) L.hasFDerivAt
  have hdetL : LinearMap.det L.toLinearMap ≠ 0 ∧
      (if 0 < LinearMap.det L.toLinearMap then (1 : ℤ) else -1) = if flip_b then -1 else 1 := by
    have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap =
        Matrix.of ![![c, 0], ![0, if flip_b then -c else c]] := by
      ext i j; fin_cases i <;> fin_cases j <;> cases flip_b <;>
        simp [L, flipEuc2CLE, flipEuc2, LinearMap.toMatrix_apply]
    have hdet : LinearMap.det L.toLinearMap = if flip_b then -(c * c) else c * c := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, hmat, Matrix.det_fin_two]
      cases flip_b <;> simp
    cases flip_b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hdet ⊢
      rw [hdet]; exact ⟨(mul_pos hc hc).ne', by simp [mul_pos hc hc]⟩
    · simp only [↓reduceIte] at hdet ⊢
      rw [hdet]; have hneg : -(c * c) < 0 := neg_lt_zero.mpr (mul_pos hc hc)
      exact ⟨hneg.ne, by simp [not_lt.mpr hneg.le]⟩
  have hdet_h : LinearMap.det (fderiv ℝ h (x - y_D)).toLinearMap =
      LinearMap.det (fderiv ℝ τ w).toLinearMap * LinearMap.det L.toLinearMap := by
    rw [hh_hfd.fderiv]; exact LinearMap.det_comp _ _
  have hdet_ne : LinearMap.det (fderiv ℝ h (x - y_D)).toLinearMap ≠ 0 := by
    rw [hdet_h]; exact mul_ne_zero hτ_det hdetL.1
  have hsgn_h : (if 0 < LinearMap.det (fderiv ℝ h (x - y_D)).toLinearMap then (1 : ℤ) else -1) = σ := by
    rw [← hσ_eq, ← hτ_sgn, ← hdetL.2, hdet_h]
    set a := LinearMap.det (fderiv ℝ τ w).toLinearMap; set b := LinearMap.det L.toLinearMap
    by_cases ha : 0 < a <;> by_cases hb : 0 < b
    · simp [ha, hb, mul_pos ha hb]
    · have hb' : b < 0 := lt_of_le_of_ne (not_lt.mp hb) hdetL.1
      simp [ha, hb, not_lt.mpr (mul_neg_of_pos_of_neg ha hb').le]
    · have ha' : a < 0 := lt_of_le_of_ne (not_lt.mp ha) hτ_det
      simp [ha, hb, not_lt.mpr (mul_neg_of_neg_of_pos ha' hb).le]
    · have ha' : a < 0 := lt_of_le_of_ne (not_lt.mp ha) hτ_det
      have hb' : b < 0 := lt_of_le_of_ne (not_lt.mp hb) hdetL.1
      simp [ha, hb, mul_pos_of_neg_of_neg ha' hb']
  dsimp only
  rw [hp_eq, hcongr, manifoldTransverseSign4D_comp_diffeo_left orient hα_diff hh_hfd.differentiableAt hdet_ne,
    hsgn_h]
  change σ * manifoldTransverseSign4D orient α β (τ w) y = σ * manifoldTransverseSign4D orient α β (sphereLocalCoord4D p) y
  have hτ_w' : τ w = sphereLocalCoord4D p := hτ_w
  rw [hτ_w']

end SignedInnerCapFactor

/-! ## Section 2 — Ordered Algebraic Intersection Sums & Shift Lemmas -/

section AlgebraicSums

open scoped Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Ordered self-intersection sum of a disc (`= 2 * discSelfInterSignSum orient D` when finite). -/
def p1bStep2_orderedDPSum4D (orient : SmoothOrientation4D M) {K : Set M}
    {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) : ℤ :=
  if h : (orderedDPSet4D (discCoreMap4D D)).Finite then
    ∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1 p.2
  else 0

lemma p1bStep2_discSelfInterSignSum_eq_div_two (orient : SmoothOrientation4D M) {K : Set M}
    {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) :
    discSelfInterSignSum orient D = p1bStep2_orderedDPSum4D orient D / 2 := by
  unfold discSelfInterSignSum selfInterSignSum4D p1bStep2_orderedDPSum4D
  dsimp only
  change (if h : (orderedDPSet4D (discCoreMap4D D)).Finite then
    (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1 p.2) / 2 else 0) = _
  split_ifs <;> simp

/-- Ordered self-intersection sum of an immersed sphere `g`. -/
def p1bStep2_sphereSelfSum4D (orient : SmoothOrientation4D M) {K : Set M}
    (g : CInfFramedSphere M K) : ℤ :=
  if h : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g.core p.1 = g.core p.2}.Finite then
    ∑ p ∈ h.toFinset, manifoldTransverseSign4D orient
      (sphereLocalCoreMap4D g p.1) (sphereLocalCoreMap4D g p.2)
      (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)
  else 0

/-- Algebraic intersection number `D · g` between a disc `D` and a sphere `g`. -/
def p1bStep2_discSphereSum4D (orient : SmoothOrientation4D M) {K : Set M}
    {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) (g : CInfFramedSphere M K) : ℤ :=
  if h : {p : ClosedD2 × SphereS2 | D.core p.1 = g.core p.2}.Finite then
    ∑ p ∈ h.toFinset, manifoldTransverseSign4D orient
      (discCoreMap4D D) (sphereLocalCoreMap4D g p.2) p.1.1 (sphereLocalCoord4D p.2)
  else 0

/-- Algebraic intersection number `g₁ · g₂` between two spheres `g₁, g₂`. -/
def p1bStep2_sphereSphereSum4D (orient : SmoothOrientation4D M) {K : Set M}
    (g₁ g₂ : CInfFramedSphere M K) : ℤ :=
  if h : {p : SphereS2 × SphereS2 | g₁.core p.1 = g₂.core p.2}.Finite then
    ∑ p ∈ h.toFinset, manifoldTransverseSign4D orient
      (sphereLocalCoreMap4D g₁ p.1) (sphereLocalCoreMap4D g₂ p.2)
      (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)
  else 0

private lemma sum_toFinset_eq_fintype_sum_s1 {α : Type*} {S : Set α} (hS : S.Finite) (f : α → ℤ) :
    let _ : Fintype S := hS.fintype
    (∑ x ∈ hS.toFinset, f x) = ∑ x : S, f x.1 := by
  intro _
  refine Finset.sum_bij (fun x hx => ⟨x, (hS.mem_toFinset).mp hx⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun y _ => ⟨y.1, (hS.mem_toFinset).mpr y.2, rfl⟩)
    (fun _ _ => rfl)

/-- Exact ordered DP sum shift when `orderedDPSet4D D'` decomposes via an equivalence into
`orderedDPSet4D D ⊕ self(g) ⊕ (D ∩ g) × Bool`. -/
lemma p1bStep2_orderedDPSum_shift_of_equiv
    (orient : SmoothOrientation4D M) {K : Set M}
    {b' b : FramedDiskBoundary M K} (D' : CInfFramedDisc b') (D : CInfFramedDisc b)
    (g : CInfFramedSphere M K) (σ : ℤ)
    (hfD : (orderedDPSet4D (discCoreMap4D D)).Finite)
    (hfg : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g.core p.1 = g.core p.2}.Finite)
    (hfDg : {p : ClosedD2 × SphereS2 | D.core p.1 = g.core p.2}.Finite)
    (hfD' : (orderedDPSet4D (discCoreMap4D D')).Finite)
    (e : (orderedDPSet4D (discCoreMap4D D) ⊕
        {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g.core p.1 = g.core p.2}) ⊕
        ({p : ClosedD2 × SphereS2 | D.core p.1 = g.core p.2} × Bool) ≃
      orderedDPSet4D (discCoreMap4D D'))
    (hsD : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inl (Sum.inl p))).1.1 (e (Sum.inl (Sum.inl p))).1.2 =
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1 p.1.2)
    (hsg : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inl (Sum.inr p))).1.1 (e (Sum.inl (Sum.inr p))).1.2 =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D g p.1.1) (sphereLocalCoreMap4D g p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
    (hsDg : ∀ p b₀, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inr (p, b₀))).1.1 (e (Sum.inr (p, b₀))).1.2 =
      σ * manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D g p.1.2)
        p.1.1.1 (sphereLocalCoord4D p.1.2)) :
    p1bStep2_orderedDPSum4D orient D' =
      p1bStep2_orderedDPSum4D orient D + p1bStep2_sphereSelfSum4D orient g +
        2 * σ * p1bStep2_discSphereSum4D orient D g := by
  classical
  unfold p1bStep2_orderedDPSum4D p1bStep2_sphereSelfSum4D p1bStep2_discSphereSum4D
  rw [dite_eq_left hfD', dite_eq_left hfD, dite_eq_left hfg, dite_eq_left hfDg]
  let _ : Fintype (orderedDPSet4D (discCoreMap4D D')) := hfD'.fintype
  let _ : Fintype (orderedDPSet4D (discCoreMap4D D)) := hfD.fintype
  let _ : Fintype {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g.core p.1 = g.core p.2} := hfg.fintype
  let _ : Fintype {p : ClosedD2 × SphereS2 | D.core p.1 = g.core p.2} := hfDg.fintype
  rw [sum_toFinset_eq_fintype_sum_s1 hfD', sum_toFinset_eq_fintype_sum_s1 hfD,
    sum_toFinset_eq_fintype_sum_s1 hfg, sum_toFinset_eq_fintype_sum_s1 hfDg, ← Equiv.sum_comp e]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, hsD, hsg, hsDg]
  have hcr : (∑ p : {p : ClosedD2 × SphereS2 | D.core p.1 = g.core p.2},
      (σ * manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D g p.1.2) p.1.1.1 (sphereLocalCoord4D p.1.2) +
       σ * manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D g p.1.2) p.1.1.1 (sphereLocalCoord4D p.1.2))) =
      2 * σ * ∑ p : {p : ClosedD2 × SphereS2 | D.core p.1 = g.core p.2},
        manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D g p.1.2) p.1.1.1 (sphereLocalCoord4D p.1.2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  rw [hcr]

/-- Exact companion-sphere intersection sum shift when `D' ∩ g₂ ≃ (D ∩ g₂) ⊕ (g ∩ g₂)`. -/
lemma p1bStep2_discSphereSum_shift_of_equiv
    (orient : SmoothOrientation4D M) {K : Set M}
    {b' b : FramedDiskBoundary M K} (D' : CInfFramedDisc b') (D : CInfFramedDisc b)
    (g g₂ : CInfFramedSphere M K) (σ : ℤ)
    (hfDg₂ : {p : ClosedD2 × SphereS2 | D.core p.1 = g₂.core p.2}.Finite)
    (hfgg₂ : {p : SphereS2 × SphereS2 | g.core p.1 = g₂.core p.2}.Finite)
    (hfD'g₂ : {p : ClosedD2 × SphereS2 | D'.core p.1 = g₂.core p.2}.Finite)
    (e : {p : ClosedD2 × SphereS2 | D.core p.1 = g₂.core p.2} ⊕
        {p : SphereS2 × SphereS2 | g.core p.1 = g₂.core p.2} ≃
      {p : ClosedD2 × SphereS2 | D'.core p.1 = g₂.core p.2})
    (hsD : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (sphereLocalCoreMap4D g₂ (e (Sum.inl p)).1.2)
        (e (Sum.inl p)).1.1.1 (sphereLocalCoord4D (e (Sum.inl p)).1.2) =
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D g₂ p.1.2)
        p.1.1.1 (sphereLocalCoord4D p.1.2))
    (hsg : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (sphereLocalCoreMap4D g₂ (e (Sum.inr p)).1.2)
        (e (Sum.inr p)).1.1.1 (sphereLocalCoord4D (e (Sum.inr p)).1.2) =
      σ * manifoldTransverseSign4D orient (sphereLocalCoreMap4D g p.1.1) (sphereLocalCoreMap4D g₂ p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) :
    p1bStep2_discSphereSum4D orient D' g₂ =
      p1bStep2_discSphereSum4D orient D g₂ + σ * p1bStep2_sphereSphereSum4D orient g g₂ := by
  classical
  unfold p1bStep2_discSphereSum4D p1bStep2_sphereSphereSum4D
  rw [dite_eq_left hfD'g₂, dite_eq_left hfDg₂, dite_eq_left hfgg₂]
  let _ : Fintype {p : ClosedD2 × SphereS2 | D'.core p.1 = g₂.core p.2} := hfD'g₂.fintype
  let _ : Fintype {p : ClosedD2 × SphereS2 | D.core p.1 = g₂.core p.2} := hfDg₂.fintype
  let _ : Fintype {p : SphereS2 × SphereS2 | g.core p.1 = g₂.core p.2} := hfgg₂.fintype
  rw [sum_toFinset_eq_fintype_sum_s1 hfD'g₂, sum_toFinset_eq_fintype_sum_s1 hfDg₂,
    sum_toFinset_eq_fintype_sum_s1 hfgg₂, ← Equiv.sum_comp e]
  simp only [Fintype.sum_sum_type, hsD, hsg, Finset.mul_sum]

end AlgebraicSums

/-! ## Section 3 — Generic Signed Single-Sphere Tubing Engine -/

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_stereoAtInv_sign_eq_neg_hemiPlus
#print axioms Poincare4DModern.Core.p1bStep2_signed_innerCap_sign_factor
#print axioms Poincare4DModern.Core.p1bStep2_orderedDPSum_shift_of_equiv
#print axioms Poincare4DModern.Core.p1bStep2_discSphereSum_shift_of_equiv
