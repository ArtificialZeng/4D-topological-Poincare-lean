import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part2A_LocalPatchTransportAndR2Audit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj4D
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Swarm Whitney 09C (Part 6B) — Formal Seam Audit & Topological Impossibility of `Part2A.SwarmW13M1PreSymFamily`

Proves by a self-contained 4D analytic-degree (Piola-identity / Stokes) argument that the audited
M1 pre-contraction structure `SwarmW13M1PreSymFamily` in
`BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part2A_LocalPatchTransportAndR2Audit4D.lean`
is **uninhabitable** whenever the Stage 3 double-point index set `κ` is nonempty:

1. **Root Cause (Exact Seam Defect in `Part2A:898-919`)**:
   - `pre.env_avoid_whitney_band k k` (and `pre.env_avoid_obs k`) places the ENTIRE 4-ball
     `(pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2` into `closedEnvelope k`, forcing
     `W_k`'s outer band `{bandStart k ≤ ‖p.1‖}` (hence `∂W_k`) to be disjoint from
     `(pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2`.
   - Meanwhile, `pre.x_sym_hit k`, `pre.x_sym_transverse k`, and `pre.x_sym_unique_chart k k`
     require `W_k.core` to intersect `(pre.C_par k).scaledEmbed ∘ symCore 0` at a **unique** point
     `(pre.x_sym k, symHitPole)`, **transversely**.
   - Because `symCore 0 '' SphereS2 ⊆ Metric.ball (0 : Euc4) (7/4) ⊂ Metric.ball (0 : Euc4) 2`,
     inside the contractible 4-ball `C_par k '' ball 0 2` (which `∂W_k` never enters!), `symCore 0`
     is smoothly homotopic to a constant point avoiding `W_k`, forcing the oriented intersection count
     to be `0`, contradicting `±1` from the unique transverse hit.
2. **Main Exported Theorems**:
   - `swarmW09C_no_unique_transverse_hit_of_ball2_avoid_bdy`: general 4D analytic-degree obstruction.
   - `swarmW09C_isEmpty_m1PreSymFamily_of_nonempty`:
     `Nonempty base.B.S3.S.κ → IsEmpty (SwarmW13M1PreSymFamily base)`.
   - `swarmW09C_not_swarmW13M1PreHyp`: `¬ Poincare4DModern.Core.SwarmW13M1PreHyp`.

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: 4D Piola Identity & Box Integral Homotopy Invariance on `Fin 4 → ℝ` -/

section AnalyticDegree4D

private abbrev R4 : Type := Fin 4 → ℝ

private def euc4ToR4 : Euc4 ≃L[ℝ] R4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearEquiv

private def r4ToEuc4 : R4 ≃L[ℝ] Euc4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv

private lemma r4ToEuc4_norm_le (w : R4) : ‖r4ToEuc4 w‖ ≤ 2 * ‖w‖ := by
  have hsq : ‖r4ToEuc4 w‖ ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have hle : ∀ i : Fin 4, |w i| ≤ ‖w‖ := fun i => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm w i
    have hs : ∀ i : Fin 4, w i ^ 2 ≤ ‖w‖ ^ 2 := fun i => by
      nlinarith [hle i, abs_nonneg (w i), norm_nonneg w, sq_abs (w i)]
    have h0 := hs 0; have h1 := hs 1; have h2 := hs 2; have h3 := hs 3
    have hval : ∀ i : Fin 4, ‖(r4ToEuc4 w) i‖ ^ 2 = w i ^ 2 := fun i => by
      change ‖w i‖ ^ 2 = w i ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    rw [hval 0, hval 1, hval 2, hval 3]
    nlinarith
  nlinarith [norm_nonneg (r4ToEuc4 w), norm_nonneg w]

private lemma euc4ToR4_r4ToEuc4 (w : R4) : euc4ToR4 (r4ToEuc4 w) = w := by
  ext i; rfl

private lemma r4ToEuc4_euc4ToR4 (z : Euc4) : r4ToEuc4 (euc4ToR4 z) = z := by
  ext i; rfl

/-- Cramer's rule contraction: `∑ i, L (col i M) * det (M.updateCol i v) = L v * det M`. -/
private lemma p6b_cramer_det_sum (L : R4 →ₗ[ℝ] ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (v : R4) :
    ∑ i : Fin 4, L (fun a => M a i) * (M.updateCol i v).det = L v * M.det := by
  have hmv : M.mulVec (M.cramer v) = M.det • v := Matrix.mulVec_cramer M v
  have hsum : M.mulVec (M.cramer v) = ∑ i : Fin 4, (M.cramer v i) • (fun a => M a i) := by
    ext a
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hL := congrArg L (hsum.symm.trans hmv)
  rw [map_sum, map_smul, smul_eq_mul] at hL
  simp only [map_smul, smul_eq_mul, Matrix.cramer_apply] at hL
  rw [mul_comm (M.det) (L v)] at hL
  simpa only [mul_comm] using hL

/-- Derivative of the determinant of a `4 × 4` matrix-valued curve via column-replacement sum. -/
private lemma p6b_hasDerivAt_det {A : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {A' : Matrix (Fin 4) (Fin 4) ℝ} {s₀ : ℝ}
    (hA : ∀ a j : Fin 4, HasDerivAt (fun s => A s a j) (A' a j) s₀) :
    HasDerivAt (fun s => (A s).det)
      (∑ j : Fin 4, ((A s₀).updateCol j (fun a => A' a j)).det) s₀ := by
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      HasDerivAt (fun s => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin 4, A s (σ j) j)
        (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ j : Fin 4, A' (σ j) j * ∏ k ∈ Finset.univ.erase j, A s₀ (σ k) k) s₀ := fun σ => by
    have hp0 := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin 4)))
      (f := fun j s => A s (σ j) j) (f' := fun j => A' (σ j) j) (x := s₀)
      fun j _ => hA (σ j) j
    have hp' : HasDerivAt (fun s => ∏ j : Fin 4, A s (σ j) j)
        (∑ j : Fin 4, A' (σ j) j * ∏ k ∈ Finset.univ.erase j, A s₀ (σ k) k) s₀ := by
      convert hp0 using 1
      · funext s; simp only [Finset.prod_apply]
      · refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact hp'.const_mul _
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin 4))))
    (fun σ _ => hterm σ)
  have hfun_eq : (fun s => (A s).det) =
      fun s => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin 4, A s (σ j) j := by
    funext s; simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hfun_eq]
  convert hsum using 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · simp [Matrix.updateCol_self]
  · refine Finset.prod_congr rfl fun k hk => ?_
    simp [Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)]

/-- Off-diagonal mixed-partial determinants cancel identically by swapping columns `i ≠ j`. -/
private lemma p6b_piola_offdiag_cancel (M : Matrix (Fin 4) (Fin 4) ℝ) (v : R4)
    (H : Fin 4 → Fin 4 → R4) (hH : ∀ i j, H i j = H j i) :
    ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
      (((M.updateCol i v).updateCol j (H i j)).det) = 0 := by
  let f : Fin 4 → Fin 4 → ℝ := fun i j =>
    if i = j then 0 else ((M.updateCol i v).updateCol j (H i j)).det
  have hS_eq : (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
      (((M.updateCol i v).updateCol j (H i j)).det)) = ∑ i : Fin 4, ∑ j : Fin 4, f i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase Finset.univ (f i) (Finset.mem_univ i)]
    have hfi : f i i = 0 := by simp [f]
    rw [hfi, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [f, (Finset.ne_of_mem_erase hj).symm]
  have hanti : ∀ i j : Fin 4, f i j = -f j i := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [f]
    · have hji : j ≠ i := Ne.symm hij
      simp only [f, hij, hji, ↓reduceIte]
      have hmat : (M.updateCol i v).updateCol j (H i j) =
          ((M.updateCol j v).updateCol i (H j i)).submatrix id (Equiv.swap i j) := by
        ext a k
        simp only [Matrix.submatrix_apply, id_eq]
        by_cases hkj : k = j
        · subst hkj
          simp [Matrix.updateCol_self, Equiv.swap_apply_right, hH]
        · by_cases hki : k = i
          · subst hki
            simp [Matrix.updateCol_ne hkj, Matrix.updateCol_ne hji, Matrix.updateCol_self, Equiv.swap_apply_left]
          · simp [Matrix.updateCol_ne hkj, Matrix.updateCol_ne hki,
              Equiv.swap_apply_of_ne_of_ne hki hkj]
      rw [hmat, Matrix.det_permute', Equiv.Perm.sign_swap hij]
      simp
  have hneg : (∑ i : Fin 4, ∑ j : Fin 4, f i j) = -(∑ i : Fin 4, ∑ j : Fin 4, f i j) := by
    calc ∑ i : Fin 4, ∑ j : Fin 4, f i j
        = ∑ i : Fin 4, ∑ j : Fin 4, -f j i :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hanti i j
      _ = -(∑ i : Fin 4, ∑ j : Fin 4, f j i) := by simp [Finset.sum_neg_distrib]
      _ = -(∑ j : Fin 4, ∑ i : Fin 4, f j i) := by rw [Finset.sum_comm]
  rw [hS_eq]; linarith

/-- Partial derivative along `t` of `G : ℝ × R4 → R4`. -/
private def p6bDt (G : ℝ × R4 → R4) (t : ℝ) (z : R4) : R4 :=
  fderiv ℝ (fun s : ℝ => G (s, z)) t 1

/-- Partial derivative along coordinate `j : Fin 4` of `G : ℝ × R4 → R4`. -/
private def p6bDj (G : ℝ × R4 → R4) (j : Fin 4) (t : ℝ) (z : R4) : R4 :=
  fderiv ℝ (fun w : R4 => G (t, w)) z (Pi.single j 1)

/-- `4 × 4` spatial Jacobian matrix of `G(t, ·)` at `z`. -/
private def p6bJacMat (G : ℝ × R4 → R4) (t : ℝ) (z : R4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a j => p6bDj G j t z a

/-- Spatial Jacobian determinant of `G(t, ·)` at `z`. -/
private def p6bJacDet (G : ℝ × R4 → R4) (t : ℝ) (z : R4) : ℝ :=
  (p6bJacMat G t z).det

/-- `i`-th component of the Piola flux vector field for `(G, ρ)`. -/
private def p6bPiola (G : ℝ × R4 → R4) (ρ : R4 → ℝ) (i : Fin 4) (t : ℝ) (z : R4) : ℝ :=
  ρ (G (t, z)) * ((p6bJacMat G t z).updateCol i (p6bDt G t z)).det

private lemma p6bJacDet_eq_fderiv_det {G : ℝ × R4 → R4} {t : ℝ} {z : R4} :
    p6bJacDet G t z = (fderiv ℝ (fun w : R4 => G (t, w)) z).det := by
  have hmat : p6bJacMat G t z =
      LinearMap.toMatrix' (fderiv ℝ (fun w : R4 => G (t, w)) z).toLinearMap := by
    ext a j
    simp [p6bJacMat, p6bDj, LinearMap.toMatrix'_apply]
  change (p6bJacMat G t z).det = LinearMap.det (fderiv ℝ (fun w : R4 => G (t, w)) z).toLinearMap
  rw [hmat, LinearMap.det_toMatrix']

private lemma p6b_hasDerivAt_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : R4 → E} {z : R4} (hh : DifferentiableAt ℝ h z) (i : Fin 4) :
    HasDerivAt (fun s : ℝ => h (Function.update z i s)) (fderiv ℝ h z (Pi.single i 1)) (z i) := by
  have hu : HasDerivAt (fun s : ℝ => Function.update z i s) (Pi.single i (1 : ℝ)) (z i) := by
    rw [hasDerivAt_pi]
    intro k
    by_cases hki : k = i
    · subst hki
      simp_rw [Function.update_self, Pi.single_eq_same]
      exact hasDerivAt_id (z k)
    · simpa only [Function.update_of_ne hki, Pi.single_eq_of_ne hki] using hasDerivAt_const (z i) (z k)
  have hcomp : HasDerivAt (fun s : ℝ => h (Function.update z i s))
      ((fderiv ℝ h (Function.update z i (z i))) (Pi.single i 1)) (z i) :=
    (by rw [Function.update_eq_self]; exact hh.hasFDerivAt :
      HasFDerivAt h (fderiv ℝ h (Function.update z i (z i))) (Function.update z i (z i))).comp_hasDerivAt (z i) hu
  simpa only [Function.update_eq_self] using hcomp

private lemma p6b_hasDerivAt_snd_fderiv_dir {G : ℝ × R4 → R4} {t : ℝ} {z : R4}
    (hG : ContDiffAt ℝ 2 G (t, z)) (v w : ℝ × R4) :
    HasDerivAt (fun s : ℝ => fderiv ℝ G ((t, z) + s • v) w)
      (fderiv ℝ (fderiv ℝ G) (t, z) v w) 0 := by
  have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ G) (t, z) :=
    hG.fderiv_right (by norm_num)
  have h1 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (t, z)) (t, z) :=
    (hfd_cd.differentiableAt one_ne_zero).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (t, z) + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (t, z)
  have h3 := (show HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (t, z)) ((t, z) + (0 : ℝ) • v) by
    simpa using h1).comp_hasDerivAt 0 h2
  exact ((ContinuousLinearMap.apply ℝ R4 w).hasFDerivAt.comp_hasDerivAt 0 h3)

private lemma p6b_p6bDt_eq_fderiv {G : ℝ × R4 → R4} {t : ℝ} {z : R4}
    (hG : DifferentiableAt ℝ G (t, z)) :
    p6bDt G t z = fderiv ℝ G (t, z) (1, 0) := by
  have h1 : HasFDerivAt (fun s : ℝ => (s, z)) (ContinuousLinearMap.inl ℝ ℝ R4) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const z t)
  have hc := (hG.hasFDerivAt.comp t h1).fderiv
  dsimp only [p6bDt]
  rw [show (fun s : ℝ => G (s, z)) = G ∘ (fun s : ℝ => (s, z)) from rfl, hc]
  rfl

private lemma p6b_p6bDj_eq_fderiv {G : ℝ × R4 → R4} {t : ℝ} {z : R4}
    (hG : DifferentiableAt ℝ G (t, z)) (j : Fin 4) :
    p6bDj G j t z = fderiv ℝ G (t, z) (0, Pi.single j 1) := by
  have h1 : HasFDerivAt (fun w : R4 => (t, w)) (ContinuousLinearMap.inr ℝ ℝ R4) z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  have hc := (hG.hasFDerivAt.comp z h1).fderiv
  dsimp only [p6bDj]
  rw [show (fun w : R4 => G (t, w)) = G ∘ (fun w : R4 => (t, w)) from rfl, hc]
  rfl

/-- **Exact 4D Piola Identity**:
`d/dt (ρ(G(t, z)) * det(D_z G(t, z))) = ∑ i : Fin 4, ∂/∂z_i (p6bPiola G ρ i t z)`! -/
private theorem p6b_piola_identity {G : ℝ × R4 → R4} {ρ : R4 → ℝ} {t : ℝ} {z : R4}
    (hG : ContDiffAt ℝ 2 G (t, z)) (hρ : ContDiffAt ℝ 1 ρ (G (t, z))) :
    HasDerivAt (fun s : ℝ => ρ (G (s, z)) * p6bJacDet G s z)
      (∑ i : Fin 4, deriv (fun s : ℝ => p6bPiola G ρ i t (Function.update z i s)) (z i)) t := by
  have hG_ev : ∀ᶠ p : ℝ × R4 in 𝓝 (t, z), DifferentiableAt ℝ G p := by
    have h1 := hG.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)
    filter_upwards [h1] with p hp
    exact hp.differentiableAt (by norm_num)
  have hG_ev_t : ∀ᶠ s : ℝ in 𝓝 t, DifferentiableAt ℝ G (s, z) :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hG_ev
  have hG_ev_z : ∀ i : Fin 4, ∀ᶠ s : ℝ in 𝓝 (z i), DifferentiableAt ℝ G (t, Function.update z i s) := fun i => by
    have hcont : ContinuousAt (fun s : ℝ => (t, Function.update z i s)) (z i) :=
      continuousAt_const.prodMk (continuousAt_pi.mpr fun k => by
        by_cases hki : k = i
        · subst hki
          simp_rw [Function.update_self]
          exact continuousAt_id
        · simpa only [Function.update_of_ne hki] using (continuousAt_const : ContinuousAt (fun _ : ℝ => z k) (z i)))
    have hmem : {p : ℝ × R4 | DifferentiableAt ℝ G p} ∈ 𝓝 (t, Function.update z i (z i)) := by
      rw [Function.update_eq_self]; exact hG_ev
    exact hcont.preimage_mem_nhds hmem
  have hsymm : IsSymmSndFDerivAt ℝ G (t, z) := hG.isSymmSndFDerivAt (by norm_num)
  let H2 := fderiv ℝ (fderiv ℝ G) (t, z)
  have hH_symm : ∀ u v : ℝ × R4, H2 u v = H2 v u := fun u v => hsymm.eq u v
  -- Derivatives of `p6bDj` in `t`:
  have hdDj_t : ∀ (j a : Fin 4),
      HasDerivAt (fun s => p6bDj G j s z a) (H2 (1, 0) (0, Pi.single j 1) a) t := fun j a => by
    have hev : (fun s => p6bDj G j s z) =ᶠ[𝓝 t] fun s => fderiv ℝ G (s, z) (0, Pi.single j 1) := by
      filter_upwards [hG_ev_t] with s hs
      exact p6b_p6bDj_eq_fderiv hs j
    have hshift : HasDerivAt (fun s => fderiv ℝ G ((t, z) + (s - t) • (1, (0 : R4))) (0, Pi.single j 1))
        (H2 (1, 0) (0, Pi.single j 1)) t := by
      have h0 := p6b_hasDerivAt_snd_fderiv_dir hG (1, 0) (0, Pi.single j 1)
      have h0' : HasDerivAt (fun s : ℝ => fderiv ℝ G ((t, z) + s • (1, (0 : R4))) (0, Pi.single j 1))
          (H2 (1, 0) (0, Pi.single j 1)) (t - t) := by simpa only [sub_self] using h0
      have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
      have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s - t) t h0'.hasFDerivAt hsub
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hcomp
      exact hcomp
    have hcurve : (fun s => fderiv ℝ G (s, z) (0, Pi.single j 1)) =
        fun s => fderiv ℝ G ((t, z) + (s - t) • (1, (0 : R4))) (0, Pi.single j 1) := by
      funext s; congr 1; congr 1; apply Prod.ext <;> simp
    rw [← hcurve] at hshift
    exact (hasDerivAt_pi.mp (hshift.congr_of_eventuallyEq hev)) a
  -- Derivatives of `p6bDt` and `p6bDj` in `z_i`:
  have hdDt_i : ∀ (i a : Fin 4),
      HasDerivAt (fun s => p6bDt G t (Function.update z i s) a)
        (H2 (0, Pi.single i 1) (1, 0) a) (z i) := fun i a => by
    have hev : (fun s => p6bDt G t (Function.update z i s)) =ᶠ[𝓝 (z i)]
        fun s => fderiv ℝ G (t, Function.update z i s) (1, 0) := by
      filter_upwards [hG_ev_z i] with s hs
      exact p6b_p6bDt_eq_fderiv hs
    have hshift : HasDerivAt (fun s => fderiv ℝ G ((t, z) + (s - z i) • (0, Pi.single i (1 : ℝ))) (1, 0))
        (H2 (0, Pi.single i 1) (1, 0)) (z i) := by
      have h0 := p6b_hasDerivAt_snd_fderiv_dir hG (0, Pi.single i 1) (1, 0)
      have h0' : HasDerivAt (fun s : ℝ => fderiv ℝ G ((t, z) + s • (0, Pi.single i (1 : ℝ))) (1, 0))
          (H2 (0, Pi.single i 1) (1, 0)) (z i - z i) := by simpa only [sub_self] using h0
      have hsub : HasDerivAt (fun s : ℝ => s - z i) 1 (z i) := (hasDerivAt_id (z i)).sub_const (z i)
      have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s - z i) (z i) h0'.hasFDerivAt hsub
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hcomp
      exact hcomp
    have hcurve : (fun s => fderiv ℝ G (t, Function.update z i s) (1, 0)) =
        fun s => fderiv ℝ G ((t, z) + (s - z i) • (0, Pi.single i (1 : ℝ))) (1, 0) := by
      funext s; congr 1; congr 1; apply Prod.ext
      · simp
      · ext k; by_cases hki : k = i
        · subst hki; simp [Function.update_self, Pi.single_eq_same]
        · simp [Function.update_of_ne hki, Pi.single_eq_of_ne hki]
    rw [← hcurve] at hshift
    exact (hasDerivAt_pi.mp (hshift.congr_of_eventuallyEq hev)) a
  have hdDj_i : ∀ (i j a : Fin 4),
      HasDerivAt (fun s => p6bDj G j t (Function.update z i s) a)
        (H2 (0, Pi.single i 1) (0, Pi.single j 1) a) (z i) := fun i j a => by
    have hev : (fun s => p6bDj G j t (Function.update z i s)) =ᶠ[𝓝 (z i)]
        fun s => fderiv ℝ G (t, Function.update z i s) (0, Pi.single j 1) := by
      filter_upwards [hG_ev_z i] with s hs
      exact p6b_p6bDj_eq_fderiv hs j
    have hshift : HasDerivAt
        (fun s => fderiv ℝ G ((t, z) + (s - z i) • (0, Pi.single i (1 : ℝ))) (0, Pi.single j 1))
        (H2 (0, Pi.single i 1) (0, Pi.single j 1)) (z i) := by
      have h0 := p6b_hasDerivAt_snd_fderiv_dir hG (0, Pi.single i 1) (0, Pi.single j 1)
      have h0' : HasDerivAt
          (fun s : ℝ => fderiv ℝ G ((t, z) + s • (0, Pi.single i (1 : ℝ))) (0, Pi.single j 1))
          (H2 (0, Pi.single i 1) (0, Pi.single j 1)) (z i - z i) := by simpa only [sub_self] using h0
      have hsub : HasDerivAt (fun s : ℝ => s - z i) 1 (z i) := (hasDerivAt_id (z i)).sub_const (z i)
      have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s - z i) (z i) h0'.hasFDerivAt hsub
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hcomp
      exact hcomp
    have hcurve : (fun s => fderiv ℝ G (t, Function.update z i s) (0, Pi.single j 1)) =
        fun s => fderiv ℝ G ((t, z) + (s - z i) • (0, Pi.single i (1 : ℝ))) (0, Pi.single j 1) := by
      funext s; congr 1; congr 1; apply Prod.ext
      · simp
      · ext k; by_cases hki : k = i
        · subst hki; simp [Function.update_self, Pi.single_eq_same]
        · simp [Function.update_of_ne hki, Pi.single_eq_of_ne hki]
    rw [← hcurve] at hshift
    exact (hasDerivAt_pi.mp (hshift.congr_of_eventuallyEq hev)) a
  -- Derivative of LHS in `t`:
  have hG_diff : DifferentiableAt ℝ G (t, z) := hG.differentiableAt (by norm_num)
  have hρ_diff : DifferentiableAt ℝ ρ (G (t, z)) := hρ.differentiableAt one_ne_zero
  have hdG_t : HasDerivAt (fun s => G (s, z)) (p6bDt G t z) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s, z)) (1, (0 : R4)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    rw [p6b_p6bDt_eq_fderiv hG_diff]
    exact hG_diff.hasFDerivAt.comp_hasDerivAt t h1
  have hdρ_t : HasDerivAt (fun s => ρ (G (s, z))) (fderiv ℝ ρ (G (t, z)) (p6bDt G t z)) t :=
    hρ_diff.hasFDerivAt.comp_hasDerivAt t hdG_t
  have hdDet_t : HasDerivAt (fun s => p6bJacDet G s z)
      (∑ j : Fin 4, ((p6bJacMat G t z).updateCol j (H2 (1, 0) (0, Pi.single j 1))).det) t :=
    p6b_hasDerivAt_det fun a j => hdDj_t j a
  have hLHS := hdρ_t.mul hdDet_t
  -- Derivative of each `p6bPiola G ρ i` in `z_i`:
  have hPiola_d : ∀ i : Fin 4,
      deriv (fun s : ℝ => p6bPiola G ρ i t (Function.update z i s)) (z i) =
        fderiv ℝ ρ (G (t, z)) (p6bDj G i t z) * ((p6bJacMat G t z).updateCol i (p6bDt G t z)).det +
        ρ (G (t, z)) * (((p6bJacMat G t z).updateCol i (H2 (1, 0) (0, Pi.single i 1))).det +
          ∑ j ∈ Finset.univ.erase i,
            (((p6bJacMat G t z).updateCol i (p6bDt G t z)).updateCol j
              (H2 (0, Pi.single i 1) (0, Pi.single j 1))).det) := by
    intro i
    have hGz_diff : DifferentiableAt ℝ (fun w : R4 => G (t, w)) z :=
      hG_diff.comp z ((differentiableAt_const t).prodMk differentiableAt_id)
    have hdG_i : HasDerivAt (fun s => G (t, Function.update z i s)) (p6bDj G i t z) (z i) :=
      p6b_hasDerivAt_update hGz_diff i
    have hdρ_i : HasDerivAt (fun s => ρ (G (t, Function.update z i s)))
        (fderiv ℝ ρ (G (t, z)) (p6bDj G i t z)) (z i) := by
      have h1 : HasDerivAt (fun s => ρ (G (t, Function.update z i s)))
          ((fderiv ℝ ρ (G (t, Function.update z i (z i)))) (p6bDj G i t z)) (z i) :=
        (by rw [Function.update_eq_self]; exact hρ_diff.hasFDerivAt :
          HasFDerivAt ρ (fderiv ℝ ρ (G (t, Function.update z i (z i))))
            (G (t, Function.update z i (z i)))).comp_hasDerivAt (z i) hdG_i
      simpa only [Function.update_eq_self] using h1
    let A_i : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s =>
      (p6bJacMat G t (Function.update z i s)).updateCol i (p6bDt G t (Function.update z i s))
    let A'_i : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a j =>
      if j = i then H2 (0, Pi.single i 1) (1, 0) a else H2 (0, Pi.single i 1) (0, Pi.single j 1) a
    have hAi_d : ∀ a j : Fin 4, HasDerivAt (fun s => A_i s a j) (A'_i a j) (z i) := fun a j => by
      by_cases hji : j = i
      · subst hji
        simpa [A_i, A'_i, Matrix.updateCol_self] using hdDt_i j a
      · simpa [A_i, A'_i, hji, Matrix.updateCol_ne hji, p6bJacMat] using hdDj_i i j a
    have hdet_i := p6b_hasDerivAt_det hAi_d
    have hAi0 : A_i (z i) = (p6bJacMat G t z).updateCol i (p6bDt G t z) := by
      simp [A_i, Function.update_eq_self]
    have hval : deriv (fun s => ρ (G (t, Function.update z i s)) * (A_i s).det) (z i) =
        fderiv ℝ ρ (G (t, z)) (p6bDj G i t z) * (A_i (z i)).det +
        ρ (G (t, Function.update z i (z i))) *
          ∑ j : Fin 4, ((A_i (z i)).updateCol j (fun a => A'_i a j)).det :=
      (hdρ_i.mul hdet_i).deriv
    change deriv (fun s => ρ (G (t, Function.update z i s)) * (A_i s).det) (z i) = _
    rw [hval, Function.update_eq_self, hAi0]
    congr 1; congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · congr 1
      ext a k
      by_cases hki : k = i
      · subst hki
        simp only [Matrix.updateCol_self, A'_i, Matrix.of_apply, ↓reduceIte]
        exact congrArg (fun u : R4 => u a) (hH_symm (0, Pi.single k 1) (1, 0))
      · simp [Matrix.updateCol_ne hki]
    · refine Finset.sum_congr rfl fun j hj => ?_
      congr 1
      ext a k
      by_cases hkj : k = j
      · subst hkj
        simp [Matrix.updateCol_self, A'_i, Finset.ne_of_mem_erase hj]
      · simp [Matrix.updateCol_ne hkj]
  -- Assemble LHS = RHS:
  convert hLHS using 1
  simp_rw [hPiola_d]
  rw [Finset.sum_add_distrib]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcram : (∑ i : Fin 4, fderiv ℝ ρ (G (t, z)) (p6bDj G i t z) *
      ((p6bJacMat G t z).updateCol i (p6bDt G t z)).det) =
      fderiv ℝ ρ (G (t, z)) (p6bDt G t z) * p6bJacDet G t z :=
    p6b_cramer_det_sum (fderiv ℝ ρ (G (t, z))).toLinearMap (p6bJacMat G t z) (p6bDt G t z)
  have hoff : (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
      (((p6bJacMat G t z).updateCol i (p6bDt G t z)).updateCol j
        (H2 (0, Pi.single i 1) (0, Pi.single j 1))).det) = 0 :=
    p6b_piola_offdiag_cancel (p6bJacMat G t z) (p6bDt G t z)
      (fun i j => H2 (0, Pi.single i 1) (0, Pi.single j 1))
      (fun i j => hH_symm (0, Pi.single i 1) (0, Pi.single j 1))
  rw [hcram, hoff, mul_zero, add_zero]

/-- **4D Box Integral Homotopy Invariance**: if `∂_t F = ∑_i ∂_{z_i} V_i` on `(-δ, 1 + δ) × R4`
with matching boundary values of `V_i` on opposite faces of `Box = ∏_i (a_i, b_i]`, then
`∫_{Box} F(0, z) = ∫_{Box} F(1, z)`. -/
private theorem p6b_box_integral_eq_of_div
    {a b : R4} (hab : ∀ i : Fin 4, a i ≤ b i)
    {δ_t : ℝ} (hδ_t : 0 < δ_t)
    {F : ℝ × R4 → ℝ} {V : Fin 4 → ℝ × R4 → ℝ}
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioo (-δ_t) (1 + δ_t) ×ˢ Set.univ))
    (hV_cd : ∀ i : Fin 4, ContDiffOn ℝ 1 (V i) (Set.Ioo (-δ_t) (1 + δ_t) ×ˢ Set.univ))
    (hdiv : ∀ t ∈ Set.Ioo (-δ_t) (1 + δ_t), ∀ z : R4,
      HasDerivAt (fun s => F (s, z))
        (∑ i : Fin 4, deriv (fun s => V i (t, Function.update z i s)) (z i)) t)
    (hbdy : ∀ t ∈ Set.Ioo (-δ_t) (1 + δ_t), ∀ (i : Fin 4) (z : R4),
      V i (t, Function.update z i (b i)) = V i (t, Function.update z i (a i))) :
    let Box : Set R4 := Set.univ.pi fun i => Set.Ioc (a i) (b i)
    (∫ z in Box, F (0, z)) = ∫ z in Box, F (1, z) := by
  intro Box
  let BoxCl : Set R4 := Set.univ.pi fun i => Set.Icc (a i) (b i)
  have hBox_sub_cl : Box ⊆ BoxCl := fun z hz i _ => Set.Ioc_subset_Icc_self (hz i trivial)
  have hBoxCl_cpt : IsCompact BoxCl := isCompact_univ_pi fun i => isCompact_Icc
  have hBox_meas : MeasurableSet Box := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hBox_fin : volume Box < ⊤ :=
    lt_of_le_of_lt (measure_mono hBox_sub_cl) hBoxCl_cpt.measure_lt_top
  let μ : Measure R4 := volume.restrict Box
  have : IsFiniteMeasure μ := ⟨by simp [μ, hBox_fin]⟩
  let I : ℝ → ℝ := fun t => ∫ z in Box, F (t, z)
  -- Partial derivative `dV i (t, z) := deriv (fun s => V i (t, Function.update z i s)) (z i)`:
  let dV : Fin 4 → ℝ × R4 → ℝ := fun i p =>
    fderiv ℝ (V i) p (0, Pi.single i 1)
  have hdV_eq : ∀ (i : Fin 4) (t : ℝ), t ∈ Set.Ioo (-δ_t) (1 + δ_t) → ∀ z : R4,
      deriv (fun s => V i (t, Function.update z i s)) (z i) = dV i (t, z) := by
    intro i t ht z
    have hV_diff : DifferentiableAt ℝ (V i) (t, z) :=
      ((hV_cd i).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)).differentiableAt one_ne_zero
    have hVz_diff : DifferentiableAt ℝ (fun w : R4 => V i (t, w)) z :=
      hV_diff.comp z ((differentiableAt_const t).prodMk differentiableAt_id)
    have hd1 := p6b_hasDerivAt_update hVz_diff i
    have h2 : HasFDerivAt (fun w : R4 => (t, w)) (ContinuousLinearMap.inr ℝ ℝ R4) z :=
      (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
    have hfc := (hV_diff.hasFDerivAt.comp z h2).fderiv
    rw [hd1.deriv]
    change fderiv ℝ (V i ∘ fun w : R4 => (t, w)) z (Pi.single i 1) = _
    rw [hfc]; rfl
  have hdV_cont : ∀ i : Fin 4, ContinuousOn (dV i) (Set.Ioo (-δ_t) (1 + δ_t) ×ˢ Set.univ) := fun i => by
    have hopen : IsOpen (Set.Ioo (-δ_t) (1 + δ_t) ×ˢ (Set.univ : Set R4)) := isOpen_Ioo.prod isOpen_univ
    have hfd_cont : ContinuousOn (fderiv ℝ (V i)) (Set.Ioo (-δ_t) (1 + δ_t) ×ˢ Set.univ) :=
      ((hV_cd i).continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl).congr fun p hp =>
        (fderivWithin_of_isOpen hopen hp).symm
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single i (1 : ℝ))).continuous.comp_continuousOn hfd_cont
  -- Show `HasDerivAt I 0 t₀` for every `t₀ ∈ Icc 0 1`:
  have hI_deriv : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt I 0 t₀ := by
    intro t₀ ht₀
    have ht₀_open : t₀ ∈ Set.Ioo (-δ_t) (1 + δ_t) := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    let r_t : ℝ := min (t₀ + δ_t) (1 + δ_t - t₀) / 2
    have hrt_pos : 0 < r_t := by
      have : 0 < min (t₀ + δ_t) (1 + δ_t - t₀) := lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2])
      positivity
    have hball_sub : Metric.closedBall t₀ r_t ⊆ Set.Ioo (-δ_t) (1 + δ_t) := by
      intro s hs
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs
      have h1 : r_t ≤ (t₀ + δ_t) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have h2 : r_t ≤ (1 + δ_t - t₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      exact ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    let F' : ℝ → R4 → ℝ := fun t z => ∑ i : Fin 4, dV i (t, z)
    have hF'_cont : ContinuousOn (fun p : ℝ × R4 => F' p.1 p.2)
        (Metric.closedBall t₀ r_t ×ˢ BoxCl) := by
      refine continuousOn_finsetSum Finset.univ fun i _ => (hdV_cont i).mono ?_
      exact Set.prod_mono hball_sub (Set.subset_univ _)
    obtain ⟨B_val, hB_val⟩ := (isCompact_closedBall t₀ r_t |>.prod hBoxCl_cpt).exists_bound_of_continuousOn hF'_cont
    have hF_int : ∀ t ∈ Set.Ioo (-δ_t) (1 + δ_t), Integrable (fun z => F (t, z)) μ := fun t ht => by
      have hc : ContinuousOn (fun z : R4 => F (t, z)) BoxCl :=
        hF_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun z _ => ⟨ht, trivial⟩)
      exact (hc.integrableOn_compact hBoxCl_cpt).mono_set hBox_sub_cl
    have hd_main := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun t z => F (t, z)) (F' := F') (bound := fun _ : R4 => max B_val 0)
      (s := Metric.ball t₀ r_t) (Metric.ball_mem_nhds t₀ hrt_pos)
      (by
        filter_upwards [isOpen_Ioo.mem_nhds ht₀_open] with s hs
        exact (hF_int s hs).aestronglyMeasurable)
      (hF_int t₀ ht₀_open)
      (by
        have hc : ContinuousOn (fun z : R4 => F' t₀ z) BoxCl :=
          hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun z hz => ⟨Metric.mem_closedBall_self hrt_pos.le, hz⟩)
        exact ((hc.integrableOn_compact hBoxCl_cpt).mono_set hBox_sub_cl).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem hBox_meas] with z hz s hs
        exact (hB_val (s, z) ⟨Metric.ball_subset_closedBall hs, hBox_sub_cl hz⟩).trans (le_max_left _ _))
      (integrable_const _)
      (by
        filter_upwards [ae_restrict_mem hBox_meas] with z _ s hs
        have hs_o : s ∈ Set.Ioo (-δ_t) (1 + δ_t) := hball_sub (Metric.ball_subset_closedBall hs)
        have h1 := hdiv s hs_o z
        have heq : (∑ i : Fin 4, deriv (fun u => V i (s, Function.update z i u)) (z i)) = F' s z :=
          Finset.sum_congr rfl fun i _ => hdV_eq i s hs_o z
        rwa [heq] at h1)
    -- Show `∫ z in Box, F' t₀ z = 0` via `volume_preserving_piFinSuccAbove` + 1D FTC:
    have hzero : (∫ z : R4, F' t₀ z ∂μ) = 0 := by
      have hdV_int : ∀ i : Fin 4, Integrable (fun z : R4 => dV i (t₀, z)) μ := fun i => by
        have hc : ContinuousOn (fun z : R4 => dV i (t₀, z)) BoxCl :=
          (hdV_cont i).comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht₀_open, trivial⟩)
        exact (hc.integrableOn_compact hBoxCl_cpt).mono_set hBox_sub_cl
      change (∫ z : R4, ∑ i : Fin 4, dV i (t₀, z) ∂μ) = 0
      rw [integral_finsetSum Finset.univ fun i _ => hdV_int i]
      refine Finset.sum_eq_zero fun i _ => ?_
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) i
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) i
      let Box' : Set (Fin 3 → ℝ) := Set.univ.pi fun j => Set.Ioc (a (i.succAbove j)) (b (i.succAbove j))
      have hpre : e ⁻¹' (Set.Ioc (a i) (b i) ×ˢ Box') = Box := by
        ext z; simp only [Set.mem_preimage, Set.mem_prod, Box, Box', Set.mem_univ_pi, e,
          MeasurableEquiv.piFinSuccAbove_apply]
        constructor
        · rintro ⟨hi, hrest⟩ k
          by_cases hki : k = i
          · subst hki; exact hi
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
            exact hrest j
        · intro hz
          exact ⟨hz i, fun j => hz (i.succAbove j)⟩
      have hrewrite : (∫ z in Box, dV i (t₀, z)) =
          ∫ p in Set.Ioc (a i) (b i) ×ˢ Box', dV i (t₀, e.symm p) := by
        have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding
          (fun p : ℝ × (Fin 3 → ℝ) => dV i (t₀, e.symm p)) (Set.Ioc (a i) (b i) ×ˢ Box')
        rw [hpre] at h1
        rw [← h1]
        refine setIntegral_congr_fun hBox_meas fun z _ => ?_
        exact congrArg (fun w => dV i (t₀, w)) (e.symm_apply_apply z).symm
      have hint_prod : IntegrableOn (fun p : ℝ × (Fin 3 → ℝ) => dV i (t₀, e.symm p))
          (Set.Ioc (a i) (b i) ×ˢ Box') (volume.prod volume) := by
        have h1 : IntegrableOn (fun z : R4 => dV i (t₀, z)) (e ⁻¹' (Set.Ioc (a i) (b i) ×ˢ Box')) volume := by
          rw [hpre]; exact hdV_int i
        have h2 : (fun z : R4 => dV i (t₀, z)) = (fun p => dV i (t₀, e.symm p)) ∘ e := by
          funext z; simp
        rw [h2] at h1
        exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp h1
      have hswap : (∫ p in Set.Ioc (a i) (b i) ×ˢ Box', dV i (t₀, e.symm p)) =
          ∫ z' in Box', ∫ s in Set.Ioc (a i) (b i), dV i (t₀, e.symm (s, z')) := by
        change ∫ p, dV i (t₀, e.symm p) ∂((volume.prod volume).restrict (Set.Ioc (a i) (b i) ×ˢ Box')) = _
        rw [← Measure.prod_restrict]
        exact MeasureTheory.integral_prod_symm (fun p : ℝ × (Fin 3 → ℝ) => dV i (t₀, e.symm p))
          (by rwa [Measure.prod_restrict])
      change (∫ z in Box, dV i (t₀, z)) = 0
      rw [hrewrite, hswap]
      refine setIntegral_eq_zero_of_forall_eq_zero fun z' _ => ?_
      rw [← intervalIntegral.integral_of_le (hab i)]
      let z0 : R4 := e.symm (0, z')
      have hins_eq : ∀ u : ℝ, e.symm (u, z') = Function.update z0 i u := fun u => by
        apply e.injective
        rw [e.apply_symm_apply]
        have hz0_snd : i.removeNth z0 = z' := congrArg Prod.snd (e.apply_symm_apply (0, z'))
        apply Prod.ext
        · simp [e, Function.update_self]
        · ext j
          change z' j = i.removeNth (Function.update z0 i u) j
          rw [Fin.removeNth_apply, Function.update_of_ne (Fin.succAbove_ne i j)]
          exact (congrFun hz0_snd j).symm
      let g1 : ℝ → ℝ := fun s => V i (t₀, Function.update z0 i s)
      have hg1_diff : ∀ s ∈ Set.uIcc (a i) (b i), DifferentiableAt ℝ g1 s := fun s _ => by
        have hV_d : DifferentiableAt ℝ (V i) (t₀, Function.update z0 i s) :=
          ((hV_cd i).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀_open, trivial⟩)).differentiableAt one_ne_zero
        have hins_d : DifferentiableAt ℝ (fun u : ℝ => Function.update z0 i u) s :=
          differentiableAt_pi.mpr fun k => by
            by_cases hki : k = i
            · subst hki
              simp_rw [Function.update_self]
              exact differentiableAt_id
            · simpa only [Function.update_of_ne hki] using
                (differentiableAt_const (z0 k) : DifferentiableAt ℝ (fun _ : ℝ => z0 k) s)
        exact hV_d.comp s ((differentiableAt_const t₀).prodMk hins_d)
      have hg1_deriv : ∀ s : ℝ, deriv g1 s = dV i (t₀, e.symm (s, z')) := fun s => by
        have hupd : g1 = fun u => V i (t₀, Function.update (Function.update z0 i s) i u) := by
          funext u; dsimp only [g1]; rw [Function.update_idem]
        have h1 := hdV_eq i t₀ ht₀_open (Function.update z0 i s)
        rw [Function.update_self] at h1
        rw [hupd, h1, hins_eq s]
      have hg1_int : IntervalIntegrable (deriv g1) volume (a i) (b i) := by
        have hcont : ContinuousOn (deriv g1) (Set.uIcc (a i) (b i)) := by
          have hcont_d : Continuous (fun s : ℝ => dV i (t₀, e.symm (s, z'))) := by
            have he_cont : Continuous (fun s : ℝ => (t₀, Function.update z0 i s)) :=
              continuous_const.prodMk (continuous_pi fun k => by
                by_cases hki : k = i
                · subst hki
                  simp_rw [Function.update_self]
                  exact continuous_id
                · simpa only [Function.update_of_ne hki] using
                    (continuous_const : Continuous (fun _ : ℝ => z0 k)))
            have hfun : (fun s : ℝ => dV i (t₀, e.symm (s, z'))) =
                fun s => dV i (t₀, Function.update z0 i s) :=
              funext fun s => congrArg (fun w => dV i (t₀, w)) (hins_eq s)
            rw [hfun]
            exact (hdV_cont i).comp_continuous he_cont fun _ => ⟨ht₀_open, trivial⟩
          simpa only [funext hg1_deriv] using hcont_d.continuousOn
        exact hcont.intervalIntegrable
      have hcongr : (∫ s in a i..b i, dV i (t₀, e.symm (s, z'))) = ∫ s in a i..b i, deriv g1 s :=
        intervalIntegral.integral_congr fun s _ => (hg1_deriv s).symm
      rw [hcongr, intervalIntegral.integral_deriv_eq_sub hg1_diff hg1_int]
      have hba : g1 (b i) = g1 (a i) := hbdy t₀ ht₀_open i z0
      rw [hba, sub_self]
    simpa [I, μ, hzero] using hd_main.2
  exact Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := I) (convex_Icc (0 : ℝ) 1)
    (fun t ht => (hI_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [((hI_deriv t ht).hasFDerivAt.hasFDerivWithinAt).fderivWithin
        ((uniqueDiffOn_Icc zero_lt_one) t ht)]
      ext; simp)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)

/-! ## Section 2: Spherical Parameterization & General 4D Ball-2 Obstruction Theorem -/

/-- Smooth spherical parameterization `(φ, θ) ↦ (-sin φ cos θ, sin φ sin θ, cos φ) ∈ S²`,
placing `symHitPole = (1, 0, 0)` uniquely at `(φ, θ) = (π / 2, π) ∈ (0, π) × (0, 2π)`. -/
private def p6bSphParam (φ θ : ℝ) : Euc 3 :=
  WithLp.toLp 2 ![-Real.sin φ * Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ]

private lemma p6bSphParam_mem_sphere (φ θ : ℝ) : p6bSphParam φ θ ∈ SphereS2 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖p6bSphParam φ θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [p6bSphParam, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 := Real.sin_sq_add_cos_sq φ
    nlinarith
  nlinarith [norm_nonneg (p6bSphParam φ θ)]

private lemma p6bSphParam_R4_contDiff :
    ContDiff ℝ ∞ (fun p : ℝ × R4 => p6bSphParam (p.2 2) (p.2 3)) := by
  have hc2 : ContDiff ℝ ∞ (fun p : ℝ × R4 => p.2 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (2 : Fin 4)).contDiff.comp contDiff_snd
  have hc3 : ContDiff ℝ ∞ (fun p : ℝ × R4 => p.2 3) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (3 : Fin 4)).contDiff.comp contDiff_snd
  have heq : (fun p : ℝ × R4 => p6bSphParam (p.2 2) (p.2 3)) =
      fun p => (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (fun i : Fin 3 => ![fun p : ℝ × R4 => -Real.sin (p.2 2) * Real.cos (p.2 3),
          fun p : ℝ × R4 => Real.sin (p.2 2) * Real.sin (p.2 3),
          fun p : ℝ × R4 => Real.cos (p.2 2)] i p) := by
    funext p; ext i; fin_cases i <;> rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (Real.contDiff_sin.comp hc2).neg.mul (Real.contDiff_cos.comp hc3)
  · exact (Real.contDiff_sin.comp hc2).mul (Real.contDiff_sin.comp hc3)
  · exact Real.contDiff_cos.comp hc2

private lemma p6bSphParam_at_hitPole :
    p6bSphParam (Real.pi / 2) Real.pi = symHitPole.1 := by
  ext i; fin_cases i <;>
    simp [p6bSphParam, symHitPole, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi]

private lemma p6bSphParam_eq_hitPole_iff {φ θ : ℝ}
    (hφ : φ ∈ Set.Icc (0 : ℝ) Real.pi) (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    p6bSphParam φ θ = symHitPole.1 ↔ φ = Real.pi / 2 ∧ θ = Real.pi := by
  constructor
  · intro hEq
    have h0 := congrArg (fun u : Euc 3 => u 0) hEq
    have h2 := congrArg (fun u : Euc 3 => u 2) hEq
    simp only [p6bSphParam, symHitPole, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
    have hφ_eq : φ = Real.pi / 2 :=
      Real.injOn_cos hφ ⟨by positivity, by linarith [Real.pi_pos]⟩ (by rw [h2, Real.cos_pi_div_two])
    subst hφ_eq
    rw [Real.sin_pi_div_two, neg_one_mul] at h0
    have hcos : Real.cos θ = -1 := by linarith
    have hθ_eq : θ = Real.pi := by
      by_cases hle : θ ≤ Real.pi
      · exact Real.injOn_cos ⟨hθ.1, hle⟩ ⟨Real.pi_pos.le, le_rfl⟩ (by rw [hcos, Real.cos_pi])
      · have h2p : 2 * Real.pi - θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith [hθ.2], by linarith⟩
        have hc2 : Real.cos (2 * Real.pi - θ) = Real.cos Real.pi := by
          rw [Real.cos_two_pi_sub, hcos, Real.cos_pi]
        have := Real.injOn_cos h2p ⟨Real.pi_pos.le, le_rfl⟩ hc2
        linarith
    exact ⟨rfl, hθ_eq⟩
  · rintro ⟨rfl, rfl⟩; exact p6bSphParam_at_hitPole

private lemma p6b_symCore_zero_norm_lt_7_4 (q : SphereS2) :
    ‖symCore 0 q.1‖ < 7 / 4 := by
  have hsq := sphereS2_coord_sq_sum q
  have hx_le : |q.1 0| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)])
  have hy_le : |q.1 1| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 2)])
  have hz_le : |q.1 2| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)])
  have hnsq : ‖symCore 0 q.1‖ ^ 2 < (7 / 4 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    have hcoord0 : ∀ t : ℝ, |t| ≤ 1 → |(1 - symB2 t) * t + 0 * (symB2 t * symSign t)| ≤ 1 := fun t ht => by
      have hb := symB2_bounds t
      rw [zero_mul, add_zero, abs_mul, abs_of_nonneg (by linarith)]
      nlinarith [abs_nonneg t]
    have h0_of : |q.1 2| ≤ 3 / 4 → symCore 0 q.1 0 = q.1 0 := fun h => by
      simp [symCore, symB1_eq_zero h]
    have h1_of : |q.1 2| ≤ 13 / 16 → symCore 0 q.1 1 = q.1 2 := fun h => by
      simp [symCore, symB2_eq_zero h]
    have h2_of : |q.1 1| ≤ 3 / 4 → symCore 0 q.1 2 = q.1 0 := fun h => by
      simp [symCore, symB1_eq_zero h]
    have h3_of : |q.1 1| ≤ 13 / 16 → symCore 0 q.1 3 = q.1 1 := fun h => by
      simp [symCore, symB2_eq_zero h]
    by_cases hz : 3 / 4 < |q.1 2|
    · have hy : |q.1 1| < 23 / 32 := sphereS2_y_small_of_z_ge (by linarith)
      have h2 := h2_of (by linarith)
      have h3 := h3_of (by linarith)
      have hb1 := symB1_bounds (q.1 2)
      have h0_abs : |symCore 0 q.1 0| ≤ 1 := by
        change |(1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2)| ≤ 1
        calc _ ≤ |(1 - symB1 (q.1 2)) * q.1 0| + |symB1 (q.1 2)| := abs_sub _ _
          _ = (1 - symB1 (q.1 2)) * |q.1 0| + symB1 (q.1 2) := by
              rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb1.1]
          _ ≤ 1 := by nlinarith
      have h0sq : symCore 0 q.1 0 ^ 2 ≤ 1 := by simpa using sq_le_sq_of_abs_le h0_abs
      have h1sq : symCore 0 q.1 1 ^ 2 ≤ 1 := by
        have := sq_le_sq_of_abs_le (hcoord0 (q.1 2) hz_le)
        change ((1 - symB2 (q.1 2)) * q.1 2 + 0 * (symB2 (q.1 2) * symSign (q.1 2))) ^ 2 ≤ 1
        linarith
      have hzsq : (3 / 4 : ℝ) ^ 2 < q.1 2 ^ 2 := sq_lt_sq_of_lt_abs (by norm_num) hz
      rw [h2, h3]; nlinarith
    · push Not at hz
      by_cases hy : 3 / 4 < |q.1 1|
      · have h0 := h0_of hz
        have h1 := h1_of (by linarith)
        have hb1 := symB1_bounds (q.1 1)
        have h2_abs : |symCore 0 q.1 2| ≤ 1 := by
          change |(1 - symB1 (q.1 1)) * q.1 0 - symB1 (q.1 1)| ≤ 1
          calc _ ≤ |(1 - symB1 (q.1 1)) * q.1 0| + |symB1 (q.1 1)| := abs_sub _ _
            _ = (1 - symB1 (q.1 1)) * |q.1 0| + symB1 (q.1 1) := by
                rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb1.1]
            _ ≤ 1 := by nlinarith
        have h2sq : symCore 0 q.1 2 ^ 2 ≤ 1 := by simpa using sq_le_sq_of_abs_le h2_abs
        have h3sq : symCore 0 q.1 3 ^ 2 ≤ 1 := by
          have := sq_le_sq_of_abs_le (hcoord0 (q.1 1) hy_le)
          change ((1 - symB2 (q.1 1)) * q.1 1 + 0 * (symB2 (q.1 1) * symSign (q.1 1))) ^ 2 ≤ 1
          linarith
        have hysq : (3 / 4 : ℝ) ^ 2 < q.1 1 ^ 2 := sq_lt_sq_of_lt_abs (by norm_num) hy
        rw [h0, h1]; nlinarith
      · push Not at hy
        have h0 := h0_of hz
        have h1 := h1_of (by linarith)
        have h2 := h2_of hy
        have h3 := h3_of (by linarith)
        rw [h0, h1, h2, h3]; nlinarith
  nlinarith [norm_nonneg (symCore 0 q.1)]

/-- `f : Euc 2 → Euc4` (smooth on an open neighborhood of a compact set `K ⊂ Euc 2`) has Lebesgue
measure zero image in `Euc4`, hence misses a point `p₀ ∈ Metric.ball (0 : Euc4) (7 / 4)`. -/
private lemma p6b_exists_point_avoiding_surface
    {W_open K : Set (Euc 2)} (hW_open : IsOpen W_open) (hK_sub : K ⊆ W_open)
    {f : Euc 2 → Euc4} (hf_cd : ContDiffOn ℝ ∞ f W_open) :
    ∃ p₀ : Euc4, p₀ ∈ Metric.ball (0 : Euc4) (7 / 4) ∧ ∀ x ∈ K, f x ≠ p₀ := by
  let f4 : R4 → R4 := fun z => euc4ToR4 (f (WithLp.toLp 2 ![z 0, z 1]))
  let proj2 : R4 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![ContinuousLinearMap.proj (0 : Fin 4), ContinuousLinearMap.proj (1 : Fin 4)])
  have hf4_eq : f4 = fun z => euc4ToR4 (f (proj2 z)) := by
    funext z; dsimp only [f4]; congr 2; ext i; fin_cases i <;> rfl
  let K4 : Set R4 := {z : R4 | proj2 z ∈ K ∧ z 2 = 0 ∧ z 3 = 0}
  have hK4_sub : K4 ⊆ {z : R4 | z 2 = 0} := fun z hz => hz.2.1
  let subH : Submodule ℝ R4 :=
    { carrier := {z : R4 | z 2 = 0}
      add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; linarith
      zero_mem' := rfl
      smul_mem' := fun _ _ ha => by simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at ha ⊢; rw [ha, mul_zero] }
  have hsubH_ne : subH ≠ ⊤ := fun h => by
    have hmem : (Pi.single (2 : Fin 4) (1 : ℝ) : R4) ∈ (subH : Set R4) := by rw [h]; trivial
    simp [subH] at hmem
  have hK4_null : volume K4 = 0 :=
    measure_mono_null hK4_sub (Measure.addHaar_submodule volume subH hsubH_ne)
  have hf4_diff : DifferentiableOn ℝ f4 K4 := by
    rw [hf4_eq]
    intro z hz
    have h1 : ContDiffAt ℝ ∞ f (proj2 z) :=
      hf_cd.contDiffAt (hW_open.mem_nhds (hK_sub hz.1))
    exact ((euc4ToR4.contDiff.contDiffAt.comp _ h1).comp z proj2.contDiff.contDiffAt).differentiableAt
      (by simp) |>.differentiableWithinAt
  have himg_null : volume (f4 '' K4) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf4_diff hK4_null
  -- The cube `C := ∏_i (-1/2, 1/2)` sits inside `r4ToEuc4 ⁻¹' ball 0 (7/4)` and has positive volume:
  let Cube : Set R4 := Set.univ.pi fun _ : Fin 4 => Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)
  have hCube_pos : 0 < volume Cube := by
    rw [Real.volume_pi_Ioo]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : (1 / 2 : ℝ) - -(1 / 2 : ℝ) = 1 := by norm_num
    rw [h1, ENNReal.ofReal_one, one_pow]
    exact zero_lt_one
  have hne : (Cube \ (f4 '' K4)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact (not_lt_of_ge ((measure_mono hemp).trans himg_null.le)) hCube_pos
  obtain ⟨w, hwC, hwnot⟩ := hne
  refine ⟨r4ToEuc4 w, ?_, fun x hx hEq => ?_⟩
  · rw [mem_ball_zero_iff]
    have hwn : ‖w‖ ≤ 1 / 2 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      intro i
      have hi := hwC i trivial
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hi.1, hi.2]
    linarith [r4ToEuc4_norm_le w]
  · apply hwnot
    let z : R4 := ![x 0, x 1, 0, 0]
    have hproj : proj2 z = x := by ext i; fin_cases i <;> rfl
    refine ⟨z, ⟨hproj.symm ▸ hx, rfl, rfl⟩, ?_⟩
    rw [hf4_eq]; dsimp only; rw [hproj, hEq, euc4ToR4_r4ToEuc4]

private lemma p6b_sphereReflectTo_hitPole (v : Euc 2) :
    sphereReflectTo symHitPole (sphereS2HemispherePlus v) =
      WithLp.toLp 2 ![(1 - v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2),
        2 * v 1 / (1 + v 0 ^ 2 + v 1 ^ 2),
        2 * v 0 / (1 + v 0 ^ 2 + v 1 ^ 2)] := by
  have hne : symHitPole.1 ≠ northPoleS2.1 := fun he => by
    have := congrArg (fun u : Euc 3 => u 0) he; simp [symHitPole, northPoleS2] at this
  have hinner : ∀ a b : Euc 3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp; ring
  have hw_sq : ‖symHitPole.1 - northPoleS2.1‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [PiLp.sub_apply, symHitPole, northPoleS2]; norm_num
  unfold sphereReflectTo; simp only [hne, ↓reduceIte, hw_sq]
  ext i; fin_cases i <;> simp [hinner, symHitPole, northPoleS2, sphereS2HemispherePlus, stereoDenom]

private lemma p6b_sphereReflectTo_hitPole_zero :
    sphereReflectTo symHitPole (sphereS2HemispherePlus 0) = symHitPole.1 := by
  rw [p6b_sphereReflectTo_hitPole 0]
  ext i; fin_cases i <;> simp [symHitPole]

/-- **General 4D Ball-2 Unique-Transverse-Hit Obstruction**:
Let `U ⊆ OpenD2` be open with `closure U ⊆ W_open ⊆ OpenD2`, and let `f : Euc 2 → Euc4` be `C^∞`
on `W_open` with `f(frontier U) ⊆ sphere 0 2`. Then `f` on `closure U` CANNOT intersect
`symCore 0 '' SphereS2` at a unique point `(x₀, symHitPole)` transversely! -/
theorem swarmW09C_no_unique_transverse_hit_of_ball2_avoid_bdy
    {U W_open : Set (Euc 2)} (hU_open : IsOpen U) (hW_open : IsOpen W_open)
    (hU_sub_open : closure U ⊆ OpenD2) (hU_sub_W : closure U ⊆ W_open)
    {f : Euc 2 → Euc4} (hf_cd : ContDiffOn ℝ ∞ f W_open)
    (hf_fr : ∀ x ∈ frontier U, ‖f x‖ = 2)
    {x₀ : Euc 2} (hx₀_U : x₀ ∈ U)
    (hHit : f x₀ = symCore 0 symHitPole.1)
    (hUniq : ∀ x ∈ closure U, ∀ q : SphereS2, f x = symCore 0 q.1 → x = x₀ ∧ q = symHitPole)
    (hTr : IsTransverseAt f
      (fun v : Euc 2 => symCore 0 (sphereReflectTo symHitPole (sphereS2HemispherePlus v)))
      x₀ 0) :
    False := by
  classical
  -- 1. Pick `p₀ ∈ ball (0 : Euc4) (7/4)` avoiding `f '' closure U`:
  obtain ⟨p₀, hp₀_ball, hp₀_avoid⟩ := p6b_exists_point_avoiding_surface hW_open hU_sub_W hf_cd
  have hp₀_lt : ‖p₀‖ < 7 / 4 := mem_ball_zero_iff.mp hp₀_ball
  -- 2. Define box bounds `a, b : R4` and smooth homotopy `Φ : ℝ × R4 → R4` (on `U`):
  let a : R4 := ![(-1 : ℝ), -1, 0, 0]
  let b : R4 := ![(1 : ℝ), 1, Real.pi, 2 * Real.pi]
  have hab : ∀ i : Fin 4, a i ≤ b i := fun i => by
    fin_cases i <;> simp [a, b] <;> linarith [Real.pi_pos]
  let zToX : R4 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![ContinuousLinearMap.proj (0 : Fin 4), ContinuousLinearMap.proj (1 : Fin 4)])
  let Φ_euc : ℝ × R4 → Euc4 := fun p =>
    f (zToX p.2) - ((1 - p.1) • symCore 0 (p6bSphParam (p.2 2) (p.2 3)) + p.1 • p₀)
  let Φ : ℝ × R4 → R4 := fun p => euc4ToR4 (Φ_euc p)
  have hΦ_cd : ContDiffOn ℝ ∞ Φ (Set.univ ×ˢ (zToX ⁻¹' W_open)) := by
    refine euc4ToR4.contDiff.comp_contDiffOn ?_
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × R4 => f (zToX p.2)) (Set.univ ×ˢ (zToX ⁻¹' W_open)) :=
      hf_cd.comp (zToX.contDiff.contDiffOn.comp contDiffOn_snd fun _ _ => Set.mem_univ _)
        (fun _ hp => hp.2)
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × R4 =>
        (1 - p.1) • symCore 0 (p6bSphParam (p.2 2) (p.2 3)) + p.1 • p₀) :=
      ((contDiff_const.sub contDiff_fst).smul ((contDiff_symCore 0).comp p6bSphParam_R4_contDiff)).add
        (contDiff_fst.smul contDiff_const)
    exact h1.sub h2.contDiffOn
  -- 3. Small `δ_t > 0` keeping `‖(1 - t) • symCore 0 q + t • p₀‖ < 15 / 8` for all `t ∈ (-δ_t, 1 + δ_t)`:
  let δ_t : ℝ := 1 / 64
  have hδ_t : 0 < δ_t := by norm_num [δ_t]
  have hH_norm_lt : ∀ t ∈ Set.Icc (-δ_t) (1 + δ_t), ∀ q : SphereS2,
      ‖(1 - t) • symCore 0 q.1 + t • p₀‖ < 15 / 8 := by
    intro t ht q
    have hq : ‖symCore 0 q.1‖ < 7 / 4 := p6b_symCore_zero_norm_lt_7_4 q
    have h1 : |1 - t| + |t| ≤ 1 + 2 * δ_t := by
      have hlo := ht.1; have hhi := ht.2
      rcases le_or_gt 0 t with ht0 | ht0
      · rcases le_or_gt t 1 with ht1 | ht1
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg ht0]; linarith
        · rw [abs_of_neg (by linarith), abs_of_nonneg ht0]; linarith
      · rw [abs_of_pos (by linarith), abs_of_neg ht0]; linarith
    calc ‖(1 - t) • symCore 0 q.1 + t • p₀‖
        ≤ ‖(1 - t) • symCore 0 q.1‖ + ‖t • p₀‖ := norm_add_le _ _
      _ = |1 - t| * ‖symCore 0 q.1‖ + |t| * ‖p₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |1 - t| * (7 / 4) + |t| * (7 / 4) := by
          nlinarith [abs_nonneg (1 - t), abs_nonneg t]
      _ = (|1 - t| + |t|) * (7 / 4) := by ring
      _ ≤ (1 + 2 * δ_t) * (7 / 4) := mul_le_mul_of_nonneg_right h1 (by norm_num)
      _ < 15 / 8 := by norm_num [δ_t]
  -- 4. Compactness bounds at `t = 1` and away from `z₀ := (x₀, π/2, π)` at `t = 0`:
  have hclU_cpt : IsCompact (closure U) :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset isClosed_closure
      (hU_sub_open.trans Metric.ball_subset_closedBall)
  have hδ₁_ex : ∃ δ₁ > 0, ∀ x ∈ closure U, δ₁ ≤ ‖f x - p₀‖ := by
    by_cases hne : (closure U).Nonempty
    · have hcont : ContinuousOn (fun x : Euc 2 => ‖f x - p₀‖) (closure U) :=
        ((hf_cd.continuousOn.mono hU_sub_W).sub continuousOn_const).norm
      obtain ⟨xm, hxm, hmin⟩ := hclU_cpt.exists_isMinOn hne hcont
      exact ⟨‖f xm - p₀‖, norm_pos_iff.mpr (sub_ne_zero.mpr (hp₀_avoid xm hxm)), fun x hx => hmin hx⟩
    · exact ⟨1, zero_lt_one, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le⟩ := hδ₁_ex
  -- 5. Local diffeomorphism of `Φ(0, ·)` around `z₀ = (x₀ 0, x₀ 1, π/2, π)`:
  let z₀ : R4 := ![x₀ 0, x₀ 1, Real.pi / 2, Real.pi]
  have hz₀_x : zToX z₀ = x₀ := by ext i; fin_cases i <;> rfl
  have hz₀_U : zToX z₀ ∈ U := hz₀_x.symm ▸ hx₀_U
  have hz₀_W : zToX z₀ ∈ W_open := hU_sub_W (subset_closure hz₀_U)
  have hΦ0_z₀ : Φ (0, z₀) = 0 := by
    change euc4ToR4 (f (zToX z₀) - ((1 - (0 : ℝ)) • symCore 0 (p6bSphParam (z₀ 2) (z₀ 3)) + (0 : ℝ) • p₀)) = 0
    have h2 : z₀ 2 = Real.pi / 2 := rfl
    have h3 : z₀ 3 = Real.pi := rfl
    rw [hz₀_x, h2, h3, p6bSphParam_at_hitPole, sub_zero, one_smul, zero_smul, add_zero, hHit, sub_self, map_zero]
  have hΦ0_cd_at : ContDiffAt ℝ ∞ (fun z : R4 => Φ (0, z)) z₀ := by
    have hz₀_mem : ((0 : ℝ), z₀) ∈ (Set.univ : Set ℝ) ×ˢ (zToX ⁻¹' W_open) := ⟨trivial, hz₀_W⟩
    exact (hΦ_cd.contDiffAt ((isOpen_univ.prod (hW_open.preimage zToX.continuous)).mem_nhds hz₀_mem)).comp z₀
      (contDiffAt_const.prodMk contDiffAt_id)
  -- Show `fderiv ℝ (fun z => Φ (0, z)) z₀` is surjective (hence bijective `R4 ≃L[ℝ] R4`) from `hTr`:
  have hΦ0_bij : Function.Bijective (fderiv ℝ (fun z : R4 => Φ (0, z)) z₀) := by
    let g_refl : Euc 2 → Euc4 := fun v =>
      symCore 0 (sphereReflectTo symHitPole (sphereS2HemispherePlus v))
    have hEq_tr : f x₀ = g_refl 0 := by
      dsimp only [g_refl]; rw [p6b_sphereReflectTo_hitPole_zero]; exact hHit
    have htr_top := hTr hEq_tr
    -- Compute `fderiv ℝ (fun z => Φ_euc (0, z)) z₀` on `Pi.single j 1`:
    have hf_diff : DifferentiableAt ℝ f x₀ :=
      (hf_cd.contDiffAt (hW_open.mem_nhds (hU_sub_W (subset_closure hx₀_U)))).differentiableAt (by simp)
    have hpart_x : ∀ (u : Euc 2),
        fderiv ℝ (fun z : R4 => Φ_euc (0, z)) z₀ ![u 0, u 1, 0, 0] = fderiv ℝ f x₀ u := by
      intro u
      let ι₁ : Euc 2 →L[ℝ] R4 :=
        ContinuousLinearMap.pi ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2), 0, 0]
      have hcomp : (fun w : Euc 2 => Φ_euc (0, z₀ + ι₁ w)) =
          fun w => f (x₀ + w) - symCore 0 symHitPole.1 := by
        funext w; dsimp only [Φ_euc]; simp only [sub_zero, one_smul, zero_smul, add_zero]
        have hx : zToX (z₀ + ι₁ w) = x₀ + w := by ext i; fin_cases i <;> rfl
        have h2 : (z₀ + ι₁ w) 2 = Real.pi / 2 := by simp [z₀, ι₁]
        have h3 : (z₀ + ι₁ w) 3 = Real.pi := by simp [z₀, ι₁]
        rw [hx, h2, h3, p6bSphParam_at_hitPole]
      have hd1 : HasFDerivAt (fun w : Euc 2 => Φ_euc (0, z₀ + ι₁ w))
          ((fderiv ℝ (fun z : R4 => Φ_euc (0, z)) z₀).comp ι₁) 0 := by
        have hdiff : DifferentiableAt ℝ (fun z : R4 => Φ_euc (0, z)) z₀ := by
          have := hΦ0_cd_at.differentiableAt (by simp)
          exact (r4ToEuc4.differentiableAt.comp z₀ this).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z => (r4ToEuc4_euc4ToR4 (Φ_euc (0, z))).symm)
        have ha : HasFDerivAt (fun w : Euc 2 => z₀ + ι₁ w) ι₁ 0 := by
          simpa using ι₁.hasFDerivAt.const_add z₀
        have h0 : z₀ + ι₁ 0 = z₀ := by simp
        have hdiff' : HasFDerivAt (fun z : R4 => Φ_euc (0, z))
            (fderiv ℝ (fun z : R4 => Φ_euc (0, z)) z₀) (z₀ + ι₁ 0) := by
          rw [h0]; exact hdiff.hasFDerivAt
        exact HasFDerivAt.comp (g := fun z : R4 => Φ_euc (0, z)) (f := fun w : Euc 2 => z₀ + ι₁ w) 0 hdiff' ha
      have hd2 : HasFDerivAt (fun w : Euc 2 => f (x₀ + w) - symCore 0 symHitPole.1) (fderiv ℝ f x₀) 0 := by
        have ha : HasFDerivAt (fun w : Euc 2 => x₀ + w) (ContinuousLinearMap.id ℝ (Euc 2)) 0 := by
          simpa using (hasFDerivAt_id (0 : Euc 2)).const_add x₀
        have h0 : x₀ + (0 : Euc 2) = x₀ := add_zero x₀
        have hf' : HasFDerivAt f (fderiv ℝ f x₀) (x₀ + 0) := by
          rw [h0]; exact hf_diff.hasFDerivAt
        have hres := (hf'.comp 0 ha).sub_const (symCore 0 symHitPole.1)
        rwa [ContinuousLinearMap.comp_id] at hres
      rw [hcomp] at hd1
      have hEqL := hd1.unique hd2
      have hu_eq : ι₁ u = ![u 0, u 1, 0, 0] := by ext i; fin_cases i <;> rfl
      rw [← hu_eq]
      exact congrArg (fun L : Euc 2 →L[ℝ] Euc4 => L u) hEqL
    -- Compute `fderiv` in `(φ, θ)` and compare with `g_refl`:
    have hpart_s : ∀ (v : Euc 2),
        fderiv ℝ (fun z : R4 => Φ_euc (0, z)) z₀ ![0, 0, -2 * v 0, -2 * v 1] =
          -(fderiv ℝ g_refl 0 v) := by
      intro v
      let ψ : Euc 2 → Euc 3 := fun w => sphereReflectTo symHitPole (sphereS2HemispherePlus w)
      have hψ_val : ∀ w : Euc 2, ψ w = WithLp.toLp 2 ![
          (1 - w 0 ^ 2 - w 1 ^ 2) / (1 + w 0 ^ 2 + w 1 ^ 2),
          2 * w 1 / (1 + w 0 ^ 2 + w 1 ^ 2),
          2 * w 0 / (1 + w 0 ^ 2 + w 1 ^ 2)] := p6b_sphereReflectTo_hitPole
      -- Directional derivatives of `ψ` at `0` vs `p6bSphParam` at `(π/2, π)`:
      let L_ψ : Euc 2 →L[ℝ] Euc 3 :=
        (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi ![0, (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2),
            (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)])
      have hψ_hfd : HasFDerivAt ψ L_ψ 0 := by
        have hfun : ψ = fun w : Euc 2 => (EuclideanSpace.equiv (Fin 3) ℝ).symm
            ![(1 - w 0 ^ 2 - w 1 ^ 2) / (1 + w 0 ^ 2 + w 1 ^ 2),
              2 * w 1 / (1 + w 0 ^ 2 + w 1 ^ 2),
              2 * w 0 / (1 + w 0 ^ 2 + w 1 ^ 2)] := by funext w; rw [hψ_val]; rfl
        rw [hfun]
        have h0 : HasFDerivAt (fun w : Euc 2 => w 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
        have h1 : HasFDerivAt (fun w : Euc 2 => w 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
        have hden : HasFDerivAt (fun w : Euc 2 => 1 + w 0 ^ 2 + w 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
          have h := ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).add (by simpa using h0.pow 2)).add
            (by simpa using h1.pow 2)
          convert h using 1
          simp
        have hinv : HasFDerivAt (fun w : Euc 2 => (1 + w 0 ^ 2 + w 1 ^ 2)⁻¹) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
          have h := (hasDerivAt_inv (by simp : (1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2 ≠ 0)).comp_hasFDerivAt 0 hden
          rwa [smul_zero] at h
        have hA : HasFDerivAt (fun w : Euc 2 => (1 - w 0 ^ 2 - w 1 ^ 2) / (1 + w 0 ^ 2 + w 1 ^ 2))
            (0 : Euc 2 →L[ℝ] ℝ) 0 := by
          have hnum : HasFDerivAt (fun w : Euc 2 => 1 - w 0 ^ 2 - w 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
            have h := ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).sub (by simpa using h0.pow 2)).sub
              (by simpa using h1.pow 2)
            convert h using 1
            simp
          have h := (hnum.mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => div_eq_mul_inv _ _)
          convert h using 1
          simp
        have hB : HasFDerivAt (fun w : Euc 2 => 2 * w 1 / (1 + w 0 ^ 2 + w 1 ^ 2))
            ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
          have h := ((h1.const_mul 2).mul hinv).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => div_eq_mul_inv _ _)
          convert h using 1
          ext u; simp
        have hC : HasFDerivAt (fun w : Euc 2 => 2 * w 0 / (1 + w 0 ^ 2 + w 1 ^ 2))
            ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 := by
          have h := ((h0.const_mul 2).mul hinv).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => div_eq_mul_inv _ _)
          convert h using 1
          ext u; simp
        exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp 0
          (hasFDerivAt_pi.mpr fun i => by fin_cases i <;> assumption)
      have hψ0 : ψ 0 = symHitPole.1 := p6b_sphereReflectTo_hitPole_zero
      have hg_refl_hfd : HasFDerivAt g_refl ((fderiv ℝ (symCore 0) symHitPole.1).comp L_ψ) 0 := by
        have hsc : HasFDerivAt (symCore 0) (fderiv ℝ (symCore 0) symHitPole.1) (ψ 0) := by
          rw [hψ0]; exact ((contDiff_symCore 0).differentiable (by simp) symHitPole.1).hasFDerivAt
        exact hsc.comp 0 hψ_hfd
      -- Now differentiate `w ↦ Φ_euc (0, z₀ + (0, 0, -2 w 0, -2 w 1)) = f x₀ - symCore 0 (p6bSphParam (π/2 - 2 w 0) (π - 2 w 1))`:
      let ι₂ : Euc 2 →L[ℝ] R4 :=
        ContinuousLinearMap.pi ![0, 0, (-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          (-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)]
      have hP_hfd : HasFDerivAt (fun w : Euc 2 => p6bSphParam (Real.pi / 2 - 2 * w 0) (Real.pi - 2 * w 1)) L_ψ 0 := by
        have hfun : (fun w : Euc 2 => p6bSphParam (Real.pi / 2 - 2 * w 0) (Real.pi - 2 * w 1)) =
            fun w => (EuclideanSpace.equiv (Fin 3) ℝ).symm
              ![-Real.sin (Real.pi / 2 - 2 * w 0) * Real.cos (Real.pi - 2 * w 1),
                Real.sin (Real.pi / 2 - 2 * w 0) * Real.sin (Real.pi - 2 * w 1),
                Real.cos (Real.pi / 2 - 2 * w 0)] := by funext w; rfl
        rw [hfun]
        have hw0 : HasFDerivAt (fun w : Euc 2 => Real.pi / 2 - 2 * w 0)
            ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 := by
          have h := (hasFDerivAt_const (Real.pi / 2) (0 : Euc 2)).sub
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul 2)
          rwa [show (0 : Euc 2 →L[ℝ] ℝ) - (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) =
              (-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) by ext u; simp] at h
        have hw1 : HasFDerivAt (fun w : Euc 2 => Real.pi - 2 * w 1)
            ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
          have h := (hasFDerivAt_const Real.pi (0 : Euc 2)).sub
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul 2)
          rwa [show (0 : Euc 2 →L[ℝ] ℝ) - (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) =
              (-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) by ext u; simp] at h
        have hsin0 : HasFDerivAt (fun w : Euc 2 => Real.sin (Real.pi / 2 - 2 * w 0)) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
          have h := (Real.hasDerivAt_sin (Real.pi / 2 - 2 * (0 : Euc 2) 0)).comp_hasFDerivAt (0 : Euc 2) hw0
          rwa [show Real.cos (Real.pi / 2 - 2 * (0 : Euc 2) 0) •
              ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) = 0 by
              simp [Real.cos_pi_div_two]] at h
        have hcos0 : HasFDerivAt (fun w : Euc 2 => Real.cos (Real.pi / 2 - 2 * w 0))
            ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 := by
          have h := (Real.hasDerivAt_cos (Real.pi / 2 - 2 * (0 : Euc 2) 0)).comp_hasFDerivAt (0 : Euc 2) hw0
          rwa [show -Real.sin (Real.pi / 2 - 2 * (0 : Euc 2) 0) •
              ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) =
              (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) by
              ext u; simp [Real.sin_pi_div_two]] at h
        have hsin1 : HasFDerivAt (fun w : Euc 2 => Real.sin (Real.pi - 2 * w 1))
            ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
          have h := (Real.hasDerivAt_sin (Real.pi - 2 * (0 : Euc 2) 1)).comp_hasFDerivAt (0 : Euc 2) hw1
          rwa [show Real.cos (Real.pi - 2 * (0 : Euc 2) 1) •
              ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
              (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) by
              ext u; simp [Real.cos_pi]] at h
        have hcos1 : HasFDerivAt (fun w : Euc 2 => Real.cos (Real.pi - 2 * w 1)) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
          have h := (Real.hasDerivAt_cos (Real.pi - 2 * (0 : Euc 2) 1)).comp_hasFDerivAt (0 : Euc 2) hw1
          rwa [show -Real.sin (Real.pi - 2 * (0 : Euc 2) 1) •
              ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) = 0 by
              simp [Real.sin_pi]] at h
        refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp (0 : Euc 2)
          (hasFDerivAt_pi.mpr fun i => ?_)
        fin_cases i
        · have h := hsin0.neg.mul hcos1
          simp only [smul_zero, neg_zero, add_zero] at h
          exact h
        · have h := hsin0.mul hsin1
          rwa [show Real.sin (Real.pi / 2 - 2 * (0 : Euc 2) 0) •
              ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
              Real.sin (Real.pi - 2 * (0 : Euc 2) 1) • (0 : Euc 2 →L[ℝ] ℝ) =
              (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) by
              ext u; simp [Real.sin_pi_div_two]] at h
        · exact hcos0
      have hcomp2 : (fun w : Euc 2 => Φ_euc (0, z₀ + ι₂ w)) =
          fun w => f x₀ - symCore 0 (p6bSphParam (Real.pi / 2 - 2 * w 0) (Real.pi - 2 * w 1)) := by
        funext w; dsimp only [Φ_euc]; simp only [sub_zero, one_smul, zero_smul, add_zero]
        have hx : zToX (z₀ + ι₂ w) = x₀ := by
          ext i; fin_cases i <;> exact add_zero _
        have h2 : (z₀ + ι₂ w) 2 = Real.pi / 2 - 2 * w 0 := by simp [z₀, ι₂]; ring
        have h3 : (z₀ + ι₂ w) 3 = Real.pi - 2 * w 1 := by simp [z₀, ι₂]; ring
        rw [hx, h2, h3]
      have hd_lhs : HasFDerivAt (fun w : Euc 2 => Φ_euc (0, z₀ + ι₂ w))
          ((fderiv ℝ (fun z : R4 => Φ_euc (0, z)) z₀).comp ι₂) 0 := by
        have hdiff : DifferentiableAt ℝ (fun z : R4 => Φ_euc (0, z)) z₀ := by
          have := hΦ0_cd_at.differentiableAt (by simp)
          exact (r4ToEuc4.differentiableAt.comp z₀ this).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z => (r4ToEuc4_euc4ToR4 (Φ_euc (0, z))).symm)
        have ha : HasFDerivAt (fun w : Euc 2 => z₀ + ι₂ w) ι₂ 0 := by
          simpa using ι₂.hasFDerivAt.const_add z₀
        have h0 : z₀ + ι₂ 0 = z₀ := by simp
        have hdiff' : HasFDerivAt (fun z : R4 => Φ_euc (0, z))
            (fderiv ℝ (fun z : R4 => Φ_euc (0, z)) z₀) (z₀ + ι₂ 0) := by
          rw [h0]; exact hdiff.hasFDerivAt
        exact HasFDerivAt.comp (g := fun z : R4 => Φ_euc (0, z)) (f := fun w : Euc 2 => z₀ + ι₂ w) 0 hdiff' ha
      have hd_rhs : HasFDerivAt (fun w : Euc 2 =>
          f x₀ - symCore 0 (p6bSphParam (Real.pi / 2 - 2 * w 0) (Real.pi - 2 * w 1)))
          (-((fderiv ℝ (symCore 0) symHitPole.1).comp L_ψ)) 0 := by
        have hp0 : p6bSphParam (Real.pi / 2 - 2 * (0 : Euc 2) 0) (Real.pi - 2 * (0 : Euc 2) 1) = symHitPole.1 := by
          simpa using p6bSphParam_at_hitPole
        have hsc : HasFDerivAt (symCore 0) (fderiv ℝ (symCore 0) symHitPole.1)
            (p6bSphParam (Real.pi / 2 - 2 * (0 : Euc 2) 0) (Real.pi - 2 * (0 : Euc 2) 1)) := by
          rw [hp0]; exact ((contDiff_symCore 0).differentiable (by simp) symHitPole.1).hasFDerivAt
        have hc := hsc.comp 0 hP_hfd
        have hsub := (hasFDerivAt_const (f x₀) (0 : Euc 2)).sub hc
        rwa [zero_sub] at hsub
      rw [hcomp2] at hd_lhs
      have hEqL := hd_lhs.unique hd_rhs
      have hv_eq : ι₂ v = ![0, 0, -2 * v 0, -2 * v 1] := by ext i; fin_cases i <;> rfl
      rw [← hv_eq, hg_refl_hfd.fderiv]
      exact congrArg (fun L : Euc 2 →L[ℝ] Euc4 => L v) hEqL
    -- Surjectivity of `fderiv ℝ (fun z => Φ_euc (0, z)) z₀`, hence of `fderiv ℝ (fun z => Φ (0, z)) z₀`:
    have hsurj_euc : Function.Surjective (fderiv ℝ (fun z : R4 => Φ_euc (0, z)) z₀) := by
      intro w
      have hmem : w ∈ LinearMap.range (fderiv ℝ f x₀).toLinearMap ⊔
          LinearMap.range (fderiv ℝ g_refl 0).toLinearMap := by rw [htr_top]; trivial
      obtain ⟨w₁, ⟨u, hu⟩, w₂, ⟨v, hv⟩, hw⟩ := Submodule.mem_sup.mp hmem
      refine ⟨![u 0, u 1, 0, 0] - ![0, 0, -2 * v 0, -2 * v 1], ?_⟩
      rw [map_sub, hpart_x u, hpart_s v, sub_neg_eq_add]
      exact (congrArg₂ (· + ·) hu hv).trans hw
    have hsurj : Function.Surjective (fderiv ℝ (fun z : R4 => Φ (0, z)) z₀) := by
      have hdiff : DifferentiableAt ℝ (fun z : R4 => Φ_euc (0, z)) z₀ := by
        have := hΦ0_cd_at.differentiableAt (by simp)
        exact (r4ToEuc4.differentiableAt.comp z₀ this).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z => (r4ToEuc4_euc4ToR4 (Φ_euc (0, z))).symm)
      have hfc : fderiv ℝ (fun z : R4 => Φ (0, z)) z₀ =
          (euc4ToR4 : Euc4 →L[ℝ] R4).comp (fderiv ℝ (fun z : R4 => Φ_euc (0, z)) z₀) :=
        (euc4ToR4.hasFDerivAt.comp z₀ hdiff.hasFDerivAt).fderiv
      rw [hfc]
      exact euc4ToR4.surjective.comp hsurj_euc
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
  -- 6. Apply Inverse Function Theorem at `z₀` to get `V_loc = ball z₀ r_loc ⊆ Box_open ∩ zToX⁻¹' U`:
  let L₀ : R4 ≃L[ℝ] R4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (fun z : R4 => Φ (0, z)) z₀).toLinearMap hΦ0_bij).toContinuousLinearEquiv
  have hΦ0_strict : HasStrictFDerivAt (fun z : R4 => Φ (0, z)) (L₀ : R4 →L[ℝ] R4) z₀ := by
    have hEqL : (L₀ : R4 →L[ℝ] R4) = fderiv ℝ (fun z : R4 => Φ (0, z)) z₀ := by ext v; rfl
    rw [hEqL]; exact hΦ0_cd_at.hasStrictFDerivAt (by simp)
  let ph := hΦ0_strict.toOpenPartialHomeomorph (fun z : R4 => Φ (0, z))
  let BoxOpen : Set R4 := Set.univ.pi fun i => Set.Ioo (a i) (b i)
  have hBoxOpen_open : IsOpen BoxOpen := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hz₀_BoxOpen : z₀ ∈ BoxOpen := by
    intro i _; fin_cases i
    · have h1 := mem_ball_zero_iff.mp (hU_sub_open (subset_closure hx₀_U))
      have h0 : |x₀ 0| < 1 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x₀ 0) h1
      simpa [a, b, z₀] using abs_lt.mp h0
    · have h1 := mem_ball_zero_iff.mp (hU_sub_open (subset_closure hx₀_U))
      have h0 : |x₀ 1| < 1 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x₀ 1) h1
      simpa [a, b, z₀] using abs_lt.mp h0
    · change 0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · change 0 < Real.pi ∧ Real.pi < 2 * Real.pi
      exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hdet0_ne : (fderiv ℝ (fun z : R4 => Φ (0, z)) z₀).det ≠ 0 := by
    intro h0
    have hcomp : L₀.toLinearEquiv.toLinearMap.comp L₀.toLinearEquiv.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => L₀.apply_symm_apply v
    have h1 : LinearMap.det L₀.toLinearEquiv.toLinearMap *
        LinearMap.det L₀.toLinearEquiv.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
    have hL0 : LinearMap.det L₀.toLinearEquiv.toLinearMap = 0 := h0
    rw [hL0, zero_mul] at h1
    exact zero_ne_one h1
  have hdet_cont : ContinuousAt (fun z : R4 => (fderiv ℝ (fun w : R4 => Φ (0, w)) z).det) z₀ := by
    have h1 : ContinuousAt (fderiv ℝ (fun w : R4 => Φ (0, w))) z₀ :=
      hΦ0_cd_at.continuousAt_fderiv (by simp)
    have h2 : Continuous (fun L : R4 →L[ℝ] R4 => L.det) := by
      have : (fun L : R4 →L[ℝ] R4 => L.det) = fun L =>
          ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ j : Fin 4, L (Pi.single j 1) (σ j) := by
        funext L
        change LinearMap.det L.toLinearMap = _
        rw [← LinearMap.det_toMatrix' L.toLinearMap, Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [Units.smul_def, zsmul_eq_mul, LinearMap.toMatrix'_apply]; rfl
      rw [this]
      refine continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finsetProd _ fun j _ => ?_)
      have happ : Continuous (fun L : R4 →L[ℝ] R4 => L (Pi.single j (1 : ℝ))) :=
        (ContinuousLinearMap.apply ℝ R4 (Pi.single j (1 : ℝ) : R4)).continuous
      exact (continuous_apply (σ j)).comp happ
    exact h2.continuousAt.comp h1
  let GoodDom : Set R4 :=
    ph.source ∩ BoxOpen ∩ (zToX ⁻¹' U) ∩
      {z : R4 | if 0 < (fderiv ℝ (fun w : R4 => Φ (0, w)) z₀).det then
        0 < (fderiv ℝ (fun w : R4 => Φ (0, w)) z).det else
        (fderiv ℝ (fun w : R4 => Φ (0, w)) z).det < 0}
  have hGood_nhds : GoodDom ∈ 𝓝 z₀ := by
    have h1 : ph.source ∈ 𝓝 z₀ := ph.open_source.mem_nhds hΦ0_strict.mem_toOpenPartialHomeomorph_source
    have h2 : BoxOpen ∈ 𝓝 z₀ := hBoxOpen_open.mem_nhds hz₀_BoxOpen
    have h3 : zToX ⁻¹' U ∈ 𝓝 z₀ := (hU_open.preimage zToX.continuous).mem_nhds hz₀_U
    have h4 : {z : R4 | if 0 < (fderiv ℝ (fun w : R4 => Φ (0, w)) z₀).det then
        0 < (fderiv ℝ (fun w : R4 => Φ (0, w)) z).det else
        (fderiv ℝ (fun w : R4 => Φ (0, w)) z).det < 0} ∈ 𝓝 z₀ := by
      by_cases hpos : 0 < (fderiv ℝ (fun w : R4 => Φ (0, w)) z₀).det
      · simp only [hpos, ↓reduceIte]
        exact hdet_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos)
      · simp only [hpos, ↓reduceIte]
        have hneg : (fderiv ℝ (fun w : R4 => Φ (0, w)) z₀).det < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos) hdet0_ne
        exact hdet_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hneg)
    exact Filter.inter_mem (Filter.inter_mem (Filter.inter_mem h1 h2) h3) h4
  obtain ⟨r_loc, hr_loc_pos, hr_loc_sub⟩ := Metric.mem_nhds_iff.mp hGood_nhds
  let V_loc : Set R4 := Metric.ball z₀ r_loc
  have hV_sub_src : V_loc ⊆ ph.source := fun z hz => (hr_loc_sub hz).1.1.1
  have hV_sub_BoxOpen : V_loc ⊆ BoxOpen := fun z hz => (hr_loc_sub hz).1.1.2
  have hV_sub_U : V_loc ⊆ zToX ⁻¹' U := fun z hz => (hr_loc_sub hz).1.2
  have hV_img_open : IsOpen ((fun z : R4 => Φ (0, z)) '' V_loc) := by
    have heq : (fun z : R4 => Φ (0, z)) '' V_loc = ph '' V_loc := by
      ext y; rfl
    rw [heq]
    exact (ph.isOpen_image_iff_of_subset_source hV_sub_src).mpr Metric.isOpen_ball
  have h0_mem_img : (0 : R4) ∈ (fun z : R4 => Φ (0, z)) '' V_loc :=
    ⟨z₀, Metric.mem_ball_self hr_loc_pos, hΦ0_z₀⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hV_img_open 0 h0_mem_img
  -- 7. Lower bound `δ₀ > 0` on `‖Φ_euc (0, z)‖` for `z ∈ (closure U × [0, π] × [0, 2π]) \ V_loc`:
  let BoxCl : Set R4 := Set.univ.pi fun i => Set.Icc (a i) (b i)
  let K_out : Set R4 := (BoxCl ∩ (zToX ⁻¹' closure U)) \ V_loc
  have hKout_cpt : IsCompact K_out :=
    (((isCompact_univ_pi fun i => isCompact_Icc).inter_right
      (isClosed_closure.preimage zToX.continuous)).diff Metric.isOpen_ball)
  have hδ₀_ex : ∃ δ₀ > 0, ∀ z ∈ K_out, δ₀ ≤ ‖Φ_euc (0, z)‖ := by
    by_cases hne : K_out.Nonempty
    · have hcont : ContinuousOn (fun z : R4 => ‖Φ_euc (0, z)‖) K_out := by
        have hsub : K_out ⊆ zToX ⁻¹' W_open := fun z hz => hU_sub_W hz.1.2
        exact ((r4ToEuc4.continuous.comp_continuousOn
          (hΦ_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            fun z hz => ⟨trivial, hsub hz⟩)).congr fun z _ => r4ToEuc4_euc4ToR4 _).norm
      obtain ⟨zm, hzm, hmin⟩ := hKout_cpt.exists_isMinOn hne hcont
      refine ⟨‖Φ_euc (0, zm)‖, norm_pos_iff.mpr fun h0 => ?_, fun z hz => hmin hz⟩
      have hEq : f (zToX zm) = symCore 0 (p6bSphParam (zm 2) (zm 3)) := by
        simpa [Φ_euc, sub_eq_zero] using h0
      have hq : p6bSphParam (zm 2) (zm 3) ∈ SphereS2 := p6bSphParam_mem_sphere (zm 2) (zm 3)
      obtain ⟨hx_eq, hq_eq⟩ := hUniq (zToX zm) hzm.1.2 ⟨_, hq⟩ hEq
      have h23 := (p6bSphParam_eq_hitPole_iff (hzm.1.1 2 trivial) (hzm.1.1 3 trivial)).mp
        (congrArg Subtype.val hq_eq)
      have hzm_eq : zm = z₀ := by
        ext i; fin_cases i
        · exact congrArg (fun u : Euc 2 => u 0) hx_eq
        · exact congrArg (fun u : Euc 2 => u 1) hx_eq
        · exact h23.1
        · exact h23.2
      exact hzm.2 (hzm_eq.symm ▸ Metric.mem_ball_self hr_loc_pos)
    · exact ⟨1, zero_lt_one, fun z hz => False.elim (hne ⟨z, hz⟩)⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := hδ₀_ex
  -- 8. Smooth nonnegative bump `ρ : R4 → ℝ` supported inside `‖r4ToEuc4 y‖ < r_ρ`:
  let r_ρ : ℝ := min (1 / 16) (min (δ₁ / 2) (min (r₀ / 2) (δ₀ / 2)))
  have hr_ρ_pos : 0 < r_ρ :=
    lt_min (by norm_num) (lt_min (half_pos hδ₁_pos) (lt_min (half_pos hr₀_pos) (half_pos hδ₀_pos)))
  let B_euc : ContDiffBump (0 : Euc4) := ⟨r_ρ / 2, r_ρ, half_pos hr_ρ_pos, by linarith⟩
  let ρ : R4 → ℝ := fun y => B_euc (r4ToEuc4 y)
  have hρ_cd : ContDiff ℝ ∞ ρ := B_euc.contDiff.comp r4ToEuc4.contDiff
  have hρ_zero : ∀ y : R4, r_ρ ≤ ‖r4ToEuc4 y‖ → ρ y = 0 := fun y hy =>
    B_euc.zero_of_le_dist (by simpa [B_euc, dist_zero_right] using hy)
  -- 9. Piecewise-zero global smooth extensions `F_ext`, `V_ext` on `(-δ_t, 1 + δ_t) × R4`:
  let K_supp : Set (Euc 2) :=
    {x ∈ closure U | ∃ t ∈ Set.Icc (-δ_t) (1 + δ_t), ∃ q : SphereS2,
      ‖f x - ((1 - t) • symCore 0 q.1 + t • p₀)‖ ≤ 1 / 16}
  have hKsupp_closed : IsClosed K_supp := by
    let P_set : Set ((Euc 2) × (ℝ × SphereS2)) :=
      (closure U ×ˢ (Set.Icc (-δ_t) (1 + δ_t) ×ˢ Set.univ)) ∩
        {p | ‖f p.1 - ((1 - p.2.1) • symCore 0 p.2.2.1 + p.2.1 • p₀)‖ ≤ 1 / 16}
    have hS2_cpt : IsCompact (Set.univ : Set SphereS2) :=
      isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : Euc 3) 1)
    have hProd_cpt : IsCompact (closure U ×ˢ (Set.Icc (-δ_t) (1 + δ_t) ×ˢ (Set.univ : Set SphereS2))) :=
      hclU_cpt.prod (isCompact_Icc.prod hS2_cpt)
    have hcont : ContinuousOn (fun p : (Euc 2) × (ℝ × SphereS2) =>
        ‖f p.1 - ((1 - p.2.1) • symCore 0 p.2.2.1 + p.2.1 • p₀)‖)
        (closure U ×ˢ (Set.Icc (-δ_t) (1 + δ_t) ×ˢ Set.univ)) := by
      have h1 : ContinuousOn (fun p : (Euc 2) × (ℝ × SphereS2) => f p.1)
          (closure U ×ˢ (Set.Icc (-δ_t) (1 + δ_t) ×ˢ Set.univ)) :=
        (hf_cd.continuousOn.mono hU_sub_W).comp continuousOn_fst (fun _ h => h.1)
      have h2 : Continuous (fun p : (Euc 2) × (ℝ × SphereS2) =>
          (1 - p.2.1) • symCore 0 p.2.2.1 + p.2.1 • p₀) :=
        ((continuous_const.sub (continuous_fst.comp continuous_snd)).smul
          ((contDiff_symCore 0).continuous.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).add
          ((continuous_fst.comp continuous_snd).smul continuous_const)
      exact (h1.sub h2.continuousOn).norm
    have hP_cpt : IsCompact P_set :=
      hProd_cpt.of_isClosed_subset
        (hcont.preimage_isClosed_of_isClosed hProd_cpt.isClosed isClosed_Iic)
        Set.inter_subset_left
    have hEq_K : K_supp = Prod.fst '' P_set := by
      ext x; constructor
      · rintro ⟨hx, t, ht, q, hle⟩; exact ⟨(x, (t, q)), ⟨⟨hx, ht, trivial⟩, hle⟩, rfl⟩
      · rintro ⟨⟨x, t, q⟩, ⟨⟨hx, ht, _⟩, hle⟩, rfl⟩; exact ⟨hx, t, ht, q, hle⟩
    rw [hEq_K]
    exact (hP_cpt.image continuous_fst).isClosed
  have hKsupp_sub_U : K_supp ⊆ U := by
    rintro x ⟨hx_cl, t, ht, q, hle⟩
    by_contra hxU
    have hx_fr : x ∈ frontier U := ⟨hx_cl, by rwa [hU_open.interior_eq]⟩
    have hfx : ‖f x‖ = 2 := hf_fr x hx_fr
    have hHq := hH_norm_lt t ht q
    have htri := norm_sub_norm_le (f x) ((1 - t) • symCore 0 q.1 + t • p₀)
    linarith
  let F_ext : ℝ × R4 → ℝ := fun p =>
    if zToX p.2 ∈ U then ρ (Φ p) * p6bJacDet Φ p.1 p.2 else 0
  let V_ext : Fin 4 → ℝ × R4 → ℝ := fun i p =>
    if zToX p.2 ∈ U then p6bPiola Φ ρ i p.1 p.2 else 0
  have hZero_off_Ksupp : ∀ p : ℝ × R4, p.1 ∈ Set.Ioo (-δ_t) (1 + δ_t) → zToX p.2 ∉ K_supp →
      F_ext p = 0 ∧ ∀ i : Fin 4, V_ext i p = 0 := by
    intro p hp hxnot
    by_cases hxU : zToX p.2 ∈ U
    · have hgt : 1 / 16 < ‖Φ_euc p‖ := by
        by_contra hle; push Not at hle
        exact hxnot ⟨subset_closure hxU, p.1, ⟨hp.1.le, hp.2.le⟩,
          ⟨_, p6bSphParam_mem_sphere (p.2 2) (p.2 3)⟩, hle⟩
      have hρ0 : ρ (Φ p) = 0 := hρ_zero (Φ p) (by
        rw [r4ToEuc4_euc4ToR4]; exact (min_le_left _ _).trans hgt.le)
      refine ⟨by simp [F_ext, hxU, hρ0], fun i => by simp [V_ext, hxU, p6bPiola, hρ0]⟩
    · exact ⟨by simp [F_ext, hxU], fun i => by simp [V_ext, hxU]⟩
  -- Smoothness of `F_ext` and `V_ext` on `Ioo (-δ_t) (1 + δ_t) ×ˢ Set.univ`:
  have hF_ext_cd : ContDiffOn ℝ 1 F_ext (Set.Ioo (-δ_t) (1 + δ_t) ×ˢ Set.univ) := by
    intro p hp
    by_cases hxU : zToX p.2 ∈ U
    · have hU_nhds : (Set.Ioo (-δ_t) (1 + δ_t) ×ˢ (zToX ⁻¹' U)) ∈ 𝓝 p :=
        (isOpen_Ioo.prod (hU_open.preimage zToX.continuous)).mem_nhds ⟨hp.1, hxU⟩
      have hev : F_ext =ᶠ[𝓝 p] fun q => ρ (Φ q) * p6bJacDet Φ q.1 q.2 := by
        filter_upwards [hU_nhds] with q hq
        have hqU : zToX q.2 ∈ U := hq.2
        simp [F_ext, hqU]
      have hW_nhds : ((Set.univ : Set ℝ) ×ˢ (zToX ⁻¹' W_open)) ∈ 𝓝 p :=
        (isOpen_univ.prod (hW_open.preimage zToX.continuous)).mem_nhds
          ⟨trivial, hU_sub_W (subset_closure hxU)⟩
      have hΦ_at : ContDiffAt ℝ ∞ Φ p := hΦ_cd.contDiffAt hW_nhds
      have hρΦ : ContDiffAt ℝ 1 (fun q => ρ (Φ q)) p :=
        (hρ_cd.contDiffAt.comp p hΦ_at).of_le (by simp)
      have hDj_cd : ∀ j : Fin 4, ContDiffAt ℝ 1 (fun q : ℝ × R4 => p6bDj Φ j q.1 q.2) p := fun j => by
        have h1 : ContDiffAt ℝ 1 (fun q : ℝ × R4 => fderiv ℝ Φ q (0, Pi.single j 1)) p :=
          (ContinuousLinearMap.apply ℝ R4 ((0 : ℝ), Pi.single j (1 : ℝ))).contDiff.contDiffAt.comp p
            (hΦ_at.fderiv_right (by simp))
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hW_nhds] with q hq
        have hq_cd := hΦ_cd.contDiffAt ((isOpen_univ.prod (hW_open.preimage zToX.continuous)).mem_nhds hq)
        exact p6b_p6bDj_eq_fderiv (hq_cd.differentiableAt (by simp)) j
      have hDet_cd : ContDiffAt ℝ 1 (fun q : ℝ × R4 => p6bJacDet Φ q.1 q.2) p := by
        have heq : (fun q : ℝ × R4 => p6bJacDet Φ q.1 q.2) =
            fun q => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (p6bDj Φ 0 q.1 q.2 (σ 0) * p6bDj Φ 1 q.1 q.2 (σ 1) *
                p6bDj Φ 2 q.1 q.2 (σ 2) * p6bDj Φ 3 q.1 q.2 (σ 3)) := by
          funext q
          simp only [p6bJacDet, Matrix.det_apply, Units.smul_def, zsmul_eq_mul, p6bJacMat,
            Matrix.of_apply, Fin.prod_univ_four]
        rw [heq]
        have hf_cd : ∀ (σ : Equiv.Perm (Fin 4)) (j : Fin 4),
            ContDiffAt ℝ 1 (fun q : ℝ × R4 => p6bDj Φ j q.1 q.2 (σ j)) p := fun σ j =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (σ j)).contDiff.contDiffAt.comp p (hDj_cd j)
        exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
          (((hf_cd σ 0).mul (hf_cd σ 1)).mul (hf_cd σ 2) |>.mul (hf_cd σ 3))
      exact ((hρΦ.mul hDet_cd).congr_of_eventuallyEq hev).contDiffWithinAt
    · have hnotK : zToX p.2 ∉ K_supp := fun h => hxU (hKsupp_sub_U h)
      have hK_nhds : (Set.Ioo (-δ_t) (1 + δ_t) ×ˢ (zToX ⁻¹' K_suppᶜ)) ∈ 𝓝 p :=
        (isOpen_Ioo.prod (hKsupp_closed.isOpen_compl.preimage zToX.continuous)).mem_nhds ⟨hp.1, hnotK⟩
      have hev : F_ext =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        filter_upwards [hK_nhds] with q hq; exact (hZero_off_Ksupp q hq.1 hq.2).1
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hV_ext_cd : ∀ i : Fin 4, ContDiffOn ℝ 1 (V_ext i) (Set.Ioo (-δ_t) (1 + δ_t) ×ˢ Set.univ) := fun i p hp => by
    by_cases hxU : zToX p.2 ∈ U
    · have hU_nhds : (Set.Ioo (-δ_t) (1 + δ_t) ×ˢ (zToX ⁻¹' U)) ∈ 𝓝 p :=
        (isOpen_Ioo.prod (hU_open.preimage zToX.continuous)).mem_nhds ⟨hp.1, hxU⟩
      have hev : V_ext i =ᶠ[𝓝 p] fun q => p6bPiola Φ ρ i q.1 q.2 := by
        filter_upwards [hU_nhds] with q hq
        have hqU : zToX q.2 ∈ U := hq.2
        simp [V_ext, hqU]
      have hW_nhds : ((Set.univ : Set ℝ) ×ˢ (zToX ⁻¹' W_open)) ∈ 𝓝 p :=
        (isOpen_univ.prod (hW_open.preimage zToX.continuous)).mem_nhds
          ⟨trivial, hU_sub_W (subset_closure hxU)⟩
      have hΦ_at : ContDiffAt ℝ ∞ Φ p := hΦ_cd.contDiffAt hW_nhds
      have hρΦ : ContDiffAt ℝ 1 (fun q => ρ (Φ q)) p :=
        (hρ_cd.contDiffAt.comp p hΦ_at).of_le (by simp)
      have hDj_cd : ∀ j : Fin 4, ContDiffAt ℝ 1 (fun q : ℝ × R4 => p6bDj Φ j q.1 q.2) p := fun j => by
        have h1 : ContDiffAt ℝ 1 (fun q : ℝ × R4 => fderiv ℝ Φ q (0, Pi.single j 1)) p :=
          (ContinuousLinearMap.apply ℝ R4 ((0 : ℝ), Pi.single j (1 : ℝ))).contDiff.contDiffAt.comp p
            (hΦ_at.fderiv_right (by simp))
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hW_nhds] with q hq
        have hq_cd := hΦ_cd.contDiffAt ((isOpen_univ.prod (hW_open.preimage zToX.continuous)).mem_nhds hq)
        exact p6b_p6bDj_eq_fderiv (hq_cd.differentiableAt (by simp)) j
      have hDt_cd : ContDiffAt ℝ 1 (fun q : ℝ × R4 => p6bDt Φ q.1 q.2) p := by
        have h1 : ContDiffAt ℝ 1 (fun q : ℝ × R4 => fderiv ℝ Φ q (1, 0)) p :=
          (ContinuousLinearMap.apply ℝ R4 ((1 : ℝ), (0 : R4))).contDiff.contDiffAt.comp p
            (hΦ_at.fderiv_right (by simp))
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hW_nhds] with q hq
        have hq_cd := hΦ_cd.contDiffAt ((isOpen_univ.prod (hW_open.preimage zToX.continuous)).mem_nhds hq)
        exact p6b_p6bDt_eq_fderiv (hq_cd.differentiableAt (by simp))
      have hDet_cd : ContDiffAt ℝ 1
          (fun q : ℝ × R4 => ((p6bJacMat Φ q.1 q.2).updateCol i (p6bDt Φ q.1 q.2)).det) p := by
        have heq : (fun q : ℝ × R4 => ((p6bJacMat Φ q.1 q.2).updateCol i (p6bDt Φ q.1 q.2)).det) =
            fun q => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ((if (0 : Fin 4) = i then p6bDt Φ q.1 q.2 (σ 0) else p6bDj Φ 0 q.1 q.2 (σ 0)) *
               (if (1 : Fin 4) = i then p6bDt Φ q.1 q.2 (σ 1) else p6bDj Φ 1 q.1 q.2 (σ 1)) *
               (if (2 : Fin 4) = i then p6bDt Φ q.1 q.2 (σ 2) else p6bDj Φ 2 q.1 q.2 (σ 2)) *
               (if (3 : Fin 4) = i then p6bDt Φ q.1 q.2 (σ 3) else p6bDj Φ 3 q.1 q.2 (σ 3))) := by
          funext q
          simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
          refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
          rw [Fin.prod_univ_four]
          have hcol : ∀ j : Fin 4, ((p6bJacMat Φ q.1 q.2).updateCol i (p6bDt Φ q.1 q.2)) (σ j) j =
              if j = i then p6bDt Φ q.1 q.2 (σ j) else p6bDj Φ j q.1 q.2 (σ j) := fun j => by
            by_cases hji : j = i
            · subst hji; simp [Matrix.updateCol_self]
            · simp [p6bJacMat, hji]
          rw [hcol 0, hcol 1, hcol 2, hcol 3]
        rw [heq]
        have hf_cd : ∀ (σ : Equiv.Perm (Fin 4)) (j : Fin 4),
            ContDiffAt ℝ 1 (fun q : ℝ × R4 =>
              if j = i then p6bDt Φ q.1 q.2 (σ j) else p6bDj Φ j q.1 q.2 (σ j)) p := fun σ j => by
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte]
            exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (σ j)).contDiff.contDiffAt.comp p hDt_cd
          · simp only [hji, ↓reduceIte]
            exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (σ j)).contDiff.contDiffAt.comp p (hDj_cd j)
        exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
          ((((hf_cd σ 0).mul (hf_cd σ 1)).mul (hf_cd σ 2)).mul (hf_cd σ 3))
      exact ((hρΦ.mul hDet_cd).congr_of_eventuallyEq hev).contDiffWithinAt
    · have hnotK : zToX p.2 ∉ K_supp := fun h => hxU (hKsupp_sub_U h)
      have hK_nhds : (Set.Ioo (-δ_t) (1 + δ_t) ×ˢ (zToX ⁻¹' K_suppᶜ)) ∈ 𝓝 p :=
        (isOpen_Ioo.prod (hKsupp_closed.isOpen_compl.preimage zToX.continuous)).mem_nhds ⟨hp.1, hnotK⟩
      have hev : V_ext i =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        filter_upwards [hK_nhds] with q hq; exact (hZero_off_Ksupp q hq.1 hq.2).2 i
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  -- Divergence identity `∂_t F_ext = ∑ i, ∂_i V_ext_i` everywhere on `Ioo (-δ_t) (1 + δ_t) × R4`:
  have hdiv : ∀ t ∈ Set.Ioo (-δ_t) (1 + δ_t), ∀ z : R4,
      HasDerivAt (fun s => F_ext (s, z))
        (∑ i : Fin 4, deriv (fun s => V_ext i (t, Function.update z i s)) (z i)) t := by
    intro t ht z
    by_cases hxU : zToX z ∈ U
    · have hΦ_at : ContDiffAt ℝ 2 Φ (t, z) :=
        (hΦ_cd.contDiffAt ((isOpen_univ.prod (hW_open.preimage zToX.continuous)).mem_nhds
          ⟨trivial, hU_sub_W (subset_closure hxU)⟩)).of_le (by simp)
      have hρ_at : ContDiffAt ℝ 1 ρ (Φ (t, z)) := hρ_cd.contDiffAt.of_le (by simp)
      have hpi := p6b_piola_identity hΦ_at hρ_at
      have hF_ev : (fun s => F_ext (s, z)) = fun s => ρ (Φ (s, z)) * p6bJacDet Φ s z := by
        funext s; simp [F_ext, hxU]
      have hV_ev : ∀ i : Fin 4,
          (fun s => V_ext i (t, Function.update z i s)) =ᶠ[𝓝 (z i)]
            fun s => p6bPiola Φ ρ i t (Function.update z i s) := fun i => by
        have hcont : ContinuousAt (fun s : ℝ => zToX (Function.update z i s)) (z i) :=
          zToX.continuous.continuousAt.comp (continuousAt_pi.mpr fun k => by
            by_cases hki : k = i
            · subst hki
              simp_rw [Function.update_self]
              exact continuousAt_id
            · simpa only [Function.update_of_ne hki] using (continuousAt_const : ContinuousAt (fun _ : ℝ => z k) (z i)))
        filter_upwards [hcont.preimage_mem_nhds
          (hU_open.mem_nhds (by simpa [Function.update_eq_self] using hxU))] with s hs
        have hsU : zToX (Function.update z i s) ∈ U := hs
        simp [V_ext, hsU]
      rw [hF_ev]
      convert hpi using 1
      exact Finset.sum_congr rfl fun i _ => (hV_ev i).deriv_eq
    · have hnotK : zToX z ∉ K_supp := fun h => hxU (hKsupp_sub_U h)
      have hF_ev : (fun s => F_ext (s, z)) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact (hZero_off_Ksupp (s, z) hs hnotK).1
      have hV_zero : ∀ i : Fin 4, deriv (fun s => V_ext i (t, Function.update z i s)) (z i) = 0 := fun i => by
        have hcont : ContinuousAt (fun s : ℝ => zToX (Function.update z i s)) (z i) :=
          zToX.continuous.continuousAt.comp (continuousAt_pi.mpr fun k => by
            by_cases hki : k = i
            · subst hki
              simp_rw [Function.update_self]
              exact continuousAt_id
            · simpa only [Function.update_of_ne hki] using (continuousAt_const : ContinuousAt (fun _ : ℝ => z k) (z i)))
        have hev : (fun s => V_ext i (t, Function.update z i s)) =ᶠ[𝓝 (z i)] fun _ => (0 : ℝ) := by
          filter_upwards [hcont.preimage_mem_nhds
            (hKsupp_closed.isOpen_compl.mem_nhds (by simpa [Function.update_eq_self] using hnotK))] with s hs
          exact (hZero_off_Ksupp (t, Function.update z i s) ht hs).2 i
        rw [hev.deriv_eq, deriv_const]
      simp_rw [hV_zero, Finset.sum_const_zero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hF_ev
  -- Boundary cancellation of `V_ext i` on all 4 pairs of faces:
  have hbdy : ∀ t ∈ Set.Ioo (-δ_t) (1 + δ_t), ∀ (i : Fin 4) (z : R4),
      V_ext i (t, Function.update z i (b i)) = V_ext i (t, Function.update z i (a i)) := by
    intro t ht i z
    fin_cases i
    · have hnot : ∀ c : ℝ, |c| = 1 → zToX (Function.update z (0 : Fin 4) c) ∉ U := fun c hc hx => by
        have h1 := mem_ball_zero_iff.mp (hU_sub_open (subset_closure hx))
        have h0 : |zToX (Function.update z (0 : Fin 4) c) 0| ≤ ‖zToX (Function.update z (0 : Fin 4) c)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (zToX (Function.update z (0 : Fin 4) c)) 0
        have heq : zToX (Function.update z (0 : Fin 4) c) 0 = c := by simp [zToX]
        rw [heq, hc] at h0; linarith
      simp [V_ext, hnot 1 (by norm_num), hnot (-1) (by norm_num), a, b]
    · have hnot : ∀ c : ℝ, |c| = 1 → zToX (Function.update z (1 : Fin 4) c) ∉ U := fun c hc hx => by
        have h1 := mem_ball_zero_iff.mp (hU_sub_open (subset_closure hx))
        have h0 : |zToX (Function.update z (1 : Fin 4) c) 1| ≤ ‖zToX (Function.update z (1 : Fin 4) c)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (zToX (Function.update z (1 : Fin 4) c)) 1
        have heq : zToX (Function.update z (1 : Fin 4) c) 1 = c := by simp [zToX]
        rw [heq, hc] at h0; linarith
      simp [V_ext, hnot 1 (by norm_num), hnot (-1) (by norm_num), a, b]
    · -- `i = 2` (`φ = 0, π`): `sin φ = 0` forces column 3 (`∂_θ Φ`) to vanish!
      have hpole : ∀ φ : ℝ, Real.sin φ = 0 → V_ext 2 (t, Function.update z 2 φ) = 0 := fun φ hsin => by
        by_cases hxU : zToX (Function.update z 2 φ) ∈ U
        · simp only [V_ext, hxU, ↓reduceIte, p6bPiola]
          suffices hcol3 : p6bDj Φ 3 t (Function.update z 2 φ) = 0 by
            have hdet0 : ((p6bJacMat Φ t (Function.update z 2 φ)).updateCol 2
                (p6bDt Φ t (Function.update z 2 φ))).det = 0 := by
              refine Matrix.det_eq_zero_of_column_eq_zero (3 : Fin 4) fun k => ?_
              simp [p6bJacMat, hcol3]
            rw [hdet0, mul_zero]
          have hconst : ∀ s : ℝ, Φ (t, Function.update (Function.update z 2 φ) 3 s) =
              Φ (t, Function.update z 2 φ) := fun s => by
            dsimp only [Φ, Φ_euc]
            congr 1; congr 1
            · congr 1; ext k; fin_cases k <;> simp [zToX]
            · congr 1; congr 1; congr 1
              ext k; fin_cases k <;> simp [p6bSphParam, hsin]
          have hdiff : DifferentiableAt ℝ (fun w : R4 => Φ (t, w)) (Function.update z 2 φ) := by
            have hp_mem : (t, Function.update z 2 φ) ∈ (Set.univ : Set ℝ) ×ˢ (zToX ⁻¹' W_open) :=
              ⟨trivial, hU_sub_W (subset_closure hxU)⟩
            have hΦ_at := hΦ_cd.contDiffAt ((isOpen_univ.prod (hW_open.preimage zToX.continuous)).mem_nhds hp_mem)
            exact (hΦ_at.differentiableAt (by simp)).comp _
              ((differentiableAt_const t).prodMk differentiableAt_id)
          have hd1 := p6b_hasDerivAt_update hdiff 3
          have hd2 : HasDerivAt (fun s : ℝ => Φ (t, Function.update (Function.update z 2 φ) 3 s))
              0 ((Function.update z 2 φ) 3) := by
            simpa only [hconst] using hasDerivAt_const ((Function.update z 2 φ) 3) (Φ (t, Function.update z 2 φ))
          exact hd1.unique hd2
        · simp [V_ext, hxU]
      change V_ext 2 (t, Function.update z 2 Real.pi) = V_ext 2 (t, Function.update z 2 0)
      rw [hpole Real.pi Real.sin_pi, hpole 0 Real.sin_zero]
    · -- `i = 3` (`θ = 2π` vs `θ = 0`): exact `2π`-periodicity of `Φ` in coordinate 3!
      let shift : R4 → R4 := fun w => w + Pi.single (3 : Fin 4) (2 * Real.pi)
      have hper : ∀ p : ℝ × R4, Φ (p.1, shift p.2) = Φ p := fun p => by
        dsimp only [Φ, Φ_euc, shift]
        congr 1; congr 1
        · congr 1; ext k; fin_cases k <;> exact add_zero _
        · congr 1; congr 1; congr 1
          ext k; fin_cases k <;> simp [p6bSphParam, Real.sin_add_two_pi, Real.cos_add_two_pi]
      have hupd_eq : Function.update z (3 : Fin 4) (2 * Real.pi) = shift (Function.update z (3 : Fin 4) 0) := by
        ext k; by_cases hk : k = 3
        · subst hk; simp [shift]
        · simp [shift, Function.update_of_ne hk, Pi.single_eq_of_ne hk]
      have hshift_x : zToX (Function.update z (3 : Fin 4) (2 * Real.pi)) =
          zToX (Function.update z (3 : Fin 4) 0) := by ext k; fin_cases k <;> rfl
      change V_ext 3 (t, Function.update z 3 (2 * Real.pi)) = V_ext 3 (t, Function.update z 3 0)
      by_cases hxU : zToX (Function.update z (3 : Fin 4) 0) ∈ U
      · have hxU' : zToX (Function.update z (3 : Fin 4) (2 * Real.pi)) ∈ U := hshift_x ▸ hxU
        have hxU'' : zToX (shift (Function.update z 3 0)) ∈ U := hupd_eq ▸ hxU'
        simp only [V_ext, hxU, hupd_eq, hxU'', ↓reduceIte, p6bPiola]
        rw [hper (t, Function.update z 3 0)]
        have hDt_eq : p6bDt Φ t (shift (Function.update z 3 0)) = p6bDt Φ t (Function.update z 3 0) := by
          dsimp only [p6bDt]
          have hfn : (fun s : ℝ => Φ (s, shift (Function.update z 3 0))) =
              fun s => Φ (s, Function.update z 3 0) :=
            funext fun s => hper (s, Function.update z 3 0)
          rw [hfn]
        have hDj_eq : ∀ j : Fin 4,
            p6bDj Φ j t (shift (Function.update z 3 0)) = p6bDj Φ j t (Function.update z 3 0) := fun j => by
          dsimp only [p6bDj]
          have h1 : (fun w : R4 => Φ (t, w)) = (fun w : R4 => Φ (t, w)) ∘ (fun w : R4 => w + Pi.single 3 (2 * Real.pi)) := by
            funext w; exact (hper (t, w)).symm
          have hdiff : DifferentiableAt ℝ (fun w : R4 => Φ (t, w)) (shift (Function.update z 3 0)) := by
            have hp_mem : (t, shift (Function.update z 3 0)) ∈ (Set.univ : Set ℝ) ×ˢ (zToX ⁻¹' W_open) :=
              ⟨trivial, hU_sub_W (subset_closure (hupd_eq ▸ hxU'))⟩
            have hΦ_at := hΦ_cd.contDiffAt ((isOpen_univ.prod (hW_open.preimage zToX.continuous)).mem_nhds hp_mem)
            exact (hΦ_at.differentiableAt (by simp)).comp _
              ((differentiableAt_const t).prodMk differentiableAt_id)
          have hadd : HasFDerivAt (fun w : R4 => w + Pi.single (3 : Fin 4) (2 * Real.pi))
              (ContinuousLinearMap.id ℝ R4) (Function.update z 3 0) :=
            (hasFDerivAt_id _).add_const _
          have hfc := (hdiff.hasFDerivAt.comp (Function.update z 3 0) hadd).fderiv
          conv_rhs => rw [h1]
          rw [hfc]; rfl
        have hMat_eq : p6bJacMat Φ t (shift (Function.update z 3 0)) = p6bJacMat Φ t (Function.update z 3 0) := by
          ext k j; simp [p6bJacMat, hDj_eq j]
        rw [hDt_eq, hMat_eq]
      · have hxU' : zToX (Function.update z (3 : Fin 4) (2 * Real.pi)) ∉ U := hshift_x ▸ hxU
        simp [V_ext, hxU, hxU']
  -- 10. Apply box homotopy invariance: `I 0 = I 1`!
  let Box : Set R4 := Set.univ.pi fun i => Set.Ioc (a i) (b i)
  have hI0_eq_I1 : (∫ z in Box, F_ext (0, z)) = ∫ z in Box, F_ext (1, z) :=
    p6b_box_integral_eq_of_div hab hδ_t hF_ext_cd hV_ext_cd hdiv hbdy
  -- 11. Evaluate `I 1 = 0`:
  have hI1_zero : (∫ z in Box, F_ext (1, z)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z _ => ?_
    by_cases hxU : zToX z ∈ U
    · have hge : r_ρ ≤ ‖r4ToEuc4 (Φ (1, z))‖ := by
        rw [r4ToEuc4_euc4ToR4]
        have h1 : Φ_euc (1, z) = f (zToX z) - p₀ := by simp [Φ_euc]
        rw [h1]
        have h2 := hδ₁_le (zToX z) (subset_closure hxU)
        have h3 : r_ρ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      simp [F_ext, hxU, hρ_zero _ hge]
    · simp [F_ext, hxU]
  -- 12. Evaluate `|I 0| > 0` via change of variables on `V_loc ⊆ Box`!
  have hV_sub_Box : V_loc ⊆ Box := fun z hz i _ => Set.Ioo_subset_Ioc_self (hV_sub_BoxOpen hz i trivial)
  have hF0_zero_out : ∀ z ∈ Box \ V_loc, F_ext (0, z) = 0 := by
    rintro z ⟨hzB, hzV⟩
    by_cases hxU : zToX z ∈ U
    · have hzK : z ∈ K_out :=
        ⟨⟨fun i _ => Set.Ioc_subset_Icc_self (hzB i trivial), subset_closure hxU⟩, hzV⟩
      have hge : r_ρ ≤ ‖r4ToEuc4 (Φ (0, z))‖ := by
        rw [r4ToEuc4_euc4ToR4]
        have h1 := hδ₀_le z hzK
        have h2 : r_ρ ≤ δ₀ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith
      simp [F_ext, hxU, hρ_zero _ hge]
    · simp [F_ext, hxU]
  have hI0_eq_V : (∫ z in Box, F_ext (0, z)) =
      ∫ z in V_loc, ρ (Φ (0, z)) * (fderiv ℝ (fun w : R4 => Φ (0, w)) z).det := by
    have hBox_meas : MeasurableSet Box := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    have hdiff_eq : (∫ z in Box, F_ext (0, z)) = ∫ z in V_loc, F_ext (0, z) :=
      MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
        (f := fun z : R4 => F_ext (0, z))
        hBox_meas.nullMeasurableSet hV_sub_Box
        (Filter.Eventually.of_forall fun z hz => hF0_zero_out z hz)
    rw [hdiff_eq]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
    have hzU : zToX z ∈ U := hV_sub_U hz
    simp only [F_ext, hzU, ↓reduceIte, p6bJacDet_eq_fderiv_det]
  have hI0_zero : (∫ z in V_loc, ρ (Φ (0, z)) * (fderiv ℝ (fun w : R4 => Φ (0, w)) z).det) = 0 := by
    rw [← hI0_eq_V, hI0_eq_I1, hI1_zero]
  have hAbs_zero : (∫ z in V_loc, |(fderiv ℝ (fun w : R4 => Φ (0, w)) z).det| • ρ (Φ (0, z))) = 0 := by
    by_cases hpos : 0 < (fderiv ℝ (fun w : R4 => Φ (0, w)) z₀).det
    · have hcongr : (∫ z in V_loc, |(fderiv ℝ (fun w : R4 => Φ (0, w)) z).det| • ρ (Φ (0, z))) =
          ∫ z in V_loc, ρ (Φ (0, z)) * (fderiv ℝ (fun w : R4 => Φ (0, w)) z).det := by
        refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
        have hzp : 0 < (fderiv ℝ (fun w : R4 => Φ (0, w)) z).det := by
          have h := (hr_loc_sub hz).2; simp only [hpos, ↓reduceIte] at h; exact h
        rw [smul_eq_mul, abs_of_pos hzp, mul_comm]
      rw [hcongr, hI0_zero]
    · have hcongr : (∫ z in V_loc, |(fderiv ℝ (fun w : R4 => Φ (0, w)) z).det| • ρ (Φ (0, z))) =
          -(∫ z in V_loc, ρ (Φ (0, z)) * (fderiv ℝ (fun w : R4 => Φ (0, w)) z).det) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
        have hzn : (fderiv ℝ (fun w : R4 => Φ (0, w)) z).det < 0 := by
          have h := (hr_loc_sub hz).2; simp only [hpos, ↓reduceIte] at h; exact h
        rw [smul_eq_mul, abs_of_neg hzn]; ring
      rw [hcongr, hI0_zero, neg_zero]
  have hImg_zero : (∫ y in (fun z : R4 => Φ (0, z)) '' V_loc, ρ y) = 0 := by
    have hfd : ∀ z ∈ V_loc, HasFDerivWithinAt (fun w : R4 => Φ (0, w))
        (fderiv ℝ (fun w : R4 => Φ (0, w)) z) V_loc z := fun z hz => by
      have hΦ_at : ContDiffAt ℝ ∞ (fun w : R4 => Φ (0, w)) z :=
        (hΦ_cd.contDiffAt ((isOpen_univ.prod (hW_open.preimage zToX.continuous)).mem_nhds
          ⟨trivial, hU_sub_W (subset_closure (hV_sub_U hz))⟩)).comp z
          (contDiffAt_const.prodMk contDiffAt_id)
      exact (hΦ_at.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hinj : Set.InjOn (fun z : R4 => Φ (0, z)) V_loc := fun z₁ hz₁ z₂ hz₂ hEq =>
      ph.injOn (hV_sub_src hz₁) (hV_sub_src hz₂) hEq
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      Metric.isOpen_ball.measurableSet hfd hinj ρ, hAbs_zero]
  -- 13. Contradict `hImg_zero` using the positive integral of `ρ = 1` on `SmallCube ⊆ ball 0 r₀ ⊆ Φ(0, ·) '' V_loc`:
  let SmallCube : Set R4 := Set.univ.pi fun _ : Fin 4 => Set.Ioo (-(r_ρ / 4)) (r_ρ / 4)
  have hSC_sub_img : SmallCube ⊆ (fun z : R4 => Φ (0, z)) '' V_loc := fun y hy => by
    apply hr₀_sub
    rw [mem_ball_zero_iff]
    have hle : ‖y‖ ≤ r_ρ / 4 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; have hi := hy i trivial; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hi.1, hi.2]
    have hrρ_le : r_ρ ≤ r₀ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hρ_one_SC : ∀ y ∈ SmallCube, ρ y = 1 := fun y hy => by
    apply B_euc.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖y‖ ≤ r_ρ / 4 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; have hi := hy i trivial; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hi.1, hi.2]
    change ‖r4ToEuc4 y‖ ≤ r_ρ / 2
    linarith [r4ToEuc4_norm_le y]
  have hρ_int : Integrable ρ volume := by
    refine hρ_cd.continuous.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (r4ToEuc4.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (0 : Euc4) r_ρ)) ?_
    intro y hy
    by_contra hnot
    apply hy
    have hgt : r_ρ < ‖r4ToEuc4 y‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hnot
    exact hρ_zero y hgt.le
  have hSC_le : (∫ y in SmallCube, ρ y) ≤ ∫ y in (fun z : R4 => Φ (0, z)) '' V_loc, ρ y :=
    setIntegral_mono_set hρ_int.integrableOn
      (Filter.Eventually.of_forall fun y => B_euc.nonneg)
      (Filter.Eventually.of_forall hSC_sub_img)
  have hSC_val : (∫ y in SmallCube, ρ y) = (r_ρ / 2) ^ 4 := by
    have hmeas : MeasurableSet SmallCube := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    rw [setIntegral_congr_fun hmeas hρ_one_SC, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_pi_Ioo]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    have hdiff : r_ρ / 4 - -(r_ρ / 4) = r_ρ / 2 := by ring
    rw [hdiff, ENNReal.toReal_ofReal (by positivity)]
  have hpos_val : 0 < (r_ρ / 2) ^ 4 := by positivity
  linarith

end AnalyticDegree4D

/-! ## Section 3: Formal Refutation of `Part2A.SwarmW13M1PreSymFamily` & `SwarmW13M1PreHyp` -/

section M1SeamObstruction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Seam Impossibility Theorem (`swarmW09C_isEmpty_m1PreSymFamily_of_nonempty`)**:
For EVERY `SwarmV5PreparedBase_R2 η_fill P A` whose Stage 3 double-point index set `κ` is nonempty,
`Part2A`'s `SwarmW13M1PreSymFamily base` is **formally empty** (`IsEmpty`)!

*Reason*: `env_avoid_whitney_band k k` keeps `(C_par k).scaledEmbed '' closedBall 0 2` disjoint from
the outer band `{bandStart k ≤ ‖p.1‖}` of `W_k`, while `x_sym_hit k`, `x_sym_transverse k`, and
`x_sym_unique_chart k k` force a unique transverse intersection of `W_k` with `C_par k ∘ symCore 0`
inside `C_par k '' ball 0 2`, contradicting `swarmW09C_no_unique_transverse_hit_of_ball2_avoid_bdy`. -/
theorem swarmW09C_isEmpty_m1PreSymFamily_of_nonempty
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (hne : Nonempty base.B.S3.S.κ) :
    IsEmpty (SwarmW13M1PreSymFamily base) := by
  refine ⟨fun pre => ?_⟩
  obtain ⟨k⟩ := hne
  let W := base.B.S3.S.whitney k
  let C := pre.C_par k
  have hR : 4 * C.scale < C.radius := pre.hR_par k
  let oc := OpenChart4D_A4.ofSmoothChart4D C hR
  let invC : M → Euc4 := fun m => C.scale⁻¹ • (C.e m - C.center)
  have hB4_sub : Metric.ball (0 : Euc4) 4 ⊆ Metric.ball (0 : Euc4) (C.radius / C.scale) :=
    Metric.ball_subset_ball ((lt_div_iff₀ C.scale_pos).mpr hR).le
  have hinv_left : ∀ z ∈ Metric.ball (0 : Euc4) 4, invC (C.scaledEmbed z) = z := fun z hz => by
    have haff : C.scaledAffine z ∈ C.e.target :=
      C.closedBall_subset_target (Metric.ball_subset_closedBall
        (C.scaledAffine_mem_ball_of_mem_ball (hB4_sub hz)))
    dsimp only [invC, SmoothChart4D.scaledEmbed]
    rw [C.e.right_inv haff]
    dsimp only [SmoothChart4D.scaledAffine]
    rw [add_sub_cancel_left, inv_smul_smul₀ C.scale_pos.ne']
  have hB4_src : ∀ z ∈ Metric.ball (0 : Euc4) 4, C.scaledEmbed z ∈ C.e.source := fun z hz =>
    C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall
      (C.scaledAffine_mem_ball_of_mem_ball (hB4_sub hz))))
  -- Open images `V₂ = C '' ball 0 2`, `V₄ = C '' ball 0 4`, and compact `K₂ = C '' closedBall 0 2`:
  let V₂ : Set M := C.scaledEmbed '' Metric.ball (0 : Euc4) 2
  let V₄ : Set M := C.scaledEmbed '' Metric.ball (0 : Euc4) 4
  let K₂ : Set M := C.scaledEmbed '' Metric.closedBall (0 : Euc4) 2
  have hV_open : ∀ ρ : ℝ, ρ ≤ 4 → IsOpen (C.scaledEmbed '' Metric.ball (0 : Euc4) ρ) := fun ρ hρ => by
    have heq : C.scaledEmbed '' Metric.ball (0 : Euc4) ρ = C.e.source ∩ invC ⁻¹' Metric.ball (0 : Euc4) ρ := by
      ext m; constructor
      · rintro ⟨z, hz, rfl⟩
        have hz4 : z ∈ Metric.ball (0 : Euc4) 4 := Metric.ball_subset_ball hρ hz
        exact ⟨hB4_src z hz4, by simpa [hinv_left z hz4] using hz⟩
      · rintro ⟨hms, hmb⟩
        have hz4 : invC m ∈ Metric.ball (0 : Euc4) 4 := Metric.ball_subset_ball hρ hmb
        refine ⟨invC m, hmb, ?_⟩
        change C.e.symm (C.center + C.scale • (C.scale⁻¹ • (C.e m - C.center))) = m
        rw [smul_inv_smul₀ C.scale_pos.ne', add_sub_cancel, C.e.left_inv hms]
    rw [heq]
    have hinv_cont : ContinuousOn invC C.e.source :=
      (C.e.continuousOn.sub continuousOn_const).const_smul C.scale⁻¹
    exact hinv_cont.isOpen_inter_preimage C.e.open_source Metric.isOpen_ball
  have hV₂_open : IsOpen V₂ := hV_open 2 (by norm_num)
  have hV₄_open : IsOpen V₄ := hV_open 4 le_rfl
  have hK₂_closed : IsClosed K₂ :=
    ((isCompact_closedBall (0 : Euc4) 2).image_of_continuousOn
      (oc.smooth_on.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num : (2 : ℝ) < 4)))).isClosed
  have hK₂_sub_V₄ : K₂ ⊆ V₄ := Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (2 : ℝ) < 4))
  -- Define `U, W_open ⊆ OpenD2` and `f = invC ∘ discCoreMap4D W`:
  let U : Set (Euc 2) := OpenD2 ∩ (discCoreMap4D W) ⁻¹' V₂
  let W_open : Set (Euc 2) := OpenD2 ∩ (discCoreMap4D W) ⁻¹' V₄
  have hW_sm := swarmW03_contMDiff_discCoreMap4D W
  have hU_open : IsOpen U := Metric.isOpen_ball.inter (hV₂_open.preimage hW_sm.continuous)
  have hW_open : IsOpen W_open := Metric.isOpen_ball.inter (hV₄_open.preimage hW_sm.continuous)
  -- `closure U ⊆ ClosedD2 ∩ (discCoreMap4D W)⁻¹' K₂ ⊆ ball 0 (bandStart k) ⊂ OpenD2`:
  have hclU_sub_K₂ : closure U ⊆ ClosedD2 ∩ (discCoreMap4D W) ⁻¹' K₂ := by
    refine closure_minimal ?_ (Metric.isClosed_closedBall.inter (hK₂_closed.preimage hW_sm.continuous))
    rintro x ⟨hxO, hxV₂⟩
    exact ⟨Metric.ball_subset_closedBall hxO, Set.image_mono Metric.ball_subset_closedBall hxV₂⟩
  have hclU_lt_band : ∀ x ∈ closure U, ‖x‖ < base.B.S3.bandStart k := by
    intro x hx
    obtain ⟨hxD, hxK₂⟩ := hclU_sub_K₂ hx
    by_contra hge; push Not at hge
    let p0 : StandardHandle := (⟨x, hxD⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hmem_band : discCoreMap4D W x ∈
        W.framing '' {p : StandardHandle | base.B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖} :=
      ⟨p0, hge, (discCoreMap4D_eq_core W ⟨x, hxD⟩).symm⟩
    exact Set.disjoint_left.mp (pre.env_avoid_whitney_band k k) (Or.inr hxK₂) hmem_band
  have hU_sub_open : closure U ⊆ OpenD2 := fun x hx =>
    mem_ball_zero_iff.mpr ((hclU_lt_band x hx).trans ((base.B.S3.bandStart_lt_half k).trans (by norm_num)))
  have hU_sub_W : closure U ⊆ W_open := fun x hx =>
    ⟨hU_sub_open hx, hK₂_sub_V₄ (hclU_sub_K₂ hx).2⟩
  let f : Euc 2 → Euc4 := fun x => invC (discCoreMap4D W x)
  have hf_cd : ContDiffOn ℝ ∞ f W_open := by
    intro x hx
    have hm : discCoreMap4D W x ∈ C.e.source := by
      obtain ⟨z, hz, hzeq⟩ := hx.2; rw [← hzeq]; exact hB4_src z hz
    have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (discCoreMap4D W x) :=
      (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_source.mem_nhds hm)
    have hcomp : ContDiffAt ℝ ∞ (C.e ∘ discCoreMap4D W) x :=
      contMDiffAt_iff_contDiffAt.mp (he_at.comp x (hW_sm x))
    have haff : ContDiff ℝ ∞ (fun w : Euc4 => C.scale⁻¹ • (w - C.center)) :=
      (contDiff_id.sub contDiff_const).const_smul C.scale⁻¹
    exact (haff.contDiffAt.comp x hcomp).contDiffWithinAt
  have hf_embed : ∀ x ∈ closure U, C.scaledEmbed (f x) = discCoreMap4D W x := fun x hx => by
    obtain ⟨z, hz, hzeq⟩ := (hclU_sub_K₂ hx).2
    have hz4 : z ∈ Metric.ball (0 : Euc4) 4 := Metric.closedBall_subset_ball (by norm_num) hz
    dsimp only [f]; rw [← hzeq, hinv_left z hz4]
  have hf_cl : ∀ x ∈ closure U, ‖f x‖ ≤ 2 := fun x hx => by
    obtain ⟨z, hz, hzeq⟩ := (hclU_sub_K₂ hx).2
    have hz4 : z ∈ Metric.ball (0 : Euc4) 4 := Metric.closedBall_subset_ball (by norm_num) hz
    dsimp only [f]; rw [← hzeq, hinv_left z hz4]
    exact mem_closedBall_zero_iff.mp hz
  have hf_fr : ∀ x ∈ frontier U, ‖f x‖ = 2 := fun x hx => by
    have hx_cl : x ∈ closure U := hx.1
    have hx_notU : x ∉ U := by have h2 := hx.2; rwa [hU_open.interior_eq] at h2
    have hle : ‖f x‖ ≤ 2 := hf_cl x hx_cl
    have hge : 2 ≤ ‖f x‖ := by
      by_contra hlt; push Not at hlt
      exact hx_notU ⟨hU_sub_open hx_cl, ⟨f x, mem_ball_zero_iff.mpr hlt, hf_embed x hx_cl⟩⟩
    linarith
  -- Verify `x₀ := (pre.x_sym k).1` satisfies `hx₀_U`, `hHit`, `hUniq`, and `hTr`:
  let x₀ : Euc 2 := (pre.x_sym k).1
  have hz_pole_ball2 : symCore 0 symHitPole.1 ∈ Metric.ball (0 : Euc4) 2 :=
    mem_ball_zero_iff.mpr ((p6b_symCore_zero_norm_lt_7_4 symHitPole).trans (by norm_num))
  have hz_pole_eq : symCore 0 symHitPole.1 = DiffTop.cliffordParam 1 (0, 0) := by
    ext i; fin_cases i <;> simp [symCore, symHitPole, DiffTop.cliffordParam,
      symB1_eq_zero (by norm_num : |(0 : ℝ)| ≤ 3 / 4),
      symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)]
  have hWx₀ : discCoreMap4D W x₀ = C.scaledEmbed (symCore 0 symHitPole.1) := by
    rw [discCoreMap4D_eq_core W (pre.x_sym k), hz_pole_eq]; exact pre.x_sym_hit k
  have hx₀_U : x₀ ∈ U :=
    ⟨mem_ball_zero_iff.mpr ((pre.x_sym_lt_band k).trans ((base.B.S3.bandStart_lt_half k).trans (by norm_num))),
      ⟨symCore 0 symHitPole.1, hz_pole_ball2, hWx₀.symm⟩⟩
  have hHit : f x₀ = symCore 0 symHitPole.1 := by
    dsimp only [f]; rw [hWx₀, hinv_left _ (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz_pole_ball2)]
  have hUniq : ∀ x ∈ closure U, ∀ q : SphereS2, f x = symCore 0 q.1 → x = x₀ ∧ q = symHitPole := by
    intro x hx q hEq
    have hxD : x ∈ ClosedD2 := Metric.ball_subset_closedBall (hU_sub_open hx)
    have hW_eq : W.core ⟨x, hxD⟩ = C.scaledEmbed (symCore 0 q.1) := by
      rw [← discCoreMap4D_eq_core W ⟨x, hxD⟩, ← hf_embed x hx, hEq]
    obtain ⟨_, hx_eq, hq_eq⟩ := pre.x_sym_unique_chart k k ⟨x, hxD⟩ q hW_eq
    exact ⟨congrArg Subtype.val hx_eq, hq_eq⟩
  -- Pull `pre.x_sym_transverse k` into chart `C.e` and rescale by `invC` to get `IsTransverseAt f ... x₀ 0`:
  have hTr : IsTransverseAt f
      (fun v : Euc 2 => symCore 0 (sphereReflectTo symHitPole (sphereS2HemispherePlus v)))
      x₀ 0 := by
    intro _
    let γ : Euc 2 → Euc4 := fun v => symCore 0 (sphereReflectTo symHitPole (sphereS2HemispherePlus v))
    have hγ0 : γ 0 = symCore 0 symHitPole.1 := by
      dsimp only [γ]; rw [p6b_sphereReflectTo_hitPole_zero]
    have hγ_cd : ContDiffAt ℝ ∞ γ 0 := by
      have hrefl := p6b_sphereReflectTo_hitPole
      have hc0 : ContDiff ℝ ∞ (fun v : Euc 2 => v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      have hc1 : ContDiff ℝ ∞ (fun v : Euc 2 => v 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      have hden : ContDiff ℝ ∞ (fun v : Euc 2 => 1 + v 0 ^ 2 + v 1 ^ 2) :=
        (contDiff_const.add (hc0.pow 2)).add (hc1.pow 2)
      have hden_ne : ∀ v : Euc 2, 1 + v 0 ^ 2 + v 1 ^ 2 ≠ 0 := fun v => by
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hsph_cd : ContDiff ℝ ∞ (fun v : Euc 2 => sphereReflectTo symHitPole (sphereS2HemispherePlus v)) := by
        have : (fun v : Euc 2 => sphereReflectTo symHitPole (sphereS2HemispherePlus v)) =
            fun v => (EuclideanSpace.equiv (Fin 3) ℝ).symm
              (fun i : Fin 3 => ![fun v : Euc 2 => (1 - v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2),
                fun v : Euc 2 => 2 * v 1 / (1 + v 0 ^ 2 + v 1 ^ 2),
                fun v : Euc 2 => 2 * v 0 / (1 + v 0 ^ 2 + v 1 ^ 2)] i v) := by
          funext v; rw [hrefl]; ext i; fin_cases i <;> rfl
        rw [this]
        exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
          fin_cases i
          · exact ((contDiff_const.sub (hc0.pow 2)).sub (hc1.pow 2)).div hden hden_ne
          · exact (contDiff_const.mul hc1).div hden hden_ne
          · exact (contDiff_const.mul hc0).div hden hden_ne)
      exact ((contDiff_symCore 0).comp hsph_cd).contDiffAt
    have hCγ_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (C.scaledEmbed ∘ γ) 0 :=
      (oc.smooth_on.contMDiffAt (Metric.isOpen_ball.mem_nhds
        (hγ0 ▸ Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz_pole_ball2))).comp 0 hγ_cd.contMDiffAt
    have hsrc : C.scaledEmbed (symCore 0 symHitPole.1) ∈ C.e.source :=
      hB4_src _ (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz_pole_ball2)
    have htr_chart := (isManifoldTransverseAt_iff_chart (hW_sm x₀) hCγ_sm C.e_mem_atlas
      (hWx₀ ▸ hsrc) (by simpa [Function.comp_apply, hγ0] using hsrc)).mp (pre.x_sym_transverse k)
      (by simp [Function.comp_apply, hWx₀, hγ0])
    -- Rescale `C.e ∘ _` by `L_sc : w ↦ C.scale⁻¹ • w` (`Euc4 ≃L[ℝ] Euc4`):
    let L_sc : Euc4 ≃L[ℝ] Euc4 :=
      { toFun := fun w => C.scale⁻¹ • w
        map_add' := fun _ _ => smul_add _ _ _
        map_smul' := fun _ _ => smul_comm _ _ _
        invFun := fun w => C.scale • w
        left_inv := fun w => smul_inv_smul₀ C.scale_pos.ne' w
        right_inv := fun w => inv_smul_smul₀ C.scale_pos.ne' w
        continuous_toFun := continuous_const_smul _
        continuous_invFun := continuous_const_smul _ }
    have hA_hfd : ∀ w : Euc4, HasFDerivAt (fun t : Euc4 => C.scale⁻¹ • (t - C.center))
        (L_sc : Euc4 →L[ℝ] Euc4) w := fun w => by
      have h1 : (C.scale⁻¹ • ContinuousLinearMap.id ℝ Euc4) = (L_sc : Euc4 →L[ℝ] Euc4) :=
        ContinuousLinearMap.ext fun _ => by simp [L_sc]
      rw [← h1]; exact ((hasFDerivAt_id w).sub_const C.center).const_smul C.scale⁻¹
    have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (C.scaledEmbed (symCore 0 symHitPole.1)) :=
      (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_source.mem_nhds hsrc)
    have heW_diff : DifferentiableAt ℝ (C.e ∘ discCoreMap4D W) x₀ :=
      (contMDiffAt_iff_contDiffAt.mp ((hWx₀ ▸ he_sm).comp x₀ (hW_sm x₀))).differentiableAt (by simp)
    have heγ_diff : DifferentiableAt ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0 :=
      (contMDiffAt_iff_contDiffAt.mp ((show ContMDiffAt _ _ ∞ C.e ((C.scaledEmbed ∘ γ) 0) by
        simpa [Function.comp_apply, hγ0] using he_sm).comp 0 hCγ_sm)).differentiableAt (by simp)
    have hf_fd : fderiv ℝ f x₀ = (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ discCoreMap4D W) x₀) :=
      ((hA_hfd _).comp x₀ heW_diff.hasFDerivAt).fderiv
    have hγ_ev : (fun v : Euc 2 => invC ((C.scaledEmbed ∘ γ) v)) =ᶠ[𝓝 (0 : Euc 2)] γ := by
      filter_upwards [hγ_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
        (hγ0 ▸ Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz_pole_ball2))] with v hv
      exact hinv_left (γ v) hv
    have hγ_fd : fderiv ℝ γ 0 = (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0) := by
      rw [← hγ_ev.fderiv_eq]
      exact ((hA_hfd _).comp 0 heγ_diff.hasFDerivAt).fderiv
    rw [hf_fd, hγ_fd, eq_top_iff]
    intro w _
    have hmem : L_sc.symm w ∈ LinearMap.range (fderiv ℝ (C.e ∘ discCoreMap4D W) x₀).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0).toLinearMap := by
      rw [htr_chart]; trivial
    obtain ⟨w₁, ⟨u, rfl⟩, w₂, ⟨v, rfl⟩, hsum⟩ := Submodule.mem_sup.mp hmem
    have happly := congrArg L_sc hsum
    rw [map_add, L_sc.apply_symm_apply] at happly
    rw [← happly]
    exact Submodule.add_mem_sup ⟨u, rfl⟩ ⟨v, rfl⟩
  exact swarmW09C_no_unique_transverse_hit_of_ball2_avoid_bdy
    hU_open hW_open hU_sub_open hU_sub_W hf_cd hf_fr hx₀_U hHit hUniq hTr

/-- **Headline Refutation (`swarmW09C_not_swarmW13M1PreHyp`)**:
`Poincare4DModern.Core.SwarmW13M1PreHyp` (from `Part2A`) is **FALSE** as typed!

*Proof*: Instantiate on `#58`'s compiled `Fin 3` Stage 3 witness `(atkDETInput, atkCassonData)` at
`η_fill = 1`. Every `base : SwarmV5PreparedBase_R2 η_fill P A` has `Nonempty base.B.S3.S.κ` because
`F' 0` and `F' 1` share the double point `xPosEuc4` covered by `whitneyPair_covers`; hence
`IsEmpty (SwarmW13M1PreSymFamily base)` by `swarmW09C_isEmpty_m1PreSymFamily_of_nonempty`. -/
theorem swarmW09C_not_swarmW13M1PreHyp :
    ¬ Poincare4DModern.Core.SwarmW13M1PreHyp := by
  intro hHyp
  let η : ControlRadius := constControlRadius 1 one_pos
  let P := atkDETInput (p1aPieceInputRadius η)
  let A := atkCassonData (p1aPieceInputRadius η) (p1aPreparedCassonRadius (stage4PieceRadius_A3 η))
  obtain ⟨base⟩ := swarmV5R2_exists_preparedBase η P A
  have hne : Nonempty base.B.S3.S.κ := by
    have hEq : (base.B.S3.S.F' 0).core xPosEuc4 = (base.B.S3.S.F' 1).core xPosEuc4 := by
      rw [base.B.hcoreF 0, base.B.hcoreF 1]
      exact (witnessDisc0_inter_witnessDisc1_exact xPosEuc4 xPosEuc4).mpr (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨k, _, _⟩ := base.B.S3.S.whitneyPair_covers 0 1 xPosEuc4 xPosEuc4 (by decide) hEq
    exact ⟨k⟩
  obtain ⟨pre⟩ := hHyp η P A base
  exact (swarmW09C_isEmpty_m1PreSymFamily_of_nonempty base hne).false pre

end M1SeamObstruction

#print axioms swarmW09C_no_unique_transverse_hit_of_ball2_avoid_bdy
#print axioms swarmW09C_isEmpty_m1PreSymFamily_of_nonempty
#print axioms swarmW09C_not_swarmW13M1PreHyp

end Poincare4DModern.Core

