import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C4_BumpedCaseAOuter4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09C_CloseChildAConcrete4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 01: Normal-Shrink-First Smooth 4D L-Taper Map
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01_SmoothTaperMap4D`)

Assembles the global smooth 4D L-tapered model map `F_cap : Euc4 → Euc4` using the
normal-shrink-first-inside-collar architecture (`ChildATap_01A..01C4`):
1. **Section 1 — Constant-`σ_tiny` Inner Taper Map `childATap_Fin`**:
   - Keeps fiber width constant at `σ_tiny` on all `{‖x‖ < 61/64}` (no fiber re-expansion annulus!).
   - Proves `contDiffOn_childATap_Fin`, lower-block-triangular `childATap_Fin_bijective_fderiv`,
     exact normal-fiber distance `childATap_A_par_snd_dist`, and exact pointwise overlap
     `childATap_Fin = childA_A_par ∘ childATap_Q_out` on `[29/32, 233/256]`.
2. **Section 2 — Global Glued Smooth Map (`ChildATapGluedMap` & `childATap_exists_glued_taper_map`)**:
   - Glues `childATap_Fin` (`‖x‖ < 233/256`) with `childA_A_par ∘ childATap_Q_out` (`29/32 < ‖x‖`),
     extends globally via `r2b_09c_exists_global_extension`, and proves `ContDiff ℝ ∞`, bijective
     4D `fderiv` on `StandardHandle`, `‖fst‖ < 1`, and global 2D core injectivity on `19/32 < ‖u‖ ≤ 1`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Constant-`σ_tiny` Inner Taper Map `childATap_Fin` & Exact Overlap -/

section ChildATapInnerMap

/-- Inner 4D taper map `childATap_Fin` on `{‖fst z‖ < 61/64}` with CONSTANT normal-fiber scale `σ_tiny`. -/
def childATap_Fin (isB sgn_y sgn : Bool)
    (r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1 : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (childA_H2D r_near c_Lam φ (euc4FstCLM z),
     childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖ +
       σ_tiny • childATap_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z))

private lemma childATap_01_contDiff_cCurve (isB : Bool) (v0_s v1_s c₀ δ_t : ℝ) :
    ContDiff ℝ ∞ (fun z : Euc4 => childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hlt : ‖euc4FstCLM z‖ < 19 / 32
  · have hev : (fun z' : Euc4 => childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z'‖) =ᶠ[𝓝 z]
        fun _ => r2bChildACentralVec isB δ_t := by
      filter_upwards [(isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hlt] with z' hz'
      exact childA_cCurvePath_eq_cent isB v0_s v1_s c₀ δ_t hz'.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hlt
    have hx_ne : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    exact (contDiff_childA_cCurvePath isB v0_s v1_s c₀ δ_t).contDiffAt.comp z
      ((childATap_contDiffAt_norm_euc2 hx_ne).comp z euc4FstCLM.contDiff.contDiffAt)

lemma contDiffOn_childATap_Fin (isB sgn_y sgn : Bool)
    {r_near c_Lam : ℝ} (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 / 2)
    (φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1 : ℝ) :
    ContDiffOn ℝ ∞ (childATap_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1)
      {z : Euc4 | ‖euc4FstCLM z‖ < 61 / 64} := by
  have hH : ContDiffOn ℝ ∞ (fun z : Euc4 => childA_H2D r_near c_Lam φ (euc4FstCLM z))
      {z : Euc4 | ‖euc4FstCLM z‖ < 61 / 64} :=
    (contDiffOn_childA_H2D hc0 hc_le).comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz
  have hC := childATap_01_contDiff_cCurve isB v0_s v1_s c₀ δ_t
  have hFib : ContDiff ℝ ∞ (fun z : Euc4 => childATap_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)) :=
    (contDiff_childATap_fiberMap sgn_y sgn ρ_y ε_t1).comp euc4SndCLM.contDiff
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn (hH.prodMk (hC.add (hFib.const_smul σ_tiny)).contDiffOn)

/-- Lower-block-triangular 4D `fderiv` bijectivity of `childATap_Fin` on `{‖fst z‖ < 61/64, ‖snd z‖ ≤ 1}`. -/
lemma childATap_Fin_bijective_fderiv (isB sgn_y sgn : Bool)
    {r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1 : ℝ}
    (hrn0 : 3 / 4 ≤ r_near) (hrn1 : r_near < 1)
    (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 - r_near)
    (hσ0 : 0 < σ_tiny) (hρ : ρ_y ≠ 0) (hε1 : 0 < ε_t1)
    {z : Euc4} (hx : ‖euc4FstCLM z‖ < 61 / 64) (hy : ‖euc4SndCLM z‖ ≤ 1) :
    Function.Bijective
      (fderiv ℝ (childATap_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1) z) := by
  have hc_half : c_Lam ≤ 1 / 2 := by linarith
  set F := childATap_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1
  have hF_diff : DifferentiableAt ℝ F z :=
    ((contDiffOn_childATap_Fin isB sgn_y sgn hc0 hc_half φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1).contDiffAt
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hx)).differentiableAt (by simp)
  have hH_diff : DifferentiableAt ℝ (childA_H2D r_near c_Lam φ) (euc4FstCLM z) :=
    ((contDiffOn_childA_H2D hc0 hc_half).contDiffAt
      ((isOpen_lt continuous_norm continuous_const).mem_nhds hx)).differentiableAt (by simp)
  have hFib_diff : DifferentiableAt ℝ (childATap_fiberMap sgn_y sgn ρ_y ε_t1) (euc4SndCLM z) :=
    (contDiff_childATap_fiberMap sgn_y sgn ρ_y ε_t1).differentiable (by simp) _
  have hinj : Function.Injective (fderiv ℝ F z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hfst_comp : euc4FstCLM ∘ F = childA_H2D r_near c_Lam φ ∘ euc4FstCLM :=
      funext fun z' => childATap_fst_euc2Prod_eq _ _
    have h1 := euc4FstCLM.hasFDerivAt.comp z hF_diff.hasFDerivAt
    rw [hfst_comp] at h1
    have h2 := hH_diff.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt
    have hL1 := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) (h1.unique h2)
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at hL1
    have hvf0 : euc4FstCLM v = 0 :=
      (childA_H2D_bijective_fderiv hrn0 hrn1 hc0 hc_le hx).1 (hL1.symm.trans (map_zero _).symm)
    let γ_y : Euc 2 → Euc4 := fun y' => euc2ProdToEuc4 (euc4FstCLM z, y')
    let j_y : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))
    have hγ0 : γ_y (euc4SndCLM z) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have hγ_fd : HasFDerivAt γ_y j_y (euc4SndCLM z) :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp (euc4SndCLM z)
        ((hasFDerivAt_const (euc4FstCLM z) (euc4SndCLM z)).prodMk (hasFDerivAt_id (euc4SndCLM z)))
    have hslice : (euc4SndCLM ∘ F) ∘ γ_y = fun y' =>
        childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖ +
          σ_tiny • childATap_fiberMap sgn_y sgn ρ_y ε_t1 y' := funext fun y' => by
      dsimp only [Function.comp_apply, F, childATap_Fin, γ_y]
      rw [childATap_snd_euc2Prod_eq, childATap_fst_euc2Prod_eq, childATap_snd_euc2Prod_eq]
    have hA := (euc4SndCLM.hasFDerivAt.comp (γ_y (euc4SndCLM z)) (hγ0 ▸ hF_diff.hasFDerivAt)).comp
      (euc4SndCLM z) hγ_fd
    rw [hslice] at hA
    have hB : HasFDerivAt (fun y' =>
        childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖ +
          σ_tiny • childATap_fiberMap sgn_y sgn ρ_y ε_t1 y')
        (σ_tiny • fderiv ℝ (childATap_fiberMap sgn_y sgn ρ_y ε_t1) (euc4SndCLM z))
        (euc4SndCLM z) := by
      have h := (hasFDerivAt_const (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖) (euc4SndCLM z)).add
        (hFib_diff.hasFDerivAt.const_smul σ_tiny)
      rwa [zero_add] at h
    have hv_eq : j_y (euc4SndCLM v) = v := by
      change euc2ProdToEuc4 (0, euc4SndCLM v) = v
      rw [← hvf0]; exact euc2ProdToEuc4_euc4ToEuc2Prod v
    have hL2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L (euc4SndCLM v)) (hA.unique hB)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, hv_eq, hγ0, hv, map_zero] at hL2
    have hfib0 : fderiv ℝ (childATap_fiberMap sgn_y sgn ρ_y ε_t1) (euc4SndCLM z) (euc4SndCLM v) = 0 :=
      (smul_eq_zero.mp hL2.symm).resolve_left hσ0.ne'
    have hvs0 : euc4SndCLM v = 0 :=
      (childATap_fiberMap_bij_fderiv sgn_y sgn hρ hε1 (by linarith)).1 (hfib0.trans (map_zero _).symm)
    have hv_id : v = euc2ProdToEuc4 (euc4FstCLM v, euc4SndCLM v) := (euc2ProdToEuc4_euc4ToEuc2Prod v).symm
    rw [hv_id, hvf0, hvs0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Exact normal-fiber distance identity under `childA_A_par`:
`‖snd (childA_A_par q) - (v0_s, v1_s)‖ = ρ_y * ‖snd q - (8 τ, 8 s)‖`. -/
lemma childATap_A_par_snd_dist (sgn_y : Bool) {o_y ρ_y : ℝ} (hρ0 : 0 ≤ ρ_y)
    (τ s : ℝ) (q : Euc4) :
    ‖euc4SndCLM (childA_A_par sgn_y o_y ρ_y q) -
        WithLp.toLp 2 ![ρ_y * (8 * τ), o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)]‖ =
      ρ_y * ‖euc4SndCLM q - WithLp.toLp 2 ![8 * τ, 8 * s]‖ := by
  have hsq :
      ‖euc4SndCLM (childA_A_par sgn_y o_y ρ_y q) -
          WithLp.toLp 2 ![ρ_y * (8 * τ), o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)]‖ ^ 2 =
        (ρ_y * ‖euc4SndCLM q - WithLp.toLp 2 ![8 * τ, 8 * s]‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    unfold childA_A_par
    rw [childATap_snd_euc2Prod_eq]
    cases sgn_y <;> simp [Real.norm_eq_abs, sq_abs] <;> ring
  nlinarith [norm_nonneg (euc4SndCLM (childA_A_par sgn_y o_y ρ_y q) -
      WithLp.toLp 2 ![ρ_y * (8 * τ), o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)]),
    mul_nonneg hρ0 (norm_nonneg (euc4SndCLM q - WithLp.toLp 2 ![8 * τ, 8 * s]))]

/-- Exact overlap identity on `[29/32, 233/256]`:
`childATap_Fin ... z = childA_A_par sgn_y o_y ρ_y (childATap_Q_out tr ... z)`! -/
lemma childATap_Fin_eq_A_par_Q_out
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (sgn_y sgn : Bool) {r_near c_Lam : ℝ} (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 / 2)
    (τ φ s ε_s ε_t0 ε_t1 c₀ δ_t σ_tiny o_y ρ_y : ℝ) {z : Euc4}
    (hr0 : 29 / 32 ≤ ‖euc4FstCLM z‖) (hr1 : ‖euc4FstCLM z‖ ≤ 233 / 256) :
    childATap_Fin isB sgn_y sgn r_near c_Lam φ
        (ρ_y * (8 * τ)) (o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s))
        c₀ δ_t σ_tiny ρ_y ε_t1 z =
      childA_A_par sgn_y o_y ρ_y
        (childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam z) := by
  rw [childATap_Q_out_eq_P_tiny tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam hr1]
  have hsnd := childATap_A_par_snd_wShrink sgn_y sgn o_y ρ_y τ s ε_t1 σ_tiny ‖euc4FstCLM z‖
    ((1 - c_Lam * (61 / 64 - ‖euc4FstCLM z‖)) • childATap_unitDir φ (euc4FstCLM z)) (euc4SndCLM z)
  rw [childATap_sigma_eq_tiny (by linarith)] at hsnd
  have hEq : childA_A_par sgn_y o_y ρ_y (childATap_P_tiny τ φ s ε_t1 sgn σ_tiny c_Lam z) =
      euc2ProdToEuc4
        (euc4FstCLM (childA_A_par sgn_y o_y ρ_y (childATap_P_tiny τ φ s ε_t1 sgn σ_tiny c_Lam z)),
         euc4SndCLM (childA_A_par sgn_y o_y ρ_y (childATap_P_tiny τ φ s ε_t1 sgn σ_tiny c_Lam z))) :=
    (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
  rw [hEq]
  unfold childATap_Fin
  congr 1
  refine Prod.ext ?_ ?_
  · rw [childA_H2D_eq_puncDiffeo_on_collar hc0 hc_le (by linarith) (by linarith),
      childA_lam_linear (by linarith)]
    unfold childA_A_par childATap_P_tiny childATap_unitDir
    rw [childATap_fst_euc2Prod_eq, childATap_fst_euc2Prod_eq]
  · rw [childA_cCurvePath_eq_start isB _ _ c₀ δ_t (by linarith)]
    exact hsnd.symm

end ChildATapInnerMap

/-! ## Section 2: Global Glued Smooth 4D Taper Map (`ChildATapGluedMap`) -/

section ChildATapGlobalGluing

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Pure-geometric glued global `C^∞` 4D normal-shrink-first taper map `F_cap : Euc4 → Euc4`,
independent of any `Body`/`Spec` wrapper (reusable verbatim for both standard and bumped Case-A shells). -/
structure ChildATapGluedMap
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (sgn_y sgn : Bool)
    (r_near c_Lam τ φ s ε_s ε_t0 ε_t1 c₀ δ_t σ_tiny o_y ρ_y : ℝ) where
  F_cap : Euc4 → Euc4
  hF_cd : ContDiff ℝ ∞ F_cap
  hF_bij : ∀ p : StandardHandle, Function.Bijective (fderiv ℝ F_cap (handleToEuc4 p))
  hF_in : ∀ z : Euc4, ‖euc4FstCLM z‖ < 233 / 256 → ‖euc4SndCLM z‖ ≤ 1 →
    F_cap z = childATap_Fin isB sgn_y sgn r_near c_Lam φ
      (ρ_y * (8 * τ)) (o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s))
      c₀ δ_t σ_tiny ρ_y ε_t1 z
  hF_out : ∀ z : Euc4, 29 / 32 < ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
    F_cap z = childA_A_par sgn_y o_y ρ_y
      (childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam z)
  hF_fst_lt1 : ∀ p : StandardHandle, ‖euc4FstCLM (F_cap (handleToEuc4 p))‖ < 1
  hF_core_inj :
    Set.InjOn (fun u : ClosedD2 => F_cap (euc2ProdToEuc4 (u.1, 0)))
      {u : ClosedD2 | 19 / 32 < ‖(u : Euc 2)‖}

omit [SecondCountableTopology M] in
/-- **Master Glued 4D Smooth Taper Map Theorem (`childATap_exists_glued_taper_map`)**:
Glues `childATap_Fin` and `childA_A_par ∘ childATap_Q_out` on `(29/32, 233/256)` and extends globally
to `F_cap : Euc4 → Euc4` with `ContDiff ℝ ∞`, bijective 4D `fderiv`, `‖fst‖ < 1`, and global 2D core injectivity! -/
theorem childATap_exists_glued_taper_map
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    {tr : S2BCollarTransition G V_inj C_opp (!isB)}
    (cb : ChildATapCollarBounds tr)
    (sgn_y sgn : Bool)
    {r_near c_Lam τ φ s ε_s ε_t0 ε_t1 c₀ δ_t σ_tiny o_y ρ_y : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64)
    (hrn0 : 3 / 4 ≤ r_near) (hrn1 : r_near < 1)
    (hc0 : 0 < c_Lam) (hc_inj : c_Lam ≤ 1 / (16 * (1 + cb.M_H / cb.a_min) ^ 2))
    (hc_rn : c_Lam ≤ 1 - r_near)
    (ht_δH : ε_s + 4 * ε_t0 ≤ cb.δ_H)
    (ht_cLam : cb.M_H * (ε_s + 4 * ε_t0) ≤ c_Lam / 64)
    (hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1) (hρ0 : 0 < ρ_y) :
    Nonempty (ChildATapGluedMap tr sgn_y sgn r_near c_Lam τ φ s ε_s ε_t0 ε_t1 c₀ δ_t σ_tiny o_y ρ_y) := by
  have hC0_ge4 : (4 : ℝ) ≤ cb.M_H / cb.a_min := by
    rw [le_div_iff₀ cb.ha_pos]; linarith [cb.hM_ge4]
  have hc_half : c_Lam ≤ 1 / 2 := by
    have hden : (2 : ℝ) ≤ 16 * (1 + cb.M_H / cb.a_min) ^ 2 := by nlinarith
    exact hc_inj.trans ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
  set v0_s : ℝ := ρ_y * (8 * τ)
  set v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)
  set F_in : Euc4 → Euc4 := childATap_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1
  set Q : Euc4 → Euc4 := childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam
  set F_out : Euc4 → Euc4 := fun z => childA_A_par sgn_y o_y ρ_y (Q z)
  let F_local : Euc4 → Euc4 := fun z => if ‖euc4FstCLM z‖ < 465 / 512 then F_in z else F_out z
  let U_in : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ < 233 / 256}
  let U_out : Set Euc4 := childATap_Q_outDom tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny ∩
    {z : Euc4 | 29 / 32 < ‖euc4FstCLM z‖}
  let U_full : Set Euc4 := U_in ∪ U_out
  have hUin_open : IsOpen U_in := isOpen_lt euc4FstCLM.continuous.norm continuous_const
  have hUout_open : IsOpen U_out :=
    (isOpen_childATap_Q_outDom tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny).inter
      (isOpen_lt continuous_const euc4FstCLM.continuous.norm)
  have hUfull_open : IsOpen U_full := hUin_open.union hUout_open
  have hOverlap : ∀ z : Euc4, 29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 233 / 256 → F_in z = F_out z :=
    fun _ hr0 hr1 => childATap_Fin_eq_A_par_Q_out tr sgn_y sgn hc0 hc_half τ φ s ε_s ε_t0 ε_t1 c₀ δ_t σ_tiny o_y ρ_y hr0 hr1
  have hFloc_in : ∀ z : Euc4, ‖euc4FstCLM z‖ < 233 / 256 → F_local z = F_in z := fun z hz => by
    dsimp only [F_local]; split_ifs with hlt
    · rfl
    · exact (hOverlap z (by linarith) hz.le).symm
  have hFloc_out : ∀ z : Euc4, 29 / 32 < ‖euc4FstCLM z‖ → F_local z = F_out z := fun z hz => by
    dsimp only [F_local]; split_ifs with hlt
    · exact hOverlap z hz.le (by linarith)
    · rfl
  have hKH_sub : {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} ⊆ U_full := fun z hz => by
    by_cases hlt : ‖euc4FstCLM z‖ < 233 / 256
    · exact Or.inl hlt
    · push Not at hlt
      exact Or.inr ⟨childATap_Q_out_mem_dom (sgn := sgn) cb hp hτ hs hσ0 hσ1 ht_δH (by linarith) hz.1 hz.2,
        by change 29 / 32 < ‖euc4FstCLM z‖; linarith⟩
  have hFloc_cd : ContDiffOn ℝ ∞ F_local U_full := fun z hz => by
    rcases hz with hzin | hzout
    · have hzin' : ‖euc4FstCLM z‖ < 233 / 256 := hzin
      have hev : F_local =ᶠ[𝓝 z] F_in := by
        filter_upwards [hUin_open.mem_nhds hzin] with z' hz'; exact hFloc_in z' hz'
      have hcd : ContDiffAt ℝ ∞ F_in z :=
        (contDiffOn_childATap_Fin isB sgn_y sgn hc0 hc_half φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1).contDiffAt
          ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds
            (by change ‖euc4FstCLM z‖ < 61 / 64; linarith))
      exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hev : F_local =ᶠ[𝓝 z] F_out := by
        filter_upwards [hUout_open.mem_nhds hzout] with z' hz'; exact hFloc_out z' hz'.2
      have hcd : ContDiffAt ℝ ∞ F_out z :=
        (contDiff_childA_A_par sgn_y o_y ρ_y).contDiffAt.comp z
          ((contDiffOn_childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam).contDiffAt
            ((isOpen_childATap_Q_outDom tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny).mem_nhds hzout.1))
      exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  obtain ⟨F_cap, U_eq, hFcap_cd, hUeq_open, hKH_Ueq, hFcap_eq⟩ :=
    r2b_09c_exists_global_extension hUfull_open hKH_sub hFloc_cd
  have hp_KH : ∀ p : StandardHandle, handleToEuc4 p ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} := fun p =>
    ⟨by rw [handleToEuc4, childATap_fst_euc2Prod_eq]; exact mem_closedBall_zero_iff.mp p.1.2,
     by rw [handleToEuc4, childATap_snd_euc2Prod_eq]; exact mem_closedBall_zero_iff.mp p.2.2⟩
  refine ⟨{
    F_cap := F_cap
    hF_cd := hFcap_cd
    hF_bij := fun p => by
      set z := handleToEuc4 p; have hzKH := hp_KH p
      have hev_cap : F_cap =ᶠ[𝓝 z] F_local := by
        filter_upwards [hUeq_open.mem_nhds (hKH_Ueq hzKH)] with z' hz'; exact hFcap_eq z' hz'
      rw [hev_cap.fderiv_eq]
      by_cases hlt : ‖euc4FstCLM z‖ < 233 / 256
      · have hev : F_local =ᶠ[𝓝 z] F_in := by
          filter_upwards [hUin_open.mem_nhds hlt] with z' hz'; exact hFloc_in z' hz'
        rw [hev.fderiv_eq]
        exact childATap_Fin_bijective_fderiv isB sgn_y sgn hrn0 hrn1 hc0 hc_rn hσ0 hρ0.ne' hp.hεt1_pos
          (by linarith) hzKH.2
      · push Not at hlt
        have hzout : z ∈ U_out :=
          ⟨childATap_Q_out_mem_dom (sgn := sgn) cb hp hτ hs hσ0 hσ1 ht_δH (by linarith) hzKH.1 hzKH.2,
           by change 29 / 32 < ‖euc4FstCLM z‖; linarith⟩
        have hev : F_local =ᶠ[𝓝 z] F_out := by
          filter_upwards [hUout_open.mem_nhds hzout] with z' hz'; exact hFloc_out z' hz'.2
        rw [hev.fderiv_eq]
        have hQ_diff : DifferentiableAt ℝ Q z :=
          ((contDiffOn_childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam).contDiffAt
            ((isOpen_childATap_Q_outDom tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny).mem_nhds hzout.1)).differentiableAt (by simp)
        have hA_diff : DifferentiableAt ℝ (childA_A_par sgn_y o_y ρ_y) (Q z) :=
          (contDiff_childA_A_par sgn_y o_y ρ_y).differentiable (by simp) _
        change Function.Bijective (fderiv ℝ (childA_A_par sgn_y o_y ρ_y ∘ Q) z)
        rw [fderiv_comp z hA_diff hQ_diff]
        exact (childA_A_par_bijective_fderiv sgn_y o_y hρ0.ne' (Q z)).comp
          (childATap_Q_out_bijective_fderiv (sgn := sgn) cb hp hτ hs hσ0 hσ1 hc0 hc_half ht_δH ht_cLam
            (by linarith) hzKH.1 hzKH.2)
    hF_in := fun z hz1 hz2 => by
      rw [hFcap_eq z (hKH_Ueq ⟨by linarith, hz2⟩), hFloc_in z hz1]
    hF_out := fun z hz1 hz2 hz3 => by
      rw [hFcap_eq z (hKH_Ueq ⟨hz2, hz3⟩), hFloc_out z hz1]
    hF_fst_lt1 := fun p => by
      set z := handleToEuc4 p; have hzKH := hp_KH p
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
      · rw [hFloc_in z (by linarith)]
        dsimp only [F_in, childATap_Fin]
        rw [childATap_fst_euc2Prod_eq, norm_childA_H2D hrn0 hrn1 hc0 hc_rn (by linarith)]
        have hmono := (childA_rhoRad_strictMono hrn0 hrn1 hc0 hc_rn).monotone h29
        rw [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num),
          childA_lam_linear (c_Lam := c_Lam) (r := 29 / 32) (by norm_num)] at hmono
        linarith
      · push Not at h29
        rw [hFloc_out z h29]
        dsimp only [F_out]; rw [childA_A_par_fst_norm]
        exact (childATap_Q_out_bounds (sgn := sgn) cb hp hτ hs hσ0 hσ1 hc0 hc_half hc_rn ht_δH ht_cLam
          h29.le hzKH.1 hzKH.2).2.1
    hF_core_inj := fun u₁ _ u₂ _ hEq => by
      have hzKH : ∀ u : ClosedD2, euc2ProdToEuc4 (u.1, 0) ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} := fun u =>
        ⟨by rw [childATap_fst_euc2Prod_eq]; exact mem_closedBall_zero_iff.mp u.2,
         by rw [childATap_snd_euc2Prod_eq, norm_zero]; norm_num⟩
      dsimp only at hEq
      rw [hFcap_eq _ (hKH_Ueq (hzKH u₁)), hFcap_eq _ (hKH_Ueq (hzKH u₂))] at hEq
      have hCross : ∀ a b : ClosedD2, ‖(a : Euc 2)‖ ≤ 29 / 32 → 29 / 32 < ‖(b : Euc 2)‖ →
          F_local (euc2ProdToEuc4 (a.1, 0)) = F_local (euc2ProdToEuc4 (b.1, 0)) → False := fun a b ha hb hE => by
        rw [hFloc_in _ (by rw [childATap_fst_euc2Prod_eq]; linarith),
          hFloc_out _ (by rw [childATap_fst_euc2Prod_eq]; exact hb)] at hE
        have hn := congrArg (fun z : Euc4 => ‖euc4FstCLM z‖) hE
        dsimp only [F_in, F_out, childATap_Fin] at hn
        rw [childATap_fst_euc2Prod_eq, childATap_fst_euc2Prod_eq,
          norm_childA_H2D hrn0 hrn1 hc0 hc_rn (by linarith), childA_A_par_fst_norm] at hn
        have hle : childA_rhoRad r_near c_Lam ‖(a : Euc 2)‖ ≤ childA_lam c_Lam (29 / 32) := by
          have h1 := (childA_rhoRad_strictMono hrn0 hrn1 hc0 hc_rn).monotone ha
          rwa [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num)] at h1
        have hgt := childATap_Q_out_core_norm_gt (sgn := sgn) (σ_tiny := σ_tiny) cb hp hτ hs hc0 ht_δH ht_cLam
          hb (mem_closedBall_zero_iff.mp b.2)
        linarith
      by_cases h1 : ‖(u₁ : Euc 2)‖ ≤ 29 / 32
      · by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ 29 / 32
        · rw [hFloc_in _ (by rw [childATap_fst_euc2Prod_eq]; linarith),
            hFloc_in _ (by rw [childATap_fst_euc2Prod_eq]; linarith)] at hEq
          have hf := congrArg euc4FstCLM hEq
          dsimp only [F_in, childATap_Fin] at hf; simp only [childATap_fst_euc2Prod_eq] at hf
          exact Subtype.ext (childA_H2D_injOn hrn0 hrn1 hc0 hc_rn
            (by change ‖(u₁ : Euc 2)‖ ≤ 61 / 64; linarith) (by change ‖(u₂ : Euc 2)‖ ≤ 61 / 64; linarith) hf)
        · exact (hCross u₁ u₂ h1 (lt_of_not_ge h2) hEq).elim
      · by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ 29 / 32
        · exact (hCross u₂ u₁ h2 (lt_of_not_ge h1) hEq.symm).elim
        · push Not at h1 h2
          rw [hFloc_out _ (by rw [childATap_fst_euc2Prod_eq]; exact h1),
            hFloc_out _ (by rw [childATap_fst_euc2Prod_eq]; exact h2)] at hEq
          have hQeq := childA_A_par_injective sgn_y o_y hρ0.ne' hEq
          exact Subtype.ext (childATap_Q_out_core_inj (sgn := sgn) cb hp hτ hs hc0 hc_inj ht_δH ht_cLam
            ⟨h1.le, mem_closedBall_zero_iff.mp u₁.2⟩ ⟨h2.le, mem_closedBall_zero_iff.mp u₂.2⟩
            (congrArg euc4FstCLM hQeq))
  }⟩

end ChildATapGlobalGluing

#print axioms Poincare4DModern.Core.contDiffOn_childATap_Fin
#print axioms Poincare4DModern.Core.childATap_Fin_bijective_fderiv
#print axioms Poincare4DModern.Core.childATap_A_par_snd_dist
#print axioms Poincare4DModern.Core.childATap_Fin_eq_A_par_Q_out
#print axioms Poincare4DModern.Core.childATap_exists_glued_taper_map

end Poincare4DModern.Core
