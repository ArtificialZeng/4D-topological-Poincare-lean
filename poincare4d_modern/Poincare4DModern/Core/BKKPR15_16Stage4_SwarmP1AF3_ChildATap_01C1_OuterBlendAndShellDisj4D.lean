import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01B_CollarCompactBounds4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 01C1: Outer Normal-Shrink Blend & Shell Disjointness
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C1_OuterBlendAndShellDisj4D`)

Defines the outer collar-to-linear transition map `childATap_Q_out` in `C_opp` coordinates and
establishes smoothness, boundary/inner identities, radial/normal bounds, and own-shell disjointness:

1. `childATap_unitDir`, `childATap_H_entry`, `childATap_P_tiny`, `childATap_Q_out`, `childATap_PhiBlend`,
   `childATap_Q_outDom` (`IsOpen`, `ContDiffOn ℝ ∞`).
2. Exact boundary agreement on `attachingRegion`, exact agreement with `childATap_P_tiny` on
   `{‖u‖ ≤ 233/256}`, and exact agreement with `childATap_PhiBlend` on `{‖u‖ ≤ 244/256}` and at `y = 0`.
3. `childATap_Q_out_bounds`: `r_near < ‖fst Q_out‖ < 1`, upper radial bound on `‖u‖ ≤ 236/256`,
   and `‖snd Q_out - wShrink‖ ≤ M_H * (ε_s + 4 * ε_t0)`.
4. `childATap_Q_out_shell_disj`: own-shell disjointness and exact `torusThickInvV` norm in
   `(1 + (15/16) * ε_s, 1 + (25/16) * ε_s)` on `{236/256 ≤ ‖u‖ < 1, ‖y‖ ≤ 1}`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section ChildATapOuterBlendDefs

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma childATap_fst_euc2Prod_eq (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma childATap_snd_euc2Prod_eq (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma childATap_norm_fst_le (z : Euc4) : ‖euc4FstCLM z‖ ≤ ‖z‖ := by
  have hsq : ‖euc4FstCLM z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
    simp only [euc4FstCLM, euc4ToEuc2Prod, mkEuc2, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
  nlinarith [norm_nonneg (euc4FstCLM z), norm_nonneg z]

lemma childATap_norm_snd_le (z : Euc4) : ‖euc4SndCLM z‖ ≤ ‖z‖ := by
  have hsq : ‖euc4SndCLM z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
    simp only [euc4SndCLM, euc4ToEuc2Prod, mkEuc2, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  nlinarith [norm_nonneg (euc4SndCLM z), norm_nonneg z]

lemma childATap_abs_coord_le_norm (u : Euc 2) (i : Fin 2) : |u i| ≤ ‖u‖ :=
  Real.norm_eq_abs (u i) ▸ PiLp.norm_apply_le u i

lemma childATap_contDiffAt_norm_euc2 {x : Euc 2} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖) x := by
  have hEq : (fun u : Euc 2 => ‖u‖) = fun u => Real.sqrt (‖u‖ ^ 2) :=
    funext fun u => (Real.sqrt_sq (norm_nonneg u)).symm
  rw [hEq]
  exact (Real.contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp x
    s2b_contDiff_norm_sq_euc2'.contDiffAt

private lemma childATap_01c1_rot_contDiff (φ : ℝ) : ContDiff ℝ ∞ (fun u : Euc 2 => rotAngle2D φ u) := by
  have hEq : (fun u : Euc 2 => rotAngle2D φ u) = fun u =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => Real.cos φ * u 0 - Real.sin φ * u 1
        | ⟨1, _⟩ => Real.sin φ * u 0 + Real.cos φ * u 1) := by
    funext u; ext i; fin_cases i <;> simp [rotAngle2D]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

/-- Rotated antipodal unit direction `θ'(u) = rotAngle2D φ (-(‖u‖⁻¹ • u))`. -/
def childATap_unitDir (φ : ℝ) (u : Euc 2) : Euc 2 := rotAngle2D φ (-(‖u‖⁻¹ • u))

lemma norm_childATap_unitDir (φ : ℝ) {u : Euc 2} (hu : u ≠ 0) : ‖childATap_unitDir φ u‖ = 1 := by
  unfold childATap_unitDir
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

lemma contDiffAt_childATap_unitDir (φ : ℝ) {u : Euc 2} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (childATap_unitDir φ) u :=
  (childATap_01c1_rot_contDiff φ).contDiffAt.comp u
    ((((childATap_contDiffAt_norm_euc2 hu).inv (norm_ne_zero_iff.mpr hu)).smul contDiffAt_id).neg)

lemma childATap_unitDir_smul_pos (φ : ℝ) {c : ℝ} (hc : 0 < c) (u : Euc 2) :
    childATap_unitDir φ (c • u) = childATap_unitDir φ u := by
  unfold childATap_unitDir
  rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul,
    show c⁻¹ * ‖u‖⁻¹ * c = ‖u‖⁻¹ by field_simp [hc.ne']]

lemma childATap_unitDir_rotAngle2D (φ α : ℝ) (u : Euc 2) :
    childATap_unitDir φ (rotAngle2D α u) = rotAngle2D α (childATap_unitDir φ u) := by
  unfold childATap_unitDir; rw [norm_rotAngle2D]
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

/-- Collar entry map with normal shrink inside collar coordinates. -/
def childATap_H_entry
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (σ_tiny : ℝ) (z : Euc4) : Euc4 :=
  childATap_H_col tr
    ((childATap_unitDir φ (euc4FstCLM z),
      childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z)),
     childATap_tProf ε_s ε_t0 ‖euc4FstCLM z‖ (euc4SndCLM z))

/-- Linear collar model map `P_tiny(u, y) = ((1 - c_Lam*(61/64 - ‖u‖)) • θ'(u), wShrink(‖u‖, y))`. -/
def childATap_P_tiny (τ φ s ε_t1 : ℝ) (sgn : Bool) (σ_tiny c_Lam : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    ((1 - c_Lam * (61 / 64 - ‖euc4FstCLM z‖)) • childATap_unitDir φ (euc4FstCLM z),
     childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z))

/-- Master outer blend map `Q_out = (1 - β) • H_entry + β • P_tiny` in `C_opp` coordinates. -/
def childATap_Q_out
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (σ_tiny c_Lam : ℝ) (z : Euc4) : Euc4 :=
  (1 - childATap_beta ‖euc4FstCLM z‖) • childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny z +
    childATap_beta ‖euc4FstCLM z‖ • childATap_P_tiny τ φ s ε_t1 sgn σ_tiny c_Lam z

/-- Pure `(r, θ, w)` blend map matching `childATap_Q_out` on `{‖u‖ ≤ 244/256}` and at `y = 0` everywhere. -/
def childATap_PhiBlend
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (ε_s ε_t0 c_Lam : ℝ) (r : ℝ) (θ w : Euc 2) : Euc4 :=
  (1 - childATap_beta r) • childATap_H_col tr ((θ, w), childATap_tProf ε_s ε_t0 r 0) +
    childATap_beta r • euc2ProdToEuc4 ((1 - c_Lam * (61 / 64 - r)) • θ, w)

/-- Open domain `{1/2 < ‖u‖ < 9/8, ‖y‖ < 9/8}` intersected with the `childATap_H_colDom` preimage. -/
def childATap_Q_outDom
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (σ_tiny : ℝ) : Set Euc4 :=
  {z : Euc4 | 1 / 2 < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 9 / 8 ∧ ‖euc4SndCLM z‖ < 9 / 8 ∧
    ((childATap_unitDir φ (euc4FstCLM z),
      childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z)),
     childATap_tProf ε_s ε_t0 ‖euc4FstCLM z‖ (euc4SndCLM z)) ∈ childATap_H_colDom tr}

omit [SecondCountableTopology M] in
lemma isOpen_childATap_Q_outDom
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (σ_tiny : ℝ) :
    IsOpen (childATap_Q_outDom tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny) := by
  let U0 : Set Euc4 := {z : Euc4 | 1 / 2 < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 9 / 8 ∧ ‖euc4SndCLM z‖ < 9 / 8}
  have hU0 : IsOpen U0 :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hcont : ContinuousOn (fun z : Euc4 =>
      ((childATap_unitDir φ (euc4FstCLM z),
        childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z)),
       childATap_tProf ε_s ε_t0 ‖euc4FstCLM z‖ (euc4SndCLM z))) U0 := by
    have hdir : ContinuousOn (fun z : Euc4 => childATap_unitDir φ (euc4FstCLM z)) U0 := fun z hz =>
      ((contDiffAt_childATap_unitDir φ (norm_pos_iff.mp (by linarith [hz.1]))).continuousAt.comp
        euc4FstCLM.continuous.continuousAt).continuousWithinAt
    have hw : ContinuousOn (fun z : Euc4 =>
        childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z)) U0 :=
      ((contDiff_childATap_wShrink τ s ε_t1 sgn σ_tiny).continuous.comp
        (euc4FstCLM.continuous.norm.prodMk euc4SndCLM.continuous)).continuousOn
    have ht : ContinuousOn (fun z : Euc4 =>
        childATap_tProf ε_s ε_t0 ‖euc4FstCLM z‖ (euc4SndCLM z)) U0 :=
      ((contDiff_childATap_tProf ε_s ε_t0).continuous.comp
        (euc4FstCLM.continuous.norm.prodMk euc4SndCLM.continuous)).continuousOn
    exact (hdir.prodMk hw).prodMk ht
  have hEq : childATap_Q_outDom tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny =
      U0 ∩ (fun z : Euc4 =>
        ((childATap_unitDir φ (euc4FstCLM z),
          childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z)),
         childATap_tProf ε_s ε_t0 ‖euc4FstCLM z‖ (euc4SndCLM z))) ⁻¹' childATap_H_colDom tr := by
    ext z; simp [childATap_Q_outDom, U0, and_assoc]
  rw [hEq]
  exact hcont.isOpen_inter_preimage hU0 (isOpen_childATap_H_colDom tr)

omit [SecondCountableTopology M] in
lemma contDiffOn_childATap_H_entry
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (σ_tiny : ℝ) :
    ContDiffOn ℝ ∞ (childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny)
      (childATap_Q_outDom tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny) := by
  intro z hz
  have hx_ne : euc4FstCLM z ≠ 0 := norm_pos_iff.mp (by linarith [hz.1])
  have hnorm : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖euc4FstCLM q‖) z :=
    (childATap_contDiffAt_norm_euc2 hx_ne).comp z euc4FstCLM.contDiff.contDiffAt
  have hdir : ContDiffAt ℝ ∞ (fun q : Euc4 => childATap_unitDir φ (euc4FstCLM q)) z :=
    (contDiffAt_childATap_unitDir φ hx_ne).comp z euc4FstCLM.contDiff.contDiffAt
  have hw := (contDiff_childATap_wShrink τ s ε_t1 sgn σ_tiny).contDiffAt.comp z (hnorm.prodMk euc4SndCLM.contDiff.contDiffAt)
  have ht := (contDiff_childATap_tProf ε_s ε_t0).contDiffAt.comp z (hnorm.prodMk euc4SndCLM.contDiff.contDiffAt)
  have hcol := (contDiffOn_childATap_H_col tr).contDiffAt ((isOpen_childATap_H_colDom tr).mem_nhds hz.2.2.2)
  exact (hcol.comp z ((hdir.prodMk hw).prodMk ht)).contDiffWithinAt

lemma contDiffOn_childATap_P_tiny (τ φ s ε_t1 : ℝ) (sgn : Bool) (σ_tiny c_Lam : ℝ) :
    ContDiffOn ℝ ∞ (childATap_P_tiny τ φ s ε_t1 sgn σ_tiny c_Lam) {z : Euc4 | 1 / 2 < ‖euc4FstCLM z‖} := by
  intro z hz
  have hx_ne : euc4FstCLM z ≠ 0 := norm_pos_iff.mp (by have h : (1 / 2 : ℝ) < ‖euc4FstCLM z‖ := hz; linarith)
  have hnorm : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖euc4FstCLM q‖) z :=
    (childATap_contDiffAt_norm_euc2 hx_ne).comp z euc4FstCLM.contDiff.contDiffAt
  have hdir : ContDiffAt ℝ ∞ (fun q : Euc4 => childATap_unitDir φ (euc4FstCLM q)) z :=
    (contDiffAt_childATap_unitDir φ hx_ne).comp z euc4FstCLM.contDiff.contDiffAt
  have hw := (contDiff_childATap_wShrink τ s ε_t1 sgn σ_tiny).contDiffAt.comp z (hnorm.prodMk euc4SndCLM.contDiff.contDiffAt)
  have hsc : ContDiffAt ℝ ∞ (fun q : Euc4 => 1 - c_Lam * (61 / 64 - ‖euc4FstCLM q‖)) z :=
    contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.sub hnorm))
  exact (contDiff_euc2ProdToEuc4.contDiffAt.comp z ((hsc.smul hdir).prodMk hw)).contDiffWithinAt

omit [SecondCountableTopology M] in
lemma contDiffOn_childATap_Q_out
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (σ_tiny c_Lam : ℝ) :
    ContDiffOn ℝ ∞ (childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam)
      (childATap_Q_outDom tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny) := by
  intro z hz
  have hx_ne : euc4FstCLM z ≠ 0 := norm_pos_iff.mp (by linarith [hz.1])
  have hβ : ContDiffAt ℝ ∞ (fun q : Euc4 => childATap_beta ‖euc4FstCLM q‖) z :=
    contDiff_childATap_beta.contDiffAt.comp z
      ((childATap_contDiffAt_norm_euc2 hx_ne).comp z euc4FstCLM.contDiff.contDiffAt)
  have hH : ContDiffAt ℝ ∞ (childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny) z :=
    (contDiffOn_childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny).contDiffAt
      ((isOpen_childATap_Q_outDom tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny).mem_nhds hz)
  have hP : ContDiffAt ℝ ∞ (childATap_P_tiny τ φ s ε_t1 sgn σ_tiny c_Lam) z :=
    (contDiffOn_childATap_P_tiny τ φ s ε_t1 sgn σ_tiny c_Lam).contDiffAt
      ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hz.1)
  exact (((contDiffAt_const.sub hβ).smul hH).add (hβ.smul hP)).contDiffWithinAt

omit [SecondCountableTopology M] in
lemma childATap_Q_out_mem_dom
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    {tr : S2BCollarTransition G V_inj C_opp (!isB)}
    (cb : ChildATapCollarBounds tr)
    {τ φ s ε_s ε_t0 ε_t1 σ_tiny : ℝ} {sgn : Bool}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64)
    (hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1)
    (ht_δH : ε_s + 4 * ε_t0 ≤ cb.δ_H)
    {z : Euc4} (hz1 : 1 / 2 < ‖euc4FstCLM z‖) (hz2 : ‖euc4FstCLM z‖ ≤ 1) (hz3 : ‖euc4SndCLM z‖ ≤ 1) :
    z ∈ childATap_Q_outDom tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny := by
  have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
  have htb := childATap_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hz2 (euc4SndCLM z)
  have hw := childATap_wShrink_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn hσ0 hσ1 ‖euc4FstCLM z‖ hz3
  refine ⟨hz1, by linarith, by linarith, ?_⟩
  exact cb.hV_mem (norm_childATap_unitDir φ (norm_pos_iff.mp (by linarith)))
    (by linarith) (by linarith [hp.hεs0]) (htb.2.trans ht_δH)

omit [SecondCountableTopology M] in
lemma childATap_Q_out_at_attaching
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (σ_tiny c_Lam : ℝ) (p : attachingRegion) :
    childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam (handleToEuc4 p.1) =
      tr.H_inv (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p)) := by
  have hx : euc4FstCLM (handleToEuc4 p.1) = p.1.1.1 := childATap_fst_euc2Prod_eq _ _
  have hy : euc4SndCLM (handleToEuc4 p.1) = p.1.2.1 := childATap_snd_euc2Prod_eq _ _
  have hxn : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  unfold childATap_Q_out childATap_H_entry childATap_H_col childATap_unitDir
  rw [hx, hy, hxn, childATap_beta_eq_zero (by norm_num), sub_zero, one_smul, zero_smul, add_zero,
    inv_one, one_smul, childATap_wShrink_eq_wIn (by norm_num), childATap_tProf_at_one,
    childA_shellPinched_at_basisA_eq_collarOutPt]

omit [SecondCountableTopology M] in
lemma childATap_Q_out_eq_P_tiny
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (σ_tiny c_Lam : ℝ) {z : Euc4}
    (hr : ‖euc4FstCLM z‖ ≤ 233 / 256) :
    childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam z =
      childATap_P_tiny τ φ s ε_t1 sgn σ_tiny c_Lam z := by
  unfold childATap_Q_out; rw [childATap_beta_eq_one hr, sub_self, zero_smul, one_smul, zero_add]

omit [SecondCountableTopology M] in
lemma childATap_Q_out_eq_H_entry
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (σ_tiny c_Lam : ℝ) {z : Euc4}
    (hr : 236 / 256 ≤ ‖euc4FstCLM z‖) :
    childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam z =
      childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny z := by
  unfold childATap_Q_out; rw [childATap_beta_eq_zero hr, sub_zero, one_smul, zero_smul, add_zero]

omit [SecondCountableTopology M] in
lemma childATap_Q_out_eq_PhiBlend_of_le_244
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (σ_tiny c_Lam : ℝ) {z : Euc4}
    (hr : ‖euc4FstCLM z‖ ≤ 244 / 256) :
    childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam z =
      childATap_PhiBlend tr ε_s ε_t0 c_Lam ‖euc4FstCLM z‖
        (childATap_unitDir φ (euc4FstCLM z))
        (WithLp.toLp 2 ![8 * τ, 8 * s] + σ_tiny • childATap_wInOff ε_t1 sgn (euc4SndCLM z)) := by
  unfold childATap_Q_out childATap_PhiBlend childATap_H_entry childATap_P_tiny
  rw [childATap_wShrink_eq_tiny hr, childATap_tProf_indep_y (by linarith) (euc4SndCLM z),
    childATap_tProf_indep_y (by linarith) 0]

omit [SecondCountableTopology M] in
lemma childATap_Q_out_eq_PhiBlend_at_zero_y
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (σ_tiny c_Lam : ℝ) (u : Euc 2) :
    childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam (euc2ProdToEuc4 (u, 0)) =
      childATap_PhiBlend tr ε_s ε_t0 c_Lam ‖u‖ (childATap_unitDir φ u) (WithLp.toLp 2 ![8 * τ, 8 * s]) := by
  unfold childATap_Q_out childATap_PhiBlend childATap_H_entry childATap_P_tiny
  rw [childATap_fst_euc2Prod_eq, childATap_snd_euc2Prod_eq, childATap_wShrink_at_zero_y]

/-! ## Section 2: Radial/Normal Bounds & Own-Shell Disjointness -/

omit [SecondCountableTopology M] in
lemma childATap_Q_out_bounds
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    {tr : S2BCollarTransition G V_inj C_opp (!isB)}
    (cb : ChildATapCollarBounds tr)
    {τ φ s ε_s ε_t0 ε_t1 σ_tiny c_Lam r_near : ℝ} {sgn : Bool}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64)
    (hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1)
    (hc0 : 0 < c_Lam) (hc_half : c_Lam ≤ 1 / 2) (hc_rn : c_Lam ≤ 1 - r_near)
    (ht_δH : ε_s + 4 * ε_t0 ≤ cb.δ_H)
    (ht_cLam : cb.M_H * (ε_s + 4 * ε_t0) ≤ c_Lam / 64)
    {z : Euc4} (hz1 : 29 / 32 ≤ ‖euc4FstCLM z‖) (hz2 : ‖euc4FstCLM z‖ ≤ 1) (hz3 : ‖euc4SndCLM z‖ ≤ 1) :
    let q := childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam z
    r_near < ‖euc4FstCLM q‖ ∧
    ‖euc4FstCLM q‖ < 1 ∧
    (‖euc4FstCLM z‖ ≤ 236 / 256 →
      ‖euc4FstCLM q‖ ≤ max (1 - (cb.a_min / 2) * ((15 / 16 : ℝ) * ε_s)) (1 - c_Lam / 32)) ∧
    ‖euc4SndCLM q - childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z)‖ ≤
      cb.M_H * (ε_s + 4 * ε_t0) := by
  intro q
  have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
  set r := ‖euc4FstCLM z‖
  set θ' := childATap_unitDir φ (euc4FstCLM z)
  set ws := childATap_wShrink τ s ε_t1 sgn σ_tiny r (euc4SndCLM z)
  set tz := childATap_tProf ε_s ε_t0 r (euc4SndCLM z)
  have hθ' : ‖θ'‖ = 1 := norm_childATap_unitDir φ (norm_pos_iff.mp (by linarith))
  have hws : ‖ws‖ ≤ 15 / 16 :=
    (childATap_wShrink_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn hσ0 hσ1 r hz3).le.trans (by norm_num)
  have htb := childATap_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hz2 (euc4SndCLM z)
  have ht0 : 0 ≤ tz := by linarith [hp.hεs0]
  have ht1 : tz ≤ cb.δ_H := htb.2.trans ht_δH
  have hβ := childATap_beta_bounds r
  have hH_dist := cb.hDist_le hθ' hws ht0 ht1
  have hH_fst_hi : ‖euc4FstCLM (childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny z)‖ ≤
      1 - (cb.a_min / 2) * ((15 / 16 : ℝ) * ε_s) :=
    (cb.hFst_norm_le hθ' hws ht0 ht1).trans (by nlinarith [cb.ha_pos])
  have hH_inner : 1 - c_Lam / 64 ≤ ⟪θ', euc4FstCLM (childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny z)⟫ := by
    have hdiff : |⟪θ', euc4FstCLM (childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny z) - θ'⟫| ≤ c_Lam / 64 := by
      have hcs := abs_real_inner_le_norm θ' (euc4FstCLM (childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny z) - θ')
      rw [hθ', one_mul] at hcs
      have h1 : euc4FstCLM (childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny z) - θ' =
          euc4FstCLM (childATap_H_col tr ((θ', ws), tz) - euc2ProdToEuc4 (θ', ws)) := by
        rw [map_sub, childATap_fst_euc2Prod_eq]; rfl
      rw [h1] at hcs ⊢
      have h2 := hcs.trans ((childATap_norm_fst_le _).trans hH_dist)
      have h3 : cb.M_H * tz ≤ cb.M_H * (ε_s + 4 * ε_t0) := mul_le_mul_of_nonneg_left htb.2 (by linarith [cb.hM_ge1])
      linarith only [h2, h3, ht_cLam]
    have hsplit : ⟪θ', euc4FstCLM (childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny z)⟫ =
        1 + ⟪θ', euc4FstCLM (childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny z) - θ'⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hθ', one_pow]; ring
    linarith [(abs_le.mp hdiff).1]
  have hP_fst : euc4FstCLM (childATap_P_tiny τ φ s ε_t1 sgn σ_tiny c_Lam z) =
      (1 - c_Lam * (61 / 64 - r)) • θ' := childATap_fst_euc2Prod_eq _ _
  have hP_snd : euc4SndCLM (childATap_P_tiny τ φ s ε_t1 sgn σ_tiny c_Lam z) = ws :=
    childATap_snd_euc2Prod_eq _ _
  have hq_fst : euc4FstCLM q =
      (1 - childATap_beta r) • euc4FstCLM (childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny z) +
        childATap_beta r • ((1 - c_Lam * (61 / 64 - r)) • θ') := by
    change euc4FstCLM ((1 - childATap_beta r) • _ + childATap_beta r • _) = _
    rw [map_add, map_smul, map_smul, hP_fst]
  have hle_max_of : r ≤ 236 / 256 →
      ‖euc4FstCLM q‖ ≤ max (1 - (cb.a_min / 2) * ((15 / 16 : ℝ) * ε_s)) (1 - c_Lam / 32) := fun hr236 => by
    have hlin_pos : 0 ≤ 1 - c_Lam * (61 / 64 - r) := by nlinarith
    have hlin_hi : 1 - c_Lam * (61 / 64 - r) ≤ 1 - c_Lam / 32 := by nlinarith
    have htri : ‖euc4FstCLM q‖ ≤
        (1 - childATap_beta r) * ‖euc4FstCLM (childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny z)‖ +
          childATap_beta r * (1 - c_Lam * (61 / 64 - r)) := by
      rw [hq_fst]
      calc ‖(1 - childATap_beta r) • euc4FstCLM (childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny z) +
              childATap_beta r • ((1 - c_Lam * (61 / 64 - r)) • θ')‖
          ≤ ‖(1 - childATap_beta r) • euc4FstCLM (childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny z)‖ +
              ‖childATap_beta r • ((1 - c_Lam * (61 / 64 - r)) • θ')‖ := norm_add_le _ _
        _ = (1 - childATap_beta r) * ‖euc4FstCLM (childATap_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny z)‖ +
              childATap_beta r * (1 - c_Lam * (61 / 64 - r)) := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg hβ.1, Real.norm_of_nonneg hlin_pos, hθ', mul_one]
    nlinarith [le_max_left (1 - (cb.a_min / 2) * ((15 / 16 : ℝ) * ε_s)) (1 - c_Lam / 32),
      le_max_right (1 - (cb.a_min / 2) * ((15 / 16 : ℝ) * ε_s)) (1 - c_Lam / 32)]
  refine ⟨?_, ?_, hle_max_of, ?_⟩
  · have hinner_q : 1 - (3 / 64 : ℝ) * c_Lam ≤ ⟪θ', euc4FstCLM q⟫ := by
      rw [hq_fst, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hθ', one_pow, mul_one]
      have hlin : 1 - (3 / 64 : ℝ) * c_Lam ≤ 1 - c_Lam * (61 / 64 - r) := by nlinarith
      nlinarith
    have hcs := le_trans (le_abs_self _) (abs_real_inner_le_norm θ' (euc4FstCLM q))
    rw [hθ', one_mul] at hcs; linarith
  · by_cases hr236 : 236 / 256 ≤ r
    · have hEq := childATap_Q_out_eq_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam hr236
      change ‖euc4FstCLM (childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam z)‖ < 1
      rw [hEq]; nlinarith [cb.ha_pos, hp.hεs0]
    · exact (hle_max_of (le_of_not_ge hr236)).trans_lt
        (max_lt (by nlinarith [cb.ha_pos, hp.hεs0]) (by linarith))
  · have hEq : euc4SndCLM q - ws =
        (1 - childATap_beta r) • euc4SndCLM (childATap_H_col tr ((θ', ws), tz) - euc2ProdToEuc4 (θ', ws)) := by
      change euc4SndCLM ((1 - childATap_beta r) • childATap_H_col tr ((θ', ws), tz) +
        childATap_beta r • childATap_P_tiny τ φ s ε_t1 sgn σ_tiny c_Lam z) - ws = _
      rw [map_add, map_smul, map_smul, hP_snd, map_sub, childATap_snd_euc2Prod_eq, smul_sub, sub_smul,
        one_smul, sub_smul, one_smul]; abel
    rw [hEq, norm_smul, Real.norm_of_nonneg (by linarith)]
    have h1 : ‖euc4SndCLM (childATap_H_col tr ((θ', ws), tz) - euc2ProdToEuc4 (θ', ws))‖ ≤ cb.M_H * (ε_s + 4 * ε_t0) :=
      (childATap_norm_snd_le _).trans (hH_dist.trans (mul_le_mul_of_nonneg_left htb.2 (by linarith [cb.hM_ge1])))
    nlinarith only [hβ.1, hβ.2, h1, norm_nonneg (euc4SndCLM (childATap_H_col tr ((θ', ws), tz) - euc2ProdToEuc4 (θ', ws)))]

omit [SecondCountableTopology M] in
/-- Own-shell disjointness on `{236/256 ≤ ‖u‖ < 1, ‖y‖ ≤ 1}` (plus exact `torusThickInvV` norm). -/
lemma childATap_Q_out_shell_disj
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    {tr : S2BCollarTransition G V_inj C_opp (!isB)}
    (cb : ChildATapCollarBounds tr)
    {τ φ s ε_s ε_t0 ε_t1 σ_tiny c_Lam : ℝ} {sgn : Bool}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64)
    (hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1)
    (ht_δH : ε_s + 4 * ε_t0 ≤ cb.δ_H)
    {z : Euc4} (hz1 : 236 / 256 ≤ ‖euc4FstCLM z‖) (hz2 : ‖euc4FstCLM z‖ < 1) (hz3 : ‖euc4SndCLM z‖ ≤ 1) :
    let q := childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam z
    q ∈ tr.W_col ∧
    1 + (15 / 16 : ℝ) * ε_s < ‖torusThickInvV (tr.H q)‖ ∧
    ‖torusThickInvV (tr.H q)‖ < 1 + (25 / 16 : ℝ) * ε_s ∧
    tr.H q ∉ s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D := by
  intro q
  have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
  set r := ‖euc4FstCLM z‖; set y := euc4SndCLM z
  set θ' := childATap_unitDir φ (euc4FstCLM z)
  set ws := childATap_wShrink τ s ε_t1 sgn σ_tiny r y
  set tz := childATap_tProf ε_s ε_t0 r y
  have hθ' : ‖θ'‖ = 1 := norm_childATap_unitDir φ (norm_pos_iff.mp (by linarith))
  have hws : ‖ws‖ ≤ 15 / 16 :=
    (childATap_wShrink_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn hσ0 hσ1 r hz3).le.trans (by norm_num)
  have htb := childATap_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hz2.le y
  have hts := childATap_tProf_strict_bounds hp.hεs0 hp.hεt0_pos hεt0_le hz2 y
  have hV : s2bCollarOutPt (!isB) θ' ws tz ∈ tr.V_col :=
    cb.hV_mem hθ' hws (by linarith [hp.hεs0]) (htb.2.trans ht_δH)
  have hq_eq : q = tr.H_inv (s2bCollarOutPt (!isB) θ' ws tz) :=
    childATap_Q_out_eq_H_entry tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam hz1
  have hHq : tr.H q = s2bCollarOutPt (!isB) θ' ws tz := by rw [hq_eq, tr.hH_right _ hV]
  have h1t : 0 < 1 + tz := by linarith [hp.hεs0]
  have ht_half : tz < 1 / 2 := (htb.2.trans ht_δH).trans_lt (by linarith [cb.hδ_le])
  have hha_n : ‖rotAngle2D ((1 / 8 : ℝ) * ws 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hQ_thick : ‖torusThickInvV (tr.H q)‖ = 1 + tz ∧
      (if !isB then torusThickInvTheta (tr.H q) else torusThickInvPhi (tr.H q)) =
        rotAngle2D ((1 / 8 : ℝ) * ws 0) torusAntiE0 := by
    rw [hHq]
    cases isB
    · simp only [s2bCollarOutPt, Bool.not_false, ↓reduceIte]
      set vv := (1 + tz) • rotAngle2D ((1 / 8 : ℝ) * ws 1) torusAntiE0
      have hvn : ‖vv‖ = 1 + tz := by rw [norm_smul, Real.norm_of_nonneg h1t.le, norm_rotAngle2D, norm_torusAntiE0, mul_one]
      obtain ⟨hTh, _, hV', _⟩ := torusThickInv_leftInverse_open hha_n hθ'
        (((childATap_abs_coord_le_norm vv 0).trans_eq hvn).trans_lt (by linarith))
        (((childATap_abs_coord_le_norm vv 1).trans_eq hvn).trans_lt (by linarith))
      exact ⟨by rw [hV', hvn], hTh⟩
    · simp only [s2bCollarOutPt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set vv := (1 + tz) • rotAngle2D ((1 / 8 : ℝ) * ws 1) torusBaseE0
      have hvn : ‖vv‖ = 1 + tz := by rw [norm_smul, Real.norm_of_nonneg h1t.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
      obtain ⟨_, hPh, hV', _⟩ := torusThickInv_leftInverse_open hθ' hha_n
        (((childATap_abs_coord_le_norm vv 0).trans_eq hvn).trans_lt (by linarith))
        (((childATap_abs_coord_le_norm vv 1).trans_eq hvn).trans_lt (by linarith))
      exact ⟨by rw [hV', hvn], hPh⟩
  refine ⟨by rw [hq_eq]; exact tr.hHinv_mapsTo hV, by linarith, by linarith, ?_⟩
  rintro ⟨_, ⟨θ_w, φ_w, v_w, hθw, hφw, hvw_n, rfl⟩, hEq_sh⟩
  have hvw0 : |v_w 0| < 2 := ((childATap_abs_coord_le_norm v_w 0).trans hvw_n).trans_lt (by norm_num)
  have hvw1 : |v_w 1| < 2 := ((childATap_abs_coord_le_norm v_w 1).trans hvw_n).trans_lt (by norm_num)
  set wv := tgReflY2D (!sgn) v_w
  have hwv_n : ‖wv‖ ≤ 1 := by
    have hsq : ‖wv‖ ^ 2 = ‖v_w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : wv 0 = v_w 0 := rfl; have h1 : wv 1 = if !sgn then v_w 1 else -v_w 1 := rfl
      rw [h0, h1]; split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg wv, norm_nonneg v_w]
  have hwv0_abs : |wv 0| ≤ 1 := (childATap_abs_coord_le_norm wv 0).trans hwv_n
  have hwv1_abs : |wv 1| ≤ 1 := (childATap_abs_coord_le_norm wv 1).trans hwv_n
  have hrad_sh := hp.rad_bounds (w0 := wv 0) (by linarith)
  have hSh_thick :
      ‖torusThickInvV (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ_w φ_w v_w))‖ =
        1 + ε_s + ε_t0 * wv 0 ∧
      (if !isB then torusThickInvTheta (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ_w φ_w v_w))
       else torusThickInvPhi (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ_w φ_w v_w))) =
        rotAngle2D (τ + ε_t1 * wv 1) torusAntiE0 := by
    unfold s2bShellPinched; rw [s2bPinchTorus_on_thick hvw1]
    have hφp : ‖s2bPinch2D φ_w‖ = 1 := by rw [norm_s2bPinch2D, hφw]
    have ha_n : ‖rotAngle2D (τ + ε_t1 * wv 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    have hb_n : ‖rotAngle2D φ (-θ_w)‖ = 1 := by rw [norm_rotAngle2D, norm_neg, hθw]
    have hc_n : ‖rotAngle2D s (s2bPinch2D φ_w)‖ = 1 := by rw [norm_rotAngle2D, hφp]
    cases isB
    · simp only [Bool.not_false, ↓reduceIte]
      change ‖torusThickInvV (s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn _)‖ = _ ∧
        torusThickInvTheta (s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn _) = _
      rw [s2bShellMidA_on_thick _ _ _ _ _ _ sgn hθw hφp hvw0 hvw1]
      set vs := (1 + ε_s + ε_t0 * wv 0) • rotAngle2D s (s2bPinch2D φ_w)
      have hvn : ‖vs‖ = 1 + ε_s + ε_t0 * wv 0 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hrad_sh.1]), hc_n, mul_one]
      obtain ⟨hTh, _, hV', _⟩ := torusThickInv_leftInverse_open ha_n hb_n
        (((childATap_abs_coord_le_norm vs 0).trans_eq hvn).trans_lt (by linarith [hrad_sh.2.2]))
        (((childATap_abs_coord_le_norm vs 1).trans_eq hvn).trans_lt (by linarith [hrad_sh.2.2]))
      exact ⟨by rw [hV', hvn], hTh⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change ‖torusThickInvV (s2bShellMidB τ φ s ε_s ε_t0 ε_t1 sgn _)‖ = _ ∧
        torusThickInvPhi (s2bShellMidB τ φ s ε_s ε_t0 ε_t1 sgn _) = _
      rw [s2bShellMidB_on_thick _ _ _ _ _ _ sgn hθw hφp hvw0 hvw1]
      set vs := (-(1 + ε_s + ε_t0 * wv 0)) • rotAngle2D s (s2bPinch2D φ_w)
      have hvn : ‖vs‖ = 1 + ε_s + ε_t0 * wv 0 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [hrad_sh.1]), hc_n, mul_one]
      obtain ⟨_, hPh, hV', _⟩ := torusThickInv_leftInverse_open hb_n ha_n
        (((childATap_abs_coord_le_norm vs 0).trans_eq hvn).trans_lt (by linarith [hrad_sh.2.2]))
        (((childATap_abs_coord_le_norm vs 1).trans_eq hvn).trans_lt (by linarith [hrad_sh.2.2]))
      exact ⟨by rw [hV', hvn], hPh⟩
  have htz_eq : tz = ε_s + ε_t0 * wv 0 := by
    have := congrArg (fun p => ‖torusThickInvV p‖) hEq_sh
    rw [hSh_thick.1, hQ_thick.1] at this; linarith
  by_cases hr248 : r ≤ 248 / 256
  · have hmid := childATap_tProf_gt_mid (ε_s := ε_s) hp.hεt0_pos hr248 y
    nlinarith [(abs_le.mp hwv0_abs).2, hp.hεt0_pos]
  · push Not at hr248
    have hws_eq : ws = childA_wIn τ s ε_t1 sgn y := childATap_wShrink_eq_wIn hr248.le y
    have hrot_eq : rotAngle2D (τ + ε_t1 * wv 1) torusAntiE0 =
        rotAngle2D ((1 / 8 : ℝ) * ws 0) torusAntiE0 := by rw [← hSh_thick.2, ← hQ_thick.2, hEq_sh]
    have hsin_eq : Real.sin (τ + ε_t1 * wv 1) = Real.sin ((1 / 8 : ℝ) * ws 0) := by
      have h1 := congrArg (fun v : Euc 2 => v 1) hrot_eq
      rw [rotAngle2D_torusAntiE0, rotAngle2D_torusAntiE0] at h1
      change -Real.sin (τ + ε_t1 * wv 1) = -Real.sin ((1 / 8 : ℝ) * ws 0) at h1; linarith
    have ha1 : |τ + ε_t1 * wv 1| < Real.pi / 2 := by
      have h1 : |τ + ε_t1 * wv 1| ≤ |τ| + |ε_t1 * wv 1| := abs_add_le _ _
      rw [abs_mul, abs_of_pos hp.hεt1_pos] at h1
      linarith [Real.two_le_pi, mul_le_mul_of_nonneg_left hwv1_abs hp.hεt1_pos.le]
    have ha2 : |(1 / 8 : ℝ) * ws 0| < Real.pi / 2 := by
      have h0 : |ws 0| ≤ 15 / 16 := (childATap_abs_coord_le_norm ws 0).trans hws
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith [Real.two_le_pi]
    have hang_eq : τ + ε_t1 * wv 1 = (1 / 8 : ℝ) * ws 0 :=
      Real.injOn_sin ⟨by linarith [(abs_lt.mp ha1).1], by linarith [(abs_lt.mp ha1).2]⟩
        ⟨by linarith [(abs_lt.mp ha2).1], by linarith [(abs_lt.mp ha2).2]⟩ hsin_eq
    rw [hws_eq, childA_wIn_apply0] at hang_eq
    have hwv1_eq : wv 1 = if !sgn then Real.sin ((1 / 8 : ℝ) * y 1) else -Real.sin ((1 / 8 : ℝ) * y 1) :=
      mul_left_cancel₀ hp.hεt1_pos.ne' (by linarith)
    have hwv1_sq : wv 1 ^ 2 = Real.sin ((1 / 8 : ℝ) * y 1) ^ 2 := by rw [hwv1_eq]; split_ifs <;> ring
    have hwv0_sq : wv 0 ^ 2 ≤ Real.cos ((1 / 8 : ℝ) * y 1) ^ 2 := by
      have hnsq : wv 0 ^ 2 + wv 1 ^ 2 ≤ 1 := by
        have h := EuclideanSpace.norm_sq_eq wv; rw [Fin.sum_univ_two] at h
        simp only [Real.norm_eq_abs, sq_abs] at h
        have h1 : ‖wv‖ ^ 2 ≤ 1 := by nlinarith only [hwv_n, norm_nonneg wv]
        linarith only [h, h1]
      linarith only [hnsq, hwv1_sq, Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * y 1)]
    have hcos_pos : 0 < Real.cos ((1 / 8 : ℝ) * y 1) := by
      have hy1 : |y 1| ≤ 1 := (childATap_abs_coord_le_norm y 1).trans hz3
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith only [(abs_le.mp hy1).1, Real.two_le_pi],
        by linarith only [(abs_le.mp hy1).2, Real.two_le_pi]⟩
    have hwv0_le : wv 0 ≤ Real.cos ((1 / 8 : ℝ) * y 1) := by nlinarith only [hwv0_sq, hcos_pos]
    have hgt := childATap_tProf_gt_t0 (ε_s := ε_s) hp.hεt0_pos hz2 y
    unfold childA_t0 at hgt; nlinarith only [htz_eq, hwv0_le, hgt, hp.hεt0_pos]

end ChildATapOuterBlendDefs

#print axioms Poincare4DModern.Core.contDiffOn_childATap_Q_out
#print axioms Poincare4DModern.Core.childATap_Q_out_bounds
#print axioms Poincare4DModern.Core.childATap_Q_out_shell_disj

end Poincare4DModern.Core
