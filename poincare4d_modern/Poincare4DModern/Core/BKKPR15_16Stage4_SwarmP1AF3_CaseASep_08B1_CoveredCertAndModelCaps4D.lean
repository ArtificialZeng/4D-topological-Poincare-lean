import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A_WallCertParityExclusion4D

/-!
# CaseASep Module 08B1: Covered Wall-Crossing Certificate & Explicit `Euc4` Even-Intersection Model Caps
(`BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08B1_CoveredCertAndModelCaps4D`)

1. Defines `CaseASepCoveredWallCrossingCert b₁ b₂ Z_open`: lifts `Z_open`-clear caps to a covering
   space `W_cov → M` carrying a continuous map `embed : W_cov → Euc2 × Euc2` (`embed w₁ = embed w₂ →
   proj w₁ = proj w₂`), and proves `caseASep_coveredWallCrossing_caps_intersect`: EVERY pair of
   `Z_open`-clear caps on `(b₁, b₂)` MUST intersect.
2. Constructs explicit polynomial+trig smooth embedded caps `caseASep08B_C0`, `caseASep08B_C1` in
   `Euc4` with closed wall `caseASep08B_Zopen := {z | 1 ≤ (‖fst z‖ - 2)² + ‖snd z‖²}` (exterior of
   open `S¹ × int(B³)`), intersecting transversely in **EXACTLY TWO** points (`u = v = 0` and
   `u = (u_*, 0), v = (-u_*, 0)` where `u_* = (-3 + √21) / 2 ∈ (0, 1)`), proving:
   `IsEmpty (Sub25BInjGlobalWallCrossingCert caseASep08B_b0 caseASep08B_b1 caseASep08B_Zopen)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section CoveredWallCrossingCert

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Covered Wall-Crossing Certificate (`CaseASepCoveredWallCrossingCert`)**:
Unlike uncovered `Sub25BInjGlobalWallCrossingCert` (which forces `Odd S.ncard` and is PROVABLY EMPTY
on every even-cardinality / `λ_M = 0` transverse cap pair by `CaseASep_08A`), lifting `Z_open`-clear
caps to a covering space `W_cov → M` detects a nonzero linking coefficient in a cover (surviving
even intersection counts!). -/
structure CaseASepCoveredWallCrossingCert
    {K : Set M} (b₁ b₂ : FramedDiskBoundary M K) (Z_open : Set M) where
  W_cov : Type
  instTop : TopologicalSpace W_cov
  proj : W_cov → M
  hProj_cont : @Continuous W_cov M instTop _ proj
  embed : W_cov → Euc2 × Euc2
  hEmbed_cont : @Continuous W_cov (Euc2 × Euc2) instTop _ embed
  hEmbed_proj : ∀ w₁ w₂ : W_cov, embed w₁ = embed w₂ → proj w₁ = proj w₂
  hLift1 : ∀ C₁ : SmoothCap4D b₁,
    (∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C₁.disc.core u ∉ Z_open) →
    ∃ f₁ : @ContinuousMap ClosedD2 W_cov _ instTop,
      (∀ u : ClosedD2, proj (f₁ u) = C₁.disc.core u) ∧
      (∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → embed (f₁ u) = (u.1, 0))
  hLift2 : ∀ C₂ : SmoothCap4D b₂,
    (∀ v : ClosedD2, (v : Euc 2) ∈ OpenD2 → C₂.disc.core v ∉ Z_open) →
    ∃ f₂ : @ContinuousMap ClosedD2 W_cov _ instTop,
      (∀ v : ClosedD2, proj (f₂ v) = C₂.disc.core v) ∧
      (∀ v : ClosedD2, ‖(v : Euc 2)‖ = 1 → embed (f₂ v) = (0, v.1))
  hWall : ∀ w : W_cov, proj w ∉ Z_open → ‖(embed w).1‖ < 1 ∧ ‖(embed w).2‖ < 1

/-- Any `CaseASepCoveredWallCrossingCert` forces EVERY pair of `Z_open`-clear caps to intersect. -/
theorem caseASep_coveredWallCrossing_caps_intersect
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K} {Z_open : Set M}
    (H : CaseASepCoveredWallCrossingCert b₁ b₂ Z_open)
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (h1 : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C₁.disc.core u ∉ Z_open)
    (h2 : ∀ v : ClosedD2, (v : Euc 2) ∈ OpenD2 → C₂.disc.core v ∉ Z_open) :
    ∃ u v : ClosedD2, C₁.disc.core u = C₂.disc.core v := by
  let _ : TopologicalSpace H.W_cov := H.instTop
  obtain ⟨f₁, hf₁_proj, hf₁_bdy⟩ := H.hLift1 C₁ h1
  obtain ⟨f₂, hf₂_proj, hf₂_bdy⟩ := H.hLift2 C₂ h2
  let f : C(ClosedD2, Euc2 × Euc2) := ⟨fun u => H.embed (f₁ u), H.hEmbed_cont.comp f₁.continuous⟩
  let g : C(ClosedD2, Euc2 × Euc2) := ⟨fun v => H.embed (f₂ v), H.hEmbed_cont.comp f₂.continuous⟩
  have hf_small : ∀ u : ClosedD2, ‖(f u).2‖ < 1 := fun u => by
    by_cases hu : ‖(u : Euc 2)‖ < 1
    · exact (H.hWall (f₁ u) (by rw [hf₁_proj]; exact h1 u (mem_ball_zero_iff.mpr hu))).2
    · have h1u : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt hu)
      change ‖(H.embed (f₁ u)).2‖ < 1; rw [hf₁_bdy u h1u]; simp
  have hg_small : ∀ v : ClosedD2, ‖(g v).1‖ < 1 := fun v => by
    by_cases hv : ‖(v : Euc 2)‖ < 1
    · exact (H.hWall (f₂ v) (by rw [hf₂_proj]; exact h2 v (mem_ball_zero_iff.mpr hv))).1
    · have h1v : ‖(v : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (le_of_not_gt hv)
      change ‖(H.embed (f₂ v)).1‖ < 1; rw [hf₂_bdy v h1v]; simp
  by_contra hDisj; push Not at hDisj
  have hNoHit : ∀ z : stdSphere 4, caseASep08A_sphereExt f g z ≠ northPole 4 := by
    intro z hz
    by_cases hs : z = southPole 4
    · subst hs
      rw [caseASep08A_sphereExt_southPole] at hz; exact (northPole_ne_southPole 4) hz.symm
    · let x := stereoFwd 4 ⟨z, hs⟩
      have hzx : stereoInv 4 x = z := stereoInv_stereoFwd 4 ⟨z, hs⟩
      rw [← hzx, caseASep08A_sphereExt_eq_stereoInv, ← stereoInv_zero 4] at hz
      have h0 : caseASep08A_extMap f g x = 0 := by
        have h1s : (⟨stereoInv 4 (caseASep08A_extMap f g x), stereoInv_ne_southPole 4 _⟩ :
            {q : stdSphere 4 // q ≠ southPole 4}) =
            ⟨stereoInv 4 0, stereoInv_ne_southPole 4 0⟩ := Subtype.ext hz
        simpa [stereoFwd_stereoInv] using congrArg (stereoFwd 4) h1s
      by_cases hbox : 1 ≤ caseASep08A_boxRad x
      · exact caseASep08A_extMap_ne_zero_of_boxRad_ge_one f g hf₁_bdy hf₂_bdy hf_small hg_small hbox h0
      · push Not at hbox
        let u : ClosedD2 := ⟨euc4FstCLM x, mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hbox.le)⟩
        let v : ClosedD2 := ⟨euc4SndCLM x, mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hbox.le)⟩
        have hx : x = euc2ProdToEuc4 (u.1, v.1) := (euc2ProdToEuc4_euc4ToEuc2Prod x).symm
        rw [hx, caseASep08A_extMap_on_box] at h0
        have hf1 : (f u).1 = (g v).1 := sub_eq_zero.mp (by
          have h1 := congrArg euc4FstCLM h0; rw [map_zero] at h1; simpa [euc4FstCLM] using h1)
        have hf2 : (f u).2 = (g v).2 := sub_eq_zero.mp (by
          have h2 := congrArg euc4SndCLM h0; rw [map_zero] at h2; simpa [euc4SndCLM] using h2)
        have hEq : H.embed (f₁ u) = H.embed (f₂ v) := Prod.ext hf1 hf2
        exact hDisj u v (by rw [← hf₁_proj u, ← hf₂_proj v]; exact H.hEmbed_proj _ _ hEq)
  have hdeg0 : sphereDegree 4 (by decide) (caseASep08A_sphereExt f g) = 0 := by
    have hSum := sphereDegree_eq_sum_localDegrees 4 (by decide) (caseASep08A_sphereExt f g)
      (northPole 4) Empty.elim Empty.elim (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
      (by ext z; simp [hNoHit z])
    simpa using hSum
  have hdeg1 := caseASep08A_sphereExt_degree_one f g
  omega

end CoveredWallCrossingCert

section Euc4EvenModelCaps

/-- Closed exterior of open `S¹ × int(B³)` in `Euc4`. -/
def caseASep08B_Zopen : Set Euc4 :=
  {z : Euc4 | 1 ≤ (‖euc4FstCLM z‖ - 2) ^ 2 + ‖euc4SndCLM z‖ ^ 2}

/-- Universal-cover projection `ℝ × ℝ × ℝ × ℝ → Euc4` onto `S¹ × B³` (period `2` in `s`). -/
def caseASep08B_proj (s x₁ y₀ y₁ : ℝ) : Euc4 :=
  WithLp.toLp 2 ![(2 + x₁) * Real.cos (Real.pi * s), (2 + x₁) * Real.sin (Real.pi * s), y₀, y₁]

/-- Smooth 4D framing extension for cap `C₀`. -/
def caseASep08B_F0 (z : Euc4) : Euc4 :=
  caseASep08B_proj (z 0 + z 0 ^ 2 / 3) (z 0 + z 2 / 8) (z 1) (z 3 / 8)

/-- Smooth 4D framing extension for cap `C₁`. -/
def caseASep08B_F1 (z : Euc4) : Euc4 :=
  caseASep08B_proj (z 0 - z 0 ^ 2 / 3) (-z 0 + z 2 / 8) (z 3 / 8) (z 1)

lemma caseASep08B_cos_sin_eq_iff {a b : ℝ} :
    (Real.cos (Real.pi * a) = Real.cos (Real.pi * b) ∧
      Real.sin (Real.pi * a) = Real.sin (Real.pi * b)) ↔ ∃ k : ℤ, a - b = 2 * k := by
  constructor
  · rintro ⟨hc, hs⟩
    have hexp : Complex.exp ((↑(Real.pi * a) : ℂ) * Complex.I) =
        Complex.exp ((↑(Real.pi * b) : ℂ) * Complex.I) := by
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]; exact hc
      · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]; exact hs
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him : Real.pi * a - Real.pi * b = (k : ℝ) * (2 * Real.pi) := by
      have hk' := congrArg Complex.im hk; simp [Complex.mul_im, Complex.mul_re] at hk'; linarith
    refine ⟨k, mul_left_cancel₀ Real.pi_ne_zero (by linarith)⟩
  · rintro ⟨k, hk⟩
    have hEq : Real.pi * a = Real.pi * b + k * (2 * Real.pi) := by
      calc Real.pi * a = Real.pi * (b + 2 * k) := by rw [← hk]; ring
        _ = Real.pi * b + k * (2 * Real.pi) := by ring
    rw [hEq]
    exact ⟨Real.cos_add_int_mul_two_pi (Real.pi * b) k, Real.sin_add_int_mul_two_pi (Real.pi * b) k⟩

lemma caseASep08B_proj_fst_norm (s x₁ y₀ y₁ : ℝ) (hx : 0 ≤ 2 + x₁) :
    ‖euc4FstCLM (caseASep08B_proj s x₁ y₀ y₁)‖ = 2 + x₁ := by
  have hsq : ‖euc4FstCLM (caseASep08B_proj s x₁ y₀ y₁)‖ ^ 2 = (2 + x₁) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [euc4FstCLM, caseASep08B_proj, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc ((2 + x₁) * Real.cos (Real.pi * s)) ^ 2 + ((2 + x₁) * Real.sin (Real.pi * s)) ^ 2
        = (2 + x₁) ^ 2 * (Real.cos (Real.pi * s) ^ 2 + Real.sin (Real.pi * s) ^ 2) := by ring
      _ = (2 + x₁) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (euc4FstCLM (caseASep08B_proj s x₁ y₀ y₁))]

lemma caseASep08B_proj_snd_sq (s x₁ y₀ y₁ : ℝ) :
    ‖euc4SndCLM (caseASep08B_proj s x₁ y₀ y₁)‖ ^ 2 = y₀ ^ 2 + y₁ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4SndCLM, caseASep08B_proj, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]

lemma caseASep08B_F0_contDiff : ContDiff ℝ ∞ caseASep08B_F0 := by
  have hcoord (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 4 =>
      ![(2 + (z 0 + z 2 / 8)) * Real.cos (Real.pi * (z 0 + z 0 ^ 2 / 3)),
        (2 + (z 0 + z 2 / 8)) * Real.sin (Real.pi * (z 0 + z 0 ^ 2 / 3)),
        z 1, z 3 / 8] i) := by
    refine contDiff_pi.mpr fun i => ?_
    have hs : ContDiff ℝ ∞ (fun z : Euc4 => Real.pi * (z 0 + z 0 ^ 2 / 3)) :=
      contDiff_const.mul ((hcoord 0).add (((hcoord 0).pow 2).div_const 3))
    have hr : ContDiff ℝ ∞ (fun z : Euc4 => 2 + (z 0 + z 2 / 8)) :=
      contDiff_const.add ((hcoord 0).add ((hcoord 2).div_const 8))
    fin_cases i
    · exact hr.mul hs.cos
    · exact hr.mul hs.sin
    · exact hcoord 1
    · exact (hcoord 3).div_const 8
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

lemma caseASep08B_F1_contDiff : ContDiff ℝ ∞ caseASep08B_F1 := by
  have hcoord (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 4 =>
      ![(2 + (-z 0 + z 2 / 8)) * Real.cos (Real.pi * (z 0 - z 0 ^ 2 / 3)),
        (2 + (-z 0 + z 2 / 8)) * Real.sin (Real.pi * (z 0 - z 0 ^ 2 / 3)),
        z 3 / 8, z 1] i) := by
    refine contDiff_pi.mpr fun i => ?_
    have hs : ContDiff ℝ ∞ (fun z : Euc4 => Real.pi * (z 0 - z 0 ^ 2 / 3)) :=
      contDiff_const.mul ((hcoord 0).sub (((hcoord 0).pow 2).div_const 3))
    have hr : ContDiff ℝ ∞ (fun z : Euc4 => 2 + (-z 0 + z 2 / 8)) :=
      contDiff_const.add ((hcoord 0).neg.add ((hcoord 2).div_const 8))
    fin_cases i
    · exact hr.mul hs.cos
    · exact hr.mul hs.sin
    · exact (hcoord 3).div_const 8
    · exact hcoord 1
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

private lemma caseASep08B_handle_coord_le (p : StandardHandle) :
    |handleToEuc4 p 0| ≤ 1 ∧ |handleToEuc4 p 1| ≤ 1 ∧
      |handleToEuc4 p 2| ≤ 1 ∧ |handleToEuc4 p 3| ≤ 1 := by
  have hu : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have hw : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [handleToEuc4, euc2ProdToEuc4, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (p.1 : Euc 2) 0).trans hu
  · simpa [handleToEuc4, euc2ProdToEuc4, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (p.1 : Euc 2) 1).trans hu
  · simpa [handleToEuc4, euc2ProdToEuc4, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (p.2 : Euc 2) 0).trans hw
  · simpa [handleToEuc4, euc2ProdToEuc4, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (p.2 : Euc 2) 1).trans hw

lemma caseASep08B_F0_injOn_handle :
    Function.Injective (fun p : StandardHandle => caseASep08B_F0 (handleToEuc4 p)) := by
  intro p q hEq
  let z := handleToEuc4 p; let w := handleToEuc4 q
  obtain ⟨hz0, _, hz2, _⟩ := caseASep08B_handle_coord_le p
  obtain ⟨hw0, _, hw2, _⟩ := caseASep08B_handle_coord_le q
  have hz0' := abs_le.mp hz0; have hz2' := abs_le.mp hz2
  have hw0' := abs_le.mp hw0; have hw2' := abs_le.mp hw2
  have h2eq : z 1 = w 1 := by
    have := congrArg (fun v : Euc4 => v 2) hEq; simpa [caseASep08B_F0, caseASep08B_proj, z, w] using this
  have h3eq : z 3 = w 3 := by
    have := congrArg (fun v : Euc4 => v 3) hEq
    simp only [caseASep08B_F0, caseASep08B_proj, WithLp.ofLp_toLp, Matrix.cons_val] at this
    linarith
  have hreq : 2 + (z 0 + z 2 / 8) = 2 + (w 0 + w 2 / 8) := by
    have hn := congrArg (fun v : Euc4 => ‖euc4FstCLM v‖) hEq
    change ‖euc4FstCLM (caseASep08B_proj (z 0 + z 0 ^ 2 / 3) (z 0 + z 2 / 8) (z 1) (z 3 / 8))‖ =
      ‖euc4FstCLM (caseASep08B_proj (w 0 + w 0 ^ 2 / 3) (w 0 + w 2 / 8) (w 1) (w 3 / 8))‖ at hn
    rw [caseASep08B_proj_fst_norm _ _ _ _ (by linarith),
      caseASep08B_proj_fst_norm _ _ _ _ (by linarith)] at hn
    exact hn
  have hrpos : 0 < 2 + (z 0 + z 2 / 8) := by linarith
  have hcos : Real.cos (Real.pi * (z 0 + z 0 ^ 2 / 3)) = Real.cos (Real.pi * (w 0 + w 0 ^ 2 / 3)) := by
    have h0 := congrArg (fun v : Euc4 => v 0) hEq
    simp only [caseASep08B_F0, caseASep08B_proj, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
    rw [← hreq] at h0; exact mul_left_cancel₀ hrpos.ne' h0
  have hsin : Real.sin (Real.pi * (z 0 + z 0 ^ 2 / 3)) = Real.sin (Real.pi * (w 0 + w 0 ^ 2 / 3)) := by
    have h1 := congrArg (fun v : Euc4 => v 1) hEq
    simp only [caseASep08B_F0, caseASep08B_proj, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    rw [← hreq] at h1; exact mul_left_cancel₀ hrpos.ne' h1
  obtain ⟨k, hk⟩ := caseASep08B_cos_sin_eq_iff.mp ⟨hcos, hsin⟩
  have hzb : -(2 / 3 : ℝ) ≤ z 0 + z 0 ^ 2 / 3 ∧ z 0 + z 0 ^ 2 / 3 ≤ 4 / 3 := by
    constructor <;> nlinarith
  have hwb : -(2 / 3 : ℝ) ≤ w 0 + w 0 ^ 2 / 3 ∧ w 0 + w 0 ^ 2 / 3 ≤ 4 / 3 := by
    constructor <;> nlinarith
  have hkm1 : (-1 : ℤ) ≤ k := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ k)
  have hk1 : k ≤ (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) ≤ 1)
  have hk0 : k = 0 := by
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hz1 : z 0 = -1 := by nlinarith
      have hw1 : w 0 = 1 := by nlinarith
      linarith
    · rfl
    · have hz1 : z 0 = 1 := by nlinarith
      have hw1 : w 0 = -1 := by nlinarith
      linarith
  subst hk0; simp only [Int.cast_zero, mul_zero] at hk
  have hz0_eq : z 0 = w 0 := by nlinarith
  have hz2_eq : z 2 = w 2 := by linarith
  have hzw : z = w := by ext i; fin_cases i <;> assumption
  exact Prod.ext
    (Subtype.ext (by ext i; fin_cases i <;> [exact hz0_eq; exact h2eq]))
    (Subtype.ext (by ext i; fin_cases i <;> [exact hz2_eq; exact h3eq]))

lemma caseASep08B_F1_injOn_handle :
    Function.Injective (fun p : StandardHandle => caseASep08B_F1 (handleToEuc4 p)) := by
  intro p q hEq
  let z := handleToEuc4 p; let w := handleToEuc4 q
  obtain ⟨hz0, _, hz2, _⟩ := caseASep08B_handle_coord_le p
  obtain ⟨hw0, _, hw2, _⟩ := caseASep08B_handle_coord_le q
  have hz0' := abs_le.mp hz0; have hz2' := abs_le.mp hz2
  have hw0' := abs_le.mp hw0; have hw2' := abs_le.mp hw2
  have h3eq : z 3 = w 3 := by
    have := congrArg (fun v : Euc4 => v 2) hEq
    simp only [caseASep08B_F1, caseASep08B_proj, WithLp.ofLp_toLp, Matrix.cons_val] at this
    linarith
  have h2eq : z 1 = w 1 := by
    have := congrArg (fun v : Euc4 => v 3) hEq; simpa [caseASep08B_F1, caseASep08B_proj, z, w] using this
  have hreq : 2 + (-z 0 + z 2 / 8) = 2 + (-w 0 + w 2 / 8) := by
    have hn := congrArg (fun v : Euc4 => ‖euc4FstCLM v‖) hEq
    change ‖euc4FstCLM (caseASep08B_proj (z 0 - z 0 ^ 2 / 3) (-z 0 + z 2 / 8) (z 3 / 8) (z 1))‖ =
      ‖euc4FstCLM (caseASep08B_proj (w 0 - w 0 ^ 2 / 3) (-w 0 + w 2 / 8) (w 3 / 8) (w 1))‖ at hn
    rw [caseASep08B_proj_fst_norm _ _ _ _ (by linarith),
      caseASep08B_proj_fst_norm _ _ _ _ (by linarith)] at hn
    exact hn
  have hrpos : 0 < 2 + (-z 0 + z 2 / 8) := by linarith
  have hcos : Real.cos (Real.pi * (z 0 - z 0 ^ 2 / 3)) = Real.cos (Real.pi * (w 0 - w 0 ^ 2 / 3)) := by
    have h0 := congrArg (fun v : Euc4 => v 0) hEq
    simp only [caseASep08B_F1, caseASep08B_proj, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
    rw [← hreq] at h0; exact mul_left_cancel₀ hrpos.ne' h0
  have hsin : Real.sin (Real.pi * (z 0 - z 0 ^ 2 / 3)) = Real.sin (Real.pi * (w 0 - w 0 ^ 2 / 3)) := by
    have h1 := congrArg (fun v : Euc4 => v 1) hEq
    simp only [caseASep08B_F1, caseASep08B_proj, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    rw [← hreq] at h1; exact mul_left_cancel₀ hrpos.ne' h1
  obtain ⟨k, hk⟩ := caseASep08B_cos_sin_eq_iff.mp ⟨hcos, hsin⟩
  have hzb : -(4 / 3 : ℝ) ≤ z 0 - z 0 ^ 2 / 3 ∧ z 0 - z 0 ^ 2 / 3 ≤ 2 / 3 := by
    constructor <;> nlinarith
  have hwb : -(4 / 3 : ℝ) ≤ w 0 - w 0 ^ 2 / 3 ∧ w 0 - w 0 ^ 2 / 3 ≤ 2 / 3 := by
    constructor <;> nlinarith
  have hkm1 : (-1 : ℤ) ≤ k := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ k)
  have hk1 : k ≤ (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) ≤ 1)
  have hk0 : k = 0 := by
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hz1 : z 0 = -1 := by nlinarith
      have hw1 : w 0 = 1 := by nlinarith
      linarith
    · rfl
    · have hz1 : z 0 = 1 := by nlinarith
      have hw1 : w 0 = -1 := by nlinarith
      linarith
  subst hk0; simp only [Int.cast_zero, mul_zero] at hk
  have hz0_eq : z 0 = w 0 := by nlinarith
  have hz2_eq : z 2 = w 2 := by linarith
  exact Prod.ext
    (Subtype.ext (by ext i; fin_cases i <;> [exact hz0_eq; exact h2eq]))
    (Subtype.ext (by ext i; fin_cases i <;> [exact hz2_eq; exact h3eq]))

lemma caseASep08B_F0_hasFDerivAt (z : Euc4) :
    let r := 2 + (z 0 + z 2 / 8)
    let θ := Real.pi * (z 0 + z 0 ^ 2 / 3)
    let lam := Real.pi * (1 + 2 * z 0 / 3)
    HasFDerivAt caseASep08B_F0
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 4 =>
          match i with
          | 0 => ((Real.cos θ - r * Real.sin θ * lam) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) +
              ((Real.cos θ / 8) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))
          | 1 => ((Real.sin θ + r * Real.cos θ * lam) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) +
              ((Real.sin θ / 8) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))
          | 2 => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
          | 3 => (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))) z := by
  intro r θ lam
  have hp (i : Fin 4) : HasFDerivAt (fun x : Euc4 => x i) (EuclideanSpace.proj (𝕜 := ℝ) i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hθ : HasFDerivAt (fun x : Euc4 => Real.pi * (x 0 + x 0 ^ 2 / 3))
      (lam • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) z := by
    have hsq3 : HasFDerivAt (fun x : Euc4 => x 0 ^ 2 / 3)
        (((2 * z 0 / 3) : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) z := by
      have h : (fun x : Euc4 => x 0 ^ 2 / 3) = fun x : Euc4 => x 0 ^ 2 * (3 : ℝ)⁻¹ := by
        funext x; exact div_eq_mul_inv _ _
      rw [h]; convert ((hp 0).pow 2).mul_const (3 : ℝ)⁻¹ using 1; ext v; simp; ring
    convert ((hp 0).add hsq3).const_mul Real.pi using 1; ext v; simp [lam]; ring
  have hr : HasFDerivAt (fun x : Euc4 => 2 + (x 0 + x 2 / 8))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) + (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) z := by
    have hx2 : HasFDerivAt (fun x : Euc4 => x 2 / 8) ((1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) z := by
      have h : (fun x : Euc4 => x 2 / 8) = fun x : Euc4 => x 2 * (8 : ℝ)⁻¹ := by
        funext x; exact div_eq_mul_inv _ _
      rw [h]; convert (hp 2).mul_const (8 : ℝ)⁻¹ using 1; ext v; simp
    convert (hasFDerivAt_const (2 : ℝ) z).add ((hp 0).add hx2) using 1; ext v; simp
  have hpi : HasFDerivAt (fun x : Euc4 => fun i : Fin 4 => caseASep08B_F0 x i)
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | 0 => ((Real.cos θ - r * Real.sin θ * lam) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) +
            ((Real.cos θ / 8) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))
        | 1 => ((Real.sin θ + r * Real.cos θ * lam) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) +
            ((Real.sin θ / 8) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))
        | 2 => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
        | 3 => (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) z := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · change HasFDerivAt (fun x : Euc4 => (2 + (x 0 + x 2 / 8)) * Real.cos (Real.pi * (x 0 + x 0 ^ 2 / 3))) _ z
      convert hr.mul (hθ.cos) using 1; ext v; simp [r, θ, lam]; ring
    · change HasFDerivAt (fun x : Euc4 => (2 + (x 0 + x 2 / 8)) * Real.sin (Real.pi * (x 0 + x 0 ^ 2 / 3))) _ z
      convert hr.mul (hθ.sin) using 1; ext v; simp [r, θ, lam]; ring
    · exact hp 1
    · change HasFDerivAt (fun x : Euc4 => x 3 / 8) _ z
      have h : (fun x : Euc4 => x 3 / 8) = fun x : Euc4 => x 3 * (8 : ℝ)⁻¹ := by
        funext x; exact div_eq_mul_inv _ _
      rw [h]; convert (hp 3).mul_const (8 : ℝ)⁻¹ using 1; ext v; simp
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp z hpi

lemma caseASep08B_F1_hasFDerivAt (z : Euc4) :
    let r := 2 + (-z 0 + z 2 / 8)
    let θ := Real.pi * (z 0 - z 0 ^ 2 / 3)
    let lam := Real.pi * (1 - 2 * z 0 / 3)
    HasFDerivAt caseASep08B_F1
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 4 =>
          match i with
          | 0 => ((-Real.cos θ - r * Real.sin θ * lam) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) +
              ((Real.cos θ / 8) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))
          | 1 => ((-Real.sin θ + r * Real.cos θ * lam) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) +
              ((Real.sin θ / 8) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))
          | 2 => (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)
          | 3 => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))) z := by
  intro r θ lam
  have hp (i : Fin 4) : HasFDerivAt (fun x : Euc4 => x i) (EuclideanSpace.proj (𝕜 := ℝ) i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hθ : HasFDerivAt (fun x : Euc4 => Real.pi * (x 0 - x 0 ^ 2 / 3))
      (lam • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) z := by
    have hsq3 : HasFDerivAt (fun x : Euc4 => x 0 ^ 2 / 3)
        (((2 * z 0 / 3) : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) z := by
      have h : (fun x : Euc4 => x 0 ^ 2 / 3) = fun x : Euc4 => x 0 ^ 2 * (3 : ℝ)⁻¹ := by
        funext x; exact div_eq_mul_inv _ _
      rw [h]; convert ((hp 0).pow 2).mul_const (3 : ℝ)⁻¹ using 1; ext v; simp; ring
    convert ((hp 0).sub hsq3).const_mul Real.pi using 1; ext v; simp [lam]; ring
  have hr : HasFDerivAt (fun x : Euc4 => 2 + (-x 0 + x 2 / 8))
      (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) + (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) z := by
    have hx2 : HasFDerivAt (fun x : Euc4 => x 2 / 8) ((1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) z := by
      have h : (fun x : Euc4 => x 2 / 8) = fun x : Euc4 => x 2 * (8 : ℝ)⁻¹ := by
        funext x; exact div_eq_mul_inv _ _
      rw [h]; convert (hp 2).mul_const (8 : ℝ)⁻¹ using 1; ext v; simp
    convert (hasFDerivAt_const (2 : ℝ) z).add ((hp 0).neg.add hx2) using 1; ext v; simp
  have hpi : HasFDerivAt (fun x : Euc4 => fun i : Fin 4 => caseASep08B_F1 x i)
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | 0 => ((-Real.cos θ - r * Real.sin θ * lam) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) +
            ((Real.cos θ / 8) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))
        | 1 => ((-Real.sin θ + r * Real.cos θ * lam) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) +
            ((Real.sin θ / 8) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))
        | 2 => (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)
        | 3 => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) z := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · change HasFDerivAt (fun x : Euc4 => (2 + (-x 0 + x 2 / 8)) * Real.cos (Real.pi * (x 0 - x 0 ^ 2 / 3))) _ z
      convert hr.mul (hθ.cos) using 1; ext v; simp [r, θ, lam]; ring
    · change HasFDerivAt (fun x : Euc4 => (2 + (-x 0 + x 2 / 8)) * Real.sin (Real.pi * (x 0 - x 0 ^ 2 / 3))) _ z
      convert hr.mul (hθ.sin) using 1; ext v; simp [r, θ, lam]; ring
    · change HasFDerivAt (fun x : Euc4 => x 3 / 8) _ z
      have h : (fun x : Euc4 => x 3 / 8) = fun x : Euc4 => x 3 * (8 : ℝ)⁻¹ := by
        funext x; exact div_eq_mul_inv _ _
      rw [h]; convert (hp 3).mul_const (8 : ℝ)⁻¹ using 1; ext v; simp
    · exact hp 1
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp z hpi

lemma caseASep08B_F0_bij_fderiv (p : StandardHandle) :
    Function.Bijective (fderiv ℝ caseASep08B_F0 (handleToEuc4 p)) := by
  let z := handleToEuc4 p
  obtain ⟨hz0, _, hz2, _⟩ := caseASep08B_handle_coord_le p
  have hz0' := abs_le.mp hz0; have hz2' := abs_le.mp hz2
  have hrpos : 0 < 2 + (z 0 + z 2 / 8) := by linarith
  have hlam_pos : 0 < Real.pi * (1 + 2 * z 0 / 3) := mul_pos Real.pi_pos (by linarith)
  have hinj : Function.Injective (fderiv ℝ caseASep08B_F0 z) := by
    rw [(caseASep08B_F0_hasFDerivAt z).fderiv, injective_iff_map_eq_zero]
    intro v hv
    have h0 := congrArg (fun x : Euc4 => x 0) hv
    have h1 := congrArg (fun x : Euc4 => x 1) hv
    have h2 := congrArg (fun x : Euc4 => x 2) hv
    have h3 := congrArg (fun x : Euc4 => x 3) hv
    simp [EuclideanSpace.equiv, EuclideanSpace.proj] at h0 h1 h2 h3
    have hcs := Real.cos_sq_add_sin_sq (Real.pi * (z 0 + z 0 ^ 2 / 3))
    have hv0 : v 0 = 0 := by
      have hcomb : (2 + (z 0 + z 2 / 8)) * (Real.pi * (1 + 2 * z 0 / 3)) * v 0 = 0 := by
        linear_combination
          -(Real.sin (Real.pi * (z 0 + z 0 ^ 2 / 3))) * h0 +
          (Real.cos (Real.pi * (z 0 + z 0 ^ 2 / 3))) * h1 -
          ((2 + (z 0 + z 2 / 8)) * (Real.pi * (1 + 2 * z 0 / 3)) * v 0) * hcs
      exact (mul_eq_zero.mp hcomb).resolve_left (mul_pos hrpos hlam_pos).ne'
    have hv2 : v 2 = 0 := by
      have hcomb : v 0 + v 2 / 8 = 0 := by
        linear_combination
          (Real.cos (Real.pi * (z 0 + z 0 ^ 2 / 3))) * h0 +
          (Real.sin (Real.pi * (z 0 + z 0 ^ 2 / 3))) * h1 -
          (v 0 + v 2 / 8) * hcs
      linarith
    ext i; fin_cases i <;> [exact hv0; exact h2; exact hv2; exact h3]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma caseASep08B_F1_bij_fderiv (p : StandardHandle) :
    Function.Bijective (fderiv ℝ caseASep08B_F1 (handleToEuc4 p)) := by
  let z := handleToEuc4 p
  obtain ⟨hz0, _, hz2, _⟩ := caseASep08B_handle_coord_le p
  have hz0' := abs_le.mp hz0; have hz2' := abs_le.mp hz2
  have hrpos : 0 < 2 + (-z 0 + z 2 / 8) := by linarith
  have hlam_pos : 0 < Real.pi * (1 - 2 * z 0 / 3) := mul_pos Real.pi_pos (by linarith)
  have hinj : Function.Injective (fderiv ℝ caseASep08B_F1 z) := by
    rw [(caseASep08B_F1_hasFDerivAt z).fderiv, injective_iff_map_eq_zero]
    intro v hv
    have h0 := congrArg (fun x : Euc4 => x 0) hv
    have h1 := congrArg (fun x : Euc4 => x 1) hv
    have h2 := congrArg (fun x : Euc4 => x 2) hv
    have h3 := congrArg (fun x : Euc4 => x 3) hv
    simp [EuclideanSpace.equiv, EuclideanSpace.proj] at h0 h1 h2 h3
    have hcs := Real.cos_sq_add_sin_sq (Real.pi * (z 0 - z 0 ^ 2 / 3))
    have hv0 : v 0 = 0 := by
      have hcomb : (2 + (-z 0 + z 2 / 8)) * (Real.pi * (1 - 2 * z 0 / 3)) * v 0 = 0 := by
        linear_combination
          -(Real.sin (Real.pi * (z 0 - z 0 ^ 2 / 3))) * h0 +
          (Real.cos (Real.pi * (z 0 - z 0 ^ 2 / 3))) * h1 -
          ((2 + (-z 0 + z 2 / 8)) * (Real.pi * (1 - 2 * z 0 / 3)) * v 0) * hcs
      exact (mul_eq_zero.mp hcomb).resolve_left (mul_pos hrpos hlam_pos).ne'
    have hv2 : v 2 = 0 := by
      have hcomb : -v 0 + v 2 / 8 = 0 := by
        linear_combination
          (Real.cos (Real.pi * (z 0 - z 0 ^ 2 / 3))) * h0 +
          (Real.sin (Real.pi * (z 0 - z 0 ^ 2 / 3))) * h1 -
          (-v 0 + v 2 / 8) * hcs
      linarith
    ext i; fin_cases i <;> [exact hv0; exact h3; exact hv2; exact h2]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma caseASep08B_handleToEuc4_continuous : Continuous handleToEuc4 :=
  continuous_euc2ProdToEuc4.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))

/-- Framed boundary `b₀` of `C₀` in `(Euc4, ∅)`. -/
def caseASep08B_b0 : FramedDiskBoundary Euc4 ∅ where
  map p := caseASep08B_F0 (handleToEuc4 p.1)
  isEmbedding := by
    have hcomp : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      (((isCompact_sphere (0 : Euc 2) 1).isClosed.preimage
        (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
    exact ((caseASep08B_F0_contDiff.continuous.comp
      (caseASep08B_handleToEuc4_continuous.comp continuous_subtype_val)).isClosedEmbedding
      fun p q h => Subtype.ext (caseASep08B_F0_injOn_handle h)).isEmbedding
  disjoint_obstacle := disjoint_empty _

/-- Framed boundary `b₁` of `C₁` in `(Euc4, ∅)`. -/
def caseASep08B_b1 : FramedDiskBoundary Euc4 ∅ where
  map p := caseASep08B_F1 (handleToEuc4 p.1)
  isEmbedding := by
    have hcomp : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      (((isCompact_sphere (0 : Euc 2) 1).isClosed.preimage
        (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
    exact ((caseASep08B_F1_contDiff.continuous.comp
      (caseASep08B_handleToEuc4_continuous.comp continuous_subtype_val)).isClosedEmbedding
      fun p q h => Subtype.ext (caseASep08B_F1_injOn_handle h)).isEmbedding
  disjoint_obstacle := disjoint_empty _

/-- Smooth embedded cap `C₀ : SmoothCap4D caseASep08B_b0`. -/
def caseASep08B_C0 : SmoothCap4D caseASep08B_b0 where
  disc :=
    { framing := ⟨fun p => caseASep08B_F0 (handleToEuc4 p),
        caseASep08B_F0_contDiff.continuous.comp caseASep08B_handleToEuc4_continuous⟩
      agrees_boundary := fun _ => rfl
      disjoint_K := disjoint_empty _
      locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun a _ b _ h => caseASep08B_F0_injOn_handle h⟩
      extMap := caseASep08B_F0
      contMDiff_extMap := caseASep08B_F0_contDiff.contMDiff
      extMap_eq := fun _ => rfl }
  bij_fderiv := fun p => by simpa [chartAt] using caseASep08B_F0_bij_fderiv p
  open_disj_bdy := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hpq : p = q.1 := caseASep08B_F0_injOn_handle hq.symm
    have h1 : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp
    have h2 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    rw [hpq] at h1; linarith

/-- Smooth embedded cap `C₁ : SmoothCap4D caseASep08B_b1`. -/
def caseASep08B_C1 : SmoothCap4D caseASep08B_b1 where
  disc :=
    { framing := ⟨fun p => caseASep08B_F1 (handleToEuc4 p),
        caseASep08B_F1_contDiff.continuous.comp caseASep08B_handleToEuc4_continuous⟩
      agrees_boundary := fun _ => rfl
      disjoint_K := disjoint_empty _
      locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun a _ b _ h => caseASep08B_F1_injOn_handle h⟩
      extMap := caseASep08B_F1
      contMDiff_extMap := caseASep08B_F1_contDiff.contMDiff
      extMap_eq := fun _ => rfl }
  bij_fderiv := fun p => by simpa [chartAt] using caseASep08B_F1_bij_fderiv p
  open_disj_bdy := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hpq : p = q.1 := caseASep08B_F1_injOn_handle hq.symm
    have h1 : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp
    have h2 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    rw [hpq] at h1; linarith

end Euc4EvenModelCaps

#print axioms caseASep_coveredWallCrossing_caps_intersect

end Poincare4DModern.Core
