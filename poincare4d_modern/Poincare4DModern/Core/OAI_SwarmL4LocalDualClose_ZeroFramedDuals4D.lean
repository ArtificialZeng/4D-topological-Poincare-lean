import Poincare4DModern.Core.OAI_SwarmL4LocalDualClose_Obstructions4D
import Poincare4DModern.Core.OAI_SwarmL4DualElim_ThimbleTorusModel4D
import Poincare4DModern.Core.OAI_SwarmL4DualElim_BodyClearCaps4D
import Poincare4DModern.Core.OAI_SwarmL4HeightRaise_LocalDuals4D

/-!
# Frontier #5 Local Dual Close — Module 2: Embedded Concentric Zero-Framed Dual 2-Spheres & Meridian Disks (`OAI_SwarmL4LocalDualClose_ZeroFramedDuals4D`)

Delivers the complete, zero-`sorry` positive half of the `n = e(ν Δ₁) = 0` vs `n ≠ 0` dichotomy
from Module 1, integrating AGY #37's `l4HR_zeroFramedSphere` with AGY #36's
`OAI_SwarmL4DualElim_ThimbleTorusModel4D` and `BodyClearCaps4D`:

1. **Section 1 — Global `C^∞` Injective Stereographic Puncturing `l4LDC_stereoInv`**:
   - Composing with `l4HR_zeroFramedSphere δ` gives **`l4LDC_modelZeroFramedMeridianDisk δ R`**,
     a globally `C^∞`, globally injective embedded 2-disk avoiding the surface `{‖z‖ = 1, w.im = 0}`,
     the `.first` cap `{‖z‖ ≤ 1, w = 0}`, AND the `.second` collar `{z.im = 0, 1 ≤ z.re, w = 0}`,
     concentrically pairwise disjoint across `0 < δ₁ < δ₂`.
2. **Section 2 — 5-Zone Embedded Concentric Zero-Framed Thimble Dual 2-Spheres (`twoTorus × ℂ → M`)**:
   - Directly solves the true `twist = 1` (`n = 0`) case of `ThimbleTorusModel4D`:
     `l4LDC_thimbleDualSphere_family` builds `N` globally injective, pairwise-disjoint embedded
     2-spheres `S a : C(SphereS2, M)` (0 self-intersections!), disjoint from Stage-3 `Σ₃` and
     `.first` cap `Δ₁`, hitting `.second` collar `D₂` uniquely at `(1, 0, 0)`, plus `N` embedded
     pairwise-disjoint punctured meridian disks `M_disk a : C(ClosedD2, M)` disjoint from
     `Σ₃ ∪ Δ₁ ∪ D₂`.
3. **Section 3 — Integration with AGY #36's `SwarmL4BodyClearDiskFamily`**:
   - `l4LDC_bodyClear_guideArcs_and_concentricDuals` pairs `l4DualElim_bodyClear_locallyFinite_crossings`'s
     pairwise-disjoint `C^∞` straight-line guide arcs `β_a` (avoiding all other self/cross double points)
     with `N` embedded pairwise-disjoint local dual 2-spheres `S_loc` and meridian disks `M_loc` inside
     a private pocket `U_pkt`, together with 1-hop `HasControlDiameter r ε_T` star control.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

private lemma l4LDC_s2_sq (p : SphereS2) :
    (p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.1 2) ^ 2 = 1 := by
  have h : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hsq : ‖p.1‖ ^ 2 = (p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.1 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [h, one_pow] at hsq; exact hsq.symm

private lemma l4LDC_phi_le_eighth (N : ℕ) (a : Fin N) : l4ThimblePhi N a ≤ 1 / 8 := by
  unfold l4ThimblePhi
  have ha : (a.1 : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ a.isLt.le
  have hden : (0 : ℝ) < 8 * ((N : ℝ) + 1) := by positivity
  rw [div_le_iff₀ hden]; linarith

private lemma l4LDC_hw_mem_ball {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    {s : ℝ} (hs : s = l4ThimbleScale ε_u N a * Real.sqrt 3 / 2 ∨
      s = -(l4ThimbleScale ε_u N a * Real.sqrt 3 / 2)) :
    toComplex 0 s ∈ Metric.ball (0 : ℂ) ε_u := by
  rw [Metric.mem_ball, dist_zero_right]
  have hσ_pos := l4ThimbleScale_pos hε N a
  have hσ_lt : l4ThimbleScale ε_u N a < ε_u := by
    have := l4ThimbleScale_le_div16 hε N a
    have : min ε_u (1 / 4 : ℝ) ≤ ε_u := min_le_left _ _; linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnsq : ‖toComplex 0 s‖ ^ 2 = s ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hs_sq : s ^ 2 = (3 / 4 : ℝ) * (l4ThimbleScale ε_u N a) ^ 2 := by
    have hbase : (l4ThimbleScale ε_u N a * Real.sqrt 3 / 2) ^ 2 =
        (l4ThimbleScale ε_u N a) ^ 2 * Real.sqrt 3 ^ 2 / 4 := by ring
    rcases hs with rfl | rfl
    · nlinarith
    · rw [neg_sq]; nlinarith
  have hlt2 : ‖toComplex 0 s‖ ^ 2 < ε_u ^ 2 := by nlinarith
  nlinarith [norm_nonneg (toComplex 0 s)]

private lemma l4LDC_radialDirection_mul_pos {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ≠ 0) :
    radialDirection ((c : ℂ) * z) = radialDirection z := by
  rw [← Complex.real_smul]
  apply Subtype.ext
  have h1 := scale_radialDirection (c • z)
  have h2 := scale_radialDirection z
  rw [norm_smul, Real.norm_of_nonneg hc.le, mul_smul] at h1
  have h3 : (c * ‖z‖) • (radialDirection (c • z)).val = (c * ‖z‖) • (radialDirection z).val := by
    rw [mul_smul, h1, mul_smul, h2]
  exact smul_right_injective ℂ (mul_pos hc (norm_pos_iff.mpr hz)).ne' h3

/-! ## Section 1 — Smooth Stereographic Puncturing & `C^∞` Embedded Concentric Meridian Disks -/

section SmoothModelMeridianDisk

/-- Inverse stereographic projection from `(1, 0, 0) ∈ S²` scaled by `R > 0`. -/
def l4LDC_stereoInvRaw (R : ℝ) (u : Euc2) : Euc3 :=
  let r2 := R ^ 2 * (u 0 ^ 2 + u 1 ^ 2)
  let d := r2 + 1
  WithLp.toLp 2 ![(r2 - 1) / d, (2 * R * u 0) / d, (2 * R * u 1) / d]

private lemma l4LDC_stereo_denom_pos (R : ℝ) (u : Euc2) :
    0 < R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1 := by positivity

lemma l4LDC_stereoInvRaw_mem_sphere (R : ℝ) (u : Euc2) :
    l4LDC_stereoInvRaw R u ∈ Metric.sphere (0 : Euc3) 1 := by
  rw [mem_sphere_zero_iff_norm]
  set r2 := R ^ 2 * (u 0 ^ 2 + u 1 ^ 2)
  have hd : r2 + 1 ≠ 0 := (l4LDC_stereo_denom_pos R u).ne'
  have hsq : ‖l4LDC_stereoInvRaw R u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [l4LDC_stereoInvRaw, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    change ((r2 - 1) / (r2 + 1)) ^ 2 + ((2 * R * u 0) / (r2 + 1)) ^ 2 +
      ((2 * R * u 1) / (r2 + 1)) ^ 2 = 1
    field_simp [hd]
    have : (2 * R * u 0) ^ 2 + (2 * R * u 1) ^ 2 = 4 * r2 := by dsimp only [r2]; ring
    nlinarith
  nlinarith [norm_nonneg (l4LDC_stereoInvRaw R u)]

/-- Subtype inverse stereographic map `Euc2 → SphereS2` missing `(1, 0, 0)`. -/
def l4LDC_stereoInv (R : ℝ) (u : Euc2) : SphereS2 :=
  ⟨l4LDC_stereoInvRaw R u, l4LDC_stereoInvRaw_mem_sphere R u⟩

theorem l4LDC_stereoInvRaw_contDiff (R : ℝ) : ContDiff ℝ ∞ (l4LDC_stereoInvRaw R) := by
  have hu0 : ContDiff ℝ ∞ (fun u : Euc2 => u 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hu1 : ContDiff ℝ ∞ (fun u : Euc2 => u 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have hr2 : ContDiff ℝ ∞ (fun u : Euc2 => R ^ 2 * (u 0 ^ 2 + u 1 ^ 2)) :=
    contDiff_const.mul ((hu0.pow 2).add (hu1.pow 2))
  have hd : ContDiff ℝ ∞ (fun u : Euc2 => R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1) :=
    hr2.add contDiff_const
  have hd_ne : ∀ u : Euc2, R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1 ≠ 0 :=
    fun u => (l4LDC_stereo_denom_pos R u).ne'
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
    fin_cases i
    · exact (hr2.sub contDiff_const).div hd hd_ne
    · exact (contDiff_const.mul hu0).div hd hd_ne
    · exact (contDiff_const.mul hu1).div hd hd_ne)

theorem l4LDC_stereoInv_continuous (R : ℝ) : Continuous (l4LDC_stereoInv R) :=
  (l4LDC_stereoInvRaw_contDiff R).continuous.subtype_mk _

theorem l4LDC_stereoInv_fst_lt_one (R : ℝ) (u : Euc2) :
    (l4LDC_stereoInv R u).1 0 < 1 := by
  change (R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) - 1) / (R ^ 2 * (u 0 ^ 2 + u 1 ^ 2) + 1) < 1
  rw [div_lt_one (l4LDC_stereo_denom_pos R u)]; linarith

theorem l4LDC_stereoInv_injective {R : ℝ} (hR : 0 < R) :
    Function.Injective (l4LDC_stereoInv R) := by
  intro u v hEq
  have h0 := congrArg (fun p : SphereS2 => p.1 0) hEq
  have h1 := congrArg (fun p : SphereS2 => p.1 1) hEq
  have h2 := congrArg (fun p : SphereS2 => p.1 2) hEq
  set ru := R ^ 2 * (u 0 ^ 2 + u 1 ^ 2)
  set rv := R ^ 2 * (v 0 ^ 2 + v 1 ^ 2)
  have hdu : 0 < ru + 1 := l4LDC_stereo_denom_pos R u
  have hdv : 0 < rv + 1 := l4LDC_stereo_denom_pos R v
  change (ru - 1) / (ru + 1) = (rv - 1) / (rv + 1) at h0
  have hru_rv : ru + 1 = rv + 1 := by
    have hmul : (ru - 1) * (rv + 1) = (rv - 1) * (ru + 1) :=
      (div_eq_div_iff hdu.ne' hdv.ne').mp h0
    linarith
  change (2 * R * u 0) / (ru + 1) = (2 * R * v 0) / (rv + 1) at h1
  change (2 * R * u 1) / (ru + 1) = (2 * R * v 1) / (rv + 1) at h2
  rw [hru_rv] at h1 h2
  have hc : 2 * R ≠ 0 := by linarith
  ext i; fin_cases i
  · exact mul_left_cancel₀ hc (by
      have := congrArg (· * (rv + 1)) h1
      rwa [div_mul_cancel₀ _ hdv.ne', div_mul_cancel₀ _ hdv.ne'] at this)
  · exact mul_left_cancel₀ hc (by
      have := congrArg (· * (rv + 1)) h2
      rwa [div_mul_cancel₀ _ hdv.ne', div_mul_cancel₀ _ hdv.ne'] at this)

/-- **Explicit `C^∞` Embedded Concentric Zero-Framed Meridian Disk** obtained by puncturing
AGY #37's `l4HR_zeroFramedSphere δ` at its unique `.second`-collar hit `(1, 0, 0)`. -/
def l4LDC_modelZeroFramedMeridianDisk (δ R : ℝ) (u : Euc2) : complexTwoSpace :=
  l4HR_zeroFramedSphere δ (l4LDC_stereoInv R u)

theorem l4LDC_modelZeroFramedMeridianDisk_properties {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ContDiff ℝ ∞ (l4LDC_modelZeroFramedMeridianDisk δ R) ∧
    Function.Injective (l4LDC_modelZeroFramedMeridianDisk δ R) ∧
    (∀ u : Euc2, ¬ (‖(l4LDC_modelZeroFramedMeridianDisk δ R u).1‖ = 1 ∧
        (l4LDC_modelZeroFramedMeridianDisk δ R u).2.im = 0)) ∧
    (∀ u : Euc2, ¬ (‖(l4LDC_modelZeroFramedMeridianDisk δ R u).1‖ ≤ 1 ∧
        (l4LDC_modelZeroFramedMeridianDisk δ R u).2 = 0)) ∧
    (∀ u : Euc2, ¬ ((l4LDC_modelZeroFramedMeridianDisk δ R u).1.im = 0 ∧
        1 ≤ (l4LDC_modelZeroFramedMeridianDisk δ R u).1.re ∧
        (l4LDC_modelZeroFramedMeridianDisk δ R u).2 = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hEq : l4LDC_modelZeroFramedMeridianDisk δ R =
        fun u => l4LDC_zeroFramedSphereThick δ (l4LDC_stereoInvRaw R u) 0 := by
      funext u; exact (l4LDC_zeroFramedSphereThick_zero δ (l4LDC_stereoInv R u)).symm
    rw [hEq]
    exact (l4LDC_zeroFramedSphereThick_contDiff δ).comp
      ((l4LDC_stereoInvRaw_contDiff R).prodMk contDiff_const)
  · exact (l4HR_zeroFramedSphere_injective hδ).comp (l4LDC_stereoInv_injective hR)
  · intro u; exact l4HR_zeroFramedSphere_disjoint_surface hδ _
  · intro u; exact l4LDC_zeroFramedSphere_disjoint_firstCap hδ _
  · intro u hhit
    have hp := (l4HR_zeroFramedSphere_unique_hit hδ _).mp hhit
    linarith [l4LDC_stereoInv_fst_lt_one R u]

theorem l4LDC_modelZeroFramedMeridianDisk_disjoint_concentric
    {δ₁ δ₂ R₁ R₂ : ℝ} (hδ₁ : 0 < δ₁) (hlt : δ₁ < δ₂) :
    Disjoint (range (l4LDC_modelZeroFramedMeridianDisk δ₁ R₁))
      (range (l4LDC_modelZeroFramedMeridianDisk δ₂ R₂)) := by
  refine (l4HR_zeroFramedSphere_disjoint_concentric hδ₁ hlt).mono ?_ ?_
  · rintro _ ⟨u, rfl⟩; exact ⟨l4LDC_stereoInv R₁ u, rfl⟩
  · rintro _ ⟨v, rfl⟩; exact ⟨l4LDC_stereoInv R₂ v, rfl⟩

end SmoothModelMeridianDisk

/-! ## Section 2 — Embedded Concentric Zero-Framed Thimble Dual 2-Spheres (`twoTorus × ℂ → M`) -/

section ZeroFramedThimbleDualSphere

/-- Continuous `φ`-slide profile on `s ∈ [-2/3, 2/3]`: `= φ_a` for `|s| ≤ 1/3`,
linear down to `0` on `1/3 ≤ |s| ≤ 2/3`. -/
def l4LDC_phiSlide (N : ℕ) (a : Fin N) (s : ℝ) : ℝ :=
  l4ThimblePhi N a * min 1 (max 0 (2 - 3 * |s|))

/-- Continuous normal-angle profile: `π - 2π s` on `[-1/3, 1/3]`, `π/3` on `[1/3, 2/3]`,
`5π/3` on `[-2/3, -1/3]`. -/
def l4LDC_psiAngle (s : ℝ) : ℝ :=
  Real.pi - 2 * Real.pi * max (-1 / 3) (min (1 / 3) s)

private lemma l4LDC_psiAngle_zero : l4LDC_psiAngle 0 = Real.pi := by
  unfold l4LDC_psiAngle
  rw [min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 3), max_eq_right (by norm_num : (-1 / 3 : ℝ) ≤ 0)]
  ring

private lemma l4LDC_phiSlide_bounds (N : ℕ) (a : Fin N) (s : ℝ) :
    0 ≤ l4LDC_phiSlide N a s ∧ l4LDC_phiSlide N a s ≤ l4ThimblePhi N a := by
  have hφ_pos : 0 < l4ThimblePhi N a := by unfold l4ThimblePhi; positivity
  unfold l4LDC_phiSlide
  exact ⟨mul_nonneg hφ_pos.le (le_min (by norm_num) (le_max_left _ _)),
         mul_le_of_le_one_right hφ_pos.le (min_le_left _ _)⟩

private lemma l4LDC_psiAngle_bounds (s : ℝ) :
    Real.pi / 3 ≤ l4LDC_psiAngle s ∧ l4LDC_psiAngle s ≤ 5 * Real.pi / 3 := by
  unfold l4LDC_psiAngle
  have hlo : (-1 / 3 : ℝ) ≤ max (-1 / 3) (min (1 / 3) s) := le_max_left _ _
  have hhi : max (-1 / 3) (min (1 / 3) s) ≤ 1 / 3 := max_le (by norm_num) (min_le_left _ _)
  constructor <;> nlinarith [Real.pi_pos]

private lemma l4LDC_sin_psi_eq_zero_iff {s : ℝ} :
    Real.sin (l4LDC_psiAngle s) = 0 ↔ s = 0 := by
  have ⟨hlo, hhi⟩ := l4LDC_psiAngle_bounds s
  constructor
  · intro hsin
    rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨k, hk⟩ := hsin
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk1 : k = 1 := by
      have h1 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by nlinarith)
      have h2 : k < 2 := by exact_mod_cast (show (k : ℝ) < 2 by nlinarith)
      omega
    subst hk1; simp only [Int.cast_one, one_mul] at hk
    unfold l4LDC_psiAngle at hk
    have hclamp : max (-1 / 3 : ℝ) (min (1 / 3) s) = 0 := by nlinarith
    by_contra hs0
    rcases lt_or_gt_of_ne hs0 with hlt | hgt
    · linarith [max_lt (by norm_num : (-1 / 3 : ℝ) < 0) ((min_le_right (1 / 3 : ℝ) s).trans_lt hlt)]
    · linarith [lt_of_lt_of_le (lt_min (by norm_num : (0 : ℝ) < 1 / 3) hgt) (le_max_right (-1 / 3 : ℝ) _)]
  · rintro rfl; rw [l4LDC_psiAngle_zero, Real.sin_pi]

private lemma l4LDC_cos_sin_inj_on_psi {α β : ℝ}
    (hα1 : Real.pi / 3 ≤ α) (hα2 : α ≤ 5 * Real.pi / 3)
    (hβ1 : Real.pi / 3 ≤ β) (hβ2 : β ≤ 5 * Real.pi / 3)
    (hc : Real.cos α = Real.cos β) (hs : Real.sin α = Real.sin β) : α = β := by
  have hsub : Real.cos (α - β) = 1 := by
    rw [Real.cos_sub, hc, hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  rw [Real.cos_eq_one_iff] at hsub
  obtain ⟨k, hk⟩ := hsub
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by nlinarith)
    have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith)
    omega
  subst hk0; simp at hk; linarith

/-- Torus-band map (`|p.1 2| ≤ 2/3`) of the embedded concentric zero-framed thimble dual 2-sphere. -/
def l4LDC_thimbleDualTorus (ε_u : ℝ) (N : ℕ) (a : Fin N) (p : SphereS2) : twoTorus × ℂ :=
  let σ := l4ThimbleScale ε_u N a
  let ψ := l4LDC_psiAngle (p.1 2)
  ((radialDirection (toComplex (p.1 0) (p.1 1)), circleParam (l4LDC_phiSlide N a (p.1 2))),
    toComplex (σ * Real.cos ψ) (σ * Real.sin ψ))

/-- North parallel `.first` cap map (`p.1 2 ≥ 2/3`) at normal height `w = +i (σ_a √3 / 2)`. -/
def l4LDC_thimbleDualCapPos (ε_u : ℝ) (N : ℕ) (a : Fin N) (p : SphereS2) : complexTwoSpace :=
  let σ := l4ThimbleScale ε_u N a
  (((1 - σ / 2) / (Real.sqrt 5 / 3) : ℝ) * toComplex (p.1 0) (p.1 1),
    toComplex 0 (σ * Real.sqrt 3 / 2))

/-- South parallel `.first` cap map (`p.1 2 ≤ -2/3`) at normal height `w = -i (σ_a √3 / 2)`. -/
def l4LDC_thimbleDualCapNeg (ε_u : ℝ) (N : ℕ) (a : Fin N) (p : SphereS2) : complexTwoSpace :=
  let σ := l4ThimbleScale ε_u N a
  (((1 - σ / 2) / (Real.sqrt 5 / 3) : ℝ) * toComplex (p.1 0) (p.1 1),
    toComplex 0 (-(σ * Real.sqrt 3 / 2)))

private lemma l4LDC_tc_norm_sq (p : SphereS2) :
    ‖toComplex (p.1 0) (p.1 1)‖ ^ 2 = 1 - (p.1 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [toComplex_re, toComplex_im]; linarith [l4LDC_s2_sq p]

private lemma l4LDC_tc_ne_zero_of_band {p : SphereS2} (hp : |p.1 2| ≤ 2 / 3) :
    toComplex (p.1 0) (p.1 1) ≠ 0 := by
  intro h0
  have h := l4LDC_tc_norm_sq p
  rw [h0, norm_zero, zero_pow two_ne_zero] at h
  have : (p.1 2) ^ 2 ≤ 4 / 9 := by rw [← sq_abs]; nlinarith [abs_nonneg (p.1 2)]
  linarith

theorem l4LDC_thimbleDualTorus_norm_eq {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) (p : SphereS2) :
    ‖(l4LDC_thimbleDualTorus ε_u N a p).2‖ = l4ThimbleScale ε_u N a := by
  set σ := l4ThimbleScale ε_u N a
  have hσ : 0 < σ := l4ThimbleScale_pos hε N a
  have hsq : ‖(l4LDC_thimbleDualTorus ε_u N a p).2‖ ^ 2 = σ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [l4LDC_thimbleDualTorus, toComplex_re, toComplex_im]
    calc (σ * Real.cos (l4LDC_psiAngle (p.1 2))) * (σ * Real.cos (l4LDC_psiAngle (p.1 2))) +
          (σ * Real.sin (l4LDC_psiAngle (p.1 2))) * (σ * Real.sin (l4LDC_psiAngle (p.1 2)))
        = σ ^ 2 * (Real.cos (l4LDC_psiAngle (p.1 2)) ^ 2 + Real.sin (l4LDC_psiAngle (p.1 2)) ^ 2) := by ring
      _ = σ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (l4LDC_thimbleDualTorus ε_u N a p).2]

theorem l4LDC_thimbleDualTorus_subset_box {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) (p : SphereS2) :
    l4LDC_thimbleDualTorus ε_u N a p ∈ puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u := by
  refine ⟨?_, ?_⟩
  · have ⟨hlo, hhi⟩ := l4LDC_phiSlide_bounds N a (p.1 2)
    have hφ8 := l4LDC_phi_le_eighth N a
    obtain ⟨θ, hθ⟩ := parametrizeCircle_surj (radialDirection (toComplex (p.1 0) (p.1 1)))
    change (radialDirection (toComplex (p.1 0) (p.1 1)), circleParam (l4LDC_phiSlide N a (p.1 2))) ∈ puncturedTorus
    rw [← hθ]
    exact l4Thimble_mem_puncturedTorus_of_phi_le_quarter hlo (by linarith)
  · rw [Metric.mem_ball, dist_zero_right, l4LDC_thimbleDualTorus_norm_eq hε N a p]
    have hle := l4ThimbleScale_le_div16 hε N a
    have hm : min ε_u (1 / 4 : ℝ) ≤ ε_u := min_le_left _ _; linarith

theorem l4LDC_thimbleDualTorus_disjoint_models {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    (p : SphereS2) :
    l4LDC_thimbleDualTorus ε_u N a p ∉ l4ModelStage3Surf ∧
    l4LDC_thimbleDualTorus ε_u N a p ∉ l4ModelFirstCap := by
  have hσ : 0 < l4ThimbleScale ε_u N a := l4ThimbleScale_pos hε N a
  constructor
  · rintro ⟨_, hw0⟩
    have hn := l4LDC_thimbleDualTorus_norm_eq hε N a p
    rw [hw0, norm_zero] at hn; linarith
  · rintro ⟨_, hre, him⟩
    simp only [l4LDC_thimbleDualTorus, toComplex_re, toComplex_im] at hre him
    have hs0 : p.1 2 = 0 := l4LDC_sin_psi_eq_zero_iff.mp ((mul_eq_zero.mp him).resolve_left hσ.ne')
    rw [hs0, l4LDC_psiAngle_zero, Real.cos_pi] at hre; linarith

theorem l4LDC_thimbleDualTorus_unique_secondHit {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    (p : SphereS2) :
    l4LDC_thimbleDualTorus ε_u N a p ∈ l4ModelSecondDisk ↔
    (p.1 0 = 1 ∧ p.1 1 = 0 ∧ p.1 2 = 0) := by
  have hσ : 0 < l4ThimbleScale ε_u N a := l4ThimbleScale_pos hε N a
  constructor
  · rintro ⟨hp1, _, him⟩
    simp only [l4LDC_thimbleDualTorus, toComplex_im] at him
    have hs0 : p.1 2 = 0 := l4LDC_sin_psi_eq_zero_iff.mp ((mul_eq_zero.mp him).resolve_left hσ.ne')
    have hnorm : ‖toComplex (p.1 0) (p.1 1)‖ = 1 := by
      have hsq := l4LDC_tc_norm_sq p; rw [hs0] at hsq
      nlinarith [norm_nonneg (toComplex (p.1 0) (p.1 1))]
    have hrad := radialDirection_at ⟨toComplex (p.1 0) (p.1 1), mem_sphere_zero_iff_norm.mpr hnorm⟩
    change radialDirection (toComplex (p.1 0) (p.1 1)) = 1 at hp1
    rw [hrad] at hp1
    have hval : toComplex (p.1 0) (p.1 1) = 1 := congrArg Subtype.val hp1
    exact ⟨congrArg Complex.re hval, congrArg Complex.im hval, hs0⟩
  · rintro ⟨h0, h1, h2⟩
    have htc : toComplex (p.1 0) (p.1 1) = 1 := Complex.ext h0 h1
    refine ⟨?_, ?_, ?_⟩
    · change radialDirection (toComplex (p.1 0) (p.1 1)) = 1
      rw [htc]; exact radialDirection_at 1
    · change l4ThimbleScale ε_u N a * Real.cos (l4LDC_psiAngle (p.1 2)) ≤ 0
      rw [h2, l4LDC_psiAngle_zero, Real.cos_pi]; linarith
    · change l4ThimbleScale ε_u N a * Real.sin (l4LDC_psiAngle (p.1 2)) = 0
      rw [h2, l4LDC_psiAngle_zero, Real.sin_pi, mul_zero]

theorem l4LDC_thimbleDualTorus_injOn {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N) :
    InjOn (l4LDC_thimbleDualTorus ε_u N a) {p : SphereS2 | |p.1 2| ≤ 2 / 3} := by
  have hσ : 0 < l4ThimbleScale ε_u N a := l4ThimbleScale_pos hε N a
  have hφ_pos : 0 < l4ThimblePhi N a := by unfold l4ThimblePhi; positivity
  have hφ8 := l4LDC_phi_le_eighth N a
  intro p hp q hq hEq
  have hrad := congrArg (fun z : twoTorus × ℂ => z.1.1) hEq
  have hphi := congrArg (fun z : twoTorus × ℂ => z.1.2) hEq
  have hre := congrArg (fun z : twoTorus × ℂ => z.2.re) hEq
  have him := congrArg (fun z : twoTorus × ℂ => z.2.im) hEq
  simp only [l4LDC_thimbleDualTorus, toComplex_re, toComplex_im] at hrad hphi hre him
  have hpsi : l4LDC_psiAngle (p.1 2) = l4LDC_psiAngle (q.1 2) :=
    l4LDC_cos_sin_inj_on_psi (l4LDC_psiAngle_bounds _).1 (l4LDC_psiAngle_bounds _).2
      (l4LDC_psiAngle_bounds _).1 (l4LDC_psiAngle_bounds _).2
      (mul_left_cancel₀ hσ.ne' hre) (mul_left_cancel₀ hσ.ne' him)
  have hcl : max (-1 / 3 : ℝ) (min (1 / 3) (p.1 2)) = max (-1 / 3 : ℝ) (min (1 / 3) (q.1 2)) := by
    unfold l4LDC_psiAngle at hpsi; nlinarith [Real.pi_pos]
  have hphi_eq : l4LDC_phiSlide N a (p.1 2) = l4LDC_phiSlide N a (q.1 2) :=
    (circleParam_eq_of_close (abs_lt.mpr ⟨by linarith [(l4LDC_phiSlide_bounds N a (p.1 2)).1,
      (l4LDC_phiSlide_bounds N a (q.1 2)).2], by linarith [(l4LDC_phiSlide_bounds N a (p.1 2)).2,
      (l4LDC_phiSlide_bounds N a (q.1 2)).1]⟩)).mp hphi
  have hs_eq : p.1 2 = q.1 2 := by
    change |p.1 2| ≤ 2 / 3 at hp; change |q.1 2| ≤ 2 / 3 at hq
    rcases abs_le.mp hp with ⟨hp1, hp2⟩; rcases abs_le.mp hq with ⟨hq1, hq2⟩
    by_cases h1 : p.1 2 ≤ -1 / 3
    · rw [min_eq_right (by linarith : p.1 2 ≤ 1 / 3), max_eq_left h1] at hcl
      have hq_le : q.1 2 ≤ -1 / 3 := by
        by_contra hgt; push Not at hgt
        linarith [lt_of_lt_of_le (lt_min (by norm_num : (-1 / 3 : ℝ) < 1 / 3) hgt) (le_max_right (-1 / 3 : ℝ) _)]
      have hfp : l4LDC_phiSlide N a (p.1 2) = l4ThimblePhi N a * (2 + 3 * p.1 2) := by
        unfold l4LDC_phiSlide; rw [abs_of_nonpos (by linarith), max_eq_right (by linarith),
          min_eq_right (by linarith)]; ring
      have hfq : l4LDC_phiSlide N a (q.1 2) = l4ThimblePhi N a * (2 + 3 * q.1 2) := by
        unfold l4LDC_phiSlide; rw [abs_of_nonpos (by linarith), max_eq_right (by linarith),
          min_eq_right (by linarith)]; ring
      rw [hfp, hfq] at hphi_eq; linarith [mul_left_cancel₀ hφ_pos.ne' hphi_eq]
    · by_cases h2 : 1 / 3 ≤ p.1 2
      · rw [min_eq_left h2, max_eq_right (by norm_num : (-1 / 3 : ℝ) ≤ 1 / 3)] at hcl
        have hq_ge : 1 / 3 ≤ q.1 2 := by
          by_contra hlt; push Not at hlt
          linarith [max_lt (by norm_num : (-1 / 3 : ℝ) < 1 / 3) ((min_le_right (1 / 3 : ℝ) _).trans_lt hlt)]
        have hfp : l4LDC_phiSlide N a (p.1 2) = l4ThimblePhi N a * (2 - 3 * p.1 2) := by
          unfold l4LDC_phiSlide; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith),
            min_eq_right (by linarith)]
        have hfq : l4LDC_phiSlide N a (q.1 2) = l4ThimblePhi N a * (2 - 3 * q.1 2) := by
          unfold l4LDC_phiSlide; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith),
            min_eq_right (by linarith)]
        rw [hfp, hfq] at hphi_eq; linarith [mul_left_cancel₀ hφ_pos.ne' hphi_eq]
      · push Not at h1 h2
        rw [min_eq_right h2.le, max_eq_right h1.le] at hcl
        have hq_gt : -1 / 3 < q.1 2 := by
          by_contra hle; push Not at hle
          rw [min_eq_right (by linarith : q.1 2 ≤ 1 / 3), max_eq_left hle] at hcl; linarith
        have hq_lt : q.1 2 < 1 / 3 := by
          by_contra hge; push Not at hge
          rw [min_eq_left hge, max_eq_right (by norm_num : (-1 / 3 : ℝ) ≤ 1 / 3)] at hcl; linarith
        rw [min_eq_right hq_lt.le, max_eq_right hq_gt.le] at hcl; exact hcl
  have hnorm_eq : ‖toComplex (p.1 0) (p.1 1)‖ = ‖toComplex (q.1 0) (q.1 1)‖ := by
    have hsp := l4LDC_tc_norm_sq p; have hsq := l4LDC_tc_norm_sq q; rw [hs_eq] at hsp
    nlinarith [norm_nonneg (toComplex (p.1 0) (p.1 1)), norm_nonneg (toComplex (q.1 0) (q.1 1))]
  have htc_eq : toComplex (p.1 0) (p.1 1) = toComplex (q.1 0) (q.1 1) := by
    rw [← scale_radialDirection (toComplex (p.1 0) (p.1 1)),
        ← scale_radialDirection (toComplex (q.1 0) (q.1 1)), hnorm_eq, hrad]
  apply Subtype.ext; ext i; fin_cases i
  · exact congrArg Complex.re htc_eq
  · exact congrArg Complex.im htc_eq
  · exact hs_eq

private lemma l4LDC_cap_norm_eq {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    {p : SphereS2} (hp : |p.1 2| = 2 / 3) :
    ‖(((1 - l4ThimbleScale ε_u N a / 2) / (Real.sqrt 5 / 3) : ℝ) : ℂ) *
      toComplex (p.1 0) (p.1 1)‖ = 1 - l4ThimbleScale ε_u N a / 2 := by
  have hσ_le := l4ThimbleScale_le_div16 hε N a
  have hm : min ε_u (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
  have h1s : 0 ≤ 1 - l4ThimbleScale ε_u N a / 2 := by linarith
  have hrt5 : 0 < Real.sqrt 5 / 3 := by positivity
  have hnorm_tc : ‖toComplex (p.1 0) (p.1 1)‖ = Real.sqrt 5 / 3 := by
    have hsq := l4LDC_tc_norm_sq p
    have hp2 : (p.1 2) ^ 2 = (2 / 3 : ℝ) ^ 2 := by rw [← sq_abs, hp]
    have h5 : (Real.sqrt 5 / 3) ^ 2 = 5 / 9 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    nlinarith [norm_nonneg (toComplex (p.1 0) (p.1 1))]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg h1s hrt5.le), hnorm_tc,
      div_mul_cancel₀ _ hrt5.ne']

private lemma l4LDC_thimbleDual_glue {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    {p : SphereS2} (hp : p.1 2 = 2 / 3 ∨ p.1 2 = -2 / 3) :
    (p.1 2 = 2 / 3 → TorusFactor.first.outletCoordinates (l4LDC_thimbleDualCapPos ε_u N a p) =
      l4LDC_thimbleDualTorus ε_u N a p) ∧
    (p.1 2 = -2 / 3 → TorusFactor.first.outletCoordinates (l4LDC_thimbleDualCapNeg ε_u N a p) =
      l4LDC_thimbleDualTorus ε_u N a p) := by
  have hσ_le := l4ThimbleScale_le_div16 hε N a
  have hm : min ε_u (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
  have h1s : 0 < 1 - l4ThimbleScale ε_u N a / 2 := by linarith
  have hc_pos : 0 < (1 - l4ThimbleScale ε_u N a / 2) / (Real.sqrt 5 / 3) := by positivity
  have habs : |p.1 2| = 2 / 3 := by rcases hp with h | h <;> (rw [h]; norm_num)
  have hnz := l4LDC_cap_norm_eq hε N a habs
  have hrad := l4LDC_radialDirection_mul_pos hc_pos (l4LDC_tc_ne_zero_of_band habs.le)
  constructor
  · intro hpe
    have hphi0 : l4LDC_phiSlide N a (2 / 3) = 0 := by unfold l4LDC_phiSlide; norm_num
    have hpsi : l4LDC_psiAngle (2 / 3) = Real.pi / 3 := by
      unfold l4LDC_psiAngle
      rw [min_eq_left (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3), max_eq_right (by norm_num : (-1 / 3 : ℝ) ≤ 1 / 3)]; ring
    apply Prod.ext
    · apply Prod.ext
      · change radialDirection _ = radialDirection _; exact hrad
      · change circleParam 0 = circleParam (l4LDC_phiSlide N a (p.1 2)); rw [hpe, hphi0]
    · apply Complex.ext
      · change 1 - ‖(((1 - l4ThimbleScale ε_u N a / 2) / (Real.sqrt 5 / 3) : ℝ) : ℂ) *
            toComplex (p.1 0) (p.1 1)‖ =
          l4ThimbleScale ε_u N a * Real.cos (l4LDC_psiAngle (p.1 2))
        rw [hnz, hpe, hpsi, Real.cos_pi_div_three]; ring
      · change l4ThimbleScale ε_u N a * Real.sqrt 3 / 2 =
          l4ThimbleScale ε_u N a * Real.sin (l4LDC_psiAngle (p.1 2))
        rw [hpe, hpsi, Real.sin_pi_div_three]; ring
  · intro hpe
    have hphi0 : l4LDC_phiSlide N a (-2 / 3) = 0 := by unfold l4LDC_phiSlide; norm_num
    have hpsi : l4LDC_psiAngle (-2 / 3) = 5 * Real.pi / 3 := by
      unfold l4LDC_psiAngle
      rw [min_eq_right (by norm_num : (-2 / 3 : ℝ) ≤ 1 / 3), max_eq_left (by norm_num : (-2 / 3 : ℝ) ≤ -1 / 3)]; ring
    have hcos5 : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
      rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_three]
    have hsin5 : Real.sin (5 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]
    apply Prod.ext
    · apply Prod.ext
      · change radialDirection _ = radialDirection _; exact hrad
      · change circleParam 0 = circleParam (l4LDC_phiSlide N a (p.1 2)); rw [hpe, hphi0]
    · apply Complex.ext
      · change 1 - ‖(((1 - l4ThimbleScale ε_u N a / 2) / (Real.sqrt 5 / 3) : ℝ) : ℂ) *
            toComplex (p.1 0) (p.1 1)‖ =
          l4ThimbleScale ε_u N a * Real.cos (l4LDC_psiAngle (p.1 2))
        rw [hnz, hpe, hpsi, hcos5]; ring
      · change -(l4ThimbleScale ε_u N a * Real.sqrt 3 / 2) =
          l4ThimbleScale ε_u N a * Real.sin (l4LDC_psiAngle (p.1 2))
        rw [hpe, hpsi, hsin5]; ring

/-- **5-Zone Embedded Concentric Zero-Framed Thimble Dual 2-Sphere (`l4LDC_thimbleDualSphere`)**. -/
def l4LDC_thimbleDualSphere {M : Type*} (ε_u : ℝ) (N : ℕ) (a : Fin N)
    (Ψ_torus : twoTorus × ℂ → M) (Ψ_cap : complexTwoSpace → M) (p : SphereS2) : M :=
  if 2 / 3 ≤ p.1 2 then Ψ_cap (l4LDC_thimbleDualCapPos ε_u N a p)
  else if p.1 2 ≤ -2 / 3 then Ψ_cap (l4LDC_thimbleDualCapNeg ε_u N a p)
  else Ψ_torus (l4LDC_thimbleDualTorus ε_u N a p)

theorem l4LDC_thimbleDualSphere_cap_mem {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    {p : SphereS2} (hp : 2 / 3 ≤ |p.1 2|) :
    ‖(l4LDC_thimbleDualCapPos ε_u N a p).1‖ ≤ 1 - l4ThimbleScale ε_u N a / 2 ∧
    ‖(l4LDC_thimbleDualCapNeg ε_u N a p).1‖ ≤ 1 - l4ThimbleScale ε_u N a / 2 := by
  have hσ_le := l4ThimbleScale_le_div16 hε N a
  have hm : min ε_u (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
  have hrt5 : 0 < Real.sqrt 5 / 3 := by positivity
  have hnorm_le : ‖toComplex (p.1 0) (p.1 1)‖ ≤ Real.sqrt 5 / 3 := by
    have hsq := l4LDC_tc_norm_sq p
    have hp2 : (4 / 9 : ℝ) ≤ (p.1 2) ^ 2 := by rw [← sq_abs]; nlinarith
    have h5 : (Real.sqrt 5 / 3) ^ 2 = 5 / 9 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    nlinarith [norm_nonneg (toComplex (p.1 0) (p.1 1))]
  have h1s : 0 ≤ 1 - l4ThimbleScale ε_u N a / 2 := by linarith
  have hc : 0 ≤ (1 - l4ThimbleScale ε_u N a / 2) / (Real.sqrt 5 / 3) := by positivity
  have hbd : ‖(((1 - l4ThimbleScale ε_u N a / 2) / (Real.sqrt 5 / 3) : ℝ) : ℂ) *
      toComplex (p.1 0) (p.1 1)‖ ≤ 1 - l4ThimbleScale ε_u N a / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    calc _ ≤ ((1 - l4ThimbleScale ε_u N a / 2) / (Real.sqrt 5 / 3)) * (Real.sqrt 5 / 3) :=
          mul_le_mul_of_nonneg_left hnorm_le hc
      _ = 1 - l4ThimbleScale ε_u N a / 2 := div_mul_cancel₀ _ hrt5.ne'
  exact ⟨hbd, hbd⟩

theorem l4LDC_thimbleDualSphere_continuous {M : Type*} [TopologicalSpace M]
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ) (a : Fin N)
    {Ψ_torus : twoTorus × ℂ → M} {Ψ_cap : complexTwoSpace → M}
    (hΨt : ContinuousOn Ψ_torus (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u))
    (hΨc : ContinuousOn Ψ_cap (Metric.closedBall (0 : ℂ) (1 - l4ThimbleScale ε_u N a / 2) ×ˢ
      Metric.ball (0 : ℂ) ε_u))
    (hGlue : ∀ (z : ℂ) (s : ℝ), ‖z‖ = 1 - l4ThimbleScale ε_u N a / 2 →
      (s = l4ThimbleScale ε_u N a * Real.sqrt 3 / 2 ∨
       s = -(l4ThimbleScale ε_u N a * Real.sqrt 3 / 2)) →
      Ψ_cap (z, toComplex 0 s) = Ψ_torus (TorusFactor.first.outletCoordinates (z, toComplex 0 s))) :
    Continuous (l4LDC_thimbleDualSphere ε_u N a Ψ_torus Ψ_cap) := by
  have hw_pos := l4LDC_hw_mem_ball hε N a (Or.inl rfl)
  have hw_neg := l4LDC_hw_mem_ball hε N a (Or.inr rfl)
  have hc_coord (i : Fin 3) : Continuous (fun p : SphereS2 => p.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp continuous_subtype_val
  have hc_tc : Continuous (fun p : SphereS2 => toComplex (p.1 0) (p.1 1)) :=
    Complex.equivRealProdCLM.symm.continuous.comp ((hc_coord 0).prodMk (hc_coord 1))
  let S_pos : Set SphereS2 := {p | 2 / 3 ≤ p.1 2}
  let S_neg : Set SphereS2 := {p | p.1 2 ≤ -2 / 3}
  let S_mid : Set SphereS2 := {p | |p.1 2| ≤ 2 / 3}
  have hSp_cl : IsClosed S_pos := isClosed_le continuous_const (hc_coord 2)
  have hSn_cl : IsClosed S_neg := isClosed_le (hc_coord 2) continuous_const
  have hSm_cl : IsClosed S_mid := isClosed_le (hc_coord 2).abs continuous_const
  have hf_pos : ContinuousOn (l4LDC_thimbleDualSphere ε_u N a Ψ_torus Ψ_cap) S_pos := by
    have hcomp : ContinuousOn (fun p : SphereS2 => Ψ_cap (l4LDC_thimbleDualCapPos ε_u N a p)) S_pos :=
      hΨc.comp ((continuous_const.mul hc_tc).prodMk continuous_const).continuousOn
        (fun p hp => ⟨mem_closedBall_zero_iff.mpr
          (l4LDC_thimbleDualSphere_cap_mem hε N a (hp.trans (le_abs_self _))).1, hw_pos⟩)
    exact hcomp.congr fun p hp => by simp [l4LDC_thimbleDualSphere, show 2 / 3 ≤ p.1 2 from hp]
  have hf_neg : ContinuousOn (l4LDC_thimbleDualSphere ε_u N a Ψ_torus Ψ_cap) S_neg := by
    have hcomp : ContinuousOn (fun p : SphereS2 => Ψ_cap (l4LDC_thimbleDualCapNeg ε_u N a p)) S_neg :=
      hΨc.comp ((continuous_const.mul hc_tc).prodMk continuous_const).continuousOn
        (fun p hp => ⟨mem_closedBall_zero_iff.mpr
          (l4LDC_thimbleDualSphere_cap_mem hε N a (by
            change p.1 2 ≤ -2 / 3 at hp; rw [abs_of_nonpos (by linarith)]; linarith)).2, hw_neg⟩)
    exact hcomp.congr fun p hp => by
      have hnp : ¬ (2 / 3 ≤ p.1 2) := by change p.1 2 ≤ -2 / 3 at hp; linarith
      simp [l4LDC_thimbleDualSphere, hnp, show p.1 2 ≤ -2 / 3 from hp]
  have hf_mid : ContinuousOn (l4LDC_thimbleDualSphere ε_u N a Ψ_torus Ψ_cap) S_mid := by
    have hrad_c : ContinuousOn (fun p : SphereS2 => radialDirection (toComplex (p.1 0) (p.1 1))) S_mid := by
      intro p hp
      have hne : toComplex (p.1 0) (p.1 1) ≠ 0 := l4LDC_tc_ne_zero_of_band hp
      have hsm : SmoothAt radialDirection (toComplex (p.1 0) (p.1 1)) := by
        fun_prop (disch := assumption)
      exact (ContinuousAt.comp (g := radialDirection) (f := fun q : SphereS2 => toComplex (q.1 0) (q.1 1))
        hsm.continuousAt hc_tc.continuousAt).continuousWithinAt
    have hphi_c : Continuous (l4LDC_phiSlide N a) :=
      continuous_const.mul (continuous_const.min (continuous_const.max
        (continuous_const.sub (continuous_const.mul continuous_abs))))
    have hpsi_c : Continuous l4LDC_psiAngle :=
      continuous_const.sub (continuous_const.mul (continuous_const.max (continuous_const.min continuous_id)))
    have htor_c : ContinuousOn (l4LDC_thimbleDualTorus ε_u N a) S_mid :=
      (hrad_c.prodMk (continuous_circleParam.comp (hphi_c.comp (hc_coord 2))).continuousOn).prodMk
        (Complex.equivRealProdCLM.symm.continuous.comp
          ((continuous_const.mul (Real.continuous_cos.comp (hpsi_c.comp (hc_coord 2)))).prodMk
           (continuous_const.mul (Real.continuous_sin.comp (hpsi_c.comp (hc_coord 2)))))).continuousOn
    refine (hΨt.comp htor_c (fun p _ => l4LDC_thimbleDualTorus_subset_box hε N a p)).congr ?_
    intro p hp; change |p.1 2| ≤ 2 / 3 at hp; rcases abs_le.mp hp with ⟨hp1, hp2⟩
    change l4LDC_thimbleDualSphere ε_u N a Ψ_torus Ψ_cap p = Ψ_torus (l4LDC_thimbleDualTorus ε_u N a p)
    unfold l4LDC_thimbleDualSphere; split_ifs with h1 h2
    · have hpe : p.1 2 = 2 / 3 := le_antisymm hp2 h1
      have hgl := hGlue (l4LDC_thimbleDualCapPos ε_u N a p).1 (l4ThimbleScale ε_u N a * Real.sqrt 3 / 2)
        (l4LDC_cap_norm_eq hε N a (by rw [hpe]; norm_num)) (Or.inl rfl)
      exact hgl.trans (congrArg Ψ_torus ((l4LDC_thimbleDual_glue hε N a (Or.inl hpe)).1 hpe))
    · have hpe : p.1 2 = -2 / 3 := by linarith
      have hgl := hGlue (l4LDC_thimbleDualCapNeg ε_u N a p).1 (-(l4ThimbleScale ε_u N a * Real.sqrt 3 / 2))
        (l4LDC_cap_norm_eq hε N a (by rw [hpe]; norm_num)) (Or.inr rfl)
      exact hgl.trans (congrArg Ψ_torus ((l4LDC_thimbleDual_glue hε N a (Or.inr hpe)).2 hpe))
    · rfl
  refine continuousOn_univ.mp ?_
  have huniv : (univ : Set SphereS2) = (S_pos ∪ S_neg) ∪ S_mid := by
    ext p; simp only [mem_univ, mem_union, true_iff]
    by_cases h1 : 2 / 3 ≤ p.1 2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : p.1 2 ≤ -2 / 3
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (show |p.1 2| ≤ 2 / 3 from abs_le.mpr
          ⟨by linarith [not_le.mp h2], by linarith [not_le.mp h1]⟩)
  rw [huniv]
  exact ((hf_pos.union_of_isClosed hf_neg hSp_cl hSn_cl).union_of_isClosed
    hf_mid (hSp_cl.union hSn_cl) hSm_cl)

/-- **Master Embedded Concentric Zero-Framed Dual 2-Sphere Theorem (`l4LDC_thimbleDualSphere_family`)**. -/
theorem l4LDC_thimbleDualSphere_family {M : Type*} [TopologicalSpace M]
    {ε_u : ℝ} (hε : 0 < ε_u) (N : ℕ)
    {Ψ_torus : twoTorus × ℂ → M} {Ψ_cap : complexTwoSpace → M}
    (hΨt_cont : ContinuousOn Ψ_torus (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u))
    (hΨc_cont : ContinuousOn Ψ_cap (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) ε_u))
    (hΨt_inj : InjOn Ψ_torus (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u))
    (hΨc_inj : InjOn Ψ_cap (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) ε_u))
    (hOverlap : ∀ (q : twoTorus × ℂ) (x : complexTwoSpace),
      q ∈ puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u →
      x ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) ε_u →
      Ψ_torus q = Ψ_cap x → q = TorusFactor.first.outletCoordinates x)
    (hGlue : ∀ (a : Fin N) (z : ℂ) (s : ℝ), ‖z‖ = 1 - l4ThimbleScale ε_u N a / 2 →
      (s = l4ThimbleScale ε_u N a * Real.sqrt 3 / 2 ∨
       s = -(l4ThimbleScale ε_u N a * Real.sqrt 3 / 2)) →
      Ψ_cap (z, toComplex 0 s) = Ψ_torus (TorusFactor.first.outletCoordinates (z, toComplex 0 s))) :
    ∃ (S : Fin N → C(SphereS2, M)) (M_disk : Fin N → C(ClosedD2, M)),
      (∀ a, Function.Injective (S a)) ∧
      Pairwise (fun a b => Disjoint (range (S a)) (range (S b))) ∧
      (∀ a, Disjoint (range (S a))
        (Ψ_torus '' (l4ModelStage3Surf ∩ (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u)))) ∧
      (∀ a, Disjoint (range (S a))
        (Ψ_torus '' (l4ModelFirstCap ∩ (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u)) ∪
         Ψ_cap '' (Metric.closedBall (0 : ℂ) 1 ×ˢ {(0 : ℂ)}))) ∧
      (∀ a p, S a p ∈ Ψ_torus '' (l4ModelSecondDisk ∩ (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u)) ↔
        (p.1 0 = 1 ∧ p.1 1 = 0 ∧ p.1 2 = 0)) ∧
      (∀ a, Function.Injective (M_disk a)) ∧
      Pairwise (fun a b => Disjoint (range (M_disk a)) (range (M_disk b))) ∧
      (∀ a, Disjoint (range (M_disk a))
        (Ψ_torus '' (l4ModelStage3Surf ∩ (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u)) ∪
         Ψ_torus '' (l4ModelFirstCap ∩ (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u)) ∪
         Ψ_cap '' (Metric.closedBall (0 : ℂ) 1 ×ˢ {(0 : ℂ)}) ∪
         Ψ_torus '' (l4ModelSecondDisk ∩ (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u)))) ∧
      (∀ a, range (S a) ⊆
        Ψ_torus '' (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u) ∪
        Ψ_cap '' (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) ε_u)) ∧
      (∀ a, range (M_disk a) ⊆ range (S a)) := by
  classical
  have hσ_inj : Function.Injective (l4ThimbleScale ε_u N) := by
    intro a b hEq; by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [l4ThimbleScale_strict_step hε h, l4ThimbleScale_pos hε N a]
    · linarith [l4ThimbleScale_strict_step hε h, l4ThimbleScale_pos hε N b]
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrt5_pos : 0 < Real.sqrt 5 / 3 := by positivity
  have hcap_mem_box : ∀ (a : Fin N) (p : SphereS2), 2 / 3 ≤ |p.1 2| →
      l4LDC_thimbleDualCapPos ε_u N a p ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) ε_u ∧
      l4LDC_thimbleDualCapNeg ε_u N a p ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) ε_u := by
    intro a p hp
    have hb := l4LDC_thimbleDualSphere_cap_mem hε N a hp
    have hσ := l4ThimbleScale_pos hε N a
    exact ⟨⟨mem_closedBall_zero_iff.mpr (by linarith [hb.1]), l4LDC_hw_mem_ball hε N a (Or.inl rfl)⟩,
           ⟨mem_closedBall_zero_iff.mpr (by linarith [hb.2]), l4LDC_hw_mem_ball hε N a (Or.inr rfl)⟩⟩
  have hCap_ne_im0 : ∀ (a : Fin N) (p : SphereS2) (q : twoTorus × ℂ),
      q ∈ puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u → q.2.im = 0 →
      (2 / 3 ≤ p.1 2 → Ψ_torus q ≠ Ψ_cap (l4LDC_thimbleDualCapPos ε_u N a p)) ∧
      (p.1 2 ≤ -2 / 3 → Ψ_torus q ≠ Ψ_cap (l4LDC_thimbleDualCapNeg ε_u N a p)) := by
    intro a p q hqb hqim; have hσ := l4ThimbleScale_pos hε N a
    constructor
    · intro hp hEq
      have him := congrArg (fun z : twoTorus × ℂ => z.2.im)
        (hOverlap q _ hqb (hcap_mem_box a p (hp.trans (le_abs_self _))).1 hEq)
      simp only [TorusFactor.outletCoordinates, l4LDC_thimbleDualCapPos, toComplex_im, hqim] at him
      nlinarith
    · intro hp hEq
      have hpa : 2 / 3 ≤ |p.1 2| := by rw [abs_of_nonpos (by linarith)]; linarith
      have him := congrArg (fun z : twoTorus × ℂ => z.2.im)
        (hOverlap q _ hqb (hcap_mem_box a p hpa).2 hEq)
      simp only [TorusFactor.outletCoordinates, l4LDC_thimbleDualCapNeg, toComplex_im, hqim] at him
      nlinarith
  have hS_cont (a : Fin N) : Continuous (l4LDC_thimbleDualSphere ε_u N a Ψ_torus Ψ_cap) :=
    l4LDC_thimbleDualSphere_continuous hε N a hΨt_cont
      (hΨc_cont.mono (prod_mono (Metric.closedBall_subset_closedBall
        (by linarith [l4ThimbleScale_pos hε N a])) Subset.rfl))
      (hGlue a)
  let S : Fin N → C(SphereS2, M) := fun a => ⟨l4LDC_thimbleDualSphere ε_u N a Ψ_torus Ψ_cap, hS_cont a⟩
  let M_disk : Fin N → C(ClosedD2, M) := fun a =>
    ⟨fun u => S a (l4LDC_stereoInv 6 u.1),
      (hS_cont a).comp ((l4LDC_stereoInv_continuous 6).comp continuous_subtype_val)⟩
  have hJoint_inj : ∀ (a b : Fin N) (p q : SphereS2), S a p = S b q → a = b ∧ p = q := by
    have hCapSame_inj : ∀ (sgn : ℝ), sgn ≠ 0 →
        ∀ (a b : Fin N) (p q : SphereS2),
        (0 < sgn → 2 / 3 ≤ p.1 2 ∧ 2 / 3 ≤ q.1 2) →
        (sgn < 0 → p.1 2 ≤ -2 / 3 ∧ q.1 2 ≤ -2 / 3) →
        (((1 - l4ThimbleScale ε_u N a / 2) / (Real.sqrt 5 / 3) : ℝ) * toComplex (p.1 0) (p.1 1),
          toComplex 0 (sgn * (l4ThimbleScale ε_u N a * Real.sqrt 3 / 2))) =
        (((1 - l4ThimbleScale ε_u N b / 2) / (Real.sqrt 5 / 3) : ℝ) * toComplex (q.1 0) (q.1 1),
          toComplex 0 (sgn * (l4ThimbleScale ε_u N b * Real.sqrt 3 / 2))) →
        a = b ∧ p = q := by
      intro sgn hsgn a b p q hpos hneg hin
      have hw := congrArg (fun x : complexTwoSpace => x.2.im) hin
      simp only [toComplex_im] at hw
      have hab : a = b := hσ_inj (by
        have h1 := mul_left_cancel₀ hsgn hw; nlinarith)
      subst hab
      have h1s : 0 < 1 - l4ThimbleScale ε_u N a / 2 := by
        have := l4ThimbleScale_le_div16 hε N a
        have : min ε_u (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _; linarith
      have hc_ne : (((1 - l4ThimbleScale ε_u N a / 2) / (Real.sqrt 5 / 3) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (div_pos h1s hrt5_pos).ne'
      have htc := mul_left_cancel₀ hc_ne (congrArg Prod.fst hin)
      have h0 : p.1 0 = q.1 0 := congrArg Complex.re htc
      have h1 : p.1 1 = q.1 1 := congrArg Complex.im htc
      have h2 : p.1 2 = q.1 2 := by
        have hsp := l4LDC_s2_sq p; have hsq := l4LDC_s2_sq q; rw [h0, h1] at hsp
        rcases lt_or_gt_of_ne hsgn with hn | hp
        · have ⟨hpn, hqn⟩ := hneg hn; nlinarith
        · have ⟨hpp, hqp⟩ := hpos hp; nlinarith
      exact ⟨rfl, Subtype.ext (by ext i; fin_cases i; exact h0; exact h1; exact h2)⟩
    have hTorCap_ne : ∀ (a : Fin N) (p : SphereS2) (x : complexTwoSpace),
        |p.1 2| < 2 / 3 → x ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) ε_u →
        x.2.re = 0 → Ψ_torus (l4LDC_thimbleDualTorus ε_u N a p) ≠ Ψ_cap x := by
      intro a p x hp hxb hxre hEq
      have hphi := congrArg (fun z : twoTorus × ℂ => z.1.2)
        (hOverlap _ x (l4LDC_thimbleDualTorus_subset_box hε N a p) hxb hEq)
      simp only [l4LDC_thimbleDualTorus, TorusFactor.outletCoordinates, TorusFactor.permute, hxre] at hphi
      have hphi0 : l4LDC_phiSlide N a (p.1 2) = 0 :=
        (circleParam_eq_of_close (abs_lt.mpr ⟨by linarith [(l4LDC_phiSlide_bounds N a (p.1 2)).1],
          by linarith [(l4LDC_phiSlide_bounds N a (p.1 2)).2, l4LDC_phi_le_eighth N a]⟩)).mp hphi
      have hφ_pos : 0 < l4ThimblePhi N a := by unfold l4ThimblePhi; positivity
      have hpos_slide : 0 < l4LDC_phiSlide N a (p.1 2) := by
        unfold l4LDC_phiSlide
        exact mul_pos hφ_pos (lt_min (by norm_num) (lt_of_lt_of_le (by linarith) (le_max_right _ _)))
      linarith
    have hPN_ne : ∀ (a b : Fin N) (p q : SphereS2), 2 / 3 ≤ p.1 2 → q.1 2 ≤ -2 / 3 →
        Ψ_cap (l4LDC_thimbleDualCapPos ε_u N a p) ≠ Ψ_cap (l4LDC_thimbleDualCapNeg ε_u N b q) := by
      intro a b p q hp hq hEq
      have hqa : 2 / 3 ≤ |q.1 2| := by rw [abs_of_nonpos (by linarith)]; linarith
      have hw := congrArg (fun x : complexTwoSpace => x.2.im)
        (hΨc_inj (hcap_mem_box a p (hp.trans (le_abs_self _))).1 (hcap_mem_box b q hqa).2 hEq)
      simp only [l4LDC_thimbleDualCapPos, l4LDC_thimbleDualCapNeg, toComplex_im] at hw
      have := l4ThimbleScale_pos hε N a; have := l4ThimbleScale_pos hε N b; nlinarith
    intro a b p q hEq
    change l4LDC_thimbleDualSphere ε_u N a Ψ_torus Ψ_cap p =
      l4LDC_thimbleDualSphere ε_u N b Ψ_torus Ψ_cap q at hEq
    unfold l4LDC_thimbleDualSphere at hEq
    split_ifs at hEq with hp1 hq1 hq2 hp2 hq1' hq2' hq1'' hq2''
    · have hin := hΨc_inj
        (hcap_mem_box a p (hp1.trans (le_abs_self _))).1
        (hcap_mem_box b q (hq1.trans (le_abs_self _))).1 hEq
      exact hCapSame_inj 1 one_ne_zero a b p q (fun _ => ⟨hp1, hq1⟩) (fun h => by linarith)
        (by simpa [l4LDC_thimbleDualCapPos] using hin)
    · exact absurd hEq (hPN_ne a b p q hp1 hq2)
    · exact absurd hEq.symm (hTorCap_ne b q _ (abs_lt.mpr ⟨by linarith, by linarith⟩)
        (hcap_mem_box a p (hp1.trans (le_abs_self _))).1 (by simp [l4LDC_thimbleDualCapPos]))
    · exact absurd hEq.symm (hPN_ne b a q p hq1' hp2)
    · have hin := hΨc_inj
        (hcap_mem_box a p (by rw [abs_of_nonpos (by linarith)]; linarith)).2
        (hcap_mem_box b q (by rw [abs_of_nonpos (by linarith)]; linarith)).2 hEq
      exact hCapSame_inj (-1) (by norm_num) a b p q (fun h => by linarith) (fun _ => ⟨hp2, hq2'⟩)
        (by simpa [l4LDC_thimbleDualCapNeg] using hin)
    · exact absurd hEq.symm (hTorCap_ne b q _ (abs_lt.mpr ⟨by linarith, by linarith⟩)
        (hcap_mem_box a p (by rw [abs_of_nonpos (by linarith)]; linarith)).2 (by simp [l4LDC_thimbleDualCapNeg]))
    · exact absurd hEq (hTorCap_ne a p _ (abs_lt.mpr ⟨by linarith, by linarith⟩)
        (hcap_mem_box b q (hq1''.trans (le_abs_self _))).1 (by simp [l4LDC_thimbleDualCapPos]))
    · exact absurd hEq (hTorCap_ne a p _ (abs_lt.mpr ⟨by linarith, by linarith⟩)
        (hcap_mem_box b q (by rw [abs_of_nonpos (by linarith)]; linarith)).2 (by simp [l4LDC_thimbleDualCapNeg]))
    · have hin := hΨt_inj (l4LDC_thimbleDualTorus_subset_box hε N a p)
        (l4LDC_thimbleDualTorus_subset_box hε N b q) hEq
      have hn := congrArg (fun z : twoTorus × ℂ => ‖z.2‖) hin
      rw [l4LDC_thimbleDualTorus_norm_eq hε N a p, l4LDC_thimbleDualTorus_norm_eq hε N b q] at hn
      have hab : a = b := hσ_inj hn; subst hab
      have hp_band : |p.1 2| ≤ 2 / 3 := abs_le.mpr ⟨by linarith [not_le.mp hp2], by linarith [not_le.mp hp1]⟩
      have hq_band : |q.1 2| ≤ 2 / 3 := abs_le.mpr ⟨by linarith [not_le.mp hq2''], by linarith [not_le.mp hq1'']⟩
      exact ⟨rfl, l4LDC_thimbleDualTorus_injOn hε N a hp_band hq_band hin⟩
  have hS_inj : ∀ a, Function.Injective (S a) := fun a p q h => (hJoint_inj a a p q h).2
  have hS_pw : Pairwise (fun a b => Disjoint (range (S a)) (range (S b))) := by
    intro a b hab; rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩; exact hab (hJoint_inj a b p q hEq.symm).1
  have hS_stage3 : ∀ a, Disjoint (range (S a))
      (Ψ_torus '' (l4ModelStage3Surf ∩ (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u))) := by
    intro a; rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, ⟨hq_s, hq_b⟩, hEq⟩
    change _ = l4LDC_thimbleDualSphere ε_u N a Ψ_torus Ψ_cap p at hEq
    unfold l4LDC_thimbleDualSphere at hEq; split_ifs at hEq with hp1 hp2
    · exact (hCap_ne_im0 a p q hq_b (by simp [hq_s.2])).1 hp1 hEq
    · exact (hCap_ne_im0 a p q hq_b (by simp [hq_s.2])).2 hp2 hEq
    · exact (l4LDC_thimbleDualTorus_disjoint_models hε N a p).1
        ((hΨt_inj hq_b (l4LDC_thimbleDualTorus_subset_box hε N a p) hEq) ▸ hq_s)
  have hS_first : ∀ a, Disjoint (range (S a))
      (Ψ_torus '' (l4ModelFirstCap ∩ (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u)) ∪
       Ψ_cap '' (Metric.closedBall (0 : ℂ) 1 ×ˢ {(0 : ℂ)})) := by
    intro a; rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ (⟨q, ⟨hq_f, hq_b⟩, hEq⟩ | ⟨x, ⟨hx1, hx2⟩, hEq⟩)
    · change _ = l4LDC_thimbleDualSphere ε_u N a Ψ_torus Ψ_cap p at hEq
      unfold l4LDC_thimbleDualSphere at hEq; split_ifs at hEq with hp1 hp2
      · exact (hCap_ne_im0 a p q hq_b hq_f.2.2).1 hp1 hEq
      · exact (hCap_ne_im0 a p q hq_b hq_f.2.2).2 hp2 hEq
      · exact (l4LDC_thimbleDualTorus_disjoint_models hε N a p).2
          ((hΨt_inj hq_b (l4LDC_thimbleDualTorus_subset_box hε N a p) hEq) ▸ hq_f)
    · rw [mem_singleton_iff] at hx2
      have hxb : x ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) ε_u :=
        ⟨hx1, by rw [hx2, Metric.mem_ball, dist_self]; exact hε⟩
      change _ = l4LDC_thimbleDualSphere ε_u N a Ψ_torus Ψ_cap p at hEq
      unfold l4LDC_thimbleDualSphere at hEq; split_ifs at hEq with hp1 hp2
      · have hw := congrArg (fun z : complexTwoSpace => z.2.im)
          (hΨc_inj hxb (hcap_mem_box a p (hp1.trans (le_abs_self _))).1 hEq)
        simp [l4LDC_thimbleDualCapPos, hx2] at hw
        have := l4ThimbleScale_pos hε N a; nlinarith
      · have hw := congrArg (fun z : complexTwoSpace => z.2.im)
          (hΨc_inj hxb (hcap_mem_box a p (by rw [abs_of_nonpos (by linarith)]; linarith)).2 hEq)
        simp [l4LDC_thimbleDualCapNeg, hx2] at hw
        have := l4ThimbleScale_pos hε N a; nlinarith
      · have hout := hOverlap _ x (l4LDC_thimbleDualTorus_subset_box hε N a p) hxb hEq.symm
        exact (l4LDC_thimbleDualTorus_disjoint_models hε N a p).2 (by
          rw [hout]; refine ⟨by simp [TorusFactor.outletCoordinates, TorusFactor.permute, hx2, circleParam_zero],
            ?_, by simp [TorusFactor.outletCoordinates, hx2]⟩
          simp only [TorusFactor.outletCoordinates, TorusFactor.signedDistance, id_eq, toComplex_re]
          linarith [mem_closedBall_zero_iff.mp hx1])
  have hS_sec : ∀ a p, S a p ∈
      Ψ_torus '' (l4ModelSecondDisk ∩ (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u)) ↔
      (p.1 0 = 1 ∧ p.1 1 = 0 ∧ p.1 2 = 0) := by
    intro a p; constructor
    · rintro ⟨q, ⟨hq_s, hq_b⟩, hEq⟩
      change _ = l4LDC_thimbleDualSphere ε_u N a Ψ_torus Ψ_cap p at hEq
      unfold l4LDC_thimbleDualSphere at hEq; split_ifs at hEq with hp1 hp2
      · exact False.elim ((hCap_ne_im0 a p q hq_b hq_s.2.2).1 hp1 hEq)
      · exact False.elim ((hCap_ne_im0 a p q hq_b hq_s.2.2).2 hp2 hEq)
      · exact (l4LDC_thimbleDualTorus_unique_secondHit hε N a p).mp
          ((hΨt_inj hq_b (l4LDC_thimbleDualTorus_subset_box hε N a p) hEq) ▸ hq_s)
    · rintro ⟨h0, h1, h2⟩
      refine ⟨l4LDC_thimbleDualTorus ε_u N a p,
        ⟨(l4LDC_thimbleDualTorus_unique_secondHit hε N a p).mpr ⟨h0, h1, h2⟩,
         l4LDC_thimbleDualTorus_subset_box hε N a p⟩, ?_⟩
      change _ = l4LDC_thimbleDualSphere ε_u N a Ψ_torus Ψ_cap p
      simp [l4LDC_thimbleDualSphere, show ¬ (2 / 3 ≤ p.1 2) by linarith, show ¬ (p.1 2 ≤ -2 / 3) by linarith]
  have hS_sub : ∀ a, range (S a) ⊆
      Ψ_torus '' (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u) ∪
      Ψ_cap '' (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) ε_u) := by
    rintro a _ ⟨p, rfl⟩; change l4LDC_thimbleDualSphere ε_u N a Ψ_torus Ψ_cap p ∈ _
    unfold l4LDC_thimbleDualSphere; split_ifs with hp1 hp2
    · exact Or.inr (mem_image_of_mem _ (hcap_mem_box a p (hp1.trans (le_abs_self _))).1)
    · exact Or.inr (mem_image_of_mem _ (hcap_mem_box a p (by rw [abs_of_nonpos (by linarith)]; linarith)).2)
    · exact Or.inl (mem_image_of_mem _ (l4LDC_thimbleDualTorus_subset_box hε N a p))
  refine ⟨S, M_disk, hS_inj, hS_pw, hS_stage3, hS_first, hS_sec, ?_, ?_, ?_, hS_sub, ?_⟩
  · intro a u v hEq
    exact Subtype.ext (l4LDC_stereoInv_injective (by norm_num : (0 : ℝ) < 6) (hS_inj a hEq))
  · intro a b hab
    refine (hS_pw hab).mono ?_ ?_
    · rintro _ ⟨u, rfl⟩; exact ⟨l4LDC_stereoInv 6 u.1, rfl⟩
    · rintro _ ⟨v, rfl⟩; exact ⟨l4LDC_stereoInv 6 v.1, rfl⟩
  · intro a; rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ (((h3 | h1a) | h1b) | h2)
    · exact Set.disjoint_left.mp (hS_stage3 a) ⟨l4LDC_stereoInv 6 u.1, rfl⟩ h3
    · exact Set.disjoint_left.mp (hS_first a) ⟨l4LDC_stereoInv 6 u.1, rfl⟩ (Or.inl h1a)
    · exact Set.disjoint_left.mp (hS_first a) ⟨l4LDC_stereoInv 6 u.1, rfl⟩ (Or.inr h1b)
    · linarith [((hS_sec a (l4LDC_stereoInv 6 u.1)).mp h2).1, l4LDC_stereoInv_fst_lt_one 6 u.1]
  · rintro a _ ⟨u, rfl⟩; exact ⟨l4LDC_stereoInv 6 u.1, rfl⟩

end ZeroFramedThimbleDualSphere

/-! ## Section 3 — Integration with AGY #36's `SwarmL4BodyClearDiskFamily` -/

section BodyClearIntegration

/-- **Guide-Arc + Concentric Embedded Dual Pairing (`l4LDC_bodyClear_guideArcs_and_concentricDuals`)**. -/
theorem l4LDC_bodyClear_guideArcs_and_concentricDuals
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    {T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k}
    {ε_T : ControlRadius}
    (F : SwarmL4BodyClearDiskFamily (OG := OG) (N₀ := N₀) (N_sep := N_sep) T
      (chainControlRadius ε_T 3 (by omega)))
    (j : Σ k : OG.κ, (T k).tower.Terminal)
    (S_cross : Set Euc2) (hS_sub : S_cross ⊆ F.specialPreimages j)
    {ε_u : ℝ} (hε : 0 < ε_u)
    {Ψ_torus : twoTorus × ℂ → M} {Ψ_cap : complexTwoSpace → M}
    {U_pkt Z_other : Set M} (hUZ : Disjoint U_pkt Z_other)
    (hΨt_sub : Ψ_torus '' (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u) ⊆ U_pkt)
    (hΨc_sub : Ψ_cap '' (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) ε_u) ⊆ U_pkt)
    (hΨt_cont : ContinuousOn Ψ_torus (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u))
    (hΨc_cont : ContinuousOn Ψ_cap (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) ε_u))
    (hΨt_inj : InjOn Ψ_torus (puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u))
    (hΨc_inj : InjOn Ψ_cap (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) ε_u))
    (hOverlap : ∀ (q : twoTorus × ℂ) (x : complexTwoSpace),
      q ∈ puncturedTorus ×ˢ Metric.ball (0 : ℂ) ε_u →
      x ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) ε_u →
      Ψ_torus q = Ψ_cap x → q = TorusFactor.first.outletCoordinates x)
    (hGlue : ∀ (z : ℂ) (s : ℝ), 1 / 2 < ‖z‖ → ‖z‖ < 1 → |s| < ε_u →
      Ψ_cap (z, toComplex 0 s) = Ψ_torus (TorusFactor.first.outletCoordinates (z, toComplex 0 s))) :
    S_cross.Finite ∧ S_cross ⊆ OpenD2 ∧
    (∃ (N : ℕ) (_e : S_cross ≃ Fin N)
       (β : S_cross → ℝ → Euc2)
       (S_loc : Fin N → C(SphereS2, M))
       (M_loc : Fin N → C(ClosedD2, M)),
      (∀ p : S_cross, ContDiff ℝ ∞ (β p) ∧ Function.Injective (β p) ∧
        β p 0 = p.1 ∧ ‖β p 1‖ = 1) ∧
      Pairwise (fun p₁ p₂ : S_cross => Disjoint (β p₁ '' Set.Icc 0 1) (β p₂ '' Set.Icc 0 1)) ∧
      (∀ (p : S_cross) (q : Euc2), q ∈ F.specialPreimages j → q ≠ p.1 →
        q ∉ β p '' Set.Icc 0 1) ∧
      (∀ a, Function.Injective (S_loc a) ∧ range (S_loc a) ⊆ U_pkt ∧
        Disjoint (range (S_loc a)) Z_other) ∧
      Pairwise (fun a b => Disjoint (range (S_loc a)) (range (S_loc b))) ∧
      (∀ a, Function.Injective (M_loc a) ∧ range (M_loc a) ⊆ U_pkt ∧
        Disjoint (range (M_loc a)) Z_other) ∧
      Pairwise (fun a b => Disjoint (range (M_loc a)) (range (M_loc b)))) ∧
    HasControlDiameter r ε_T
      (F.packet j.1 ∪ ⋃ l : {l : OG.κ // (F.packet j.1 ∩ F.packet l).Nonempty}, F.packet l.1) := by
  classical
  let S_fam : (Σ k : OG.κ, (T k).tower.Terminal) → Set Euc2 := fun j' =>
    if j' = j then S_cross else ∅
  have hSfam_sub : ∀ j', S_fam j' ⊆ F.specialPreimages j' := fun j' => by
    dsimp only [S_fam]; split_ifs with h
    · subst h; exact hS_sub
    · exact empty_subset _
  obtain ⟨_, _, hSpec, hArcs, hStar⟩ :=
    l4DualElim_bodyClear_locallyFinite_crossings hGW_sub hNlf F S_fam hSfam_sub
  have hFin : S_cross.Finite := (hSpec j).1.subset hS_sub
  have hOpen : S_cross ⊆ OpenD2 := hS_sub.trans (hSpec j).2
  obtain ⟨β₀, hβcd, hβinj, hβ0, hβ1, _, hβpw, hβav⟩ := hArcs j
  have hSf_eq : S_fam j = S_cross := by simp [S_fam]
  let liftPt : S_cross → S_fam j := fun p => ⟨p.1, hSf_eq.symm ▸ p.2⟩
  let β : S_cross → ℝ → Euc2 := fun p => β₀ (liftPt p)
  let _ : Finite S_cross := hFin.to_subtype
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin S_cross
  have hGlue_a : ∀ (a : Fin N) (z : ℂ) (s : ℝ), ‖z‖ = 1 - l4ThimbleScale ε_u N a / 2 →
      (s = l4ThimbleScale ε_u N a * Real.sqrt 3 / 2 ∨
       s = -(l4ThimbleScale ε_u N a * Real.sqrt 3 / 2)) →
      Ψ_cap (z, toComplex 0 s) = Ψ_torus (TorusFactor.first.outletCoordinates (z, toComplex 0 s)) := by
    intro a z s hz hs
    have hσ := l4ThimbleScale_pos hε N a
    have hσ_le := l4ThimbleScale_le_div16 hε N a
    have hm1 : min ε_u (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
    have hm2 : min ε_u (1 / 4 : ℝ) ≤ ε_u := min_le_left _ _
    have hrt3 : Real.sqrt 3 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have hrt3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    refine hGlue z s (by linarith) (by linarith) ?_
    rcases hs with rfl | rfl
    · rw [abs_of_nonneg (by positivity)]; nlinarith
    · rw [abs_neg, abs_of_nonneg (by positivity)]; nlinarith
  obtain ⟨S_loc, M_loc, hSi, hSpw, _, _, _, hMi, hMpw, _, hSsub, hMsub⟩ :=
    l4LDC_thimbleDualSphere_family hε N hΨt_cont hΨc_cont hΨt_inj hΨc_inj hOverlap hGlue_a
  have hS_in_U : ∀ a, range (S_loc a) ⊆ U_pkt := fun a =>
    (hSsub a).trans (union_subset hΨt_sub hΨc_sub)
  have hM_in_U : ∀ a, range (M_loc a) ⊆ U_pkt := fun a =>
    (hMsub a).trans (hS_in_U a)
  refine ⟨hFin, hOpen, ⟨N, e, β, S_loc, M_loc, ?_, ?_, ?_, ?_, hSpw, ?_, hMpw⟩, hStar j.1⟩
  · intro p; exact ⟨hβcd _, hβinj _, hβ0 _, hβ1 _⟩
  · intro p₁ p₂ hne
    exact hβpw (show liftPt p₁ ≠ liftPt p₂ from fun h => hne (Subtype.ext (congrArg (fun x : S_fam j => x.1) h)))
  · intro p q hq hqp; exact hβav (liftPt p) q hq hqp
  · intro a; exact ⟨hSi a, hS_in_U a, Set.disjoint_of_subset_left (hS_in_U a) hUZ⟩
  · intro a; exact ⟨hMi a, hM_in_U a, Set.disjoint_of_subset_left (hM_in_U a) hUZ⟩

end BodyClearIntegration

#print axioms l4LDC_stereoInvRaw_contDiff
#print axioms l4LDC_stereoInv_injective
#print axioms l4LDC_modelZeroFramedMeridianDisk_properties
#print axioms l4LDC_modelZeroFramedMeridianDisk_disjoint_concentric
#print axioms l4LDC_thimbleDualTorus_norm_eq
#print axioms l4LDC_thimbleDualTorus_subset_box
#print axioms l4LDC_thimbleDualTorus_disjoint_models
#print axioms l4LDC_thimbleDualTorus_unique_secondHit
#print axioms l4LDC_thimbleDualTorus_injOn
#print axioms l4LDC_thimbleDualSphere_continuous
#print axioms l4LDC_thimbleDualSphere_family
#print axioms l4LDC_bodyClear_guideArcs_and_concentricDuals

end Poincare4DModern.Core
