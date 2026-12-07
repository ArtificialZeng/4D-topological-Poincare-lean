import Poincare4DModern.Core.OAI_SwarmL4Teardrop_ModelStage4D
import Poincare4DModern.Core.OAI_SwarmL4Teardrop_StarDisk4D
import Poincare4DModern.Core.OAI_SwarmL4BodyPush_SymSlit4D
import Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_TeardropDisk4D

/-!
# Frontier #5 Teardrop Outlet Disks — Module 2A: Single-Kink Neck Geometry, Normal Framing & Raw Teardrop Disk (`OAI_SwarmL4Teardrop_NeckGeometry4D`)

Builds the complete, zero-`sorry` single-kink raw resolution and `.second` teardrop disk geometry
in `ℂ × ℂ` on top of our `tdSmoothAbs` / `tdBranchChart` (`OAI_SwarmL4Teardrop_ModelStage4D`),
`tdStarShapedDisk_exists` (`OAI_SwarmL4Teardrop_StarDisk4D`), and `l4BodyPush_symSlitCompactification` /
`l4BodyPush_starShapedDisk_with_collar` / `l4BodyPush_nullhomotopic_pos_col1_det`:

1. **Section 1 — Thickening & Embedding Lemmas for `tdResCyl`, `tdThickRes`, `tdCapParam`**:
   - `tdThickRes_thickening`, `tdResCyl_embeddingOn`, `tdCapParam_embeddingOn`, `tdResCyl_eq_capParam_iff`.
2. **Section 2 — Sign-Symmetric Branch Chart `tdSymBranchChart σ flipped`**:
   - Handles both `flipped = false` and `flipped = true` via `fsKinkSymmetry` in one uniform formula;
   - Exact real-plane agreement (`tdSymBranchChart_real_eq`), cone formulas matching `l_sym`,
     inward teardrop derivative (`tdNeck_inward_dot_pos`), orthogonal normal-plane `η`-derivative
     (`tdNeck_eta_deriv_normalPlane`), and exact Block-2 determinant identity (`tdNeck_normal_det_pos`).
3. **Section 3 — Outer Teardrop Curve & `θ`-Derivative**:
   - Positive star-shaped velocity along `b(s) = (1 - r s)/(1 + r s)` (`tdOuter_starVel_pos`) and
     exact orthogonal normal-plane `θ`-derivative (`tdOuter_theta_deriv_normalPlane`).
4. **Section 4 — Raw Single-Kink Teardrop Curve, Blended Thickening & Zero-Winding Disk**:
   - `tdSingleKink_raw_teardrop_data`: constructs `d₂_raw`, `w₂_raw`, `s_torus`, proves 3-way
     disjointness (`kinkCoreRaw`, `tdCapParam`, `tdResCyl`), proves `ThickeningAt` on both torus axes,
     and discharges `NullhomotopicIn (isomorphismLocus ℂ ℂ)` via `l4BodyPush_nullhomotopic_pos_col1_det`.
   - `tdSingleKink_radialTeardropDisk_exists`: applies our `tdStarShapedDisk_exists` directly to the
     same rounded teardrop curve `γ_raw`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Cap Intersection Characterization for `tdResCyl` and `tdCapParam` -/

section TdResolutionCylinder

lemma tdResCyl_eq_capParam_iff {t : ℝ} (ht : 0 < t) {x : openCylinder} {z : ℂ} :
    tdResCyl t x = tdCapParam t z ↔ x.2 = 0 ∧ z = x.1.val := by
  constructor
  · intro he
    rcases x with ⟨u, d⟩
    have h2 : d • u.val = 0 := by simpa [tdResCyl, tdCapParam] using congrArg Prod.snd he
    have hd : d = 0 := (smul_eq_zero.mp h2).resolve_right (unitSphere.ne u)
    subst hd
    refine ⟨rfl, ?_⟩
    have h1 := congrArg Prod.fst he
    simp only [tdResCyl, tdCapParam, tdSmoothAbs_zero ht] at h1
    exact (smul_right_injective ℂ ht.ne' h1).symm
  · rintro ⟨hd, rfl⟩
    rcases x with ⟨u, d⟩; dsimp only at hd; subst hd
    simp [tdResCyl, tdCapParam, tdSmoothAbs_zero ht]

end TdResolutionCylinder

/-! ## Section 2 — Sign-Symmetric Branch Chart `tdSymBranchChart` & Neck Derivatives -/

section TdSymBranchChart

/-- Sign-symmetric branch chart accommodating the optional `flipped : Bool` reflection of
`l4BodyPush_symSlitCompactification` while fixing `fsKinkTeardropPlane` pointwise! -/
def tdSymBranchChart (σ flipped : Bool) (p : complexTwoSpace) : complexTwoSpace :=
  if flipped then fsKinkSymmetry (tdBranchChart σ p) else tdBranchChart σ p

def tdFlipSgn (flipped : Bool) : ℝ := if flipped then -1 else 1

def tdKinkSgn (σ : Bool) : ℝ := if σ then 1 else -1

lemma tdFlipSgn_sq (flipped : Bool) : tdFlipSgn flipped ^ 2 = 1 := by
  cases flipped <;> norm_num [tdFlipSgn]

lemma tdFlipSgn_ne_zero (flipped : Bool) : tdFlipSgn flipped ≠ 0 := by
  cases flipped <;> norm_num [tdFlipSgn]

lemma tdKinkSgn_sq (σ : Bool) : tdKinkSgn σ ^ 2 = 1 := by
  cases σ <;> norm_num [tdKinkSgn]

lemma tdKinkSgn_ne_zero (σ : Bool) : tdKinkSgn σ ≠ 0 := by
  cases σ <;> norm_num [tdKinkSgn]

def fsKinkSymmetryCLE : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
  (Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ)).prodCongr Complex.conjCLE

lemma fsKinkSymmetryCLE_apply (p : complexTwoSpace) :
    fsKinkSymmetryCLE p = fsKinkSymmetry p := rfl

lemma tdSymBranchChart_zero (σ flipped : Bool) :
    tdSymBranchChart σ flipped 0 = (0, (1 / 2 : ℂ)) := by
  unfold tdSymBranchChart
  rw [tdBranchChart_zero]
  cases flipped
  · rfl
  · apply Prod.ext <;> apply Complex.ext <;> simp [fsKinkSymmetry]

lemma localDiffeoAt_tdSymBranchChart_zero (σ flipped : Bool) :
    LocalDiffeoAt (tdSymBranchChart σ flipped) 0 := by
  cases flipped
  · exact localDiffeoAt_tdBranchChart_zero σ
  · have hsym : LocalDiffeoAt fsKinkSymmetry (tdBranchChart σ 0) :=
      (LocalDiffeoAt.lin fsKinkSymmetryCLE (tdBranchChart σ 0)).congrNear
        (Eventually.of_forall fsKinkSymmetryCLE_apply)
    exact (localDiffeoAt_tdBranchChart_zero σ).join hsym

lemma tdSymBranchChart_equivariant (σ flipped : Bool) (x y : ℂ) :
    tdSymBranchChart σ flipped (starRingEnd ℂ x, starRingEnd ℂ y) =
      fsKinkSymmetry (tdSymBranchChart σ flipped (x, y)) := by
  unfold tdSymBranchChart
  have heq : tdBranchChart σ (starRingEnd ℂ x, starRingEnd ℂ y) =
      fsKinkSymmetry (tdBranchChart σ (x, y)) := tdBranchChart_equivariant σ (x, y)
  rw [heq]
  cases flipped
  · rfl
  · simp [fsKinkSymmetry_invol]

lemma tdSymBranchChart_real_eq (σ flipped : Bool) {x y : ℝ}
    (hx : |x| ≤ 1 / 3) (hy : |y| ≤ 1 / 3) :
    tdSymBranchChart σ flipped ((x : ℂ), (y : ℂ)) = tdBranchChart σ ((x : ℂ), (y : ℂ)) := by
  unfold tdSymBranchChart
  cases flipped
  · rfl
  · simp only [↓reduceIte]
    rw [tdBranchChart_real_coords σ hx hy]
    apply Prod.ext <;> apply Complex.ext <;> simp [fsKinkSymmetry]

lemma tdSymBranchChart_neck_eq (σ flipped : Bool) {t s : ℝ} (ht : 0 < t) (hbound : |s| + t ≤ 1 / 3) :
    tdSymBranchChart σ flipped (tdResCyl t (1, s)) =
      (toComplex 0 (tdNeckY t s), toComplex (tdNeckX t s) 0) := by
  have hx : |tdSmoothAbs t s| ≤ 1 / 3 := by
    rw [abs_of_pos (tdSmoothAbs_pos ht s)]; exact (tdSmoothAbs_le_add ht s).trans hbound
  have hy : |s| ≤ 1 / 3 := by linarith
  have heq : tdResCyl t (1, s) = (((tdSmoothAbs t s : ℝ) : ℂ), ((s : ℝ) : ℂ)) := by
    apply Prod.ext <;> simp [tdResCyl, Complex.real_smul]
  rw [heq, tdSymBranchChart_real_eq σ flipped hx hy, ← heq, tdBranchChart_neck_eq σ ht hbound]

lemma tdMobiusPos_conj_neg (w : ℂ) :
    -(starRingEnd ℂ (tdMobiusPos w)) = tdMobiusPos (starRingEnd ℂ w) := by
  unfold tdMobiusPos
  simp only [map_div₀, map_mul, map_sub, map_add, map_one, Complex.conj_I]
  ring

lemma tdMobiusNeg_conj_neg (w : ℂ) :
    -(starRingEnd ℂ (tdMobiusNeg w)) = tdMobiusNeg (starRingEnd ℂ w) := by
  unfold tdMobiusNeg
  simp only [map_div₀, map_mul, map_sub, map_add, map_one, Complex.conj_I, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  ring

lemma tdSymBranchChart_cone_pos (σ flipped : Bool) (u : unitCircle) {s : ℝ} (hs : 0 < s) :
    tdSymBranchChart σ flipped (resolutionCylinder 0 (u, s)) =
      OAIBridge.kinkCoreRaw σ
        (if flipped then tdMobiusPos (starRingEnd ℂ (s • u.val))
         else tdMobiusPos (s • u.val)) := by
  unfold tdSymBranchChart
  rw [tdBranchChart_cone_pos σ u hs]
  cases flipped
  · rfl
  · simp only [↓reduceIte]
    rw [← kinkCoreRaw_equivariant_symmetry, tdMobiusPos_conj_neg]

lemma tdSymBranchChart_cone_neg (σ flipped : Bool) (u : unitCircle) {s : ℝ} (hs : s < 0) :
    tdSymBranchChart σ flipped (resolutionCylinder 0 (u, s)) =
      OAIBridge.kinkCoreRaw σ
        (if flipped then tdMobiusNeg (starRingEnd ℂ ((-s) • u.val))
         else tdMobiusNeg ((-s) • u.val)) := by
  unfold tdSymBranchChart
  rw [tdBranchChart_cone_neg σ u hs]
  cases flipped
  · rfl
  · simp only [↓reduceIte]
    rw [← kinkCoreRaw_equivariant_symmetry, tdMobiusNeg_conj_neg]

/-- Exact inward collar derivative `∂_d|_{d=0} tdSymBranchChart σ flipped (tdThickRes t ((1, s), (-d : ℂ)))`:
lies strictly in `fsKinkTeardropPlane` with strictly positive inward dot product `N_in · V > 0`! -/
lemma tdNeck_inward_deriv (σ flipped : Bool) {t s : ℝ} (ht : 0 < t) (hbound : |s| + t ≤ 1 / 50) :
    let ρ := tdSmoothAbs t s
    let ζ := (ρ + s) / 2
    let om := (ρ - s) / 2
    let Vx := (ρ / 2) * ((1 - ζ ^ 2) / (1 + ζ ^ 2) ^ 2 + (1 - om ^ 2) / (1 + om ^ 2) ^ 2)
    let Vy := (ρ / 2) *
      (2 * (1 - 2 * om - 2 * om ^ 2 - 2 * om ^ 3 + om ^ 4) / ((1 + om) ^ 2 * (1 + om ^ 2) ^ 2) -
       2 * (1 - 2 * ζ - 2 * ζ ^ 2 - 2 * ζ ^ 3 + ζ ^ 4) / ((1 + ζ) ^ 2 * (1 + ζ ^ 2) ^ 2))
    HasDerivAt (fun d : ℝ => tdSymBranchChart σ flipped (tdThickRes t ((1, s), ((-d : ℝ) : ℂ))))
      (toComplex 0 Vy, toComplex Vx 0) 0 ∧
    0 < (-deriv (tdNeckY t) s) * Vx + deriv (tdNeckX t) s * Vy := by
  intro ρ ζ om Vx Vy
  have hρ_pos : 0 < ρ := tdSmoothAbs_pos ht s
  have hρ_ge : |s| ≤ ρ := tdSmoothAbs_ge_abs t s
  have hρ_le : ρ ≤ |s| + t := tdSmoothAbs_le_add ht s
  have hζ0 : 0 ≤ ζ := by dsimp [ζ]; linarith [(abs_le.mp (le_refl |s|)).1]
  have hom0 : 0 ≤ om := by dsimp [om]; linarith [(abs_le.mp (le_refl |s|)).2]
  have hζ_le : ζ ≤ 1 / 50 := by dsimp [ζ]; linarith [(abs_le.mp (le_refl |s|)).2]
  have hom_le : om ≤ 1 / 50 := by dsimp [om]; linarith [(abs_le.mp (le_refl |s|)).1]
  have hev : (fun d : ℝ => tdSymBranchChart σ flipped (tdThickRes t ((1, s), ((-d : ℝ) : ℂ)))) =ᶠ[𝓝 (0 : ℝ)]
      fun d : ℝ =>
        (toComplex 0 (tdBranchY ((ρ * (1 + d) - s) / 2) - tdBranchY ((ρ * (1 + d) + s) / 2)),
         toComplex (1 / 2 + tdBranchX ((ρ * (1 + d) + s) / 2) + tdBranchX ((ρ * (1 + d) - s) / 2)) 0) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with d hd
    have hd_abs : |d| < 1 / 2 := by simpa [Real.dist_eq] using hd
    have hx_le : |ρ * (1 + d)| ≤ 1 / 3 := by
      have h1 : 0 < 1 + d := by linarith [(abs_lt.mp hd_abs).1]
      rw [abs_of_pos (mul_pos hρ_pos h1)]; nlinarith [(abs_lt.mp hd_abs).2]
    have hy_le : |s| ≤ 1 / 3 := by linarith
    have htr : tdThickRes t ((1, s), ((-d : ℝ) : ℂ)) = (((ρ * (1 + d) : ℝ) : ℂ), ((s : ℝ) : ℂ)) := by
      apply Prod.ext <;> simp [tdThickRes, Complex.real_smul, ρ]
    rw [htr, tdSymBranchChart_real_eq σ flipped hx_le hy_le, tdBranchChart_real_coords σ hx_le hy_le]
  constructor
  · refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hζd : HasDerivAt (fun d : ℝ => (ρ * (1 + d) + s) / 2) (ρ / 2) 0 := by
      have h1 : HasDerivAt (fun d : ℝ => ρ * (1 + d)) ρ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).const_mul ρ
      exact (h1.add_const s).div_const 2
    have homd : HasDerivAt (fun d : ℝ => (ρ * (1 + d) - s) / 2) (ρ / 2) 0 := by
      have h1 : HasDerivAt (fun d : ℝ => ρ * (1 + d)) ρ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).const_mul ρ
      exact (h1.sub_const s).div_const 2
    have hζ0_eq : (ρ * (1 + (0 : ℝ)) + s) / 2 = ζ := by dsimp [ζ]; ring
    have hom0_eq : (ρ * (1 + (0 : ℝ)) - s) / 2 = om := by dsimp [om]; ring
    have hY1 := (hζ0_eq ▸ hasDerivAt_tdBranchY (by linarith : 1 + ζ ≠ 0)).comp 0 hζd
    have hY2 := (hom0_eq ▸ hasDerivAt_tdBranchY (by linarith : 1 + om ≠ 0)).comp 0 homd
    have hYd : HasDerivAt (fun d : ℝ => tdBranchY ((ρ * (1 + d) - s) / 2) - tdBranchY ((ρ * (1 + d) + s) / 2)) Vy 0 :=
      (hY2.sub hY1).congr_deriv (by dsimp [Vy]; ring)
    have hX1 := (hζ0_eq ▸ hasDerivAt_tdBranchX ζ).comp 0 hζd
    have hX2 := (hom0_eq ▸ hasDerivAt_tdBranchX om).comp 0 homd
    have hXd : HasDerivAt (fun d : ℝ => 1 / 2 + tdBranchX ((ρ * (1 + d) + s) / 2) + tdBranchX ((ρ * (1 + d) - s) / 2)) Vx 0 :=
      ((hX1.const_add (1 / 2 : ℝ)).add hX2).congr_deriv (by dsimp [Vx]; ring)
    have htc : ∀ {f g : ℝ → ℝ} {f' g' : ℝ}, HasDerivAt f f' 0 → HasDerivAt g g' 0 →
        HasDerivAt (fun d => toComplex (f d) (g d)) (toComplex f' g') 0 := fun hf hg =>
      Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0 (hf.prodMk hg)
    exact (htc (hasDerivAt_const 0 (0 : ℝ)) hYd).prodMk (htc hXd (hasDerivAt_const 0 (0 : ℝ)))
  · -- Elementary positive bound: `-Y'(s) ≥ 1`, `|X'(s)| ≤ 1`, `Vx ≥ (9/10) ρ`, `|Vy| ≤ (1/5) ρ`!
    have hstar := tdNeck_starShaped_pos ht hbound
    have hX'_abs : |deriv (tdNeckX t) s| ≤ 1 := by
      set ρ' := deriv (tdSmoothAbs t) s
      have hρd : HasDerivAt (tdSmoothAbs t) ρ' s := by
        dsimp [ρ']; have h := hasDerivAt_tdSmoothAbs ht s; rw [h.deriv]; exact h
      have hXd : HasDerivAt (tdNeckX t)
          (((1 - ζ ^ 2) / (1 + ζ ^ 2) ^ 2) * ((ρ' + 1) / 2) +
           ((1 - om ^ 2) / (1 + om ^ 2) ^ 2) * ((ρ' - 1) / 2)) s := by
        have h1 := (hasDerivAt_tdBranchX ζ).comp s ((hρd.add (hasDerivAt_id s)).div_const 2)
        have h2 := (hasDerivAt_tdBranchX om).comp s ((hρd.sub (hasDerivAt_id s)).div_const 2)
        exact ((h1.const_add (1 / 2 : ℝ)).add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      rw [hXd.deriv]
      have h1 := tdBranchX_deriv_bounds hζ0 hζ_le
      have h2 := tdBranchX_deriv_bounds hom0 hom_le
      have hρ' := abs_le.mp (tdSmoothAbs_deriv_abs_le_one ht s)
      rw [abs_le]; constructor <;> nlinarith
    have hbx_ge : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 50 → (9 / 10 : ℝ) ≤ (1 - u ^ 2) / (1 + u ^ 2) ^ 2 := by
      intro u hu0 hu
      rw [le_div_iff₀ (by positivity)]
      have h2 : u ^ 2 ≤ 1 / 2500 := by nlinarith
      have h4 : u ^ 4 ≤ 1 / 2500 := by nlinarith
      nlinarith
    have hby_bounds : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 50 →
        (17 / 10 : ℝ) ≤ 2 * (1 - 2 * u - 2 * u ^ 2 - 2 * u ^ 3 + u ^ 4) / ((1 + u) ^ 2 * (1 + u ^ 2) ^ 2) ∧
        2 * (1 - 2 * u - 2 * u ^ 2 - 2 * u ^ 3 + u ^ 4) / ((1 + u) ^ 2 * (1 + u ^ 2) ^ 2) ≤ 2 := by
      intro u hu0 hu
      have h2 : u ^ 2 ≤ 1 / 2500 := by nlinarith
      have h3 : u ^ 3 ≤ 1 / 50 := by nlinarith
      have h4 : u ^ 4 ≤ 1 / 2500 := by nlinarith
      have h5 : u ^ 5 ≤ 1 / 50 := by nlinarith
      have h6 : u ^ 6 ≤ 1 / 2500 := by nlinarith
      refine ⟨(le_div_iff₀ (by positivity)).mpr (by nlinarith),
              (div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩
    have hVx_ge : (9 / 10 : ℝ) * ρ ≤ Vx := by
      dsimp only [Vx]; nlinarith [hbx_ge ζ hζ0 hζ_le, hbx_ge om hom0 hom_le]
    have hVy_abs : |Vy| ≤ (1 / 5 : ℝ) * ρ := by
      dsimp only [Vy]
      have h1 := hby_bounds ζ hζ0 hζ_le
      have h2 := hby_bounds om hom0 hom_le
      rw [abs_le]; constructor <;> nlinarith
    have hprod : |deriv (tdNeckX t) s * Vy| ≤ (1 / 5 : ℝ) * ρ := by
      rw [abs_mul]; nlinarith [abs_nonneg (deriv (tdNeckX t) s), abs_nonneg Vy]
    nlinarith [hstar.2.1, (abs_le.mp hprod).1]

/-- Exact `θ`-derivative along the rounded neck for `tdSymBranchChart σ flipped`. -/
lemma tdNeck_theta_deriv_normalPlane_sym (σ flipped : Bool) {t s : ℝ} (ht : 0 < t)
    (hbound : |s| + t ≤ 1 / 50) :
    let ζ := (tdSmoothAbs t s + s) / 2
    let om := (tdSmoothAbs t s - s) / 2
    let fS := tdFlipSgn flipped
    let kS := tdKinkSgn σ
    let v₁ : ℝ := 2 * Real.pi * (2 * ζ / (1 + ζ) ^ 2 + 2 * om / (1 + om) ^ 2)
    let v₂ : ℝ := 2 * Real.pi * kS *
      (ζ * (1 - ζ) / ((1 + ζ) * (1 + ζ ^ 2)) - om * (1 - om) / ((1 + om) * (1 + om ^ 2)))
    0 < v₁ ∧
    HasDerivAt (fun θ : ℝ => tdSymBranchChart σ flipped (tdResCyl t (circleParam θ, s)))
      (toComplex (fS * v₁) 0, toComplex 0 (fS * v₂)) 0 := by
  intro ζ om fS kS v₁ v₂
  obtain ⟨hv1, hd⟩ := tdNeck_theta_deriv_normalPlane σ ht hbound
  refine ⟨hv1, ?_⟩
  have hd' : HasDerivAt (fun θ : ℝ => tdBranchChart σ (tdResCyl t (circleParam θ, s)))
      (toComplex v₁ 0, toComplex 0 v₂) 0 := hd
  cases flipped
  · refine hd'.congr_deriv ?_
    apply Prod.ext <;> apply Complex.ext <;> simp [fS, tdFlipSgn]
  · have hcomp := fsKinkSymmetryCLE.hasFDerivAt.comp_hasDerivAt 0 hd'
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    change fsKinkSymmetry (toComplex v₁ 0, toComplex 0 v₂) =
      (toComplex (fS * v₁) 0, toComplex 0 (fS * v₂))
    apply Prod.ext <;> apply Complex.ext <;> simp [fsKinkSymmetry, fS, tdFlipSgn]

/-- Exact orthogonal-plane `η`-derivative `∂_η|_{η=0} tdSymBranchChart σ flipped (tdThickRes t ((1, s), toComplex 0 η))`
AND positive Block-2 determinant identity! -/
theorem tdNeck_eta_deriv_normalPlane (σ flipped : Bool) {t s : ℝ} (ht : 0 < t)
    (hbound : |s| + t ≤ 1 / 50) :
    let ρ := tdSmoothAbs t s
    let ζ := (ρ + s) / 2
    let om := (ρ - s) / 2
    let fS := tdFlipSgn flipped
    let kS := tdKinkSgn σ
    let c₁ := 1 / (1 + ζ) ^ 2
    let c₂ := 1 / (1 + om) ^ 2
    let d₁ := (1 - ζ ^ 2) / (2 * (1 + ζ ^ 2))
    let d₂ := (1 - om ^ 2) / (2 * (1 + om ^ 2))
    let w₁ := c₁ - c₂
    let w₂ := kS * (c₁ * d₁ + c₂ * d₂)
    HasDerivAt (fun η : ℝ => tdSymBranchChart σ flipped (tdThickRes t ((1, s), toComplex 0 η)))
      (toComplex (fS * w₁) 0, toComplex 0 (fS * w₂)) 0 ∧
    0 < kS * ((2 * Real.pi * (2 * ζ / (1 + ζ) ^ 2 + 2 * om / (1 + om) ^ 2)) * w₂ -
      (2 * Real.pi * kS *
        (ζ * (1 - ζ) / ((1 + ζ) * (1 + ζ ^ 2)) - om * (1 - om) / ((1 + om) * (1 + om ^ 2)))) * w₁) := by
  intro ρ ζ om fS kS c₁ c₂ d₁ d₂ w₁ w₂
  have hρ_pos : 0 < ρ := tdSmoothAbs_pos ht s
  have hρ_ge : |s| ≤ ρ := tdSmoothAbs_ge_abs t s
  have hρ_le : ρ ≤ |s| + t := tdSmoothAbs_le_add ht s
  have hζ0 : 0 ≤ ζ := by dsimp [ζ]; linarith [(abs_le.mp (le_refl |s|)).1]
  have hom0 : 0 ≤ om := by dsimp [om]; linarith [(abs_le.mp (le_refl |s|)).2]
  have hζ_le : ζ ≤ 1 / 50 := by dsimp [ζ]; linarith [(abs_le.mp (le_refl |s|)).2]
  have hom_le : om ≤ 1 / 50 := by dsimp [om]; linarith [(abs_le.mp (le_refl |s|)).1]
  have h1z : 0 < 1 + ζ := by linarith
  have h1w : 0 < 1 + om := by linarith
  have htc : ∀ {f g : ℝ → ℝ} {f' g' : ℝ}, HasDerivAt f f' 0 → HasDerivAt g g' 0 →
      HasDerivAt (fun η => toComplex (f η) (g η)) (toComplex f' g') 0 := fun hf hg =>
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0 (hf.prodMk hg)
  -- Compute derivative of `tdBranchChart σ (tdThickRes t ((1, s), toComplex 0 η))` first:
  have hbase : HasDerivAt (fun η : ℝ => tdBranchChart σ (tdThickRes t ((1, s), toComplex 0 η)))
      (toComplex w₁ 0, toComplex 0 w₂) 0 := by
    have hζ_η : HasDerivAt (fun η : ℝ => ((ρ : ℂ) + toComplex s η) / 2) (toComplex 0 (1 / 2)) 0 := by
      have h1 : HasDerivAt (fun η : ℝ => toComplex s η) (toComplex 0 1) 0 :=
        htc (hasDerivAt_const 0 s) (hasDerivAt_id 0)
      have h2 := (h1.const_add (ρ : ℂ)).div_const (2 : ℂ)
      refine h2.congr_deriv ?_
      apply Complex.ext <;> simp
    have hom_η : HasDerivAt (fun η : ℝ => ((ρ : ℂ) - toComplex s η) / 2) (toComplex 0 (-1 / 2)) 0 := by
      have h1 : HasDerivAt (fun η : ℝ => toComplex s η) (toComplex 0 1) 0 :=
        htc (hasDerivAt_const 0 s) (hasDerivAt_id 0)
      have h2 := (h1.const_sub (ρ : ℂ)).div_const (2 : ℂ)
      refine h2.congr_deriv ?_
      apply Complex.ext <;> simp
    have hz0 : ((ρ : ℂ) + toComplex s 0) / 2 = (ζ : ℂ) := by
      apply Complex.ext <;> simp [ζ]
    have hw0 : ((ρ : ℂ) - toComplex s 0) / 2 = (om : ℂ) := by
      apply Complex.ext <;> simp [om]
    have h1zc : (1 : ℂ) + (ζ : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h1wc : (om : ℂ) + (1 : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hmp : HasDerivAt (fun η : ℝ => tdMobiusPos (((ρ : ℂ) + toComplex s η) / 2))
        (toComplex c₁ 0) 0 := by
      have hd_num : HasDerivAt (fun η : ℝ => (1 : ℂ) - ((ρ : ℂ) + toComplex s η) / 2)
          (-toComplex 0 (1 / 2)) 0 := by simpa using hζ_η.const_sub (1 : ℂ)
      have hd_den : HasDerivAt (fun η : ℝ => (1 : ℂ) + ((ρ : ℂ) + toComplex s η) / 2)
          (toComplex 0 (1 / 2)) 0 := by simpa using hζ_η.const_add (1 : ℂ)
      have hdiv := (hd_num.const_mul Complex.I).div hd_den (by rw [hz0]; exact h1zc)
      refine hdiv.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
      rw [hz0]
      have hnum_eq : Complex.I * -toComplex 0 (1 / 2) * (1 + (ζ : ℂ)) -
          Complex.I * (1 - (ζ : ℂ)) * toComplex 0 (1 / 2) = (1 : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      have hden_eq : ((1 : ℂ) + (ζ : ℂ)) ^ 2 = (((1 + ζ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hnum_eq, hden_eq, ← Complex.ofReal_one, ← Complex.ofReal_div]
      apply Complex.ext <;> simp [c₁]
    have hmn : HasDerivAt (fun η : ℝ => tdMobiusNeg (((ρ : ℂ) - toComplex s η) / 2))
        (toComplex (-c₂) 0) 0 := by
      have hconj : HasDerivAt (fun η : ℝ => starRingEnd ℂ (((ρ : ℂ) - toComplex s η) / 2))
          (starRingEnd ℂ (toComplex 0 (-1 / 2))) 0 :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hom_η
      have hd_num := hconj.sub_const (1 : ℂ)
      have hd_den := hconj.add_const (1 : ℂ)
      have hdiv := (hd_num.const_mul Complex.I).div hd_den (by rw [hw0, Complex.conj_ofReal]; exact h1wc)
      refine hdiv.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
      rw [hw0, Complex.conj_ofReal]
      have hnum_eq : Complex.I * starRingEnd ℂ (toComplex 0 (-1 / 2)) * ((om : ℂ) + 1) -
          Complex.I * ((om : ℂ) - 1) * starRingEnd ℂ (toComplex 0 (-1 / 2)) = (-1 : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      have hden_eq : ((om : ℂ) + (1 : ℂ)) ^ 2 = (((1 + om) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hnum_eq, hden_eq, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div]
      apply Complex.ext <;> simp [c₂, neg_div]
    set b₁ : ℝ := (1 - ζ) / (1 + ζ)
    set b₂ : ℝ := (om - 1) / (om + 1)
    have hb1_lt : b₁ ^ 2 < 4 := by
      dsimp [b₁]; rw [div_pow, div_lt_iff₀ (sq_pos_of_pos h1z)]; nlinarith
    have hb2_lt : b₂ ^ 2 < 4 := by
      dsimp [b₂]; rw [div_pow, div_lt_iff₀ (sq_pos_of_pos (by linarith : 0 < om + 1))]; nlinarith
    have hk_a : ∀ b : ℝ, b ^ 2 < 4 →
        fderiv ℝ (OAIBridge.kinkCoreRaw σ) (toComplex 0 b) 1 =
          ((1 : ℂ), toComplex 0 (kS * b / (b ^ 2 + 1))) := by
      intro b hb
      have hline : HasDerivAt (fun a : ℝ => toComplex a b) (1 : ℂ) 0 := by
        have h := htc (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const 0 b)
        refine h.congr_deriv ?_; apply Complex.ext <;> simp
      have hf := ((OAIBridge.contDiff_kinkCoreRaw σ).differentiable (by simp) (toComplex 0 b)).hasFDerivAt
      have hcomp := hf.comp_hasDerivAt 0 hline
      change fderiv ℝ (OAIBridge.kinkCoreRaw σ) (toComplex 0 b) 1 =
        ((1 : ℂ), toComplex 0 ((if σ then (1 : ℝ) else -1) * b / (b ^ 2 + 1)))
      exact hcomp.unique (fs_kinkCoreRaw_a_deriv_on_teardrop σ hb)
    have hmp0 : tdMobiusPos (((ρ : ℂ) + toComplex s 0) / 2) = toComplex 0 b₁ := by
      rw [hz0, tdMobiusPos_real]
    have hmn0 : tdMobiusNeg (((ρ : ℂ) - toComplex s 0) / 2) = toComplex 0 b₂ := by
      rw [hw0, tdMobiusNeg_real]
    have hkc1 : HasDerivAt (fun η : ℝ => OAIBridge.kinkCoreRaw σ (tdMobiusPos (((ρ : ℂ) + toComplex s η) / 2)))
        (c₁ • ((1 : ℂ), toComplex 0 (kS * b₁ / (b₁ ^ 2 + 1)))) 0 := by
      have hf := ((OAIBridge.contDiff_kinkCoreRaw σ).differentiable (by simp)
        (tdMobiusPos (((ρ : ℂ) + toComplex s 0) / 2))).hasFDerivAt
      refine (hf.comp_hasDerivAt 0 hmp).congr_deriv ?_
      rw [hmp0, show toComplex c₁ 0 = c₁ • (1 : ℂ) by apply Complex.ext <;> simp, map_smul, hk_a b₁ hb1_lt]
    have hkc2 : HasDerivAt (fun η : ℝ => OAIBridge.kinkCoreRaw σ (tdMobiusNeg (((ρ : ℂ) - toComplex s η) / 2)))
        ((-c₂) • ((1 : ℂ), toComplex 0 (kS * b₂ / (b₂ ^ 2 + 1)))) 0 := by
      have hf := ((OAIBridge.contDiff_kinkCoreRaw σ).differentiable (by simp)
        (tdMobiusNeg (((ρ : ℂ) - toComplex s 0) / 2))).hasFDerivAt
      refine (hf.comp_hasDerivAt 0 hmn).congr_deriv ?_
      rw [hmn0, show toComplex (-c₂) 0 = (-c₂) • (1 : ℂ) by apply Complex.ext <;> simp, map_smul, hk_a b₂ hb2_lt]
    have htot := (((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hkc1).add
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hkc2)).prodMk
      ((((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hkc1).add
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hkc2)).sub_const (1 / 2 : ℂ))
    have hfun_eq : (fun η : ℝ => tdBranchChart σ (tdThickRes t ((1, s), toComplex 0 η))) =
        fun η : ℝ =>
          ((OAIBridge.kinkCoreRaw σ (tdMobiusPos (((ρ : ℂ) + toComplex s η) / 2))).1 +
           (OAIBridge.kinkCoreRaw σ (tdMobiusNeg (((ρ : ℂ) - toComplex s η) / 2))).1,
           (OAIBridge.kinkCoreRaw σ (tdMobiusPos (((ρ : ℂ) + toComplex s η) / 2))).2 +
           (OAIBridge.kinkCoreRaw σ (tdMobiusNeg (((ρ : ℂ) - toComplex s η) / 2))).2 - (1 / 2 : ℂ)) := by
      funext η
      have htr : tdThickRes t ((1, s), toComplex 0 η) = ((ρ : ℂ), toComplex s η) := by
        apply Prod.ext <;> simp [tdThickRes, Complex.real_smul, ρ]
      rw [htr]; rfl
    rw [hfun_eq]
    refine htot.congr_deriv ?_
    have hb1_id : b₁ / (b₁ ^ 2 + 1) = d₁ := by
      dsimp only [b₁, d₁]
      have hsq : ((1 - ζ) / (1 + ζ)) ^ 2 + 1 = 2 * (1 + ζ ^ 2) / (1 + ζ) ^ 2 := by
        field_simp [h1z.ne']; ring
      rw [hsq]; field_simp [h1z.ne', (show 1 + ζ ^ 2 ≠ 0 by positivity)]; ring
    have h1w' : om + 1 ≠ 0 := by linarith
    have hb2_id : b₂ / (b₂ ^ 2 + 1) = -d₂ := by
      dsimp only [b₂, d₂]
      have hsq : ((om - 1) / (om + 1)) ^ 2 + 1 = 2 * (1 + om ^ 2) / (om + 1) ^ 2 := by
        field_simp [h1w']; ring
      rw [hsq]; field_simp [h1w', (show 1 + om ^ 2 ≠ 0 by positivity)]; ring
    apply Prod.ext <;> apply Complex.ext
    · simp [Complex.real_smul, w₁]; ring
    · simp [Complex.real_smul]
    · simp [Complex.real_smul]
    · simp [Complex.real_smul, w₂]
      rw [mul_div_assoc kS, hb1_id, mul_div_assoc kS, hb2_id]; ring
  constructor
  · cases flipped
    · simpa [tdSymBranchChart, fS, tdFlipSgn] using hbase
    · have hcomp := fsKinkSymmetryCLE.hasFDerivAt.comp_hasDerivAt 0 hbase
      refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      rw [show (fsKinkSymmetryCLE : complexTwoSpace →L[ℝ] complexTwoSpace) _ = fsKinkSymmetry _ from rfl]
      apply Prod.ext <;> apply Complex.ext <;>
        simp [fsKinkSymmetry, fS, tdFlipSgn]
  · -- Exact determinant identity: equals `4 * π * c₁ * c₂ * (ζ + om) * (d₁ + d₂) > 0`!
    have h1z2 : (1 + ζ ^ 2) ≠ 0 := by positivity
    have h1w2 : (1 + om ^ 2) ≠ 0 := by positivity
    have hident :
        kS * ((2 * Real.pi * (2 * ζ / (1 + ζ) ^ 2 + 2 * om / (1 + om) ^ 2)) * w₂ -
          (2 * Real.pi * kS *
            (ζ * (1 - ζ) / ((1 + ζ) * (1 + ζ ^ 2)) - om * (1 - om) / ((1 + om) * (1 + om ^ 2)))) * w₁) =
        4 * Real.pi * c₁ * c₂ * (ζ + om) * (d₁ + d₂) := by
      have hksq : kS * kS = 1 := by rw [← sq, tdKinkSgn_sq]
      have hv2_rew : ζ * (1 - ζ) / ((1 + ζ) * (1 + ζ ^ 2)) = 2 * ζ * c₁ * d₁ := by
        dsimp only [c₁, d₁]; field_simp [h1z.ne', h1z2]; ring
      have hw2_rew : om * (1 - om) / ((1 + om) * (1 + om ^ 2)) = 2 * om * c₂ * d₂ := by
        dsimp only [c₂, d₂]; field_simp [h1w.ne', h1w2]; ring
      have hv1_rew : 2 * ζ / (1 + ζ) ^ 2 + 2 * om / (1 + om) ^ 2 = 2 * (ζ * c₁ + om * c₂) := by
        dsimp only [c₁, c₂]; ring
      rw [hv1_rew, hv2_rew, hw2_rew]
      dsimp only [w₁, w₂]
      calc kS * (2 * Real.pi * (2 * (ζ * c₁ + om * c₂)) * (kS * (c₁ * d₁ + c₂ * d₂)) -
              2 * Real.pi * kS * (2 * ζ * c₁ * d₁ - 2 * om * c₂ * d₂) * (c₁ - c₂))
          = (kS * kS) * (4 * Real.pi * c₁ * c₂ * (ζ + om) * (d₁ + d₂)) := by ring
        _ = 4 * Real.pi * c₁ * c₂ * (ζ + om) * (d₁ + d₂) := by rw [hksq, one_mul]
    rw [hident]
    have hc1_pos : 0 < c₁ := by dsimp [c₁]; positivity
    have hc2_pos : 0 < c₂ := by dsimp [c₂]; positivity
    have hsum_pos : 0 < ζ + om := by dsimp [ζ, om]; linarith
    have hd1_pos : 0 < d₁ := by dsimp [d₁]; exact div_pos (by nlinarith) (by positivity)
    have hd2_pos : 0 < d₂ := by dsimp [d₂]; exact div_pos (by nlinarith) (by positivity)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity

end TdSymBranchChart

/-! ## Section 3 — Outer Teardrop Curve, Star-Shaped Velocity & `θ`-Derivative -/

section OuterTeardropGeometry

/-- Given `IncreasingAt r s ∧ 0 < r s`, `b(u) = (1 - r u)/(1 + r u)` has strictly negative
derivative `-2 r'(s)/(1 + r s)² < 0`, so the teardrop curve `u ↦ (fsTeardropX (b u) - 3/4, fsTeardropY (b u))`
has strictly positive star-shaped velocity! -/
lemma tdOuter_starVel_pos {r : ℝ → ℝ} {s : ℝ} (hinc : IncreasingAt r s) (hr : 0 < r s) :
    let b : ℝ → ℝ := fun u => (1 - r u) / (1 + r u)
    let X : ℝ → ℝ := fun u => fsTeardropX (b u)
    let Y : ℝ → ℝ := fun u => fsTeardropY (b u)
    HasDerivAt b (-2 * deriv r s / (1 + r s) ^ 2) s ∧
    0 < (X s - 3 / 4) * deriv Y s - Y s * deriv X s := by
  intro b X Y
  have h1r : 0 < 1 + r s := by linarith
  have hrd : HasDerivAt r (deriv r s) s :=
    (hinc.smoothAt.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hrd_pos : 0 < deriv r s := by
    have h := hinc.positiveDerivative
    rw [differential_eq_fderiv, hrd.hasFDerivAt.fderiv] at h
    simpa using h
  have hbd : HasDerivAt b (-2 * deriv r s / (1 + r s) ^ 2) s := by
    have hnum : HasDerivAt (fun u => 1 - r u) (-deriv r s) s := hrd.const_sub 1
    have hden : HasDerivAt (fun u => 1 + r u) (deriv r s) s := hrd.const_add 1
    refine (hnum.div hden h1r.ne').congr_deriv ?_
    field_simp [h1r.ne']; ring
  have hXd : HasDerivAt X ((-2 * b s / (b s ^ 2 + 1) ^ 2) * (-2 * deriv r s / (1 + r s) ^ 2)) s :=
    (hasDerivAt_fsTeardropX (b s)).comp s hbd
  have hYd : HasDerivAt Y (((b s ^ 4 + 4 * b s ^ 2 - 1) / (b s ^ 2 + 1) ^ 2) * (-2 * deriv r s / (1 + r s) ^ 2)) s :=
    (hasDerivAt_fsTeardropY (b s)).comp s hbd
  refine ⟨hbd, ?_⟩
  rw [hXd.deriv, hYd.deriv]
  have hfac : (X s - 3 / 4) * (((b s ^ 4 + 4 * b s ^ 2 - 1) / (b s ^ 2 + 1) ^ 2) * (-2 * deriv r s / (1 + r s) ^ 2)) -
      Y s * ((-2 * b s / (b s ^ 2 + 1) ^ 2) * (-2 * deriv r s / (1 + r s) ^ 2)) =
      ((fsTeardropX (b s) - 3 / 4) * ((b s ^ 4 + 4 * b s ^ 2 - 1) / (b s ^ 2 + 1) ^ 2) -
        fsTeardropY (b s) * (-2 * b s / (b s ^ 2 + 1) ^ 2)) * (-2 * deriv r s / (1 + r s) ^ 2) := by
    dsimp only [X, Y]; ring
  rw [hfac]
  exact mul_pos_of_neg_of_neg (fsTeardrop_starShaped_neg (b s))
    (div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos h1r))

/-- Exact orthogonal normal-plane `θ`-derivative along the outer teardrop for `ρ > 0`:
`∂_θ|_{θ=0} kinkCoreRaw σ (if flipped then tdMobiusPos (conj (ρ • circleParam θ)) else tdMobiusPos (ρ • circleParam θ))`
equals `fS • (toComplex a' 0, toComplex 0 (kS * a' * b / (b² + 1)))` with `a' = 4π ρ / (1 + ρ)² > 0`! -/
lemma tdOuter_theta_deriv_normalPlane (σ flipped : Bool) {ρ : ℝ} (hρ : 0 < ρ) :
    let b := (1 - ρ) / (1 + ρ)
    let fS := tdFlipSgn flipped
    let kS := tdKinkSgn σ
    let a' := 4 * Real.pi * ρ / (1 + ρ) ^ 2
    0 < a' ∧
    HasDerivAt
      (fun θ : ℝ => OAIBridge.kinkCoreRaw σ
        (if flipped then tdMobiusPos (starRingEnd ℂ (ρ • (circleParam θ).val))
         else tdMobiusPos (ρ • (circleParam θ).val)))
      (toComplex (fS * a') 0, toComplex 0 (fS * (kS * a' * b / (b ^ 2 + 1)))) 0 := by
  intro b fS kS a'
  have h1ρ : 0 < 1 + ρ := by linarith
  have ha'_pos : 0 < a' := by dsimp [a']; positivity
  refine ⟨ha'_pos, ?_⟩
  have hcp : HasDerivAt (fun θ : ℝ => (circleParam θ).val) (toComplex 0 (2 * Real.pi)) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) 0 := by
      have hd : HasDerivAt (fun θ : ℝ => 2 * Real.pi * θ) (2 * Real.pi) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
      exact (hd.ofReal_comp).mul_const Complex.I
    have h2 : HasDerivAt (fun θ : ℝ => Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I))
        (Complex.exp 0 * (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) 0 := by
      simpa using h1.cexp
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun θ => by rw [circleParam_val]) |>.congr_deriv ?_
    rw [Complex.exp_zero, one_mul]; apply Complex.ext <;> simp
  have hbase : HasDerivAt (fun θ : ℝ => OAIBridge.kinkCoreRaw σ (tdMobiusPos (ρ • (circleParam θ).val)))
      (toComplex a' 0, toComplex 0 (kS * a' * b / (b ^ 2 + 1))) 0 := by
    have hρc : HasDerivAt (fun θ : ℝ => ρ • (circleParam θ).val) (toComplex 0 (2 * Real.pi * ρ)) 0 := by
      refine (hcp.const_smul ρ).congr_deriv ?_
      apply Complex.ext <;> (simp [Complex.real_smul]; try ring)
    have hz0 : ρ • (circleParam 0).val = (ρ : ℂ) := by simp [circleParam_zero, Complex.real_smul]
    have h1ρc : (1 : ℂ) + (ρ : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hd_num : HasDerivAt (fun θ : ℝ => (1 : ℂ) - ρ • (circleParam θ).val)
        (-toComplex 0 (2 * Real.pi * ρ)) 0 := by simpa using hρc.const_sub (1 : ℂ)
    have hd_den : HasDerivAt (fun θ : ℝ => (1 : ℂ) + ρ • (circleParam θ).val)
        (toComplex 0 (2 * Real.pi * ρ)) 0 := by simpa using hρc.const_add (1 : ℂ)
    have hmob : HasDerivAt (fun θ : ℝ => tdMobiusPos (ρ • (circleParam θ).val)) (toComplex a' 0) 0 := by
      have hdiv := (hd_num.const_mul Complex.I).div hd_den (by rw [hz0]; exact h1ρc)
      refine hdiv.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
      rw [hz0]
      have hnum_eq : Complex.I * -toComplex 0 (2 * Real.pi * ρ) * (1 + (ρ : ℂ)) -
          Complex.I * (1 - (ρ : ℂ)) * toComplex 0 (2 * Real.pi * ρ) = ((4 * Real.pi * ρ : ℝ) : ℂ) := by
        apply Complex.ext <;> simp <;> ring
      have hden_eq : ((1 : ℂ) + (ρ : ℂ)) ^ 2 = (((1 + ρ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hnum_eq, hden_eq, ← Complex.ofReal_div]
      apply Complex.ext <;> simp [a']
    have hb_lt : b ^ 2 < 4 := by
      dsimp [b]; rw [div_pow, div_lt_iff₀ (sq_pos_of_pos h1ρ)]; nlinarith
    have hmob0 : tdMobiusPos (ρ • (circleParam 0).val) = toComplex 0 b := by
      rw [hz0, tdMobiusPos_real]
    have hline : HasDerivAt (fun a : ℝ => toComplex a b) (1 : ℂ) 0 := by
      have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 b))
      refine h.congr_deriv ?_; apply Complex.ext <;> simp
    have hf := ((OAIBridge.contDiff_kinkCoreRaw σ).differentiable (by simp)
      (tdMobiusPos (ρ • (circleParam 0).val))).hasFDerivAt
    have hk_a : fderiv ℝ (OAIBridge.kinkCoreRaw σ) (toComplex 0 b) 1 =
        ((1 : ℂ), toComplex 0 (kS * b / (b ^ 2 + 1))) := by
      have hf0 := ((OAIBridge.contDiff_kinkCoreRaw σ).differentiable (by simp) (toComplex 0 b)).hasFDerivAt
      have hcomp := hf0.comp_hasDerivAt 0 hline
      change fderiv ℝ (OAIBridge.kinkCoreRaw σ) (toComplex 0 b) 1 =
        ((1 : ℂ), toComplex 0 ((if σ then (1 : ℝ) else -1) * b / (b ^ 2 + 1)))
      exact hcomp.unique (fs_kinkCoreRaw_a_deriv_on_teardrop σ hb_lt)
    refine (hf.comp_hasDerivAt 0 hmob).congr_deriv ?_
    rw [hmob0, show toComplex a' 0 = a' • (1 : ℂ) by apply Complex.ext <;> simp, map_smul, hk_a]
    apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul] <;> ring
  cases flipped
  · simpa [fS, tdFlipSgn] using hbase
  · simp only [↓reduceIte]
    have hfun : (fun θ : ℝ => OAIBridge.kinkCoreRaw σ (tdMobiusPos (starRingEnd ℂ (ρ • (circleParam θ).val)))) =
        fun θ : ℝ => fsKinkSymmetryCLE (OAIBridge.kinkCoreRaw σ (tdMobiusPos (ρ • (circleParam θ).val))) := by
      funext θ
      rw [fsKinkSymmetryCLE_apply, ← tdMobiusPos_conj_neg, kinkCoreRaw_equivariant_symmetry]
    rw [hfun]
    have hcomp := fsKinkSymmetryCLE.hasFDerivAt.comp_hasDerivAt 0 hbase
    refine hcomp.congr_deriv ?_
    rw [show (fsKinkSymmetryCLE : complexTwoSpace →L[ℝ] complexTwoSpace) _ = fsKinkSymmetry _ from rfl]
    apply Prod.ext <;> apply Complex.ext <;>
      simp [fsKinkSymmetry, fS, tdFlipSgn]

/-- Algebraic identity equating `tdMobiusPos (ρ • u)` with `tdMobiusNeg (ρ⁻¹ • u)` for `ρ > 0`
and `u ∈ unitCircle`! Used to match `s_neck` with `s_outer` on `s < 0`! -/
lemma tdMobiusPos_inv_eq_tdMobiusNeg {ρ : ℝ} (hρ : 0 < ρ) (u : unitCircle) :
    tdMobiusPos (ρ⁻¹ • u.val) = tdMobiusNeg (ρ • u.val) := by
  unfold tdMobiusPos tdMobiusNeg
  have huc : u.val * starRingEnd ℂ u.val = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, u.unit]; norm_num
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hnum : (1 : ℂ) - ρ⁻¹ • u.val = (ρ⁻¹ • u.val) * (starRingEnd ℂ (ρ • u.val) - 1) := by
    simp only [Complex.real_smul, Complex.ofReal_inv, map_mul, Complex.conj_ofReal]
    calc (1 : ℂ) - (ρ : ℂ)⁻¹ * u.val
        = ((ρ : ℂ)⁻¹ * (ρ : ℂ)) * (u.val * starRingEnd ℂ u.val) - (ρ : ℂ)⁻¹ * u.val := by
            rw [inv_mul_cancel₀ hρc, huc, one_mul]
      _ = (ρ : ℂ)⁻¹ * u.val * ((ρ : ℂ) * starRingEnd ℂ u.val - 1) := by ring
  have hden : (1 : ℂ) + ρ⁻¹ • u.val = (ρ⁻¹ • u.val) * (starRingEnd ℂ (ρ • u.val) + 1) := by
    simp only [Complex.real_smul, Complex.ofReal_inv, map_mul, Complex.conj_ofReal]
    calc (1 : ℂ) + (ρ : ℂ)⁻¹ * u.val
        = ((ρ : ℂ)⁻¹ * (ρ : ℂ)) * (u.val * starRingEnd ℂ u.val) + (ρ : ℂ)⁻¹ * u.val := by
            rw [inv_mul_cancel₀ hρc, huc, one_mul]
      _ = (ρ : ℂ)⁻¹ * u.val * ((ρ : ℂ) * starRingEnd ℂ u.val + 1) := by ring
  have hfac_ne : ρ⁻¹ • u.val ≠ 0 := smul_ne_zero (inv_ne_zero hρ.ne') (unitSphere.ne u)
  rw [mul_div_assoc, mul_div_assoc, hnum, hden, mul_div_mul_left _ _ hfac_ne]

lemma tdMobiusPos_conj_inv_eq_tdMobiusNeg_conj {ρ : ℝ} (hρ : 0 < ρ) (u : unitCircle) :
    tdMobiusPos (starRingEnd ℂ (ρ⁻¹ • u.val)) = tdMobiusNeg (starRingEnd ℂ (ρ • u.val)) := by
  rw [← tdMobiusPos_conj_neg, ← tdMobiusNeg_conj_neg, tdMobiusPos_inv_eq_tdMobiusNeg hρ u]

end OuterTeardropGeometry

/-! ## Section 4 — Raw Single-Kink Teardrop Curve, Blended Thickening & Zero-Winding Disk -/

section SingleKinkRawModel

/-- Plane embedding `ℂ → complexTwoSpace` centered at `(0, 3/4)` in `fsKinkTeardropPlane`:
`z = (x, y) ↦ (toComplex 0 y, toComplex (3/4 + x) 0)`. -/
def tdPlaneEmbed (z : ℂ) : complexTwoSpace :=
  (toComplex 0 z.im, toComplex (3 / 4 + z.re) 0)

/-- Plane projection `complexTwoSpace → ℂ` inverting `tdPlaneEmbed` on `fsKinkTeardropPlane`:
`p ↦ toComplex (p.2.re - 3/4) p.1.im`. -/
def tdPlaneProj (p : complexTwoSpace) : ℂ :=
  toComplex (p.2.re - 3 / 4) p.1.im

lemma tdPlaneProj_embed (z : ℂ) : tdPlaneProj (tdPlaneEmbed z) = z := by
  apply Complex.ext <;> simp [tdPlaneProj, tdPlaneEmbed]

lemma tdPlaneEmbed_proj {p : complexTwoSpace} (hp : p ∈ fsKinkTeardropPlane) :
    tdPlaneEmbed (tdPlaneProj p) = p := by
  apply Prod.ext <;> apply Complex.ext <;> simp [tdPlaneEmbed, tdPlaneProj, hp.1, hp.2]

/-- Normal-plane trivial framing `w₂` built over any planar disk `d_plane : ℂ → ℂ`! -/
def tdNormalThick (σ flipped : Bool) (d_plane : ℂ → ℂ) (q : complexTwoSpace) : complexTwoSpace :=
  (toComplex (tdFlipSgn flipped * q.2.re) (d_plane q.1).im,
   toComplex (3 / 4 + (d_plane q.1).re) (tdKinkSgn σ * tdFlipSgn flipped * q.2.im))

lemma tdNormalThick_zero (σ flipped : Bool) (d_plane : ℂ → ℂ) (z : ℂ) :
    tdNormalThick σ flipped d_plane (z, 0) = tdPlaneEmbed (d_plane z) := by
  apply Prod.ext <;> apply Complex.ext <;> simp [tdNormalThick, tdPlaneEmbed]

/-- Invertible affine equivalence `ℂ × ℂ → ℂ × ℂ` putting `tdNormalThick σ flipped id` in standard form. -/
def tdPlaneNormalCLE (σ flipped : Bool) : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
  let fS := tdFlipSgn flipped
  let kS := tdKinkSgn σ
  let f1 : complexTwoSpace →L[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((fS • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).prod
        (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))
  let f2 : complexTwoSpace →L[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
        ((kS * fS) • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))))
  let g1 : complexTwoSpace →L[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
        (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))
  let g2 : complexTwoSpace →L[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((fS • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))).prod
        ((kS * fS) • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))))
  { toFun := f1.prod f2
    invFun := g1.prod g2
    left_inv := fun ⟨z, w⟩ => by
      have hf2 : fS * fS = 1 := by rw [← sq]; exact tdFlipSgn_sq flipped
      have hk2 : kS * kS = 1 := by rw [← sq]; exact tdKinkSgn_sq σ
      apply Prod.ext <;> apply Complex.ext <;>
        simp [f1, f2, g1, g2]
      · calc fS * (fS * w.re) = (fS * fS) * w.re := by ring
          _ = w.re := by rw [hf2, one_mul]
      · calc kS * fS * (kS * fS * w.im) = (kS * kS) * (fS * fS) * w.im := by ring
          _ = w.im := by rw [hk2, hf2, one_mul, one_mul]
    right_inv := fun ⟨a, b⟩ => by
      have hf2 : fS * fS = 1 := by rw [← sq]; exact tdFlipSgn_sq flipped
      have hk2 : kS * kS = 1 := by rw [← sq]; exact tdKinkSgn_sq σ
      apply Prod.ext <;> apply Complex.ext <;>
        simp [f1, f2, g1, g2]
      · calc fS * (fS * a.re) = (fS * fS) * a.re := by ring
          _ = a.re := by rw [hf2, one_mul]
      · calc kS * fS * (kS * fS * b.im) = (kS * kS) * (fS * fS) * b.im := by ring
          _ = b.im := by rw [hk2, hf2, one_mul, one_mul]
    map_add' := (f1.prod f2).map_add
    map_smul' := (f1.prod f2).map_smul
    continuous_toFun := (f1.prod f2).continuous
    continuous_invFun := (g1.prod g2).continuous }

lemma tdNormalThick_eq_cle (σ flipped : Bool) (d_plane : ℂ → ℂ) (q : complexTwoSpace) :
    tdNormalThick σ flipped d_plane q =
      ((0 : ℂ), (3 / 4 : ℂ)) + tdPlaneNormalCLE σ flipped (d_plane q.1, q.2) := by
  cases flipped <;> cases σ <;>
    (apply Prod.ext <;> apply Complex.ext <;>
      simp [tdNormalThick, tdPlaneNormalCLE, tdFlipSgn, tdKinkSgn])

lemma tdNormalThick_thickening (σ flipped : Bool) {d_plane : ℂ → ℂ}
    (hd : DiffeoOn d_plane closedUnitDisk) {z : ℂ} (hz : z ∈ closedUnitDisk) :
    ThickeningAt (tdNormalThick σ flipped d_plane) (tdPlaneEmbed ∘ d_plane) z := by
  have h1 : LocalDiffeoAt (fun q : complexTwoSpace => (d_plane q.1, q.2)) (z, 0) :=
    (hd.localDiffeoAt z hz).prodMap (LocalDiffeoAt.id 0)
  have h2 : LocalDiffeoAt (fun p : complexTwoSpace => ((0 : ℂ), (3 / 4 : ℂ)) + tdPlaneNormalCLE σ flipped p)
      (d_plane z, 0) := by
    have ht : LocalDiffeoAt (fun p : complexTwoSpace => ((0 : ℂ), (3 / 4 : ℂ)) + p)
        (tdPlaneNormalCLE σ flipped (d_plane z, 0)) := by
      refine LocalDiffeoAt.of_local_inverse
        ⟨OAI.GeometricTopology.SmoothEmbedding.SmoothNear.of (contDiff_const.add contDiff_id),
         ContinuousLinearEquiv.refl ℝ complexTwoSpace, ?_⟩
      have h := (hasFDerivAt_const (𝕜 := ℝ) ((0 : ℂ), (3 / 4 : ℂ))
        (tdPlaneNormalCLE σ flipped (d_plane z, 0))).add
        (hasFDerivAt_id (𝕜 := ℝ) (tdPlaneNormalCLE σ flipped (d_plane z, 0)))
      rw [zero_add] at h
      exact h
    exact (LocalDiffeoAt.lin (tdPlaneNormalCLE σ flipped) _).join ht
  refine ⟨(h1.join h2).congrNear (Eventually.of_forall fun q => tdNormalThick_eq_cle σ flipped d_plane q),
    Eventually.of_forall fun u => tdNormalThick_zero σ flipped d_plane u⟩

/-- Exact normalCoordinate of `tdNormalThick σ flipped d_plane` on a vector purely in `fsKinkNormalPlane`!
Since `tdNormalThick` sends `(0, w)` linearly to `(toComplex (fS * w.re) 0, toComplex 0 (kS * fS * w.im))`,
the normal coordinate of `(toComplex (fS * a) 0, toComplex 0 (fS * b))` is literally `toComplex a (kS * b)`! -/
lemma tdNormalThick_normalCoordinate_normalPlane (σ flipped : Bool) {d_plane : ℂ → ℂ}
    (hd : DiffeoOn d_plane closedUnitDisk) {z : ℂ} (hz : z ∈ closedUnitDisk) (a b : ℝ) :
    let w₂ := tdNormalThick σ flipped d_plane
    normalCoordinate w₂ z (toComplex (tdFlipSgn flipped * a) 0, toComplex 0 (tdFlipSgn flipped * b)) =
      toComplex a (tdKinkSgn σ * b) := by
  intro w₂
  have hth := tdNormalThick_thickening σ flipped hd hz
  set v : ℂ := toComplex a (tdKinkSgn σ * b)
  have hv_eq : verticalDifferential w₂ z v =
      (toComplex (tdFlipSgn flipped * a) 0, toComplex 0 (tdFlipSgn flipped * b)) := by
    rw [verticalDifferential_eq hth.smoothAt]
    have hfd : HasFDerivAt (fun w : ℂ => w₂ (z, w))
        ((tdPlaneNormalCLE σ flipped).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) 0 := by
      have hfun : (fun w : ℂ => w₂ (z, w)) =
          fun w => (w₂ (z, 0)) + tdPlaneNormalCLE σ flipped (0, w) := by
        funext w
        cases flipped <;> cases σ <;>
          (apply Prod.ext <;> apply Complex.ext <;>
            simp [w₂, tdNormalThick, tdPlaneNormalCLE, tdFlipSgn, tdKinkSgn])
      rw [hfun]
      have hlin := ((tdPlaneNormalCLE σ flipped).toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ ℂ ℂ)).hasFDerivAt (x := (0 : ℂ))
      have h := (hasFDerivAt_const (w₂ (z, 0)) (0 : ℂ)).add hlin
      rw [zero_add] at h
      exact h
    have hcomp : HasFDerivAt (fun w : ℂ => w₂ (z, w))
        ((differential w₂ (z, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) 0 := by
      have h1 : HasFDerivAt w₂ (differential w₂ (z, 0)) (z, 0) := by
        rw [differential_eq_fderiv]
        exact (hth.smoothAt.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (fun w : ℂ => (z, w)) (ContinuousLinearMap.inr ℝ ℂ ℂ) 0 :=
        ((hasFDerivAt_const z (0 : ℂ)).prodMk (hasFDerivAt_id (0 : ℂ))).congr_fderiv
          (ContinuousLinearMap.ext fun _ => rfl)
      exact h1.comp 0 h2
    have heqL := hcomp.unique hfd
    have happ := congrArg (fun L : ℂ →L[ℝ] complexTwoSpace => L v) heqL
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at happ
    rw [happ]
    cases flipped <;> cases σ <;>
      (apply Prod.ext <;> apply Complex.ext <;>
        simp [tdPlaneNormalCLE, v, tdFlipSgn, tdKinkSgn])
  rw [← hv_eq, hth.normalCoordinate_verticalDifferential]

/-- Block-diagonal bijectivity helper on `ℝ⁴ ≃ (ℝ × ℝ) × (ℝ × ℝ)`:
if `L : (ℂ × ℂ) →L[ℝ] complexTwoSpace` maps `(1, 0), (0, 1)` into `fsKinkTeardropPlane` with nonzero
2×2 determinant, and maps `(I, 0), (0, I)` into `fsKinkNormalPlane` with nonzero 2×2 determinant,
then `L` is bijective! -/
lemma td_block_bijective {L : complexTwoSpace →L[ℝ] complexTwoSpace}
    {tx1 ty1 tx2 ty2 nx1 ny1 nx2 ny2 : ℝ}
    (h1 : L ((1 : ℂ), 0) = (toComplex 0 ty1, toComplex tx1 0))
    (h2 : L (0, (1 : ℂ)) = (toComplex 0 ty2, toComplex tx2 0))
    (h3 : L (Complex.I, 0) = (toComplex nx1 0, toComplex 0 ny1))
    (h4 : L (0, Complex.I) = (toComplex nx2 0, toComplex 0 ny2))
    (hdetT : tx1 * ty2 - ty1 * tx2 ≠ 0)
    (hdetN : nx1 * ny2 - ny1 * nx2 ≠ 0) :
    Function.Bijective L := by
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨z, w⟩ h0
    have hdec : (z, w) = z.re • ((1 : ℂ), 0) + w.re • (0, (1 : ℂ)) +
        z.im • (Complex.I, 0) + w.im • (0, Complex.I) := by
      apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul]
    rw [hdec, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      h1, h2, h3, h4] at h0
    have hr1 := congrArg (fun p : complexTwoSpace => p.1.re) h0
    have hi1 := congrArg (fun p : complexTwoSpace => p.1.im) h0
    have hr2 := congrArg (fun p : complexTwoSpace => p.2.re) h0
    have hi2 := congrArg (fun p : complexTwoSpace => p.2.im) h0
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.add_re,
      Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, toComplex_re, toComplex_im, mul_zero, sub_zero, add_zero, zero_add,
      Prod.fst_zero, Prod.snd_zero, Complex.zero_re, Complex.zero_im] at hr1 hi1 hr2 hi2
    have hzr : z.re = 0 := by
      have : (tx1 * ty2 - ty1 * tx2) * z.re = 0 := by linear_combination ty2 * hr2 - tx2 * hi1
      exact (mul_eq_zero.mp this).resolve_left hdetT
    have hwr : w.re = 0 := by
      have : (tx1 * ty2 - ty1 * tx2) * w.re = 0 := by linear_combination -ty1 * hr2 + tx1 * hi1
      exact (mul_eq_zero.mp this).resolve_left hdetT
    have hzi : z.im = 0 := by
      have : (nx1 * ny2 - ny1 * nx2) * z.im = 0 := by linear_combination ny2 * hr1 - nx2 * hi2
      exact (mul_eq_zero.mp this).resolve_left hdetN
    have hwi : w.im = 0 := by
      have : (nx1 * ny2 - ny1 * nx2) * w.im = 0 := by linear_combination -ny1 * hr1 + nx1 * hi2
      exact (mul_eq_zero.mp this).resolve_left hdetN
    apply Prod.ext <;> apply Complex.ext <;> simp [hzr, hwr, hzi, hwi]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩


lemma td_hasDerivAt_linear_blend {f g : ℝ → complexTwoSpace} {f' g' : complexTwoSpace}
    {x₀ a : ℝ} (hf : HasDerivAt f f' x₀) (hg : HasDerivAt g g' x₀) :
    HasDerivAt (fun x => (1 - a) • f x + a • g x) ((1 - a) • f' + a • g') x₀ :=
  (hf.const_smul (1 - a)).add (hg.const_smul a)

theorem td_disjoint_of_starShaped_interior
    (σ flipped : Bool) {r_strip : ℝ} (hr_pos : 0 < r_strip) (hr_small : r_strip < 1 / 100)
    (hchart_inj : InjOn (tdSymBranchChart σ flipped) (closedBall (0 : complexTwoSpace) (r_strip + r_strip)))
    {γ_raw : unitCircle → ℂ}
    (hγ_ne : ∀ v, γ_raw v ≠ 0)
    (hγ_rad_inj : Function.Injective (fun v : unitCircle => radialDirection (γ_raw v)))
    (hγ_neck : ∀ s : ℝ, |s| < r_strip →
      γ_raw (circleParam s) = toComplex (tdNeckX (r_strip / (2 * tdCutFactor)) s - 3 / 4)
        (tdNeckY (r_strip / (2 * tdCutFactor)) s))
    (hγ_curve : ∀ v : unitCircle,
      (∃ s : ℝ, |s| ≤ r_strip / 2 ∧ γ_raw v = toComplex (tdNeckX (r_strip / (2 * tdCutFactor)) s - 3 / 4)
          (tdNeckY (r_strip / (2 * tdCutFactor)) s)) ∨
      (∃ b : ℝ, b ^ 2 < 1 ∧ γ_raw v = toComplex (fsTeardropX b - 3 / 4) (fsTeardropY b)))
    {d_plane : ℂ → ℂ}
    (hd_star : ∀ z ∈ ball (0 : ℂ) 1, ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c < 1 ∧ d_plane z = c • γ_raw v) :
    let t := r_strip / (2 * tdCutFactor)
    let d₂_raw : ℂ → complexTwoSpace := tdPlaneEmbed ∘ d_plane
    (∀ z ∈ ball (0 : ℂ) 1, d₂_raw z ∈ fsKinkTeardropInt) ∧
    Disjoint (d₂_raw '' ball (0 : ℂ) 1) (range (OAIBridge.kinkCoreRaw σ)) ∧
    Disjoint (d₂_raw '' ball (0 : ℂ) 1)
      (tdSymBranchChart σ flipped '' (tdCapParam t '' closedUnitDisk)) ∧
    Disjoint (d₂_raw '' ball (0 : ℂ) 1)
      (tdSymBranchChart σ flipped '' (tdResCyl t '' closedStrip r_strip)) := by
  intro t d₂_raw
  have ht_pos : 0 < t := div_pos hr_pos (mul_pos two_pos tdCutFactor_pos)
  have ht_cut : tdCutFactor * t = r_strip / 2 := by
    dsimp only [t]; field_simp [tdCutFactor_pos.ne']
  have ht_le : t ≤ r_strip / 6 := by
    have h3 : (3 : ℝ) ≤ tdCutFactor := tdCutFactor_ge_three
    dsimp only [t]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- Step 1: Every point on `γ_raw` satisfies `1/2 < X ≤ 1` and `Y² ≤ (1 - X)(2X - 1)² / X`:
  have hγ_mem_closure : ∀ v : unitCircle,
      let X := 3 / 4 + (γ_raw v).re
      let Y := (γ_raw v).im
      1 / 2 < X ∧ X ≤ 1 ∧ Y ^ 2 ≤ (1 - X) * (2 * X - 1) ^ 2 / X := by
    intro v X Y
    rcases hγ_curve v with ⟨s, hs, hv⟩ | ⟨b, hb, hv⟩
    · have hX_eq : X = tdNeckX t s := by dsimp only [X, t]; rw [hv]; simp
      have hY_eq : Y = tdNeckY t s := by dsimp only [Y, t]; rw [hv]; simp
      rw [hX_eq, hY_eq]
      set ρ := tdSmoothAbs t s
      set ζ := (ρ + s) / 2
      set om := (ρ - s) / 2
      have hρ_ge : |s| ≤ ρ := tdSmoothAbs_ge_abs t s
      have hρ_le : ρ ≤ |s| + t := tdSmoothAbs_le_add ht_pos s
      have hζ0 : 0 ≤ ζ := by dsimp [ζ]; linarith [(abs_le.mp (le_refl |s|)).1]
      have hom0 : 0 ≤ om := by dsimp [om]; linarith [(abs_le.mp (le_refl |s|)).2]
      have hζ_lt : ζ < 1 / 8 := by dsimp [ζ]; linarith [(abs_le.mp (le_refl |s|)).2]
      have hom_lt : om < 1 / 8 := by dsimp [om]; linarith [(abs_le.mp (le_refl |s|)).1]
      have hsum_pos : 0 < ζ + om := by dsimp [ζ, om]; linarith [tdSmoothAbs_pos ht_pos s]
      rcases hζ0.eq_or_lt with hζ_eq | hζ_pos
      · -- `ζ = 0`, so `om > 0` and `(tdNeckX, tdNeckY) = (fsTeardropX b, fsTeardropY b)` with `b = (om-1)/(om+1)`:
        have hom_pos : 0 < om := by linarith
        set b := (om - 1) / (om + 1)
        have h1w : 0 < 1 + om := by linarith
        have h1w2 : 0 < 1 + om ^ 2 := by positivity
        have hX_b : tdNeckX t s = fsTeardropX b := by
          unfold tdNeckX fsTeardropX tdBranchX
          change 1 / 2 + ζ / (1 + ζ ^ 2) + om / (1 + om ^ 2) = 1 / (b ^ 2 + 1)
          rw [← hζ_eq]; dsimp only [b]; field_simp [h1w.ne', (show om + 1 ≠ 0 by linarith), h1w2.ne']; ring
        have hY_b : tdNeckY t s = fsTeardropY b := by
          unfold tdNeckY fsTeardropY tdBranchY
          change 2 * om * (1 - om) / ((1 + om) * (1 + om ^ 2)) -
            2 * ζ * (1 - ζ) / ((1 + ζ) * (1 + ζ ^ 2)) = b * (b ^ 2 - 1) / (b ^ 2 + 1)
          rw [← hζ_eq]; dsimp only [b]; field_simp [h1w.ne', (show om + 1 ≠ 0 by linarith), h1w2.ne']; ring
        rw [hX_b, hY_b]
        have hb2 : b ^ 2 < 1 := by
          dsimp [b]; rw [div_pow, div_lt_one (by positivity : 0 < (om + 1) ^ 2)]; nlinarith
        have hden : 0 < b ^ 2 + 1 := by positivity
        refine ⟨by unfold fsTeardropX; rw [div_lt_div_iff₀ (by norm_num) hden]; linarith,
          by unfold fsTeardropX; rw [div_le_one hden]; linarith [sq_nonneg b], ?_⟩
        apply le_of_eq; unfold fsTeardropX fsTeardropY; field_simp [hden.ne']; ring
      · rcases hom0.eq_or_lt with hom_eq | hom_pos
        · set b := (1 - ζ) / (1 + ζ)
          have h1z : 0 < 1 + ζ := by linarith
          have h1z2 : 0 < 1 + ζ ^ 2 := by positivity
          have hX_b : tdNeckX t s = fsTeardropX b := by
            unfold tdNeckX fsTeardropX tdBranchX
            change 1 / 2 + ζ / (1 + ζ ^ 2) + om / (1 + om ^ 2) = 1 / (b ^ 2 + 1)
            rw [← hom_eq]; dsimp only [b]; field_simp [h1z.ne', h1z2.ne']; ring
          have hY_b : tdNeckY t s = fsTeardropY b := by
            unfold tdNeckY fsTeardropY tdBranchY
            change 2 * om * (1 - om) / ((1 + om) * (1 + om ^ 2)) -
              2 * ζ * (1 - ζ) / ((1 + ζ) * (1 + ζ ^ 2)) = b * (b ^ 2 - 1) / (b ^ 2 + 1)
            rw [← hom_eq]; dsimp only [b]; field_simp [h1z.ne', h1z2.ne']; ring
          rw [hX_b, hY_b]
          have hb2 : b ^ 2 < 1 := by
            dsimp [b]; rw [div_pow, div_lt_one (by positivity : 0 < (1 + ζ) ^ 2)]; nlinarith
          have hden : 0 < b ^ 2 + 1 := by positivity
          refine ⟨by unfold fsTeardropX; rw [div_lt_div_iff₀ (by norm_num) hden]; linarith,
            by unfold fsTeardropX; rw [div_le_one hden]; linarith [sq_nonneg b], ?_⟩
          apply le_of_eq; unfold fsTeardropX fsTeardropY; field_simp [hden.ne']; ring
        · -- Both `ζ > 0` and `om > 0`: `fsBridge_mem_teardropInt` gives strict interior membership!
          have hmem := fsBridge_mem_teardropInt hζ_pos hζ_lt hom_pos hom_lt
          have hX_br : tdNeckX t s = fsBridgeX ζ om := rfl
          have hY_br : tdNeckY t s = fsBridgeY ζ om := rfl
          rw [hX_br, hY_br]
          exact ⟨hmem.2.1, hmem.2.2.1.le, hmem.2.2.2.le⟩
    · have hX_eq : X = fsTeardropX b := by dsimp only [X]; rw [hv]; simp
      have hY_eq : Y = fsTeardropY b := by dsimp only [Y]; rw [hv]; simp
      rw [hX_eq, hY_eq]
      have hden : 0 < b ^ 2 + 1 := by positivity
      refine ⟨by unfold fsTeardropX; rw [div_lt_div_iff₀ (by norm_num) hden]; linarith,
        by unfold fsTeardropX; rw [div_le_one hden]; linarith [sq_nonneg b], ?_⟩
      apply le_of_eq; unfold fsTeardropX fsTeardropY; field_simp [hden.ne']; ring
  -- Step 2: `d₂_raw z ∈ fsKinkTeardropInt` for all `z ∈ ball 0 1`:
  have hd2_int : ∀ z ∈ ball (0 : ℂ) 1, d₂_raw z ∈ fsKinkTeardropInt := by
    intro z hz
    obtain ⟨c, v, hc0, hc1, hdz⟩ := hd_star z hz
    have hv := hγ_mem_closure v
    have hP : 0 ≤ fsTeardropPoly (3 / 4 + (γ_raw v).re) (γ_raw v).im := by
      unfold fsTeardropPoly
      have hxpos : 0 < 3 / 4 + (γ_raw v).re := by linarith [hv.1]
      have hmul := (le_div_iff₀ hxpos).mp hv.2.2
      linarith
    have hst := fsKinkTeardropInt_starShaped hv.1 hv.2.1 hP hc0 hc1
    have hEq : d₂_raw z = fsToTeardropPlane (c • γ_raw v) := by
      change tdPlaneEmbed (d_plane z) = _
      rw [hdz]; rfl
    rw [hEq]; exact hst
  have hsym_ball : ∀ x y : ℂ, (x, y) ∈ closedBall (0 : complexTwoSpace) (r_strip + r_strip) →
      (starRingEnd ℂ x, starRingEnd ℂ y) ∈ closedBall (0 : complexTwoSpace) (r_strip + r_strip) := by
    intro x y hxy
    rw [mem_closedBall_zero_iff] at hxy ⊢
    change max ‖starRingEnd ℂ x‖ ‖starRingEnd ℂ y‖ ≤ r_strip + r_strip
    simpa [Complex.norm_conj] using hxy
  have hreal_of_plane : ∀ {p : complexTwoSpace}, p ∈ closedBall (0 : complexTwoSpace) (r_strip + r_strip) →
      tdSymBranchChart σ flipped p ∈ fsKinkTeardropPlane → p.1.im = 0 ∧ p.2.im = 0 := by
    rintro ⟨x, y⟩ hp hpl
    have hfix : fsKinkSymmetry (tdSymBranchChart σ flipped (x, y)) = tdSymBranchChart σ flipped (x, y) :=
      (fsKinkSymmetry_eq_self_iff _).mpr hpl
    rw [← tdSymBranchChart_equivariant] at hfix
    have heq := hchart_inj (hsym_ball x y hp) hp hfix
    have h1 := congrArg (fun q : complexTwoSpace => q.1.im) heq
    have h2 := congrArg (fun q : complexTwoSpace => q.2.im) heq
    simp only [Complex.conj_im] at h1 h2
    exact ⟨by linarith, by linarith⟩
  refine ⟨hd2_int, (fs_kinkTeardropInt_disjoint_core σ).mono_left (by rintro _ ⟨z, hz, rfl⟩; exact hd2_int z hz), ?_, ?_⟩
  · -- Disjoint from `tdSymBranchChart σ flipped '' (tdCapParam t '' closedUnitDisk)`:
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, heq⟩
    have hmem_b : tdCapParam t w ∈ closedBall (0 : complexTwoSpace) (r_strip + r_strip) :=
      mem_closedBall_zero_iff.mpr ((norm_tdCapParam_le ht_pos hw).trans (by linarith))
    have hpl : tdSymBranchChart σ flipped (tdCapParam t w) ∈ fsKinkTeardropPlane :=
      heq.symm ▸ (hd2_int z hz).1
    have hreal := hreal_of_plane hmem_b hpl
    have hwim : w.im = 0 := by
      have h1 : (t • w).im = 0 := hreal.1
      simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left ht_pos.ne'
    have hwx : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hwim])
    have hwx_abs : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans (mem_closedUnitDisk_iff.mp hw)
    have hcap_le := tdBranchChart_capParam_real_le σ ht_pos (by linarith) hwx_abs
    have hcap_real_eq : tdSymBranchChart σ flipped (tdCapParam t w) = tdBranchChart σ (tdCapParam t ((w.re : ℝ) : ℂ)) := by
      conv_lhs => rw [hwx]
      have hx : |t * w.re| ≤ 1 / 3 := by
        rw [abs_mul, abs_of_pos ht_pos]; nlinarith
      have h1 : tdCapParam t ((w.re : ℝ) : ℂ) = (((t * w.re : ℝ) : ℂ), ((0 : ℝ) : ℂ)) := by
        apply Prod.ext <;> simp [tdCapParam, Complex.real_smul]
      rw [h1, tdSymBranchChart_real_eq σ flipped hx (by norm_num)]
    rw [hcap_real_eq] at heq
    have hy0 : (d₂_raw z).1.im = 0 := by
      rw [← heq, hcap_le.1]; simp
    have hx_le : (d₂_raw z).2.re ≤ tdNeckX t 0 := by
      have h := hcap_le.2.1
      have h0 : (tdBranchChart σ (tdResCyl t (1, 0))).2.re = tdNeckX t 0 := by
        rw [tdBranchChart_neck_eq σ ht_pos (by rw [abs_zero]; linarith)]; rfl
      rw [← heq, ← h0]; exact h
    obtain ⟨c, v, hc0, hc1, hdz⟩ := hd_star z hz
    have hnx_lt : tdNeckX t 0 < 3 / 4 := by
      have := (tdNeck_starShaped_pos ht_pos (by rw [abs_zero]; linarith)).1; linarith
    have hx_val : (d₂_raw z).2.re = 3 / 4 + c * (γ_raw v).re := by
      change 3 / 4 + (d_plane z).re = _; rw [hdz]; simp [Complex.real_smul]
    have hy_val : c * (γ_raw v).im = 0 := by
      have : (d₂_raw z).1.im = c * (γ_raw v).im := by change (d_plane z).im = _; rw [hdz]; simp [Complex.real_smul]
      linarith
    rcases mul_eq_zero.mp hy_val with rfl | hγim0
    · linarith
    · -- `(γ_raw v).im = 0` → either `(γ_raw v).re > 0` (contradicting `hx_le`) OR `γ_raw v` is on the neck at `s = 0`!
      rcases hγ_curve v with ⟨s, hs, hv⟩ | ⟨b, hb, hv⟩
      · have hs0 : s = 0 := by
          rw [hv, toComplex_im] at hγim0
          have hsg := tdNeckY_sign ht_pos (by linarith : |s| + t ≤ 1 / 50)
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · linarith [hsg.2.2 hlt]
          · linarith [hsg.1 hgt]
        subst hs0
        rw [hv, toComplex_re] at hx_val
        nlinarith
      · rw [hv, toComplex_im] at hγim0
        unfold fsTeardropY at hγim0
        have hb0 : b = 0 := by
          have hnum := (div_eq_zero_iff.mp hγim0).resolve_right (by positivity : b ^ 2 + 1 ≠ 0)
          exact (mul_eq_zero.mp hnum).resolve_right (by linarith)
        rw [hv, hb0, toComplex_re, fsTeardropX] at hx_val
        norm_num at hx_val; nlinarith
  · -- Disjoint from `tdSymBranchChart σ flipped '' (tdResCyl t '' closedStrip r_strip)`:
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨_, ⟨⟨u, s⟩, hs, rfl⟩, heq⟩
    change |s| ≤ r_strip at hs
    have hmem_b : tdResCyl t (u, s) ∈ closedBall (0 : complexTwoSpace) (r_strip + r_strip) :=
      mem_closedBall_zero_iff.mpr ((norm_tdResCyl_le ht_pos (u, s)).trans (by linarith))
    have hpl : tdSymBranchChart σ flipped (tdResCyl t (u, s)) ∈ fsKinkTeardropPlane :=
      heq.symm ▸ (hd2_int z hz).1
    have hreal := hreal_of_plane hmem_b hpl
    have huim : u.val.im = 0 := by
      have h1 : (tdSmoothAbs t s • u.val).im = 0 := hreal.1
      simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left (tdSmoothAbs_pos ht_pos s).ne'
    have hure_sq : u.val.re ^ 2 = 1 := by
      have h := Complex.normSq_apply u.val
      rw [Complex.normSq_eq_norm_sq, u.unit, huim] at h; nlinarith
    rcases sq_eq_one_iff.mp hure_sq with hu1 | hum1
    · have hu_eq : u = 1 := Subtype.ext (Complex.ext hu1 huim)
      subst hu_eq
      by_cases hst : |s| < r_strip / 2
      · -- Point lies ON `γ_raw (circleParam s)` itself — impossible for `c < 1` by ray bijectivity!
        have hneck := tdSymBranchChart_neck_eq σ flipped ht_pos (show |s| + t ≤ 1 / 3 by linarith)
        rw [hneck] at heq
        obtain ⟨c, v, hc0, hc1, hdz⟩ := hd_star z hz
        have hproj : d_plane z = γ_raw (circleParam s) := by
          have hp := congrArg tdPlaneProj heq
          change tdPlaneProj (toComplex 0 (tdNeckY t s), toComplex (tdNeckX t s) 0) =
            tdPlaneProj (tdPlaneEmbed (d_plane z)) at hp
          rw [tdPlaneProj_embed] at hp
          rw [← hp, hγ_neck s (by linarith)]; rfl
        rw [hdz] at hproj
        have hc_pos : 0 < c := by
          rcases hc0.eq_or_lt with rfl | hpos
          · rw [zero_smul] at hproj; exact (hγ_ne _ hproj.symm).elim
          · exact hpos
        have hrad_eq : radialDirection (γ_raw v) = radialDirection (γ_raw (circleParam s)) := by
          rw [← hproj, radialDirection_smul hc_pos]
        have hv_eq : v = circleParam s := hγ_rad_inj hrad_eq
        rw [hv_eq] at hproj
        have hnorm := congrArg norm hproj
        rw [norm_smul, Real.norm_of_nonneg hc0] at hnorm
        have hgn : 0 < ‖γ_raw (circleParam s)‖ := norm_pos_iff.mpr (hγ_ne _)
        nlinarith
      · -- `|s| ≥ r_strip / 2 = tdCutFactor * t`: lies on `range (kinkCoreRaw σ)`, contradicting `hd2_int`!
        push Not at hst
        have hcone : tdResCyl t (1, s) = resolutionCylinder 0 (1, s) :=
          tdResCyl_of_cone ht_pos (by linarith)
        rw [hcone] at heq
        have hs_ne : s ≠ 0 := fun h0 => by rw [h0, abs_zero] at hst; linarith
        rcases lt_or_gt_of_ne hs_ne with hs0 | hs0
        · rw [tdSymBranchChart_cone_neg σ flipped 1 hs0] at heq
          exact disjoint_left.mp (fs_kinkTeardropInt_disjoint_core σ) (hd2_int z hz) ⟨_, heq⟩
        · rw [tdSymBranchChart_cone_pos σ flipped 1 hs0] at heq
          exact disjoint_left.mp (fs_kinkTeardropInt_disjoint_core σ) (hd2_int z hz) ⟨_, heq⟩
    · have hu_eq : u = -1 := Subtype.ext (Complex.ext hum1 (by simpa using huim))
      subst hu_eq
      have hx_le : |tdSmoothAbs t s| ≤ 1 / 3 := by
        rw [abs_of_pos (tdSmoothAbs_pos ht_pos s)]; linarith [tdSmoothAbs_le_add ht_pos s]
      have hy_le : |s| ≤ 1 / 3 := by linarith
      have hrc : tdResCyl t (-1, s) = (((-tdSmoothAbs t s : ℝ) : ℂ), ((-s : ℝ) : ℂ)) := by
        apply Prod.ext <;> simp [tdResCyl, Complex.real_smul]
      have hre_le : (tdSymBranchChart σ flipped (tdResCyl t (-1, s))).2.re ≤ 1 / 2 := by
        rw [hrc, tdSymBranchChart_real_eq σ flipped (by simpa using hx_le) (by simpa using hy_le), ← hrc]
        exact tdBranchChart_neg_one_re_le_half σ ht_pos (by linarith)
      rw [heq] at hre_le
      linarith [(hd2_int z hz).2.1]


end SingleKinkRawModel

#print axioms tdThickRes_thickening
#print axioms tdNeck_inward_deriv
#print axioms tdNeck_eta_deriv_normalPlane
#print axioms tdOuter_starVel_pos
#print axioms tdOuter_theta_deriv_normalPlane
#print axioms tdNormalThick_normalCoordinate_normalPlane
#print axioms td_disjoint_of_starShaped_interior

end Poincare4DModern.Core
