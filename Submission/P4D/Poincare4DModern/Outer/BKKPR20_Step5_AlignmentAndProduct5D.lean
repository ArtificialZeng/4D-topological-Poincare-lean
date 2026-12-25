import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step12_HandleTradingAndSlides5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step5_GeometricCancelToProduct5D
import Submission.P4D.Poincare4DModern.DiffTop.InvarianceOfDomain4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 20 Step 5 — Smooth-to-Topological Local `C¹` Transverse Alignment,
Constant-Latitude Cap Reparametrizations, L-Corner External Collars, and
Unconditional 5D 2/3-Handle Cancellation Product Theorem

This module bridges the output of `BKKPR20_Step34_CliffordDualsAndDET5D`
(an open-fix topological Whitney isotopy `F : GlobalIsotopy M_mid` fixing an open neighborhood
`U_fix ⊇ Set.range p` pointwise and achieving `((F.homeo 1) '' T_y) ∩ S_x = if perm x = y then {p x} else ∅`)
directly into `BKKPR20_Step5_GeometricCancelToProduct5D.product_of_geometricCancelling23PairData_5d`
(**ZERO smooth structure on the collar-twisted cobordism `W'`!**):

1. **Part 1 — Exact 3D Model Reparametrizations (`householder3`, `gnomonicN`/`gnomonicS`,
   `cube3ToDisk3Cap`, `modelH2ToDiskCap`, `modelH3ToDiskCap`, `modelH3DiagSignHomeo`)**:
   - 3D Householder linear isometry `householder3 u v : Euc 3 ≃ₗᵢ[ℝ] Euc 3` moving any pole
     `u ∈ unitSphere 3` smoothly onto `v ∈ unitSphere 3`.
   - Exact constant-latitude boundary homeomorphism `cube3BdryToSphereCap r : unitCubeBoundary 3 ≃ₜ unitSphere 3`
     and its radial extension `cube3ToDisk3Cap r : unitCube 3 ≃ₜ unitDisk 3` (via `radialExtendHomeo`)
     sending the top face `{w = 1}` identically to `gnomonicN (r • cubeToDiskFun y)` and the upper
     side-wall collar `{supNorm y = 1, w ∈ [1/2, 1]}` identically to
     `gnomonicN (r • cubeToDiskFun ((2 - w) • y))`!
   - Model handle reparametrizations `modelH2ToDiskCap`, `modelH3ToDiskCap`, and `modelH3DiagSignHomeo`.

2. **Part 2 — Compactly Supported `C¹` Transverse Graph Straightening & Alignment on `Euc 2 × Euc 2`**:
   - `exists_compact_c1_graph_straighten_isotopy_4d`: fixes `{u = 0}` pointwise, preserves `HasStrictFDerivAt`
     near `(0, 0)`, and flattens `{Φ(x, 0)}` onto `{v = 0}` near `(0, 0)`.
   - `exists_compact_c1_transverse_align_isotopy_4d`: chains graph straightening with
     `exists_compact_local_diffeo_align_isotopy_4d` at a smaller radius where `T''` is preserved setwise
     (introducing ZERO new intersections with `S = {u = 0}`) and yields
     `H.homeo 1 (Φ (x, y)) = (diagSign2 sx x, diagSign2 sy y)` on `{‖x‖ ≤ r₀ ∧ ‖y‖ ≤ r₀}`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function unitInterval
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped NNReal Topology BigOperators RealInnerProductSpace

/-! ## Part 1 — Exact 3D Model Reparametrizations (`householder3`, `gnomonicN`/`S`, `cube3ToDisk3Cap`) -/

section Part1ModelReparametrizations

/-- Horizontal 2D projection `(p₀, p₁)` of `p : Euc 3`. -/
def horiz3 (p : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![p 0, p 1]

/-- Assemble `(v : Euc 2, z : ℝ)` into `Euc 3`. -/
def mkEuc3 (v : Euc 2) (z : ℝ) : Euc 3 :=
  WithLp.toLp 2 ![v 0, v 1, z]

lemma horiz3_mkEuc3 (v : Euc 2) (z : ℝ) : horiz3 (mkEuc3 v z) = v := by
  ext i; fin_cases i <;> simp [horiz3, mkEuc3]

lemma mkEuc3_apply_2 (v : Euc 2) (z : ℝ) : (mkEuc3 v z) 2 = z := by
  simp [mkEuc3]

lemma mkEuc3_horiz3 (p : Euc 3) : mkEuc3 (horiz3 p) (p 2) = p := by
  ext i; fin_cases i <;> simp [horiz3, mkEuc3]

lemma continuous_horiz3 : Continuous horiz3 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
  · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1

lemma continuous_mkEuc3 : Continuous (fun q : Euc 2 × ℝ => mkEuc3 q.1 q.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_fst
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_fst
  · exact continuous_snd

lemma norm_sq_mkEuc3 (v : Euc 2) (z : ℝ) : ‖mkEuc3 v z‖ ^ 2 = ‖v‖ ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [mkEuc3, Real.norm_eq_abs, sq_abs]

lemma norm_sq_euc3_split (p : Euc 3) : ‖p‖ ^ 2 = ‖horiz3 p‖ ^ 2 + (p 2) ^ 2 := by
  simpa [mkEuc3_horiz3] using norm_sq_mkEuc3 (horiz3 p) (p 2)

lemma supNorm_mkEuc3 (v : Euc 2) (z : ℝ) : supNorm (mkEuc3 v z) = max (supNorm v) |z| := by
  have hnn : 0 ≤ max (supNorm v) |z| := le_trans (supNorm_nonneg v) (le_max_left _ _)
  apply le_antisymm
  · rw [supNorm_le_iff hnn]
    intro i; fin_cases i
    · exact (abs_apply_le_supNorm v 0).trans (le_max_left _ _)
    · exact (abs_apply_le_supNorm v 1).trans (le_max_left _ _)
    · exact le_max_right _ _
  · refine max_le ?_ ?_
    · rw [supNorm_le_iff (supNorm_nonneg _)]
      intro i; fin_cases i
      · exact abs_apply_le_supNorm (mkEuc3 v z) 0
      · exact abs_apply_le_supNorm (mkEuc3 v z) 1
    · exact abs_apply_le_supNorm (mkEuc3 v z) 2

lemma supNorm_euc3_split (p : Euc 3) : supNorm p = max (supNorm (horiz3 p)) |p 2| := by
  simpa [mkEuc3_horiz3] using supNorm_mkEuc3 (horiz3 p) (p 2)

lemma cube2ProdIccHomeoCube3_val (u : unitCube 2) (t : Icc (-1 : ℝ) 1) :
    (cube2ProdIccHomeoCube3 (u, t)).1 = mkEuc3 u.1 t.1 := by
  ext i; fin_cases i <;> rfl

/-- North pole `(0, 0, 1) ∈ unitSphere 3`. -/
def northPoleU3 : unitSphere 3 :=
  ⟨mkEuc3 0 1, by
    rw [unitSphere, mem_sphere_zero_iff_norm]
    have hsq : ‖mkEuc3 (0 : Euc 2) 1‖ ^ 2 = 1 := by rw [norm_sq_mkEuc3]; simp
    nlinarith [norm_nonneg (mkEuc3 (0 : Euc 2) 1)]⟩

/-- South pole `(0, 0, -1) ∈ unitSphere 3`. -/
def southPoleU3 : unitSphere 3 :=
  ⟨mkEuc3 0 (-1), by
    rw [unitSphere, mem_sphere_zero_iff_norm]
    have hsq : ‖mkEuc3 (0 : Euc 2) (-1)‖ ^ 2 = 1 := by rw [norm_sq_mkEuc3]; simp
    nlinarith [norm_nonneg (mkEuc3 (0 : Euc 2) (-1))]⟩

/-- **3D Householder Linear Isometry (`householder3 u v : Euc 3 ≃ₗᵢ[ℝ] Euc 3`)**:
Involutive linear isometry sending `u.1 ↦ v.1` and `v.1 ↦ u.1` for ANY `u v : unitSphere 3`! -/
def householder3 (u v : unitSphere 3) : Euc 3 ≃ₗᵢ[ℝ] Euc 3 := by
  classical
  by_cases huv : u = v
  · exact LinearIsometryEquiv.refl ℝ (Euc 3)
  · let w : Euc 3 := u.1 - v.1
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr (fun h => huv (Subtype.ext h))
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw_ne) 2
    let R : Euc 3 → Euc 3 := fun z => z - ((2 * ⟪w, z⟫) / ‖w‖ ^ 2) • w
    have hR_add : ∀ x y, R (x + y) = R x + R y := fun x y => by
      dsimp only [R]
      rw [inner_add_right, mul_add, add_div, add_smul]
      abel
    have hR_smul : ∀ (c : ℝ) (x : Euc 3), R (c • x) = c • R x := fun c x => by
      dsimp only [R]
      rw [inner_smul_right]
      have hcoef : 2 * (c * ⟪w, x⟫) / ‖w‖ ^ 2 = c * (2 * ⟪w, x⟫ / ‖w‖ ^ 2) := by ring
      rw [hcoef, mul_smul, ← smul_sub]
    have hR_invol : ∀ z, R (R z) = z := fun z => by
      dsimp only [R]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcoef : 2 * (⟪w, z⟫ - 2 * ⟪w, z⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * ⟪w, z⟫ / ‖w‖ ^ 2) := by
        rw [div_mul_cancel₀ _ hw_sq_pos.ne']; ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hR_norm : ∀ z, ‖R z‖ = ‖z‖ := fun z => by
      have hsq : ‖R z‖ ^ 2 = ‖z‖ ^ 2 := by
        dsimp only [R]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm z w]
        field_simp [hw_sq_pos.ne']
        ring
      nlinarith [norm_nonneg (R z), norm_nonneg z]
    exact
      { toFun := R
        invFun := R
        map_add' := hR_add
        map_smul' := hR_smul
        left_inv := hR_invol
        right_inv := hR_invol
        norm_map' := hR_norm }

lemma householder3_apply_left (u v : unitSphere 3) : householder3 u v u.1 = v.1 := by
  unfold householder3
  by_cases huv : u = v
  · rw [dite_eq_left huv, huv]; rfl
  · rw [dite_eq_right huv]
    change u.1 - ((2 * ⟪u.1 - v.1, u.1⟫) / ‖u.1 - v.1‖ ^ 2) • (u.1 - v.1) = v.1
    have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hw_ne : u.1 - v.1 ≠ 0 := sub_ne_zero.mpr (fun h => huv (Subtype.ext h))
    have hw_sq_ne : ‖u.1 - v.1‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.mpr hw_ne) 2).ne'
    have hinner : 2 * ⟪u.1 - v.1, u.1⟫ = ‖u.1 - v.1‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real, hu, hv, real_inner_comm v.1 u.1]
      ring
    rw [hinner, div_self hw_sq_ne, one_smul]
    abel

lemma householder3_self (u v : unitSphere 3) (z : Euc 3) :
    householder3 u v (householder3 u v z) = z := by
  unfold householder3
  by_cases huv : u = v
  · rw [dite_eq_left huv]; rfl
  · rw [dite_eq_right huv]
    change (z - (2 * ⟪u.1 - v.1, z⟫ / ‖u.1 - v.1‖ ^ 2) • (u.1 - v.1)) -
      (2 * ⟪u.1 - v.1, z - (2 * ⟪u.1 - v.1, z⟫ / ‖u.1 - v.1‖ ^ 2) • (u.1 - v.1)⟫ / ‖u.1 - v.1‖ ^ 2) •
        (u.1 - v.1) = z
    have hw_ne : u.1 - v.1 ≠ 0 := sub_ne_zero.mpr (fun h => huv (Subtype.ext h))
    have hw_sq_ne : ‖u.1 - v.1‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.mpr hw_ne) 2).ne'
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hcoef : 2 * (⟪u.1 - v.1, z⟫ - 2 * ⟪u.1 - v.1, z⟫ / ‖u.1 - v.1‖ ^ 2 * ‖u.1 - v.1‖ ^ 2) / ‖u.1 - v.1‖ ^ 2 =
        -(2 * ⟪u.1 - v.1, z⟫ / ‖u.1 - v.1‖ ^ 2) := by
      rw [div_mul_cancel₀ _ hw_sq_ne]; ring
    rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Induced homeomorphism `unitDisk 3 ≃ₜ unitDisk 3` of `householder3 u v`. -/
def householder3Disk (u v : unitSphere 3) : unitDisk 3 ≃ₜ unitDisk 3 where
  toFun z := ⟨householder3 u v z.1, by
    simpa [unitDisk, Metric.mem_closedBall, dist_zero_right] using z.2⟩
  invFun z := ⟨(householder3 u v).symm z.1, by
    simpa [unitDisk, Metric.mem_closedBall, dist_zero_right] using z.2⟩
  left_inv z := Subtype.ext ((householder3 u v).symm_apply_apply z.1)
  right_inv z := Subtype.ext ((householder3 u v).apply_symm_apply z.1)
  continuous_toFun := continuous_induced_rng.mpr ((householder3 u v).continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr ((householder3 u v).symm.continuous.comp continuous_subtype_val)

/-- Induced homeomorphism `unitSphere 3 ≃ₜ unitSphere 3` of `householder3 u v`. -/
def householder3Sphere (u v : unitSphere 3) : unitSphere 3 ≃ₜ unitSphere 3 where
  toFun z := ⟨householder3 u v z.1, by
    simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using z.2⟩
  invFun z := ⟨(householder3 u v).symm z.1, by
    simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using z.2⟩
  left_inv z := Subtype.ext ((householder3 u v).symm_apply_apply z.1)
  right_inv z := Subtype.ext ((householder3 u v).apply_symm_apply z.1)
  continuous_toFun := continuous_induced_rng.mpr ((householder3 u v).continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr ((householder3 u v).symm.continuous.comp continuous_subtype_val)

/-- Smooth northern gnomonic chart `y ↦ (y, 1) / √(‖y‖² + 1)` from `Euc 2` to `unitSphere 3`. -/
def gnomonicN (y : Euc 2) : unitSphere 3 :=
  ⟨(1 / Real.sqrt (‖y‖ ^ 2 + 1)) • mkEuc3 y 1, by
    rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs]
    have hpos : 0 < ‖y‖ ^ 2 + 1 := by positivity
    have hsq : 0 < Real.sqrt (‖y‖ ^ 2 + 1) := Real.sqrt_pos.mpr hpos
    have hnorm : ‖mkEuc3 y 1‖ = Real.sqrt (‖y‖ ^ 2 + 1) := by
      have h1 : ‖mkEuc3 y 1‖ ^ 2 = ‖y‖ ^ 2 + 1 := by rw [norm_sq_mkEuc3]; ring
      rw [← Real.sqrt_sq (norm_nonneg (mkEuc3 y 1)), h1]
    rw [abs_of_pos (div_pos one_pos hsq), hnorm, one_div, inv_mul_cancel₀ hsq.ne']⟩

/-- Smooth southern gnomonic chart `x ↦ (x, -1) / √(‖x‖² + 1)` from `Euc 2` to `unitSphere 3`. -/
def gnomonicS (x : Euc 2) : unitSphere 3 :=
  ⟨(1 / Real.sqrt (‖x‖ ^ 2 + 1)) • mkEuc3 x (-1), by
    rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs]
    have hpos : 0 < ‖x‖ ^ 2 + 1 := by positivity
    have hsq : 0 < Real.sqrt (‖x‖ ^ 2 + 1) := Real.sqrt_pos.mpr hpos
    have hnorm : ‖mkEuc3 x (-1)‖ = Real.sqrt (‖x‖ ^ 2 + 1) := by
      have h1 : ‖mkEuc3 x (-1)‖ ^ 2 = ‖x‖ ^ 2 + 1 := by rw [norm_sq_mkEuc3]; ring
      rw [← Real.sqrt_sq (norm_nonneg (mkEuc3 x (-1))), h1]
    rw [abs_of_pos (div_pos one_pos hsq), hnorm, one_div, inv_mul_cancel₀ hsq.ne']⟩

lemma gnomonicN_zero : gnomonicN 0 = northPoleU3 := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [gnomonicN, northPoleU3, mkEuc3]

lemma gnomonicS_zero : gnomonicS 0 = southPoleU3 := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [gnomonicS, southPoleU3, mkEuc3]

lemma gnomonicN_apply_2 (y : Euc 2) : (gnomonicN y).1 2 = 1 / Real.sqrt (‖y‖ ^ 2 + 1) := by
  simp [gnomonicN, mkEuc3]

lemma gnomonicS_apply_2 (x : Euc 2) : (gnomonicS x).1 2 = -(1 / Real.sqrt (‖x‖ ^ 2 + 1)) := by
  simp [gnomonicS, mkEuc3]

lemma continuous_gnomonicN : Continuous gnomonicN := by
  refine continuous_induced_rng.mpr ?_
  have hden : Continuous (fun y : Euc 2 => 1 / Real.sqrt (‖y‖ ^ 2 + 1)) :=
    continuous_const.div ((continuous_norm.pow 2).add continuous_const).sqrt
      (fun y => (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ‖y‖ ^ 2 + 1)).ne')
  exact hden.smul (continuous_mkEuc3.comp (continuous_id.prodMk continuous_const))

lemma continuous_gnomonicS : Continuous gnomonicS := by
  refine continuous_induced_rng.mpr ?_
  have hden : Continuous (fun x : Euc 2 => 1 / Real.sqrt (‖x‖ ^ 2 + 1)) :=
    continuous_const.div ((continuous_norm.pow 2).add continuous_const).sqrt
      (fun x => (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ‖x‖ ^ 2 + 1)).ne')
  exact hden.smul (continuous_mkEuc3.comp (continuous_id.prodMk continuous_const))

lemma gnomonicN_inj : Function.Injective gnomonicN := fun y₁ y₂ hEq => by
  have hv := congrArg Subtype.val hEq
  have h2 : (gnomonicN y₁).1 2 = (gnomonicN y₂).1 2 := congrFun (congrArg WithLp.ofLp hv) 2
  rw [gnomonicN_apply_2, gnomonicN_apply_2] at h2
  have hpos₂ : 0 < Real.sqrt (‖y₂‖ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (‖y₁‖ ^ 2 + 1) = Real.sqrt (‖y₂‖ ^ 2 + 1) :=
    inv_inj.mp (by simpa [one_div] using h2)
  ext i
  have hi : (gnomonicN y₁).1 ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ =
      (gnomonicN y₂).1 ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ := congrFun (congrArg WithLp.ofLp hv) _
  fin_cases i
  · simp only [gnomonicN, mkEuc3, PiLp.smul_apply, smul_eq_mul] at hi
    rw [hsq] at hi
    exact mul_left_cancel₀ (div_pos one_pos hpos₂).ne' hi
  · simp only [gnomonicN, mkEuc3, PiLp.smul_apply, smul_eq_mul] at hi
    rw [hsq] at hi
    exact mul_left_cancel₀ (div_pos one_pos hpos₂).ne' hi

lemma gnomonicS_inj : Function.Injective gnomonicS := fun x₁ x₂ hEq => by
  have hv := congrArg Subtype.val hEq
  have h2 : (gnomonicS x₁).1 2 = (gnomonicS x₂).1 2 := congrFun (congrArg WithLp.ofLp hv) 2
  rw [gnomonicS_apply_2, gnomonicS_apply_2] at h2
  have hpos₂ : 0 < Real.sqrt (‖x₂‖ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (‖x₁‖ ^ 2 + 1) = Real.sqrt (‖x₂‖ ^ 2 + 1) :=
    inv_inj.mp (by simpa [one_div] using neg_inj.mp h2)
  ext i
  have hi : (gnomonicS x₁).1 ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ =
      (gnomonicS x₂).1 ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ := congrFun (congrArg WithLp.ofLp hv) _
  fin_cases i
  · simp only [gnomonicS, mkEuc3, PiLp.smul_apply, smul_eq_mul] at hi
    rw [hsq] at hi
    exact mul_left_cancel₀ (div_pos one_pos hpos₂).ne' hi
  · simp only [gnomonicS, mkEuc3, PiLp.smul_apply, smul_eq_mul] at hi
    rw [hsq] at hi
    exact mul_left_cancel₀ (div_pos one_pos hpos₂).ne' hi

/-- Latitude `cubeLat p ∈ [0, 4]` on `∂(unitCube 3)`: `0` at `(0, 0, 1)`, `1` on top rim,
`3` on bottom rim, `4` at `(0, 0, -1)`. -/
def cubeLat (p : Euc 3) : ℝ :=
  if p 2 = 1 then supNorm (horiz3 p)
  else if p 2 = -1 then 4 - supNorm (horiz3 p)
  else 2 - p 2

lemma cubeLat_of_top {p : Euc 3} (hp : p 2 = 1) : cubeLat p = supNorm (horiz3 p) := by
  unfold cubeLat; rw [ite_eq_left hp]

lemma cubeLat_of_bot {p : Euc 3} (hp : p 2 = -1) : cubeLat p = 4 - supNorm (horiz3 p) := by
  unfold cubeLat; rw [ite_eq_right (by linarith), ite_eq_left hp]

lemma cubeLat_of_side {p : Euc 3} (hp : supNorm (horiz3 p) = 1) : cubeLat p = 2 - p 2 := by
  unfold cubeLat
  by_cases h1 : p 2 = 1
  · rw [ite_eq_left h1, hp, h1]; norm_num
  · rw [ite_eq_right h1]
    by_cases h2 : p 2 = -1
    · rw [ite_eq_left h2, hp, h2]; norm_num
    · rw [ite_eq_right h2]

lemma cubeLat_mem_Icc {p : Euc 3} (hp : p ∈ unitCubeBoundary 3) :
    0 ≤ cubeLat p ∧ cubeLat p ≤ 4 := by
  have hsp : max (supNorm (horiz3 p)) |p 2| = 1 := by
    rw [← supNorm_euc3_split]; exact hp
  have hv_le : supNorm (horiz3 p) ≤ 1 := (le_max_left _ _).trans (le_of_eq hsp)
  have hz_le : |p 2| ≤ 1 := (le_max_right _ _).trans (le_of_eq hsp)
  have hzb := abs_le.mp hz_le
  by_cases h1 : p 2 = 1
  · rw [cubeLat_of_top h1]; exact ⟨supNorm_nonneg _, by linarith⟩
  · by_cases h2 : p 2 = -1
    · rw [cubeLat_of_bot h2]; exact ⟨by linarith, by linarith [supNorm_nonneg (horiz3 p)]⟩
    · have hsv : supNorm (horiz3 p) = 1 := by
        rcases max_choice (supNorm (horiz3 p)) |p 2| with hm | hm
        · rw [← hm]; exact hsp
        · exfalso
          have habs : |p 2| = 1 := hm ▸ hsp
          rcases eq_or_eq_neg_of_abs_eq habs with h | h
          · exact h1 h
          · exact h2 h
      rw [cubeLat_of_side hsv]; exact ⟨by linarith, by linarith⟩

lemma continuous_cubeLat : Continuous (fun p : unitCubeBoundary 3 => cubeLat p.1) := by
  let F₁ : Set (unitCubeBoundary 3) := {p | p.1 2 = 1}
  let F₂ : Set (unitCubeBoundary 3) := {p | p.1 2 = -1}
  let F₃ : Set (unitCubeBoundary 3) := {p | supNorm (horiz3 p.1) = 1}
  have hF₁ : IsClosed F₁ :=
    isClosed_eq ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val) continuous_const
  have hF₂ : IsClosed F₂ :=
    isClosed_eq ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val) continuous_const
  have hF₃ : IsClosed F₃ :=
    isClosed_eq (continuous_supNorm.comp (continuous_horiz3.comp continuous_subtype_val)) continuous_const
  have hcov : (Set.univ : Set (unitCubeBoundary 3)) ⊆ (F₁ ∪ F₂) ∪ F₃ := by
    intro p _
    have hsp : max (supNorm (horiz3 p.1)) |p.1 2| = 1 := by rw [← supNorm_euc3_split]; exact p.2
    rcases max_choice (supNorm (horiz3 p.1)) |p.1 2| with hm | hm
    · exact Or.inr (by change supNorm (horiz3 p.1) = 1; rw [← hm]; exact hsp)
    · rcases eq_or_eq_neg_of_abs_eq (hm ▸ hsp) with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
  have hc₁ : ContinuousOn (fun p : unitCubeBoundary 3 => cubeLat p.1) F₁ :=
    (continuous_supNorm.comp (continuous_horiz3.comp continuous_subtype_val)).continuousOn.congr
      fun p hp => cubeLat_of_top hp
  have hc₂ : ContinuousOn (fun p : unitCubeBoundary 3 => cubeLat p.1) F₂ :=
    (continuous_const.sub (continuous_supNorm.comp (continuous_horiz3.comp continuous_subtype_val))).continuousOn.congr
      fun p hp => cubeLat_of_bot hp
  have hc₃ : ContinuousOn (fun p : unitCubeBoundary 3 => cubeLat p.1) F₃ :=
    (continuous_const.sub ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val)).continuousOn.congr
      fun p hp => cubeLat_of_side hp
  exact continuousOn_univ.mp (((hc₁.union_of_isClosed hc₂ hF₁ hF₂).union_of_isClosed hc₃ (hF₁.union hF₂) hF₃).mono hcov)

/-- Spherical height at the collar edge `λ = 3/2`. -/
def capEdgeZ (r : ℝ) : ℝ :=
  1 / Real.sqrt ((3 * r / 2) ^ 2 + 1)

lemma capEdgeZ_pos (r : ℝ) : 0 < capEdgeZ r :=
  div_pos one_pos (Real.sqrt_pos.mpr (by positivity))

lemma capEdgeZ_lt_one {r : ℝ} (hr0 : 0 < r) : capEdgeZ r < 1 := by
  unfold capEdgeZ
  have hgt : 1 < Real.sqrt ((3 * r / 2) ^ 2 + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt ((3 * r / 2) ^ 2 + 1) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  exact (div_lt_one (by linarith)).mpr hgt

/-- Strictly decreasing continuous latitude-to-height bijection `[0, 4] → [-1, 1]` matching
`gnomonicN (r • ·)` on `[0, 3/2]` and linear on `[3/2, 4]`. -/
def latHeight (r l : ℝ) : ℝ :=
  if l ≤ 3 / 2 then 1 / Real.sqrt ((r * l) ^ 2 + 1)
  else capEdgeZ r - ((capEdgeZ r + 1) / (5 / 2)) * (l - 3 / 2)

/-- Exact inverse height-to-latitude bijection `[-1, 1] → [0, 4]`. -/
def heightLat (r z : ℝ) : ℝ :=
  if capEdgeZ r ≤ z then Real.sqrt (1 / z ^ 2 - 1) / r
  else 3 / 2 + (5 / 2) * (capEdgeZ r - z) / (capEdgeZ r + 1)

lemma latHeight_three_halves (r : ℝ) : latHeight r (3 / 2) = capEdgeZ r := by
  unfold latHeight capEdgeZ
  rw [ite_eq_left le_rfl]
  congr 3; ring

lemma latHeight_zero (r : ℝ) : latHeight r 0 = 1 := by
  unfold latHeight; rw [ite_eq_left (by norm_num)]; simp

lemma latHeight_four (r : ℝ) : latHeight r 4 = -1 := by
  unfold latHeight; rw [ite_eq_right (by norm_num)]; ring

lemma continuous_latHeight (r : ℝ) : Continuous (latHeight r) := by
  let S₁ : Set ℝ := {l | l ≤ 3 / 2}
  let S₂ : Set ℝ := {l | 3 / 2 ≤ l}
  have hS₁ : IsClosed S₁ := isClosed_le continuous_id continuous_const
  have hS₂ : IsClosed S₂ := isClosed_le continuous_const continuous_id
  have hc₁ : ContinuousOn (latHeight r) S₁ := by
    have hf : Continuous (fun l : ℝ => 1 / Real.sqrt ((r * l) ^ 2 + 1)) :=
      continuous_const.div (((continuous_const.mul continuous_id).pow 2).add continuous_const).sqrt
        (fun l => (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (r * l) ^ 2 + 1)).ne')
    refine hf.continuousOn.congr fun l hl => ?_
    change l ≤ 3 / 2 at hl; unfold latHeight; rw [ite_eq_left hl]
  have hc₂ : ContinuousOn (latHeight r) S₂ := by
    have hf : Continuous (fun l : ℝ => capEdgeZ r - ((capEdgeZ r + 1) / (5 / 2)) * (l - 3 / 2)) :=
      continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))
    refine hf.continuousOn.congr fun l hl => ?_
    change 3 / 2 ≤ l at hl
    rcases eq_or_lt_of_le hl with rfl | hlt
    · rw [latHeight_three_halves]; ring
    · unfold latHeight; rw [ite_eq_right (not_le.mpr hlt)]
  exact continuousOn_univ.mp ((hc₁.union_of_isClosed hc₂ hS₁ hS₂).mono fun l _ => le_total l (3 / 2))

lemma continuousOn_heightLat {r : ℝ} (hr0 : 0 < r) :
    ContinuousOn (heightLat r) (Icc (-1 : ℝ) 1) := by
  let S₁ : Set ℝ := {z | capEdgeZ r ≤ z}
  let S₂ : Set ℝ := {z | z ≤ capEdgeZ r}
  have hS₁ : IsClosed S₁ := isClosed_le continuous_const continuous_id
  have hS₂ : IsClosed S₂ := isClosed_le continuous_id continuous_const
  have hpos : 0 < capEdgeZ r := capEdgeZ_pos r
  have hc₁ : ContinuousOn (heightLat r) S₁ := by
    have hcont : ContinuousOn (fun z : ℝ => Real.sqrt (1 / z ^ 2 - 1) / r) S₁ := by
      refine ContinuousOn.div ?_ continuousOn_const (fun _ _ => hr0.ne')
      exact (((continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun z hz => pow_ne_zero 2 (lt_of_lt_of_le hpos hz).ne')).sub continuousOn_const).sqrt)
    exact hcont.congr fun z hz => by
      change capEdgeZ r ≤ z at hz; unfold heightLat; rw [ite_eq_left hz]
  have hc₂ : ContinuousOn (heightLat r) S₂ := by
    have hcont : Continuous (fun z : ℝ => 3 / 2 + (5 / 2) * (capEdgeZ r - z) / (capEdgeZ r + 1)) :=
      continuous_const.add ((continuous_const.mul (continuous_const.sub continuous_id)).div_const _)
    refine hcont.continuousOn.congr fun z hz => ?_
    change z ≤ capEdgeZ r at hz
    rcases eq_or_lt_of_le hz with rfl | hlt
    · unfold heightLat; rw [ite_eq_left le_rfl]
      have hsq : 1 / (capEdgeZ r) ^ 2 - 1 = (3 * r / 2) ^ 2 := by
        unfold capEdgeZ
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (3 * r / 2) ^ 2 + 1), one_div_one_div]
        ring
      rw [hsq, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * r / 2)]
      field_simp [hr0.ne']; ring
    · unfold heightLat; rw [ite_eq_right (not_le.mpr hlt)]
  exact (hc₁.union_of_isClosed hc₂ hS₁ hS₂).mono fun z _ => le_total (capEdgeZ r) z

lemma latHeight_mem_Icc {r l : ℝ} (hr0 : 0 < r) (_hl0 : 0 ≤ l) (hl4 : l ≤ 4) :
    -1 ≤ latHeight r l ∧ latHeight r l ≤ 1 := by
  have hce0 : 0 < capEdgeZ r := capEdgeZ_pos r
  have hce1 : capEdgeZ r < 1 := capEdgeZ_lt_one hr0
  unfold latHeight
  by_cases h : l ≤ 3 / 2
  · rw [ite_eq_left h]
    have hsq_ge : 1 ≤ Real.sqrt ((r * l) ^ 2 + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((r * l) ^ 2 + 1) := Real.sqrt_le_sqrt (by nlinarith)
    have hpos : 0 < 1 / Real.sqrt ((r * l) ^ 2 + 1) := div_pos one_pos (by linarith)
    exact ⟨by linarith, (div_le_one (by linarith)).mpr hsq_ge⟩
  · rw [ite_eq_right h]
    have hgt : 3 / 2 < l := not_le.mp h
    constructor
    · have hle : ((capEdgeZ r + 1) / (5 / 2)) * (l - 3 / 2) ≤ capEdgeZ r + 1 := by
        have h1 : l - 3 / 2 ≤ 5 / 2 := by linarith
        have h2 : 0 ≤ (capEdgeZ r + 1) / (5 / 2) := by positivity
        nlinarith
      linarith
    · have hnn : 0 ≤ ((capEdgeZ r + 1) / (5 / 2)) * (l - 3 / 2) :=
        mul_nonneg (by positivity) (by linarith)
      linarith

lemma latHeight_ge_capEdgeZ_iff {r l : ℝ} (hr0 : 0 < r) (hl0 : 0 ≤ l) :
    capEdgeZ r ≤ latHeight r l ↔ l ≤ 3 / 2 := by
  have hce0 : 0 < capEdgeZ r := capEdgeZ_pos r
  constructor
  · intro hge
    by_contra hnot
    have hgt : 3 / 2 < l := not_le.mp hnot
    unfold latHeight at hge; rw [ite_eq_right hnot] at hge
    have hpos : 0 < ((capEdgeZ r + 1) / (5 / 2)) * (l - 3 / 2) :=
      mul_pos (by positivity) (by linarith)
    linarith
  · intro hle
    unfold latHeight capEdgeZ; rw [ite_eq_left hle]
    refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) ?_
    refine Real.sqrt_le_sqrt ?_
    have h1 : r * l ≤ 3 * r / 2 := by nlinarith
    have h2 : 0 ≤ r * l := mul_nonneg hr0.le hl0
    nlinarith

lemma heightLat_latHeight {r l : ℝ} (hr0 : 0 < r) (hl0 : 0 ≤ l) :
    heightLat r (latHeight r l) = l := by
  have hce0 : 0 < capEdgeZ r := capEdgeZ_pos r
  by_cases h : l ≤ 3 / 2
  · have hge : capEdgeZ r ≤ latHeight r l := (latHeight_ge_capEdgeZ_iff hr0 hl0).mpr h
    unfold heightLat; rw [ite_eq_left hge]
    unfold latHeight; rw [ite_eq_left h]
    have hsq : 1 / (1 / Real.sqrt ((r * l) ^ 2 + 1)) ^ 2 - 1 = (r * l) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (r * l) ^ 2 + 1), one_div_one_div]
      ring
    rw [hsq, Real.sqrt_sq (mul_nonneg hr0.le hl0), mul_div_cancel_left₀ l hr0.ne']
  · have hlt : ¬ capEdgeZ r ≤ latHeight r l := mt (latHeight_ge_capEdgeZ_iff hr0 hl0).mp h
    unfold heightLat; rw [ite_eq_right hlt]
    unfold latHeight; rw [ite_eq_right h]
    have hne : capEdgeZ r + 1 ≠ 0 := by linarith
    field_simp [hne]; ring

lemma heightLat_mem_Icc {r z : ℝ} (hr0 : 0 < r) (hz1 : -1 ≤ z) (_hz2 : z ≤ 1) :
    0 ≤ heightLat r z ∧ heightLat r z ≤ 4 := by
  have hce0 : 0 < capEdgeZ r := capEdgeZ_pos r
  unfold heightLat
  by_cases h : capEdgeZ r ≤ z
  · rw [ite_eq_left h]
    constructor
    · positivity
    · have hsq_le : 1 / z ^ 2 - 1 ≤ (3 * r / 2) ^ 2 := by
        have hz_pos : 0 < z := lt_of_lt_of_le hce0 h
        have hz2_ge : (capEdgeZ r) ^ 2 ≤ z ^ 2 := by nlinarith
        have h1 : 1 / z ^ 2 ≤ 1 / (capEdgeZ r) ^ 2 :=
          one_div_le_one_div_of_le (pow_pos hce0 2) hz2_ge
        have h2 : 1 / (capEdgeZ r) ^ 2 = (3 * r / 2) ^ 2 + 1 := by
          unfold capEdgeZ
          rw [div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (3 * r / 2) ^ 2 + 1), one_div_one_div]
        linarith
      have hrt : Real.sqrt (1 / z ^ 2 - 1) ≤ 3 * r / 2 :=
        (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
      have hdiv : Real.sqrt (1 / z ^ 2 - 1) / r ≤ 3 / 2 := by
        rw [div_le_iff₀ hr0]; linarith
      linarith
  · rw [ite_eq_right h]
    have hlt : z < capEdgeZ r := not_le.mp h
    constructor
    · have hnn : 0 ≤ (5 / 2) * (capEdgeZ r - z) / (capEdgeZ r + 1) := by
        exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
      linarith
    · have hle : (5 / 2) * (capEdgeZ r - z) / (capEdgeZ r + 1) ≤ 5 / 2 := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < capEdgeZ r + 1)]
        nlinarith
      linarith

lemma latHeight_heightLat {r z : ℝ} (hr0 : 0 < r) (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    latHeight r (heightLat r z) = z := by
  have hce0 : 0 < capEdgeZ r := capEdgeZ_pos r
  by_cases h : capEdgeZ r ≤ z
  · have hhl : heightLat r z = Real.sqrt (1 / z ^ 2 - 1) / r := by
      unfold heightLat; rw [ite_eq_left h]
    have hz_pos : 0 < z := lt_of_lt_of_le hce0 h
    have hle_32 : heightLat r z ≤ 3 / 2 := by
      rw [hhl, div_le_iff₀ hr0]
      have h1 : 1 / z ^ 2 - 1 ≤ (3 * r / 2) ^ 2 := by
        have hinv : 1 / z ^ 2 ≤ 1 / (capEdgeZ r) ^ 2 :=
          one_div_le_one_div_of_le (pow_pos hce0 2) (by nlinarith)
        have h2 : 1 / (capEdgeZ r) ^ 2 = (3 * r / 2) ^ 2 + 1 := by
          unfold capEdgeZ
          rw [div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (3 * r / 2) ^ 2 + 1), one_div_one_div]
        linarith
      have hrt := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
      linarith
    unfold latHeight; rw [ite_eq_left hle_32, hhl, mul_div_cancel₀ _ hr0.ne']
    have hnn : 0 ≤ 1 / z ^ 2 - 1 := by
      have : z ^ 2 ≤ 1 := by nlinarith
      have : 1 ≤ 1 / z ^ 2 := (one_le_div (pow_pos hz_pos 2)).mpr this
      linarith
    rw [Real.sq_sqrt hnn, sub_add_cancel, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_sq hz_pos.le, one_div_one_div]
  · have hlt : z < capEdgeZ r := not_le.mp h
    have hhl : heightLat r z = 3 / 2 + (5 / 2) * (capEdgeZ r - z) / (capEdgeZ r + 1) := by
      unfold heightLat; rw [ite_eq_right h]
    have hgt_32 : ¬ heightLat r z ≤ 3 / 2 := by
      rw [hhl]; push Not
      have hpos : 0 < (5 / 2) * (capEdgeZ r - z) / (capEdgeZ r + 1) :=
        div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
      linarith
    unfold latHeight; rw [ite_eq_right hgt_32, hhl]
    have hne : capEdgeZ r + 1 ≠ 0 := by linarith
    field_simp [hne]; ring

lemma heightLat_eq_zero_iff {r z : ℝ} (hr0 : 0 < r) (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    heightLat r z = 0 ↔ z = 1 := by
  constructor
  · intro h0
    have := latHeight_heightLat hr0 hz1 hz2
    rw [h0, latHeight_zero] at this
    exact this.symm
  · rintro rfl
    have h := heightLat_latHeight hr0 (le_refl (0 : ℝ))
    rwa [latHeight_zero] at h

lemma heightLat_eq_four_iff {r z : ℝ} (hr0 : 0 < r) (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    heightLat r z = 4 ↔ z = -1 := by
  constructor
  · intro h4
    have := latHeight_heightLat hr0 hz1 hz2
    rw [h4, latHeight_four] at this
    exact this.symm
  · rintro rfl
    have h := heightLat_latHeight hr0 (by norm_num : (0 : ℝ) ≤ 4)
    rwa [latHeight_four] at h

/-- Forward boundary map `unitCubeBoundary 3 → unitSphere 3` matching `gnomonicN (r • cubeToDiskFun ·)`
on both the top face `{w = 1}` and upper side wall `{supNorm y = 1, w ∈ [1/2, 1]}`. -/
def cube3BdryToSphereCapFun (r : ℝ) (p : Euc 3) : Euc 3 :=
  let z := latHeight r (cubeLat p)
  let v := horiz3 p
  if v = 0 then mkEuc3 0 z
  else mkEuc3 ((Real.sqrt (1 - z ^ 2) / ‖v‖) • v) z

/-- Exact inverse boundary map `unitSphere 3 → unitCubeBoundary 3`. -/
def sphereToCube3BdryCapFun (r : ℝ) (q : Euc 3) : Euc 3 :=
  let l := heightLat r (q 2)
  let u := horiz3 q
  if u = 0 then mkEuc3 0 (if q 2 ≥ 0 then 1 else -1)
  else if l ≤ 1 then mkEuc3 ((l / supNorm u) • u) 1
  else if l ≤ 3 then mkEuc3 ((1 / supNorm u) • u) (2 - l)
  else mkEuc3 (((4 - l) / supNorm u) • u) (-1)

lemma cube3BdryToSphereCapFun_mem {r : ℝ} (hr0 : 0 < r) {p : Euc 3} (hp : p ∈ unitCubeBoundary 3) :
    cube3BdryToSphereCapFun r p ∈ unitSphere 3 := by
  rw [unitSphere, mem_sphere_zero_iff_norm]
  have hl := cubeLat_mem_Icc hp
  have hz := latHeight_mem_Icc hr0 hl.1 hl.2
  have h1z : 0 ≤ 1 - (latHeight r (cubeLat p)) ^ 2 := by nlinarith
  have hsq : ‖cube3BdryToSphereCapFun r p‖ ^ 2 = 1 := by
    unfold cube3BdryToSphereCapFun
    by_cases hv : horiz3 p = 0
    · rw [ite_eq_left hv, norm_sq_mkEuc3, norm_zero, zero_pow two_ne_zero, zero_add]
      have hsp : max (supNorm (horiz3 p)) |p 2| = 1 := by rw [← supNorm_euc3_split]; exact hp
      rw [hv, supNorm_zero] at hsp
      have habs : |p 2| = 1 := by simpa [abs_nonneg] using hsp
      rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
      · rw [cubeLat_of_top h1, hv, supNorm_zero, latHeight_zero]; norm_num
      · rw [cubeLat_of_bot h1, hv, supNorm_zero, sub_zero, latHeight_four]; norm_num
    · rw [ite_eq_right hv, norm_sq_mkEuc3, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv), Real.sq_sqrt h1z]
      ring
  nlinarith [norm_nonneg (cube3BdryToSphereCapFun r p)]

lemma sphereToCube3BdryCapFun_mem {r : ℝ} (hr0 : 0 < r) {q : Euc 3} (hq : q ∈ unitSphere 3) :
    sphereToCube3BdryCapFun r q ∈ unitCubeBoundary 3 := by
  have hqn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
  have hqsq : ‖horiz3 q‖ ^ 2 + (q 2) ^ 2 = 1 := by
    rw [← norm_sq_euc3_split, hqn]; norm_num
  have hz1 : -1 ≤ q 2 := by nlinarith [sq_nonneg ‖horiz3 q‖]
  have hz2 : q 2 ≤ 1 := by nlinarith [sq_nonneg ‖horiz3 q‖]
  have hl := heightLat_mem_Icc hr0 hz1 hz2
  change supNorm (sphereToCube3BdryCapFun r q) = 1
  unfold sphereToCube3BdryCapFun
  by_cases hu : horiz3 q = 0
  · rw [ite_eq_left hu, supNorm_mkEuc3, supNorm_zero]
    split_ifs <;> norm_num
  · have hsu_pos : 0 < supNorm (horiz3 q) := supNorm_pos_of_ne_zero hu
    rw [ite_eq_right hu]
    by_cases h1 : heightLat r (q 2) ≤ 1
    · rw [ite_eq_left h1, supNorm_mkEuc3, supNorm_smul,
        abs_of_nonneg (div_nonneg hl.1 hsu_pos.le), div_mul_cancel₀ _ hsu_pos.ne', abs_one]
      exact max_eq_right h1
    · rw [ite_eq_right h1]
      by_cases h3 : heightLat r (q 2) ≤ 3
      · rw [ite_eq_left h3, supNorm_mkEuc3, supNorm_smul,
          abs_of_nonneg (div_nonneg zero_le_one hsu_pos.le), div_mul_cancel₀ _ hsu_pos.ne']
        have habs : |2 - heightLat r (q 2)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact max_eq_left habs
      · rw [ite_eq_right h3, supNorm_mkEuc3, supNorm_smul,
          abs_of_nonneg (div_nonneg (by linarith [hl.2]) hsu_pos.le),
          div_mul_cancel₀ _ hsu_pos.ne', abs_neg, abs_one]
        exact max_eq_right (by linarith [not_le.mp h3])

lemma sphereToCube3BdryCapFun_left_inv {r : ℝ} (hr0 : 0 < r) {p : Euc 3}
    (hp : p ∈ unitCubeBoundary 3) :
    sphereToCube3BdryCapFun r (cube3BdryToSphereCapFun r p) = p := by
  have hl := cubeLat_mem_Icc hp
  have hz := latHeight_mem_Icc hr0 hl.1 hl.2
  have hhl : heightLat r (latHeight r (cubeLat p)) = cubeLat p := heightLat_latHeight hr0 hl.1
  by_cases hv : horiz3 p = 0
  · have hsp : max (supNorm (horiz3 p)) |p 2| = 1 := by rw [← supNorm_euc3_split]; exact hp
    rw [hv, supNorm_zero] at hsp
    have habs : |p 2| = 1 := by simpa [abs_nonneg] using hsp
    have hq : cube3BdryToSphereCapFun r p = mkEuc3 0 (latHeight r (cubeLat p)) := by
      unfold cube3BdryToSphereCapFun; rw [ite_eq_left hv]
    rw [hq]; unfold sphereToCube3BdryCapFun
    rw [horiz3_mkEuc3, ite_eq_left rfl, mkEuc3_apply_2]
    rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
    · rw [cubeLat_of_top h1, hv, supNorm_zero, latHeight_zero, ite_eq_left (by norm_num)]
      rw [← mkEuc3_horiz3 p, hv, h1]
    · rw [cubeLat_of_bot h1, hv, supNorm_zero, sub_zero, latHeight_four, ite_eq_right (by norm_num)]
      rw [← mkEuc3_horiz3 p, hv, h1]
  · have hsv_pos : 0 < supNorm (horiz3 p) := supNorm_pos_of_ne_zero hv
    have hsp_p : max (supNorm (horiz3 p)) |p 2| = 1 := (supNorm_euc3_split p).symm.trans hp
    have hzb_p : -1 ≤ p 2 ∧ p 2 ≤ 1 := abs_le.mp ((le_max_right _ _).trans (le_of_eq hsp_p))
    have hsv_le : supNorm (horiz3 p) ≤ 1 := (le_max_left _ _).trans (le_of_eq hsp_p)
    have hl_pos : 0 < cubeLat p := by
      by_cases h1 : p 2 = 1
      · rw [cubeLat_of_top h1]; exact hsv_pos
      · by_cases h2 : p 2 = -1
        · rw [cubeLat_of_bot h2]; linarith
        · have hsv1 : supNorm (horiz3 p) = 1 := by
            rcases max_choice (supNorm (horiz3 p)) |p 2| with hm | hm
            · exact hm ▸ hsp_p
            · exfalso; rcases eq_or_eq_neg_of_abs_eq (hm ▸ hsp_p) with h | h <;> tauto
          rw [cubeLat_of_side hsv1]; linarith
    have hl_lt4 : cubeLat p < 4 := by
      by_cases h1 : p 2 = 1
      · rw [cubeLat_of_top h1]; linarith
      · by_cases h2 : p 2 = -1
        · rw [cubeLat_of_bot h2]; linarith
        · have hsv1 : supNorm (horiz3 p) = 1 := by
            rcases max_choice (supNorm (horiz3 p)) |p 2| with hm | hm
            · exact hm ▸ hsp_p
            · exfalso; rcases eq_or_eq_neg_of_abs_eq (hm ▸ hsp_p) with h | h <;> tauto
          rw [cubeLat_of_side hsv1]; linarith
    have h1z_pos : 0 < 1 - (latHeight r (cubeLat p)) ^ 2 := by
      have hz_ne1 : latHeight r (cubeLat p) ≠ 1 := fun h1 => by
        have h0 := (heightLat_eq_zero_iff hr0 hz.1 hz.2).mpr h1
        rw [hhl] at h0; linarith
      have hz_nem1 : latHeight r (cubeLat p) ≠ -1 := fun hm1 => by
        have h4 := (heightLat_eq_four_iff hr0 hz.1 hz.2).mpr hm1
        rw [hhl] at h4; linarith
      have hlt1 : latHeight r (cubeLat p) < 1 := lt_of_le_of_ne hz.2 hz_ne1
      have hgt1 : -1 < latHeight r (cubeLat p) := lt_of_le_of_ne hz.1 (Ne.symm hz_nem1)
      nlinarith
    set c : ℝ := Real.sqrt (1 - (latHeight r (cubeLat p)) ^ 2) / ‖horiz3 p‖
    have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr h1z_pos) (norm_pos_iff.mpr hv)
    have hq : cube3BdryToSphereCapFun r p = mkEuc3 (c • horiz3 p) (latHeight r (cubeLat p)) := by
      unfold cube3BdryToSphereCapFun; rw [ite_eq_right hv]
    have hcu_ne : c • horiz3 p ≠ 0 := smul_ne_zero hc_pos.ne' hv
    have hscu : supNorm (c • horiz3 p) = c * supNorm (horiz3 p) := by
      rw [supNorm_smul, abs_of_pos hc_pos]
    rw [hq]; unfold sphereToCube3BdryCapFun
    rw [horiz3_mkEuc3, mkEuc3_apply_2, hhl, ite_eq_right hcu_ne]
    by_cases h1 : cubeLat p ≤ 1
    · rw [ite_eq_left h1]
      have hp2 : p 2 = 1 := by
        by_contra hne
        by_cases hm1 : p 2 = -1
        · rw [cubeLat_of_bot hm1] at h1; linarith
        · have hsv1 : supNorm (horiz3 p) = 1 := by
            rcases max_choice (supNorm (horiz3 p)) |p 2| with hm | hm
            · exact hm ▸ hsp_p
            · exfalso; rcases eq_or_eq_neg_of_abs_eq (hm ▸ hsp_p) with h | h <;> tauto
          rw [cubeLat_of_side hsv1] at h1
          exact hne (by linarith)
      rw [cubeLat_of_top hp2, hscu, smul_smul]
      have hcoef : supNorm (horiz3 p) / (c * supNorm (horiz3 p)) * c = 1 := by
        field_simp [hc_pos.ne', hsv_pos.ne']
      rw [hcoef, one_smul, ← hp2, mkEuc3_horiz3]
    · rw [ite_eq_right h1]
      by_cases h3 : cubeLat p ≤ 3
      · rw [ite_eq_left h3]
        have hsv1 : supNorm (horiz3 p) = 1 := by
          rcases max_choice (supNorm (horiz3 p)) |p 2| with hm | hm
          · exact hm ▸ hsp_p
          · rcases eq_or_eq_neg_of_abs_eq (hm ▸ hsp_p) with ht | hb
            · exfalso; rw [cubeLat_of_top ht] at h1; exact h1 hsv_le
            · rw [cubeLat_of_bot hb] at h3; linarith
        rw [cubeLat_of_side hsv1, hscu, hsv1, mul_one, smul_smul, one_div, inv_mul_cancel₀ hc_pos.ne',
          one_smul, show 2 - (2 - p 2) = p 2 by ring, mkEuc3_horiz3]
      · rw [ite_eq_right h3]
        have hp2 : p 2 = -1 := by
          by_contra hne
          by_cases ht : p 2 = 1
          · rw [cubeLat_of_top ht] at h3; linarith
          · have hsv1 : supNorm (horiz3 p) = 1 := by
              rcases max_choice (supNorm (horiz3 p)) |p 2| with hm | hm
              · exact hm ▸ hsp_p
              · exfalso; rcases eq_or_eq_neg_of_abs_eq (hm ▸ hsp_p) with h | h <;> tauto
            rw [cubeLat_of_side hsv1] at h3; linarith
        rw [cubeLat_of_bot hp2, hscu, smul_smul]
        have hcoef : (4 - (4 - supNorm (horiz3 p))) / (c * supNorm (horiz3 p)) * c = 1 := by
          field_simp [hc_pos.ne', hsv_pos.ne']; ring
        rw [hcoef, one_smul, ← hp2, mkEuc3_horiz3]

lemma cube3BdryToSphereCapFun_right_inv {r : ℝ} (hr0 : 0 < r) {q : Euc 3}
    (hq : q ∈ unitSphere 3) :
    cube3BdryToSphereCapFun r (sphereToCube3BdryCapFun r q) = q := by
  have hqn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
  have hqsq : ‖horiz3 q‖ ^ 2 + (q 2) ^ 2 = 1 := by rw [← norm_sq_euc3_split, hqn]; norm_num
  have hz1 : -1 ≤ q 2 := by nlinarith [sq_nonneg ‖horiz3 q‖]
  have hz2 : q 2 ≤ 1 := by nlinarith [sq_nonneg ‖horiz3 q‖]
  have hl := heightLat_mem_Icc hr0 hz1 hz2
  have hlh : latHeight r (heightLat r (q 2)) = q 2 := latHeight_heightLat hr0 hz1 hz2
  by_cases hu : horiz3 q = 0
  · have hq2_sq : (q 2) ^ 2 = 1 := by rw [hu, norm_zero, zero_pow two_ne_zero, zero_add] at hqsq; exact hqsq
    have hq2_cases : q 2 = 1 ∨ q 2 = -1 := sq_eq_one_iff.mp hq2_sq
    unfold sphereToCube3BdryCapFun; rw [ite_eq_left hu]
    rcases hq2_cases with h1 | hm1
    · rw [ite_eq_left (by linarith : q 2 ≥ 0)]
      unfold cube3BdryToSphereCapFun
      rw [horiz3_mkEuc3, ite_eq_left rfl, cubeLat_of_top (mkEuc3_apply_2 0 1), horiz3_mkEuc3,
        supNorm_zero, latHeight_zero, ← h1, ← hu, mkEuc3_horiz3]
    · rw [ite_eq_right (by linarith : ¬ q 2 ≥ 0)]
      unfold cube3BdryToSphereCapFun
      rw [horiz3_mkEuc3, ite_eq_left rfl, cubeLat_of_bot (mkEuc3_apply_2 0 (-1)), horiz3_mkEuc3,
        supNorm_zero, sub_zero, latHeight_four, ← hm1, ← hu, mkEuc3_horiz3]
  · have hsu_pos : 0 < supNorm (horiz3 q) := supNorm_pos_of_ne_zero hu
    have hnu_pos : 0 < ‖horiz3 q‖ := norm_pos_iff.mpr hu
    have h1z : Real.sqrt (1 - (q 2) ^ 2) = ‖horiz3 q‖ := by
      have h1 : 1 - (q 2) ^ 2 = ‖horiz3 q‖ ^ 2 := by linarith
      rw [h1, Real.sqrt_sq (norm_nonneg _)]
    have hl_pos : 0 < heightLat r (q 2) := by
      refine lt_of_le_of_ne hl.1 (Ne.symm ?_)
      intro h0
      have hq1 : q 2 = 1 := (heightLat_eq_zero_iff hr0 hz1 hz2).mp h0
      rw [hq1] at hqsq
      have : ‖horiz3 q‖ = 0 := by nlinarith [norm_nonneg (horiz3 q)]
      exact hu (norm_eq_zero.mp this)
    have hl_lt4 : heightLat r (q 2) < 4 := by
      refine lt_of_le_of_ne hl.2 ?_
      intro h4
      have hqm1 : q 2 = -1 := (heightLat_eq_four_iff hr0 hz1 hz2).mp h4
      rw [hqm1] at hqsq
      have : ‖horiz3 q‖ = 0 := by nlinarith [norm_nonneg (horiz3 q)]
      exact hu (norm_eq_zero.mp this)
    have hstep : ∀ (a : ℝ) (ha : 0 < a) (z_cube : ℝ)
        (hlat : cubeLat (mkEuc3 (a • horiz3 q) z_cube) = heightLat r (q 2)),
        cube3BdryToSphereCapFun r (mkEuc3 (a • horiz3 q) z_cube) = q := by
      intro a ha z_cube hlat
      unfold cube3BdryToSphereCapFun
      rw [horiz3_mkEuc3, hlat, hlh, ite_eq_right (smul_ne_zero ha.ne' hu), h1z,
        norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul]
      have hcoef : ‖horiz3 q‖ / (a * ‖horiz3 q‖) * a = 1 := by field_simp [ha.ne', hnu_pos.ne']
      rw [hcoef, one_smul, mkEuc3_horiz3]
    unfold sphereToCube3BdryCapFun; rw [ite_eq_right hu]
    by_cases h1 : heightLat r (q 2) ≤ 1
    · rw [ite_eq_left h1]
      exact hstep (heightLat r (q 2) / supNorm (horiz3 q)) (div_pos hl_pos hsu_pos) 1 (by
        rw [cubeLat_of_top (mkEuc3_apply_2 _ 1), horiz3_mkEuc3, supNorm_smul,
          abs_of_pos (div_pos hl_pos hsu_pos), div_mul_cancel₀ _ hsu_pos.ne'])
    · rw [ite_eq_right h1]
      by_cases h3 : heightLat r (q 2) ≤ 3
      · rw [ite_eq_left h3]
        exact hstep (1 / supNorm (horiz3 q)) (div_pos one_pos hsu_pos) (2 - heightLat r (q 2)) (by
          rw [cubeLat_of_side (by
            rw [horiz3_mkEuc3, supNorm_smul, abs_of_pos (div_pos one_pos hsu_pos),
              div_mul_cancel₀ _ hsu_pos.ne']), mkEuc3_apply_2]
          ring)
      · rw [ite_eq_right h3]
        exact hstep ((4 - heightLat r (q 2)) / supNorm (horiz3 q))
          (div_pos (by linarith) hsu_pos) (-1) (by
          rw [cubeLat_of_bot (mkEuc3_apply_2 _ (-1)), horiz3_mkEuc3, supNorm_smul,
            abs_of_pos (div_pos (by linarith) hsu_pos), div_mul_cancel₀ _ hsu_pos.ne']
          ring)

lemma continuous_cube3BdryToSphereCapFun {r : ℝ} (_hr0 : 0 < r) :
    Continuous (fun p : unitCubeBoundary 3 => cube3BdryToSphereCapFun r p.1) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  by_cases hv : horiz3 p₀.1 = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont_z : Continuous (fun p : unitCubeBoundary 3 => latHeight r (cubeLat p.1)) :=
      (continuous_latHeight r).comp continuous_cubeLat
    have hsp : max (supNorm (horiz3 p₀.1)) |p₀.1 2| = 1 := by rw [← supNorm_euc3_split]; exact p₀.2
    rw [hv, supNorm_zero] at hsp
    have hz0_abs : |latHeight r (cubeLat p₀.1)| = 1 := by
      rcases eq_or_eq_neg_of_abs_eq (by simpa [abs_nonneg] using hsp : |p₀.1 2| = 1) with h1 | h1
      · rw [cubeLat_of_top h1, hv, supNorm_zero, latHeight_zero]; norm_num
      · rw [cubeLat_of_bot h1, hv, supNorm_zero, sub_zero, latHeight_four]; norm_num
    have hcont_r : Continuous (fun p : unitCubeBoundary 3 =>
        Real.sqrt (1 - (latHeight r (cubeLat p.1)) ^ 2)) :=
      (continuous_const.sub (hcont_z.pow 2)).sqrt
    have hr0_val : Real.sqrt (1 - (latHeight r (cubeLat p₀.1)) ^ 2) = 0 := by
      rw [← sq_abs, hz0_abs]; norm_num
    have hcont_sum : Continuous (fun p : unitCubeBoundary 3 =>
        Real.sqrt (1 - (latHeight r (cubeLat p.1)) ^ 2) +
          |latHeight r (cubeLat p.1) - latHeight r (cubeLat p₀.1)|) :=
      hcont_r.add (continuous_abs.comp (hcont_z.sub continuous_const))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_sum.continuousAt ε hε
    refine ⟨δ, hδ_pos, fun p hp => ?_⟩
    have hsum : Real.sqrt (1 - (latHeight r (cubeLat p.1)) ^ 2) +
        |latHeight r (cubeLat p.1) - latHeight r (cubeLat p₀.1)| < ε := by
      have h1 := hδ hp
      rw [hr0_val, sub_self, abs_zero, add_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))] at h1
      exact h1
    have hp₀_val : cube3BdryToSphereCapFun r p₀.1 = mkEuc3 0 (latHeight r (cubeLat p₀.1)) := by
      unfold cube3BdryToSphereCapFun; rw [ite_eq_left hv]
    rw [dist_eq_norm, hp₀_val]
    have hdiff_le : ∀ (v : Euc 2) (z : ℝ),
        ‖mkEuc3 v z - mkEuc3 0 (latHeight r (cubeLat p₀.1))‖ ≤ ‖v‖ + |z - latHeight r (cubeLat p₀.1)| := by
      intro v z
      have hsub : mkEuc3 v z - mkEuc3 0 (latHeight r (cubeLat p₀.1)) =
          mkEuc3 v (z - latHeight r (cubeLat p₀.1)) := by
        ext i; fin_cases i <;> simp [mkEuc3]
      rw [hsub]
      have hsq : ‖mkEuc3 v (z - latHeight r (cubeLat p₀.1))‖ ^ 2 ≤
          (‖v‖ + |z - latHeight r (cubeLat p₀.1)|) ^ 2 := by
        rw [norm_sq_mkEuc3, add_sq, sq_abs]
        nlinarith [norm_nonneg v, abs_nonneg (z - latHeight r (cubeLat p₀.1))]
      nlinarith [norm_nonneg (mkEuc3 v (z - latHeight r (cubeLat p₀.1))),
        norm_nonneg v, abs_nonneg (z - latHeight r (cubeLat p₀.1))]
    unfold cube3BdryToSphereCapFun
    by_cases hvp : horiz3 p.1 = 0
    · rw [ite_eq_left hvp]
      have h1 := hdiff_le 0 (latHeight r (cubeLat p.1))
      rw [norm_zero, zero_add] at h1
      linarith [Real.sqrt_nonneg (1 - (latHeight r (cubeLat p.1)) ^ 2)]
    · rw [ite_eq_right hvp]
      have h1 := hdiff_le ((Real.sqrt (1 - (latHeight r (cubeLat p.1)) ^ 2) / ‖horiz3 p.1‖) • horiz3 p.1)
        (latHeight r (cubeLat p.1))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hvp)] at h1
      linarith
  · have hopen : IsOpen ({p : unitCubeBoundary 3 | horiz3 p.1 ≠ 0}) :=
      isOpen_ne.preimage (continuous_horiz3.comp continuous_subtype_val)
    have hcont : ContinuousOn (fun p : unitCubeBoundary 3 =>
        mkEuc3 ((Real.sqrt (1 - (latHeight r (cubeLat p.1)) ^ 2) / ‖horiz3 p.1‖) • horiz3 p.1)
          (latHeight r (cubeLat p.1))) {p : unitCubeBoundary 3 | horiz3 p.1 ≠ 0} := by
      have hz : Continuous (fun p : unitCubeBoundary 3 => latHeight r (cubeLat p.1)) :=
        (continuous_latHeight r).comp continuous_cubeLat
      have hhor : Continuous (fun p : unitCubeBoundary 3 => horiz3 p.1) :=
        continuous_horiz3.comp continuous_subtype_val
      have hcoef : ContinuousOn (fun p : unitCubeBoundary 3 =>
          Real.sqrt (1 - (latHeight r (cubeLat p.1)) ^ 2) / ‖horiz3 p.1‖)
          {p : unitCubeBoundary 3 | horiz3 p.1 ≠ 0} :=
        ((continuous_const.sub (hz.pow 2)).sqrt.continuousOn).div
          (continuous_norm.comp hhor).continuousOn (fun p hp => norm_ne_zero_iff.mpr hp)
      exact continuous_mkEuc3.comp_continuousOn ((hcoef.smul hhor.continuousOn).prodMk hz.continuousOn)
    have hev : (fun p : unitCubeBoundary 3 => cube3BdryToSphereCapFun r p.1) =ᶠ[𝓝 p₀]
        (fun p : unitCubeBoundary 3 =>
          mkEuc3 ((Real.sqrt (1 - (latHeight r (cubeLat p.1)) ^ 2) / ‖horiz3 p.1‖) • horiz3 p.1)
            (latHeight r (cubeLat p.1))) :=
      Filter.eventually_of_mem (hopen.mem_nhds hv) fun p hp => by
        dsimp only; unfold cube3BdryToSphereCapFun; dsimp only; rw [ite_eq_right hp]
    exact (hcont.continuousAt (hopen.mem_nhds hv)).congr hev.symm

/-- **Exact Constant-Latitude Boundary Homeomorphism (`cube3BdryToSphereCap r`)**:
Maps `unitCubeBoundary 3 ≃ₜ unitSphere 3` sending the top face `{w = 1}` AND upper side-wall
collar `{supNorm y = 1, w ∈ [1/2, 1]}` identically onto `gnomonicN (r • cubeToDiskFun ·)`! -/
def cube3BdryToSphereCap {r : ℝ} (hr0 : 0 < r) : unitCubeBoundary 3 ≃ₜ unitSphere 3 := by
  have _ : CompactSpace (unitCubeBoundary 3) := by
    refine isCompact_iff_compactSpace.mp (IsCompact.of_isClosed_subset (isCompact_unitCube 3) ?_ ?_)
    · exact isClosed_eq continuous_supNorm continuous_const
    · intro x hx; exact le_of_eq hx
  have hfwd_cont : Continuous (fun p : unitCubeBoundary 3 =>
      (⟨cube3BdryToSphereCapFun r p.1, cube3BdryToSphereCapFun_mem hr0 p.2⟩ : unitSphere 3)) :=
    continuous_induced_rng.mpr (continuous_cube3BdryToSphereCapFun hr0)
  let e : unitCubeBoundary 3 ≃ unitSphere 3 :=
    { toFun := fun p => ⟨cube3BdryToSphereCapFun r p.1, cube3BdryToSphereCapFun_mem hr0 p.2⟩
      invFun := fun q => ⟨sphereToCube3BdryCapFun r q.1, sphereToCube3BdryCapFun_mem hr0 q.2⟩
      left_inv := fun p => Subtype.ext (sphereToCube3BdryCapFun_left_inv hr0 p.2)
      right_inv := fun q => Subtype.ext (cube3BdryToSphereCapFun_right_inv hr0 q.2) }
  exact Continuous.homeoOfEquivCompactToT2 (f := e) hfwd_cont

/-- Exact value of `cube3BdryToSphereCap r` on the top face `{w = 1, supNorm y ≤ 1}`:
equals **`gnomonicN (r • cubeToDiskFun y)`** identically! -/
lemma cube3BdryToSphereCap_top {r : ℝ} (hr0 : 0 < r) (y : Euc 2) (hy : supNorm y ≤ 1) :
    cube3BdryToSphereCap hr0 ⟨mkEuc3 y 1, by
      change supNorm (mkEuc3 y 1) = 1
      rw [supNorm_mkEuc3, abs_one]; exact max_eq_right hy⟩ =
    gnomonicN (r • cubeToDiskFun y) := by
  apply Subtype.ext
  change cube3BdryToSphereCapFun r (mkEuc3 y 1) = (gnomonicN (r • cubeToDiskFun y)).1
  have hlat : cubeLat (mkEuc3 y 1) = supNorm y := by
    rw [cubeLat_of_top (mkEuc3_apply_2 y 1), horiz3_mkEuc3]
  have hz : latHeight r (cubeLat (mkEuc3 y 1)) = 1 / Real.sqrt ((r * supNorm y) ^ 2 + 1) := by
    rw [hlat]; unfold latHeight; rw [ite_eq_left (by linarith)]
  have hnorm_rc : ‖r • cubeToDiskFun y‖ = r * supNorm y := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, norm_cubeToDiskFun]
  unfold cube3BdryToSphereCapFun
  rw [horiz3_mkEuc3, hz]
  by_cases hy0 : y = 0
  · subst hy0
    rw [ite_eq_left rfl, supNorm_zero]
    simp [gnomonicN, cubeToDiskFun, mkEuc3]
  · rw [ite_eq_right hy0]
    have hrt : Real.sqrt (1 - (1 / Real.sqrt ((r * supNorm y) ^ 2 + 1)) ^ 2) =
        (r * supNorm y) / Real.sqrt ((r * supNorm y) ^ 2 + 1) := by
      have hpos : 0 < (r * supNorm y) ^ 2 + 1 := by positivity
      have hsq : 1 - (1 / Real.sqrt ((r * supNorm y) ^ 2 + 1)) ^ 2 =
          ((r * supNorm y) / Real.sqrt ((r * supNorm y) ^ 2 + 1)) ^ 2 := by
        rw [div_pow, div_pow, one_pow, Real.sq_sqrt hpos.le]
        field_simp [hpos.ne']; ring
      rw [hsq, Real.sqrt_sq (div_nonneg (mul_nonneg hr0.le (supNorm_nonneg y)) (Real.sqrt_nonneg _))]
    rw [hrt]
    ext i; fin_cases i
    · change (r * supNorm y / Real.sqrt ((r * supNorm y) ^ 2 + 1) / ‖y‖) * y 0 =
        (1 / Real.sqrt (‖r • cubeToDiskFun y‖ ^ 2 + 1)) * (r * (cubeToDiskFun y) 0)
      rw [hnorm_rc]; unfold cubeToDiskFun; rw [ite_eq_right hy0]
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    · change (r * supNorm y / Real.sqrt ((r * supNorm y) ^ 2 + 1) / ‖y‖) * y 1 =
        (1 / Real.sqrt (‖r • cubeToDiskFun y‖ ^ 2 + 1)) * (r * (cubeToDiskFun y) 1)
      rw [hnorm_rc]; unfold cubeToDiskFun; rw [ite_eq_right hy0]
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    · change 1 / Real.sqrt ((r * supNorm y) ^ 2 + 1) =
        (1 / Real.sqrt (‖r • cubeToDiskFun y‖ ^ 2 + 1)) * 1
      rw [hnorm_rc, mul_one]

/-- Exact value of `cube3BdryToSphereCap r` on the upper side-wall collar `{supNorm y = 1, w = 2 - b}`
for `b ∈ [1, 3/2]`: equals **`gnomonicN (r • cubeToDiskFun (b • y))`** identically! -/
lemma cube3BdryToSphereCap_sideCollar {r : ℝ} (hr0 : 0 < r) (y : Euc 2) (hy : supNorm y = 1)
    {b : ℝ} (hb1 : 1 ≤ b) (hb32 : b ≤ 3 / 2) :
    cube3BdryToSphereCap hr0 ⟨mkEuc3 y (2 - b), by
      change supNorm (mkEuc3 y (2 - b)) = 1
      rw [supNorm_mkEuc3, hy]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)⟩ =
    gnomonicN (r • cubeToDiskFun (b • y)) := by
  apply Subtype.ext
  change cube3BdryToSphereCapFun r (mkEuc3 y (2 - b)) = (gnomonicN (r • cubeToDiskFun (b • y))).1
  have hy_ne : y ≠ 0 := fun h => by rw [h, supNorm_zero] at hy; norm_num at hy
  have hb_pos : 0 < b := by linarith
  have hby_ne : b • y ≠ 0 := smul_ne_zero hb_pos.ne' hy_ne
  have hsby : supNorm (b • y) = b := by rw [supNorm_smul, abs_of_pos hb_pos, hy, mul_one]
  have hlat : cubeLat (mkEuc3 y (2 - b)) = b := by
    rw [cubeLat_of_side (by rw [horiz3_mkEuc3]; exact hy), mkEuc3_apply_2]; ring
  have hz : latHeight r (cubeLat (mkEuc3 y (2 - b))) = 1 / Real.sqrt ((r * b) ^ 2 + 1) := by
    rw [hlat]; unfold latHeight; rw [ite_eq_left hb32]
  have hnorm_rc : ‖r • cubeToDiskFun (b • y)‖ = r * b := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, norm_cubeToDiskFun, hsby]
  unfold cube3BdryToSphereCapFun
  rw [horiz3_mkEuc3, hz, ite_eq_right hy_ne]
  have hrt : Real.sqrt (1 - (1 / Real.sqrt ((r * b) ^ 2 + 1)) ^ 2) =
      (r * b) / Real.sqrt ((r * b) ^ 2 + 1) := by
    have hpos : 0 < (r * b) ^ 2 + 1 := by positivity
    have hsq : 1 - (1 / Real.sqrt ((r * b) ^ 2 + 1)) ^ 2 =
        ((r * b) / Real.sqrt ((r * b) ^ 2 + 1)) ^ 2 := by
      rw [div_pow, div_pow, one_pow, Real.sq_sqrt hpos.le]
      field_simp [hpos.ne']; ring
    rw [hsq, Real.sqrt_sq (div_nonneg (by positivity) (Real.sqrt_nonneg _))]
  rw [hrt]
  have hcd : cubeToDiskFun (b • y) = (b / ‖y‖) • y := by
    unfold cubeToDiskFun
    rw [ite_eq_right hby_ne, hsby, norm_smul, Real.norm_eq_abs, abs_of_pos hb_pos, smul_smul]
    congr 1; field_simp [hb_pos.ne', (norm_pos_iff.mpr hy_ne).ne']
  ext i; fin_cases i
  · change (r * b / Real.sqrt ((r * b) ^ 2 + 1) / ‖y‖) * y 0 =
      (1 / Real.sqrt (‖r • cubeToDiskFun (b • y)‖ ^ 2 + 1)) * (r * (cubeToDiskFun (b • y)) 0)
    rw [hnorm_rc, hcd]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  · change (r * b / Real.sqrt ((r * b) ^ 2 + 1) / ‖y‖) * y 1 =
      (1 / Real.sqrt (‖r • cubeToDiskFun (b • y)‖ ^ 2 + 1)) * (r * (cubeToDiskFun (b • y)) 1)
    rw [hnorm_rc, hcd]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  · change 1 / Real.sqrt ((r * b) ^ 2 + 1) =
      (1 / Real.sqrt (‖r • cubeToDiskFun (b • y)‖ ^ 2 + 1)) * 1
    rw [hnorm_rc, mul_one]

/-- Outside the cap + upper collar (`p 2 < 1/2`), `cube3BdryToSphereCap r` has height strictly `< capEdgeZ r`! -/
lemma cube3BdryToSphereCap_lt_capEdgeZ {r : ℝ} (hr0 : 0 < r) (p : unitCubeBoundary 3)
    (hp : p.1 2 < 1 / 2) :
    (cube3BdryToSphereCap hr0 p).1 2 < capEdgeZ r := by
  have hlat_gt : 3 / 2 < cubeLat p.1 := by
    by_cases hbot : p.1 2 = -1
    · rw [cubeLat_of_bot hbot]
      have hle : supNorm (horiz3 p.1) ≤ 1 :=
        (le_max_left _ _).trans (le_of_eq (by rw [← supNorm_euc3_split]; exact p.2))
      linarith
    · have hsv1 : supNorm (horiz3 p.1) = 1 := by
        have hsp : max (supNorm (horiz3 p.1)) |p.1 2| = 1 := by rw [← supNorm_euc3_split]; exact p.2
        rcases max_choice (supNorm (horiz3 p.1)) |p.1 2| with hm | hm
        · exact hm ▸ hsp
        · exfalso; rcases eq_or_eq_neg_of_abs_eq (hm ▸ hsp) with h1 | h1
          · linarith
          · exact hbot h1
      rw [cubeLat_of_side hsv1]; linarith
  have hval : (cube3BdryToSphereCap hr0 p).1 2 = latHeight r (cubeLat p.1) := by
    change (cube3BdryToSphereCapFun r p.1) 2 = _
    dsimp only [cube3BdryToSphereCapFun]; split_ifs <;> exact mkEuc3_apply_2 _ _
  rw [hval]
  exact lt_of_not_ge (mt (latHeight_ge_capEdgeZ_iff hr0 (cubeLat_mem_Icc p.2).1).mp (not_le.mpr hlat_gt))

/-- **Radial Extension `cube3ToDisk3Cap r : unitCube 3 ≃ₜ unitDisk 3`** built in one line via
`radialExtendHomeo`, preserving boundary radii identically (`‖e p‖ = supNorm p`) and restricting on
`unitCubeBoundary 3` literally to `cube3BdryToSphereCap r`! -/
def cube3ToDisk3Cap {r : ℝ} (hr0 : 0 < r) : unitCube 3 ≃ₜ unitDisk 3 :=
  let e := radialExtendHomeo
    (N₁ := @supNorm 3) (N₂ := fun y : Euc 3 => ‖y‖)
    continuous_supNorm continuous_norm
    supNorm_nonneg norm_nonneg
    (fun _ => supNorm_eq_zero) (fun _ => norm_eq_zero)
    (fun hc x => by rw [supNorm_smul, abs_of_nonneg hc])
    (fun hc y => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc])
    (Real.sqrt 3) 1 (fun x => norm_le_sqrt_mul_supNorm x) (fun y => by simp)
    ((Homeomorph.setCongr (by rfl : {x : Euc 3 | supNorm x = 1} = unitCubeBoundary 3)).trans
      ((cube3BdryToSphereCap hr0).trans
        (Homeomorph.setCongr (by ext y; simp [unitSphere]))))
  (Homeomorph.setCongr (by rfl : unitCube 3 = {x : Euc 3 | supNorm x ≤ 1})).trans
    (e.trans (Homeomorph.setCongr (by ext y; simp [unitDisk, Metric.mem_closedBall, dist_zero_right])))

lemma norm_cube3ToDisk3Cap {r : ℝ} (hr0 : 0 < r) (p : unitCube 3) :
    ‖(cube3ToDisk3Cap hr0 p).1‖ = supNorm p.1 := by
  change ‖if hx : supNorm p.1 = 0 then (0 : Euc 3) else
      supNorm p.1 • (cube3BdryToSphereCap hr0 ⟨(supNorm p.1)⁻¹ • p.1, _⟩).1‖ = supNorm p.1
  by_cases hx : supNorm p.1 = 0
  · rw [dite_eq_left hx, norm_zero, hx]
  · rw [dite_eq_right hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (supNorm_nonneg p.1),
      mem_sphere_zero_iff_norm.mp (cube3BdryToSphereCap hr0 _).2, mul_one]

lemma cube3ToDisk3Cap_on_bdry {r : ℝ} (hr0 : 0 < r) (p : unitCube 3) (hp : supNorm p.1 = 1) :
    (cube3ToDisk3Cap hr0 p).1 = (cube3BdryToSphereCap hr0 ⟨p.1, hp⟩).1 := by
  change (if hx : supNorm p.1 = 0 then (0 : Euc 3) else
      supNorm p.1 • (cube3BdryToSphereCap hr0 ⟨(supNorm p.1)⁻¹ • p.1, _⟩).1) = _
  rw [dite_eq_right (by rw [hp]; exact one_ne_zero)]
  have hsub : (⟨(supNorm p.1)⁻¹ • p.1, by
      change supNorm ((supNorm p.1)⁻¹ • p.1) = 1
      rw [supNorm_smul, abs_of_nonneg (inv_nonneg.mpr (supNorm_nonneg p.1)),
        inv_mul_cancel₀ (by rw [hp]; exact one_ne_zero)]⟩ : unitCubeBoundary 3) = ⟨p.1, hp⟩ := by
    apply Subtype.ext; change (supNorm p.1)⁻¹ • p.1 = p.1; rw [hp, inv_one, one_smul]
  rw [hsub, hp, one_smul]

/-- **Cap-Aligned Model 2-Handle Homeomorphism `modelH2ToDiskCap r : ModelH2 ≃ₜ unitDisk 2 × unitDisk 3`**:
Maps `ModelA2 ↔ S¹ × D³`, `ModelBelt2 ↔ D² × S²`, `beltSphereH2 ↔ {0} × S²`, and on `{z = 1/3}`
sends `(x, y, 1/3)` literally to `(cubeToDiskFun x, gnomonicN (r • cubeToDiskFun y))`! -/
def modelH2ToDiskCap {r : ℝ} (hr0 : 0 < r) : ModelH2 ≃ₜ (unitDisk 2 × unitDisk 3) :=
  let e1 : ModelH2 ≃ₜ (unitCube 2 × (unitCube 2 × Icc (-1 : ℝ) (1 / 3))) :=
    { toFun := fun q => (⟨q.1.1, q.2.1⟩, (⟨q.1.2.1, q.2.2.1⟩, ⟨q.1.2.2, q.2.2.2.1, q.2.2.2.2⟩))
      invFun := fun p => ⟨(p.1.1, p.2.1.1, p.2.2.1), p.1.2, p.2.1.2, p.2.2.2.1, p.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _).prodMk
            ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
      continuous_invFun := continuous_induced_rng.mpr
        ((continuous_subtype_val.comp continuous_fst).prodMk
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))) }
  let eD3 : (unitCube 2 × Icc (-1 : ℝ) (1 / 3)) ≃ₜ unitDisk 3 :=
    (((Homeomorph.refl (unitCube 2)).prodCongr
      (iccHomeoUnitIcc (by norm_num : (-1 : ℝ) < 1 / 3))).trans cube2ProdIccHomeoCube3).trans
      (cube3ToDisk3Cap hr0)
  e1.trans ((cubeHomeoDisk 2).prodCongr eD3)

/-- Negate third coordinate on `unitSphere 3` (`z ↦ -z`), sending `northPoleU3 ↔ southPoleU3`
and `gnomonicN x ↔ gnomonicS x`! -/
def flipZ3 : Euc 3 ≃ₗᵢ[ℝ] Euc 3 where
  toFun p := mkEuc3 (horiz3 p) (-(p 2))
  invFun p := mkEuc3 (horiz3 p) (-(p 2))
  map_add' x y := by ext i; fin_cases i <;> simp [mkEuc3, horiz3]; ring
  map_smul' c x := by ext i; fin_cases i <;> simp [mkEuc3, horiz3]
  left_inv x := by ext i; fin_cases i <;> simp [mkEuc3, horiz3]
  right_inv x := by ext i; fin_cases i <;> simp [mkEuc3, horiz3]
  norm_map' x := by
    change ‖mkEuc3 (horiz3 x) (-(x 2))‖ = ‖x‖
    have hsq : ‖mkEuc3 (horiz3 x) (-(x 2))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_mkEuc3, neg_sq, ← norm_sq_euc3_split]
    nlinarith [norm_nonneg (mkEuc3 (horiz3 x) (-(x 2))), norm_nonneg x]

def flipZ3Disk : unitDisk 3 ≃ₜ unitDisk 3 where
  toFun z := ⟨flipZ3 z.1, by simpa [unitDisk, Metric.mem_closedBall, dist_zero_right] using z.2⟩
  invFun z := ⟨flipZ3.symm z.1, by simpa [unitDisk, Metric.mem_closedBall, dist_zero_right] using z.2⟩
  left_inv z := Subtype.ext (flipZ3.symm_apply_apply z.1)
  right_inv z := Subtype.ext (flipZ3.apply_symm_apply z.1)
  continuous_toFun := continuous_induced_rng.mpr (flipZ3.continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr (flipZ3.symm.continuous.comp continuous_subtype_val)

lemma flipZ3_gnomonicN (x : Euc 2) : flipZ3 (gnomonicN x).1 = (gnomonicS x).1 := by
  ext i; fin_cases i <;> simp [flipZ3, gnomonicN, gnomonicS, mkEuc3, horiz3]

/-- Flip interval `[1/3, 1]` onto `[-1, 1]` with `1/3 ↦ 1` and `1 ↦ -1`. -/
def flipIcc13ToUnit : Icc (1 / 3 : ℝ) 1 ≃ₜ Icc (-1 : ℝ) 1 where
  toFun t := ⟨2 - 3 * t.1, by linarith [t.2.2], by linarith [t.2.1]⟩
  invFun s := ⟨(2 - s.1) / 3, by linarith [s.2.2], by linarith [s.2.1]⟩
  left_inv t := Subtype.ext (by ring)
  right_inv s := Subtype.ext (by ring)
  continuous_toFun := continuous_induced_rng.mpr (continuous_const.sub (continuous_const.mul continuous_subtype_val))
  continuous_invFun := continuous_induced_rng.mpr ((continuous_const.sub continuous_subtype_val).div_const 3)

/-- **Cap-Aligned Model 3-Handle Homeomorphism `modelH3ToDiskCap r : ModelH3 ≃ₜ unitDisk 3 × unitDisk 2`**:
Maps `ModelAttach3 ↔ S² × D²`, `ModelBelt3 ↔ D³ × S¹`, `attachingSphereH3 ↔ S² × {0}`, and on `{z = 1/3}`
sends `(x, y, 1/3)` literally to `(gnomonicS (r • cubeToDiskFun x), cubeToDiskFun y)`! -/
def modelH3ToDiskCap {r : ℝ} (hr0 : 0 < r) : ModelH3 ≃ₜ (unitDisk 3 × unitDisk 2) :=
  let e1 : ModelH3 ≃ₜ ((unitCube 2 × Icc (1 / 3 : ℝ) 1) × unitCube 2) :=
    { toFun := fun q => ((⟨q.1.1, q.2.1⟩, ⟨q.1.2.2, q.2.2.2.1, q.2.2.2.2⟩), ⟨q.1.2.1, q.2.2.1⟩)
      invFun := fun p => ⟨(p.1.1.1, p.2.1, p.1.2.1), p.1.1.2, p.2.2, p.1.2.2.1, p.1.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)).prodMk
          ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
      continuous_invFun := continuous_induced_rng.mpr
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_subtype_val.comp continuous_snd).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))) }
  let eD3 : (unitCube 2 × Icc (1 / 3 : ℝ) 1) ≃ₜ unitDisk 3 :=
    ((((Homeomorph.refl (unitCube 2)).prodCongr flipIcc13ToUnit).trans cube2ProdIccHomeoCube3).trans
      (cube3ToDisk3Cap hr0)).trans flipZ3Disk
  e1.trans (eD3.prodCongr (cubeHomeoDisk 2))

lemma modelH2ToDiskCap_mem_ModelA2 {r : ℝ} (hr0 : 0 < r) (q : ModelH2) :
    (modelH2ToDiskCap hr0 q).1.1 ∈ unitSphere 2 ↔ q.1 ∈ ModelA2 := by
  change (cubeHomeoDisk 2 ⟨q.1.1, q.2.1⟩).1 ∈ unitSphere 2 ↔ q.1 ∈ ModelH2 ∧ supNorm q.1.1 = 1
  rw [cubeHomeoDisk_mem_unitSphere_iff]
  exact ⟨fun h => ⟨q.2, h⟩, fun h => h.2⟩

lemma modelH2ToDiskCap_mem_ModelBelt2 {r : ℝ} (hr0 : 0 < r) (q : ModelH2) :
    (modelH2ToDiskCap hr0 q).2.1 ∈ unitSphere 3 ↔ q.1 ∈ ModelBelt2 := by
  have hab : (-1 : ℝ) < 1 / 3 := by norm_num
  let u : unitCube 2 := ⟨q.1.2.1, q.2.2.1⟩
  let s : Icc (-1 : ℝ) (1 / 3) := ⟨q.1.2.2, q.2.2.2.1, q.2.2.2.2⟩
  change (cube3ToDisk3Cap hr0 (cube2ProdIccHomeoCube3 (u, iccHomeoUnitIcc hab s))).1 ∈ unitSphere 3 ↔
    q.1 ∈ ModelH2 ∧ (supNorm q.1.2.1 = 1 ∨ q.1.2.2 = -1 ∨ q.1.2.2 = 1 / 3)
  rw [unitSphere, mem_sphere_zero_iff_norm, norm_cube3ToDisk3Cap, supNorm_cube2ProdIccHomeoCube3]
  have hu_le : supNorm u.1 ≤ 1 := u.2
  have ht_le : |(iccHomeoUnitIcc hab s).1| ≤ 1 := abs_le.mpr (iccHomeoUnitIcc hab s).2
  constructor
  · intro hmax
    refine ⟨q.2, ?_⟩
    rcases max_choice (supNorm u.1) |(iccHomeoUnitIcc hab s).1| with hm | hm
    · left; rw [hm] at hmax; exact hmax
    · right; rw [hm] at hmax; exact (abs_iccHomeoUnitIcc_eq_one_iff hab s).mp hmax
  · rintro ⟨_, h | h⟩
    · exact le_antisymm (max_le hu_le ht_le) (by linarith [le_max_left (supNorm u.1) |(iccHomeoUnitIcc hab s).1|])
    · have h1 : |(iccHomeoUnitIcc hab s).1| = 1 := (abs_iccHomeoUnitIcc_eq_one_iff hab s).mpr h
      exact le_antisymm (max_le hu_le ht_le) (by linarith [le_max_right (supNorm u.1) |(iccHomeoUnitIcc hab s).1|])

lemma modelH2ToDiskCap_on_cap {r : ℝ} (hr0 : 0 < r) (x y : Euc 2)
    (hx : supNorm x ≤ 1) (hy : supNorm y ≤ 1) :
    let q : ModelH2 := ⟨(x, y, 1 / 3), hx, hy, by norm_num, le_rfl⟩
    (modelH2ToDiskCap hr0 q).1.1 = cubeToDiskFun x ∧
    (modelH2ToDiskCap hr0 q).2.1 = (gnomonicN (r • cubeToDiskFun y)).1 := by
  intro q
  refine ⟨rfl, ?_⟩
  have h1 : (iccHomeoUnitIcc (by norm_num : (-1 : ℝ) < 1 / 3) ⟨1 / 3, by norm_num, le_rfl⟩).1 = 1 := by
    change 2 * ((1 / 3 : ℝ) - (-1)) / (1 / 3 - (-1)) - 1 = 1; norm_num
  have hcube : (cube2ProdIccHomeoCube3 (⟨y, hy⟩, iccHomeoUnitIcc (by norm_num : (-1 : ℝ) < 1 / 3)
      ⟨1 / 3, by norm_num, le_rfl⟩)).1 = mkEuc3 y 1 := by
    rw [cube2ProdIccHomeoCube3_val, h1]
  have hsn : supNorm (cube2ProdIccHomeoCube3 (⟨y, hy⟩, iccHomeoUnitIcc (by norm_num : (-1 : ℝ) < 1 / 3)
      ⟨1 / 3, by norm_num, le_rfl⟩)).1 = 1 := by
    rw [hcube, supNorm_mkEuc3, abs_one]; exact max_eq_right hy
  change (cube3ToDisk3Cap hr0 (cube2ProdIccHomeoCube3 (⟨y, hy⟩,
    iccHomeoUnitIcc (by norm_num : (-1 : ℝ) < 1 / 3) ⟨1 / 3, by norm_num, le_rfl⟩))).1 = _
  rw [cube3ToDisk3Cap_on_bdry hr0 _ hsn]
  have hsub : (⟨(cube2ProdIccHomeoCube3 _).1, hsn⟩ : unitCubeBoundary 3) =
      ⟨mkEuc3 y 1, by change supNorm (mkEuc3 y 1) = 1; rw [supNorm_mkEuc3, abs_one]; exact max_eq_right hy⟩ :=
    Subtype.ext hcube
  rw [hsub, cube3BdryToSphereCap_top hr0 y hy]

lemma modelH2ToDiskCap_on_sideCollar {r : ℝ} (hr0 : 0 < r) (x y : Euc 2)
    (hx : supNorm x ≤ 1) (hy : supNorm y = 1) {z : ℝ} (hz0 : 0 ≤ z) (hz13 : z ≤ 1 / 3) :
    let q : ModelH2 := ⟨(x, y, z), hx, le_of_eq hy, by linarith, hz13⟩
    (modelH2ToDiskCap hr0 q).1.1 = cubeToDiskFun x ∧
    (modelH2ToDiskCap hr0 q).2.1 = (gnomonicN (r • cubeToDiskFun ((3 / 2 - 3 / 2 * z) • y))).1 := by
  intro q
  refine ⟨rfl, ?_⟩
  let b : ℝ := 3 / 2 - 3 / 2 * z
  have hb1 : 1 ≤ b := by dsimp only [b]; linarith
  have hb32 : b ≤ 3 / 2 := by dsimp only [b]; linarith
  have hw : (iccHomeoUnitIcc (by norm_num : (-1 : ℝ) < 1 / 3) ⟨z, by linarith, hz13⟩).1 = 2 - b := by
    change 2 * (z - (-1)) / (1 / 3 - (-1)) - 1 = 2 - (3 / 2 - 3 / 2 * z); ring
  have hcube : (cube2ProdIccHomeoCube3 (⟨y, le_of_eq hy⟩, iccHomeoUnitIcc (by norm_num : (-1 : ℝ) < 1 / 3)
      ⟨z, by linarith, hz13⟩)).1 = mkEuc3 y (2 - b) := by
    rw [cube2ProdIccHomeoCube3_val, hw]
  have hsn : supNorm (cube2ProdIccHomeoCube3 (⟨y, le_of_eq hy⟩, iccHomeoUnitIcc (by norm_num : (-1 : ℝ) < 1 / 3)
      ⟨z, by linarith, hz13⟩)).1 = 1 := by
    rw [hcube, supNorm_mkEuc3, hy]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
  change (cube3ToDisk3Cap hr0 (cube2ProdIccHomeoCube3 (⟨y, le_of_eq hy⟩,
    iccHomeoUnitIcc (by norm_num : (-1 : ℝ) < 1 / 3) ⟨z, by linarith, hz13⟩))).1 = _
  rw [cube3ToDisk3Cap_on_bdry hr0 _ hsn]
  have hsub : (⟨(cube2ProdIccHomeoCube3 _).1, hsn⟩ : unitCubeBoundary 3) =
      ⟨mkEuc3 y (2 - b), by
        change supNorm (mkEuc3 y (2 - b)) = 1
        rw [supNorm_mkEuc3, hy]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)⟩ :=
    Subtype.ext hcube
  rw [hsub, cube3BdryToSphereCap_sideCollar hr0 y hy hb1 hb32]

lemma modelH2ToDiskCap_lt_capEdgeZ_of_z_lt_zero {r : ℝ} (hr0 : 0 < r) (q : ModelBelt2)
    (hz : q.1.2.2 < 0) :
    (modelH2ToDiskCap hr0 ⟨q.1, q.2.1⟩).2.1 2 < capEdgeZ r := by
  have hab : (-1 : ℝ) < 1 / 3 := by norm_num
  let u : unitCube 2 := ⟨q.1.2.1, q.2.1.2.1⟩
  let s : Icc (-1 : ℝ) (1 / 3) := ⟨q.1.2.2, q.2.1.2.2.1, q.2.1.2.2.2⟩
  have hsn : supNorm (cube2ProdIccHomeoCube3 (u, iccHomeoUnitIcc hab s)).1 = 1 := by
    have hmem := (modelH2ToDiskCap_mem_ModelBelt2 hr0 ⟨q.1, q.2.1⟩).mpr q.2
    rw [unitSphere, mem_sphere_zero_iff_norm] at hmem
    simpa [modelH2ToDiskCap, norm_cube3ToDisk3Cap] using hmem
  change (cube3ToDisk3Cap hr0 (cube2ProdIccHomeoCube3 (u, iccHomeoUnitIcc hab s))).1 2 < capEdgeZ r
  rw [cube3ToDisk3Cap_on_bdry hr0 _ hsn]
  refine cube3BdryToSphereCap_lt_capEdgeZ hr0 ⟨_, hsn⟩ ?_
  rw [cube2ProdIccHomeoCube3_val, mkEuc3_apply_2]
  have hlin : (iccHomeoUnitIcc hab s).1 = (3 / 2 : ℝ) * q.1.2.2 + 1 / 2 := by
    change 2 * (q.1.2.2 - (-1)) / (1 / 3 - (-1)) - 1 = (3 / 2 : ℝ) * q.1.2.2 + 1 / 2; ring
  rw [hlin]; linarith

lemma modelH3ToDiskCap_mem_ModelAttach3 {r : ℝ} (hr0 : 0 < r) (q : ModelH3) :
    (modelH3ToDiskCap hr0 q).1.1 ∈ unitSphere 3 ↔ q.1 ∈ ModelAttach3 := by
  let u : unitCube 2 := ⟨q.1.1, q.2.1⟩
  let s : Icc (1 / 3 : ℝ) 1 := ⟨q.1.2.2, q.2.2.2.1, q.2.2.2.2⟩
  change (flipZ3Disk (cube3ToDisk3Cap hr0 (cube2ProdIccHomeoCube3 (u, flipIcc13ToUnit s)))).1 ∈ unitSphere 3 ↔
    q.1 ∈ ModelH3 ∧ (supNorm q.1.1 = 1 ∨ q.1.2.2 = 1 / 3 ∨ q.1.2.2 = 1)
  have hnorm : ‖(flipZ3Disk (cube3ToDisk3Cap hr0 (cube2ProdIccHomeoCube3 (u, flipIcc13ToUnit s)))).1‖ =
      max (supNorm u.1) |2 - 3 * q.1.2.2| := by
    change ‖flipZ3 (cube3ToDisk3Cap hr0 _).1‖ = _
    rw [flipZ3.norm_map, norm_cube3ToDisk3Cap, supNorm_cube2ProdIccHomeoCube3]; rfl
  rw [unitSphere, mem_sphere_zero_iff_norm, hnorm]
  have hu_le : supNorm u.1 ≤ 1 := u.2
  have ht_le : |2 - 3 * q.1.2.2| ≤ 1 := abs_le.mpr ⟨by linarith [q.2.2.2.2], by linarith [q.2.2.2.1]⟩
  have habs_eq : |2 - 3 * q.1.2.2| = 1 ↔ q.1.2.2 = 1 / 3 ∨ q.1.2.2 = 1 := by
    constructor
    · intro h; rcases eq_or_eq_neg_of_abs_eq h with h1 | h1
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> rw [h] <;> norm_num
  constructor
  · intro hmax
    refine ⟨q.2, ?_⟩
    rcases max_choice (supNorm u.1) |2 - 3 * q.1.2.2| with hm | hm
    · left; rw [hm] at hmax; exact hmax
    · right; rw [hm] at hmax; exact habs_eq.mp hmax
  · rintro ⟨_, h | h⟩
    · exact le_antisymm (max_le hu_le ht_le) (by linarith [le_max_left (supNorm u.1) |2 - 3 * q.1.2.2|])
    · have h1 := habs_eq.mpr h
      exact le_antisymm (max_le hu_le ht_le) (by linarith [le_max_right (supNorm u.1) |2 - 3 * q.1.2.2|])

lemma modelH3ToDiskCap_mem_ModelBelt3 {r : ℝ} (hr0 : 0 < r) (q : ModelH3) :
    (modelH3ToDiskCap hr0 q).2.1 ∈ unitSphere 2 ↔ q.1 ∈ ModelBelt3 := by
  change (cubeHomeoDisk 2 ⟨q.1.2.1, q.2.2.1⟩).1 ∈ unitSphere 2 ↔ q.1 ∈ ModelH3 ∧ supNorm q.1.2.1 = 1
  rw [cubeHomeoDisk_mem_unitSphere_iff]
  exact ⟨fun h => ⟨q.2, h⟩, fun h => h.2⟩

lemma modelH3ToDiskCap_on_cap {r : ℝ} (hr0 : 0 < r) (x y : Euc 2)
    (hx : supNorm x ≤ 1) (hy : supNorm y ≤ 1) :
    let q : ModelH3 := ⟨(x, y, 1 / 3), hx, hy, le_rfl, by norm_num⟩
    (modelH3ToDiskCap hr0 q).1.1 = (gnomonicS (r • cubeToDiskFun x)).1 ∧
    (modelH3ToDiskCap hr0 q).2.1 = cubeToDiskFun y := by
  intro q
  refine ⟨?_, rfl⟩
  have h1 : (flipIcc13ToUnit ⟨1 / 3, le_rfl, by norm_num⟩).1 = 1 := by
    change 2 - 3 * (1 / 3 : ℝ) = 1; norm_num
  have hcube : (cube2ProdIccHomeoCube3 (⟨x, hx⟩, flipIcc13ToUnit ⟨1 / 3, le_rfl, by norm_num⟩)).1 =
      mkEuc3 x 1 := by
    rw [cube2ProdIccHomeoCube3_val, h1]
  have hsn : supNorm (cube2ProdIccHomeoCube3 (⟨x, hx⟩, flipIcc13ToUnit ⟨1 / 3, le_rfl, by norm_num⟩)).1 = 1 := by
    rw [hcube, supNorm_mkEuc3, abs_one]; exact max_eq_right hx
  change flipZ3 (cube3ToDisk3Cap hr0 (cube2ProdIccHomeoCube3 (⟨x, hx⟩,
    flipIcc13ToUnit ⟨1 / 3, le_rfl, by norm_num⟩))).1 = _
  rw [cube3ToDisk3Cap_on_bdry hr0 _ hsn]
  have hsub : (⟨(cube2ProdIccHomeoCube3 _).1, hsn⟩ : unitCubeBoundary 3) =
      ⟨mkEuc3 x 1, by change supNorm (mkEuc3 x 1) = 1; rw [supNorm_mkEuc3, abs_one]; exact max_eq_right hx⟩ :=
    Subtype.ext hcube
  rw [hsub, cube3BdryToSphereCap_top hr0 x hx, flipZ3_gnomonicN]

lemma modelH3ToDiskCap_on_sideCollar {r : ℝ} (hr0 : 0 < r) (x y : Euc 2)
    (hx : supNorm x = 1) (hy : supNorm y ≤ 1) {z : ℝ} (hz13 : 1 / 3 ≤ z) (hz12 : z ≤ 1 / 2) :
    let q : ModelH3 := ⟨(x, y, z), le_of_eq hx, hy, hz13, by linarith⟩
    (modelH3ToDiskCap hr0 q).1.1 = (gnomonicS (r • cubeToDiskFun ((3 * z) • x))).1 ∧
    (modelH3ToDiskCap hr0 q).2.1 = cubeToDiskFun y := by
  intro q
  refine ⟨?_, rfl⟩
  let a : ℝ := 3 * z
  have ha1 : 1 ≤ a := by dsimp only [a]; linarith
  have ha32 : a ≤ 3 / 2 := by dsimp only [a]; linarith
  have hw : (flipIcc13ToUnit ⟨z, hz13, by linarith⟩).1 = 2 - a := rfl
  have hcube : (cube2ProdIccHomeoCube3 (⟨x, le_of_eq hx⟩, flipIcc13ToUnit ⟨z, hz13, by linarith⟩)).1 =
      mkEuc3 x (2 - a) := by
    rw [cube2ProdIccHomeoCube3_val, hw]
  have hsn : supNorm (cube2ProdIccHomeoCube3 (⟨x, le_of_eq hx⟩, flipIcc13ToUnit ⟨z, hz13, by linarith⟩)).1 = 1 := by
    rw [hcube, supNorm_mkEuc3, hx]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
  change flipZ3 (cube3ToDisk3Cap hr0 (cube2ProdIccHomeoCube3 (⟨x, le_of_eq hx⟩,
    flipIcc13ToUnit ⟨z, hz13, by linarith⟩))).1 = _
  rw [cube3ToDisk3Cap_on_bdry hr0 _ hsn]
  have hsub : (⟨(cube2ProdIccHomeoCube3 _).1, hsn⟩ : unitCubeBoundary 3) =
      ⟨mkEuc3 x (2 - a), by
        change supNorm (mkEuc3 x (2 - a)) = 1
        rw [supNorm_mkEuc3, hx]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)⟩ :=
    Subtype.ext hcube
  rw [hsub, cube3BdryToSphereCap_sideCollar hr0 x hx ha1 ha32, flipZ3_gnomonicN]

lemma modelH3ToDiskCap_gt_neg_capEdgeZ_of_z_gt_half {r : ℝ} (hr0 : 0 < r) (q : ModelAttach3)
    (hz : 1 / 2 < q.1.2.2) :
    -(capEdgeZ r) < (modelH3ToDiskCap hr0 ⟨q.1, q.2.1⟩).1.1 2 := by
  let u : unitCube 2 := ⟨q.1.1, q.2.1.1⟩
  let s : Icc (1 / 3 : ℝ) 1 := ⟨q.1.2.2, q.2.1.2.2.1, q.2.1.2.2.2⟩
  have hsn : supNorm (cube2ProdIccHomeoCube3 (u, flipIcc13ToUnit s)).1 = 1 := by
    have hmem := (modelH3ToDiskCap_mem_ModelAttach3 hr0 ⟨q.1, q.2.1⟩).mpr q.2
    rw [unitSphere, mem_sphere_zero_iff_norm] at hmem
    change ‖flipZ3 (cube3ToDisk3Cap hr0 _).1‖ = 1 at hmem
    rwa [flipZ3.norm_map, norm_cube3ToDisk3Cap] at hmem
  have hlt : (cube3ToDisk3Cap hr0 (cube2ProdIccHomeoCube3 (u, flipIcc13ToUnit s))).1 2 < capEdgeZ r := by
    rw [cube3ToDisk3Cap_on_bdry hr0 _ hsn]
    refine cube3BdryToSphereCap_lt_capEdgeZ hr0 ⟨_, hsn⟩ ?_
    rw [cube2ProdIccHomeoCube3_val, mkEuc3_apply_2]
    change 2 - 3 * q.1.2.2 < 1 / 2
    linarith
  change -(cube3ToDisk3Cap hr0 (cube2ProdIccHomeoCube3 (u, flipIcc13ToUnit s))).1 2 > -(capEdgeZ r)
  linarith

/-- Sign-flip homeomorphism on `unitDisk 3` induced by `diagSign2 s` on the first two coordinates. -/
def diagSign3Disk (s : Bool) : unitDisk 3 ≃ₜ unitDisk 3 where
  toFun z := ⟨mkEuc3 (diagSign2 s (horiz3 z.1)) (z.1 2), by
    change mkEuc3 (diagSign2 s (horiz3 z.1)) (z.1 2) ∈ Metric.closedBall (0 : Euc 3) 1
    rw [mem_closedBall_zero_iff]
    have hsq : ‖mkEuc3 (diagSign2 s (horiz3 z.1)) (z.1 2)‖ ^ 2 = ‖z.1‖ ^ 2 := by
      rw [norm_sq_mkEuc3, norm_diagSign2, ← norm_sq_euc3_split]
    have h1 : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
    nlinarith [norm_nonneg (mkEuc3 (diagSign2 s (horiz3 z.1)) (z.1 2)), norm_nonneg z.1]⟩
  invFun z := ⟨mkEuc3 (diagSign2 s (horiz3 z.1)) (z.1 2), by
    change mkEuc3 (diagSign2 s (horiz3 z.1)) (z.1 2) ∈ Metric.closedBall (0 : Euc 3) 1
    rw [mem_closedBall_zero_iff]
    have hsq : ‖mkEuc3 (diagSign2 s (horiz3 z.1)) (z.1 2)‖ ^ 2 = ‖z.1‖ ^ 2 := by
      rw [norm_sq_mkEuc3, norm_diagSign2, ← norm_sq_euc3_split]
    have h1 : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
    nlinarith [norm_nonneg (mkEuc3 (diagSign2 s (horiz3 z.1)) (z.1 2)), norm_nonneg z.1]⟩
  left_inv z := Subtype.ext (by
    dsimp only; rw [horiz3_mkEuc3, diagSign2_self, mkEuc3_apply_2, mkEuc3_horiz3])
  right_inv z := Subtype.ext (by
    dsimp only; rw [horiz3_mkEuc3, diagSign2_self, mkEuc3_apply_2, mkEuc3_horiz3])
  continuous_toFun := continuous_induced_rng.mpr
    (continuous_mkEuc3.comp
      (((diagSign2 s).continuous.comp (continuous_horiz3.comp continuous_subtype_val)).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val)))
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_mkEuc3.comp
      (((diagSign2 s).continuous.comp (continuous_horiz3.comp continuous_subtype_val)).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val)))

lemma diagSign3Disk_gnomonicS (s : Bool) (x : Euc 2) :
    (diagSign3Disk s ⟨(gnomonicS x).1, Metric.sphere_subset_closedBall (gnomonicS x).2⟩).1 =
      (gnomonicS (diagSign2 s x)).1 := by
  have hnd : ‖diagSign2 s x‖ = ‖x‖ := norm_diagSign2 s x
  ext i; fin_cases i
  · change (diagSign2 s (horiz3 (gnomonicS x).1)) 0 =
      (1 / Real.sqrt (‖diagSign2 s x‖ ^ 2 + 1)) * (diagSign2 s x) 0
    rw [hnd]; cases s <;> simp [gnomonicS, diagSign2, mkEuc3, horiz3]
  · change (diagSign2 s (horiz3 (gnomonicS x).1)) 1 =
      (1 / Real.sqrt (‖diagSign2 s x‖ ^ 2 + 1)) * (diagSign2 s x) 1
    rw [hnd]; cases s <;> simp [gnomonicS, diagSign2, mkEuc3, horiz3]
  · change (gnomonicS x).1 2 = (gnomonicS (diagSign2 s x)).1 2
    rw [gnomonicS_apply_2, gnomonicS_apply_2, hnd]

/-- Sign-flip homeomorphism on `unitDisk 2` induced by `diagSign2 s`. -/
def diagSign2Disk (s : Bool) : unitDisk 2 ≃ₜ unitDisk 2 where
  toFun y := ⟨diagSign2 s y.1, by
    simpa [unitDisk, mem_closedBall_zero_iff, norm_diagSign2] using y.2⟩
  invFun y := ⟨diagSign2 s y.1, by
    simpa [unitDisk, mem_closedBall_zero_iff, norm_diagSign2] using y.2⟩
  left_inv y := Subtype.ext (diagSign2_self s y.1)
  right_inv y := Subtype.ext (diagSign2_self s y.1)
  continuous_toFun := continuous_induced_rng.mpr ((diagSign2 s).continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr ((diagSign2 s).continuous.comp continuous_subtype_val)

end Part1ModelReparametrizations

/-! ## Part 2 — Compactly Supported `C¹` Transverse Graph Straightening & Full Alignment on `Euc 2 × Euc 2` -/

section Part2C1TransverseAlignment4D

/-- **Compactly Supported `C¹` Transverse Graph Straightening Isotopy on `Euc 2 × Euc 2`
(`exists_compact_c1_graph_straighten_isotopy_4d`)**:
Given ANY `Φ : Euc 2 × Euc 2 → Euc 2 × Euc 2` with `Φ (0, 0) = (0, 0)`, strict invertible derivative
`L : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2)` at `(0, 0)` whose `(1, 1)` block `u ↦ (L (u, 0)).1` is
invertible (`A₀ : Euc 2 ≃L[ℝ] Euc 2`, exact transversality of `Φ(Euc 2 × {0})` to `S = {0} × Euc 2`!),
constructs `H_gr : GlobalIsotopy (Euc 2 × Euc 2)`, an invertible `L'`, and `r_T > 0` such that:
1. `H_gr` fixes `{R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖}` pointwise at ALL times `t`,
2. `H_gr` fixes `{p.1 = 0}` (`S`) pointwise at ALL times `t`,
3. `Φ' := H_gr.homeo 1 ∘ Φ` satisfies `Φ' (0, 0) = (0, 0)`, `HasStrictFDerivAt Φ' L' (0, 0)`,
   and `(Φ' (x, 0)).2 = 0` for all `‖x‖ ≤ r_T`! -/
theorem exists_compact_c1_graph_straighten_isotopy_4d
    (Φ : Euc 2 × Euc 2 → Euc 2 × Euc 2)
    (hΦ0 : Φ (0, 0) = (0, 0))
    (L : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2))
    (hΦ_strict : HasStrictFDerivAt Φ (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0))
    (A₀ : Euc 2 ≃L[ℝ] Euc 2)
    (hA₀ : ∀ u : Euc 2, (L (u, 0)).1 = A₀ u)
    {R : ℝ} (hR : 0 < R) :
    ∃ (H_gr : GlobalIsotopy (Euc 2 × Euc 2))
      (L' : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2)) (r_T : ℝ),
      0 < r_T ∧
      (∀ t (p : Euc 2 × Euc 2), (R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖) → H_gr.homeo t p = p) ∧
      (∀ t (v : Euc 2), H_gr.homeo t (0, v) = (0, v)) ∧
      (∀ t (p : Euc 2 × Euc 2), (H_gr.homeo t p).1 = p.1) ∧
      HasStrictFDerivAt (fun p => H_gr.homeo 1 (Φ p))
        (L' : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0) ∧
      (∀ x : Euc 2, ‖x‖ ≤ r_T → (H_gr.homeo 1 (Φ (x, 0))).2 = 0) := by
  let inl2 : Euc 2 →L[ℝ] Euc 2 × Euc 2 := ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)
  let fst2 : Euc 2 × Euc 2 →L[ℝ] Euc 2 := ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)
  let snd2 : Euc 2 × Euc 2 →L[ℝ] Euc 2 := ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)
  let f₁ : Euc 2 → Euc 2 := fun x => (Φ (x, 0)).1
  have hf₁_strict : HasStrictFDerivAt f₁ (A₀ : Euc 2 →L[ℝ] Euc 2) 0 := by
    have hcomp : HasStrictFDerivAt ((fun p => fst2 (Φ p)) ∘ inl2)
        ((fst2.comp (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2))).comp inl2) 0 :=
      (fst2.hasStrictFDerivAt.comp (inl2 0) (by simpa [inl2] using hΦ_strict)).comp 0 inl2.hasStrictFDerivAt
    have hL_eq : (fst2.comp (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2))).comp inl2 =
        (A₀ : Euc 2 →L[ℝ] Euc 2) :=
      ContinuousLinearMap.ext fun u => hA₀ u
    rw [hL_eq] at hcomp; exact hcomp
  let hf₁_loc := hf₁_strict.toOpenPartialHomeomorph f₁
  let α : Euc 2 → Euc 2 := hf₁_loc.symm
  have hα0 : α 0 = 0 := by
    have h0 : f₁ 0 = 0 := congrArg Prod.fst hΦ0
    have hmem : (0 : Euc 2) ∈ hf₁_loc.source := hf₁_strict.mem_toOpenPartialHomeomorph_source
    have := hf₁_loc.left_inv hmem
    change α (f₁ 0) = 0 at this
    rwa [h0] at this
  have hα_strict : HasStrictFDerivAt α (A₀.symm : Euc 2 →L[ℝ] Euc 2) 0 := by
    have h := hf₁_strict.to_localInverse
    have h0 : f₁ 0 = 0 := congrArg Prod.fst hΦ0
    rw [h0] at h
    exact h
  let g : Euc 2 → Euc 2 := fun u => (Φ (α u, 0)).2
  let G₀ : Euc 2 →L[ℝ] Euc 2 :=
    (snd2.comp ((L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)).comp inl2)).comp (A₀.symm : Euc 2 →L[ℝ] Euc 2)
  have hg0 : g 0 = 0 := by
    change (Φ (α 0, 0)).2 = 0
    rw [hα0, hΦ0]
  have hg_strict : HasStrictFDerivAt g G₀ 0 := by
    have h2 : HasStrictFDerivAt ((fun p => snd2 (Φ p)) ∘ inl2)
        ((snd2.comp (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2))).comp inl2) (α 0) := by
      rw [hα0]
      exact (snd2.hasStrictFDerivAt.comp (inl2 0) (by simpa [inl2] using hΦ_strict)).comp 0 inl2.hasStrictFDerivAt
    exact h2.comp 0 hα_strict
  -- Choose `ρ_v = R / 2` and `ρ_u ∈ (0, R / 2)` small enough that `g` is continuous and `‖g u‖ ≤ ρ_v / 4` on `‖u‖ ≤ ρ_u`!
  let ρ_v : ℝ := R / 2
  have hρv_pos : 0 < ρ_v := by positivity
  -- Also ensure `α` is continuous on `closedBall 0 ρ_u` (in fact inside `hf₁_loc.target`)!
  have h0_tgt : (0 : Euc 2) ∈ hf₁_loc.target := by
    have h0 : f₁ 0 = 0 := congrArg Prod.fst hΦ0
    rw [← h0]; exact hf₁_loc.map_source hf₁_strict.mem_toOpenPartialHomeomorph_source
  obtain ⟨r_tgt, hrtgt_pos, hrtgt_sub⟩ := Metric.isOpen_iff.mp hf₁_loc.open_target 0 h0_tgt
  have h0_src : (0 : Euc 2) ∈ hf₁_loc.source := hf₁_strict.mem_toOpenPartialHomeomorph_source
  obtain ⟨r_src, hrsrc_pos, hrsrc_sub⟩ := Metric.isOpen_iff.mp hf₁_loc.open_source 0 h0_src
  -- Find `δ_g > 0` so `‖g u‖ ≤ ρ_v / 4` and `g` is continuous on `ball 0 δ_g`
  obtain ⟨δ_g, hδg_pos, hδg⟩ := Metric.continuousAt_iff.mp hg_strict.continuousAt (ρ_v / 4) (by positivity)
  -- From `HasStrictFDerivAt Φ L (0, 0)`, `Φ` is locally Lipschitz (hence `ContinuousOn`) on a ball around `(0, 0)`!
  obtain ⟨δ_Φ, hδΦ_pos, hΦ_lip⟩ :
      ∃ δ > 0, ∀ p₁ p₂ : Euc 2 × Euc 2, ‖p₁‖ < δ → ‖p₂‖ < δ →
        ‖Φ p₁ - Φ p₂‖ ≤ (‖(L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2))‖ + 1) * ‖p₁ - p₂‖ := by
    have hbo := hΦ_strict.isLittleO.bound (show (0 : ℝ) < 1 by norm_num)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hbo
    obtain ⟨P₁, hP₁, P₂, hP₂, hU⟩ := hbo
    obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.eventually_nhds_iff.mp hP₁
    obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.eventually_nhds_iff.mp hP₂
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p₁ p₂ hp₁ hp₂ => ?_⟩
    have h1 : P₁ p₁ := hB₁ (by
      rw [show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right]
      exact hp₁.trans_le (min_le_left _ _))
    have h2 : P₂ p₂ := hB₂ (by
      rw [show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right]
      exact hp₂.trans_le (min_le_right _ _))
    have hle : ‖(Φ p₁ - Φ p₂) - L (p₁ - p₂)‖ ≤ (1 : ℝ) * ‖p₁ - p₂‖ := hU h1 h2
    rw [one_mul] at hle
    have htri : ‖Φ p₁ - Φ p₂‖ ≤ ‖(Φ p₁ - Φ p₂) - L (p₁ - p₂)‖ + ‖L (p₁ - p₂)‖ := by
      calc ‖Φ p₁ - Φ p₂‖ = ‖((Φ p₁ - Φ p₂) - L (p₁ - p₂)) + L (p₁ - p₂)‖ := by rw [sub_add_cancel]
        _ ≤ ‖(Φ p₁ - Φ p₂) - L (p₁ - p₂)‖ + ‖L (p₁ - p₂)‖ := norm_add_le _ _
    have hLle : ‖L (p₁ - p₂)‖ ≤ ‖(L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2))‖ * ‖p₁ - p₂‖ :=
      (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)).le_opNorm (p₁ - p₂)
    linarith only [htri, hle, hLle]
  have hΦ_cont_ball : ContinuousOn Φ (Metric.ball ((0, 0) : Euc 2 × Euc 2) δ_Φ) := by
    intro p₀ hp₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let C : ℝ := ‖(L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2))‖ + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC_pos, fun p hp hdist => ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    have hp₀' : ‖p₀‖ < δ_Φ := by
      simpa [Metric.mem_ball, show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right] using hp₀
    have hp' : ‖p‖ < δ_Φ := by
      simpa [Metric.mem_ball, show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right] using hp
    have hle := hΦ_lip p p₀ hp' hp₀'
    have hlt : C * ‖p - p₀‖ < ε := by
      have := (lt_div_iff₀' hC_pos).mp hdist; linarith
    exact lt_of_le_of_lt hle hlt
  -- Ensure `‖α u‖ < δ_Φ` for `‖u‖ < δ_α`
  obtain ⟨δ_α, hδα_pos, hδα⟩ := Metric.continuousAt_iff.mp hα_strict.continuousAt δ_Φ hδΦ_pos
  -- Pick `ρ_u > 0` small enough so `closedBall 0 ρ_u ⊆ ball 0 (min ...)`
  let ρ_u : ℝ := min (R / 2) (min (r_tgt / 2) (min (δ_g / 2) (δ_α / 2)))
  have hρu_pos : 0 < ρ_u :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : Euc 2) ρ_u) := by
    have hsub_tgt : Metric.closedBall (0 : Euc 2) ρ_u ⊆ hf₁_loc.target := fun u hu => by
      apply hrtgt_sub
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖u‖ ≤ ρ_u := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have h2 : ρ_u ≤ r_tgt / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [h1, h2, hrtgt_pos]
    have hα_cont : ContinuousOn α (Metric.closedBall (0 : Euc 2) ρ_u) :=
      hf₁_loc.continuousOn_invFun.mono hsub_tgt
    have hα_maps : Set.MapsTo (fun u => (α u, (0 : Euc 2))) (Metric.closedBall (0 : Euc 2) ρ_u)
        (Metric.ball ((0, 0) : Euc 2 × Euc 2) δ_Φ) := fun u hu => by
      rw [Metric.mem_ball, show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right, Prod.norm_def,
        norm_zero, max_eq_left (norm_nonneg _)]
      have h1 : dist u 0 < δ_α := by
        rw [dist_zero_right]
        have hu' : ‖u‖ ≤ ρ_u := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
        have h2 : ρ_u ≤ δ_α / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith only [hu', h2, hδα_pos]
      have h2 := hδα h1
      rwa [hα0, dist_zero_right] at h2
    exact continuous_snd.comp_continuousOn
      (hΦ_cont_ball.comp (hα_cont.prodMk continuousOn_const) hα_maps)
  have hg_bd : ∀ u : Euc 2, ‖u‖ ≤ ρ_u → ‖g u‖ ≤ ρ_v / 4 := fun u hu => by
    have hdist : dist u 0 < δ_g := by
      rw [dist_zero_right]
      have h2 : ρ_u ≤ δ_g / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith only [hu, h2, hδg_pos]
    have h1 := hδg hdist
    rw [hg0, dist_zero_right] at h1
    exact le_of_lt h1
  -- Define the fiber-contraction displacement `ψ(u, v) := if ‖u‖ ≤ ρ_u then -(radBump ρ_u u * radBump ρ_v v) • g u else 0`
  let ψ : Euc 2 × Euc 2 → Euc 2 := fun p =>
    if ‖p.1‖ ≤ ρ_u then -(radBump ρ_u p.1 * radBump ρ_v p.2) • g p.1 else 0
  have hψ_cont : Continuous ψ := by
    let S₁ : Set (Euc 2 × Euc 2) := {p | ‖p.1‖ ≤ ρ_u}
    let S₂ : Set (Euc 2 × Euc 2) := {p | ρ_u ≤ ‖p.1‖}
    have hS₁ : IsClosed S₁ := isClosed_le (continuous_norm.comp continuous_fst) continuous_const
    have hS₂ : IsClosed S₂ := isClosed_le continuous_const (continuous_norm.comp continuous_fst)
    have hc₁ : ContinuousOn ψ S₁ := by
      have hg1 : ContinuousOn (fun p : Euc 2 × Euc 2 => g p.1) S₁ :=
        hg_cont.comp continuous_fst.continuousOn (fun p hp => by
          change ‖p.1‖ ≤ ρ_u at hp
          simpa [Metric.mem_closedBall, dist_zero_right] using hp)
      have hsc : Continuous (fun p : Euc 2 × Euc 2 => -(radBump ρ_u p.1 * radBump ρ_v p.2)) :=
        (((continuous_radBump ρ_u).comp continuous_fst).mul ((continuous_radBump ρ_v).comp continuous_snd)).neg
      exact (hsc.continuousOn.smul hg1).congr fun p hp => by
        change ‖p.1‖ ≤ ρ_u at hp; dsimp only [ψ]; rw [ite_eq_left hp]; rfl
    have hc₂ : ContinuousOn ψ S₂ :=
      continuousOn_const.congr fun p hp => by
        dsimp only [ψ]
        by_cases hle : ‖p.1‖ ≤ ρ_u
        · rw [ite_eq_left hle, radBump_eq_zero hρu_pos hp, zero_mul, neg_zero, zero_smul]
        · rw [ite_eq_right hle]
    exact continuousOn_univ.mp ((hc₁.union_of_isClosed hc₂ hS₁ hS₂).mono fun p _ => le_total ‖p.1‖ ρ_u)
  have hψ_lip : ∀ (u v₁ v₂ : Euc 2), ‖ψ (u, v₁) - ψ (u, v₂)‖ ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖ := fun u v₁ v₂ => by
    dsimp only [ψ]
    by_cases hu : ‖u‖ ≤ ρ_u
    · rw [ite_eq_left hu, ite_eq_left hu, ← sub_smul, norm_smul, Real.norm_eq_abs]
      have hcoef : |-(radBump ρ_u u * radBump ρ_v v₁) - -(radBump ρ_u u * radBump ρ_v v₂)| =
          radBump ρ_u u * |radBump ρ_v v₂ - radBump ρ_v v₁| := by
        have hEq : -(radBump ρ_u u * radBump ρ_v v₁) - -(radBump ρ_u u * radBump ρ_v v₂) =
            radBump ρ_u u * (radBump ρ_v v₂ - radBump ρ_v v₁) := by ring
        rw [hEq, abs_mul, abs_of_nonneg (radBump_nonneg ρ_u u)]
      rw [hcoef]
      have h1 : radBump ρ_u u ≤ 1 := radBump_le_one ρ_u u
      have h2 : |radBump ρ_v v₂ - radBump ρ_v v₁| ≤ (2 / ρ_v) * ‖v₁ - v₂‖ := by
        rw [abs_sub_comm]; exact radBump_lip hρv_pos v₁ v₂
      have h3 : ‖g u‖ ≤ ρ_v / 4 := hg_bd u hu
      have h4 : radBump ρ_u u * |radBump ρ_v v₂ - radBump ρ_v v₁| ≤ (2 / ρ_v) * ‖v₁ - v₂‖ := by
        have ha : 0 ≤ |radBump ρ_v v₂ - radBump ρ_v v₁| := abs_nonneg _
        nlinarith only [h1, h2, ha]
      have h5 : (2 / ρ_v) * (ρ_v / 4) = (1 / 2 : ℝ) := by field_simp [hρv_pos.ne']; ring
      have hnn_g : 0 ≤ ‖g u‖ := norm_nonneg _
      have hnn_v : 0 ≤ ‖v₁ - v₂‖ := norm_nonneg _
      have hnn_l : 0 ≤ radBump ρ_u u * |radBump ρ_v v₂ - radBump ρ_v v₁| :=
        mul_nonneg (radBump_nonneg _ _) (abs_nonneg _)
      calc radBump ρ_u u * |radBump ρ_v v₂ - radBump ρ_v v₁| * ‖g u‖
          ≤ ((2 / ρ_v) * ‖v₁ - v₂‖) * (ρ_v / 4) := mul_le_mul h4 h3 hnn_g (by positivity)
        _ = ((2 / ρ_v) * (ρ_v / 4)) * ‖v₁ - v₂‖ := by ring
        _ = (1 / 2 : ℝ) * ‖v₁ - v₂‖ := by rw [h5]
    · rw [ite_eq_right hu, ite_eq_right hu, sub_self, norm_zero]
      positivity
  obtain ⟨H_gr, hHgr_apply⟩ :
      ∃ H_gr : GlobalIsotopy (Euc 2 × Euc 2), ∀ t (p : Euc 2 × Euc 2),
        H_gr.homeo t p = (p.1, p.2 + t.1 • ψ p) :=
    ⟨globalIsotopyOfFiberHalfContraction ψ hψ_cont hψ_lip, fun _ _ => rfl⟩
  -- Build the invertible strict derivative `L'` of `(u, v) ↦ (u, v - g u)` composed with `Φ`!
  let S_lin : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => (p.1, p.2 - G₀ p.1)
        invFun := fun p => (p.1, p.2 + G₀ p.1)
        map_add' := fun p q => Prod.ext rfl (by simp only [Prod.snd_add, Prod.fst_add, map_add]; abel)
        map_smul' := fun c p => Prod.ext rfl (by simp only [Prod.smul_snd, Prod.smul_fst, map_smul, smul_sub]; rfl)
        left_inv := fun p => Prod.ext rfl (by simp)
        right_inv := fun p => Prod.ext rfl (by simp) }
  let L' : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2) := L.trans S_lin
  have hHgr_strict : HasStrictFDerivAt (fun p : Euc 2 × Euc 2 => H_gr.homeo 1 p)
      (S_lin : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0) := by
    have hshear : HasStrictFDerivAt (fun p : Euc 2 × Euc 2 => (p.1, p.2 - g p.1))
        (S_lin : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0) := by
      have h1 : HasStrictFDerivAt (fun p : Euc 2 × Euc 2 => p.1) fst2 (0, 0) := fst2.hasStrictFDerivAt
      have h2 : HasStrictFDerivAt (fun p : Euc 2 × Euc 2 => p.2 - g p.1)
          (snd2 - G₀.comp fst2) (0, 0) :=
        snd2.hasStrictFDerivAt.sub (hg_strict.comp ((0, 0) : Euc 2 × Euc 2) fst2.hasStrictFDerivAt)
      have hpair := h1.prodMk h2
      have hEq : fst2.prod (snd2 - G₀.comp fst2) = (S_lin : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) := by
        ext p <;> rfl
      rwa [hEq] at hpair
    have hev : (fun p : Euc 2 × Euc 2 => H_gr.homeo 1 p) =ᶠ[𝓝 ((0, 0) : Euc 2 × Euc 2)]
        (fun p : Euc 2 × Euc 2 => (p.1, p.2 - g p.1)) := by
      have hopen : IsOpen ({p : Euc 2 × Euc 2 | ‖p.1‖ < ρ_u / 2 ∧ ‖p.2‖ < ρ_v / 2}) :=
        (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
          (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
      refine Filter.eventually_of_mem (hopen.mem_nhds ⟨by simp [hρu_pos], by simp [hρv_pos]⟩) fun p hp => ?_
      dsimp only
      rw [hHgr_apply]
      refine Prod.ext rfl ?_
      change p.2 + (1 : ℝ) • ψ p = p.2 - g p.1
      dsimp only [ψ]
      rw [ite_eq_left (hp.1.le.trans (by linarith only [hρu_pos])),
        radBump_eq_one hρu_pos hp.1.le, radBump_eq_one hρv_pos hp.2.le,
        mul_one, one_smul, neg_smul, one_smul, sub_eq_add_neg]
    exact hshear.congr_of_eventuallyEq hev.symm
  have hcomp_strict : HasStrictFDerivAt (fun p => H_gr.homeo 1 (Φ p))
      (L' : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0) := by
    have hHgr' : HasStrictFDerivAt (fun p : Euc 2 × Euc 2 => H_gr.homeo 1 p)
        (S_lin : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (Φ (0, 0)) := by rwa [hΦ0]
    exact hHgr'.comp ((0, 0) : Euc 2 × Euc 2) hΦ_strict
  -- Choose `r_T > 0` so `‖x‖ ≤ r_T` implies `x ∈ hf₁_loc.source`, `‖(Φ(x,0)).1‖ ≤ ρ_u / 2`, `‖(Φ(x,0)).2‖ ≤ ρ_v / 2`!
  obtain ⟨δ_T, hδT_pos, hδT⟩ := Metric.continuousAt_iff.mp hΦ_strict.continuousAt
    (min (ρ_u / 2) (ρ_v / 2)) (lt_min (by positivity) (by positivity))
  let r_T : ℝ := min (r_src / 2) (δ_T / 2)
  have hrT_pos : 0 < r_T := lt_min (by positivity) (by positivity)
  refine ⟨H_gr, L', r_T, hrT_pos, ?_, ?_, ?_, hcomp_strict, ?_⟩
  · intro t p hp
    rw [hHgr_apply]
    refine Prod.ext rfl ?_
    dsimp only [ψ]
    rcases hp with h1 | h2
    · have hρ_le : ρ_u < ‖p.1‖ := by
        have hle : ρ_u ≤ R / 2 := min_le_left _ _
        linarith only [hle, h1, hR]
      rw [ite_eq_right (not_le.mpr hρ_le), smul_zero, add_zero]
    · by_cases hu : ‖p.1‖ ≤ ρ_u
      · rw [ite_eq_left hu, radBump_eq_zero hρv_pos (by dsimp only [ρ_v]; linarith only [h2, hR] : ρ_v ≤ ‖p.2‖),
          mul_zero, neg_zero, zero_smul, smul_zero, add_zero]
      · rw [ite_eq_right hu, smul_zero, add_zero]
  · intro t v
    rw [hHgr_apply]
    refine Prod.ext rfl ?_
    dsimp only [ψ]
    rw [norm_zero, ite_eq_left hρu_pos.le, hg0, smul_zero, smul_zero, add_zero]
  · intro t p; rw [hHgr_apply]
  · intro x hx
    have hx_src : x ∈ hf₁_loc.source := hrsrc_sub (by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : r_T ≤ r_src / 2 := min_le_left _ _
      linarith only [hx, h1, hrsrc_pos])
    have hΦ_small : ‖Φ (x, 0)‖ < min (ρ_u / 2) (ρ_v / 2) := by
      have hdist : dist (x, (0 : Euc 2)) (0, 0) < δ_T := by
        rw [show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right, Prod.norm_def,
          norm_zero, max_eq_left (norm_nonneg _)]
        have h1 : r_T ≤ δ_T / 2 := min_le_right _ _
        linarith only [hx, h1, hδT_pos]
      have h1 := hδT hdist
      rwa [hΦ0, show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right] at h1
    have h1_le : ‖(Φ (x, 0)).1‖ ≤ ρ_u / 2 :=
      ((le_max_left _ _).trans_lt hΦ_small).le.trans (min_le_left _ _)
    have h2_le : ‖(Φ (x, 0)).2‖ ≤ ρ_v / 2 :=
      ((le_max_right _ _).trans_lt hΦ_small).le.trans (min_le_right _ _)
    have hα_f₁ : α (Φ (x, 0)).1 = x := hf₁_loc.left_inv hx_src
    rw [hHgr_apply]
    change (Φ (x, 0)).2 + (1 : ℝ) • ψ (Φ (x, 0)) = 0
    dsimp only [ψ]
    rw [ite_eq_left (h1_le.trans (by linarith only [hρu_pos])),
      radBump_eq_one hρu_pos h1_le, radBump_eq_one hρv_pos h2_le,
      mul_one, one_smul, neg_smul, one_smul]
    change (Φ (x, 0)).2 + -(Φ (α (Φ (x, 0)).1, 0)).2 = 0
    rw [hα_f₁, add_neg_cancel]

/-- **Full Compactly Supported `C¹` Transverse Alignment Isotopy on `Euc 2 × Euc 2`
(`exists_compact_c1_transverse_align_isotopy_4d`)**:
Given ANY `Φ : Euc 2 × Euc 2 → Euc 2 × Euc 2` with `Φ (0, 0) = (0, 0)`, strict invertible
derivative `L` at `(0, 0)` whose `(1, 1)` block is invertible (`A₀`, exact transversality to
`S = {0} × Euc 2`), AND a closed set `T_set ⊆ Euc 2 × Euc 2` whose intersection with
`{‖u‖ ≤ R ∧ ‖v‖ ≤ R}` equals `{Φ (x, 0) | ‖x‖ ≤ r_T_in}` (or simply `T_set` meets `{u = 0}`
only at `(0, 0)` and coincides with `Φ(·, 0)` near `(0, 0)`), produces `H_loc : GlobalIsotopy (Euc 2 × Euc 2)`
supported in `{‖u‖ < R ∧ ‖v‖ < R}` such that:
1. `H_loc` fixes `{R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖}` pointwise at ALL times `t`,
2. `H_loc.homeo 1 '' T_set` meets `{p.1 = 0}` (`S`) **ONLY** at `(0, 0)` (ZERO new intersections!),
3. On `{‖x‖ ≤ r₀ ∧ ‖y‖ ≤ r₀}`, **`H_loc.homeo 1 (Φ (x, y)) = (diagSign2 sx x, diagSign2 sy y)`**! -/
theorem exists_compact_c1_transverse_align_isotopy_4d
    (Φ : Euc 2 × Euc 2 → Euc 2 × Euc 2)
    (hΦ0 : Φ (0, 0) = (0, 0))
    (L : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2))
    (hΦ_strict : HasStrictFDerivAt Φ (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0))
    (A₀ : Euc 2 ≃L[ℝ] Euc 2)
    (hA₀ : ∀ u : Euc 2, (L (u, 0)).1 = A₀ u)
    {R : ℝ} (hR : 0 < R)
    (T_set : Set (Euc 2 × Euc 2))
    (hT_inter_S : ∀ p ∈ T_set, p.1 = 0 → p = (0, 0))
    (hT_near : ∀ r > 0, ∃ δ > 0, ∀ p ∈ T_set, ‖p‖ < δ → ∃ x : Euc 2, ‖x‖ ≤ r ∧ Φ (x, 0) = p) :
    ∃ (H_loc : GlobalIsotopy (Euc 2 × Euc 2)) (r₀ : ℝ) (sx sy : Bool),
      0 < r₀ ∧ r₀ ≤ R / 4 ∧
      (∀ t (p : Euc 2 × Euc 2), (R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖) → H_loc.homeo t p = p) ∧
      (∀ t, H_loc.homeo t (0, 0) = (0, 0)) ∧
      (∀ p ∈ (H_loc.homeo 1) '' T_set, p.1 = 0 → p = (0, 0)) ∧
      (∀ (x y : Euc 2), ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
        H_loc.homeo 1 (Φ (x, y)) = (diagSign2 sx x, diagSign2 sy y)) := by
  obtain ⟨H_gr, L', r_T, hrT_pos, hHgr_out, hHgr_S, hHgr_fst, hcomp_strict, hcomp_T⟩ :=
    exists_compact_c1_graph_straighten_isotopy_4d Φ hΦ0 L hΦ_strict A₀ hA₀ hR
  obtain ⟨δ_nbhd, hδnb_pos, hT_loc⟩ := hT_near r_T hrT_pos
  have hHgr_inv0 : (H_gr.homeo 1).symm (0, 0) = (0, 0) :=
    (H_gr.homeo 1).symm_apply_eq.mpr (hHgr_S 1 0).symm
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    ((H_gr.homeo 1).symm.continuous.continuousAt (x := ((0, 0) : Euc 2 × Euc 2))) δ_nbhd hδnb_pos
  let R₂ : ℝ := min R (δ₁ / 2)
  have hR₂_pos : 0 < R₂ := lt_min hR (by positivity)
  have hΦ'0 : H_gr.homeo 1 (Φ (0, 0)) = (0, 0) := by rw [hΦ0, hHgr_S 1 0]
  obtain ⟨H_al, r₀, sx, sy, hr₀_pos, hr₀_R₂, hHal_out, hHal_T, hHal_zero, hHal_act⟩ :=
    exists_compact_local_diffeo_align_isotopy_4d (fun p => H_gr.homeo 1 (Φ p)) hΦ'0 L'
      hcomp_strict hrT_pos hcomp_T hR₂_pos
  let H_loc : GlobalIsotopy (Euc 2 × Euc 2) := H_al.comp H_gr
  refine ⟨H_loc, r₀, sx, sy, hr₀_pos, hr₀_R₂.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)),
    ?_, ?_, ?_, ?_⟩
  · intro t p hp
    simp only [H_loc, GlobalIsotopy.comp_apply]
    rw [hHgr_out t p hp]
    refine hHal_out t p ?_
    rcases hp with h1 | h2
    · exact Or.inl ((min_le_left _ _).trans h1)
    · exact Or.inr ((min_le_left _ _).trans h2)
  · intro t
    simp only [H_loc, GlobalIsotopy.comp_apply, hHgr_S t 0, hHal_zero t]
  · intro q hq hq1
    rcases hq with ⟨p, hpT, rfl⟩
    change (H_al.homeo 1 (H_gr.homeo 1 p)).1 = 0 at hq1
    -- Split by whether `H_gr.homeo 1 p` is outside `{‖u‖ < R₂ ∧ ‖v‖ < R₂}` or inside!
    by_cases hout : R₂ ≤ ‖(H_gr.homeo 1 p).1‖ ∨ R₂ ≤ ‖(H_gr.homeo 1 p).2‖
    · simp only [H_loc, GlobalIsotopy.comp_apply]
      have hfix : H_al.homeo 1 (H_gr.homeo 1 p) = H_gr.homeo 1 p := hHal_out 1 _ hout
      rw [hfix] at hq1 ⊢
      have hp1 : p.1 = 0 := by rwa [hHgr_fst 1 p] at hq1
      have hp0 : p = (0, 0) := hT_inter_S p hpT hp1
      rw [hp0, hHgr_S 1 0]
    · push Not at hout
      have hnorm_lt : ‖H_gr.homeo 1 p‖ < δ₁ := by
        have hle : R₂ ≤ δ₁ / 2 := min_le_right _ _
        have hm : ‖H_gr.homeo 1 p‖ < R₂ := max_lt hout.1 hout.2
        linarith only [hm, hle, hδ₁_pos]
      have hp_small : ‖p‖ < δ_nbhd := by
        have hdist : dist (H_gr.homeo 1 p) (0, 0) < δ₁ := by
          rwa [show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right]
        have h1 := hδ₁ hdist
        rw [(H_gr.homeo 1).symm_apply_apply, hHgr_inv0,
          show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right] at h1
        exact h1
      obtain ⟨x, hx_le, hΦx⟩ := hT_loc p hpT hp_small
      have hgr_snd : (H_gr.homeo 1 p).2 = 0 := by rw [← hΦx]; exact hcomp_T x hx_le
      have hal_snd : (H_al.homeo 1 (H_gr.homeo 1 p)).2 = 0 := (hHal_T 1 _).mpr hgr_snd
      exact Prod.ext hq1 hal_snd
  · intro x y hx hy
    simp only [H_loc, GlobalIsotopy.comp_apply]
    exact hHal_act x y hx hy

end Part2C1TransverseAlignment4D

/-! ## Part 3 — Locally Finite Chart & Radial Tube Isotopies, 4D Invariance of Domain Helpers,
and Exact Closed-Form L-Corner External Collar -/

section Part3LocallyFiniteIsotopiesAndLCollar

/-- Standard Euclidean equivalence `Euc 2 × Euc 2 ≃ₜ Euc4` for applying 4D Invariance of Domain. -/
def euc2ProdEuc2HomeoEuc4 : (Euc 2 × Euc 2) ≃ₜ Euc4 where
  toFun p := WithLp.toLp 2 ![p.1 0, p.1 1, p.2 0, p.2 1]
  invFun x := (WithLp.toLp 2 ![x 0, x 1], WithLp.toLp 2 ![x 2, x 3])
  left_inv p := Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  right_inv x := by ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_snd
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_snd
  continuous_invFun := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    · fin_cases i
      · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0
      · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1
    · fin_cases i
      · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2
      · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3

/-- **4D Invariance of Domain for `Euc 2 × Euc 2` Open Sets in Any 4-Manifold**:
Any continuous injective map `f : U → M` from an open subset `U ⊆ Euc 2 × Euc 2` into a
`ChartedSpace Euc4 M` has open range `IsOpen (Set.range f)`! -/
theorem isOpen_range_of_continuous_injective_euc2Prod_4d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M]
    {U : Set (Euc 2 × Euc 2)} (hU : IsOpen U) {f : U → M}
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsOpen (Set.range f) := by
  let V : Set Euc4 := euc2ProdEuc2HomeoEuc4.symm ⁻¹' U
  have hV_open : IsOpen V := hU.preimage euc2ProdEuc2HomeoEuc4.symm.continuous
  let g : V → M := fun x => f ⟨euc2ProdEuc2HomeoEuc4.symm x.1, x.2⟩
  have hg_cont : Continuous g :=
    hf_cont.comp ((euc2ProdEuc2HomeoEuc4.symm.continuous.comp continuous_subtype_val).subtype_mk _)
  have hg_inj : Function.Injective g := fun x y hEq => by
    have h1 := hf_inj hEq
    exact Subtype.ext (euc2ProdEuc2HomeoEuc4.symm.injective (congrArg Subtype.val h1))
  have hrange : Set.range f = Set.range g := by
    ext m; constructor
    · rintro ⟨⟨p, hp⟩, rfl⟩
      refine ⟨⟨euc2ProdEuc2HomeoEuc4 p, by
        change euc2ProdEuc2HomeoEuc4.symm (euc2ProdEuc2HomeoEuc4 p) ∈ U
        rwa [euc2ProdEuc2HomeoEuc4.symm_apply_apply]⟩, ?_⟩
      change f ⟨euc2ProdEuc2HomeoEuc4.symm (euc2ProdEuc2HomeoEuc4 p), _⟩ = f ⟨p, hp⟩
      congr 1; exact Subtype.ext (euc2ProdEuc2HomeoEuc4.symm_apply_apply p)
    · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
  rw [hrange]
  exact isOpen_range_of_continuous_injective_manifold hV_open hg_cont hg_inj

/-- **4D Invariance of Domain for Open `Q4Int` Embeddings into Any 4-Manifold**:
Any continuous injective map `f : Q4 → M` into a `ChartedSpace Euc4 M` automatically maps
`Q4Int` onto an open subset of `M`! -/
theorem isOpen_image_Q4Int_of_continuous_injective_4d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M]
    (f : Q4 → M) (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsOpen (f '' {w : Q4 | w.1 ∈ Q4Int}) := by
  let g : Q4Int → M := fun w => f ⟨w.1, show supNorm4 w.1 ≤ 1 from le_of_lt w.2⟩
  have hg_cont : Continuous g :=
    hf_cont.comp (continuous_subtype_val.subtype_mk _)
  have hg_inj : Function.Injective g := fun x y hEq =>
    Subtype.ext (congrArg (fun z : Q4 => z.1) (hf_inj hEq))
  have hrange : f '' {w : Q4 | w.1 ∈ Q4Int} = Set.range g := by
    ext m; constructor
    · rintro ⟨⟨w, hw⟩, hInt, rfl⟩; exact ⟨⟨w, hInt⟩, rfl⟩
    · rintro ⟨⟨w, hInt⟩, rfl⟩; exact ⟨⟨w, show supNorm4 w ≤ 1 from le_of_lt hInt⟩, hInt, rfl⟩
  rw [hrange]
  exact isOpen_range_of_continuous_injective_euc2Prod_4d isOpen_Q4Int hg_cont hg_inj

/-- **4D Invariance of Domain for Open `S² × B²(0, 1)` Tubes in Any 4-Manifold**:
Any continuous injective map `β : unitSphere 3 × unitDisk 2 → M` into a `ChartedSpace Euc4 M`
automatically has open interior tube `β '' (univ ×ˢ {y | ‖y.1‖ < 1})`! -/
theorem isOpen_openSphereTube_of_continuous_injective_4d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M]
    (β : unitSphere 3 × unitDisk 2 → M)
    (hβ_cont : Continuous β) (hβ_inj : Function.Injective β) :
    IsOpen (β '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ < 1})) := by
  rw [isOpen_iff_mem_nhds]
  rintro m ⟨⟨θ₀, y₀⟩, ⟨_, hy₀⟩, rfl⟩
  -- Rotate `θ₀` smoothly to `northPoleU3`, then apply `gnomonicN` on `Metric.ball 0 1`!
  let R : unitSphere 3 ≃ₜ unitSphere 3 := householder3Sphere northPoleU3 θ₀
  let U : Set (Euc 2 × Euc 2) := Metric.ball (0 : Euc 2) 1 ×ˢ Metric.ball (0 : Euc 2) 1
  have hU_open : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  let f : U → M := fun p => β (R (gnomonicN p.1.1), ⟨p.1.2, Metric.ball_subset_closedBall p.2.2⟩)
  have hf_cont : Continuous f :=
    hβ_cont.comp ((R.continuous.comp (continuous_gnomonicN.comp (continuous_fst.comp continuous_subtype_val))).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  have hf_inj : Function.Injective f := fun p₁ p₂ hEq => by
    have h1 := hβ_inj hEq
    have h2 : p₁.1.1 = p₂.1.1 := gnomonicN_inj (R.injective (congrArg Prod.fst h1))
    have h3 : p₁.1.2 = p₂.1.2 := congrArg (fun q : unitSphere 3 × unitDisk 2 => q.2.1) h1
    exact Subtype.ext (Prod.ext h2 h3)
  have hO_open : IsOpen (Set.range f) :=
    isOpen_range_of_continuous_injective_euc2Prod_4d hU_open hf_cont hf_inj
  have hmem_O : β (θ₀, y₀) ∈ Set.range f := by
    have hpU : ((0 : Euc 2), y₀.1) ∈ U := ⟨Metric.mem_ball_self zero_lt_one, by
      rwa [Metric.mem_ball, dist_zero_right]⟩
    refine ⟨⟨(0, y₀.1), hpU⟩, ?_⟩
    change β (R (gnomonicN 0), ⟨y₀.1, _⟩) = β (θ₀, y₀)
    have hR0 : R (gnomonicN 0) = θ₀ := by
      rw [gnomonicN_zero]; apply Subtype.ext; exact householder3_apply_left northPoleU3 θ₀
    rw [hR0]
  have hsub : Set.range f ⊆ β '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ < 1}) := by
    rintro _ ⟨⟨⟨u, v⟩, ⟨_, hv⟩⟩, rfl⟩
    refine ⟨(R (gnomonicN u), ⟨v, Metric.ball_subset_closedBall hv⟩), ⟨mem_univ _, ?_⟩, rfl⟩
    simpa [Metric.mem_ball, dist_zero_right] using hv
  exact Filter.mem_of_superset (hO_open.mem_nhds hmem_O) hsub

/-- **Simultaneous Locally Finite Pointwise Radial Tube Isotopy (`exists_simultaneous_disk_radial_isotopy`)**:
Upgrades `diskRadialShrinkIsotopy` to ANY locally finite, pairwise disjoint family of embeddings
`β : ι → unitSphere 3 × unitDisk 2 → M` into a Hausdorff 4-manifold `M`, returning a SINGLE
`G : GlobalIsotopy M` fixing outside `⋃ i, β i '' (univ ×ˢ {‖y‖ < 1})` and acting **POINTWISE**
on every tube `β i (θ, y)` by `diskRadialShrinkIsotopy` (in particular, exact linear scalar
multiplication `y ↦ (r₂ i / r₁ i) • y` on `{‖y‖ ≤ r₁ i}`)! -/
theorem exists_simultaneous_disk_radial_isotopy
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
    (β : ι → unitSphere 3 × unitDisk 2 → M)
    (hβ_cont : ∀ i, Continuous (β i))
    (hβ_inj : ∀ i, Function.Injective (β i))
    (hβ_disj : Pairwise (Disjoint on fun i => Set.range (β i)))
    (hβ_lf : LocallyFinite (fun i => Set.range (β i)))
    (r₁ r₂ : ι → ℝ)
    (hr₁0 : ∀ i, 0 < r₁ i) (hr₁1 : ∀ i, r₁ i < 1)
    (hr₂0 : ∀ i, 0 < r₂ i) (hr₂1 : ∀ i, r₂ i < 1) :
    ∃ G : GlobalIsotopy M,
      (∀ (t : unitInterval) (m : M),
        m ∉ (⋃ i, β i '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ < 1})) → G.homeo t m = m) ∧
      (∀ (i : ι) (t : unitInterval) (θ : unitSphere 3) (y : unitDisk 2),
        G.homeo t (β i (θ, y)) =
          β i (θ, (diskRadialShrinkIsotopy (hr₁0 i) (hr₁1 i) (hr₂0 i) (hr₂1 i)).homeo t y)) ∧
      (∀ (i : ι) (θ : unitSphere 3) (y : unitDisk 2) (hy : ‖y.1‖ ≤ r₁ i),
        G.homeo 1 (β i (θ, y)) =
          β i (θ, ⟨(r₂ i / r₁ i) • y.1, by
            change (r₂ i / r₁ i) • y.1 ∈ Metric.closedBall (0 : Euc 2) 1
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos (hr₂0 i) (hr₁0 i))]
            have hle : (r₂ i / r₁ i) * ‖y.1‖ ≤ r₂ i := by
              calc (r₂ i / r₁ i) * ‖y.1‖ ≤ (r₂ i / r₁ i) * r₁ i :=
                    mul_le_mul_of_nonneg_left hy (div_nonneg (hr₂0 i).le (hr₁0 i).le)
                _ = r₂ i := div_mul_cancel₀ _ (hr₁0 i).ne'
            linarith [hr₂1 i]⟩)) := by
  classical
  have _ : CompactSpace (unitSphere 3) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have _ : CompactSpace (unitDisk 2) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K : ι → Set M := fun i => Set.range (β i)
  let U : ι → Set M := fun i => β i '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ < 1})
  have hU_open : ∀ i, IsOpen (U i) := fun i =>
    isOpen_openSphereTube_of_continuous_injective_4d (β i) (hβ_cont i) (hβ_inj i)
  have hK_cl : ∀ i, IsClosed (K i) := fun i => (isCompact_range (hβ_cont i)).isClosed
  have hUK : ∀ i, U i ⊆ K i := fun i _ ⟨p, _, hp⟩ => ⟨p, hp⟩
  obtain ⟨eK, heK_apply⟩ :
      ∃ eK : ∀ i, (unitSphere 3 × unitDisk 2) ≃ₜ K i, ∀ i p, (eK i p).1 = β i p :=
    ⟨fun i => Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofInjective (β i) (hβ_inj i))
        (continuous_induced_rng.mpr (hβ_cont i)),
      fun _ _ => rfl⟩
  obtain ⟨iso, hiso_eq⟩ :
      ∃ iso : ι → GlobalIsotopy (unitDisk 2),
        ∀ i, iso i = diskRadialShrinkIsotopy (hr₁0 i) (hr₁1 i) (hr₂0 i) (hr₂1 i) :=
    ⟨fun i => diskRadialShrinkIsotopy (hr₁0 i) (hr₁1 i) (hr₂0 i) (hr₂1 i), fun _ => rfl⟩
  have heK_symm : ∀ i p (hm : β i p ∈ K i), (eK i).symm ⟨β i p, hm⟩ = p := fun i p hm => by
    have hsub : (⟨β i p, hm⟩ : K i) = eK i p := Subtype.ext (heK_apply i p).symm
    rw [hsub, (eK i).symm_apply_apply]
  let fwd : unitInterval × M → M := fun p =>
    if h : ∃ i, p.2 ∈ K i then
      let i := h.choose
      let q := (eK i).symm ⟨p.2, h.choose_spec⟩
      β i (q.1, (iso i).homeo p.1 q.2)
    else p.2
  let bwd : unitInterval × M → M := fun p =>
    if h : ∃ i, p.2 ∈ K i then
      let i := h.choose
      let q := (eK i).symm ⟨p.2, h.choose_spec⟩
      β i (q.1, ((iso i).homeo p.1).symm q.2)
    else p.2
  have huniq : ∀ (i : ι) (m : M) (hm : m ∈ K i) (h : ∃ k, m ∈ K k), h.choose = i := fun i m hm h => by
    by_contra hne
    exact Set.disjoint_left.mp (hβ_disj hne) h.choose_spec hm
  have hfwd_β : ∀ i t θ y, fwd (t, β i (θ, y)) = β i (θ, (iso i).homeo t y) := fun i t θ y => by
    have hm : β i (θ, y) ∈ K i := ⟨(θ, y), rfl⟩
    dsimp only [fwd]; rw [dite_eq_left ⟨i, hm⟩]
    have hstep : ∀ j (hmj : β i (θ, y) ∈ K j), j = i →
        β j (((eK j).symm ⟨β i (θ, y), hmj⟩).1, (iso j).homeo t ((eK j).symm ⟨β i (θ, y), hmj⟩).2) =
          β i (θ, (iso i).homeo t y) := by
      rintro j hmj rfl
      rw [heK_symm j (θ, y) hmj]
    exact hstep _ _ (huniq i _ hm _)
  have hbwd_β : ∀ i t θ y, bwd (t, β i (θ, y)) = β i (θ, ((iso i).homeo t).symm y) := fun i t θ y => by
    have hm : β i (θ, y) ∈ K i := ⟨(θ, y), rfl⟩
    dsimp only [bwd]; rw [dite_eq_left ⟨i, hm⟩]
    have hstep : ∀ j (hmj : β i (θ, y) ∈ K j), j = i →
        β j (((eK j).symm ⟨β i (θ, y), hmj⟩).1, ((iso j).homeo t).symm ((eK j).symm ⟨β i (θ, y), hmj⟩).2) =
          β i (θ, ((iso i).homeo t).symm y) := by
      rintro j hmj rfl
      rw [heK_symm j (θ, y) hmj]
    exact hstep _ _ (huniq i _ hm _)
  have hfwd_out : ∀ t m, m ∉ (⋃ i, U i) → fwd (t, m) = m := fun t m hm => by
    by_cases h : ∃ i, m ∈ K i
    · rcases h with ⟨i, ⟨θ, y⟩, rfl⟩
      rw [hfwd_β, hiso_eq i]
      have hy1 : ‖y.1‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp y.2)
          (not_lt.mp fun hlt => hm (mem_iUnion.mpr ⟨i, (θ, y), ⟨mem_univ _, hlt⟩, rfl⟩))
      rw [diskRadialShrinkIsotopy_fix_sphere (hr₁0 i) (hr₁1 i) (hr₂0 i) (hr₂1 i) t y hy1]
    · dsimp only [fwd]; rw [dite_eq_right h]
  have hbwd_out : ∀ t m, m ∉ (⋃ i, U i) → bwd (t, m) = m := fun t m hm => by
    by_cases h : ∃ i, m ∈ K i
    · rcases h with ⟨i, ⟨θ, y⟩, rfl⟩
      rw [hbwd_β, hiso_eq i]
      have hy1 : ‖y.1‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp y.2)
          (not_lt.mp fun hlt => hm (mem_iUnion.mpr ⟨i, (θ, y), ⟨mem_univ _, hlt⟩, rfl⟩))
      have hfix : ((diskRadialShrinkIsotopy (hr₁0 i) (hr₁1 i) (hr₂0 i) (hr₂1 i)).homeo t).symm y = y :=
        ((diskRadialShrinkIsotopy (hr₁0 i) (hr₁1 i) (hr₂0 i) (hr₂1 i)).homeo t).symm_apply_eq.mpr
          (diskRadialShrinkIsotopy_fix_sphere (hr₁0 i) (hr₁1 i) (hr₂0 i) (hr₂1 i) t y hy1).symm
      rw [hfix]
    · dsimp only [bwd]; rw [dite_eq_right h]
  have hcont_fn : ∀ (F : unitInterval × M → M),
      (∀ t m, m ∉ (⋃ i, U i) → F (t, m) = m) →
      (∀ i, ContinuousOn F (Set.univ ×ˢ K i)) → Continuous F := fun F hF_out hF_K => by
    let C₀ : Set (unitInterval × M) := Set.univ ×ˢ (⋃ i, U i)ᶜ
    let Ci : ι → Set (unitInterval × M) := fun i => Set.univ ×ˢ K i
    have hC₀_cl : IsClosed C₀ := isClosed_univ.prod (isOpen_iUnion hU_open).isClosed_compl
    have hCi_cl : ∀ i, IsClosed (Ci i) := fun i => isClosed_univ.prod (hK_cl i)
    have hCi_lf : LocallyFinite Ci := fun p => by
      obtain ⟨V, hVnhds, hVfin⟩ := hβ_lf p.2
      refine ⟨Set.univ ×ˢ V, prod_mem_nhds Filter.univ_mem hVnhds, hVfin.subset fun i hi => ?_⟩
      rcases hi with ⟨q, ⟨_, hqK⟩, ⟨_, hqV⟩⟩; exact ⟨q.2, hqK, hqV⟩
    have hc₀ : ContinuousOn F C₀ := continuous_snd.continuousOn.congr fun p hp => hF_out p.1 p.2 hp.2
    rw [continuous_iff_isClosed]
    intro S hS
    have hEq : F ⁻¹' S = (C₀ ∩ F ⁻¹' S) ∪ ⋃ i, (Ci i ∩ F ⁻¹' S) := by
      ext ⟨t, m⟩
      simp only [mem_union, mem_iUnion, mem_inter_iff, mem_preimage, C₀, Ci, mem_prod, mem_univ,
        true_and, mem_compl_iff]
      constructor
      · intro hs
        by_cases h : m ∈ ⋃ i, U i
        · rcases mem_iUnion.mp h with ⟨i, hi⟩; exact Or.inr ⟨i, hUK i hi, hs⟩
        · exact Or.inl ⟨by simpa [mem_iUnion] using h, hs⟩
      · rintro (⟨_, hs⟩ | ⟨_, _, hs⟩) <;> exact hs
    rw [hEq]
    exact (hc₀.preimage_isClosed_of_isClosed hC₀_cl hS).union
      ((hCi_lf.subset fun _ => inter_subset_left).isClosed_iUnion fun i =>
        (hF_K i).preimage_isClosed_of_isClosed (hCi_cl i) hS)
  have hcont_fwd : Continuous fwd := hcont_fn fwd hfwd_out fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : ((Set.univ ×ˢ K i).domRestrict fwd) = fun q : (Set.univ ×ˢ K i : Set (unitInterval × M)) =>
        β i (((eK i).symm ⟨q.1.2, q.2.2⟩).1, (iso i).homeo q.1.1 ((eK i).symm ⟨q.1.2, q.2.2⟩).2) := by
      funext q
      change fwd (q.1.1, q.1.2) = _
      rcases q.2.2 with ⟨⟨θ, y⟩, hEq⟩
      have hq_eq : (eK i).symm ⟨q.1.2, q.2.2⟩ = (θ, y) := by
        have : (⟨q.1.2, q.2.2⟩ : K i) = eK i (θ, y) := Subtype.ext (hEq.symm.trans (heK_apply i (θ, y)).symm)
        rw [this, (eK i).symm_apply_apply]
      rw [hq_eq, ← hEq, hfwd_β]
    rw [hfun]
    have hz : Continuous (fun q : (Set.univ ×ˢ K i : Set (unitInterval × M)) => (eK i).symm ⟨q.1.2, q.2.2⟩) :=
      (eK i).symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact (hβ_cont i).comp ((continuous_fst.comp hz).prodMk
      ((iso i).continuous_fwd.comp ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_snd.comp hz))))
  have hcont_bwd : Continuous bwd := hcont_fn bwd hbwd_out fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : ((Set.univ ×ˢ K i).domRestrict bwd) = fun q : (Set.univ ×ˢ K i : Set (unitInterval × M)) =>
        β i (((eK i).symm ⟨q.1.2, q.2.2⟩).1, ((iso i).homeo q.1.1).symm ((eK i).symm ⟨q.1.2, q.2.2⟩).2) := by
      funext q
      change bwd (q.1.1, q.1.2) = _
      rcases q.2.2 with ⟨⟨θ, y⟩, hEq⟩
      have hq_eq : (eK i).symm ⟨q.1.2, q.2.2⟩ = (θ, y) := by
        have : (⟨q.1.2, q.2.2⟩ : K i) = eK i (θ, y) := Subtype.ext (hEq.symm.trans (heK_apply i (θ, y)).symm)
        rw [this, (eK i).symm_apply_apply]
      rw [hq_eq, ← hEq, hbwd_β]
    rw [hfun]
    have hz : Continuous (fun q : (Set.univ ×ˢ K i : Set (unitInterval × M)) => (eK i).symm ⟨q.1.2, q.2.2⟩) :=
      (eK i).symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact (hβ_cont i).comp ((continuous_fst.comp hz).prodMk
      ((iso i).continuous_bwd.comp ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_snd.comp hz))))
  let G : GlobalIsotopy M :=
    { homeo := fun t =>
        { toFun := fun m => fwd (t, m)
          invFun := fun m => bwd (t, m)
          left_inv := fun m => by
            dsimp only
            by_cases h : ∃ i, m ∈ K i
            · rcases h with ⟨i, ⟨θ, y⟩, rfl⟩
              rw [hfwd_β, hbwd_β, ((iso i).homeo t).symm_apply_apply]
            · have hnotU : m ∉ ⋃ i, U i := fun hu => by
                rcases mem_iUnion.mp hu with ⟨i, hi⟩; exact h ⟨i, hUK i hi⟩
              rw [hfwd_out t m hnotU, hbwd_out t m hnotU]
          right_inv := fun m => by
            dsimp only
            by_cases h : ∃ i, m ∈ K i
            · rcases h with ⟨i, ⟨θ, y⟩, rfl⟩
              rw [hbwd_β, hfwd_β, ((iso i).homeo t).apply_symm_apply]
            · have hnotU : m ∉ ⋃ i, U i := fun hu => by
                rcases mem_iUnion.mp hu with ⟨i, hi⟩; exact h ⟨i, hUK i hi⟩
              rw [hbwd_out t m hnotU, hfwd_out t m hnotU]
          continuous_toFun := hcont_fwd.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hcont_bwd.comp (continuous_const.prodMk continuous_id) }
      homeo_zero := Homeomorph.ext fun m => by
        by_cases h : ∃ i, m ∈ K i
        · rcases h with ⟨i, ⟨θ, y⟩, rfl⟩
          change fwd (0, β i (θ, y)) = β i (θ, y)
          rw [hfwd_β, (iso i).homeo_zero]; rfl
        · change fwd (0, m) = m; dsimp only [fwd]; rw [dite_eq_right h]
      continuous_fwd := hcont_fwd
      continuous_bwd := hcont_bwd }
  refine ⟨G, hfwd_out, fun i t θ y => by change fwd (t, β i (θ, y)) = _; rw [hfwd_β, hiso_eq i],
    fun i θ y hy => ?_⟩
  change fwd (1, β i (θ, y)) = _
  rw [hfwd_β, hiso_eq i]
  congr 2; apply Subtype.ext
  change radRatio (r₁ i) ((1 - (1 : ℝ)) * r₁ i + (1 : ℝ) * r₂ i) ‖y.1‖ • y.1 = (r₂ i / r₁ i) • y.1
  rw [show (1 - (1 : ℝ)) * r₁ i + (1 : ℝ) * r₂ i = r₂ i by ring]
  unfold radRatio
  rw [ite_eq_left hy]

/-- **Simultaneous Locally Finite Chart-Supported Isotopy Lifting on a 4-Manifold
(`exists_simultaneous_euc4_chart_isotopy`)**:
Given pairwise disjoint, locally finite closed box embeddings `φ i : closedBall 0 (R i) × closedBall 0 (R i) → M`
into a Hausdorff 4-manifold `M` and compactly supported `H_loc i : GlobalIsotopy (Euc 2 × Euc 2)`
fixing `{R i ≤ ‖p.1‖ ∨ R i ≤ ‖p.2‖}` pointwise, pastes all `H_loc i` into a SINGLE `H : GlobalIsotopy M`! -/
theorem exists_simultaneous_euc4_chart_isotopy
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
    (R : ι → ℝ) (_hR : ∀ i, 0 < R i)
    (φ : ∀ i, (Metric.closedBall (0 : Euc 2) (R i) × Metric.closedBall (0 : Euc 2) (R i)) → M)
    (hφ_cont : ∀ i, Continuous (φ i))
    (hφ_inj : ∀ i, Function.Injective (φ i))
    (hφ_disj : Pairwise (Disjoint on fun i => Set.range (φ i)))
    (hφ_lf : LocallyFinite (fun i => Set.range (φ i)))
    (H_loc : ι → GlobalIsotopy (Euc 2 × Euc 2))
    (hH_out : ∀ i t (p : Euc 2 × Euc 2), (R i ≤ ‖p.1‖ ∨ R i ≤ ‖p.2‖) → (H_loc i).homeo t p = p) :
    ∃ H : GlobalIsotopy M,
      (∀ t m, m ∉ (⋃ i, φ i '' {q | ‖q.1.1‖ < R i ∧ ‖q.2.1‖ < R i}) → H.homeo t m = m) ∧
      (∀ i t (q : Metric.closedBall (0 : Euc 2) (R i) × Metric.closedBall (0 : Euc 2) (R i)),
        ∃ (h1 : ‖((H_loc i).homeo t (q.1.1, q.2.1)).1‖ ≤ R i)
          (h2 : ‖((H_loc i).homeo t (q.1.1, q.2.1)).2‖ ≤ R i),
          H.homeo t (φ i q) =
            φ i (⟨((H_loc i).homeo t (q.1.1, q.2.1)).1, mem_closedBall_zero_iff.mpr h1⟩,
                 ⟨((H_loc i).homeo t (q.1.1, q.2.1)).2, mem_closedBall_zero_iff.mpr h2⟩)) := by
  classical
  let Box : ι → Set (Euc 2 × Euc 2) := fun i =>
    Metric.closedBall (0 : Euc 2) (R i) ×ˢ Metric.closedBall (0 : Euc 2) (R i)
  let OBox : ι → Set (Euc 2 × Euc 2) := fun i =>
    Metric.ball (0 : Euc 2) (R i) ×ˢ Metric.ball (0 : Euc 2) (R i)
  have hH_maps : ∀ i t (p : Euc 2 × Euc 2), p ∈ Box i ↔ (H_loc i).homeo t p ∈ Box i := fun i t p => by
    have hnot : ∀ q : Euc 2 × Euc 2, q ∉ Box i → (H_loc i).homeo t q = q := fun q hq => by
      refine hH_out i t q ?_
      simp only [Box, mem_prod, mem_closedBall_zero_iff, not_and_or, not_le] at hq
      rcases hq with h1 | h2
      · exact Or.inl h1.le
      · exact Or.inr h2.le
    constructor
    · intro hp; by_contra hnotB
      have hback := hnot ((H_loc i).homeo t p) hnotB
      exact hnotB ((((H_loc i).homeo t).injective hback).symm ▸ hp)
    · intro hp; by_contra hnotB
      rw [hnot p hnotB] at hp; exact hnotB hp
  have hH_symm_maps : ∀ i t (p : Euc 2 × Euc 2), p ∈ Box i → ((H_loc i).homeo t).symm p ∈ Box i := fun i t p hp => by
    rw [hH_maps i t, ((H_loc i).homeo t).apply_symm_apply]; exact hp
  have hH_symm_out : ∀ i t (p : Euc 2 × Euc 2), (R i ≤ ‖p.1‖ ∨ R i ≤ ‖p.2‖) → ((H_loc i).homeo t).symm p = p :=
    fun i t p hp => ((H_loc i).homeo t).symm_apply_eq.mpr (hH_out i t p hp).symm
  let K : ι → Set M := fun i => Set.range (φ i)
  let U : ι → Set M := fun i => φ i '' {q | ‖q.1.1‖ < R i ∧ ‖q.2.1‖ < R i}
  have hcomp_B : ∀ i, CompactSpace (Metric.closedBall (0 : Euc 2) (R i) × Metric.closedBall (0 : Euc 2) (R i)) := fun i => by
    have _ : CompactSpace (Metric.closedBall (0 : Euc 2) (R i)) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 (R i))
    infer_instance
  have hK_cl : ∀ i, IsClosed (K i) := fun i => by
    have _ := hcomp_B i
    exact (isCompact_range (hφ_cont i)).isClosed
  have hU_open : ∀ i, IsOpen (U i) := fun i => by
    have hO : IsOpen (OBox i) := Metric.isOpen_ball.prod Metric.isOpen_ball
    let g : OBox i → M := fun p => φ i (⟨p.1.1, Metric.ball_subset_closedBall p.2.1⟩,
      ⟨p.1.2, Metric.ball_subset_closedBall p.2.2⟩)
    have hg_cont : Continuous g := (hφ_cont i).comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    have hg_inj : Function.Injective g := fun x y hEq => by
      have h1 := hφ_inj i hEq
      exact Subtype.ext (Prod.ext (congrArg (fun z => z.1.1) h1) (congrArg (fun z => z.2.1) h1))
    have hEq : U i = Set.range g := by
      ext m; constructor
      · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, ⟨hxlt, hylt⟩, rfl⟩
        exact ⟨⟨(x, y), Metric.mem_ball.mpr (by simpa [dist_zero_right] using hxlt),
          Metric.mem_ball.mpr (by simpa [dist_zero_right] using hylt)⟩, rfl⟩
      · rintro ⟨⟨⟨x, y⟩, ⟨hx, hy⟩⟩, rfl⟩
        exact ⟨(⟨x, Metric.ball_subset_closedBall hx⟩, ⟨y, Metric.ball_subset_closedBall hy⟩),
          ⟨by simpa [Metric.mem_ball, dist_zero_right] using hx,
           by simpa [Metric.mem_ball, dist_zero_right] using hy⟩, rfl⟩
    rw [hEq]
    exact isOpen_range_of_continuous_injective_euc2Prod_4d hO hg_cont hg_inj
  have hUK : ∀ i, U i ⊆ K i := fun i _ ⟨q, _, hq⟩ => ⟨q, hq⟩
  let eK : ∀ i, (Metric.closedBall (0 : Euc 2) (R i) × Metric.closedBall (0 : Euc 2) (R i)) ≃ₜ K i := fun i => by
    have _ := hcomp_B i
    exact Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofInjective (φ i) (hφ_inj i))
      (continuous_induced_rng.mpr (hφ_cont i))
  let actFwd : ∀ i, unitInterval → (Metric.closedBall (0 : Euc 2) (R i) × Metric.closedBall (0 : Euc 2) (R i)) →
      (Metric.closedBall (0 : Euc 2) (R i) × Metric.closedBall (0 : Euc 2) (R i)) := fun i t q =>
    let p' := (H_loc i).homeo t (q.1.1, q.2.1)
    have hp' : p' ∈ Box i := (hH_maps i t (q.1.1, q.2.1)).mp ⟨q.1.2, q.2.2⟩
    (⟨p'.1, hp'.1⟩, ⟨p'.2, hp'.2⟩)
  let actBwd : ∀ i, unitInterval → (Metric.closedBall (0 : Euc 2) (R i) × Metric.closedBall (0 : Euc 2) (R i)) →
      (Metric.closedBall (0 : Euc 2) (R i) × Metric.closedBall (0 : Euc 2) (R i)) := fun i t q =>
    let p' := ((H_loc i).homeo t).symm (q.1.1, q.2.1)
    have hp' : p' ∈ Box i := hH_symm_maps i t (q.1.1, q.2.1) ⟨q.1.2, q.2.2⟩
    (⟨p'.1, hp'.1⟩, ⟨p'.2, hp'.2⟩)
  let fwd : unitInterval × M → M := fun p =>
    if h : ∃ i, p.2 ∈ K i then
      let i := h.choose
      φ i (actFwd i p.1 ((eK i).symm ⟨p.2, h.choose_spec⟩))
    else p.2
  let bwd : unitInterval × M → M := fun p =>
    if h : ∃ i, p.2 ∈ K i then
      let i := h.choose
      φ i (actBwd i p.1 ((eK i).symm ⟨p.2, h.choose_spec⟩))
    else p.2
  have huniq : ∀ (i : ι) (m : M) (hm : m ∈ K i) (h : ∃ k, m ∈ K k), h.choose = i := fun i m hm h => by
    by_contra hne
    exact Set.disjoint_left.mp (hφ_disj hne) h.choose_spec hm
  have hfwd_φ : ∀ i t q, fwd (t, φ i q) = φ i (actFwd i t q) := fun i t q => by
    have hm : φ i q ∈ K i := ⟨q, rfl⟩
    dsimp only [fwd]; rw [dite_eq_left ⟨i, hm⟩]
    have hstep : ∀ j (hmj : φ i q ∈ K j), j = i →
        φ j (actFwd j t ((eK j).symm ⟨φ i q, hmj⟩)) = φ i (actFwd i t q) := by
      rintro j hmj rfl
      have hq : (eK j).symm ⟨φ j q, hmj⟩ = q := (eK j).symm_apply_apply q
      rw [hq]
    exact hstep _ _ (huniq i _ hm _)
  have hbwd_φ : ∀ i t q, bwd (t, φ i q) = φ i (actBwd i t q) := fun i t q => by
    have hm : φ i q ∈ K i := ⟨q, rfl⟩
    dsimp only [bwd]; rw [dite_eq_left ⟨i, hm⟩]
    have hstep : ∀ j (hmj : φ i q ∈ K j), j = i →
        φ j (actBwd j t ((eK j).symm ⟨φ i q, hmj⟩)) = φ i (actBwd i t q) := by
      rintro j hmj rfl
      have hq : (eK j).symm ⟨φ j q, hmj⟩ = q := (eK j).symm_apply_apply q
      rw [hq]
    exact hstep _ _ (huniq i _ hm _)
  have hfwd_out : ∀ t m, m ∉ (⋃ i, U i) → fwd (t, m) = m := fun t m hm => by
    by_cases h : ∃ i, m ∈ K i
    · rcases h with ⟨i, q, rfl⟩
      rw [hfwd_φ]
      have hout : R i ≤ ‖q.1.1‖ ∨ R i ≤ ‖q.2.1‖ := by
        by_contra hnot; push Not at hnot
        exact hm (mem_iUnion.mpr ⟨i, q, hnot, rfl⟩)
      congr 1
      have hfix : (H_loc i).homeo t (q.1.1, q.2.1) = (q.1.1, q.2.1) := hH_out i t _ hout
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hfix)) (Subtype.ext (congrArg Prod.snd hfix))
    · dsimp only [fwd]; rw [dite_eq_right h]
  have hbwd_out : ∀ t m, m ∉ (⋃ i, U i) → bwd (t, m) = m := fun t m hm => by
    by_cases h : ∃ i, m ∈ K i
    · rcases h with ⟨i, q, rfl⟩
      rw [hbwd_φ]
      have hout : R i ≤ ‖q.1.1‖ ∨ R i ≤ ‖q.2.1‖ := by
        by_contra hnot; push Not at hnot
        exact hm (mem_iUnion.mpr ⟨i, q, hnot, rfl⟩)
      congr 1
      have hfix : ((H_loc i).homeo t).symm (q.1.1, q.2.1) = (q.1.1, q.2.1) := hH_symm_out i t _ hout
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hfix)) (Subtype.ext (congrArg Prod.snd hfix))
    · dsimp only [bwd]; rw [dite_eq_right h]
  have hcont_fn : ∀ (F : unitInterval × M → M),
      (∀ t m, m ∉ (⋃ i, U i) → F (t, m) = m) →
      (∀ i, ContinuousOn F (Set.univ ×ˢ K i)) → Continuous F := fun F hF_out hF_K => by
    let C₀ : Set (unitInterval × M) := Set.univ ×ˢ (⋃ i, U i)ᶜ
    let Ci : ι → Set (unitInterval × M) := fun i => Set.univ ×ˢ K i
    have hC₀_cl : IsClosed C₀ := isClosed_univ.prod (isOpen_iUnion hU_open).isClosed_compl
    have hCi_cl : ∀ i, IsClosed (Ci i) := fun i => isClosed_univ.prod (hK_cl i)
    have hCi_lf : LocallyFinite Ci := fun p => by
      obtain ⟨V, hVnhds, hVfin⟩ := hφ_lf p.2
      refine ⟨Set.univ ×ˢ V, prod_mem_nhds Filter.univ_mem hVnhds, hVfin.subset fun i hi => ?_⟩
      rcases hi with ⟨q, ⟨_, hqK⟩, ⟨_, hqV⟩⟩; exact ⟨q.2, hqK, hqV⟩
    have hc₀ : ContinuousOn F C₀ := continuous_snd.continuousOn.congr fun p hp => hF_out p.1 p.2 hp.2
    rw [continuous_iff_isClosed]
    intro S hS
    have hEq : F ⁻¹' S = (C₀ ∩ F ⁻¹' S) ∪ ⋃ i, (Ci i ∩ F ⁻¹' S) := by
      ext ⟨t, m⟩
      simp only [mem_union, mem_iUnion, mem_inter_iff, mem_preimage, C₀, Ci, mem_prod, mem_univ,
        true_and, mem_compl_iff]
      constructor
      · intro hs
        by_cases h : m ∈ ⋃ i, U i
        · rcases mem_iUnion.mp h with ⟨i, hi⟩; exact Or.inr ⟨i, hUK i hi, hs⟩
        · exact Or.inl ⟨by simpa [mem_iUnion] using h, hs⟩
      · rintro (⟨_, hs⟩ | ⟨_, _, hs⟩) <;> exact hs
    rw [hEq]
    exact (hc₀.preimage_isClosed_of_isClosed hC₀_cl hS).union
      ((hCi_lf.subset fun _ => inter_subset_left).isClosed_iUnion fun i =>
        (hF_K i).preimage_isClosed_of_isClosed (hCi_cl i) hS)
  have hcont_fwd : Continuous fwd := hcont_fn fwd hfwd_out fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : ((Set.univ ×ˢ K i).domRestrict fwd) = fun q : (Set.univ ×ˢ K i : Set (unitInterval × M)) =>
        φ i (actFwd i q.1.1 ((eK i).symm ⟨q.1.2, q.2.2⟩)) := by
      funext q; change fwd (q.1.1, q.1.2) = _
      rcases q.2.2 with ⟨x, hEq⟩
      have hq_eq : (eK i).symm ⟨q.1.2, q.2.2⟩ = x := by
        have : (⟨q.1.2, q.2.2⟩ : K i) = eK i x := Subtype.ext hEq.symm
        rw [this, (eK i).symm_apply_apply]
      rw [hq_eq, ← hEq, hfwd_φ]
    rw [hfun]
    have hz : Continuous (fun q : (Set.univ ×ˢ K i : Set (unitInterval × M)) => (eK i).symm ⟨q.1.2, q.2.2⟩) :=
      (eK i).symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hp' : Continuous (fun q : (Set.univ ×ˢ K i : Set (unitInterval × M)) =>
        (H_loc i).homeo q.1.1 ((((eK i).symm ⟨q.1.2, q.2.2⟩).1).1, (((eK i).symm ⟨q.1.2, q.2.2⟩).2).1)) :=
      (H_loc i).continuous_fwd.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_fst.comp hz)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp hz))))
    exact (hφ_cont i).comp (((continuous_fst.comp hp').subtype_mk _).prodMk ((continuous_snd.comp hp').subtype_mk _))
  have hcont_bwd : Continuous bwd := hcont_fn bwd hbwd_out fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : ((Set.univ ×ˢ K i).domRestrict bwd) = fun q : (Set.univ ×ˢ K i : Set (unitInterval × M)) =>
        φ i (actBwd i q.1.1 ((eK i).symm ⟨q.1.2, q.2.2⟩)) := by
      funext q; change bwd (q.1.1, q.1.2) = _
      rcases q.2.2 with ⟨x, hEq⟩
      have hq_eq : (eK i).symm ⟨q.1.2, q.2.2⟩ = x := by
        have : (⟨q.1.2, q.2.2⟩ : K i) = eK i x := Subtype.ext hEq.symm
        rw [this, (eK i).symm_apply_apply]
      rw [hq_eq, ← hEq, hbwd_φ]
    rw [hfun]
    have hz : Continuous (fun q : (Set.univ ×ˢ K i : Set (unitInterval × M)) => (eK i).symm ⟨q.1.2, q.2.2⟩) :=
      (eK i).symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hp' : Continuous (fun q : (Set.univ ×ˢ K i : Set (unitInterval × M)) =>
        ((H_loc i).homeo q.1.1).symm ((((eK i).symm ⟨q.1.2, q.2.2⟩).1).1, (((eK i).symm ⟨q.1.2, q.2.2⟩).2).1)) :=
      (H_loc i).continuous_bwd.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_fst.comp hz)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp hz))))
    exact (hφ_cont i).comp (((continuous_fst.comp hp').subtype_mk _).prodMk ((continuous_snd.comp hp').subtype_mk _))
  let H : GlobalIsotopy M :=
    { homeo := fun t =>
        { toFun := fun m => fwd (t, m)
          invFun := fun m => bwd (t, m)
          left_inv := fun m => by
            dsimp only
            by_cases h : ∃ i, m ∈ K i
            · rcases h with ⟨i, q, rfl⟩
              rw [hfwd_φ, hbwd_φ]; congr 1
              have hinv := ((H_loc i).homeo t).symm_apply_apply (q.1.1, q.2.1)
              exact Prod.ext (Subtype.ext (congrArg Prod.fst hinv)) (Subtype.ext (congrArg Prod.snd hinv))
            · have hnotU : m ∉ ⋃ i, U i := fun hu => by
                rcases mem_iUnion.mp hu with ⟨i, hi⟩; exact h ⟨i, hUK i hi⟩
              rw [hfwd_out t m hnotU, hbwd_out t m hnotU]
          right_inv := fun m => by
            dsimp only
            by_cases h : ∃ i, m ∈ K i
            · rcases h with ⟨i, q, rfl⟩
              rw [hbwd_φ, hfwd_φ]; congr 1
              have hinv := ((H_loc i).homeo t).apply_symm_apply (q.1.1, q.2.1)
              exact Prod.ext (Subtype.ext (congrArg Prod.fst hinv)) (Subtype.ext (congrArg Prod.snd hinv))
            · have hnotU : m ∉ ⋃ i, U i := fun hu => by
                rcases mem_iUnion.mp hu with ⟨i, hi⟩; exact h ⟨i, hUK i hi⟩
              rw [hbwd_out t m hnotU, hfwd_out t m hnotU]
          continuous_toFun := hcont_fwd.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hcont_bwd.comp (continuous_const.prodMk continuous_id) }
      homeo_zero := Homeomorph.ext fun m => by
        by_cases h : ∃ i, m ∈ K i
        · rcases h with ⟨i, q, rfl⟩
          change fwd (0, φ i q) = φ i q
          rw [hfwd_φ]; congr 1
          have h0 : (H_loc i).homeo 0 (q.1.1, q.2.1) = (q.1.1, q.2.1) := by rw [(H_loc i).homeo_zero]; rfl
          exact Prod.ext (Subtype.ext (congrArg Prod.fst h0)) (Subtype.ext (congrArg Prod.snd h0))
        · change fwd (0, m) = m; dsimp only [fwd]; rw [dite_eq_right h]
      continuous_fwd := hcont_fwd
      continuous_bwd := hcont_bwd }
  refine ⟨H, hfwd_out, fun i t q => ?_⟩
  have hp' : (H_loc i).homeo t (q.1.1, q.2.1) ∈ Box i := (hH_maps i t (q.1.1, q.2.1)).mp ⟨q.1.2, q.2.2⟩
  exact ⟨mem_closedBall_zero_iff.mp hp'.1, mem_closedBall_zero_iff.mp hp'.2, hfwd_φ i t q⟩

/-! ### Exact Closed-Form L-Corner Collar Maps (`ψ_V`, `ψ_H`) for `OuterB4Att \ int(B4Att)` -/

/-- Vertical branch `(b, t) ↦ (1 + t, (1 - 2*t) * b + 3*t)` on `b ∈ [1, 3/2], t ∈ [0, 1/4]`. -/
def cornerCollarV (b t : ℝ) : ℝ × ℝ := (1 + t, (1 - 2 * t) * b + 3 * t)

/-- Horizontal branch `(a, t) ↦ ((1 - 2*t) * a + 3*t, 1 + t)` on `a ∈ [1, 3/2], t ∈ [0, 1/4]`. -/
def cornerCollarH (a t : ℝ) : ℝ × ℝ := ((1 - 2 * t) * a + 3 * t, 1 + t)

lemma cornerCollarV_bounds {b t : ℝ} (hb1 : 1 ≤ b) (hb32 : b ≤ 3 / 2) (ht0 : 0 ≤ t) (ht14 : t ≤ 1 / 4) :
    1 ≤ (cornerCollarV b t).1 ∧ (cornerCollarV b t).1 ≤ 5 / 4 ∧
    (cornerCollarV b t).1 ≤ (cornerCollarV b t).2 ∧ (cornerCollarV b t).2 ≤ 3 / 2 := by
  dsimp only [cornerCollarV]
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

lemma cornerCollarH_bounds {a t : ℝ} (ha1 : 1 ≤ a) (ha32 : a ≤ 3 / 2) (ht0 : 0 ≤ t) (ht14 : t ≤ 1 / 4) :
    1 ≤ (cornerCollarH a t).2 ∧ (cornerCollarH a t).2 ≤ 5 / 4 ∧
    (cornerCollarH a t).2 ≤ (cornerCollarH a t).1 ∧ (cornerCollarH a t).1 ≤ 3 / 2 := by
  dsimp only [cornerCollarH]
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

lemma cornerCollarV_inj {b₁ b₂ t₁ t₂ : ℝ} (ht14 : t₁ ≤ 1 / 4)
    (hEq : cornerCollarV b₁ t₁ = cornerCollarV b₂ t₂) : b₁ = b₂ ∧ t₁ = t₂ := by
  have h1 : 1 + t₁ = 1 + t₂ := congrArg Prod.fst hEq
  have ht : t₁ = t₂ := by linarith
  subst ht
  have h2 : (1 - 2 * t₁) * b₁ + 3 * t₁ = (1 - 2 * t₁) * b₂ + 3 * t₁ := congrArg Prod.snd hEq
  have hne : 1 - 2 * t₁ ≠ 0 := by linarith
  exact ⟨mul_left_cancel₀ hne (by linarith), rfl⟩

lemma cornerCollarH_inj {a₁ a₂ t₁ t₂ : ℝ} (ht14 : t₁ ≤ 1 / 4)
    (hEq : cornerCollarH a₁ t₁ = cornerCollarH a₂ t₂) : a₁ = a₂ ∧ t₁ = t₂ := by
  have h1 : 1 + t₁ = 1 + t₂ := congrArg Prod.snd hEq
  have ht : t₁ = t₂ := by linarith
  subst ht
  have h2 : (1 - 2 * t₁) * a₁ + 3 * t₁ = (1 - 2 * t₁) * a₂ + 3 * t₁ := congrArg Prod.fst hEq
  have hne : 1 - 2 * t₁ ≠ 0 := by linarith
  exact ⟨mul_left_cancel₀ hne (by linarith), rfl⟩

lemma cornerCollarV_eq_H_iff {b a t₁ t₂ : ℝ} (hb1 : 1 ≤ b) (ha1 : 1 ≤ a)
    (ht₁ : t₁ ≤ 1 / 4) (ht₂ : t₂ ≤ 1 / 4) :
    cornerCollarV b t₁ = cornerCollarH a t₂ ↔ b = 1 ∧ a = 1 ∧ t₁ = t₂ := by
  constructor
  · intro hEq
    have h1 : 1 + t₁ = (1 - 2 * t₂) * a + 3 * t₂ := congrArg Prod.fst hEq
    have h2 : (1 - 2 * t₁) * b + 3 * t₁ = 1 + t₂ := congrArg Prod.snd hEq
    have ht1_le : 1 + t₂ ≤ 1 + t₁ := by nlinarith
    have ht2_le : 1 + t₁ ≤ 1 + t₂ := by nlinarith
    have ht : t₁ = t₂ := by linarith
    subst ht
    have hne : 1 - 2 * t₁ ≠ 0 := by linarith
    have ha : a = 1 := by
      have : (1 - 2 * t₁) * (a - 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)
    have hb : b = 1 := by
      have : (1 - 2 * t₁) * (b - 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)
    exact ⟨hb, ha, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    apply Prod.ext <;> dsimp only [cornerCollarV, cornerCollarH] <;> ring

end Part3LocallyFiniteIsotopiesAndLCollar

/-! ## Part 4A — Post-Alignment Cap-Matched 2/3-Handle Data (`AlignedCap23Data`) →
`GeometricCancelling23PairData` → `W ≃ₜ M₀ × unitInterval` -/

section Part4AAlignedCapToProduct

/-- **Post-Alignment Cap-Matched 5D 2/3-Handle Cobordism (`AlignedCap23Data W M₀ M_mid M₁ ι κ`)**:
Purely topological 5D 2/3-handle cobordism `W = W_lo ∪ W_hi` (**ZERO smooth structure on `W`**)
after absorbing the topological Whitney isotopy `F` + local `C¹` alignment `H_loc` + radial tube
isotopies `G_x, G_y` and reparametrizing the handle charts via `modelH2ToDiskCap` / `modelH3ToDiskCap`.
Automatically builds `outerAtt i : OuterB4Att → M₀` (via the closed-form L-corner collar),
`innerTop i : B4Top → M₁`, `extHalfIso`, `isOpen_outerAttInt`, `isOpen_B1_int` (via 4D Invariance of Domain),
and ALL 14 compatibility & seam-exclusivity fields of `GeometricCancelling23PairData`! -/
structure AlignedCap23Data
    (W M₀ M_mid M₁ ι κ : Type*)
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁] where
  W_lo : Set W
  W_hi : Set W
  isClosed_W_lo : IsClosed W_lo
  isClosed_W_hi : IsClosed W_hi
  cover_W : W_lo ∪ W_hi = Set.univ
  lo : Lower2HandleCobordism5D W_lo M₀ M_mid ι
  hi : Upper3HandleCobordism5D W_hi M_mid M₁ κ
  mid_agree : ∀ m : M_mid, (lo.topEmb m).1 = (hi.botEmb m).1
  /-- Exact middle-level boundary intersection: `W_lo ∩ W_hi = Set.range lo.topEmb` and `topEmb` is injective. -/
  inter_lo_hi : ∀ w : W, w ∈ W_lo → w ∈ W_hi → ∃ m : M_mid, w = (lo.topEmb m).1
  topEmb_inj : Function.Injective lo.topEmb
  botEmb_inj : Function.Injective hi.botEmb
  /-- Pairing bijection `perm : ι ≃ κ`. -/
  perm : ι ≃ κ
  /-- Positive cap parameters `r_x i, r_y i > 0`. -/
  r_x : ι → ℝ
  r_y : ι → ℝ
  r_x_pos : ∀ i, 0 < r_x i
  r_y_pos : ∀ i, 0 < r_y i
  /-- Extended radius-`3/2` belt tubes on `M_mid` (`‖x‖ ≤ 3/2`, matching `lo.belt2 i` via `modelH2ToDiskCap (r_y i)`). -/
  loBeltExt : ι → (Metric.closedBall (0 : Euc 2) (3 / 2) × unitSphere 3) → M_mid
  continuous_loBeltExt : ∀ i, Continuous (loBeltExt i)
  injective_loBeltExt : ∀ i, Function.Injective (loBeltExt i)
  disjoint_loBeltExt : Pairwise (Disjoint on fun i => Set.range (loBeltExt i))
  locallyFinite_loBeltExt : LocallyFinite (fun i => Set.range (loBeltExt i))
  loBelt_eq : ∀ (i : ι) (q : ModelBelt2),
    lo.belt2 i q = loBeltExt i
      (⟨(modelH2ToDiskCap (r_y_pos i) ⟨q.1, q.2.1⟩).1.1,
        by
          have h1 : ‖(modelH2ToDiskCap (r_y_pos i) ⟨q.1, q.2.1⟩).1.1‖ ≤ 1 :=
            mem_closedBall_zero_iff.mp (modelH2ToDiskCap (r_y_pos i) ⟨q.1, q.2.1⟩).1.2
          rw [mem_closedBall_zero_iff]; linarith⟩,
       ⟨(modelH2ToDiskCap (r_y_pos i) ⟨q.1, q.2.1⟩).2.1,
        (modelH2ToDiskCap_mem_ModelBelt2 (r_y_pos i) ⟨q.1, q.2.1⟩).mpr q.2⟩)
  /-- Extended radius-`3/2` attaching tubes on `M_mid` (`‖y‖ ≤ 3/2`, matching `hi.attach3 (perm i)` via `modelH3ToDiskCap (r_x i)`). -/
  hiAttExt : ι → (unitSphere 3 × Metric.closedBall (0 : Euc 2) (3 / 2)) → M_mid
  continuous_hiAttExt : ∀ i, Continuous (hiAttExt i)
  injective_hiAttExt : ∀ i, Function.Injective (hiAttExt i)
  disjoint_hiAttExt : Pairwise (Disjoint on fun i => Set.range (hiAttExt i))
  locallyFinite_hiAttExt : LocallyFinite (fun i => Set.range (hiAttExt i))
  hiAtt_eq : ∀ (i : ι) (q : ModelAttach3),
    (hi.attach3 (perm i) q).1 = hiAttExt i
      (⟨(modelH3ToDiskCap (r_x_pos i) ⟨q.1, q.2.1⟩).1.1,
        (modelH3ToDiskCap_mem_ModelAttach3 (r_x_pos i) ⟨q.1, q.2.1⟩).mpr q.2⟩,
       ⟨(modelH3ToDiskCap (r_x_pos i) ⟨q.1, q.2.1⟩).2.1,
        by
          have h1 : ‖(modelH3ToDiskCap (r_x_pos i) ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 :=
            mem_closedBall_zero_iff.mp (modelH3ToDiskCap (r_x_pos i) ⟨q.1, q.2.1⟩).2.2
          rw [mem_closedBall_zero_iff]; linarith⟩)
  /-- Exact product-box identification on `‖x‖ ≤ 3/2, ‖y‖ ≤ 3/2`. -/
  cap_agree : ∀ (i : ι) (x y : Metric.closedBall (0 : Euc 2) (3 / 2)),
    hiAttExt i (gnomonicS (r_x i • x.1), y) = loBeltExt i (x, gnomonicN (r_y i • y.1))
  /-- Exact exclusivity of `3/2`-tubes: `loBeltExt i` meets `hiAttExt k` ONLY when `i = k` inside the cap product! -/
  tubes_inter_only_cap : ∀ (i k : ι)
      (x : Metric.closedBall (0 : Euc 2) (3 / 2)) (θ_S : unitSphere 3)
      (θ_T : unitSphere 3) (y : Metric.closedBall (0 : Euc 2) (3 / 2)),
    loBeltExt i (x, θ_S) = hiAttExt k (θ_T, y) →
      i = k ∧ θ_S = gnomonicN (r_y i • y.1) ∧ θ_T = gnomonicS (r_x i • x.1)
  /-- Regular-flow homeomorphism on `W_lo`. -/
  loFlow :
    ((⋃ i, (fun q : ModelA2 => (lo.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) ≃ₜ
    ((⋃ i, lo.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid)
  loFlow_collar : ∀ m,
    (lo.topEmb (loFlow m).1).1 = (lo.collarLoHomeo.symm (m.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1
  loFlow_corner : ∀ (i : ι) (q : ModelA2) (hB : q.1 ∈ ModelBelt2)
      (hm : (lo.attach2 i q).1 ∈
        ((⋃ k, (fun r : ModelA2 => (lo.attach2 k r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ : Set M₀)),
    (loFlow ⟨(lo.attach2 i q).1, hm⟩).1 = lo.belt2 i ⟨q.1, hB⟩
  lo_inter_collar_H2 : ∀ (i : ι) (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (q : ModelH2),
    (lo.collarLoHomeo.symm (m, t)).1 = ((lo.h2Chart i).symm q).1 →
      ∃ hA : q.1 ∈ ModelA2, t.1 = 1 / 3 ∧ m = (lo.attach2 i ⟨q.1, hA⟩).1
  lo_inter_top_collar : ∀ (m₀ : M₀) (t : Icc (0 : ℝ) (1 / 3)) (m : M_mid),
    (lo.collarLoHomeo.symm (m₀, t)).1 = lo.topEmb m →
      t.1 = 1 / 3 ∧ ∃ hm₀, m = (loFlow ⟨m₀, hm₀⟩).1
  lo_inter_top_H2 : ∀ (i : ι) (m : M_mid) (q : ModelH2),
    lo.topEmb m = ((lo.h2Chart i).symm q).1 →
      ∃ hB : q.1 ∈ ModelBelt2, m = lo.belt2 i ⟨q.1, hB⟩
  /-- Upper belt embeddings `hiBelt3 : κ → ModelBelt3 → M₁` and regular-flow homeomorphism on `W_hi`. -/
  hiBelt3 : κ → ModelBelt3 → M₁
  continuous_hiBelt3 : ∀ j, Continuous (hiBelt3 j)
  injective_hiBelt3 : ∀ j, Function.Injective (hiBelt3 j)
  disjoint_hiBelt3 : Pairwise (Disjoint on fun j => Set.range (hiBelt3 j))
  locallyFinite_hiBelt3 : LocallyFinite (fun j => Set.range (hiBelt3 j))
  hiBelt3_collar : ∀ (j : κ) (q : ModelBelt3),
    (hi.collarHiHomeo.symm (hiBelt3 j q, 0)).1 = ((hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1
  hiFlow :
    ((⋃ j, (fun q : ModelAttach3 => (hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) ≃ₜ
    ((⋃ j, hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁)
  hiFlow_collar : ∀ m,
    (hi.collarHiHomeo.symm ((hiFlow m).1, 0)).1 = hi.botEmb m.1
  hiFlow_corner : ∀ (j : κ) (q : ModelAttach3) (hB : q.1 ∈ ModelBelt3)
      (hm : (hi.attach3 j q).1 ∈
        ((⋃ k, (fun r : ModelAttach3 => (hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ : Set M_mid)),
    (hiFlow ⟨(hi.attach3 j q).1, hm⟩).1 = hiBelt3 j ⟨q.1, hB⟩
  hi_inter_collar_H3 : ∀ (j : κ) (m₁ : M₁) (s : unitInterval) (q : ModelH3),
    (hi.collarHiHomeo.symm (m₁, s)).1 = ((hi.h3Chart j).symm q).1 →
      ∃ hB : q.1 ∈ ModelBelt3, s = 0 ∧ m₁ = hiBelt3 j ⟨q.1, hB⟩
  hi_inter_bot_collar : ∀ (m : M_mid) (m₁ : M₁) (s : unitInterval),
    hi.botEmb m = (hi.collarHiHomeo.symm (m₁, s)).1 →
      s = 0 ∧ ∃ hm, m₁ = (hiFlow ⟨m, hm⟩).1
  hi_inter_bot_H3 : ∀ (j : κ) (m : M_mid) (q : ModelH3),
    hi.botEmb m = ((hi.h3Chart j).symm q).1 →
      ∃ hA : q.1 ∈ ModelAttach3, m = (hi.attach3 j ⟨q.1, hA⟩).1

namespace AlignedCap23Data

variable {W M₀ M_mid M₁ ι κ : Type*}
variable [TopologicalSpace W] [T2Space W]
variable [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
variable [TopologicalSpace M_mid] [T2Space M_mid]
variable [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

abbrev LoFlowDom (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) : Set M₀ :=
  (⋃ i, (fun q : ModelA2 => (A.lo.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ

abbrev LoFlowCod (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) : Set M_mid :=
  (⋃ i, A.lo.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ

abbrev HiFlowDom (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) : Set M_mid :=
  (⋃ j, (fun q : ModelAttach3 => (A.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ

abbrev HiFlowCod (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) : Set M₁ :=
  (⋃ j, A.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ

/-- On `ModelH2 ∩ ModelH3` (`z = 1/3`), `lo.belt2 i` and `hi.attach3 (perm i)` agree identically! -/
lemma belt2_eq_attach3_on_inter (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    (i : ι) (q : P5) (h2 : q ∈ ModelH2) (h3 : q ∈ ModelH3) :
    A.lo.belt2 i ⟨q, ⟨h2, Or.inr (Or.inr (le_antisymm h2.2.2.2 h3.2.2.1))⟩⟩ =
      (A.hi.attach3 (A.perm i) ⟨q, ⟨h3, Or.inr (Or.inl (le_antisymm h2.2.2.2 h3.2.2.1))⟩⟩).1 := by
  have hz : q.2.2 = 1 / 3 := le_antisymm h2.2.2.2 h3.2.2.1
  have hq_eq : q = (q.1, q.2.1, 1 / 3) := Prod.ext rfl (Prod.ext rfl hz)
  rw [A.loBelt_eq, A.hiAtt_eq]
  have h2cap := modelH2ToDiskCap_on_cap (A.r_y_pos i) q.1 q.2.1 h2.1 h2.2.1
  have h3cap := modelH3ToDiskCap_on_cap (A.r_x_pos i) q.1 q.2.1 h3.1 h3.2.1
  have hx_mem : cubeToDiskFun q.1 ∈ Metric.closedBall (0 : Euc 2) (3 / 2) := by
    rw [mem_closedBall_zero_iff, norm_cubeToDiskFun]; linarith [h2.1]
  have hy_mem : cubeToDiskFun q.2.1 ∈ Metric.closedBall (0 : Euc 2) (3 / 2) := by
    rw [mem_closedBall_zero_iff, norm_cubeToDiskFun]; linarith [h2.2.1]
  have hL : ((⟨(modelH2ToDiskCap (A.r_y_pos i) ⟨q, h2⟩).1.1, by
        have h1 : ‖(modelH2ToDiskCap (A.r_y_pos i) ⟨q, h2⟩).1.1‖ ≤ 1 :=
          mem_closedBall_zero_iff.mp (modelH2ToDiskCap (A.r_y_pos i) ⟨q, h2⟩).1.2
        rw [mem_closedBall_zero_iff]; linarith⟩,
      ⟨(modelH2ToDiskCap (A.r_y_pos i) ⟨q, h2⟩).2.1,
        (modelH2ToDiskCap_mem_ModelBelt2 (A.r_y_pos i) ⟨q, h2⟩).mpr ⟨h2, Or.inr (Or.inr hz)⟩⟩) :
      Metric.closedBall (0 : Euc 2) (3 / 2) × unitSphere 3) =
      (⟨cubeToDiskFun q.1, hx_mem⟩, gnomonicN (A.r_y i • cubeToDiskFun q.2.1)) := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (modelH2ToDiskCap (A.r_y_pos i) ⟨q, h2⟩).1.1 = cubeToDiskFun q.1
      have : (⟨q, h2⟩ : ModelH2) = ⟨(q.1, q.2.1, 1 / 3), h2.1, h2.2.1, by norm_num, le_rfl⟩ := Subtype.ext hq_eq
      rw [this]; exact h2cap.1
    · change (modelH2ToDiskCap (A.r_y_pos i) ⟨q, h2⟩).2.1 = (gnomonicN (A.r_y i • cubeToDiskFun q.2.1)).1
      have : (⟨q, h2⟩ : ModelH2) = ⟨(q.1, q.2.1, 1 / 3), h2.1, h2.2.1, by norm_num, le_rfl⟩ := Subtype.ext hq_eq
      rw [this]; exact h2cap.2
  have hR : ((⟨(modelH3ToDiskCap (A.r_x_pos i) ⟨q, h3⟩).1.1,
        (modelH3ToDiskCap_mem_ModelAttach3 (A.r_x_pos i) ⟨q, h3⟩).mpr ⟨h3, Or.inr (Or.inl hz)⟩⟩,
      ⟨(modelH3ToDiskCap (A.r_x_pos i) ⟨q, h3⟩).2.1, by
        have h1 : ‖(modelH3ToDiskCap (A.r_x_pos i) ⟨q, h3⟩).2.1‖ ≤ 1 :=
          mem_closedBall_zero_iff.mp (modelH3ToDiskCap (A.r_x_pos i) ⟨q, h3⟩).2.2
        rw [mem_closedBall_zero_iff]; linarith⟩) :
      unitSphere 3 × Metric.closedBall (0 : Euc 2) (3 / 2)) =
      (gnomonicS (A.r_x i • cubeToDiskFun q.1), ⟨cubeToDiskFun q.2.1, hy_mem⟩) := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (modelH3ToDiskCap (A.r_x_pos i) ⟨q, h3⟩).1.1 = (gnomonicS (A.r_x i • cubeToDiskFun q.1)).1
      have : (⟨q, h3⟩ : ModelH3) = ⟨(q.1, q.2.1, 1 / 3), h3.1, h3.2.1, le_rfl, by norm_num⟩ := Subtype.ext hq_eq
      rw [this]; exact h3cap.1
    · change (modelH3ToDiskCap (A.r_x_pos i) ⟨q, h3⟩).2.1 = cubeToDiskFun q.2.1
      have : (⟨q, h3⟩ : ModelH3) = ⟨(q.1, q.2.1, 1 / 3), h3.1, h3.2.1, le_rfl, by norm_num⟩ := Subtype.ext hq_eq
      rw [this]; exact h3cap.2
  rw [hL, hR, A.cap_agree i ⟨cubeToDiskFun q.1, hx_mem⟩ ⟨cubeToDiskFun q.2.1, hy_mem⟩]

/-- Exact belt-vs-attaching intersection in `M_mid`: `lo.belt2 i q₂ = hi.attach3 (perm k) q₃` iff
`i = k ∧ q₂.1 = q₃.1` (and necessarily `z = 1/3`)! -/
lemma belt2_eq_attach3_iff (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    (i k : ι) (q₂ : ModelBelt2) (q₃ : ModelAttach3) :
    A.lo.belt2 i q₂ = (A.hi.attach3 (A.perm k) q₃).1 → i = k ∧ q₂.1 = q₃.1 := by
  intro hEq
  rw [A.loBelt_eq, A.hiAtt_eq] at hEq
  obtain ⟨hik, hθS, hθT⟩ := A.tubes_inter_only_cap i k _ _ _ _ hEq
  subst hik
  refine ⟨rfl, ?_⟩
  have h2x : (modelH2ToDiskCap (A.r_y_pos i) ⟨q₂.1, q₂.2.1⟩).1.1 = cubeToDiskFun q₂.1.1 := rfl
  have h3y : (modelH3ToDiskCap (A.r_x_pos i) ⟨q₃.1, q₃.2.1⟩).2.1 = cubeToDiskFun q₃.1.2.1 := rfl
  have h2cap := modelH2ToDiskCap_on_cap (A.r_y_pos i) q₂.1.1 q₃.1.2.1 q₂.2.1.1 q₃.2.1.2.1
  have h3cap := modelH3ToDiskCap_on_cap (A.r_x_pos i) q₂.1.1 q₃.1.2.1 q₂.2.1.1 q₃.2.1.2.1
  -- Recover `q₂` via injectivity of `modelH2ToDiskCap`:
  have hq2_eq : (⟨q₂.1, q₂.2.1⟩ : ModelH2) = ⟨(q₂.1.1, q₃.1.2.1, 1 / 3), q₂.2.1.1, q₃.2.1.2.1, by norm_num, le_rfl⟩ := by
    apply (modelH2ToDiskCap (A.r_y_pos i)).injective
    apply Prod.ext
    · apply Subtype.ext; exact h2x.trans h2cap.1.symm
    · apply Subtype.ext
      have h1 : (modelH2ToDiskCap (A.r_y_pos i) ⟨q₂.1, q₂.2.1⟩).2.1 =
          (gnomonicN (A.r_y i • (modelH3ToDiskCap (A.r_x_pos i) ⟨q₃.1, q₃.2.1⟩).2.1)).1 :=
        congrArg Subtype.val hθS
      rw [h1, h3y, h2cap.2]
  -- Recover `q₃` via injectivity of `modelH3ToDiskCap`:
  have hq3_eq : (⟨q₃.1, q₃.2.1⟩ : ModelH3) = ⟨(q₂.1.1, q₃.1.2.1, 1 / 3), q₂.2.1.1, q₃.2.1.2.1, le_rfl, by norm_num⟩ := by
    apply (modelH3ToDiskCap (A.r_x_pos i)).injective
    apply Prod.ext
    · apply Subtype.ext
      have h1 : (modelH3ToDiskCap (A.r_x_pos i) ⟨q₃.1, q₃.2.1⟩).1.1 =
          (gnomonicS (A.r_x i • (modelH2ToDiskCap (A.r_y_pos i) ⟨q₂.1, q₂.2.1⟩).1.1)).1 :=
        congrArg Subtype.val hθT
      rw [h1, h2x, h3cap.1]
    · apply Subtype.ext; exact h3y.trans h3cap.2.symm
  exact (congrArg Subtype.val hq2_eq).trans (congrArg Subtype.val hq3_eq).symm

/-- Every point `loBeltExt i (x, θ)` with `1 ≤ ‖x‖` lies in `LoFlowCod` (`M_mid \ ⋃ k, int(LoBelt k)`). -/
lemma loBeltExt_mem_LoFlowCod (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    (i : ι) (x : Metric.closedBall (0 : Euc 2) (3 / 2)) (hx : 1 ≤ ‖x.1‖) (θ : unitSphere 3) :
    A.loBeltExt i (x, θ) ∈ A.LoFlowCod := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨k, q, hqNotA2, hEq⟩
  rw [A.loBelt_eq] at hEq
  have hki : k = i := by
    by_contra hne
    exact Set.disjoint_left.mp (A.disjoint_loBeltExt hne) ⟨_, rfl⟩ ⟨_, hEq.symm⟩
  subst hki
  have harg := A.injective_loBeltExt k hEq
  have hx_eq : cubeToDiskFun q.1.1 = x.1 := congrArg (fun p => p.1.1) harg
  have hsn : supNorm q.1.1 = ‖x.1‖ := by rw [← norm_cubeToDiskFun, hx_eq]
  have h1 : supNorm q.1.1 = 1 := le_antisymm q.2.1.1 (by linarith)
  exact hqNotA2 ⟨q.2.1, h1⟩

/-- Every point `hiAttExt i (θ, y)` with `1 ≤ ‖y‖` OR `θ.1 2 > -(capEdgeZ (r_x i))` OR
`θ = gnomonicS (r_x i • x)` with `1 ≤ ‖x‖` lies in `LoFlowCod`! -/
lemma hiAttExt_mem_LoFlowCod_of_norm_ge_one (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    (i : ι) (θ : unitSphere 3) (y : Metric.closedBall (0 : Euc 2) (3 / 2)) (_hy : 1 ≤ ‖y.1‖)
    (hθ_not_inner : ∀ x : Metric.closedBall (0 : Euc 2) (3 / 2), ‖x.1‖ < 1 → θ ≠ gnomonicS (A.r_x i • x.1)) :
    A.hiAttExt i (θ, y) ∈ A.LoFlowCod := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨k, q, hqNotA2, hEq⟩
  rw [A.loBelt_eq] at hEq
  let xq : Metric.closedBall (0 : Euc 2) (3 / 2) :=
    ⟨(modelH2ToDiskCap (A.r_y_pos k) ⟨q.1, q.2.1⟩).1.1, by
      have h1 : ‖(modelH2ToDiskCap (A.r_y_pos k) ⟨q.1, q.2.1⟩).1.1‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (modelH2ToDiskCap (A.r_y_pos k) ⟨q.1, q.2.1⟩).1.2
      rw [mem_closedBall_zero_iff]; linarith⟩
  let θq : unitSphere 3 :=
    ⟨(modelH2ToDiskCap (A.r_y_pos k) ⟨q.1, q.2.1⟩).2.1,
      (modelH2ToDiskCap_mem_ModelBelt2 (A.r_y_pos k) ⟨q.1, q.2.1⟩).mpr q.2⟩
  have hEq' : A.loBeltExt k (xq, θq) = A.hiAttExt i (θ, y) := hEq
  obtain ⟨hki, _, hθT⟩ := A.tubes_inter_only_cap k i xq θq θ y hEq'
  subst hki
  have hlt : ‖xq.1‖ < 1 := by
    change ‖cubeToDiskFun q.1.1‖ < 1
    rw [norm_cubeToDiskFun]
    exact lt_of_le_of_ne q.2.1.1 (fun h1 => hqNotA2 ⟨q.2.1, h1⟩)
  exact hθ_not_inner xq hlt hθT

/-- Every point `hi.attach3 (perm i) q` for `q ∈ ModelA3` lies in `LoFlowCod`! -/
lemma attach3_ModelA3_mem_LoFlowCod (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    (i : ι) (q : ModelA3) :
    (A.hi.attach3 (A.perm i) ⟨q.1, ⟨q.2.1, by rcases q.2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩⟩).1 ∈ A.LoFlowCod := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨k, q₂, hq₂NotA2, hEq⟩
  obtain ⟨hki, hqeq⟩ := A.belt2_eq_attach3_iff k i q₂ _ hEq
  subst hki
  have hz : q.1.2.2 = 1 / 3 := le_antisymm (hqeq ▸ q₂.2.1.2.2.2) q.2.1.2.2.1
  have hx1 : supNorm q.1.1 = 1 := q.2.2.resolve_right (by linarith)
  exact hq₂NotA2 ⟨q₂.2.1, hqeq.symm ▸ hx1⟩

/-- Every point `lo.belt2 i q` for `q ∈ ModelH2 ∩ B4Top` (`supNorm y = 1 ∨ z = -1`) lies in `HiFlowDom`! -/
lemma belt2_B4Top_mem_HiFlowDom (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    (i : ι) (q : P5) (h2 : q ∈ ModelH2) (hTop : q ∈ B4Top) :
    A.lo.belt2 i ⟨q, ⟨h2, by rcases hTop.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩⟩ ∈ A.HiFlowDom := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨j, q₃, hq₃NotB3, hEq⟩
  obtain ⟨k, rfl⟩ := A.perm.surjective j
  obtain ⟨hik, hqeq⟩ := A.belt2_eq_attach3_iff i k _ q₃ hEq.symm
  subst hik
  dsimp only at hqeq
  have hz : q.2.2 = 1 / 3 := le_antisymm h2.2.2.2 (hqeq ▸ q₃.2.1.2.2.1)
  have hy1 : supNorm q.2.1 = 1 := hTop.2.resolve_right (by linarith)
  exact hq₃NotB3 ⟨q₃.2.1, hqeq ▸ hy1⟩

/-- Radial projection of `w ∈ Q4OuterAnnulus` (`1/2 ≤ supNorm4 w ≤ 1`) onto the equator `∂B4Att = B4Att ∩ B4Top`. -/
def qHalfOfAnnulus (w : Q4OuterAnnulus) : OuterB4Att :=
  let s : ℝ := 2 * supNorm4 w.1.1
  have hsn_pos : 0 < supNorm4 w.1.1 := by have h12 : 1 / 2 ≤ supNorm4 w.1.1 := w.2; linarith
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  gOuterAttHomeo.symm ⟨(1 / s) • w.1.1, by
    change supNorm4 ((1 / s) • w.1.1) ≤ 1
    rw [supNorm4_smul (div_nonneg zero_le_one hs_pos.le)]
    have hEq : 1 / s * supNorm4 w.1.1 = 1 / 2 := by
      dsimp only [s]; field_simp [hsn_pos.ne']
    rw [hEq]; norm_num⟩

/-- Collar parameter `t ∈ [0, 1/4]` on `Q4OuterAnnulus`: `t = (supNorm4 w - 1/2) / 2`. -/
def tOfAnnulus (w : Q4OuterAnnulus) : ℝ :=
  (supNorm4 w.1.1 - 1 / 2) / 2

lemma tOfAnnulus_mem (w : Q4OuterAnnulus) : 0 ≤ tOfAnnulus w ∧ tOfAnnulus w ≤ 1 / 4 := by
  have h12 : 1 / 2 ≤ supNorm4 w.1.1 := w.2
  have h1 : supNorm4 w.1.1 ≤ 1 := w.1.2
  exact ⟨by unfold tOfAnnulus; linarith, by unfold tOfAnnulus; linarith⟩

lemma continuous_tOfAnnulus : Continuous tOfAnnulus :=
  ((continuous_supNorm4.comp (continuous_subtype_val.comp continuous_subtype_val)).sub continuous_const).div_const 2

lemma continuous_qHalfOfAnnulus : Continuous qHalfOfAnnulus := by
  unfold qHalfOfAnnulus
  refine gOuterAttHomeo.symm.continuous.comp (Continuous.subtype_mk ?_ _)
  have hs : Continuous (fun w : Q4OuterAnnulus => 1 / (2 * supNorm4 w.1.1)) :=
    continuous_const.div (continuous_const.mul (continuous_supNorm4.comp (continuous_subtype_val.comp continuous_subtype_val)))
      (fun w => by have h12 : 1 / 2 ≤ supNorm4 w.1.1 := w.2; linarith)
  exact hs.smul (continuous_subtype_val.comp continuous_subtype_val)

lemma qHalfOfAnnulus_mem_inter (w : Q4OuterAnnulus) :
    (qHalfOfAnnulus w).1 ∈ B4Att ∧ (qHalfOfAnnulus w).1 ∈ B4Top := by
  rw [← gOuterAttHomeo_eq_half_iff]
  unfold qHalfOfAnnulus
  rw [gOuterAttHomeo.apply_symm_apply]
  have h12 : 1 / 2 ≤ supNorm4 w.1.1 := w.2
  have hsn_pos : 0 < supNorm4 w.1.1 := by linarith
  have hs_pos : 0 < 2 * supNorm4 w.1.1 := by linarith
  change supNorm4 ((1 / (2 * supNorm4 w.1.1)) • w.1.1) = 1 / 2
  rw [supNorm4_smul (div_nonneg zero_le_one hs_pos.le)]
  field_simp [hsn_pos.ne']

lemma qHalfOfAnnulus_of_eq_half (w : Q4OuterAnnulus) (hw : supNorm4 w.1.1 = 1 / 2) :
    qHalfOfAnnulus w = gOuterAttHomeo.symm w.1 := by
  unfold qHalfOfAnnulus; dsimp only; congr 1; apply Subtype.ext
  change (1 / (2 * supNorm4 w.1.1)) • w.1.1 = w.1.1
  rw [hw]; norm_num

lemma annulus_eq_of_qHalf_and_t {w₁ w₂ : Q4OuterAnnulus}
    (hq : qHalfOfAnnulus w₁ = qHalfOfAnnulus w₂) (ht : tOfAnnulus w₁ = tOfAnnulus w₂) :
    w₁ = w₂ := by
  have hsn : supNorm4 w₁.1.1 = supNorm4 w₂.1.1 := by unfold tOfAnnulus at ht; linarith
  have hs_pos : 0 < 2 * supNorm4 w₁.1.1 := by have h12 : 1 / 2 ≤ supNorm4 w₁.1.1 := w₁.2; linarith
  have hinv := congrArg (fun x => (gOuterAttHomeo x).1) hq
  unfold qHalfOfAnnulus at hinv
  rw [gOuterAttHomeo.apply_symm_apply, gOuterAttHomeo.apply_symm_apply] at hinv
  change (1 / (2 * supNorm4 w₁.1.1)) • w₁.1.1 = (1 / (2 * supNorm4 w₂.1.1)) • w₂.1.1 at hinv
  rw [← hsn] at hinv
  have hEq : w₁.1.1 = w₂.1.1 := by
    have hsm := congrArg (fun p : Euc 2 × Euc 2 => (2 * supNorm4 w₁.1.1) • p) hinv
    rw [smul_smul, smul_smul, mul_one_div_cancel hs_pos.ne', one_smul, one_smul] at hsm
    exact hsm
  exact Subtype.ext (Subtype.ext hEq)

/-- **Exact Outer Collar Map on `Q4OuterAnnulus` into `M_mid`** (4-piece closed-form L-corner collar
matching `Lo.belt2 i` on `ModelA2 ∩ B4Top` and `Hi.attach3 (perm i)` on `ModelA3 ∩ B4Top` at `t = 0`)! -/
def outerCollarMid (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) (w : Q4OuterAnnulus) : M_mid :=
  let q := qHalfOfAnnulus w
  let t := tOfAnnulus w
  have ht := tOfAnnulus_mem w
  have hInt := qHalfOfAnnulus_mem_inter w
  have hq5 := mem_Q5_iff.mp hInt.1.1
  if hz0 : q.1.2.2 ≤ 0 then
    have hq2 : q.1 ∈ ModelH2 := ⟨hq5.1, hq5.2.1, hq5.2.2.1, by linarith⟩
    have hqBelt : q.1 ∈ ModelBelt2 :=
      ⟨hq2, by rcases hInt.2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
    A.loBeltExt i
      (⟨(1 + t) • cubeToDiskFun q.1.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]),
          norm_cubeToDiskFun]
        nlinarith [hq2.1, ht.2]⟩,
       ⟨(modelH2ToDiskCap (A.r_y_pos i) ⟨q.1, hq2⟩).2.1,
        (modelH2ToDiskCap_mem_ModelBelt2 (A.r_y_pos i) ⟨q.1, hq2⟩).mpr hqBelt⟩)
  else if hz13 : q.1.2.2 ≤ 1 / 3 then
    let b := 3 / 2 - 3 / 2 * q.1.2.2
    let uv := cornerCollarV b t
    have hb1 : 1 ≤ b := by dsimp only [b]; linarith
    have hb32 : b ≤ 3 / 2 := by dsimp only [b]; linarith [not_le.mp hz0]
    have huv := cornerCollarV_bounds hb1 hb32 ht.1 ht.2
    A.loBeltExt i
      (⟨uv.1 • cubeToDiskFun q.1.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [huv.1]),
          norm_cubeToDiskFun]
        nlinarith [hq5.1, huv.2.1]⟩,
       gnomonicN ((A.r_y i * uv.2) • cubeToDiskFun q.1.2.1))
  else if hz12 : q.1.2.2 ≤ 1 / 2 then
    let a := 3 * q.1.2.2
    let uv := cornerCollarH a t
    have ha1 : 1 ≤ a := by dsimp only [a]; linarith [not_le.mp hz13]
    have ha32 : a ≤ 3 / 2 := by dsimp only [a]; linarith
    have huv := cornerCollarH_bounds ha1 ha32 ht.1 ht.2
    A.hiAttExt i
      (gnomonicS ((A.r_x i * uv.1) • cubeToDiskFun q.1.1),
       ⟨uv.2 • cubeToDiskFun q.1.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [huv.1]),
          norm_cubeToDiskFun]
        nlinarith [hq5.2.1, huv.2.1]⟩)
  else
    have hq3 : q.1 ∈ ModelH3 := ⟨hq5.1, hq5.2.1, by linarith [not_le.mp hz12], hq5.2.2.2⟩
    have hqAtt3 : q.1 ∈ ModelAttach3 :=
      ⟨hq3, by rcases hInt.1.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
    A.hiAttExt i
      (⟨(modelH3ToDiskCap (A.r_x_pos i) ⟨q.1, hq3⟩).1.1,
        (modelH3ToDiskCap_mem_ModelAttach3 (A.r_x_pos i) ⟨q.1, hq3⟩).mpr hqAtt3⟩,
       ⟨(1 + t) • cubeToDiskFun q.1.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]),
          norm_cubeToDiskFun]
        nlinarith [hq5.2.1, ht.2]⟩)

lemma qHalf_supNorm_x_eq_one_of_z_le_half (w : Q4OuterAnnulus) (hz : (qHalfOfAnnulus w).1.2.2 ≤ 1 / 2) :
    supNorm (qHalfOfAnnulus w).1.1 = 1 :=
  (qHalfOfAnnulus_mem_inter w).1.2.resolve_right (by linarith)

lemma qHalf_supNorm_y_eq_one_of_z_ge_zero (w : Q4OuterAnnulus) (hz : 0 ≤ (qHalfOfAnnulus w).1.2.2) :
    supNorm (qHalfOfAnnulus w).1.2.1 = 1 :=
  (qHalfOfAnnulus_mem_inter w).2.2.resolve_right (by linarith)

lemma outerCollarMid_eq_region1 (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) (w : Q4OuterAnnulus)
    (hz : (qHalfOfAnnulus w).1.2.2 ≤ 0) :
    let q := qHalfOfAnnulus w
    let hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w).1.1
    let hq2 : q.1 ∈ ModelH2 := ⟨hq5.1, hq5.2.1, hq5.2.2.1, by linarith⟩
    let hqBelt : q.1 ∈ ModelBelt2 :=
      ⟨hq2, by rcases (qHalfOfAnnulus_mem_inter w).2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
    A.outerCollarMid i w = A.loBeltExt i
      (⟨(1 + tOfAnnulus w) • cubeToDiskFun q.1.1, by
        have ht := tOfAnnulus_mem w
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]),
          norm_cubeToDiskFun]
        nlinarith [hq2.1, ht.2]⟩,
       ⟨(modelH2ToDiskCap (A.r_y_pos i) ⟨q.1, hq2⟩).2.1,
        (modelH2ToDiskCap_mem_ModelBelt2 (A.r_y_pos i) ⟨q.1, hq2⟩).mpr hqBelt⟩) := by
  unfold outerCollarMid; dsimp only; rw [dite_eq_left hz]

lemma outerCollarMid_eq_region2 (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) (w : Q4OuterAnnulus)
    (hz0 : 0 ≤ (qHalfOfAnnulus w).1.2.2) (hz13 : (qHalfOfAnnulus w).1.2.2 ≤ 1 / 3) :
    let q := qHalfOfAnnulus w
    let uv := cornerCollarV (3 / 2 - 3 / 2 * q.1.2.2) (tOfAnnulus w)
    A.outerCollarMid i w = A.loBeltExt i
      (⟨uv.1 • cubeToDiskFun q.1.1, by
        have ht := tOfAnnulus_mem w
        have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w).1.1
        have huv := cornerCollarV_bounds (b := 3 / 2 - 3 / 2 * q.1.2.2) (by linarith) (by linarith) ht.1 ht.2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [huv.1]),
          norm_cubeToDiskFun]
        nlinarith [hq5.1, huv.2.1]⟩,
       gnomonicN ((A.r_y i * uv.2) • cubeToDiskFun q.1.2.1)) := by
  rcases eq_or_lt_of_le hz0 with hzeq | hzpos
  · rw [A.outerCollarMid_eq_region1 i w (le_of_eq hzeq.symm)]
    congr 1
    have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w).1.1
    have hy1 : supNorm (qHalfOfAnnulus w).1.2.1 = 1 := qHalf_supNorm_y_eq_one_of_z_ge_zero w hz0
    have hq2 : (qHalfOfAnnulus w).1 ∈ ModelH2 := ⟨hq5.1, hq5.2.1, hq5.2.2.1, by linarith⟩
    have hside := modelH2ToDiskCap_on_sideCollar (A.r_y_pos i) (qHalfOfAnnulus w).1.1 (qHalfOfAnnulus w).1.2.1
      hq5.1 hy1 hz0 hz13
    have hsub : (⟨(qHalfOfAnnulus w).1, hq2⟩ : ModelH2) =
        ⟨((qHalfOfAnnulus w).1.1, (qHalfOfAnnulus w).1.2.1, (qHalfOfAnnulus w).1.2.2),
          hq5.1, le_of_eq hy1, by linarith, hz13⟩ := rfl
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
    change (modelH2ToDiskCap (A.r_y_pos i) ⟨(qHalfOfAnnulus w).1, hq2⟩).2.1 =
      (gnomonicN ((A.r_y i * (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).2) •
        cubeToDiskFun (qHalfOfAnnulus w).1.2.1)).1
    rw [hsub, hside.2, ← hzeq]
    have hv_eq : (cornerCollarV (3 / 2 - 3 / 2 * (0 : ℝ)) (tOfAnnulus w)).2 = 3 / 2 := by
      unfold cornerCollarV; ring
    rw [hv_eq]
    have hcd : cubeToDiskFun ((3 / 2 - 3 / 2 * (0 : ℝ)) • (qHalfOfAnnulus w).1.2.1) =
        (3 / 2 : ℝ) • cubeToDiskFun (qHalfOfAnnulus w).1.2.1 := by
      have hne : (qHalfOfAnnulus w).1.2.1 ≠ 0 := fun h => by rw [h, supNorm_zero] at hy1; norm_num at hy1
      have h32 : (3 / 2 - 3 / 2 * (0 : ℝ)) = 3 / 2 := by ring
      rw [h32]; unfold cubeToDiskFun
      rw [ite_eq_right (smul_ne_zero (by norm_num) hne), ite_eq_right hne,
        supNorm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), smul_smul, smul_smul]
      congr 1; field_simp [(norm_pos_iff.mpr hne).ne']
    rw [hcd, smul_smul]
  · unfold outerCollarMid; dsimp only; rw [dite_eq_right (not_le.mpr hzpos), dite_eq_left hz13]

lemma outerCollarMid_eq_region3 (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) (w : Q4OuterAnnulus)
    (hz13 : 1 / 3 ≤ (qHalfOfAnnulus w).1.2.2) (hz12 : (qHalfOfAnnulus w).1.2.2 ≤ 1 / 2) :
    let q := qHalfOfAnnulus w
    let uv := cornerCollarH (3 * q.1.2.2) (tOfAnnulus w)
    A.outerCollarMid i w = A.hiAttExt i
      (gnomonicS ((A.r_x i * uv.1) • cubeToDiskFun q.1.1),
       ⟨uv.2 • cubeToDiskFun q.1.2.1, by
        have ht := tOfAnnulus_mem w
        have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w).1.1
        have huv := cornerCollarH_bounds (a := 3 * q.1.2.2) (by linarith) (by linarith) ht.1 ht.2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [huv.1]),
          norm_cubeToDiskFun]
        nlinarith [hq5.2.1, huv.2.1]⟩) := by
  rcases eq_or_lt_of_le hz13 with hzeq | hzpos
  · rw [A.outerCollarMid_eq_region2 i w (by linarith) (le_of_eq hzeq.symm)]
    have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w).1.1
    have ht := tOfAnnulus_mem w
    have hEqV : cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w) =
        (1 + tOfAnnulus w, 1 + tOfAnnulus w) := by
      rw [← hzeq]; unfold cornerCollarV; apply Prod.ext <;> ring
    have hEqH : cornerCollarH (3 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w) =
        (1 + tOfAnnulus w, 1 + tOfAnnulus w) := by
      rw [← hzeq]; unfold cornerCollarH; apply Prod.ext <;> ring
    have hx_mem : (1 + tOfAnnulus w) • cubeToDiskFun (qHalfOfAnnulus w).1.1 ∈ Metric.closedBall (0 : Euc 2) (3 / 2) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]), norm_cubeToDiskFun]
      nlinarith [hq5.1, ht.2]
    have hy_mem : (1 + tOfAnnulus w) • cubeToDiskFun (qHalfOfAnnulus w).1.2.1 ∈ Metric.closedBall (0 : Euc 2) (3 / 2) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]), norm_cubeToDiskFun]
      nlinarith [hq5.2.1, ht.2]
    have hcap := (A.cap_agree i ⟨_, hx_mem⟩ ⟨_, hy_mem⟩).symm
    have hL : ∀ hp, A.loBeltExt i
        (⟨(cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).1 •
            cubeToDiskFun (qHalfOfAnnulus w).1.1, hp⟩,
         gnomonicN ((A.r_y i * (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).2) •
            cubeToDiskFun (qHalfOfAnnulus w).1.2.1)) =
        A.loBeltExt i (⟨_, hx_mem⟩, gnomonicN (A.r_y i • ((1 + tOfAnnulus w) • cubeToDiskFun (qHalfOfAnnulus w).1.2.1))) := fun hp => by
      congr 1
      refine Prod.ext (Subtype.ext ?_) ?_
      · change (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).1 •
          cubeToDiskFun (qHalfOfAnnulus w).1.1 = (1 + tOfAnnulus w) • cubeToDiskFun (qHalfOfAnnulus w).1.1
        rw [hEqV]
      · change gnomonicN ((A.r_y i * (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).2) •
          cubeToDiskFun (qHalfOfAnnulus w).1.2.1) =
          gnomonicN (A.r_y i • ((1 + tOfAnnulus w) • cubeToDiskFun (qHalfOfAnnulus w).1.2.1))
        rw [hEqV, smul_smul]
    have hR : ∀ hp, A.hiAttExt i
        (gnomonicS ((A.r_x i * (cornerCollarH (3 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).1) •
            cubeToDiskFun (qHalfOfAnnulus w).1.1),
         ⟨(cornerCollarH (3 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).2 •
            cubeToDiskFun (qHalfOfAnnulus w).1.2.1, hp⟩) =
        A.hiAttExt i (gnomonicS (A.r_x i • ((1 + tOfAnnulus w) • cubeToDiskFun (qHalfOfAnnulus w).1.1)), ⟨_, hy_mem⟩) := fun hp => by
      congr 1
      refine Prod.ext ?_ (Subtype.ext ?_)
      · change gnomonicS ((A.r_x i * (cornerCollarH (3 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).1) •
          cubeToDiskFun (qHalfOfAnnulus w).1.1) =
          gnomonicS (A.r_x i • ((1 + tOfAnnulus w) • cubeToDiskFun (qHalfOfAnnulus w).1.1))
        rw [hEqH, smul_smul]
      · change (cornerCollarH (3 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).2 •
          cubeToDiskFun (qHalfOfAnnulus w).1.2.1 = (1 + tOfAnnulus w) • cubeToDiskFun (qHalfOfAnnulus w).1.2.1
        rw [hEqH]
    exact (hL _).trans (hcap.trans (hR _).symm)
  · unfold outerCollarMid; dsimp only
    rw [dite_eq_right (by linarith), dite_eq_right (not_le.mpr hzpos), dite_eq_left hz12]

lemma outerCollarMid_eq_region4 (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) (w : Q4OuterAnnulus)
    (hz12 : 1 / 2 ≤ (qHalfOfAnnulus w).1.2.2) :
    let q := qHalfOfAnnulus w
    let hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w).1.1
    let hq3 : q.1 ∈ ModelH3 := ⟨hq5.1, hq5.2.1, by linarith, hq5.2.2.2⟩
    let hqAtt3 : q.1 ∈ ModelAttach3 :=
      ⟨hq3, by rcases (qHalfOfAnnulus_mem_inter w).1.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
    A.outerCollarMid i w = A.hiAttExt i
      (⟨(modelH3ToDiskCap (A.r_x_pos i) ⟨q.1, hq3⟩).1.1,
        (modelH3ToDiskCap_mem_ModelAttach3 (A.r_x_pos i) ⟨q.1, hq3⟩).mpr hqAtt3⟩,
       ⟨(1 + tOfAnnulus w) • cubeToDiskFun q.1.2.1, by
        have ht := tOfAnnulus_mem w
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]),
          norm_cubeToDiskFun]
        nlinarith [hq5.2.1, ht.2]⟩) := by
  rcases eq_or_lt_of_le hz12 with hzeq | hzpos
  · rw [A.outerCollarMid_eq_region3 i w (by linarith) (le_of_eq hzeq.symm)]
    congr 1
    have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w).1.1
    have hx1 : supNorm (qHalfOfAnnulus w).1.1 = 1 := qHalf_supNorm_x_eq_one_of_z_le_half w (le_of_eq hzeq.symm)
    have hq3 : (qHalfOfAnnulus w).1 ∈ ModelH3 := ⟨hq5.1, hq5.2.1, by linarith, hq5.2.2.2⟩
    have hside := modelH3ToDiskCap_on_sideCollar (A.r_x_pos i) (qHalfOfAnnulus w).1.1 (qHalfOfAnnulus w).1.2.1
      hx1 hq5.2.1 (by linarith) (le_of_eq hzeq.symm)
    have hsub : (⟨(qHalfOfAnnulus w).1, hq3⟩ : ModelH3) =
        ⟨((qHalfOfAnnulus w).1.1, (qHalfOfAnnulus w).1.2.1, (qHalfOfAnnulus w).1.2.2),
          le_of_eq hx1, hq5.2.1, by linarith, by linarith⟩ := rfl
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext rfl)
    change (gnomonicS _).1 = (modelH3ToDiskCap (A.r_x_pos i) ⟨(qHalfOfAnnulus w).1, hq3⟩).1.1
    rw [hsub, hside.1, ← hzeq]
    have hu_eq : (cornerCollarH (3 * (1 / 2 : ℝ)) (tOfAnnulus w)).1 = 3 / 2 := by
      unfold cornerCollarH; ring
    rw [hu_eq]
    have hcd : cubeToDiskFun ((3 * (1 / 2 : ℝ)) • (qHalfOfAnnulus w).1.1) =
        (3 / 2 : ℝ) • cubeToDiskFun (qHalfOfAnnulus w).1.1 := by
      have hne : (qHalfOfAnnulus w).1.1 ≠ 0 := fun h => by rw [h, supNorm_zero] at hx1; norm_num at hx1
      have h32 : (3 * (1 / 2 : ℝ)) = 3 / 2 := by ring
      rw [h32]; unfold cubeToDiskFun
      rw [ite_eq_right (smul_ne_zero (by norm_num) hne), ite_eq_right hne,
        supNorm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), smul_smul, smul_smul]
      congr 1; field_simp [(norm_pos_iff.mpr hne).ne']
    rw [hcd, smul_smul]
  · unfold outerCollarMid; dsimp only
    rw [dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_right (not_le.mpr hzpos)]

/-- Stated for an arbitrary map `e`, so that the kernel never unfolds the explicit formulas of a chart. -/
private lemma continuous_mk_snd_of_comp {X' α' β' γ' : Type*} [TopologicalSpace X'] [TopologicalSpace α']
    [TopologicalSpace β'] [TopologicalSpace γ'] {p q : γ' → Prop} {e : α' → β' × Subtype q} (he : Continuous e)
    {g : X' → α'} (hg : Continuous g) (hp : ∀ x, p (e (g x)).2.1) :
    Continuous fun x => (⟨(e (g x)).2.1, hp x⟩ : Subtype p) :=
  (continuous_subtype_val.comp (continuous_snd.comp (he.comp hg))).subtype_mk _

/-- The same for the first component. -/
private lemma continuous_mk_fst_of_comp {X' α' β' γ' : Type*} [TopologicalSpace X'] [TopologicalSpace α']
    [TopologicalSpace β'] [TopologicalSpace γ'] {p q : γ' → Prop} {e : α' → Subtype q × β'} (he : Continuous e)
    {g : X' → α'} (hg : Continuous g) (hp : ∀ x, p (e (g x)).1.1) :
    Continuous fun x => (⟨(e (g x)).1.1, hp x⟩ : Subtype p) :=
  (continuous_subtype_val.comp (continuous_fst.comp (he.comp hg))).subtype_mk _

set_option maxHeartbeats 4000000 in
lemma continuous_outerCollarMid (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) :
    Continuous (A.outerCollarMid i) := by
  let S₁ : Set Q4OuterAnnulus := {w | (qHalfOfAnnulus w).1.2.2 ≤ 0}
  let S₂ : Set Q4OuterAnnulus := {w | 0 ≤ (qHalfOfAnnulus w).1.2.2 ∧ (qHalfOfAnnulus w).1.2.2 ≤ 1 / 3}
  let S₃ : Set Q4OuterAnnulus := {w | 1 / 3 ≤ (qHalfOfAnnulus w).1.2.2 ∧ (qHalfOfAnnulus w).1.2.2 ≤ 1 / 2}
  let S₄ : Set Q4OuterAnnulus := {w | 1 / 2 ≤ (qHalfOfAnnulus w).1.2.2}
  have hz_cont : Continuous (fun w : Q4OuterAnnulus => (qHalfOfAnnulus w).1.2.2) :=
    (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_qHalfOfAnnulus)))
  have hS₁ : IsClosed S₁ := isClosed_le hz_cont continuous_const
  have hS₂ : IsClosed S₂ := (isClosed_le continuous_const hz_cont).inter (isClosed_le hz_cont continuous_const)
  have hS₃ : IsClosed S₃ := (isClosed_le continuous_const hz_cont).inter (isClosed_le hz_cont continuous_const)
  have hS₄ : IsClosed S₄ := isClosed_le continuous_const hz_cont
  have hx_cont : Continuous (fun w : Q4OuterAnnulus => cubeToDiskFun (qHalfOfAnnulus w).1.1) :=
    continuous_cubeToDiskFun.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_qHalfOfAnnulus))
  have hy_cont : Continuous (fun w : Q4OuterAnnulus => cubeToDiskFun (qHalfOfAnnulus w).1.2.1) :=
    continuous_cubeToDiskFun.comp (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_qHalfOfAnnulus)))
  have hc₁ : ContinuousOn (A.outerCollarMid i) S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (S₁.domRestrict (A.outerCollarMid i)) = fun w : S₁ =>
        A.loBeltExt i
          (⟨(1 + tOfAnnulus w.1) • cubeToDiskFun (qHalfOfAnnulus w.1).1.1, by
            have ht := tOfAnnulus_mem w.1; have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w.1).1.1
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]), norm_cubeToDiskFun]
            nlinarith [hq5.1, ht.2]⟩,
           ⟨(modelH2ToDiskCap (A.r_y_pos i) ⟨(qHalfOfAnnulus w.1).1, by
              have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w.1).1.1
              have hw2 : (qHalfOfAnnulus w.1).1.2.2 ≤ 0 := w.2
              exact ⟨hq5.1, hq5.2.1, hq5.2.2.1, by linarith⟩⟩).2.1, by
              have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w.1).1.1
              have hw2 : (qHalfOfAnnulus w.1).1.2.2 ≤ 0 := w.2
              have hq2 : (qHalfOfAnnulus w.1).1 ∈ ModelH2 := ⟨hq5.1, hq5.2.1, hq5.2.2.1, by linarith⟩
              exact (modelH2ToDiskCap_mem_ModelBelt2 (A.r_y_pos i) ⟨_, hq2⟩).mpr
                ⟨hq2, by rcases (qHalfOfAnnulus_mem_inter w.1).2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩⟩) := by
      funext w; exact A.outerCollarMid_eq_region1 i w.1 w.2
    rw [hfun]
    refine (A.continuous_loBeltExt i).comp (Continuous.prodMk ?_ ?_)
    · exact (((continuous_const.add (continuous_tOfAnnulus.comp continuous_subtype_val)).smul
        (hx_cont.comp continuous_subtype_val))).subtype_mk _
    · refine continuous_mk_snd_of_comp (e := modelH2ToDiskCap (A.r_y_pos i))
        (modelH2ToDiskCap (A.r_y_pos i)).continuous ?_ _
      exact (continuous_subtype_val.comp (continuous_qHalfOfAnnulus.comp continuous_subtype_val)).subtype_mk _
  have hc₂ : ContinuousOn (A.outerCollarMid i) S₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (S₂.domRestrict (A.outerCollarMid i)) = fun w : S₂ =>
        let uv := cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus w.1).1.2.2) (tOfAnnulus w.1)
        A.loBeltExt i
          (⟨uv.1 • cubeToDiskFun (qHalfOfAnnulus w.1).1.1, by
            have ht := tOfAnnulus_mem w.1; have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w.1).1.1
            have hw2 : 0 ≤ (qHalfOfAnnulus w.1).1.2.2 ∧ (qHalfOfAnnulus w.1).1.2.2 ≤ 1 / 3 := w.2
            have huv := cornerCollarV_bounds (b := 3 / 2 - 3 / 2 * (qHalfOfAnnulus w.1).1.2.2)
              (by linarith [hw2.2]) (by linarith [hw2.1]) ht.1 ht.2
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [huv.1]), norm_cubeToDiskFun]
            nlinarith [hq5.1, huv.2.1]⟩,
           gnomonicN ((A.r_y i * uv.2) • cubeToDiskFun (qHalfOfAnnulus w.1).1.2.1)) := by
      funext w; exact A.outerCollarMid_eq_region2 i w.1 w.2.1 w.2.2
    rw [hfun]
    have hu : Continuous (fun w : S₂ => (1 + tOfAnnulus w.1)) :=
      continuous_const.add (continuous_tOfAnnulus.comp continuous_subtype_val)
    have hv : Continuous (fun w : S₂ => (1 - 2 * tOfAnnulus w.1) * (3 / 2 - 3 / 2 * (qHalfOfAnnulus w.1).1.2.2) + 3 * tOfAnnulus w.1) :=
      ((continuous_const.sub (continuous_const.mul (continuous_tOfAnnulus.comp continuous_subtype_val))).mul
        (continuous_const.sub (continuous_const.mul (hz_cont.comp continuous_subtype_val)))).add
        (continuous_const.mul (continuous_tOfAnnulus.comp continuous_subtype_val))
    exact (A.continuous_loBeltExt i).comp
      (((hu.smul (hx_cont.comp continuous_subtype_val)).subtype_mk _).prodMk
        (continuous_gnomonicN.comp ((continuous_const.mul hv).smul (hy_cont.comp continuous_subtype_val))))
  have hc₃ : ContinuousOn (A.outerCollarMid i) S₃ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (S₃.domRestrict (A.outerCollarMid i)) = fun w : S₃ =>
        let uv := cornerCollarH (3 * (qHalfOfAnnulus w.1).1.2.2) (tOfAnnulus w.1)
        A.hiAttExt i
          (gnomonicS ((A.r_x i * uv.1) • cubeToDiskFun (qHalfOfAnnulus w.1).1.1),
           ⟨uv.2 • cubeToDiskFun (qHalfOfAnnulus w.1).1.2.1, by
            have ht := tOfAnnulus_mem w.1; have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w.1).1.1
            have hw2 : 1 / 3 ≤ (qHalfOfAnnulus w.1).1.2.2 ∧ (qHalfOfAnnulus w.1).1.2.2 ≤ 1 / 2 := w.2
            have huv := cornerCollarH_bounds (a := 3 * (qHalfOfAnnulus w.1).1.2.2)
              (by linarith [hw2.1]) (by linarith [hw2.2]) ht.1 ht.2
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [huv.1]), norm_cubeToDiskFun]
            nlinarith [hq5.2.1, huv.2.1]⟩) := by
      funext w; exact A.outerCollarMid_eq_region3 i w.1 w.2.1 w.2.2
    rw [hfun]
    have hu : Continuous (fun w : S₃ => (1 - 2 * tOfAnnulus w.1) * (3 * (qHalfOfAnnulus w.1).1.2.2) + 3 * tOfAnnulus w.1) :=
      ((continuous_const.sub (continuous_const.mul (continuous_tOfAnnulus.comp continuous_subtype_val))).mul
        (continuous_const.mul (hz_cont.comp continuous_subtype_val))).add
        (continuous_const.mul (continuous_tOfAnnulus.comp continuous_subtype_val))
    have hv : Continuous (fun w : S₃ => (1 + tOfAnnulus w.1)) :=
      continuous_const.add (continuous_tOfAnnulus.comp continuous_subtype_val)
    exact (A.continuous_hiAttExt i).comp
      ((continuous_gnomonicS.comp ((continuous_const.mul hu).smul (hx_cont.comp continuous_subtype_val))).prodMk
        ((hv.smul (hy_cont.comp continuous_subtype_val)).subtype_mk _))
  have hc₄ : ContinuousOn (A.outerCollarMid i) S₄ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (S₄.domRestrict (A.outerCollarMid i)) = fun w : S₄ =>
        A.hiAttExt i
          (⟨(modelH3ToDiskCap (A.r_x_pos i) ⟨(qHalfOfAnnulus w.1).1, by
              have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w.1).1.1
              have hw2 : 1 / 2 ≤ (qHalfOfAnnulus w.1).1.2.2 := w.2
              exact ⟨hq5.1, hq5.2.1, by linarith, hq5.2.2.2⟩⟩).1.1, by
              have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w.1).1.1
              have hw2 : 1 / 2 ≤ (qHalfOfAnnulus w.1).1.2.2 := w.2
              have hq3 : (qHalfOfAnnulus w.1).1 ∈ ModelH3 := ⟨hq5.1, hq5.2.1, by linarith, hq5.2.2.2⟩
              exact (modelH3ToDiskCap_mem_ModelAttach3 (A.r_x_pos i) ⟨_, hq3⟩).mpr
                ⟨hq3, by rcases (qHalfOfAnnulus_mem_inter w.1).1.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩⟩,
           ⟨(1 + tOfAnnulus w.1) • cubeToDiskFun (qHalfOfAnnulus w.1).1.2.1, by
            have ht := tOfAnnulus_mem w.1; have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w.1).1.1
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]), norm_cubeToDiskFun]
            nlinarith [hq5.2.1, ht.2]⟩) := by
      funext w; exact A.outerCollarMid_eq_region4 i w.1 w.2
    rw [hfun]
    refine (A.continuous_hiAttExt i).comp (Continuous.prodMk ?_ ?_)
    · refine continuous_mk_fst_of_comp (e := modelH3ToDiskCap (A.r_x_pos i))
        (modelH3ToDiskCap (A.r_x_pos i)).continuous ?_ _
      exact (continuous_subtype_val.comp (continuous_qHalfOfAnnulus.comp continuous_subtype_val)).subtype_mk _
    · exact (((continuous_const.add (continuous_tOfAnnulus.comp continuous_subtype_val)).smul
        (hy_cont.comp continuous_subtype_val))).subtype_mk _
  have hcov : (Set.univ : Set Q4OuterAnnulus) ⊆ ((S₁ ∪ S₂) ∪ S₃) ∪ S₄ := by
    intro w _
    by_cases h0 : (qHalfOfAnnulus w).1.2.2 ≤ 0
    · exact Or.inl (Or.inl (Or.inl h0))
    · by_cases h13 : (qHalfOfAnnulus w).1.2.2 ≤ 1 / 3
      · exact Or.inl (Or.inl (Or.inr ⟨le_of_not_ge h0, h13⟩))
      · by_cases h12 : (qHalfOfAnnulus w).1.2.2 ≤ 1 / 2
        · exact Or.inl (Or.inr ⟨le_of_not_ge h13, h12⟩)
        · exact Or.inr (le_of_not_ge h12)
  exact continuousOn_univ.mp
    ((((hc₁.union_of_isClosed hc₂ hS₁ hS₂).union_of_isClosed hc₃ (hS₁.union hS₂) hS₃).union_of_isClosed
      hc₄ ((hS₁.union hS₂).union hS₃) hS₄).mono hcov)

/-- Every point of `outerCollarMid i w` lies in `LoFlowCod` (`M_mid \ ⋃ k, int(LoBelt k)`). -/
lemma outerCollarMid_mem_LoFlowCod (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) (w : Q4OuterAnnulus) :
    A.outerCollarMid i w ∈ A.LoFlowCod := by
  have ht := tOfAnnulus_mem w
  by_cases h0 : (qHalfOfAnnulus w).1.2.2 ≤ 0
  · rw [A.outerCollarMid_eq_region1 i w h0]
    refine A.loBeltExt_mem_LoFlowCod i _ ?_ _
    have hx1 : supNorm (qHalfOfAnnulus w).1.1 = 1 := qHalf_supNorm_x_eq_one_of_z_le_half w (by linarith)
    change 1 ≤ ‖(1 + tOfAnnulus w) • cubeToDiskFun (qHalfOfAnnulus w).1.1‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]), norm_cubeToDiskFun, hx1, mul_one]
    linarith [ht.1]
  · by_cases h13 : (qHalfOfAnnulus w).1.2.2 ≤ 1 / 3
    · rw [A.outerCollarMid_eq_region2 i w (le_of_not_ge h0) h13]
      refine A.loBeltExt_mem_LoFlowCod i _ ?_ _
      have hx1 : supNorm (qHalfOfAnnulus w).1.1 = 1 := qHalf_supNorm_x_eq_one_of_z_le_half w (by linarith)
      have huv := cornerCollarV_bounds (b := 3 / 2 - 3 / 2 * (qHalfOfAnnulus w).1.2.2) (by linarith) (by linarith [not_le.mp h0]) ht.1 ht.2
      change 1 ≤ ‖(cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).1 •
        cubeToDiskFun (qHalfOfAnnulus w).1.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [huv.1]), norm_cubeToDiskFun, hx1, mul_one]
      exact huv.1
    · by_cases h12 : (qHalfOfAnnulus w).1.2.2 ≤ 1 / 2
      · rw [A.outerCollarMid_eq_region3 i w (le_of_not_ge h13) h12]
        have hx1 : supNorm (qHalfOfAnnulus w).1.1 = 1 := qHalf_supNorm_x_eq_one_of_z_le_half w h12
        have hy1 : supNorm (qHalfOfAnnulus w).1.2.1 = 1 := qHalf_supNorm_y_eq_one_of_z_ge_zero w (by linarith [not_le.mp h13])
        have huv := cornerCollarH_bounds (a := 3 * (qHalfOfAnnulus w).1.2.2) (by linarith [not_le.mp h13]) (by linarith) ht.1 ht.2
        refine A.hiAttExt_mem_LoFlowCod_of_norm_ge_one i _ _ ?_ ?_
        · change 1 ≤ ‖(cornerCollarH (3 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).2 •
            cubeToDiskFun (qHalfOfAnnulus w).1.2.1‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [huv.1]), norm_cubeToDiskFun, hy1, mul_one]
          exact huv.1
        · intro x hx hEq
          have harg := gnomonicS_inj hEq
          have hnorm := congrArg norm harg
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (mul_pos (A.r_x_pos i) (by linarith [huv.1, huv.2.2.1])),
            abs_of_pos (A.r_x_pos i), norm_cubeToDiskFun, hx1, mul_one] at hnorm
          nlinarith [A.r_x_pos i, huv.1, huv.2.2.1]
      · rw [A.outerCollarMid_eq_region4 i w (le_of_not_ge h12)]
        have hy1 : supNorm (qHalfOfAnnulus w).1.2.1 = 1 := qHalf_supNorm_y_eq_one_of_z_ge_zero w (by linarith [not_le.mp h12])
        have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w).1.1
        have hq3 : (qHalfOfAnnulus w).1 ∈ ModelH3 := ⟨hq5.1, hq5.2.1, by linarith [not_le.mp h12], hq5.2.2.2⟩
        have hqAtt3 : (qHalfOfAnnulus w).1 ∈ ModelAttach3 :=
          ⟨hq3, by rcases (qHalfOfAnnulus_mem_inter w).1.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
        refine A.hiAttExt_mem_LoFlowCod_of_norm_ge_one i _ _ ?_ ?_
        · change 1 ≤ ‖(1 + tOfAnnulus w) • cubeToDiskFun (qHalfOfAnnulus w).1.2.1‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]), norm_cubeToDiskFun, hy1, mul_one]
          linarith [ht.1]
        · intro x hx hEq
          have hzgt := modelH3ToDiskCap_gt_neg_capEdgeZ_of_z_gt_half (A.r_x_pos i) ⟨_, hqAtt3⟩ (not_le.mp h12)
          have hz2 : (modelH3ToDiskCap (A.r_x_pos i) ⟨(qHalfOfAnnulus w).1, hq3⟩).1.1 2 =
              -(1 / Real.sqrt (‖A.r_x i • x.1‖ ^ 2 + 1)) := by
            have h := congrArg (fun p : unitSphere 3 => p.1 2) hEq
            simpa [gnomonicS_apply_2] using h
          rw [hz2] at hzgt
          have hnorm_le : ‖A.r_x i • x.1‖ ≤ 3 * A.r_x i / 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (A.r_x_pos i)]
            nlinarith [A.r_x_pos i, hx]
          have hce_le : capEdgeZ (A.r_x i) ≤ 1 / Real.sqrt (‖A.r_x i • x.1‖ ^ 2 + 1) := by
            unfold capEdgeZ
            refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
            nlinarith [norm_nonneg (A.r_x i • x.1), A.r_x_pos i]
          linarith

/-- At the inner rim `supNorm4 w = 1/2` (`t = 0`), `outerCollarMid i w` agrees identically with
`Lo.belt2 i` on `ModelA2 ∩ B4Top` and `Hi.attach3 (perm i)` on `ModelA3 ∩ B4Top`! -/
lemma outerCollarMid_at_half_A2 (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) (w : Q4OuterAnnulus)
    (hw : supNorm4 w.1.1 = 1 / 2) (hA2 : (gOuterAttHomeo.symm w.1).1 ∈ ModelA2) :
    let q := gOuterAttHomeo.symm w.1
    have hTop : q.1 ∈ B4Top := ((gOuterAttHomeo_eq_half_iff q).mp (by rw [gOuterAttHomeo.apply_symm_apply]; exact hw)).2
    A.outerCollarMid i w = A.lo.belt2 i ⟨q.1, ⟨hA2.1, by rcases hTop.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩⟩ := by
  intro q hTop
  have hqh : qHalfOfAnnulus w = q := qHalfOfAnnulus_of_eq_half w hw
  have ht0 : tOfAnnulus w = 0 := by unfold tOfAnnulus; linarith
  by_cases h0 : q.1.2.2 ≤ 0
  · rw [A.outerCollarMid_eq_region1 i w (hqh.symm ▸ h0), A.loBelt_eq]
    congr 1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (1 + tOfAnnulus w) • cubeToDiskFun (qHalfOfAnnulus w).1.1 = cubeToDiskFun q.1.1
      rw [ht0, hqh]; norm_num
    · change (modelH2ToDiskCap (A.r_y_pos i) ⟨(qHalfOfAnnulus w).1, _⟩).2.1 =
        (modelH2ToDiskCap (A.r_y_pos i) ⟨q.1, hA2.1⟩).2.1
      have hq_m : (⟨(qHalfOfAnnulus w).1, by
          have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w).1.1
          exact ⟨hq5.1, hq5.2.1, hq5.2.2.1, by linarith [show (qHalfOfAnnulus w).1.2.2 ≤ 0 from hqh.symm ▸ h0]⟩⟩ : ModelH2) =
          ⟨q.1, hA2.1⟩ := Subtype.ext (congrArg (fun x : OuterB4Att => x.1) hqh)
      exact congrArg (fun x : ModelH2 => (modelH2ToDiskCap (A.r_y_pos i) x).2.1) hq_m
  · have hz13 : q.1.2.2 ≤ 1 / 3 := hA2.1.2.2.2
    rw [A.outerCollarMid_eq_region2 i w (hqh.symm ▸ le_of_not_ge h0) (hqh.symm ▸ hz13), A.loBelt_eq]
    have hy1 : supNorm q.1.2.1 = 1 := hTop.2.resolve_right (by linarith [not_le.mp h0])
    have hside := modelH2ToDiskCap_on_sideCollar (A.r_y_pos i) q.1.1 q.1.2.1 hA2.1.1 hy1
      (le_of_not_ge h0) hz13
    have hsub : (⟨q.1, hA2.1⟩ : ModelH2) = ⟨(q.1.1, q.1.2.1, q.1.2.2), hA2.1.1, le_of_eq hy1, by linarith [not_le.mp h0], hz13⟩ := rfl
    congr 1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (cornerCollarV _ (tOfAnnulus w)).1 • cubeToDiskFun (qHalfOfAnnulus w).1.1 = cubeToDiskFun q.1.1
      rw [ht0, hqh]; unfold cornerCollarV; norm_num
    · change (gnomonicN ((A.r_y i * (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).2) •
        cubeToDiskFun (qHalfOfAnnulus w).1.2.1)).1 = (modelH2ToDiskCap (A.r_y_pos i) ⟨q.1, hA2.1⟩).2.1
      rw [hsub, hside.2, hqh, ht0]
      have hv : (cornerCollarV (3 / 2 - 3 / 2 * q.1.2.2) 0).2 = 3 / 2 - 3 / 2 * q.1.2.2 := by
        unfold cornerCollarV; ring
      rw [hv]
      have hpos : 0 < 3 / 2 - 3 / 2 * q.1.2.2 := by linarith
      have hne : q.1.2.1 ≠ 0 := fun h => by rw [h, supNorm_zero] at hy1; norm_num at hy1
      have hcd : cubeToDiskFun ((3 / 2 - 3 / 2 * q.1.2.2) • q.1.2.1) =
          (3 / 2 - 3 / 2 * q.1.2.2) • cubeToDiskFun q.1.2.1 := by
        unfold cubeToDiskFun
        rw [ite_eq_right (smul_ne_zero hpos.ne' hne), ite_eq_right hne,
          supNorm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, smul_smul, smul_smul]
        congr 1; field_simp [(norm_pos_iff.mpr hne).ne']
      rw [hcd, smul_smul]

lemma outerCollarMid_at_half_A3 (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) (w : Q4OuterAnnulus)
    (hw : supNorm4 w.1.1 = 1 / 2) (hA3 : (gOuterAttHomeo.symm w.1).1 ∈ ModelA3) :
    let q := gOuterAttHomeo.symm w.1
    A.outerCollarMid i w =
      (A.hi.attach3 (A.perm i) ⟨q.1, ⟨hA3.1, by rcases hA3.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩⟩).1 := by
  intro q
  have hqh : qHalfOfAnnulus w = q := qHalfOfAnnulus_of_eq_half w hw
  have ht0 : tOfAnnulus w = 0 := by unfold tOfAnnulus; linarith
  by_cases h12 : q.1.2.2 ≤ 1 / 2
  · rw [A.outerCollarMid_eq_region3 i w (hqh.symm ▸ hA3.1.2.2.1) (hqh.symm ▸ h12), A.hiAtt_eq]
    have hx1 : supNorm q.1.1 = 1 := hA3.2.resolve_right (by linarith)
    have hside := modelH3ToDiskCap_on_sideCollar (A.r_x_pos i) q.1.1 q.1.2.1 hx1 hA3.1.2.1 hA3.1.2.2.1 h12
    have hsub : (⟨q.1, hA3.1⟩ : ModelH3) = ⟨(q.1.1, q.1.2.1, q.1.2.2), le_of_eq hx1, hA3.1.2.1, hA3.1.2.2.1, by linarith⟩ := rfl
    congr 1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (gnomonicS ((A.r_x i * (cornerCollarH (3 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).1) •
        cubeToDiskFun (qHalfOfAnnulus w).1.1)).1 = (modelH3ToDiskCap (A.r_x_pos i) ⟨q.1, hA3.1⟩).1.1
      rw [hsub, hside.1, hqh, ht0]
      have hu : (cornerCollarH (3 * q.1.2.2) 0).1 = 3 * q.1.2.2 := by unfold cornerCollarH; ring
      rw [hu]
      have hpos : 0 < 3 * q.1.2.2 := by linarith [hA3.1.2.2.1]
      have hne : q.1.1 ≠ 0 := fun h => by rw [h, supNorm_zero] at hx1; norm_num at hx1
      have hcd : cubeToDiskFun ((3 * q.1.2.2) • q.1.1) = (3 * q.1.2.2) • cubeToDiskFun q.1.1 := by
        unfold cubeToDiskFun
        rw [ite_eq_right (smul_ne_zero hpos.ne' hne), ite_eq_right hne,
          supNorm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, smul_smul, smul_smul]
        congr 1; field_simp [(norm_pos_iff.mpr hne).ne']
      rw [hcd, smul_smul]
    · change (cornerCollarH _ (tOfAnnulus w)).2 • cubeToDiskFun (qHalfOfAnnulus w).1.2.1 = cubeToDiskFun q.1.2.1
      rw [ht0, hqh]; unfold cornerCollarH; norm_num
  · rw [A.outerCollarMid_eq_region4 i w (hqh.symm ▸ le_of_not_ge h12), A.hiAtt_eq]
    congr 1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (modelH3ToDiskCap (A.r_x_pos i) ⟨(qHalfOfAnnulus w).1, _⟩).1.1 =
        (modelH3ToDiskCap (A.r_x_pos i) ⟨q.1, hA3.1⟩).1.1
      have hq_m : (⟨(qHalfOfAnnulus w).1, by
          have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w).1.1
          exact ⟨hq5.1, hq5.2.1, by linarith [show 1 / 2 ≤ (qHalfOfAnnulus w).1.2.2 from hqh.symm ▸ le_of_not_ge h12], hq5.2.2.2⟩⟩ : ModelH3) =
          ⟨q.1, hA3.1⟩ := Subtype.ext (congrArg (fun x : OuterB4Att => x.1) hqh)
      exact congrArg (fun x : ModelH3 => (modelH3ToDiskCap (A.r_x_pos i) x).1.1) hq_m
    · change (1 + tOfAnnulus w) • cubeToDiskFun (qHalfOfAnnulus w).1.2.1 = cubeToDiskFun q.1.2.1
      rw [ht0, hqh]; norm_num

private lemma gnomonicN_height_ge_capEdgeZ (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    (j : ι) (v : Euc 2) (hv : ‖v‖ ≤ 3 / 2) :
    capEdgeZ (A.r_y j) ≤ (gnomonicN (A.r_y j • v)).1 2 := by
  rw [gnomonicN_apply_2]; unfold capEdgeZ
  refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (A.r_y_pos j)]
  have hle1 : A.r_y j * ‖v‖ ≤ 3 * A.r_y j / 2 := by nlinarith [A.r_y_pos j, hv]
  nlinarith [hle1, mul_nonneg (A.r_y_pos j).le (norm_nonneg v), A.r_y_pos j]

private lemma gnomonicS_height_le_neg_capEdgeZ (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    (j : ι) (u : Euc 2) (hu : ‖u‖ ≤ 3 / 2) :
    (gnomonicS (A.r_x j • u)).1 2 ≤ -(capEdgeZ (A.r_x j)) := by
  rw [gnomonicS_apply_2]; unfold capEdgeZ
  have hle : 1 / Real.sqrt ((3 * A.r_x j / 2) ^ 2 + 1) ≤ 1 / Real.sqrt (‖A.r_x j • u‖ ^ 2 + 1) := by
    refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (A.r_x_pos j)]
    have hle1 : A.r_x j * ‖u‖ ≤ 3 * A.r_x j / 2 := by nlinarith [A.r_x_pos j, hu]
    nlinarith [hle1, mul_nonneg (A.r_x_pos j).le (norm_nonneg u), A.r_x_pos j]
  linarith

private lemma norm_smul_cubeToDiskFun_of_supNorm_eq_one {c : ℝ} {v : Euc 2}
    (hc : 0 < c) (hv : supNorm v = 1) : ‖c • cubeToDiskFun v‖ = c := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, norm_cubeToDiskFun, hv, mul_one]

private lemma outerCollarMid_both_lo_eq_iff (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    (i k : ι) (wa wb : Q4OuterAnnulus)
    (ha : (qHalfOfAnnulus wa).1.2.2 ≤ 1 / 3) (hb : (qHalfOfAnnulus wb).1.2.2 ≤ 1 / 3)
    (hE : A.outerCollarMid i wa = A.outerCollarMid k wb) : i = k ∧ wa = wb := by
  have hta := tOfAnnulus_mem wa; have htb := tOfAnnulus_mem wb
  have hxa1 : supNorm (qHalfOfAnnulus wa).1.1 = 1 := qHalf_supNorm_x_eq_one_of_z_le_half wa (by linarith)
  have hxb1 : supNorm (qHalfOfAnnulus wb).1.1 = 1 := qHalf_supNorm_x_eq_one_of_z_le_half wb (by linarith)
  have hqa5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter wa).1.1
  have hqb5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter wb).1.1
  have hik : i = k := by
    by_contra hne
    have h1 : A.outerCollarMid i wa ∈ Set.range (A.loBeltExt i) := by
      by_cases h0 : (qHalfOfAnnulus wa).1.2.2 ≤ 0
      · rw [A.outerCollarMid_eq_region1 i wa h0]; exact ⟨_, rfl⟩
      · rw [A.outerCollarMid_eq_region2 i wa (le_of_not_ge h0) ha]; exact ⟨_, rfl⟩
    have h2 : A.outerCollarMid i wa ∈ Set.range (A.loBeltExt k) := by
      rw [hE]
      by_cases h0 : (qHalfOfAnnulus wb).1.2.2 ≤ 0
      · rw [A.outerCollarMid_eq_region1 k wb h0]; exact ⟨_, rfl⟩
      · rw [A.outerCollarMid_eq_region2 k wb (le_of_not_ge h0) hb]; exact ⟨_, rfl⟩
    exact Set.disjoint_left.mp (A.disjoint_loBeltExt hne) h1 h2
  subst hik; refine ⟨rfl, ?_⟩
  by_cases ha0 : (qHalfOfAnnulus wa).1.2.2 < 0
  · by_cases hb0 : (qHalfOfAnnulus wb).1.2.2 < 0
    · rw [A.outerCollarMid_eq_region1 i wa (le_of_lt ha0), A.outerCollarMid_eq_region1 i wb (le_of_lt hb0)] at hE
      have harg := A.injective_loBeltExt i hE
      have hx_eq : (1 + tOfAnnulus wa) • cubeToDiskFun (qHalfOfAnnulus wa).1.1 =
          (1 + tOfAnnulus wb) • cubeToDiskFun (qHalfOfAnnulus wb).1.1 := congrArg (fun p => p.1.1) harg
      have hnorm_eq := congrArg norm hx_eq
      rw [norm_smul_cubeToDiskFun_of_supNorm_eq_one (by linarith [hta.1]) hxa1,
        norm_smul_cubeToDiskFun_of_supNorm_eq_one (by linarith [htb.1]) hxb1] at hnorm_eq
      have ht_eq : tOfAnnulus wa = tOfAnnulus wb := by linarith
      rw [ht_eq] at hx_eq
      have hcd_x : cubeToDiskFun (qHalfOfAnnulus wa).1.1 = cubeToDiskFun (qHalfOfAnnulus wb).1.1 :=
        smul_right_injective (Euc 2) (by linarith [htb.1] : (1 + tOfAnnulus wb : ℝ) ≠ 0) hx_eq
      have hθ_eq : (modelH2ToDiskCap (A.r_y_pos i) ⟨(qHalfOfAnnulus wa).1, ⟨hqa5.1, hqa5.2.1, hqa5.2.2.1, by linarith⟩⟩).2.1 =
          (modelH2ToDiskCap (A.r_y_pos i) ⟨(qHalfOfAnnulus wb).1, ⟨hqb5.1, hqb5.2.1, hqb5.2.2.1, by linarith⟩⟩).2.1 :=
        congrArg (fun p => p.2.1) harg
      have hq2_eq : (⟨(qHalfOfAnnulus wa).1, ⟨hqa5.1, hqa5.2.1, hqa5.2.2.1, by linarith⟩⟩ : ModelH2) =
          ⟨(qHalfOfAnnulus wb).1, ⟨hqb5.1, hqb5.2.1, hqb5.2.2.1, by linarith⟩⟩ :=
        (modelH2ToDiskCap (A.r_y_pos i)).injective (Prod.ext (Subtype.ext hcd_x) (Subtype.ext hθ_eq))
      exact annulus_eq_of_qHalf_and_t (Subtype.ext (congrArg (fun x : ModelH2 => x.1) hq2_eq)) ht_eq
    · rw [A.outerCollarMid_eq_region1 i wa (le_of_lt ha0), A.outerCollarMid_eq_region2 i wb (not_lt.mp hb0) hb] at hE
      have harg := A.injective_loBeltExt i hE
      have hqa2 : (qHalfOfAnnulus wa).1 ∈ ModelH2 := ⟨hqa5.1, hqa5.2.1, hqa5.2.2.1, by linarith⟩
      have hqaB : (qHalfOfAnnulus wa).1 ∈ ModelBelt2 :=
        ⟨hqa2, by rcases (qHalfOfAnnulus_mem_inter wa).2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
      have hlt := modelH2ToDiskCap_lt_capEdgeZ_of_z_lt_zero (A.r_y_pos i) ⟨_, hqaB⟩ ha0
      have huv := cornerCollarV_bounds (b := 3 / 2 - 3 / 2 * (qHalfOfAnnulus wb).1.2.2) (by linarith) (by linarith [not_lt.mp hb0]) htb.1 htb.2
      have hge := A.gnomonicN_height_ge_capEdgeZ i ((cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).2 •
          cubeToDiskFun (qHalfOfAnnulus wb).1.2.1) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [huv.1, huv.2.2.1]), norm_cubeToDiskFun]
        nlinarith [hqb5.2.1, huv.2.2.2])
      have h2 : (modelH2ToDiskCap (A.r_y_pos i) ⟨(qHalfOfAnnulus wa).1, hqa2⟩).2.1 2 =
          (gnomonicN (A.r_y i • ((cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).2 •
            cubeToDiskFun (qHalfOfAnnulus wb).1.2.1))).1 2 := by
        have := congrArg (fun p => p.2.1 2) harg; simpa [smul_smul] using this
      linarith
  · by_cases hb0 : (qHalfOfAnnulus wb).1.2.2 < 0
    · rw [A.outerCollarMid_eq_region2 i wa (not_lt.mp ha0) ha, A.outerCollarMid_eq_region1 i wb (le_of_lt hb0)] at hE
      have harg := A.injective_loBeltExt i hE
      have hqb2 : (qHalfOfAnnulus wb).1 ∈ ModelH2 := ⟨hqb5.1, hqb5.2.1, hqb5.2.2.1, by linarith⟩
      have hqbB : (qHalfOfAnnulus wb).1 ∈ ModelBelt2 :=
        ⟨hqb2, by rcases (qHalfOfAnnulus_mem_inter wb).2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
      have hlt := modelH2ToDiskCap_lt_capEdgeZ_of_z_lt_zero (A.r_y_pos i) ⟨_, hqbB⟩ hb0
      have huv := cornerCollarV_bounds (b := 3 / 2 - 3 / 2 * (qHalfOfAnnulus wa).1.2.2) (by linarith) (by linarith [not_lt.mp ha0]) hta.1 hta.2
      have hge := A.gnomonicN_height_ge_capEdgeZ i ((cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).2 •
          cubeToDiskFun (qHalfOfAnnulus wa).1.2.1) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [huv.1, huv.2.2.1]), norm_cubeToDiskFun]
        nlinarith [hqa5.2.1, huv.2.2.2])
      have h2 : (modelH2ToDiskCap (A.r_y_pos i) ⟨(qHalfOfAnnulus wb).1, hqb2⟩).2.1 2 =
          (gnomonicN (A.r_y i • ((cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).2 •
            cubeToDiskFun (qHalfOfAnnulus wa).1.2.1))).1 2 := by
        have := (congrArg (fun p => p.2.1 2) harg).symm; simpa [smul_smul] using this
      linarith
    · rw [A.outerCollarMid_eq_region2 i wa (not_lt.mp ha0) ha, A.outerCollarMid_eq_region2 i wb (not_lt.mp hb0) hb] at hE
      have harg := A.injective_loBeltExt i hE
      have hya1 : supNorm (qHalfOfAnnulus wa).1.2.1 = 1 := qHalf_supNorm_y_eq_one_of_z_ge_zero wa (not_lt.mp ha0)
      have hyb1 : supNorm (qHalfOfAnnulus wb).1.2.1 = 1 := qHalf_supNorm_y_eq_one_of_z_ge_zero wb (not_lt.mp hb0)
      have huva := cornerCollarV_bounds (b := 3 / 2 - 3 / 2 * (qHalfOfAnnulus wa).1.2.2) (by linarith) (by linarith [not_lt.mp ha0]) hta.1 hta.2
      have huvb := cornerCollarV_bounds (b := 3 / 2 - 3 / 2 * (qHalfOfAnnulus wb).1.2.2) (by linarith) (by linarith [not_lt.mp hb0]) htb.1 htb.2
      have hx_eq : (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).1 •
            cubeToDiskFun (qHalfOfAnnulus wa).1.1 =
          (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).1 •
            cubeToDiskFun (qHalfOfAnnulus wb).1.1 := congrArg (fun p => p.1.1) harg
      have hy_eq : (A.r_y i * (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).2) •
            cubeToDiskFun (qHalfOfAnnulus wa).1.2.1 =
          (A.r_y i * (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).2) •
            cubeToDiskFun (qHalfOfAnnulus wb).1.2.1 := gnomonicN_inj (congrArg Prod.snd harg)
      have hu_eq : (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).1 =
          (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).1 := by
        have hn := congrArg norm hx_eq
        rwa [norm_smul_cubeToDiskFun_of_supNorm_eq_one (by linarith [huva.1]) hxa1,
          norm_smul_cubeToDiskFun_of_supNorm_eq_one (by linarith [huvb.1]) hxb1] at hn
      have hv_eq : (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).2 =
          (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).2 := by
        have hn := congrArg norm hy_eq
        rw [norm_smul_cubeToDiskFun_of_supNorm_eq_one (mul_pos (A.r_y_pos i) (by linarith [huva.1, huva.2.2.1])) hya1,
          norm_smul_cubeToDiskFun_of_supNorm_eq_one (mul_pos (A.r_y_pos i) (by linarith [huvb.1, huvb.2.2.1])) hyb1] at hn
        exact mul_left_cancel₀ (A.r_y_pos i).ne' hn
      obtain ⟨hb_eq, ht_eq⟩ := cornerCollarV_inj hta.2 (Prod.ext hu_eq hv_eq)
      have hz_eq : (qHalfOfAnnulus wa).1.2.2 = (qHalfOfAnnulus wb).1.2.2 := by linarith
      rw [hu_eq] at hx_eq; rw [hv_eq] at hy_eq
      have hne_u : (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).1 ≠ 0 :=
        by linarith [huvb.1]
      have hx_val : (qHalfOfAnnulus wa).1.1 = (qHalfOfAnnulus wb).1.1 := by
        have hcd := smul_right_injective (Euc 2) hne_u hx_eq
        simpa [diskToCube_cubeToDisk] using congrArg diskToCubeFun hcd
      have hy_val : (qHalfOfAnnulus wa).1.2.1 = (qHalfOfAnnulus wb).1.2.1 := by
        have hcd := smul_right_injective (Euc 2) (mul_pos (A.r_y_pos i) (by linarith [huvb.1, huvb.2.2.1])).ne' hy_eq
        simpa [diskToCube_cubeToDisk] using congrArg diskToCubeFun hcd
      exact annulus_eq_of_qHalf_and_t (Subtype.ext (Prod.ext hx_val (Prod.ext hy_val hz_eq))) ht_eq

private lemma outerCollarMid_both_hi_eq_iff (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    (i k : ι) (wa wb : Q4OuterAnnulus)
    (ha : 1 / 3 ≤ (qHalfOfAnnulus wa).1.2.2) (hb : 1 / 3 ≤ (qHalfOfAnnulus wb).1.2.2)
    (hE : A.outerCollarMid i wa = A.outerCollarMid k wb) : i = k ∧ wa = wb := by
  have hta := tOfAnnulus_mem wa; have htb := tOfAnnulus_mem wb
  have hya1 : supNorm (qHalfOfAnnulus wa).1.2.1 = 1 := qHalf_supNorm_y_eq_one_of_z_ge_zero wa (by linarith)
  have hyb1 : supNorm (qHalfOfAnnulus wb).1.2.1 = 1 := qHalf_supNorm_y_eq_one_of_z_ge_zero wb (by linarith)
  have hqa5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter wa).1.1
  have hqb5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter wb).1.1
  have hik : i = k := by
    by_contra hne
    have h1 : A.outerCollarMid i wa ∈ Set.range (A.hiAttExt i) := by
      by_cases h12 : (qHalfOfAnnulus wa).1.2.2 ≤ 1 / 2
      · rw [A.outerCollarMid_eq_region3 i wa ha h12]; exact ⟨_, rfl⟩
      · rw [A.outerCollarMid_eq_region4 i wa (le_of_not_ge h12)]; exact ⟨_, rfl⟩
    have h2 : A.outerCollarMid i wa ∈ Set.range (A.hiAttExt k) := by
      rw [hE]
      by_cases h12 : (qHalfOfAnnulus wb).1.2.2 ≤ 1 / 2
      · rw [A.outerCollarMid_eq_region3 k wb hb h12]; exact ⟨_, rfl⟩
      · rw [A.outerCollarMid_eq_region4 k wb (le_of_not_ge h12)]; exact ⟨_, rfl⟩
    exact Set.disjoint_left.mp (A.disjoint_hiAttExt hne) h1 h2
  subst hik; refine ⟨rfl, ?_⟩
  by_cases ha12 : 1 / 2 < (qHalfOfAnnulus wa).1.2.2
  · by_cases hb12 : 1 / 2 < (qHalfOfAnnulus wb).1.2.2
    · rw [A.outerCollarMid_eq_region4 i wa (le_of_lt ha12), A.outerCollarMid_eq_region4 i wb (le_of_lt hb12)] at hE
      have harg := A.injective_hiAttExt i hE
      have hy_eq : (1 + tOfAnnulus wa) • cubeToDiskFun (qHalfOfAnnulus wa).1.2.1 =
          (1 + tOfAnnulus wb) • cubeToDiskFun (qHalfOfAnnulus wb).1.2.1 := congrArg (fun p => p.2.1) harg
      have hnorm_eq := congrArg norm hy_eq
      rw [norm_smul_cubeToDiskFun_of_supNorm_eq_one (by linarith [hta.1]) hya1,
        norm_smul_cubeToDiskFun_of_supNorm_eq_one (by linarith [htb.1]) hyb1] at hnorm_eq
      have ht_eq : tOfAnnulus wa = tOfAnnulus wb := by linarith
      rw [ht_eq] at hy_eq
      have hcd_y : cubeToDiskFun (qHalfOfAnnulus wa).1.2.1 = cubeToDiskFun (qHalfOfAnnulus wb).1.2.1 :=
        smul_right_injective (Euc 2) (by linarith [htb.1] : (1 + tOfAnnulus wb : ℝ) ≠ 0) hy_eq
      have hθ_eq : (modelH3ToDiskCap (A.r_x_pos i) ⟨(qHalfOfAnnulus wa).1, ⟨hqa5.1, hqa5.2.1, ha, hqa5.2.2.2⟩⟩).1.1 =
          (modelH3ToDiskCap (A.r_x_pos i) ⟨(qHalfOfAnnulus wb).1, ⟨hqb5.1, hqb5.2.1, hb, hqb5.2.2.2⟩⟩).1.1 :=
        congrArg (fun p => p.1.1) harg
      have hq3_eq : (⟨(qHalfOfAnnulus wa).1, ⟨hqa5.1, hqa5.2.1, ha, hqa5.2.2.2⟩⟩ : ModelH3) =
          ⟨(qHalfOfAnnulus wb).1, ⟨hqb5.1, hqb5.2.1, hb, hqb5.2.2.2⟩⟩ :=
        (modelH3ToDiskCap (A.r_x_pos i)).injective (Prod.ext (Subtype.ext hθ_eq) (Subtype.ext hcd_y))
      exact annulus_eq_of_qHalf_and_t (Subtype.ext (congrArg (fun x : ModelH3 => x.1) hq3_eq)) ht_eq
    · rw [A.outerCollarMid_eq_region4 i wa (le_of_lt ha12), A.outerCollarMid_eq_region3 i wb hb (not_lt.mp hb12)] at hE
      have harg := A.injective_hiAttExt i hE
      have hqa3 : (qHalfOfAnnulus wa).1 ∈ ModelH3 := ⟨hqa5.1, hqa5.2.1, ha, hqa5.2.2.2⟩
      have hqaA3 : (qHalfOfAnnulus wa).1 ∈ ModelAttach3 :=
        ⟨hqa3, by rcases (qHalfOfAnnulus_mem_inter wa).1.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
      have hgt := modelH3ToDiskCap_gt_neg_capEdgeZ_of_z_gt_half (A.r_x_pos i) ⟨_, hqaA3⟩ ha12
      have huv := cornerCollarH_bounds (a := 3 * (qHalfOfAnnulus wb).1.2.2) (by linarith) (by linarith [not_lt.mp hb12]) htb.1 htb.2
      have hle := A.gnomonicS_height_le_neg_capEdgeZ i ((cornerCollarH (3 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).1 •
          cubeToDiskFun (qHalfOfAnnulus wb).1.1) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [huv.1, huv.2.2.1]), norm_cubeToDiskFun]
        nlinarith [hqb5.1, huv.2.2.2])
      have h2 : (modelH3ToDiskCap (A.r_x_pos i) ⟨(qHalfOfAnnulus wa).1, hqa3⟩).1.1 2 =
          (gnomonicS (A.r_x i • ((cornerCollarH (3 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).1 •
            cubeToDiskFun (qHalfOfAnnulus wb).1.1))).1 2 := by
        have := congrArg (fun p => p.1.1 2) harg; simpa [smul_smul] using this
      linarith
  · by_cases hb12 : 1 / 2 < (qHalfOfAnnulus wb).1.2.2
    · rw [A.outerCollarMid_eq_region3 i wa ha (not_lt.mp ha12), A.outerCollarMid_eq_region4 i wb (le_of_lt hb12)] at hE
      have harg := A.injective_hiAttExt i hE
      have hqb3 : (qHalfOfAnnulus wb).1 ∈ ModelH3 := ⟨hqb5.1, hqb5.2.1, hb, hqb5.2.2.2⟩
      have hqbA3 : (qHalfOfAnnulus wb).1 ∈ ModelAttach3 :=
        ⟨hqb3, by rcases (qHalfOfAnnulus_mem_inter wb).1.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
      have hgt := modelH3ToDiskCap_gt_neg_capEdgeZ_of_z_gt_half (A.r_x_pos i) ⟨_, hqbA3⟩ hb12
      have huv := cornerCollarH_bounds (a := 3 * (qHalfOfAnnulus wa).1.2.2) (by linarith) (by linarith [not_lt.mp ha12]) hta.1 hta.2
      have hle := A.gnomonicS_height_le_neg_capEdgeZ i ((cornerCollarH (3 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).1 •
          cubeToDiskFun (qHalfOfAnnulus wa).1.1) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [huv.1, huv.2.2.1]), norm_cubeToDiskFun]
        nlinarith [hqa5.1, huv.2.2.2])
      have h2 : (modelH3ToDiskCap (A.r_x_pos i) ⟨(qHalfOfAnnulus wb).1, hqb3⟩).1.1 2 =
          (gnomonicS (A.r_x i • ((cornerCollarH (3 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).1 •
            cubeToDiskFun (qHalfOfAnnulus wa).1.1))).1 2 := by
        have := (congrArg (fun p => p.1.1 2) harg).symm; simpa [smul_smul] using this
      linarith
    · rw [A.outerCollarMid_eq_region3 i wa ha (not_lt.mp ha12), A.outerCollarMid_eq_region3 i wb hb (not_lt.mp hb12)] at hE
      have harg := A.injective_hiAttExt i hE
      have hxa1 : supNorm (qHalfOfAnnulus wa).1.1 = 1 := qHalf_supNorm_x_eq_one_of_z_le_half wa (not_lt.mp ha12)
      have hxb1 : supNorm (qHalfOfAnnulus wb).1.1 = 1 := qHalf_supNorm_x_eq_one_of_z_le_half wb (not_lt.mp hb12)
      have huva := cornerCollarH_bounds (a := 3 * (qHalfOfAnnulus wa).1.2.2) (by linarith) (by linarith [not_lt.mp ha12]) hta.1 hta.2
      have huvb := cornerCollarH_bounds (a := 3 * (qHalfOfAnnulus wb).1.2.2) (by linarith) (by linarith [not_lt.mp hb12]) htb.1 htb.2
      have hx_eq : (A.r_x i * (cornerCollarH (3 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).1) •
            cubeToDiskFun (qHalfOfAnnulus wa).1.1 =
          (A.r_x i * (cornerCollarH (3 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).1) •
            cubeToDiskFun (qHalfOfAnnulus wb).1.1 := gnomonicS_inj (congrArg Prod.fst harg)
      have hy_eq : (cornerCollarH (3 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).2 •
            cubeToDiskFun (qHalfOfAnnulus wa).1.2.1 =
          (cornerCollarH (3 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).2 •
            cubeToDiskFun (qHalfOfAnnulus wb).1.2.1 := congrArg (fun p => p.2.1) harg
      have hu_eq : (cornerCollarH (3 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).1 =
          (cornerCollarH (3 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).1 := by
        have hn := congrArg norm hx_eq
        rw [norm_smul_cubeToDiskFun_of_supNorm_eq_one (mul_pos (A.r_x_pos i) (by linarith [huva.1, huva.2.2.1])) hxa1,
          norm_smul_cubeToDiskFun_of_supNorm_eq_one (mul_pos (A.r_x_pos i) (by linarith [huvb.1, huvb.2.2.1])) hxb1] at hn
        exact mul_left_cancel₀ (A.r_x_pos i).ne' hn
      have hv_eq : (cornerCollarH (3 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).2 =
          (cornerCollarH (3 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).2 := by
        have hn := congrArg norm hy_eq
        rwa [norm_smul_cubeToDiskFun_of_supNorm_eq_one (by linarith [huva.1]) hya1,
          norm_smul_cubeToDiskFun_of_supNorm_eq_one (by linarith [huvb.1]) hyb1] at hn
      obtain ⟨ha_eq, ht_eq⟩ := cornerCollarH_inj hta.2 (Prod.ext hu_eq hv_eq)
      have hz_eq : (qHalfOfAnnulus wa).1.2.2 = (qHalfOfAnnulus wb).1.2.2 := by linarith
      rw [hu_eq] at hx_eq; rw [hv_eq] at hy_eq
      have hx_val : (qHalfOfAnnulus wa).1.1 = (qHalfOfAnnulus wb).1.1 := by
        have hcd := smul_right_injective (Euc 2) (mul_pos (A.r_x_pos i) (by linarith [huvb.1, huvb.2.2.1])).ne' hx_eq
        simpa [diskToCube_cubeToDisk] using congrArg diskToCubeFun hcd
      have hne_v : (cornerCollarH (3 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).2 ≠ 0 :=
        by linarith [huvb.1]
      have hy_val : (qHalfOfAnnulus wa).1.2.1 = (qHalfOfAnnulus wb).1.2.1 := by
        have hcd := smul_right_injective (Euc 2) hne_v hy_eq
        simpa [diskToCube_cubeToDisk] using congrArg diskToCubeFun hcd
      exact annulus_eq_of_qHalf_and_t (Subtype.ext (Prod.ext hx_val (Prod.ext hy_val hz_eq))) ht_eq

private lemma outerCollarMid_cross_23_eq_iff (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    (j m : ι) (wa wb : Q4OuterAnnulus)
    (ha0 : 0 ≤ (qHalfOfAnnulus wa).1.2.2) (ha13 : (qHalfOfAnnulus wa).1.2.2 ≤ 1 / 3)
    (hb13 : 1 / 3 ≤ (qHalfOfAnnulus wb).1.2.2) (hb12 : (qHalfOfAnnulus wb).1.2.2 ≤ 1 / 2)
    (hE : A.outerCollarMid j wa = A.outerCollarMid m wb) : j = m ∧ wa = wb := by
  rw [A.outerCollarMid_eq_region2 j wa ha0 ha13, A.outerCollarMid_eq_region3 m wb hb13 hb12] at hE
  obtain ⟨hjm, hθS, hθT⟩ := A.tubes_inter_only_cap j m _ _ _ _ hE
  subst hjm; refine ⟨rfl, ?_⟩
  have hta := tOfAnnulus_mem wa; have htb := tOfAnnulus_mem wb
  have hxa1 : supNorm (qHalfOfAnnulus wa).1.1 = 1 := qHalf_supNorm_x_eq_one_of_z_le_half wa (by linarith)
  have hya1 : supNorm (qHalfOfAnnulus wa).1.2.1 = 1 := qHalf_supNorm_y_eq_one_of_z_ge_zero wa ha0
  have hxb1 : supNorm (qHalfOfAnnulus wb).1.1 = 1 := qHalf_supNorm_x_eq_one_of_z_le_half wb hb12
  have hyb1 : supNorm (qHalfOfAnnulus wb).1.2.1 = 1 := qHalf_supNorm_y_eq_one_of_z_ge_zero wb (by linarith)
  have huva := cornerCollarV_bounds (b := 3 / 2 - 3 / 2 * (qHalfOfAnnulus wa).1.2.2) (by linarith) (by linarith) hta.1 hta.2
  have huvb := cornerCollarH_bounds (a := 3 * (qHalfOfAnnulus wb).1.2.2) (by linarith) (by linarith) htb.1 htb.2
  have hy_eq : (A.r_y j * (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).2) •
        cubeToDiskFun (qHalfOfAnnulus wa).1.2.1 =
      (A.r_y j * (cornerCollarH (3 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).2) •
        cubeToDiskFun (qHalfOfAnnulus wb).1.2.1 := by
    have := gnomonicN_inj hθS; simpa [smul_smul] using this
  have hx_eq : (A.r_x j * (cornerCollarH (3 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).1) •
        cubeToDiskFun (qHalfOfAnnulus wb).1.1 =
      (A.r_x j * (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).1) •
        cubeToDiskFun (qHalfOfAnnulus wa).1.1 := by
    have := gnomonicS_inj hθT; simpa [smul_smul] using this
  have hu_eq : (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).1 =
      (cornerCollarH (3 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).1 := by
    have hn := (congrArg norm hx_eq).symm
    rw [norm_smul_cubeToDiskFun_of_supNorm_eq_one (mul_pos (A.r_x_pos j) (by linarith [huva.1])) hxa1,
      norm_smul_cubeToDiskFun_of_supNorm_eq_one (mul_pos (A.r_x_pos j) (by linarith [huvb.1, huvb.2.2.1])) hxb1] at hn
    exact mul_left_cancel₀ (A.r_x_pos j).ne' hn
  have hv_eq : (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).2 =
      (cornerCollarH (3 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).2 := by
    have hn := congrArg norm hy_eq
    rw [norm_smul_cubeToDiskFun_of_supNorm_eq_one (mul_pos (A.r_y_pos j) (by linarith [huva.1, huva.2.2.1])) hya1,
      norm_smul_cubeToDiskFun_of_supNorm_eq_one (mul_pos (A.r_y_pos j) (by linarith [huvb.1])) hyb1] at hn
    exact mul_left_cancel₀ (A.r_y_pos j).ne' hn
  obtain ⟨hb_1, ha_1, ht_eq⟩ := (cornerCollarV_eq_H_iff (by linarith) (by linarith) hta.2 htb.2).mp
    (Prod.ext hu_eq hv_eq)
  have hz_eq : (qHalfOfAnnulus wa).1.2.2 = (qHalfOfAnnulus wb).1.2.2 := by linarith
  rw [← hu_eq] at hx_eq; rw [hv_eq] at hy_eq
  have hx_val : (qHalfOfAnnulus wa).1.1 = (qHalfOfAnnulus wb).1.1 := by
    have hcd := smul_right_injective (Euc 2) (mul_pos (A.r_x_pos j) (by linarith [huva.1])).ne' hx_eq.symm
    simpa [diskToCube_cubeToDisk] using congrArg diskToCubeFun hcd
  have hy_val : (qHalfOfAnnulus wa).1.2.1 = (qHalfOfAnnulus wb).1.2.1 := by
    have hcd := smul_right_injective (Euc 2) (mul_pos (A.r_y_pos j) (by linarith [huvb.1])).ne' hy_eq
    simpa [diskToCube_cubeToDisk] using congrArg diskToCubeFun hcd
  exact annulus_eq_of_qHalf_and_t (Subtype.ext (Prod.ext hx_val (Prod.ext hy_val hz_eq))) ht_eq

/-- **Cross-index & within-index injectivity of `outerCollarMid`**:
`outerCollarMid i w₁ = outerCollarMid k w₂ → i = k ∧ w₁ = w₂`! -/
lemma outerCollarMid_eq_iff (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    (i k : ι) (w₁ w₂ : Q4OuterAnnulus)
    (hEq : A.outerCollarMid i w₁ = A.outerCollarMid k w₂) : i = k ∧ w₁ = w₂ := by
  have hdisj_12_vs_4 : ∀ (j m : ι) (wa wb : Q4OuterAnnulus),
      (qHalfOfAnnulus wa).1.2.2 ≤ 1 / 3 → 1 / 2 < (qHalfOfAnnulus wb).1.2.2 →
      A.outerCollarMid j wa ≠ A.outerCollarMid m wb := by
    intro j m wa wb ha hb hE
    rw [A.outerCollarMid_eq_region4 m wb (le_of_lt hb)] at hE
    have hq5b := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter wb).1.1
    have hq3b : (qHalfOfAnnulus wb).1 ∈ ModelH3 := ⟨hq5b.1, hq5b.2.1, by linarith, hq5b.2.2.2⟩
    have hqAtt3b : (qHalfOfAnnulus wb).1 ∈ ModelAttach3 :=
      ⟨hq3b, by rcases (qHalfOfAnnulus_mem_inter wb).1.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
    have hgt := modelH3ToDiskCap_gt_neg_capEdgeZ_of_z_gt_half (A.r_x_pos m) ⟨_, hqAtt3b⟩ hb
    by_cases ha0 : (qHalfOfAnnulus wa).1.2.2 ≤ 0
    · rw [A.outerCollarMid_eq_region1 j wa ha0] at hE
      obtain ⟨hjm, _, hθT⟩ := A.tubes_inter_only_cap j m _ _ _ _ hE
      subst hjm
      have hle := A.gnomonicS_height_le_neg_capEdgeZ j _ (mem_closedBall_zero_iff.mp (by
        have ht := tOfAnnulus_mem wa; have hq5a := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter wa).1.1
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]), norm_cubeToDiskFun]
        nlinarith [hq5a.1, ht.2] : (1 + tOfAnnulus wa) • cubeToDiskFun (qHalfOfAnnulus wa).1.1 ∈ Metric.closedBall (0 : Euc 2) (3 / 2)))
      have h2 : (modelH3ToDiskCap (A.r_x_pos j) ⟨(qHalfOfAnnulus wb).1, hq3b⟩).1.1 2 =
          (gnomonicS (A.r_x j • ((1 + tOfAnnulus wa) • cubeToDiskFun (qHalfOfAnnulus wa).1.1))).1 2 :=
        congrArg (fun p : unitSphere 3 => p.1 2) hθT
      linarith
    · rw [A.outerCollarMid_eq_region2 j wa (le_of_not_ge ha0) ha] at hE
      obtain ⟨hjm, _, hθT⟩ := A.tubes_inter_only_cap j m _ _ _ _ hE
      subst hjm
      have ht := tOfAnnulus_mem wa; have hq5a := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter wa).1.1
      have huv := cornerCollarV_bounds (b := 3 / 2 - 3 / 2 * (qHalfOfAnnulus wa).1.2.2) (by linarith) (by linarith [not_le.mp ha0]) ht.1 ht.2
      have hle := A.gnomonicS_height_le_neg_capEdgeZ j ((cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus wa).1.2.2) (tOfAnnulus wa)).1 •
          cubeToDiskFun (qHalfOfAnnulus wa).1.1) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [huv.1]), norm_cubeToDiskFun]; nlinarith [hq5a.1, huv.2.1])
      have h2 : (modelH3ToDiskCap (A.r_x_pos j) ⟨(qHalfOfAnnulus wb).1, hq3b⟩).1.1 2 = _ :=
        congrArg (fun p : unitSphere 3 => p.1 2) hθT
      linarith
  have hdisj_1_vs_34 : ∀ (j m : ι) (wa wb : Q4OuterAnnulus),
      (qHalfOfAnnulus wa).1.2.2 < 0 → 1 / 3 ≤ (qHalfOfAnnulus wb).1.2.2 →
      A.outerCollarMid j wa ≠ A.outerCollarMid m wb := by
    intro j m wa wb ha hb hE
    rw [A.outerCollarMid_eq_region1 j wa (le_of_lt ha)] at hE
    have hq5a := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter wa).1.1
    have hq2a : (qHalfOfAnnulus wa).1 ∈ ModelH2 := ⟨hq5a.1, hq5a.2.1, hq5a.2.2.1, by linarith⟩
    have hqBelta : (qHalfOfAnnulus wa).1 ∈ ModelBelt2 :=
      ⟨hq2a, by rcases (qHalfOfAnnulus_mem_inter wa).2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
    have hlt := modelH2ToDiskCap_lt_capEdgeZ_of_z_lt_zero (A.r_y_pos j) ⟨_, hqBelta⟩ ha
    by_cases hb12 : (qHalfOfAnnulus wb).1.2.2 ≤ 1 / 2
    · rw [A.outerCollarMid_eq_region3 m wb hb hb12] at hE
      obtain ⟨hjm, hθS, _⟩ := A.tubes_inter_only_cap j m _ _ _ _ hE
      subst hjm
      have ht := tOfAnnulus_mem wb; have hq5b := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter wb).1.1
      have huv := cornerCollarH_bounds (a := 3 * (qHalfOfAnnulus wb).1.2.2) (by linarith) (by linarith) ht.1 ht.2
      have hge := A.gnomonicN_height_ge_capEdgeZ j ((cornerCollarH (3 * (qHalfOfAnnulus wb).1.2.2) (tOfAnnulus wb)).2 •
          cubeToDiskFun (qHalfOfAnnulus wb).1.2.1) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [huv.1]), norm_cubeToDiskFun]; nlinarith [hq5b.2.1, huv.2.1])
      have h2 : (modelH2ToDiskCap (A.r_y_pos j) ⟨(qHalfOfAnnulus wa).1, hq2a⟩).2.1 2 = _ :=
        congrArg (fun p : unitSphere 3 => p.1 2) hθS
      linarith
    · exact hdisj_12_vs_4 j m wa wb (by linarith) (not_le.mp hb12) (by
        rwa [A.outerCollarMid_eq_region1 j wa (le_of_lt ha)])
  by_cases h1 : (qHalfOfAnnulus w₁).1.2.2 ≤ 1 / 3
  · by_cases h2 : (qHalfOfAnnulus w₂).1.2.2 ≤ 1 / 3
    · exact A.outerCollarMid_both_lo_eq_iff i k w₁ w₂ h1 h2 hEq
    · by_cases h10 : (qHalfOfAnnulus w₁).1.2.2 < 0
      · exact False.elim (hdisj_1_vs_34 i k w₁ w₂ h10 (le_of_not_ge h2) hEq)
      · by_cases h212 : (qHalfOfAnnulus w₂).1.2.2 ≤ 1 / 2
        · exact A.outerCollarMid_cross_23_eq_iff i k w₁ w₂ (not_lt.mp h10) h1 (le_of_not_ge h2) h212 hEq
        · exact False.elim (hdisj_12_vs_4 i k w₁ w₂ h1 (not_le.mp h212) hEq)
  · by_cases h2 : (qHalfOfAnnulus w₂).1.2.2 ≤ 1 / 3
    · by_cases h20 : (qHalfOfAnnulus w₂).1.2.2 < 0
      · exact False.elim (hdisj_1_vs_34 k i w₂ w₁ h20 (le_of_not_ge h1) hEq.symm)
      · by_cases h112 : (qHalfOfAnnulus w₁).1.2.2 ≤ 1 / 2
        · obtain ⟨hki, hw⟩ := A.outerCollarMid_cross_23_eq_iff k i w₂ w₁ (not_lt.mp h20) h2 (le_of_not_ge h1) h112 hEq.symm
          exact ⟨hki.symm, hw.symm⟩
        · exact False.elim (hdisj_12_vs_4 k i w₂ w₁ h2 (not_le.mp h112) hEq.symm)
    · exact A.outerCollarMid_both_hi_eq_iff i k w₁ w₂ (le_of_not_ge h1) (le_of_not_ge h2) hEq

/-- For `supNorm4 w > 1/2` (`t > 0`), `outerCollarMid i w` lies strictly outside BOTH `Set.range (Lo.belt2 k)`
and `Set.range (Hi.attach3 (perm k))` for EVERY `k`! -/
lemma outerCollarMid_not_mem_inner (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    (i k : ι) (w : Q4OuterAnnulus) (hgt : 1 / 2 < supNorm4 w.1.1) :
    A.outerCollarMid i w ∉ Set.range (A.lo.belt2 k) ∧
    A.outerCollarMid i w ∉ Set.range (fun q : ModelAttach3 => (A.hi.attach3 (A.perm k) q).1) := by
  have ht_pos : 0 < tOfAnnulus w := by unfold tOfAnnulus; linarith
  have ht := tOfAnnulus_mem w
  have hnot_lo : ∀ (j : ι) (x : Metric.closedBall (0 : Euc 2) (3 / 2)) (θ : unitSphere 3),
      1 < ‖x.1‖ → A.loBeltExt j (x, θ) ∉ Set.range (A.lo.belt2 k) := by
    rintro j x θ hx ⟨q, hEq⟩
    rw [A.loBelt_eq] at hEq
    have hkj : k = j := by
      by_contra hne; exact Set.disjoint_left.mp (A.disjoint_loBeltExt hne) ⟨_, rfl⟩ ⟨_, hEq.symm⟩
    subst hkj
    have harg := A.injective_loBeltExt k hEq
    have h1 : ‖cubeToDiskFun q.1.1‖ = ‖x.1‖ := congrArg norm (congrArg (fun p => p.1.1) harg)
    rw [norm_cubeToDiskFun] at h1; linarith [q.2.1.1]
  have hnot_hi : ∀ (j : ι) (θ : unitSphere 3) (y : Metric.closedBall (0 : Euc 2) (3 / 2)),
      1 < ‖y.1‖ → A.hiAttExt j (θ, y) ∉ Set.range (fun q : ModelAttach3 => (A.hi.attach3 (A.perm k) q).1) := by
    rintro j θ y hy ⟨q, hEq⟩
    dsimp only at hEq
    rw [A.hiAtt_eq] at hEq
    have hkj : k = j := by
      by_contra hne; exact Set.disjoint_left.mp (A.disjoint_hiAttExt hne) ⟨_, rfl⟩ ⟨_, hEq.symm⟩
    subst hkj
    have harg := A.injective_hiAttExt k hEq
    have h1 : ‖cubeToDiskFun q.1.2.1‖ = ‖y.1‖ := congrArg norm (congrArg (fun p => p.2.1) harg)
    rw [norm_cubeToDiskFun] at h1; linarith [q.2.1.2.1]
  by_cases h0 : (qHalfOfAnnulus w).1.2.2 ≤ 0
  · rw [A.outerCollarMid_eq_region1 i w h0]
    have hx1 : supNorm (qHalfOfAnnulus w).1.1 = 1 := qHalf_supNorm_x_eq_one_of_z_le_half w (by linarith)
    have hnx : 1 < ‖(1 + tOfAnnulus w) • cubeToDiskFun (qHalfOfAnnulus w).1.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_cubeToDiskFun, hx1, mul_one]; linarith
    refine ⟨hnot_lo i _ _ hnx, ?_⟩
    rintro ⟨q, hEq⟩
    dsimp only at hEq
    rw [A.hiAtt_eq] at hEq
    obtain ⟨hik, hθS, _⟩ := A.tubes_inter_only_cap i k _ _ _ _ hEq.symm
    subst hik
    have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w).1.1
    have hq2 : (qHalfOfAnnulus w).1 ∈ ModelH2 := ⟨hq5.1, hq5.2.1, hq5.2.2.1, by linarith⟩
    have hqB : (qHalfOfAnnulus w).1 ∈ ModelBelt2 :=
      ⟨hq2, by rcases (qHalfOfAnnulus_mem_inter w).2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
    -- Either `z < 0` (height `< capEdgeZ`) or `z = 0` (`y`-norm `= 3/2 > 1`!):
    rcases lt_or_eq_of_le h0 with hlt0 | heq0
    · have hlt := modelH2ToDiskCap_lt_capEdgeZ_of_z_lt_zero (A.r_y_pos i) ⟨_, hqB⟩ hlt0
      have h2 : (modelH2ToDiskCap (A.r_y_pos i) ⟨(qHalfOfAnnulus w).1, hq2⟩).2.1 2 =
          (gnomonicN (A.r_y i • cubeToDiskFun q.1.2.1)).1 2 := congrArg (fun p : unitSphere 3 => p.1 2) hθS
      rw [h2, gnomonicN_apply_2] at hlt
      have hge : capEdgeZ (A.r_y i) ≤ 1 / Real.sqrt (‖A.r_y i • cubeToDiskFun q.1.2.1‖ ^ 2 + 1) := by
        unfold capEdgeZ; refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (A.r_y_pos i), norm_cubeToDiskFun]
        have hle1 : A.r_y i * supNorm q.1.2.1 ≤ 3 * A.r_y i / 2 := by nlinarith [A.r_y_pos i, q.2.1.2.1]
        nlinarith [hle1, mul_nonneg (A.r_y_pos i).le (supNorm_nonneg q.1.2.1), A.r_y_pos i]
      linarith
    · have hy1 : supNorm (qHalfOfAnnulus w).1.2.1 = 1 := qHalf_supNorm_y_eq_one_of_z_ge_zero w (le_of_eq heq0.symm)
      have hside := modelH2ToDiskCap_on_sideCollar (A.r_y_pos i) (qHalfOfAnnulus w).1.1 (qHalfOfAnnulus w).1.2.1
        hq5.1 hy1 (le_of_eq heq0.symm) (by linarith)
      have hsub : (⟨(qHalfOfAnnulus w).1, hq2⟩ : ModelH2) =
          ⟨((qHalfOfAnnulus w).1.1, (qHalfOfAnnulus w).1.2.1, (qHalfOfAnnulus w).1.2.2),
            hq5.1, le_of_eq hy1, by linarith, by linarith⟩ := rfl
      have hθ' : gnomonicN (A.r_y i • cubeToDiskFun ((3 / 2 - 3 / 2 * (qHalfOfAnnulus w).1.2.2) • (qHalfOfAnnulus w).1.2.1)) =
          gnomonicN (A.r_y i • cubeToDiskFun q.1.2.1) := by
        apply Subtype.ext; rw [← hside.2, ← hsub]; exact congrArg Subtype.val hθS
      have hnorm := congrArg norm (gnomonicN_inj hθ')
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (A.r_y_pos i),
        norm_cubeToDiskFun, norm_cubeToDiskFun, heq0, supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2 - 3 / 2 * 0),
        hy1] at hnorm
      nlinarith [A.r_y_pos i, q.2.1.2.1]
  · by_cases h13 : (qHalfOfAnnulus w).1.2.2 ≤ 1 / 3
    · rw [A.outerCollarMid_eq_region2 i w (le_of_not_ge h0) h13]
      have hx1 : supNorm (qHalfOfAnnulus w).1.1 = 1 := qHalf_supNorm_x_eq_one_of_z_le_half w (by linarith)
      have hy1 : supNorm (qHalfOfAnnulus w).1.2.1 = 1 := qHalf_supNorm_y_eq_one_of_z_ge_zero w (le_of_not_ge h0)
      have huv := cornerCollarV_bounds (b := 3 / 2 - 3 / 2 * (qHalfOfAnnulus w).1.2.2) (by linarith) (by linarith [not_le.mp h0]) ht.1 ht.2
      have hu_gt : 1 < (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).1 := by
        unfold cornerCollarV; linarith
      have hv_gt : 1 < (cornerCollarV (3 / 2 - 3 / 2 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).2 := by
        linarith [huv.2.2.1]
      refine ⟨hnot_lo i _ _ (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_cubeToDiskFun, hx1, mul_one]; exact hu_gt), ?_⟩
      rintro ⟨q, hEq⟩
      dsimp only at hEq
      rw [A.hiAtt_eq] at hEq
      obtain ⟨hik, hθS, _⟩ := A.tubes_inter_only_cap i k _ _ _ _ hEq.symm
      subst hik
      have harg := gnomonicN_inj hθS
      have hnorm := congrArg norm harg
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (mul_pos (A.r_y_pos i) (by linarith)), abs_of_pos (A.r_y_pos i),
        norm_cubeToDiskFun, hy1, mul_one] at hnorm
      have hqy : ‖(modelH3ToDiskCap (A.r_x_pos i) ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (modelH3ToDiskCap (A.r_x_pos i) ⟨q.1, q.2.1⟩).2.2
      nlinarith [A.r_y_pos i]
    · by_cases h12 : (qHalfOfAnnulus w).1.2.2 ≤ 1 / 2
      · rw [A.outerCollarMid_eq_region3 i w (le_of_not_ge h13) h12]
        have hx1 : supNorm (qHalfOfAnnulus w).1.1 = 1 := qHalf_supNorm_x_eq_one_of_z_le_half w h12
        have hy1 : supNorm (qHalfOfAnnulus w).1.2.1 = 1 := qHalf_supNorm_y_eq_one_of_z_ge_zero w (by linarith [not_le.mp h13])
        have huv := cornerCollarH_bounds (a := 3 * (qHalfOfAnnulus w).1.2.2) (by linarith [not_le.mp h13]) (by linarith) ht.1 ht.2
        have hv_gt : 1 < (cornerCollarH (3 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).2 := by
          unfold cornerCollarH; linarith
        have hu_gt : 1 < (cornerCollarH (3 * (qHalfOfAnnulus w).1.2.2) (tOfAnnulus w)).1 := by
          linarith [huv.2.2.1]
        refine ⟨?_, hnot_hi i _ _ (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_cubeToDiskFun, hy1, mul_one]; exact hv_gt)⟩
        rintro ⟨q, hEq⟩
        rw [A.loBelt_eq] at hEq
        obtain ⟨hki, _, hθT⟩ := A.tubes_inter_only_cap k i _ _ _ _ hEq
        subst hki
        have harg := gnomonicS_inj hθT
        have hnorm := congrArg norm harg
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (mul_pos (A.r_x_pos k) (by linarith)), abs_of_pos (A.r_x_pos k),
          norm_cubeToDiskFun, hx1, mul_one] at hnorm
        have hqx : ‖(modelH2ToDiskCap (A.r_y_pos k) ⟨q.1, q.2.1⟩).1.1‖ ≤ 1 :=
          mem_closedBall_zero_iff.mp (modelH2ToDiskCap (A.r_y_pos k) ⟨q.1, q.2.1⟩).1.2
        nlinarith [A.r_x_pos k]
      · rw [A.outerCollarMid_eq_region4 i w (le_of_not_ge h12)]
        have hy1 : supNorm (qHalfOfAnnulus w).1.2.1 = 1 := qHalf_supNorm_y_eq_one_of_z_ge_zero w (by linarith [not_le.mp h12])
        have hny : 1 < ‖(1 + tOfAnnulus w) • cubeToDiskFun (qHalfOfAnnulus w).1.2.1‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_cubeToDiskFun, hy1, mul_one]; linarith
        refine ⟨?_, hnot_hi i _ _ hny⟩
        rintro ⟨q, hEq⟩
        rw [A.loBelt_eq] at hEq
        obtain ⟨hki, _, hθT⟩ := A.tubes_inter_only_cap k i _ _ _ _ hEq
        subst hki
        have hq5 := mem_Q5_iff.mp (qHalfOfAnnulus_mem_inter w).1.1
        have hq3 : (qHalfOfAnnulus w).1 ∈ ModelH3 := ⟨hq5.1, hq5.2.1, by linarith [not_le.mp h12], hq5.2.2.2⟩
        have hqA3 : (qHalfOfAnnulus w).1 ∈ ModelAttach3 :=
          ⟨hq3, by rcases (qHalfOfAnnulus_mem_inter w).1.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
        have hgt := modelH3ToDiskCap_gt_neg_capEdgeZ_of_z_gt_half (A.r_x_pos k) ⟨_, hqA3⟩ (not_le.mp h12)
        have h2 : (modelH3ToDiskCap (A.r_x_pos k) ⟨(qHalfOfAnnulus w).1, hq3⟩).1.1 2 =
            (gnomonicS (A.r_x k • cubeToDiskFun q.1.1)).1 2 := congrArg (fun p : unitSphere 3 => p.1 2) hθT
        rw [h2, gnomonicS_apply_2] at hgt
        have hge : capEdgeZ (A.r_x k) ≤ 1 / Real.sqrt (‖A.r_x k • cubeToDiskFun q.1.1‖ ^ 2 + 1) := by
          unfold capEdgeZ; refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (A.r_x_pos k), norm_cubeToDiskFun]
          have hle1 : A.r_x k * supNorm q.1.1 ≤ 3 * A.r_x k / 2 := by nlinarith [A.r_x_pos k, q.2.1.1]
          nlinarith [hle1, mul_nonneg (A.r_x_pos k).le (supNorm_nonneg q.1.1), A.r_x_pos k]
        linarith

/-- **Complete Outer Attaching 4-Ball Embedding `outerAtt i : OuterB4Att → M₀`**:
Agrees with `Lo.attach2 i` on `ModelA2`, `loFlow.symm ∘ Hi.attach3 (perm i)` on `ModelA3`, and
`loFlow.symm ∘ outerCollarMid i` on `OuterB4Att \ int(B4Att)`! -/
def outerAtt (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) (q : OuterB4Att) : M₀ :=
  let w := gOuterAttHomeo q
  if hhalf : supNorm4 w.1 ≤ 1 / 2 then
    have hAtt : q.1 ∈ B4Att := (gOuterAttHomeo_mem_half_iff q).mp hhalf
    have hq5 := mem_Q5_iff.mp hAtt.1
    if hz13 : q.1.2.2 ≤ 1 / 3 then
      have hA2 : q.1 ∈ ModelA2 := ⟨⟨hq5.1, hq5.2.1, hq5.2.2.1, hz13⟩, hAtt.2.resolve_right (by linarith)⟩
      (A.lo.attach2 i ⟨q.1, hA2⟩).1
    else
      have hA3 : q.1 ∈ ModelA3 := ⟨⟨hq5.1, hq5.2.1, le_of_not_ge hz13, hq5.2.2.2⟩, hAtt.2⟩
      (A.loFlow.symm ⟨(A.hi.attach3 (A.perm i) ⟨q.1, ⟨hA3.1, by rcases hA3.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩⟩).1,
        A.attach3_ModelA3_mem_LoFlowCod i ⟨q.1, hA3⟩⟩).1
  else
    (A.loFlow.symm ⟨A.outerCollarMid i ⟨w, le_of_not_ge hhalf⟩,
      A.outerCollarMid_mem_LoFlowCod i ⟨w, le_of_not_ge hhalf⟩⟩).1

lemma outerAtt_on_ModelA2 (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) (q : ModelA2)
    (hAtt : q.1 ∈ B4Att) :
    A.outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩ = (A.lo.attach2 i q).1 := by
  unfold outerAtt; dsimp only
  have hhalf : supNorm4 (gOuterAttHomeo ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩).1 ≤ 1 / 2 :=
    (gOuterAttHomeo_mem_half_iff _).mpr hAtt
  rw [dite_eq_left hhalf, dite_eq_left q.2.1.2.2.2]

lemma outerAtt_on_ModelA3 (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) (q : ModelA3)
    (hAtt : q.1 ∈ B4Att) :
    A.outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩ =
      (A.loFlow.symm ⟨(A.hi.attach3 (A.perm i) ⟨q.1, ⟨q.2.1, by rcases q.2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩⟩).1,
        A.attach3_ModelA3_mem_LoFlowCod i q⟩).1 := by
  unfold outerAtt; dsimp only
  have hhalf : supNorm4 (gOuterAttHomeo ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩).1 ≤ 1 / 2 :=
    (gOuterAttHomeo_mem_half_iff _).mpr hAtt
  rw [dite_eq_left hhalf]
  by_cases hz13 : q.1.2.2 ≤ 1 / 3
  · rw [dite_eq_left hz13]
    have hz : q.1.2.2 = 1 / 3 := le_antisymm hz13 q.2.1.2.2.1
    have hq2 : q.1 ∈ ModelH2 := ⟨q.2.1.1, q.2.1.2.1, by linarith, hz13⟩
    have hx1 : supNorm q.1.1 = 1 := q.2.2.resolve_right (by linarith)
    have hA2 : q.1 ∈ ModelA2 := ⟨hq2, hx1⟩
    have hB2 : q.1 ∈ ModelBelt2 := ⟨hq2, Or.inr (Or.inr hz)⟩
    have hm_dom : (A.lo.attach2 i ⟨q.1, hA2⟩).1 ∈ A.LoFlowDom := by
      intro hmem; rcases mem_iUnion.mp hmem with ⟨k, r, hrNotB, hEq⟩
      dsimp only at hEq
      have hki : k = i := by
        by_contra hne
        exact Set.disjoint_left.mp (A.lo.disjoint_A hne) (A.lo.attach2 k r).2 (hEq ▸ (A.lo.attach2 i ⟨q.1, hA2⟩).2)
      subst hki
      have hrq := (A.lo.attach2 k).injective (Subtype.ext hEq)
      exact hrNotB (congrArg Subtype.val hrq ▸ hB2)
    have hfl : (A.loFlow ⟨(A.lo.attach2 i ⟨q.1, hA2⟩).1, hm_dom⟩).1 =
        (A.hi.attach3 (A.perm i) ⟨q.1, ⟨q.2.1, by rcases q.2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩⟩).1 := by
      rw [A.loFlow_corner i ⟨q.1, hA2⟩ hB2 hm_dom]
      exact A.belt2_eq_attach3_on_inter i q.1 hq2 q.2.1
    have hfl_sub : A.loFlow ⟨(A.lo.attach2 i ⟨q.1, hA2⟩).1, hm_dom⟩ =
        ⟨(A.hi.attach3 (A.perm i) ⟨q.1, ⟨q.2.1, by rcases q.2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩⟩).1,
          A.attach3_ModelA3_mem_LoFlowCod i q⟩ := Subtype.ext hfl
    have hinv := congrArg (fun x => (A.loFlow.symm x).1) hfl_sub
    simpa [A.loFlow.symm_apply_apply] using hinv
  · rw [dite_eq_right hz13]

lemma outerAtt_on_annulus (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) (q : OuterB4Att)
    (hge : 1 / 2 ≤ supNorm4 (gOuterAttHomeo q).1) :
    A.outerAtt i q =
      (A.loFlow.symm ⟨A.outerCollarMid i ⟨gOuterAttHomeo q, hge⟩,
        A.outerCollarMid_mem_LoFlowCod i ⟨gOuterAttHomeo q, hge⟩⟩).1 := by
  rcases eq_or_lt_of_le hge with heq | hgt
  · have hInt := (gOuterAttHomeo_eq_half_iff q).mp heq.symm
    have hq5 := mem_Q5_iff.mp hInt.1.1
    have hq_sub : gOuterAttHomeo.symm (gOuterAttHomeo q) = q := gOuterAttHomeo.symm_apply_apply q
    by_cases hz13 : q.1.2.2 ≤ 1 / 3
    · have hA2 : q.1 ∈ ModelA2 := ⟨⟨hq5.1, hq5.2.1, hq5.2.2.1, hz13⟩, hInt.1.2.resolve_right (by linarith)⟩
      have hB2 : q.1 ∈ ModelBelt2 := ⟨hA2.1, by rcases hInt.2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
      have hAttEq : A.outerAtt i q = (A.lo.attach2 i ⟨q.1, hA2⟩).1 := A.outerAtt_on_ModelA2 i ⟨q.1, hA2⟩ hInt.1
      rw [hAttEq]
      have hm_dom : (A.lo.attach2 i ⟨q.1, hA2⟩).1 ∈ A.LoFlowDom := by
        intro hmem; rcases mem_iUnion.mp hmem with ⟨k, r, hrNotB, hEq⟩
        dsimp only at hEq
        have hki : k = i := by
          by_contra hne
          exact Set.disjoint_left.mp (A.lo.disjoint_A hne) (A.lo.attach2 k r).2 (hEq ▸ (A.lo.attach2 i ⟨q.1, hA2⟩).2)
        subst hki
        exact hrNotB (congrArg Subtype.val ((A.lo.attach2 k).injective (Subtype.ext hEq)) ▸ hB2)
      have hfl : (A.loFlow ⟨(A.lo.attach2 i ⟨q.1, hA2⟩).1, hm_dom⟩).1 =
          A.outerCollarMid i ⟨gOuterAttHomeo q, hge⟩ := by
        rw [A.loFlow_corner i ⟨q.1, hA2⟩ hB2 hm_dom]
        have hcol := A.outerCollarMid_at_half_A2 i ⟨gOuterAttHomeo q, hge⟩ heq.symm (by rwa [hq_sub])
        dsimp only at hcol
        rw [hcol]; congr 1; exact Subtype.ext (congrArg (fun x : OuterB4Att => x.1) hq_sub.symm)
      have hfl_sub : A.loFlow ⟨(A.lo.attach2 i ⟨q.1, hA2⟩).1, hm_dom⟩ =
          ⟨A.outerCollarMid i ⟨gOuterAttHomeo q, hge⟩, A.outerCollarMid_mem_LoFlowCod i ⟨gOuterAttHomeo q, hge⟩⟩ :=
        Subtype.ext hfl
      have hinv := congrArg (fun x => (A.loFlow.symm x).1) hfl_sub
      simpa [A.loFlow.symm_apply_apply] using hinv
    · have hA3 : q.1 ∈ ModelA3 := ⟨⟨hq5.1, hq5.2.1, le_of_not_ge hz13, hq5.2.2.2⟩, hInt.1.2⟩
      have hAttEq : A.outerAtt i q =
          (A.loFlow.symm ⟨(A.hi.attach3 (A.perm i) ⟨q.1, ⟨hA3.1, by rcases hA3.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩⟩).1,
            A.attach3_ModelA3_mem_LoFlowCod i ⟨q.1, hA3⟩⟩).1 := A.outerAtt_on_ModelA3 i ⟨q.1, hA3⟩ hInt.1
      rw [hAttEq]
      have hcol := A.outerCollarMid_at_half_A3 i ⟨gOuterAttHomeo q, hge⟩ heq.symm (by rwa [hq_sub])
      dsimp only at hcol
      apply congrArg (fun x : A.LoFlowCod => (A.loFlow.symm x).1)
      apply Subtype.ext
      change (A.hi.attach3 (A.perm i) _).1 = A.outerCollarMid i ⟨gOuterAttHomeo q, hge⟩
      rw [hcol]; congr 2; exact Subtype.ext (congrArg (fun x : OuterB4Att => x.1) hq_sub.symm)
  · unfold outerAtt; dsimp only; rw [dite_eq_right (not_le.mpr hgt)]

lemma continuous_outerAtt (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) :
    Continuous (A.outerAtt i) := by
  let S₁ : Set OuterB4Att := {q | q.1 ∈ ModelA2}
  let S₂ : Set OuterB4Att := {q | q.1 ∈ ModelA3}
  let S₃ : Set OuterB4Att := {q | 1 / 2 ≤ supNorm4 (gOuterAttHomeo q).1}
  have hS₁ : IsClosed S₁ := by
    have hcl : IsClosed ModelA2 := isCompact_ModelH2.isClosed.inter
      (isClosed_eq (continuous_supNorm.comp continuous_fst) continuous_const)
    exact hcl.preimage continuous_subtype_val
  have hS₂ : IsClosed S₂ := by
    have hcl : IsClosed ModelA3 := isCompact_ModelH3.isClosed.inter
      ((isClosed_eq (continuous_supNorm.comp continuous_fst) continuous_const).union
        (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const))
    exact hcl.preimage continuous_subtype_val
  have hS₃ : IsClosed S₃ :=
    isClosed_le continuous_const (continuous_supNorm4.comp (continuous_subtype_val.comp gOuterAttHomeo.continuous))
  have hc₁ : ContinuousOn (A.outerAtt i) S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (S₁.domRestrict (A.outerAtt i)) = fun q : S₁ => (A.lo.attach2 i ⟨q.1.1, q.2⟩).1 := by
      funext q
      have hAtt : q.1.1 ∈ B4Att := ⟨ModelH2_subset_Q5 q.2.1, Or.inl q.2.2⟩
      exact A.outerAtt_on_ModelA2 i ⟨q.1.1, q.2⟩ hAtt
    rw [hfun]
    exact continuous_subtype_val.comp ((A.lo.attach2 i).continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  have hc₂ : ContinuousOn (A.outerAtt i) S₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (S₂.domRestrict (A.outerAtt i)) = fun q : S₂ =>
        (A.loFlow.symm ⟨(A.hi.attach3 (A.perm i) ⟨q.1.1, ⟨q.2.1, by rcases q.2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩⟩).1,
          A.attach3_ModelA3_mem_LoFlowCod i ⟨q.1.1, q.2⟩⟩).1 := by
      funext q
      have hAtt : q.1.1 ∈ B4Att := ⟨ModelH3_subset_Q5 q.2.1, q.2.2⟩
      exact A.outerAtt_on_ModelA3 i ⟨q.1.1, q.2⟩ hAtt
    rw [hfun]
    exact continuous_subtype_val.comp (A.loFlow.symm.continuous.comp
      ((continuous_subtype_val.comp ((A.hi.attach3 (A.perm i)).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _))
  have hc₃ : ContinuousOn (A.outerAtt i) S₃ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (S₃.domRestrict (A.outerAtt i)) = fun q : S₃ =>
        (A.loFlow.symm ⟨A.outerCollarMid i ⟨gOuterAttHomeo q.1, q.2⟩,
          A.outerCollarMid_mem_LoFlowCod i ⟨gOuterAttHomeo q.1, q.2⟩⟩).1 := by
      funext q; exact A.outerAtt_on_annulus i q.1 q.2
    rw [hfun]
    exact continuous_subtype_val.comp (A.loFlow.symm.continuous.comp
      (((A.continuous_outerCollarMid i).comp
        ((gOuterAttHomeo.continuous.comp continuous_subtype_val).subtype_mk _)).subtype_mk _))
  have hcov : (Set.univ : Set OuterB4Att) ⊆ (S₁ ∪ S₂) ∪ S₃ := by
    intro q _
    by_cases h : supNorm4 (gOuterAttHomeo q).1 ≤ 1 / 2
    · have hAtt : q.1 ∈ B4Att := (gOuterAttHomeo_mem_half_iff q).mp h
      have hq5 := mem_Q5_iff.mp hAtt.1
      by_cases hz : q.1.2.2 ≤ 1 / 3
      · exact Or.inl (Or.inl ⟨⟨hq5.1, hq5.2.1, hq5.2.2.1, hz⟩, hAtt.2.resolve_right (by linarith)⟩)
      · exact Or.inl (Or.inr ⟨⟨hq5.1, hq5.2.1, le_of_not_ge hz, hq5.2.2.2⟩, hAtt.2⟩)
    · exact Or.inr (le_of_not_ge h)
  exact continuousOn_univ.mp (((hc₁.union_of_isClosed hc₂ hS₁ hS₂).union_of_isClosed hc₃ (hS₁.union hS₂) hS₃).mono hcov)

/-- **Joint Injectivity & Pairwise Disjointness of `outerAtt`**:
`outerAtt i q₁ = outerAtt k q₂ → i = k ∧ q₁ = q₂`! -/
lemma outerAtt_eq_iff (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    (i k : ι) (q₁ q₂ : OuterB4Att) (hEq : A.outerAtt i q₁ = A.outerAtt k q₂) :
    i = k ∧ q₁ = q₂ := by
  -- Helper: if `q` is in `ModelA2` and `m = loFlow.symm y` equals `lo.attach2 i q`, then `y = lo.belt2 i q`!
  have hA2_eq_symm : ∀ (j : ι) (qA : ModelA2) (y : A.LoFlowCod),
      (A.lo.attach2 j qA).1 = (A.loFlow.symm y).1 →
      ∃ hB : qA.1 ∈ ModelBelt2, y.1 = A.lo.belt2 j ⟨qA.1, hB⟩ := fun j qA y hE => by
    have hm_dom : (A.lo.attach2 j qA).1 ∈ A.LoFlowDom := hE ▸ (A.loFlow.symm y).2
    have hB : qA.1 ∈ ModelBelt2 := by
      by_contra hnot
      exact hm_dom (mem_iUnion.mpr ⟨j, qA, hnot, rfl⟩)
    refine ⟨hB, ?_⟩
    have hsub : (⟨(A.lo.attach2 j qA).1, hm_dom⟩ : A.LoFlowDom) = A.loFlow.symm y := Subtype.ext hE
    have hfl := congrArg (fun x => (A.loFlow x).1) hsub
    rw [A.loFlow_corner j qA hB hm_dom, A.loFlow.apply_symm_apply] at hfl
    exact hfl.symm
  -- Helper: `outerAtt j q` with `supNorm4 (gOuterAttHomeo q) > 1/2` cannot equal `outerAtt m q'` with `≤ 1/2`!
  have hgt_ne_le : ∀ (j m : ι) (qa qb : OuterB4Att),
      1 / 2 < supNorm4 (gOuterAttHomeo qa).1 → supNorm4 (gOuterAttHomeo qb).1 ≤ 1 / 2 →
      A.outerAtt j qa ≠ A.outerAtt m qb := by
    intro j m qa qb hgt hle hE
    rw [A.outerAtt_on_annulus j qa (le_of_lt hgt)] at hE
    have hAtt := (gOuterAttHomeo_mem_half_iff qb).mp hle
    have hq5 := mem_Q5_iff.mp hAtt.1
    have hnot := A.outerCollarMid_not_mem_inner j m ⟨gOuterAttHomeo qa, le_of_lt hgt⟩ hgt
    by_cases hz : qb.1.2.2 ≤ 1 / 3
    · have hA2 : qb.1 ∈ ModelA2 := ⟨⟨hq5.1, hq5.2.1, hq5.2.2.1, hz⟩, hAtt.2.resolve_right (by linarith)⟩
      have hEqQ : A.outerAtt m qb = (A.lo.attach2 m ⟨qb.1, hA2⟩).1 := A.outerAtt_on_ModelA2 m ⟨qb.1, hA2⟩ hAtt
      rw [hEqQ] at hE
      obtain ⟨hB, hcol⟩ := hA2_eq_symm m ⟨qb.1, hA2⟩ _ hE.symm
      exact hnot.1 ⟨⟨qb.1, hB⟩, hcol.symm⟩
    · have hA3 : qb.1 ∈ ModelA3 := ⟨⟨hq5.1, hq5.2.1, le_of_not_ge hz, hq5.2.2.2⟩, hAtt.2⟩
      have hEqQ := A.outerAtt_on_ModelA3 m ⟨qb.1, hA3⟩ hAtt
      change A.outerAtt m qb = _ at hEqQ
      rw [hEqQ] at hE
      have hmid := congrArg Subtype.val (A.loFlow.symm.injective (Subtype.ext hE))
      exact hnot.2 ⟨_, hmid.symm⟩
  by_cases h1 : supNorm4 (gOuterAttHomeo q₁).1 ≤ 1 / 2
  · by_cases h2 : supNorm4 (gOuterAttHomeo q₂).1 ≤ 1 / 2
    · have hAtt1 := (gOuterAttHomeo_mem_half_iff q₁).mp h1
      have hAtt2 := (gOuterAttHomeo_mem_half_iff q₂).mp h2
      have hq15 := mem_Q5_iff.mp hAtt1.1; have hq25 := mem_Q5_iff.mp hAtt2.1
      by_cases hz1 : q₁.1.2.2 ≤ 1 / 3
      · have hA2₁ : q₁.1 ∈ ModelA2 := ⟨⟨hq15.1, hq15.2.1, hq15.2.2.1, hz1⟩, hAtt1.2.resolve_right (by linarith)⟩
        have hEq1 : A.outerAtt i q₁ = (A.lo.attach2 i ⟨q₁.1, hA2₁⟩).1 := A.outerAtt_on_ModelA2 i ⟨q₁.1, hA2₁⟩ hAtt1
        rw [hEq1] at hEq
        by_cases hz2 : q₂.1.2.2 ≤ 1 / 3
        · have hA2₂ : q₂.1 ∈ ModelA2 := ⟨⟨hq25.1, hq25.2.1, hq25.2.2.1, hz2⟩, hAtt2.2.resolve_right (by linarith)⟩
          have hEq2 : A.outerAtt k q₂ = (A.lo.attach2 k ⟨q₂.1, hA2₂⟩).1 := A.outerAtt_on_ModelA2 k ⟨q₂.1, hA2₂⟩ hAtt2
          rw [hEq2] at hEq
          have hik : i = k := by
            by_contra hne
            exact Set.disjoint_left.mp (A.lo.disjoint_A hne) (A.lo.attach2 i ⟨q₁.1, hA2₁⟩).2
              (hEq ▸ (A.lo.attach2 k ⟨q₂.1, hA2₂⟩).2)
          subst hik
          exact ⟨rfl, Subtype.ext (congrArg (fun x : ModelA2 => x.1) ((A.lo.attach2 i).injective (Subtype.ext hEq)))⟩
        · have hA3₂ : q₂.1 ∈ ModelA3 := ⟨⟨hq25.1, hq25.2.1, le_of_not_ge hz2, hq25.2.2.2⟩, hAtt2.2⟩
          have hEq2 := A.outerAtt_on_ModelA3 k ⟨q₂.1, hA3₂⟩ hAtt2
          change A.outerAtt k q₂ = _ at hEq2
          rw [hEq2] at hEq
          obtain ⟨hB₁, hcol⟩ := hA2_eq_symm i ⟨q₁.1, hA2₁⟩ _ hEq
          obtain ⟨hik, hqeq⟩ := A.belt2_eq_attach3_iff i k ⟨q₁.1, hB₁⟩ _ hcol.symm
          exact ⟨hik, Subtype.ext hqeq⟩
      · have hA3₁ : q₁.1 ∈ ModelA3 := ⟨⟨hq15.1, hq15.2.1, le_of_not_ge hz1, hq15.2.2.2⟩, hAtt1.2⟩
        have hEq1 := A.outerAtt_on_ModelA3 i ⟨q₁.1, hA3₁⟩ hAtt1
        change A.outerAtt i q₁ = _ at hEq1
        rw [hEq1] at hEq
        by_cases hz2 : q₂.1.2.2 ≤ 1 / 3
        · have hA2₂ : q₂.1 ∈ ModelA2 := ⟨⟨hq25.1, hq25.2.1, hq25.2.2.1, hz2⟩, hAtt2.2.resolve_right (by linarith)⟩
          have hEq2 : A.outerAtt k q₂ = (A.lo.attach2 k ⟨q₂.1, hA2₂⟩).1 := A.outerAtt_on_ModelA2 k ⟨q₂.1, hA2₂⟩ hAtt2
          rw [hEq2] at hEq
          obtain ⟨hB₂, hcol⟩ := hA2_eq_symm k ⟨q₂.1, hA2₂⟩ _ hEq.symm
          obtain ⟨hki, hqeq⟩ := A.belt2_eq_attach3_iff k i ⟨q₂.1, hB₂⟩ _ hcol.symm
          exact ⟨hki.symm, Subtype.ext hqeq.symm⟩
        · have hA3₂ : q₂.1 ∈ ModelA3 := ⟨⟨hq25.1, hq25.2.1, le_of_not_ge hz2, hq25.2.2.2⟩, hAtt2.2⟩
          have hEq2 := A.outerAtt_on_ModelA3 k ⟨q₂.1, hA3₂⟩ hAtt2
          change A.outerAtt k q₂ = _ at hEq2
          rw [hEq2] at hEq
          have hmid : (A.hi.attach3 (A.perm i) _).1 = (A.hi.attach3 (A.perm k) _).1 :=
            congrArg Subtype.val (A.loFlow.symm.injective (Subtype.ext hEq))
          have hik : i = k := by
            by_contra hne
            exact Set.disjoint_left.mp (A.hi.disjoint_C (A.perm.injective.ne hne))
              (A.hi.attach3 (A.perm i) _).2 (hmid ▸ (A.hi.attach3 (A.perm k) _).2)
          subst hik
          exact ⟨rfl, Subtype.ext (congrArg (fun x : ModelAttach3 => x.1) ((A.hi.attach3 (A.perm i)).injective (Subtype.ext hmid)))⟩
    · exact False.elim (hgt_ne_le k i q₂ q₁ (not_le.mp h2) h1 hEq.symm)
  · by_cases h2 : supNorm4 (gOuterAttHomeo q₂).1 ≤ 1 / 2
    · exact False.elim (hgt_ne_le i k q₁ q₂ (not_le.mp h1) h2 hEq)
    · rw [A.outerAtt_on_annulus i q₁ (le_of_not_ge h1), A.outerAtt_on_annulus k q₂ (le_of_not_ge h2)] at hEq
      have hmid := congrArg Subtype.val (A.loFlow.symm.injective (Subtype.ext hEq))
      obtain ⟨hik, hw⟩ := A.outerCollarMid_eq_iff i k ⟨gOuterAttHomeo q₁, le_of_not_ge h1⟩
        ⟨gOuterAttHomeo q₂, le_of_not_ge h2⟩ hmid
      exact ⟨hik, gOuterAttHomeo.injective (congrArg Subtype.val hw)⟩

lemma locallyFinite_outerAtt (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) :
    LocallyFinite (fun i => Set.range (A.outerAtt i)) := by
  intro m₀
  by_cases hm : m₀ ∈ A.LoFlowDom
  · set m := A.loFlow ⟨m₀, hm⟩
    obtain ⟨U₁, hU₁_nhds, hU₁_fin⟩ := A.locallyFinite_loBeltExt m.1
    obtain ⟨U₂, hU₂_nhds, hU₂_fin⟩ := A.locallyFinite_hiAttExt m.1
    obtain ⟨U₀, hU₀_nhds, hU₀_fin⟩ := A.lo.locallyFinite_A m₀
    have hpre : (Subtype.val ⁻¹' (U₁ ∩ U₂) : Set A.LoFlowCod) ∈ 𝓝 m :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (Filter.inter_mem hU₁_nhds hU₂_nhds)
    have hdom_nhds : A.loFlow ⁻¹' (Subtype.val ⁻¹' (U₁ ∩ U₂)) ∈ 𝓝 (⟨m₀, hm⟩ : A.LoFlowDom) :=
      A.loFlow.continuous.continuousAt.preimage_mem_nhds hpre
    rw [nhds_subtype_eq_comap] at hdom_nhds
    obtain ⟨V₀, hV₀_nhds, hV₀_sub⟩ := Filter.mem_comap.mp hdom_nhds
    refine ⟨U₀ ∩ V₀, Filter.inter_mem hU₀_nhds hV₀_nhds, (hU₀_fin.union (hU₁_fin.union hU₂_fin)).subset fun i hi => ?_⟩
    rcases hi with ⟨x, ⟨q, rfl⟩, hxU₀, hxV₀⟩
    by_cases hhalf : supNorm4 (gOuterAttHomeo q).1 ≤ 1 / 2
    · have hAtt := (gOuterAttHomeo_mem_half_iff q).mp hhalf
      have hq5 := mem_Q5_iff.mp hAtt.1
      by_cases hz : q.1.2.2 ≤ 1 / 3
      · left
        have hA2 : q.1 ∈ ModelA2 := ⟨⟨hq5.1, hq5.2.1, hq5.2.2.1, hz⟩, hAtt.2.resolve_right (by linarith)⟩
        have hEqQ : A.outerAtt i q = (A.lo.attach2 i ⟨q.1, hA2⟩).1 := A.outerAtt_on_ModelA2 i ⟨q.1, hA2⟩ hAtt
        rw [hEqQ] at hxU₀
        exact ⟨_, (A.lo.attach2 i ⟨q.1, hA2⟩).2, hxU₀⟩
      · right; right
        have hA3 : q.1 ∈ ModelA3 := ⟨⟨hq5.1, hq5.2.1, le_of_not_ge hz, hq5.2.2.2⟩, hAtt.2⟩
        have hEqQ := A.outerAtt_on_ModelA3 i ⟨q.1, hA3⟩ hAtt
        change A.outerAtt i q = _ at hEqQ
        rw [hEqQ] at hxV₀
        have hmem : (A.loFlow (A.loFlow.symm ⟨(A.hi.attach3 (A.perm i) _).1, A.attach3_ModelA3_mem_LoFlowCod i ⟨q.1, hA3⟩⟩)).1 ∈ U₁ ∩ U₂ :=
          hV₀_sub hxV₀
        rw [A.loFlow.apply_symm_apply] at hmem
        exact ⟨_, by rw [A.hiAtt_eq]; exact ⟨_, rfl⟩, hmem.2⟩
    · right
      rw [A.outerAtt_on_annulus i q (le_of_not_ge hhalf)] at hxV₀
      have hmem : (A.loFlow (A.loFlow.symm ⟨A.outerCollarMid i ⟨gOuterAttHomeo q, le_of_not_ge hhalf⟩,
          A.outerCollarMid_mem_LoFlowCod i _⟩)).1 ∈ U₁ ∩ U₂ := hV₀_sub hxV₀
      rw [A.loFlow.apply_symm_apply] at hmem
      by_cases h13 : (qHalfOfAnnulus ⟨gOuterAttHomeo q, le_of_not_ge hhalf⟩).1.2.2 ≤ 1 / 3
      · left
        refine ⟨A.outerCollarMid i ⟨gOuterAttHomeo q, le_of_not_ge hhalf⟩, ?_, hmem.1⟩
        by_cases h0 : (qHalfOfAnnulus ⟨gOuterAttHomeo q, le_of_not_ge hhalf⟩).1.2.2 ≤ 0
        · rw [A.outerCollarMid_eq_region1 i _ h0]; exact ⟨_, rfl⟩
        · rw [A.outerCollarMid_eq_region2 i _ (le_of_not_ge h0) h13]; exact ⟨_, rfl⟩
      · right
        refine ⟨A.outerCollarMid i ⟨gOuterAttHomeo q, le_of_not_ge hhalf⟩, ?_, hmem.2⟩
        by_cases h12 : (qHalfOfAnnulus ⟨gOuterAttHomeo q, le_of_not_ge hhalf⟩).1.2.2 ≤ 1 / 2
        · rw [A.outerCollarMid_eq_region3 i _ (le_of_not_ge h13) h12]; exact ⟨_, rfl⟩
        · rw [A.outerCollarMid_eq_region4 i _ (le_of_not_ge h12)]; exact ⟨_, rfl⟩
  · -- `m₀ ∈ int(A i₀) ⊆ outerAtt i₀ '' OuterB4AttInt` (open by 4D Invariance of Domain!):
    have hnot : m₀ ∈ ⋃ i, (fun q : ModelA2 => (A.lo.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2} := by
      by_contra h; exact hm h
    rcases mem_iUnion.mp hnot with ⟨i₀, q₀, hq₀, rfl⟩
    have hAtt₀ : q₀.1 ∈ B4Att := ⟨ModelH2_subset_Q5 q₀.2.1, Or.inl q₀.2.2⟩
    have hInt₀ : q₀.1 ∈ OuterB4AttInt := by
      refine ⟨B4Att_subset_OuterB4Att hAtt₀, by linarith [q₀.2.1.2.1], fun _ => by linarith [q₀.2.1.2.2.1]⟩
    let O : Set M₀ := (A.outerAtt i₀ ∘ gOuterAttHomeo.symm) '' {w : Q4 | w.1 ∈ Q4Int}
    have hO_open : IsOpen O :=
      isOpen_image_Q4Int_of_continuous_injective_4d (A.outerAtt i₀ ∘ gOuterAttHomeo.symm)
        ((A.continuous_outerAtt i₀).comp gOuterAttHomeo.symm.continuous)
        (fun w₁ w₂ hE => gOuterAttHomeo.symm.injective (A.outerAtt_eq_iff i₀ i₀ _ _ hE).2)
    have hm_O : (A.lo.attach2 i₀ q₀).1 ∈ O := by
      refine ⟨gOuterAttHomeo ⟨q₀.1, B4Att_subset_OuterB4Att hAtt₀⟩,
        (gOuterAttHomeo_mem_Q4Int_iff _).mpr hInt₀, ?_⟩
      change A.outerAtt i₀ (gOuterAttHomeo.symm (gOuterAttHomeo ⟨q₀.1, B4Att_subset_OuterB4Att hAtt₀⟩)) = _
      rw [gOuterAttHomeo.symm_apply_apply, A.outerAtt_on_ModelA2 i₀ q₀ hAtt₀]
    refine ⟨O, hO_open.mem_nhds hm_O, (Set.finite_singleton i₀).subset fun j hj => ?_⟩
    rcases hj with ⟨x, ⟨q, rfl⟩, ⟨w, _, hEq⟩⟩
    exact (A.outerAtt_eq_iff j i₀ q (gOuterAttHomeo.symm w) hEq.symm).1

/-- **Inner Surgered Top 4-Ball Embedding `innerTop i : B4Top → M₁`**:
Agrees with `hiBelt3 (perm i)` on `ModelH3 ∩ B4Top = ModelBelt3`, and `hiFlow ∘ Lo.belt2 i` on
`ModelH2 ∩ B4Top`! -/
def innerTop (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) (q : B4Top) : M₁ :=
  have hq5 := mem_Q5_iff.mp q.2.1
  if hz13 : q.1.2.2 ≤ 1 / 3 then
    have h2 : q.1 ∈ ModelH2 := ⟨hq5.1, hq5.2.1, hq5.2.2.1, hz13⟩
    (A.hiFlow ⟨A.lo.belt2 i ⟨q.1, ⟨h2, by rcases q.2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩⟩,
      A.belt2_B4Top_mem_HiFlowDom i q.1 h2 q.2⟩).1
  else
    have h3 : q.1 ∈ ModelH3 := ⟨hq5.1, hq5.2.1, le_of_not_ge hz13, hq5.2.2.2⟩
    have hB3 : q.1 ∈ ModelBelt3 := ⟨h3, q.2.2.resolve_right (by linarith)⟩
    A.hiBelt3 (A.perm i) ⟨q.1, hB3⟩

lemma innerTop_on_H2 (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) (q : B4Top) (h2 : q.1 ∈ ModelH2) :
    A.innerTop i q =
      (A.hiFlow ⟨A.lo.belt2 i ⟨q.1, ⟨h2, by rcases q.2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩⟩,
        A.belt2_B4Top_mem_HiFlowDom i q.1 h2 q.2⟩).1 := by
  unfold innerTop; rw [dite_eq_left h2.2.2.2]

lemma innerTop_on_H3 (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) (q : B4Top) (h3 : q.1 ∈ ModelH3) :
    let hB3 : q.1 ∈ ModelBelt3 := ⟨h3, q.2.2.resolve_right (by linarith [h3.2.2.1])⟩
    A.innerTop i q = A.hiBelt3 (A.perm i) ⟨q.1, hB3⟩ := by
  intro hB3; unfold innerTop
  by_cases hz : q.1.2.2 ≤ 1 / 3
  · rw [dite_eq_left hz]
    dsimp only
    have hq2 : q.1 ∈ ModelH2 := ⟨h3.1, h3.2.1, by linarith [h3.2.2.1], hz⟩
    have hAtt3 : q.1 ∈ ModelAttach3 := ⟨h3, Or.inr (Or.inl (le_antisymm hz h3.2.2.1))⟩
    have heq := A.belt2_eq_attach3_on_inter i q.1 hq2 h3
    have hm : (A.hi.attach3 (A.perm i) ⟨q.1, hAtt3⟩).1 ∈ A.HiFlowDom :=
      heq ▸ A.belt2_B4Top_mem_HiFlowDom i q.1 hq2 q.2
    have hsub : (⟨A.lo.belt2 i ⟨q.1, _⟩, A.belt2_B4Top_mem_HiFlowDom i q.1 hq2 q.2⟩ : A.HiFlowDom) =
        ⟨(A.hi.attach3 (A.perm i) ⟨q.1, hAtt3⟩).1, hm⟩ := Subtype.ext heq
    rw [hsub, A.hiFlow_corner (A.perm i) ⟨q.1, hAtt3⟩ hB3 hm]
  · rw [dite_eq_right hz]

lemma continuous_innerTop (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) (i : ι) :
    Continuous (A.innerTop i) := by
  let S₁ : Set B4Top := {q | q.1.2.2 ≤ 1 / 3}
  let S₂ : Set B4Top := {q | 1 / 3 ≤ q.1.2.2}
  have hz_cont : Continuous (fun q : B4Top => q.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hS₁ : IsClosed S₁ := isClosed_le hz_cont continuous_const
  have hS₂ : IsClosed S₂ := isClosed_le continuous_const hz_cont
  have hc₁ : ContinuousOn (A.innerTop i) S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (S₁.domRestrict (A.innerTop i)) = fun q : S₁ =>
        have hq5 := mem_Q5_iff.mp q.1.2.1
        have h2 : q.1.1 ∈ ModelH2 := ⟨hq5.1, hq5.2.1, hq5.2.2.1, q.2⟩
        (A.hiFlow ⟨A.lo.belt2 i ⟨q.1.1, ⟨h2, by rcases q.1.2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩⟩,
          A.belt2_B4Top_mem_HiFlowDom i q.1.1 h2 q.1.2⟩).1 := by
      funext q
      have hq5 := mem_Q5_iff.mp q.1.2.1
      exact A.innerTop_on_H2 i q.1 ⟨hq5.1, hq5.2.1, hq5.2.2.1, q.2⟩
    rw [hfun]
    exact continuous_subtype_val.comp (A.hiFlow.continuous.comp
      (((A.lo.continuous_belt2 i).comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _))
  have hc₂ : ContinuousOn (A.innerTop i) S₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (S₂.domRestrict (A.innerTop i)) = fun q : S₂ =>
        have hq5 := mem_Q5_iff.mp q.1.2.1
        have h3 : q.1.1 ∈ ModelH3 := ⟨hq5.1, hq5.2.1, q.2, hq5.2.2.2⟩
        A.hiBelt3 (A.perm i) ⟨q.1.1, ⟨h3, q.1.2.2.resolve_right (by linarith [h3.2.2.1])⟩⟩ := by
      funext q
      have hq5 := mem_Q5_iff.mp q.1.2.1
      exact A.innerTop_on_H3 i q.1 ⟨hq5.1, hq5.2.1, q.2, hq5.2.2.2⟩
    rw [hfun]
    exact (A.continuous_hiBelt3 (A.perm i)).comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  exact continuousOn_univ.mp ((hc₁.union_of_isClosed hc₂ hS₁ hS₂).mono fun q _ => le_total q.1.2.2 (1 / 3))

lemma innerTop_eq_iff (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    (i k : ι) (q₁ q₂ : B4Top) (hEq : A.innerTop i q₁ = A.innerTop k q₂) :
    i = k ∧ q₁ = q₂ := by
  have hB3_eq_hiFlow : ∀ (j : ι) (qB : ModelBelt3) (x : A.HiFlowDom),
      A.hiBelt3 (A.perm j) qB = (A.hiFlow x).1 →
      ∃ hA : qB.1 ∈ ModelAttach3, x.1 = (A.hi.attach3 (A.perm j) ⟨qB.1, hA⟩).1 := fun j qB x hE => by
    have hm_cod : A.hiBelt3 (A.perm j) qB ∈ A.HiFlowCod := hE ▸ (A.hiFlow x).2
    have hA : qB.1 ∈ ModelAttach3 := by
      by_contra hnot
      exact hm_cod (mem_iUnion.mpr ⟨A.perm j, qB, hnot, rfl⟩)
    refine ⟨hA, ?_⟩
    have hm_dom : (A.hi.attach3 (A.perm j) ⟨qB.1, hA⟩).1 ∈ A.HiFlowDom := by
      intro hmem; rcases mem_iUnion.mp hmem with ⟨j', r, hrNotB, hEq'⟩
      dsimp only at hEq'
      have hj' : j' = A.perm j := by
        by_contra hne
        exact Set.disjoint_left.mp (A.hi.disjoint_C hne) (A.hi.attach3 j' r).2
          (hEq' ▸ (A.hi.attach3 (A.perm j) ⟨qB.1, hA⟩).2)
      subst hj'
      exact hrNotB (congrArg Subtype.val ((A.hi.attach3 (A.perm j)).injective (Subtype.ext hEq')) ▸ qB.2)
    have hfl : A.hiFlow ⟨(A.hi.attach3 (A.perm j) ⟨qB.1, hA⟩).1, hm_dom⟩ = A.hiFlow x := by
      apply Subtype.ext; rw [A.hiFlow_corner (A.perm j) ⟨qB.1, hA⟩ qB.2 hm_dom, hE]
    exact (congrArg Subtype.val (A.hiFlow.injective hfl)).symm
  have hq15 := mem_Q5_iff.mp q₁.2.1; have hq25 := mem_Q5_iff.mp q₂.2.1
  by_cases hz1 : q₁.1.2.2 ≤ 1 / 3
  · have h2₁ : q₁.1 ∈ ModelH2 := ⟨hq15.1, hq15.2.1, hq15.2.2.1, hz1⟩
    rw [A.innerTop_on_H2 i q₁ h2₁] at hEq
    by_cases hz2 : q₂.1.2.2 ≤ 1 / 3
    · have h2₂ : q₂.1 ∈ ModelH2 := ⟨hq25.1, hq25.2.1, hq25.2.2.1, hz2⟩
      rw [A.innerTop_on_H2 k q₂ h2₂] at hEq
      have hmid := congrArg Subtype.val (A.hiFlow.injective (Subtype.ext hEq))
      dsimp only at hmid
      rw [A.loBelt_eq, A.loBelt_eq] at hmid
      have hik : i = k := by
        by_contra hne; exact Set.disjoint_left.mp (A.disjoint_loBeltExt hne) ⟨_, rfl⟩ ⟨_, hmid.symm⟩
      subst hik
      have harg := A.injective_loBeltExt i hmid
      have hq2_eq : (⟨q₁.1, h2₁⟩ : ModelH2) = ⟨q₂.1, h2₂⟩ :=
        (modelH2ToDiskCap (A.r_y_pos i)).injective
          (Prod.ext (Subtype.ext (congrArg (fun p => p.1.1) harg)) (Subtype.ext (congrArg (fun p => p.2.1) harg)))
      exact ⟨rfl, Subtype.ext (congrArg (fun x : ModelH2 => x.1) hq2_eq)⟩
    · have h3₂ : q₂.1 ∈ ModelH3 := ⟨hq25.1, hq25.2.1, le_of_not_ge hz2, hq25.2.2.2⟩
      rw [A.innerTop_on_H3 k q₂ h3₂] at hEq
      obtain ⟨hA₂, hmid⟩ := hB3_eq_hiFlow k _ _ hEq.symm
      obtain ⟨hik, hqeq⟩ := A.belt2_eq_attach3_iff i k _ ⟨q₂.1, hA₂⟩ hmid
      exact ⟨hik, Subtype.ext hqeq⟩
  · have h3₁ : q₁.1 ∈ ModelH3 := ⟨hq15.1, hq15.2.1, le_of_not_ge hz1, hq15.2.2.2⟩
    rw [A.innerTop_on_H3 i q₁ h3₁] at hEq
    by_cases hz2 : q₂.1.2.2 ≤ 1 / 3
    · have h2₂ : q₂.1 ∈ ModelH2 := ⟨hq25.1, hq25.2.1, hq25.2.2.1, hz2⟩
      rw [A.innerTop_on_H2 k q₂ h2₂] at hEq
      obtain ⟨hA₁, hmid⟩ := hB3_eq_hiFlow i _ _ hEq
      obtain ⟨hki, hqeq⟩ := A.belt2_eq_attach3_iff k i _ ⟨q₁.1, hA₁⟩ hmid
      exact ⟨hki.symm, Subtype.ext hqeq.symm⟩
    · have h3₂ : q₂.1 ∈ ModelH3 := ⟨hq25.1, hq25.2.1, le_of_not_ge hz2, hq25.2.2.2⟩
      rw [A.innerTop_on_H3 k q₂ h3₂] at hEq
      have hik : i = k := by
        by_contra hne
        exact Set.disjoint_left.mp (A.disjoint_hiBelt3 (A.perm.injective.ne hne))
          ⟨_, rfl⟩ ⟨_, hEq.symm⟩
      subst hik
      exact ⟨rfl, Subtype.ext (congrArg (fun x : ModelBelt3 => x.1) (A.injective_hiBelt3 (A.perm i) hEq))⟩

lemma gTopAligned_mem_Q4Int_iff (q : B4Top) :
    (gTopAligned q).1 ∈ Q4Int ↔ q.1 ∉ B4Att := by
  have hnorm : supNorm4 (gTopAligned q).1 = supNorm4 (gTopHomeo q).1 := by
    change supNorm4 (if hx : supNorm4 (gTopHomeo q).1 = 0 then (0 : Euc 2 × Euc 2)
      else supNorm4 (gTopHomeo q).1 • (hMuBdryHomeo ⟨(supNorm4 (gTopHomeo q).1)⁻¹ • (gTopHomeo q).1, _⟩).1) =
      supNorm4 (gTopHomeo q).1
    by_cases h0 : supNorm4 (gTopHomeo q).1 = 0
    · rw [dite_eq_left h0, supNorm4_zero, h0]
    · rw [dite_eq_right h0, supNorm4_smul (supNorm4_nonneg _)]
      have h1 : supNorm4 (hMuBdryHomeo ⟨(supNorm4 (gTopHomeo q).1)⁻¹ • (gTopHomeo q).1, by
          change supNorm4 ((supNorm4 (gTopHomeo q).1)⁻¹ • (gTopHomeo q).1) = 1
          rw [supNorm4_smul (inv_nonneg.mpr (supNorm4_nonneg _)), inv_mul_cancel₀ h0]⟩).1 = 1 :=
        (hMuBdryHomeo _).2
      rw [h1, mul_one]
  change supNorm4 (gTopAligned q).1 < 1 ↔ q.1 ∉ B4Att
  rw [hnorm]
  have hq := mem_Q5_iff.mp q.2.1
  change max (supNorm q.1.1) (supNorm (((5 + 3 * q.1.2.2) / 8) • q.1.2.1)) < 1 ↔ q.1 ∉ B4Att
  rw [supNorm_smul, abs_of_nonneg (by linarith [hq.2.2.1]), max_lt_iff]
  constructor
  · rintro ⟨hu, hv⟩ hAtt
    rcases hAtt.2 with hx1 | hz1
    · linarith
    · have hy1 : supNorm q.1.2.1 = 1 := q.2.2.resolve_right (by linarith)
      rw [hz1, hy1] at hv; norm_num at hv
  · intro hNotAtt
    have hx_lt : supNorm q.1.1 < 1 := lt_of_le_of_ne hq.1 fun hx1 => hNotAtt ⟨q.2.1, Or.inl hx1⟩
    have hz_lt : q.1.2.2 < 1 := lt_of_le_of_ne hq.2.2.2 fun hz1 => hNotAtt ⟨q.2.1, Or.inr hz1⟩
    exact ⟨hx_lt, by nlinarith [hq.2.1, supNorm_nonneg q.1.2.1]⟩

lemma locallyFinite_innerTop (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) :
    LocallyFinite (fun i => Set.range (A.innerTop i)) := by
  intro m₁
  by_cases hm : m₁ ∈ A.HiFlowCod
  · set m := A.hiFlow.symm ⟨m₁, hm⟩
    obtain ⟨U_lo, hUlo_nhds, hUlo_fin⟩ := A.locallyFinite_loBeltExt m.1
    obtain ⟨U_b3, hUb3_nhds, hUb3_fin⟩ := A.locallyFinite_hiBelt3 m₁
    have hpre : (Subtype.val ⁻¹' U_lo : Set A.HiFlowDom) ∈ 𝓝 m :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hUlo_nhds
    have hcod_nhds : A.hiFlow.symm ⁻¹' (Subtype.val ⁻¹' U_lo) ∈ 𝓝 (⟨m₁, hm⟩ : A.HiFlowCod) :=
      A.hiFlow.symm.continuous.continuousAt.preimage_mem_nhds hpre
    rw [nhds_subtype_eq_comap] at hcod_nhds
    obtain ⟨V₁, hV₁_nhds, hV₁_sub⟩ := Filter.mem_comap.mp hcod_nhds
    let F_b3 : Set ι := A.perm ⁻¹' {j | (Set.range (A.hiBelt3 j) ∩ U_b3).Nonempty}
    have hFb3_fin : F_b3.Finite := hUb3_fin.preimage A.perm.injective.injOn
    refine ⟨U_b3 ∩ V₁, Filter.inter_mem hUb3_nhds hV₁_nhds, (hFb3_fin.union hUlo_fin).subset fun i hi => ?_⟩
    rcases hi with ⟨x, ⟨q, rfl⟩, hxU, hxV⟩
    have hq5 := mem_Q5_iff.mp q.2.1
    by_cases hz : q.1.2.2 ≤ 1 / 3
    · right
      have h2 : q.1 ∈ ModelH2 := ⟨hq5.1, hq5.2.1, hq5.2.2.1, hz⟩
      rw [A.innerTop_on_H2 i q h2] at hxV
      have hmem : (A.hiFlow.symm (A.hiFlow ⟨A.lo.belt2 i _, A.belt2_B4Top_mem_HiFlowDom i q.1 h2 q.2⟩)).1 ∈ U_lo :=
        hV₁_sub hxV
      rw [A.hiFlow.symm_apply_apply] at hmem
      dsimp only at hmem
      exact ⟨A.lo.belt2 i _, by rw [A.loBelt_eq]; exact ⟨_, rfl⟩, hmem⟩
    · left
      have h3 : q.1 ∈ ModelH3 := ⟨hq5.1, hq5.2.1, le_of_not_ge hz, hq5.2.2.2⟩
      rw [A.innerTop_on_H3 i q h3] at hxU
      exact ⟨_, ⟨_, rfl⟩, hxU⟩
  · have hnot : m₁ ∈ ⋃ j, A.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3} := by
      by_contra h; exact hm h
    rcases mem_iUnion.mp hnot with ⟨j₀, q₀, hq₀, rfl⟩
    obtain ⟨i₀, rfl⟩ := A.perm.surjective j₀
    have hTop₀ : q₀.1 ∈ B4Top := ⟨ModelH3_subset_Q5 q₀.2.1, Or.inl q₀.2.2⟩
    let O : Set M₁ := (A.innerTop i₀ ∘ gTopAligned.symm) '' {w : Q4 | w.1 ∈ Q4Int}
    have hO_open : IsOpen O :=
      isOpen_image_Q4Int_of_continuous_injective_4d (A.innerTop i₀ ∘ gTopAligned.symm)
        ((A.continuous_innerTop i₀).comp gTopAligned.symm.continuous)
        (fun w₁ w₂ hE => gTopAligned.symm.injective (A.innerTop_eq_iff i₀ i₀ _ _ hE).2)
    have hq₀_notAtt : q₀.1 ∉ B4Att := fun hAtt =>
      hq₀ ⟨q₀.2.1, by rcases hAtt.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
    have hw_int : (gTopAligned ⟨q₀.1, hTop₀⟩).1 ∈ Q4Int :=
      (gTopAligned_mem_Q4Int_iff ⟨q₀.1, hTop₀⟩).mpr hq₀_notAtt
    have hm_O : A.hiBelt3 (A.perm i₀) q₀ ∈ O := by
      refine ⟨gTopAligned ⟨q₀.1, hTop₀⟩, hw_int, ?_⟩
      change A.innerTop i₀ (gTopAligned.symm (gTopAligned ⟨q₀.1, hTop₀⟩)) = _
      rw [gTopAligned.symm_apply_apply, A.innerTop_on_H3 i₀ ⟨q₀.1, hTop₀⟩ q₀.2.1]
    refine ⟨O, hO_open.mem_nhds hm_O, (Set.finite_singleton i₀).subset fun k hk => ?_⟩
    rcases hk with ⟨x, ⟨q, rfl⟩, ⟨w, _, hEq⟩⟩
    exact (A.innerTop_eq_iff k i₀ q (gTopAligned.symm w) hEq.symm).1

abbrev ExtHalfDom (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) : Set M₀ :=
  (⋃ i, A.outerAtt i '' {q : OuterB4Att | q.1 ∈ B4Att ∧ q.1 ∉ B4Top})ᶜ

abbrev ExtHalfCod (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) : Set M₁ :=
  (⋃ i, A.innerTop i '' {q : B4Top | q.1 ∉ B4Att})ᶜ

lemma mem_LoFlowDom_of_mem_ExtHalfDom (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    {m₀ : M₀} (hm : m₀ ∈ A.ExtHalfDom) : m₀ ∈ A.LoFlowDom := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨i, q, hqNotB, rfl⟩
  have hAtt : q.1 ∈ B4Att := ⟨ModelH2_subset_Q5 q.2.1, Or.inl q.2.2⟩
  have hNotTop : q.1 ∉ B4Top := fun hTop =>
    hqNotB ⟨q.2.1, by rcases hTop.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
  exact hm (mem_iUnion.mpr ⟨i, ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩, ⟨hAtt, hNotTop⟩,
    A.outerAtt_on_ModelA2 i q hAtt⟩)

lemma loFlow_mem_HiFlowDom_of_mem_ExtHalfDom (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    {m₀ : M₀} (hm : m₀ ∈ A.ExtHalfDom) :
    (A.loFlow ⟨m₀, A.mem_LoFlowDom_of_mem_ExtHalfDom hm⟩).1 ∈ A.HiFlowDom := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨j, q, hqNotB3, hEq⟩
  obtain ⟨i, rfl⟩ := A.perm.surjective j
  dsimp only at hEq
  -- `q.1` cannot have `z = 1/3 ∧ supNorm q.1.1 < 1` because `loFlow m₀ ∈ LoFlowCod`!
  have hAtt : q.1 ∈ B4Att := by
    refine ⟨ModelH3_subset_Q5 q.2.1, ?_⟩
    rcases q.2.2 with hx1 | hz13 | hz1
    · exact Or.inl hx1
    · by_contra hnot
      have hq2 : q.1 ∈ ModelH2 := ⟨q.2.1.1, q.2.1.2.1, by linarith, le_of_eq hz13⟩
      have hB2 : q.1 ∈ ModelBelt2 := ⟨hq2, Or.inr (Or.inr hz13)⟩
      have hNotA2 : q.1 ∉ ModelA2 := fun hA2 => hnot (Or.inl hA2.2)
      have hmid := A.belt2_eq_attach3_on_inter i q.1 hq2 q.2.1
      exact (A.loFlow ⟨m₀, A.mem_LoFlowDom_of_mem_ExtHalfDom hm⟩).2
        (mem_iUnion.mpr ⟨i, ⟨q.1, hB2⟩, hNotA2, hmid.trans hEq⟩)
    · exact Or.inr hz1
  have hA3 : q.1 ∈ ModelA3 := ⟨q.2.1, hAtt.2⟩
  have hNotTop : q.1 ∉ B4Top := fun hTop =>
    hqNotB3 ⟨q.2.1, hTop.2.resolve_right (by linarith [q.2.1.2.2.1])⟩
  have hm0_eq : A.outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩ = m₀ := by
    rw [A.outerAtt_on_ModelA3 i ⟨q.1, hA3⟩ hAtt]
    have hsub : (⟨(A.hi.attach3 (A.perm i) q).1, A.attach3_ModelA3_mem_LoFlowCod i ⟨q.1, hA3⟩⟩ : A.LoFlowCod) =
        A.loFlow ⟨m₀, A.mem_LoFlowDom_of_mem_ExtHalfDom hm⟩ := Subtype.ext hEq
    rw [hsub, A.loFlow.symm_apply_apply]
  exact hm (mem_iUnion.mpr ⟨i, ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩, ⟨hAtt, hNotTop⟩, hm0_eq⟩)

lemma mem_HiFlowCod_of_mem_ExtHalfCod (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    {m₁ : M₁} (hm : m₁ ∈ A.ExtHalfCod) : m₁ ∈ A.HiFlowCod := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨j, q, hqNotA3, rfl⟩
  obtain ⟨i, rfl⟩ := A.perm.surjective j
  have hTop : q.1 ∈ B4Top := ⟨ModelH3_subset_Q5 q.2.1, Or.inl q.2.2⟩
  have hNotAtt : q.1 ∉ B4Att := fun hAtt =>
    hqNotA3 ⟨q.2.1, by rcases hAtt.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
  exact hm (mem_iUnion.mpr ⟨i, ⟨q.1, hTop⟩, hNotAtt, A.innerTop_on_H3 i ⟨q.1, hTop⟩ q.2.1⟩)

lemma hiFlow_symm_mem_LoFlowCod_of_mem_ExtHalfCod (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    {m₁ : M₁} (hm : m₁ ∈ A.ExtHalfCod) :
    (A.hiFlow.symm ⟨m₁, A.mem_HiFlowCod_of_mem_ExtHalfCod hm⟩).1 ∈ A.LoFlowCod := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨i, q, hqNotA2, hEq⟩
  have hTop : q.1 ∈ B4Top := by
    refine ⟨ModelH2_subset_Q5 q.2.1, ?_⟩
    rcases q.2.2 with hy1 | hzm1 | hz13
    · exact Or.inl hy1
    · exact Or.inr hzm1
    · by_contra hnot
      have hq3 : q.1 ∈ ModelH3 := ⟨q.2.1.1, q.2.1.2.1, le_of_eq hz13.symm, by linarith⟩
      have hAtt3 : q.1 ∈ ModelAttach3 := ⟨hq3, Or.inr (Or.inl hz13)⟩
      have hNotB3 : q.1 ∉ ModelBelt3 := fun hB3 => hnot (Or.inl hB3.2)
      have hmid := A.belt2_eq_attach3_on_inter i q.1 q.2.1 hq3
      exact (A.hiFlow.symm ⟨m₁, A.mem_HiFlowCod_of_mem_ExtHalfCod hm⟩).2
        (mem_iUnion.mpr ⟨A.perm i, ⟨q.1, hAtt3⟩, hNotB3, hmid.symm.trans hEq⟩)
  have hNotAtt : q.1 ∉ B4Att := fun hAtt =>
    hqNotA2 ⟨q.2.1, hAtt.2.resolve_right (by linarith [q.2.1.2.2.2])⟩
  have hm1_eq : A.innerTop i ⟨q.1, hTop⟩ = m₁ := by
    rw [A.innerTop_on_H2 i ⟨q.1, hTop⟩ q.2.1]
    have hsub : (⟨A.lo.belt2 i q, A.belt2_B4Top_mem_HiFlowDom i q.1 q.2.1 hTop⟩ : A.HiFlowDom) =
        A.hiFlow.symm ⟨m₁, A.mem_HiFlowCod_of_mem_ExtHalfCod hm⟩ := Subtype.ext hEq
    rw [hsub, A.hiFlow.apply_symm_apply]
  exact hm (mem_iUnion.mpr ⟨i, ⟨q.1, hTop⟩, hNotAtt, hm1_eq⟩)

lemma extHalf_fwd_mem (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    {m₀ : M₀} (hm : m₀ ∈ A.ExtHalfDom) :
    (A.hiFlow ⟨(A.loFlow ⟨m₀, A.mem_LoFlowDom_of_mem_ExtHalfDom hm⟩).1,
      A.loFlow_mem_HiFlowDom_of_mem_ExtHalfDom hm⟩).1 ∈ A.ExtHalfCod := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨i, q, hNotAtt, hEq⟩
  have hq5 := mem_Q5_iff.mp q.2.1
  by_cases hz : q.1.2.2 ≤ 1 / 3
  · have h2 : q.1 ∈ ModelH2 := ⟨hq5.1, hq5.2.1, hq5.2.2.1, hz⟩
    rw [A.innerTop_on_H2 i q h2] at hEq
    have hmid := congrArg Subtype.val (A.hiFlow.injective (Subtype.ext hEq))
    have hNotA2 : q.1 ∉ ModelA2 := fun hA2 => hNotAtt ⟨q.2.1, Or.inl hA2.2⟩
    exact (A.loFlow ⟨m₀, A.mem_LoFlowDom_of_mem_ExtHalfDom hm⟩).2
      (mem_iUnion.mpr ⟨i, ⟨q.1, ⟨h2, by rcases q.2.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩⟩,
        hNotA2, hmid⟩)
  · have h3 : q.1 ∈ ModelH3 := ⟨hq5.1, hq5.2.1, le_of_not_ge hz, hq5.2.2.2⟩
    rw [A.innerTop_on_H3 i q h3] at hEq
    have hNotA3 : q.1 ∉ ModelAttach3 := fun hA3 => by
      rcases hA3.2 with hx1 | hz13 | hz1
      · exact hNotAtt ⟨q.2.1, Or.inl hx1⟩
      · exact hz (le_of_eq hz13)
      · exact hNotAtt ⟨q.2.1, Or.inr hz1⟩
    exact (A.hiFlow ⟨_, A.loFlow_mem_HiFlowDom_of_mem_ExtHalfDom hm⟩).2
      (mem_iUnion.mpr ⟨A.perm i, ⟨q.1, ⟨h3, q.2.2.resolve_right (by linarith [h3.2.2.1])⟩⟩, hNotA3, hEq⟩)

lemma extHalf_bwd_mem (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    {m₁ : M₁} (hm : m₁ ∈ A.ExtHalfCod) :
    (A.loFlow.symm ⟨(A.hiFlow.symm ⟨m₁, A.mem_HiFlowCod_of_mem_ExtHalfCod hm⟩).1,
      A.hiFlow_symm_mem_LoFlowCod_of_mem_ExtHalfCod hm⟩).1 ∈ A.ExtHalfDom := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨i, q, ⟨hAtt, hNotTop⟩, hEq⟩
  have hq5 := mem_Q5_iff.mp hAtt.1
  by_cases hz : q.1.2.2 ≤ 1 / 3
  · have hA2 : q.1 ∈ ModelA2 := ⟨⟨hq5.1, hq5.2.1, hq5.2.2.1, hz⟩, hAtt.2.resolve_right (by linarith)⟩
    have hEqQ : A.outerAtt i q = (A.lo.attach2 i ⟨q.1, hA2⟩).1 := A.outerAtt_on_ModelA2 i ⟨q.1, hA2⟩ hAtt
    rw [hEqQ] at hEq
    have hNotB2 : q.1 ∉ ModelBelt2 := fun hB2 => by
      rcases hB2.2 with hy1 | hzm1 | hz13
      · exact hNotTop ⟨hAtt.1, Or.inl hy1⟩
      · exact hNotTop ⟨hAtt.1, Or.inr hzm1⟩
      · have hq3 : q.1 ∈ ModelH3 := ⟨hq5.1, hq5.2.1, le_of_eq hz13.symm, by linarith⟩
        have hAtt3 : q.1 ∈ ModelAttach3 := ⟨hq3, Or.inr (Or.inl hz13)⟩
        have hNotB3 : q.1 ∉ ModelBelt3 := fun hB3 => hNotTop ⟨hAtt.1, Or.inl hB3.2⟩
        have hdom : (A.lo.attach2 i ⟨q.1, hA2⟩).1 ∈ A.LoFlowDom := hEq ▸ (A.loFlow.symm _).2
        have hsub : (⟨(A.lo.attach2 i ⟨q.1, hA2⟩).1, hdom⟩ : A.LoFlowDom) =
            A.loFlow.symm ⟨(A.hiFlow.symm ⟨m₁, A.mem_HiFlowCod_of_mem_ExtHalfCod hm⟩).1,
              A.hiFlow_symm_mem_LoFlowCod_of_mem_ExtHalfCod hm⟩ := Subtype.ext hEq
        have hfl := congrArg (fun x => (A.loFlow x).1) hsub
        rw [A.loFlow_corner i ⟨q.1, hA2⟩ hB2 hdom, A.loFlow.apply_symm_apply] at hfl
        have hmid := A.belt2_eq_attach3_on_inter i q.1 hA2.1 hq3
        exact (A.hiFlow.symm ⟨m₁, A.mem_HiFlowCod_of_mem_ExtHalfCod hm⟩).2
          (mem_iUnion.mpr ⟨A.perm i, ⟨q.1, hAtt3⟩, hNotB3, hmid.symm.trans hfl⟩)
    exact (A.loFlow.symm ⟨_, A.hiFlow_symm_mem_LoFlowCod_of_mem_ExtHalfCod hm⟩).2
      (mem_iUnion.mpr ⟨i, ⟨q.1, hA2⟩, hNotB2, hEq⟩)
  · have hA3 : q.1 ∈ ModelA3 := ⟨⟨hq5.1, hq5.2.1, le_of_not_ge hz, hq5.2.2.2⟩, hAtt.2⟩
    have hEqQ := A.outerAtt_on_ModelA3 i ⟨q.1, hA3⟩ hAtt
    change A.outerAtt i q = _ at hEqQ
    rw [hEqQ] at hEq
    have hmid := congrArg Subtype.val (A.loFlow.symm.injective (Subtype.ext hEq))
    have hNotB3 : q.1 ∉ ModelBelt3 := fun hB3 => hNotTop ⟨hAtt.1, Or.inl hB3.2⟩
    exact (A.hiFlow.symm ⟨m₁, A.mem_HiFlowCod_of_mem_ExtHalfCod hm⟩).2
      (mem_iUnion.mpr ⟨A.perm i, ⟨q.1, ⟨hA3.1, by rcases hA3.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩⟩,
        hNotB3, hmid⟩)

/-- **Exterior Through-Flow Homeomorphism `extHalfIso : ExtHalfDom ≃ₜ ExtHalfCod`** (`hiFlow ∘ loFlow`)! -/
def extHalfIso (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) : A.ExtHalfDom ≃ₜ A.ExtHalfCod where
  toFun m := ⟨(A.hiFlow ⟨(A.loFlow ⟨m.1, A.mem_LoFlowDom_of_mem_ExtHalfDom m.2⟩).1,
    A.loFlow_mem_HiFlowDom_of_mem_ExtHalfDom m.2⟩).1, A.extHalf_fwd_mem m.2⟩
  invFun m₁ := ⟨(A.loFlow.symm ⟨(A.hiFlow.symm ⟨m₁.1, A.mem_HiFlowCod_of_mem_ExtHalfCod m₁.2⟩).1,
    A.hiFlow_symm_mem_LoFlowCod_of_mem_ExtHalfCod m₁.2⟩).1, A.extHalf_bwd_mem m₁.2⟩
  left_inv m := Subtype.ext (by
    dsimp only
    have h1 : A.hiFlow.symm ⟨(A.hiFlow ⟨(A.loFlow ⟨m.1, A.mem_LoFlowDom_of_mem_ExtHalfDom m.2⟩).1,
        A.loFlow_mem_HiFlowDom_of_mem_ExtHalfDom m.2⟩).1,
        A.mem_HiFlowCod_of_mem_ExtHalfCod (A.extHalf_fwd_mem m.2)⟩ =
        ⟨(A.loFlow ⟨m.1, A.mem_LoFlowDom_of_mem_ExtHalfDom m.2⟩).1, A.loFlow_mem_HiFlowDom_of_mem_ExtHalfDom m.2⟩ :=
      A.hiFlow.symm_apply_apply _
    have h2 : (⟨(A.hiFlow.symm ⟨(A.hiFlow ⟨(A.loFlow ⟨m.1, A.mem_LoFlowDom_of_mem_ExtHalfDom m.2⟩).1,
          A.loFlow_mem_HiFlowDom_of_mem_ExtHalfDom m.2⟩).1,
          A.mem_HiFlowCod_of_mem_ExtHalfCod (A.extHalf_fwd_mem m.2)⟩).1,
        A.hiFlow_symm_mem_LoFlowCod_of_mem_ExtHalfCod (A.extHalf_fwd_mem m.2)⟩ : A.LoFlowCod) =
        A.loFlow ⟨m.1, A.mem_LoFlowDom_of_mem_ExtHalfDom m.2⟩ := Subtype.ext (congrArg (fun x : A.HiFlowDom => x.1) h1)
    rw [h2, A.loFlow.symm_apply_apply])
  right_inv m₁ := Subtype.ext (by
    dsimp only
    have h1 : A.loFlow ⟨(A.loFlow.symm ⟨(A.hiFlow.symm ⟨m₁.1, A.mem_HiFlowCod_of_mem_ExtHalfCod m₁.2⟩).1,
        A.hiFlow_symm_mem_LoFlowCod_of_mem_ExtHalfCod m₁.2⟩).1,
        A.mem_LoFlowDom_of_mem_ExtHalfDom (A.extHalf_bwd_mem m₁.2)⟩ =
        ⟨(A.hiFlow.symm ⟨m₁.1, A.mem_HiFlowCod_of_mem_ExtHalfCod m₁.2⟩).1, A.hiFlow_symm_mem_LoFlowCod_of_mem_ExtHalfCod m₁.2⟩ :=
      A.loFlow.apply_symm_apply _
    have h2 : (⟨(A.loFlow ⟨(A.loFlow.symm ⟨(A.hiFlow.symm ⟨m₁.1, A.mem_HiFlowCod_of_mem_ExtHalfCod m₁.2⟩).1,
          A.hiFlow_symm_mem_LoFlowCod_of_mem_ExtHalfCod m₁.2⟩).1,
          A.mem_LoFlowDom_of_mem_ExtHalfDom (A.extHalf_bwd_mem m₁.2)⟩).1,
        A.loFlow_mem_HiFlowDom_of_mem_ExtHalfDom (A.extHalf_bwd_mem m₁.2)⟩ : A.HiFlowDom) =
        A.hiFlow.symm ⟨m₁.1, A.mem_HiFlowCod_of_mem_ExtHalfCod m₁.2⟩ := Subtype.ext (congrArg (fun x : A.LoFlowCod => x.1) h1)
    rw [h2, A.hiFlow.apply_symm_apply])
  continuous_toFun :=
    (continuous_subtype_val.comp (A.hiFlow.continuous.comp
      ((continuous_subtype_val.comp (A.loFlow.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp (A.loFlow.symm.continuous.comp
      ((continuous_subtype_val.comp (A.hiFlow.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _))).subtype_mk _

lemma extHalfIso_equator (A : AlignedCap23Data W M₀ M_mid M₁ ι κ)
    (i : ι) (q : P5) (hAtt : q ∈ B4Att) (hTop : q ∈ B4Top)
    (hm : A.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩ ∈ A.ExtHalfDom) :
    (A.extHalfIso ⟨A.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩, hm⟩).1 = A.innerTop i ⟨q, hTop⟩ := by
  have hq5 := mem_Q5_iff.mp hAtt.1
  by_cases hz : q.2.2 ≤ 1 / 3
  · have h2 : q ∈ ModelH2 := ⟨hq5.1, hq5.2.1, hq5.2.2.1, hz⟩
    have hA2 : q ∈ ModelA2 := ⟨h2, hAtt.2.resolve_right (by linarith)⟩
    have hB2 : q ∈ ModelBelt2 := ⟨h2, by rcases hTop.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
    rw [A.innerTop_on_H2 i ⟨q, hTop⟩ h2]
    apply congrArg (fun x : A.HiFlowDom => (A.hiFlow x).1)
    apply Subtype.ext
    change (A.loFlow ⟨A.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩, A.mem_LoFlowDom_of_mem_ExtHalfDom hm⟩).1 =
      A.lo.belt2 i ⟨q, hB2⟩
    have hsub : (⟨A.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩, A.mem_LoFlowDom_of_mem_ExtHalfDom hm⟩ : A.LoFlowDom) =
        ⟨(A.lo.attach2 i ⟨q, hA2⟩).1, (A.outerAtt_on_ModelA2 i ⟨q, hA2⟩ hAtt) ▸ A.mem_LoFlowDom_of_mem_ExtHalfDom hm⟩ :=
      Subtype.ext (A.outerAtt_on_ModelA2 i ⟨q, hA2⟩ hAtt)
    rw [hsub, A.loFlow_corner i ⟨q, hA2⟩ hB2]
  · have h3 : q ∈ ModelH3 := ⟨hq5.1, hq5.2.1, le_of_not_ge hz, hq5.2.2.2⟩
    have hA3 : q ∈ ModelA3 := ⟨h3, hAtt.2⟩
    have hAtt3 : q ∈ ModelAttach3 := ⟨h3, by rcases hA3.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
    have hB3 : q ∈ ModelBelt3 := ⟨h3, hTop.2.resolve_right (by linarith)⟩
    rw [A.innerTop_on_H3 i ⟨q, hTop⟩ h3]
    change (A.hiFlow ⟨(A.loFlow ⟨A.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩, _⟩).1, _⟩).1 = _
    have hlo : (A.loFlow ⟨A.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩, A.mem_LoFlowDom_of_mem_ExtHalfDom hm⟩).1 =
        (A.hi.attach3 (A.perm i) ⟨q, hAtt3⟩).1 := by
      have hsub : (⟨A.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩, A.mem_LoFlowDom_of_mem_ExtHalfDom hm⟩ : A.LoFlowDom) =
          A.loFlow.symm ⟨(A.hi.attach3 (A.perm i) ⟨q, hAtt3⟩).1, A.attach3_ModelA3_mem_LoFlowCod i ⟨q, hA3⟩⟩ :=
        Subtype.ext (A.outerAtt_on_ModelA3 i ⟨q, hA3⟩ hAtt)
      rw [hsub, A.loFlow.apply_symm_apply]
    have hsub2 : (⟨(A.loFlow ⟨A.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩, A.mem_LoFlowDom_of_mem_ExtHalfDom hm⟩).1,
        A.loFlow_mem_HiFlowDom_of_mem_ExtHalfDom hm⟩ : A.HiFlowDom) =
        ⟨(A.hi.attach3 (A.perm i) ⟨q, hAtt3⟩).1, hlo ▸ A.loFlow_mem_HiFlowDom_of_mem_ExtHalfDom hm⟩ :=
      Subtype.ext hlo
    rw [hsub2, A.hiFlow_corner (A.perm i) ⟨q, hAtt3⟩ hB3]

/-- **Automatic `GeometricCancelling23PairData` Assembly from `AlignedCap23Data`**:
Discharges `isOpen_outerAttInt`, `isOpen_B1_int` (both via 4D Invariance of Domain!), and ALL 14
compatibility & seam-exclusivity fields! -/
def toGeometricCancelling23PairData (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) :
    GeometricCancelling23PairData W M₀ M_mid M₁ ι κ where
  W_lo := A.W_lo
  W_hi := A.W_hi
  isClosed_W_lo := A.isClosed_W_lo
  isClosed_W_hi := A.isClosed_W_hi
  cover_W := A.cover_W
  lo := A.lo
  hi := A.hi
  mid_agree := A.mid_agree
  perm := A.perm
  outerAtt := A.outerAtt
  continuous_outerAtt := A.continuous_outerAtt
  injective_outerAtt := fun i _ _ hE => (A.outerAtt_eq_iff i i _ _ hE).2
  disjoint_outerAtt := fun _ _ hne => Set.disjoint_left.mpr fun _ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ =>
    hne (A.outerAtt_eq_iff _ _ q₁ q₂ (h₁.trans h₂.symm)).1
  locallyFinite_outerAtt := A.locallyFinite_outerAtt
  isOpen_outerAttInt := fun i => by
    have hEq : A.outerAtt i '' {q : OuterB4Att | q.1 ∈ OuterB4AttInt} =
        (A.outerAtt i ∘ gOuterAttHomeo.symm) '' {w : Q4 | w.1 ∈ Q4Int} := by
      ext m; constructor
      · rintro ⟨q, hInt, rfl⟩
        exact ⟨gOuterAttHomeo q, (gOuterAttHomeo_mem_Q4Int_iff q).mpr hInt,
          by change A.outerAtt i (gOuterAttHomeo.symm (gOuterAttHomeo q)) = _; rw [gOuterAttHomeo.symm_apply_apply]⟩
      · rintro ⟨w, hInt, rfl⟩
        exact ⟨gOuterAttHomeo.symm w, (gOuterAttHomeo_mem_Q4Int_iff _).mp (by rwa [gOuterAttHomeo.apply_symm_apply]), rfl⟩
    rw [hEq]
    exact isOpen_image_Q4Int_of_continuous_injective_4d (A.outerAtt i ∘ gOuterAttHomeo.symm)
      ((A.continuous_outerAtt i).comp gOuterAttHomeo.symm.continuous)
      (fun _ _ hE => gOuterAttHomeo.symm.injective (A.outerAtt_eq_iff i i _ _ hE).2)
  innerTop := A.innerTop
  continuous_innerTop := A.continuous_innerTop
  injective_innerTop := fun i _ _ hE => (A.innerTop_eq_iff i i _ _ hE).2
  disjoint_innerTop := fun _ _ hne => Set.disjoint_left.mpr fun _ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ =>
    hne (A.innerTop_eq_iff _ _ q₁ q₂ (h₁.trans h₂.symm)).1
  locallyFinite_innerTop := A.locallyFinite_innerTop
  extHalfIso := A.extHalfIso
  isOpen_B1_int := fun i => by
    classical
    -- Build the glued top 4-ball `B1 i = B1_in i ∪ C1 i ≃ₜ Q4` and apply 4D Invariance of Domain!
    have hmem_ext : ∀ w : Q4OuterAnnulus, A.outerAtt i (gOuterAttHomeo.symm w.1) ∈ A.ExtHalfDom := fun w hmem => by
      rcases mem_iUnion.mp hmem with ⟨k, q, hq, hEq⟩
      obtain ⟨hki, hqeq⟩ := A.outerAtt_eq_iff k i q (gOuterAttHomeo.symm w.1) hEq
      have hlt := (gOuterAttHomeo_lt_half_iff q).mpr hq
      rw [hqeq, gOuterAttHomeo.apply_symm_apply] at hlt
      linarith [show (1 / 2 : ℝ) ≤ supNorm4 w.1.1 from w.2]
    let B1_in : Set M₁ := Set.range (A.innerTop i)
    let fCol : Q4OuterAnnulus → M₁ := fun w => (A.extHalfIso ⟨A.outerAtt i (gOuterAttHomeo.symm w.1), hmem_ext w⟩).1
    let C1 : Set M₁ := Set.range fCol
    have hQ4_comp : CompactSpace Q4 := isCompact_iff_compactSpace.mp isCompact_Q4
    have _ : CompactSpace B4Top := gTopHomeo.symm.compactSpace
    have _ : CompactSpace Q4OuterAnnulus :=
      isCompact_iff_compactSpace.mp (isClosed_le continuous_const (continuous_supNorm4.comp continuous_subtype_val)).isCompact
    have hfCol_cont : Continuous fCol :=
      continuous_subtype_val.comp (A.extHalfIso.continuous.comp
        (((A.continuous_outerAtt i).comp (gOuterAttHomeo.symm.continuous.comp continuous_subtype_val)).subtype_mk _))
    have hfCol_inj : Function.Injective fCol := fun w₁ w₂ hE => by
      have h1 := congrArg Subtype.val (A.extHalfIso.injective (Subtype.ext hE))
      exact Subtype.ext (gOuterAttHomeo.symm.injective (A.outerAtt_eq_iff i i _ _ h1).2)
    let eTop : B4Top ≃ₜ B1_in := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofInjective (A.innerTop i) (fun _ _ hE => (A.innerTop_eq_iff i i _ _ hE).2))
      (continuous_induced_rng.mpr (A.continuous_innerTop i))
    let eCol : Q4OuterAnnulus ≃ₜ C1 := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofInjective fCol hfCol_inj) (continuous_induced_rng.mpr hfCol_cont)
    have hInter : ∀ (m : M₁) (hIn : m ∈ B1_in) (hOut : m ∈ C1),
        ∃ hAtt : (eTop.symm ⟨m, hIn⟩).1 ∈ B4Att,
          (eCol.symm ⟨m, hOut⟩).1 = scaleHalfQ4 (gAttHomeo ⟨(eTop.symm ⟨m, hIn⟩).1, hAtt⟩) := by
      intro m hIn hOut
      set q : B4Top := eTop.symm ⟨m, hIn⟩
      set w : Q4OuterAnnulus := eCol.symm ⟨m, hOut⟩
      have hmq : A.innerTop i q = m := congrArg Subtype.val (eTop.apply_symm_apply ⟨m, hIn⟩)
      have hmw : (A.extHalfIso ⟨A.outerAtt i (gOuterAttHomeo.symm w.1), hmem_ext w⟩).1 = m :=
        congrArg Subtype.val (eCol.apply_symm_apply ⟨m, hOut⟩)
      have hAtt : q.1 ∈ B4Att := by
        by_contra hNotAtt
        exact (A.extHalfIso ⟨_, hmem_ext w⟩).2 (hmw.symm ▸ mem_iUnion.mpr ⟨i, q, hNotAtt, hmq⟩)
      refine ⟨hAtt, ?_⟩
      have hm_q : A.outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩ ∈ A.ExtHalfDom := fun hmem => by
        rcases mem_iUnion.mp hmem with ⟨k, r, hr, hE⟩
        obtain ⟨hki, hrq⟩ := A.outerAtt_eq_iff k i r _ hE
        exact hr.2 (congrArg Subtype.val hrq ▸ q.2)
      have heq_ext : A.extHalfIso ⟨A.outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩, hm_q⟩ =
          A.extHalfIso ⟨A.outerAtt i (gOuterAttHomeo.symm w.1), hmem_ext w⟩ :=
        Subtype.ext (by rw [A.extHalfIso_equator i q.1 hAtt q.2 hm_q, hmq, hmw])
      have hq_w := (A.outerAtt_eq_iff i i _ _ (congrArg Subtype.val (A.extHalfIso.injective heq_ext))).2
      have hw_eq := congrArg gOuterAttHomeo hq_w
      rw [gOuterAttHomeo.apply_symm_apply, gOuterAttHomeo_on_B4Att hAtt] at hw_eq
      exact hw_eq.symm
    have hSeam : ∀ (q : P5) (hAtt : q ∈ B4Att) (hTop : q ∈ B4Top),
        (eTop ⟨q, hTop⟩).1 =
          (eCol ⟨scaleHalfQ4 (gAttHomeo ⟨q, hAtt⟩), by
            have hgb : supNorm4 (gAttHomeo ⟨q, hAtt⟩).1 = 1 := gAttFun_mem_Q4Bdry_of_inter hAtt hTop
            change 1 / 2 ≤ supNorm4 ((1 / 2 : ℝ) • (gAttHomeo ⟨q, hAtt⟩).1)
            rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2), hgb]; norm_num⟩).1 := by
      intro q hAtt hTop
      have hgb : supNorm4 (gAttHomeo ⟨q, hAtt⟩).1 = 1 := gAttFun_mem_Q4Bdry_of_inter hAtt hTop
      let w : Q4OuterAnnulus := ⟨scaleHalfQ4 (gAttHomeo ⟨q, hAtt⟩), by
        change 1 / 2 ≤ supNorm4 ((1 / 2 : ℝ) • (gAttHomeo ⟨q, hAtt⟩).1)
        rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2), hgb]; norm_num⟩
      have hq_eq : gOuterAttHomeo.symm w.1 = ⟨q, B4Att_subset_OuterB4Att hAtt⟩ := by
        apply gOuterAttHomeo.injective; rw [gOuterAttHomeo.apply_symm_apply, gOuterAttHomeo_on_B4Att hAtt]
      change A.innerTop i ⟨q, hTop⟩ = (A.extHalfIso ⟨A.outerAtt i (gOuterAttHomeo.symm w.1), hmem_ext w⟩).1
      have hsub : (⟨A.outerAtt i (gOuterAttHomeo.symm w.1), hmem_ext w⟩ : A.ExtHalfDom) =
          ⟨A.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩, hq_eq ▸ hmem_ext w⟩ :=
        Subtype.ext (congrArg (A.outerAtt i) hq_eq)
      rw [hsub, A.extHalfIso_equator i q hAtt hTop]
    let eB1 : (B1_in ∪ C1 : Set M₁) ≃ₜ Q4 :=
      glueInnerB4TopWithOuterCollar B1_in C1 (isCompact_range (A.continuous_innerTop i)).isClosed
        (isCompact_range hfCol_cont).isClosed eTop eCol hInter hSeam
    let fB1 : Q4 → M₁ := fun w => (eB1.symm w).1
    have hfB1_open : IsOpen (fB1 '' {w : Q4 | w.1 ∈ Q4Int}) :=
      isOpen_image_Q4Int_of_continuous_injective_4d fB1
        (continuous_subtype_val.comp eB1.symm.continuous)
        (fun _ _ hE => eB1.symm.injective (Subtype.ext hE))
    -- Show `fB1 '' Q4Int` equals the exact target union!
    have hTarget_eq :
        A.innerTop i '' {q : B4Top | q.1 ∉ B4Att} ∪
          (Subtype.val : A.ExtHalfCod → M₁) ''
            (A.extHalfIso '' {m : A.ExtHalfDom | ∃ q : OuterB4Att, q.1 ∈ OuterB4AttInt ∧ A.outerAtt i q = m.1}) =
        fB1 '' {w : Q4 | w.1 ∈ Q4Int} := by
      ext m₁; constructor
      · rintro (⟨q, hNotAtt, rfl⟩ | ⟨y, ⟨m₀, ⟨q, hInt, hqm⟩, rfl⟩, rfl⟩)
        · have hmB1 : A.innerTop i q ∈ B1_in ∪ C1 := Or.inl ⟨q, rfl⟩
          refine ⟨eB1 ⟨A.innerTop i q, hmB1⟩, ?_, by
            change (eB1.symm (eB1 ⟨A.innerTop i q, hmB1⟩)).1 = _; rw [eB1.symm_apply_apply]⟩
          have hval : eB1 ⟨A.innerTop i q, hmB1⟩ = scaleHalfQ4 (gTopAligned q) := by
            change (if h : A.innerTop i q ∈ B1_in then scaleHalfQ4 (gTopAligned (eTop.symm ⟨A.innerTop i q, h⟩)) else _) = _
            rw [dite_eq_left ⟨q, rfl⟩]
            have hsym : eTop.symm ⟨A.innerTop i q, ⟨q, rfl⟩⟩ = q := eTop.symm_apply_apply q
            rw [hsym]
          rw [hval]
          change supNorm4 ((1 / 2 : ℝ) • (gTopAligned q).1) < 1
          rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith [show supNorm4 (gTopAligned q).1 ≤ 1 from (gTopAligned q).2]
        · have hge : 1 / 2 ≤ supNorm4 (gOuterAttHomeo q).1 := by
            by_contra hlt; push Not at hlt
            have hlt' := (gOuterAttHomeo_lt_half_iff q).mp hlt
            exact m₀.2 (mem_iUnion.mpr ⟨i, q, hlt', hqm⟩)
          let w : Q4OuterAnnulus := ⟨gOuterAttHomeo q, hge⟩
          have hfCol_eq : fCol w = (A.extHalfIso m₀).1 := by
            apply congrArg (fun x : A.ExtHalfDom => (A.extHalfIso x).1)
            apply Subtype.ext
            change A.outerAtt i (gOuterAttHomeo.symm (gOuterAttHomeo q)) = m₀.1
            rw [gOuterAttHomeo.symm_apply_apply, hqm]
          have hmB1 : (A.extHalfIso m₀).1 ∈ B1_in ∪ C1 := Or.inr ⟨w, hfCol_eq⟩
          refine ⟨eB1 ⟨(A.extHalfIso m₀).1, hmB1⟩, ?_, by
            change (eB1.symm (eB1 ⟨(A.extHalfIso m₀).1, hmB1⟩)).1 = _; rw [eB1.symm_apply_apply]⟩
          have heB1_eq : eB1 ⟨(A.extHalfIso m₀).1, hmB1⟩ = w.1 := by
            by_cases hIn : (A.extHalfIso m₀).1 ∈ B1_in
            · change (if h : (A.extHalfIso m₀).1 ∈ B1_in then _ else _) = w.1
              rw [dite_eq_left hIn]
              obtain ⟨hAtt, hEq⟩ := hInter _ hIn ⟨w, hfCol_eq⟩
              have hback : (eCol.symm ⟨(A.extHalfIso m₀).1, ⟨w, hfCol_eq⟩⟩).1 = w.1 := by
                have hsub : (⟨(A.extHalfIso m₀).1, ⟨w, hfCol_eq⟩⟩ : C1) = eCol w := Subtype.ext hfCol_eq.symm
                rw [hsub, eCol.symm_apply_apply]
              rw [hback] at hEq
              have hTopEq := gTopAligned_eq_gAtt_on_inter hAtt (eTop.symm ⟨(A.extHalfIso m₀).1, hIn⟩).2
              apply Subtype.ext
              change (1 / 2 : ℝ) • (gTopAligned (eTop.symm ⟨(A.extHalfIso m₀).1, hIn⟩)).1 = w.1.1
              rw [hTopEq]
              exact (congrArg Subtype.val hEq).symm
            · change (if h : (A.extHalfIso m₀).1 ∈ B1_in then _ else _) = w.1
              rw [dite_eq_right hIn]
              have hsub : (⟨(A.extHalfIso m₀).1, ⟨w, hfCol_eq⟩⟩ : C1) = eCol w := Subtype.ext hfCol_eq.symm
              rw [hsub, eCol.symm_apply_apply]
          rw [heB1_eq]
          exact (gOuterAttHomeo_mem_Q4Int_iff q).mpr hInt
      · rintro ⟨w, hInt, rfl⟩
        by_cases hlt : supNorm4 w.1 < 1 / 2
        · left
          have hmem : (eB1.symm w).1 ∈ B1_in := by
            rcases (eB1.symm w).2 with hIn | hOut
            · exact hIn
            · exfalso
              have hfw : eB1 (eB1.symm w) = w := eB1.apply_symm_apply w
              have hge : 1 / 2 ≤ supNorm4 w.1 := by
                by_cases hIn' : (eB1.symm w).1 ∈ B1_in
                · obtain ⟨hAtt, hEq⟩ := hInter _ hIn' hOut
                  have hval : eB1 (eB1.symm w) = scaleHalfQ4 (gTopAligned (eTop.symm ⟨_, hIn'⟩)) := by
                    change (if h : _ ∈ B1_in then _ else _) = _; rw [dite_eq_left hIn']
                  rw [hfw] at hval; rw [hval]
                  have hTopEq := gTopAligned_eq_gAtt_on_inter hAtt (eTop.symm ⟨(eB1.symm w).1, hIn'⟩).2
                  have hgb : supNorm4 (gAttHomeo ⟨(eTop.symm ⟨(eB1.symm w).1, hIn'⟩).1, hAtt⟩).1 = 1 :=
                    gAttFun_mem_Q4Bdry_of_inter hAtt (eTop.symm ⟨(eB1.symm w).1, hIn'⟩).2
                  change 1 / 2 ≤ supNorm4 ((1 / 2 : ℝ) • (gTopAligned (eTop.symm ⟨(eB1.symm w).1, hIn'⟩)).1)
                  rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2), hTopEq, hgb]; norm_num
                · have hval : eB1 (eB1.symm w) = (eCol.symm ⟨_, hOut⟩).1 := by
                    change (if h : _ ∈ B1_in then _ else _) = _; rw [dite_eq_right hIn']
                  rw [hfw] at hval; rw [hval]; exact (eCol.symm ⟨_, hOut⟩).2
              linarith
          set q := eTop.symm ⟨(eB1.symm w).1, hmem⟩
          have hNotAtt : q.1 ∉ B4Att := fun hAtt => by
            have hval : w = scaleHalfQ4 (gTopAligned q) := by
              have h1 := (eB1.apply_symm_apply w).symm
              change w = (if h : (eB1.symm w).1 ∈ B1_in then _ else _) at h1
              rw [dite_eq_left hmem] at h1; exact h1
            rw [hval] at hlt
            have hTopEq := gTopAligned_eq_gAtt_on_inter hAtt q.2
            have hgb : supNorm4 (gAttHomeo ⟨q.1, hAtt⟩).1 = 1 := gAttFun_mem_Q4Bdry_of_inter hAtt q.2
            change supNorm4 ((1 / 2 : ℝ) • (gTopAligned q).1) < 1 / 2 at hlt
            rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2), hTopEq, hgb] at hlt
            norm_num at hlt
          exact ⟨q, hNotAtt, congrArg Subtype.val (eTop.apply_symm_apply ⟨(eB1.symm w).1, hmem⟩)⟩
        · right
          have hge : 1 / 2 ≤ supNorm4 w.1 := le_of_not_gt hlt
          let wa : Q4OuterAnnulus := ⟨w, hge⟩
          have hfB1_eq : fB1 w = fCol wa := by
            have hfw : eB1 ⟨fCol wa, Or.inr ⟨wa, rfl⟩⟩ = w := by
              by_cases hIn : fCol wa ∈ B1_in
              · change (if h : fCol wa ∈ B1_in then _ else _) = w; rw [dite_eq_left hIn]
                obtain ⟨hAtt, hEq⟩ := hInter _ hIn ⟨wa, rfl⟩
                have hback : (eCol.symm ⟨fCol wa, ⟨wa, rfl⟩⟩).1 = w := by
                  have hsub : (⟨fCol wa, ⟨wa, rfl⟩⟩ : C1) = eCol wa := rfl
                  rw [hsub, eCol.symm_apply_apply]
                rw [hback] at hEq
                have hTopEq := gTopAligned_eq_gAtt_on_inter hAtt (eTop.symm ⟨fCol wa, hIn⟩).2
                apply Subtype.ext
                change (1 / 2 : ℝ) • (gTopAligned (eTop.symm ⟨fCol wa, hIn⟩)).1 = w.1
                rw [hTopEq]
                exact (congrArg Subtype.val hEq).symm
              · change (if h : fCol wa ∈ B1_in then _ else _) = w; rw [dite_eq_right hIn]
                have hsub : (⟨fCol wa, ⟨wa, rfl⟩⟩ : C1) = eCol wa := rfl
                rw [hsub, eCol.symm_apply_apply]
            have hsym := congrArg eB1.symm hfw
            rw [eB1.symm_apply_apply] at hsym
            exact (congrArg Subtype.val hsym).symm
          rw [hfB1_eq]
          refine ⟨A.extHalfIso ⟨A.outerAtt i (gOuterAttHomeo.symm w), hmem_ext wa⟩,
            ⟨⟨A.outerAtt i (gOuterAttHomeo.symm w), hmem_ext wa⟩,
              ⟨gOuterAttHomeo.symm w, (gOuterAttHomeo_mem_Q4Int_iff _).mp (by rwa [gOuterAttHomeo.apply_symm_apply]), rfl⟩,
              rfl⟩, rfl⟩
    rw [hTarget_eq]; exact hfB1_open
  extHalfIso_equator := A.extHalfIso_equator
  attach2_eq_outerAtt := fun i q hAtt => (A.outerAtt_on_ModelA2 i q hAtt).symm
  attach3_south_on_belt2 := fun i q h2 h3 => by
    have hz : q.2.2 = 1 / 3 := le_antisymm h2.2.2.2 h3.2.2.1
    have hB2 : q ∈ ModelBelt2 := ⟨h2, Or.inr (Or.inr hz)⟩
    have hA3 : q ∈ ModelAttach3 := ⟨h3, Or.inr (Or.inl hz)⟩
    rw [← congrArg Subtype.val (A.lo.topEmb_belt2 i ⟨q, hB2⟩),
      A.belt2_eq_attach3_on_inter i q h2 h3, A.mid_agree,
      congrArg Subtype.val (A.hi.botEmb_attach3 (A.perm i) ⟨q, hA3⟩)]
  attach3_north_on_lower := fun i q h3 hAtt => by
    have hA3 : q ∈ ModelA3 := ⟨h3, hAtt.2⟩
    have hAtt3 : q ∈ ModelAttach3 := ⟨h3, by rcases hA3.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
    rw [A.outerAtt_on_ModelA3 i ⟨q, hA3⟩ hAtt, ← congrArg Subtype.val (A.hi.botEmb_attach3 (A.perm i) ⟨q, hAtt3⟩),
      ← A.mid_agree]
    have hfl := A.loFlow_collar (A.loFlow.symm ⟨(A.hi.attach3 (A.perm i) ⟨q, hAtt3⟩).1,
      A.attach3_ModelA3_mem_LoFlowCod i ⟨q, hA3⟩⟩)
    rw [A.loFlow.apply_symm_apply] at hfl
    exact hfl
  belt2_south_on_upper := fun i q h2 hTop => by
    have hB2 : q ∈ ModelBelt2 := ⟨h2, by rcases hTop.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
    rw [A.innerTop_on_H2 i ⟨q, hTop⟩ h2, ← congrArg Subtype.val (A.lo.topEmb_belt2 i ⟨q, hB2⟩), A.mid_agree,
      ← congrArg Subtype.val (A.hiFlow_collar ⟨A.lo.belt2 i ⟨q, hB2⟩, A.belt2_B4Top_mem_HiFlowDom i q h2 hTop⟩)]
  belt3_on_upper := fun i q h3 hTop => by
    have hB3 : q ∈ ModelBelt3 := ⟨h3, hTop.2.resolve_right (by linarith [h3.2.2.1])⟩
    rw [A.innerTop_on_H3 i ⟨q, hTop⟩ h3, ← congrArg Subtype.val (A.hiBelt3_collar (A.perm i) ⟨q, hB3⟩)]
  collar_glue_extHalf := fun m => by
    change (A.hi.collarHiHomeo.symm ((A.hiFlow ⟨(A.loFlow ⟨m.1, A.mem_LoFlowDom_of_mem_ExtHalfDom m.2⟩).1,
      A.loFlow_mem_HiFlowDom_of_mem_ExtHalfDom m.2⟩).1, 0)).1.1 = _
    rw [congrArg Subtype.val (A.hiFlow_collar _), ← A.mid_agree,
      A.loFlow_collar ⟨m.1, A.mem_LoFlowDom_of_mem_ExtHalfDom m.2⟩]
  inter_lower_H2 := fun i m t q hEq => by
    obtain ⟨hA2, ht, hm⟩ := A.lo_inter_collar_H2 i m t q (Subtype.ext hEq)
    have hAtt : q.1 ∈ B4Att := ⟨ModelH2_subset_Q5 q.2, Or.inl hA2.2⟩
    exact ⟨hAtt, ht, hm.trans (A.outerAtt_on_ModelA2 i ⟨q.1, hA2⟩ hAtt).symm⟩
  inter_lower_H3 := fun i m t q hEq => by
    obtain ⟨m_mid, hmid⟩ := A.inter_lo_hi _ (A.lo.collarLoHomeo.symm (m, t)).1.2
      (hEq ▸ ((A.hi.h3Chart (A.perm i)).symm q).1.2)
    have hlo_eq : (A.lo.collarLoHomeo.symm (m, t)).1 = A.lo.topEmb m_mid := Subtype.ext hmid
    have hhi_eq : A.hi.botEmb m_mid = ((A.hi.h3Chart (A.perm i)).symm q).1 :=
      Subtype.ext ((A.mid_agree m_mid).symm.trans (hmid.symm.trans hEq))
    obtain ⟨ht, hm_dom, hm_mid⟩ := A.lo_inter_top_collar m t m_mid hlo_eq
    obtain ⟨hAtt3, hmid_att⟩ := A.hi_inter_bot_H3 (A.perm i) m_mid q hhi_eq
    have hAtt : q.1 ∈ B4Att := by
      refine ⟨ModelH3_subset_Q5 q.2, ?_⟩
      rcases hAtt3.2 with hx1 | hz13 | hz1
      · exact Or.inl hx1
      · by_contra hnot
        have hq2 : q.1 ∈ ModelH2 := ⟨q.2.1, q.2.2.1, by linarith, le_of_eq hz13⟩
        have hB2 : q.1 ∈ ModelBelt2 := ⟨hq2, Or.inr (Or.inr hz13)⟩
        have hNotA2 : q.1 ∉ ModelA2 := fun hA2 => hnot (Or.inl hA2.2)
        have hbelt := A.belt2_eq_attach3_on_inter i q.1 hq2 q.2
        exact (A.loFlow ⟨m, hm_dom⟩).2 (mem_iUnion.mpr ⟨i, ⟨q.1, hB2⟩, hNotA2, hbelt.trans (hmid_att.symm.trans hm_mid)⟩)
      · exact Or.inr hz1
    have hA3 : q.1 ∈ ModelA3 := ⟨q.2, hAtt.2⟩
    refine ⟨hAtt, ht, ?_⟩
    rw [A.outerAtt_on_ModelA3 i ⟨q.1, hA3⟩ hAtt]
    have hsub : (⟨(A.hi.attach3 (A.perm i) ⟨q.1, hAtt3⟩).1, A.attach3_ModelA3_mem_LoFlowCod i ⟨q.1, hA3⟩⟩ : A.LoFlowCod) =
        A.loFlow ⟨m, hm_dom⟩ := Subtype.ext (hmid_att.symm.trans hm_mid)
    rw [hsub, A.loFlow.symm_apply_apply]
  inter_H2_H3 := fun i k q₂ q₃ hEq => by
    obtain ⟨m_mid, hmid⟩ := A.inter_lo_hi _ ((A.lo.h2Chart i).symm q₂).1.2
      (hEq ▸ ((A.hi.h3Chart (A.perm k)).symm q₃).1.2)
    have hlo_eq : A.lo.topEmb m_mid = ((A.lo.h2Chart i).symm q₂).1 := Subtype.ext hmid.symm
    have hhi_eq : A.hi.botEmb m_mid = ((A.hi.h3Chart (A.perm k)).symm q₃).1 :=
      Subtype.ext ((A.mid_agree m_mid).symm.trans (hmid.symm.trans hEq))
    obtain ⟨hB2, hm₂⟩ := A.lo_inter_top_H2 i m_mid q₂ hlo_eq
    obtain ⟨hA3, hm₃⟩ := A.hi_inter_bot_H3 (A.perm k) m_mid q₃ hhi_eq
    exact A.belt2_eq_attach3_iff i k ⟨q₂.1, hB2⟩ ⟨q₃.1, hA3⟩ (hm₂.symm.trans hm₃)
  inter_upper_H2 := fun i m₁ s q hEq => by
    obtain ⟨m_mid, hmid⟩ := A.inter_lo_hi _ (hEq.symm ▸ ((A.lo.h2Chart i).symm q).1.2)
      (A.hi.collarHiHomeo.symm (m₁, s)).1.2
    have hlo_eq : A.lo.topEmb m_mid = ((A.lo.h2Chart i).symm q).1 := Subtype.ext (hmid.symm.trans hEq)
    have hhi_eq : A.hi.botEmb m_mid = (A.hi.collarHiHomeo.symm (m₁, s)).1 :=
      Subtype.ext ((A.mid_agree m_mid).symm.trans hmid.symm)
    obtain ⟨hB2, hm_b⟩ := A.lo_inter_top_H2 i m_mid q hlo_eq
    obtain ⟨hs, hm_dom, hm₁⟩ := A.hi_inter_bot_collar m_mid m₁ s hhi_eq
    have hTop : q.1 ∈ B4Top := by
      refine ⟨ModelH2_subset_Q5 q.2, ?_⟩
      rcases hB2.2 with hy1 | hzm1 | hz13
      · exact Or.inl hy1
      · exact Or.inr hzm1
      · by_contra hnot
        have hq3 : q.1 ∈ ModelH3 := ⟨q.2.1, q.2.2.1, le_of_eq hz13.symm, by linarith⟩
        have hA3 : q.1 ∈ ModelAttach3 := ⟨hq3, Or.inr (Or.inl hz13)⟩
        have hNotB3 : q.1 ∉ ModelBelt3 := fun hB3 => hnot (Or.inl hB3.2)
        have hbelt := A.belt2_eq_attach3_on_inter i q.1 q.2 hq3
        exact hm_dom (mem_iUnion.mpr ⟨A.perm i, ⟨q.1, hA3⟩, hNotB3, hbelt.symm.trans hm_b.symm⟩)
    refine ⟨hTop, hs, ?_⟩
    rw [hm₁, A.innerTop_on_H2 i ⟨q.1, hTop⟩ q.2]
    apply congrArg (fun x : A.HiFlowDom => (A.hiFlow x).1)
    exact Subtype.ext hm_b
  inter_upper_H3 := fun i m₁ s q hEq => by
    obtain ⟨hB3, hs, hm₁⟩ := A.hi_inter_collar_H3 (A.perm i) m₁ s q (Subtype.ext hEq)
    have hTop : q.1 ∈ B4Top := ⟨ModelH3_subset_Q5 q.2, Or.inl hB3.2⟩
    exact ⟨hTop, hs, hm₁.trans (A.innerTop_on_H3 i ⟨q.1, hTop⟩ q.2).symm⟩
  inter_lower_upper := fun m t m₁ s hEq => by
    obtain ⟨m_mid, hmid⟩ := A.inter_lo_hi _ (A.lo.collarLoHomeo.symm (m, t)).1.2
      (hEq ▸ (A.hi.collarHiHomeo.symm (m₁, s)).1.2)
    have hlo_eq : (A.lo.collarLoHomeo.symm (m, t)).1 = A.lo.topEmb m_mid := Subtype.ext hmid
    have hhi_eq : A.hi.botEmb m_mid = (A.hi.collarHiHomeo.symm (m₁, s)).1 :=
      Subtype.ext ((A.mid_agree m_mid).symm.trans (hmid.symm.trans hEq))
    obtain ⟨ht, hm_lo, hmid_lo⟩ := A.lo_inter_top_collar m t m_mid hlo_eq
    obtain ⟨hs, hm_hi, hm₁_hi⟩ := A.hi_inter_bot_collar m_mid m₁ s hhi_eq
    have hm_ext : m ∈ A.ExtHalfDom := fun hmem => by
      rcases mem_iUnion.mp hmem with ⟨i, q, ⟨hAtt, hNotTop⟩, hqm⟩
      have hq5 := mem_Q5_iff.mp hAtt.1
      by_cases hz : q.1.2.2 ≤ 1 / 3
      · have hA2 : q.1 ∈ ModelA2 := ⟨⟨hq5.1, hq5.2.1, hq5.2.2.1, hz⟩, hAtt.2.resolve_right (by linarith)⟩
        have hEqQ : A.outerAtt i q = (A.lo.attach2 i ⟨q.1, hA2⟩).1 := A.outerAtt_on_ModelA2 i ⟨q.1, hA2⟩ hAtt
        rw [hEqQ] at hqm
        have hB2 : q.1 ∈ ModelBelt2 := by
          by_contra hnot; exact hm_lo (mem_iUnion.mpr ⟨i, ⟨q.1, hA2⟩, hnot, hqm⟩)
        rcases hB2.2 with hy1 | hzm1 | hz13
        · exact hNotTop ⟨hAtt.1, Or.inl hy1⟩
        · exact hNotTop ⟨hAtt.1, Or.inr hzm1⟩
        · have hq3 : q.1 ∈ ModelH3 := ⟨hq5.1, hq5.2.1, le_of_eq hz13.symm, by linarith⟩
          have hA3 : q.1 ∈ ModelAttach3 := ⟨hq3, Or.inr (Or.inl hz13)⟩
          have hNotB3 : q.1 ∉ ModelBelt3 := fun hB3 => hNotTop ⟨hAtt.1, Or.inl hB3.2⟩
          have hsub : (⟨m, hm_lo⟩ : A.LoFlowDom) = ⟨(A.lo.attach2 i ⟨q.1, hA2⟩).1, hqm ▸ hm_lo⟩ := Subtype.ext hqm.symm
          have hfl : m_mid = A.lo.belt2 i ⟨q.1, hB2⟩ := by
            rw [hmid_lo, hsub, A.loFlow_corner i ⟨q.1, hA2⟩ hB2]
          exact hm_hi (mem_iUnion.mpr ⟨A.perm i, ⟨q.1, hA3⟩, hNotB3,
            (A.belt2_eq_attach3_on_inter i q.1 hA2.1 hq3).symm.trans hfl.symm⟩)
      · have hA3 : q.1 ∈ ModelA3 := ⟨⟨hq5.1, hq5.2.1, le_of_not_ge hz, hq5.2.2.2⟩, hAtt.2⟩
        have hAtt3 : q.1 ∈ ModelAttach3 := ⟨hA3.1, by rcases hA3.2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
        have hNotB3 : q.1 ∉ ModelBelt3 := fun hB3 => hNotTop ⟨hAtt.1, Or.inl hB3.2⟩
        have hEqQ := A.outerAtt_on_ModelA3 i ⟨q.1, hA3⟩ hAtt
        change A.outerAtt i q = _ at hEqQ
        rw [hEqQ] at hqm
        have hsub : (⟨m, hm_lo⟩ : A.LoFlowDom) = A.loFlow.symm ⟨(A.hi.attach3 (A.perm i) ⟨q.1, hAtt3⟩).1,
            A.attach3_ModelA3_mem_LoFlowCod i ⟨q.1, hA3⟩⟩ := Subtype.ext hqm.symm
        have hfl : m_mid = (A.hi.attach3 (A.perm i) ⟨q.1, hAtt3⟩).1 := by
          rw [hmid_lo, hsub, A.loFlow.apply_symm_apply]
        exact hm_hi (mem_iUnion.mpr ⟨A.perm i, ⟨q.1, hAtt3⟩, hNotB3, hfl.symm⟩)
    refine ⟨ht, hs, hm_ext, ?_⟩
    rw [hm₁_hi]
    apply congrArg (fun x : A.HiFlowDom => (A.hiFlow x).1)
    exact Subtype.ext hmid_lo

/-- **Part 4A Headline Theorem (`product_of_alignedCap23Data_5d`)**:
Purely topological 5D 2/3-handle cancellation to a product homeomorphism `W ≃ₜ M₀ × unitInterval`
fixing `M₀ × {0}` directly from `AlignedCap23Data` (**ZERO smooth structure on `W`**!). -/
theorem product_of_alignedCap23Data_5d (A : AlignedCap23Data W M₀ M_mid M₁ ι κ) :
    ∃ e : W ≃ₜ M₀ × unitInterval,
      ∀ m : M₀, e (A.lo.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1.1 = (m, 0) :=
  product_of_geometricCancelling23PairData_5d A.toGeometricCancelling23PairData

end AlignedCap23Data

end Part4AAlignedCapToProduct

/-! ## Part 4B — `Regular23HandleCobordism5D` & Headline Open-Fixing Topological Product Theorem -/

section Part4BRegular23ToProduct

variable {W M₀ M_mid M₁ ι κ : Type*}

/-- Sign-flip homeomorphism on `unitSphere 3` induced by `diagSign2 s` on the first two coordinates. -/
def diagSign3Sphere (s : Bool) : unitSphere 3 ≃ₜ unitSphere 3 where
  toFun θ := ⟨mkEuc3 (diagSign2 s (horiz3 θ.1)) (θ.1 2), by
    change mkEuc3 (diagSign2 s (horiz3 θ.1)) (θ.1 2) ∈ Metric.sphere (0 : Euc 3) 1
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖mkEuc3 (diagSign2 s (horiz3 θ.1)) (θ.1 2)‖ ^ 2 = 1 := by
      rw [norm_sq_mkEuc3, norm_diagSign2, ← norm_sq_euc3_split, mem_sphere_zero_iff_norm.mp θ.2, one_pow]
    nlinarith [norm_nonneg (mkEuc3 (diagSign2 s (horiz3 θ.1)) (θ.1 2))]⟩
  invFun θ := ⟨mkEuc3 (diagSign2 s (horiz3 θ.1)) (θ.1 2), by
    change mkEuc3 (diagSign2 s (horiz3 θ.1)) (θ.1 2) ∈ Metric.sphere (0 : Euc 3) 1
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖mkEuc3 (diagSign2 s (horiz3 θ.1)) (θ.1 2)‖ ^ 2 = 1 := by
      rw [norm_sq_mkEuc3, norm_diagSign2, ← norm_sq_euc3_split, mem_sphere_zero_iff_norm.mp θ.2, one_pow]
    nlinarith [norm_nonneg (mkEuc3 (diagSign2 s (horiz3 θ.1)) (θ.1 2))]⟩
  left_inv θ := Subtype.ext (by dsimp only; rw [horiz3_mkEuc3, diagSign2_self, mkEuc3_apply_2, mkEuc3_horiz3])
  right_inv θ := Subtype.ext (by dsimp only; rw [horiz3_mkEuc3, diagSign2_self, mkEuc3_apply_2, mkEuc3_horiz3])
  continuous_toFun := continuous_induced_rng.mpr
    (continuous_mkEuc3.comp
      (((diagSign2 s).continuous.comp (continuous_horiz3.comp continuous_subtype_val)).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val)))
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_mkEuc3.comp
      (((diagSign2 s).continuous.comp (continuous_horiz3.comp continuous_subtype_val)).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val)))

lemma diagSign3Sphere_gnomonicS (s : Bool) (x : Euc 2) :
    diagSign3Sphere s (gnomonicS x) = gnomonicS (diagSign2 s x) :=
  Subtype.ext (diagSign3Disk_gnomonicS s x)

lemma diagSign3Disk_apply_sphere (s : Bool) (θ : unitSphere 3) :
    (diagSign3Disk s ⟨θ.1, Metric.sphere_subset_closedBall θ.2⟩).1 = (diagSign3Sphere s θ).1 := rfl

lemma householder3Disk_apply_sphere (u v : unitSphere 3) (θ : unitSphere 3) :
    (householder3Disk u v ⟨θ.1, Metric.sphere_subset_closedBall θ.2⟩).1 = (householder3Sphere u v θ).1 := rfl

lemma householder3Sphere_apply_left (u v : unitSphere 3) :
    householder3Sphere u v u = v :=
  Subtype.ext (householder3_apply_left u v)

/-- Explicit height characterization of the southern gnomonic open cap `gnomonicS '' ball 0 r`. -/
lemma mem_gnomonicS_ball_iff {r : ℝ} (hr : 0 < r) (θ : unitSphere 3) :
    θ ∈ gnomonicS '' Metric.ball (0 : Euc 2) r ↔ θ.1 2 < -(1 / Real.sqrt (r ^ 2 + 1)) := by
  have hden_pos : 0 < Real.sqrt (r ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [gnomonicS_apply_2]
    have hlt : Real.sqrt (‖x‖ ^ 2 + 1) < Real.sqrt (r ^ 2 + 1) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith [norm_nonneg x])
    have hdiv : 1 / Real.sqrt (r ^ 2 + 1) < 1 / Real.sqrt (‖x‖ ^ 2 + 1) :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) hlt
    linarith
  · intro hlt
    have hneg : θ.1 2 < 0 := lt_trans hlt (neg_lt_zero.mpr (div_pos one_pos hden_pos))
    have hpos : 0 < -(θ.1 2) := neg_pos.mpr hneg
    have h1 : 1 / Real.sqrt (r ^ 2 + 1) < -(θ.1 2) := by linarith
    let x : Euc 2 := (-(1 / θ.1 2)) • horiz3 θ.1
    have hx_sq : ‖x‖ ^ 2 + 1 = 1 / (θ.1 2) ^ 2 := by
      have hsp := norm_sq_euc3_split θ.1
      have hn1 : ‖θ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
      have hcoef_pos : 0 < -(1 / θ.1 2) := neg_pos.mpr (div_neg_of_pos_of_neg one_pos hneg)
      have hhoriz : ‖horiz3 θ.1‖ ^ 2 = 1 - θ.1 2 ^ 2 := by linarith
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoef_pos, mul_pow, neg_sq, div_pow, one_pow, hhoriz]
      field_simp [hneg.ne]; ring
    have hsqrt : Real.sqrt (‖x‖ ^ 2 + 1) = -(1 / θ.1 2) := by
      rw [hx_sq, one_div, Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
      field_simp [hneg.ne]
    refine ⟨x, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have hinv : Real.sqrt (‖x‖ ^ 2 + 1) < Real.sqrt (r ^ 2 + 1) := by
        rw [hsqrt]
        have h2 : 1 / (-(θ.1 2)) < Real.sqrt (r ^ 2 + 1) := by
          rw [div_lt_iff₀ hpos]
          have := (div_lt_iff₀ hden_pos).mp h1
          linarith
        have h3 : -(1 / θ.1 2) = 1 / (-(θ.1 2)) := by field_simp [hneg.ne]
        linarith
      have hsq_lt : ‖x‖ ^ 2 + 1 < r ^ 2 + 1 := by
        have := mul_self_lt_mul_self (Real.sqrt_nonneg _) hinv
        rwa [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)] at this
      nlinarith [norm_nonneg x]
    · apply Subtype.ext
      change (1 / Real.sqrt (‖x‖ ^ 2 + 1)) • mkEuc3 x (-1) = θ.1
      rw [hsqrt]
      have hc : 1 / -(1 / θ.1 2) = -(θ.1 2) := by field_simp [hneg.ne]
      rw [hc]
      ext j; fin_cases j
      · change -(θ.1 2) * (-(1 / θ.1 2) * θ.1 0) = θ.1 0; field_simp [hneg.ne]
      · change -(θ.1 2) * (-(1 / θ.1 2) * θ.1 1) = θ.1 1; field_simp [hneg.ne]
      · change -(θ.1 2) * (-1) = θ.1 2; ring

lemma isOpen_gnomonicS_ball {r : ℝ} (hr : 0 < r) :
    IsOpen (gnomonicS '' Metric.ball (0 : Euc 2) r) := by
  have hEq : gnomonicS '' Metric.ball (0 : Euc 2) r =
      {θ : unitSphere 3 | θ.1 2 < -(1 / Real.sqrt (r ^ 2 + 1))} := by
    ext θ; exact mem_gnomonicS_ball_iff hr θ
  rw [hEq]
  exact isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val) continuous_const

/-- Tube lemma for a compact parameter slice `S × {0}` inside `S × closedBall (0 : Euc 2) 2`. -/
lemma exists_radius_of_compact_slice_mem_open {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    (f : X × Metric.closedBall (0 : Euc 2) 2 → M) (hf : Continuous f)
    {S : Set X} (hS : IsCompact S) {V : Set M} (hV : IsOpen V)
    (hsub : ∀ x ∈ S, f (x, ⟨0, by simp⟩) ∈ V)
    {r_max : ℝ} (hrm : 0 < r_max) (_hrm2 : r_max ≤ 2) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r_max ∧
      ∀ x ∈ S, ∀ (y : Metric.closedBall (0 : Euc 2) 2), ‖y.1‖ ≤ r → f (x, y) ∈ V := by
  let z0 : Metric.closedBall (0 : Euc 2) 2 := ⟨0, by simp⟩
  have hpre : IsOpen (f ⁻¹' V) := hV.preimage hf
  have hinc : S ×ˢ ({z0} : Set (Metric.closedBall (0 : Euc 2) 2)) ⊆ f ⁻¹' V := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change y ∈ ({z0} : Set (Metric.closedBall (0 : Euc 2) 2)) at hy
    rw [mem_singleton_iff.mp hy]
    exact hsub x hx
  obtain ⟨U₁, U₂, _, hU₂, hSU₁, hzU₂, hUprod⟩ :=
    generalized_tube_lemma hS isCompact_singleton hpre hinc
  have hz_nhds : U₂ ∈ 𝓝 z0 := hU₂.mem_nhds (hzU₂ rfl)
  rw [Metric.mem_nhds_iff] at hz_nhds
  obtain ⟨ε, hε_pos, hε_sub⟩ := hz_nhds
  refine ⟨min r_max (ε / 2), lt_min hrm (by positivity), min_le_left _ _, fun x hx y hy => ?_⟩
  have hyU₂ : y ∈ U₂ := hε_sub (by
    rw [Metric.mem_ball, Subtype.dist_eq]
    change dist y.1 0 < ε
    rw [dist_zero_right]
    exact lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos)))
  exact hUprod ⟨hSU₁ hx, hyU₂⟩

/-- Tube lemma for `{0} × unitSphere 3` inside `closedBall (0 : Euc 2) 2 × unitSphere 3`. -/
lemma exists_radius_of_sphere_slice_mem_open {M : Type*} [TopologicalSpace M]
    (f : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 → M) (hf : Continuous f)
    {V : Set M} (hV : IsOpen V)
    (hsub : ∀ θ : unitSphere 3, f (⟨0, by simp⟩, θ) ∈ V)
    {r_max : ℝ} (hrm : 0 < r_max) (hrm2 : r_max ≤ 2) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r_max ∧
      ∀ (x : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3), ‖x.1‖ ≤ r → f (x, θ) ∈ V := by
  have _ : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let f' : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 → M := fun p => f (p.2, p.1)
  obtain ⟨r, hr0, hrm', hr⟩ := exists_radius_of_compact_slice_mem_open f'
    (hf.comp (continuous_snd.prodMk continuous_fst)) isCompact_univ hV (fun θ _ => hsub θ) hrm hrm2
  exact ⟨r, hr0, hrm', fun x θ hx => hr θ (mem_univ _) x hx⟩

/-- **Model-Side Reparametrization of `Lower2HandleCobordism5D`**:
Composes each 2-handle chart `lo.h2Chart i` with a self-homeomorphism `e2 i : ModelH2 ≃ₜ ModelH2`
preserving `ModelA2` and `ModelBelt2` setwise! Preserves `C.lower`, `collarLo`, `H2`, `A`, `topEmb`,
and the exact domain/codomain sets of `loFlow`! -/
def Lower2HandleCobordism5D.reparamH2
    {W_lo M₀ M_mid ι : Type*} [TopologicalSpace W_lo] [TopologicalSpace M₀] [TopologicalSpace M_mid]
    (lo : Lower2HandleCobordism5D W_lo M₀ M_mid ι)
    (e2 : ι → ModelH2 ≃ₜ ModelH2)
    (hA2 : ∀ i (q : ModelH2), (e2 i q).1 ∈ ModelA2 ↔ q.1 ∈ ModelA2)
    (hB2 : ∀ i (q : ModelH2), (e2 i q).1 ∈ ModelBelt2 ↔ q.1 ∈ ModelBelt2) :
    Lower2HandleCobordism5D W_lo M₀ M_mid ι where
  collarLo := lo.collarLo
  isClosed_collarLo := lo.isClosed_collarLo
  collarLoHomeo := lo.collarLoHomeo
  H2 := lo.H2
  isClosed_H2 := lo.isClosed_H2
  disjoint_H2 := lo.disjoint_H2
  locallyFinite_H2 := lo.locallyFinite_H2
  h2Chart := fun i => (lo.h2Chart i).trans (e2 i)
  cover_lo := lo.cover_lo
  A := lo.A
  isClosed_A := lo.isClosed_A
  disjoint_A := lo.disjoint_A
  locallyFinite_A := lo.locallyFinite_A
  attach2 := fun i =>
    ({ toFun := fun q => ⟨((e2 i).symm ⟨q.1, q.2.1⟩).1, by
         have h := (hA2 i ((e2 i).symm ⟨q.1, q.2.1⟩)).mp
         rw [(e2 i).apply_symm_apply] at h; exact h q.2⟩
       invFun := fun q => ⟨(e2 i ⟨q.1, q.2.1⟩).1, (hA2 i ⟨q.1, q.2.1⟩).mpr q.2⟩
       left_inv := fun q => Subtype.ext (by
         change ((e2 i) ((e2 i).symm ⟨q.1, q.2.1⟩)).1 = q.1
         rw [(e2 i).apply_symm_apply])
       right_inv := fun q => Subtype.ext (by
         change ((e2 i).symm ((e2 i) ⟨q.1, q.2.1⟩)).1 = q.1
         rw [(e2 i).symm_apply_apply])
       continuous_toFun := Continuous.subtype_mk
         (continuous_subtype_val.comp ((e2 i).symm.continuous.comp
           (Continuous.subtype_mk continuous_subtype_val (fun q => q.2.1)))) _
       continuous_invFun := Continuous.subtype_mk
         (continuous_subtype_val.comp ((e2 i).continuous.comp
           (Continuous.subtype_mk continuous_subtype_val (fun q => q.2.1)))) _ } :
      ModelA2 ≃ₜ ModelA2).trans (lo.attach2 i)
  h2_attach_eq := fun i q => by
    have hqA : ((e2 i).symm ⟨q.1, q.2.1⟩).1 ∈ ModelA2 := by
      have h := (hA2 i ((e2 i).symm ⟨q.1, q.2.1⟩)).mp; rw [(e2 i).apply_symm_apply] at h; exact h q.2
    exact lo.h2_attach_eq i ⟨((e2 i).symm ⟨q.1, q.2.1⟩).1, hqA⟩
  topEmb := lo.topEmb
  continuous_topEmb := lo.continuous_topEmb
  belt2 := fun i q => lo.belt2 i ⟨((e2 i).symm ⟨q.1, q.2.1⟩).1, by
    have h := (hB2 i ((e2 i).symm ⟨q.1, q.2.1⟩)).mp; rw [(e2 i).apply_symm_apply] at h; exact h q.2⟩
  continuous_belt2 := fun i => (lo.continuous_belt2 i).comp
    (Continuous.subtype_mk
      (continuous_subtype_val.comp ((e2 i).symm.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val (fun q => q.2.1)))) _)
  topEmb_belt2 := fun i q => by
    have hqB : ((e2 i).symm ⟨q.1, q.2.1⟩).1 ∈ ModelBelt2 := by
      have h := (hB2 i ((e2 i).symm ⟨q.1, q.2.1⟩)).mp; rw [(e2 i).apply_symm_apply] at h; exact h q.2
    exact lo.topEmb_belt2 i ⟨((e2 i).symm ⟨q.1, q.2.1⟩).1, hqB⟩

/-- **Model-Side Reparametrization of `Upper3HandleCobordism5D`**:
Composes each 3-handle chart `hi.h3Chart j` with a self-homeomorphism `e3 j : ModelH3 ≃ₜ ModelH3`
preserving `ModelAttach3` setwise! -/
def Upper3HandleCobordism5D.reparamH3
    {W_hi M_mid M₁ κ : Type*} [TopologicalSpace W_hi] [TopologicalSpace M_mid] [TopologicalSpace M₁]
    (hi : Upper3HandleCobordism5D W_hi M_mid M₁ κ)
    (e3 : κ → ModelH3 ≃ₜ ModelH3)
    (hA3 : ∀ j (q : ModelH3), (e3 j q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelAttach3) :
    Upper3HandleCobordism5D W_hi M_mid M₁ κ where
  collarHi := hi.collarHi
  isClosed_collarHi := hi.isClosed_collarHi
  collarHiHomeo := hi.collarHiHomeo
  H3 := hi.H3
  isClosed_H3 := hi.isClosed_H3
  disjoint_H3 := hi.disjoint_H3
  locallyFinite_H3 := hi.locallyFinite_H3
  h3Chart := fun j => (hi.h3Chart j).trans (e3 j)
  cover_hi := hi.cover_hi
  C := hi.C
  isClosed_C := hi.isClosed_C
  disjoint_C := hi.disjoint_C
  locallyFinite_C := hi.locallyFinite_C
  attach3 := fun j =>
    ({ toFun := fun q => ⟨((e3 j).symm ⟨q.1, q.2.1⟩).1, by
         have h := (hA3 j ((e3 j).symm ⟨q.1, q.2.1⟩)).mp
         rw [(e3 j).apply_symm_apply] at h; exact h q.2⟩
       invFun := fun q => ⟨(e3 j ⟨q.1, q.2.1⟩).1, (hA3 j ⟨q.1, q.2.1⟩).mpr q.2⟩
       left_inv := fun q => Subtype.ext (by
         change ((e3 j) ((e3 j).symm ⟨q.1, q.2.1⟩)).1 = q.1
         rw [(e3 j).apply_symm_apply])
       right_inv := fun q => Subtype.ext (by
         change ((e3 j).symm ((e3 j) ⟨q.1, q.2.1⟩)).1 = q.1
         rw [(e3 j).symm_apply_apply])
       continuous_toFun := Continuous.subtype_mk
         (continuous_subtype_val.comp ((e3 j).symm.continuous.comp
           (Continuous.subtype_mk continuous_subtype_val (fun q => q.2.1)))) _
       continuous_invFun := Continuous.subtype_mk
         (continuous_subtype_val.comp ((e3 j).continuous.comp
           (Continuous.subtype_mk continuous_subtype_val (fun q => q.2.1)))) _ } :
      ModelAttach3 ≃ₜ ModelAttach3).trans (hi.attach3 j)
  botEmb := hi.botEmb
  continuous_botEmb := hi.continuous_botEmb
  botEmb_attach3 := fun j q => by
    have hqA : ((e3 j).symm ⟨q.1, q.2.1⟩).1 ∈ ModelAttach3 := by
      have h := (hA3 j ((e3 j).symm ⟨q.1, q.2.1⟩)).mp; rw [(e3 j).apply_symm_apply] at h; exact h q.2
    exact hi.botEmb_attach3 j ⟨((e3 j).symm ⟨q.1, q.2.1⟩).1, hqA⟩

/-- **Regular 5D 2/3-Handle Cobordism (`Regular23HandleCobordism5D`)**:
The exact geometric input available on a 5-manifold cobordism `W` after Steps 1–2 (handle trading,
handle slides, and split regular middle collar `C` + `U_bot`), BEFORE applying the topological
Whitney isotopy `F` from Steps 3–4 (DET):
- Split middle collar `C : CobordismMiddleCollar W M_mid` and upper bottom collar `U_bot : UpperBottomCollar C`,
- Lower 2-handle cobordism `lo` on `C.lower` with regular exterior flow `loFlow`,
- Upper 3-handle cobordism `hi` on `C.upper` with regular exterior flow `hiFlow` and upper belt tubes `hiBelt3`,
- Radius-2 belt tubes `loTube i : closedBall 0 2 × S² → M_mid` and attaching tubes `hiTube j : S² × closedBall 0 2 → M_mid`
  extending `lo.belt2` and `hi.attach3` on the smooth middle 4-manifold `M_mid`.
ZERO pre-alignment assumptions between `loTube` and `hiTube`! -/
structure Regular23HandleCobordism5D
    (W M₀ M_mid M₁ ι κ : Type*)
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁] where
  C : CobordismMiddleCollar W M_mid
  U_bot : UpperBottomCollar C
  lo : Lower2HandleCobordism5D C.lower M₀ M_mid ι
  hi : Upper3HandleCobordism5D C.upper M_mid M₁ κ
  lo_top_eq : ∀ m : M_mid, (lo.topEmb m).1 = (C.collarHomeo.symm (m, 0)).1
  hi_bot_eq : ∀ m : M_mid, hi.botEmb m = (U_bot.uColHomeo.symm (m, 0)).1
  -- Lower regular gradient flow
  loFlow :
    ((⋃ i, (fun q : ModelA2 => (lo.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) ≃ₜ
    ((⋃ i, lo.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid)
  loFlow_collar : ∀ m,
    (lo.topEmb (loFlow m).1).1 = (lo.collarLoHomeo.symm (m.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1
  loFlow_corner : ∀ (i : ι) (q : ModelA2) (hB : q.1 ∈ ModelBelt2)
    (hm : (lo.attach2 i q).1 ∈ (⋃ k, (fun r : ModelA2 => (lo.attach2 k r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ),
    (loFlow ⟨(lo.attach2 i q).1, hm⟩).1 = lo.belt2 i ⟨q.1, hB⟩
  lo_inter_collar_H2 : ∀ (i : ι) (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (q : ModelH2),
    (lo.collarLoHomeo.symm (m, t)).1 = ((lo.h2Chart i).symm q).1 →
      ∃ hA : q.1 ∈ ModelA2, t.1 = 1 / 3 ∧ m = (lo.attach2 i ⟨q.1, hA⟩).1
  lo_inter_top_collar : ∀ (m₀ : M₀) (t : Icc (0 : ℝ) (1 / 3)) (m : M_mid),
    (lo.collarLoHomeo.symm (m₀, t)).1 = lo.topEmb m →
      t.1 = 1 / 3 ∧ ∃ hm₀ : m₀ ∈ (⋃ k, (fun r : ModelA2 => (lo.attach2 k r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ,
        m = (loFlow ⟨m₀, hm₀⟩).1
  lo_inter_top_H2 : ∀ (i : ι) (m : M_mid) (q : ModelH2),
    lo.topEmb m = ((lo.h2Chart i).symm q).1 →
      ∃ hB : q.1 ∈ ModelBelt2, m = lo.belt2 i ⟨q.1, hB⟩
  -- Upper belt embeddings & regular gradient flow
  hiBelt3 : κ → ModelBelt3 → M₁
  continuous_hiBelt3 : ∀ j, Continuous (hiBelt3 j)
  injective_hiBelt3 : ∀ j, Function.Injective (hiBelt3 j)
  disjoint_hiBelt3 : Pairwise (Disjoint on fun j => Set.range (hiBelt3 j))
  locallyFinite_hiBelt3 : LocallyFinite (fun j => Set.range (hiBelt3 j))
  hiBelt3_collar : ∀ (j : κ) (q : ModelBelt3),
    (hi.collarHiHomeo.symm (hiBelt3 j q, 0)).1 = ((hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1
  hiFlow :
    ((⋃ j, (fun q : ModelAttach3 => (hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) ≃ₜ
    ((⋃ j, hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁)
  hiFlow_collar : ∀ m, (hi.collarHiHomeo.symm ((hiFlow m).1, 0)).1 = hi.botEmb m.1
  hiFlow_corner : ∀ (j : κ) (q : ModelAttach3) (hB : q.1 ∈ ModelBelt3)
    (hm : (hi.attach3 j q).1 ∈ (⋃ k, (fun r : ModelAttach3 => (hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ),
    (hiFlow ⟨(hi.attach3 j q).1, hm⟩).1 = hiBelt3 j ⟨q.1, hB⟩
  hi_inter_collar_H3 : ∀ (j : κ) (m₁ : M₁) (s : unitInterval) (q : ModelH3),
    (hi.collarHiHomeo.symm (m₁, s)).1 = ((hi.h3Chart j).symm q).1 →
      ∃ hB : q.1 ∈ ModelBelt3, s = 0 ∧ m₁ = hiBelt3 j ⟨q.1, hB⟩
  hi_inter_bot_collar : ∀ (m : M_mid) (m₁ : M₁) (s : unitInterval),
    hi.botEmb m = (hi.collarHiHomeo.symm (m₁, s)).1 →
      s = 0 ∧ ∃ hm : m ∈ (⋃ k, (fun r : ModelAttach3 => (hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ,
        m₁ = (hiFlow ⟨m, hm⟩).1
  hi_inter_bot_H3 : ∀ (j : κ) (m : M_mid) (q : ModelH3),
    hi.botEmb m = ((hi.h3Chart j).symm q).1 →
      ∃ hA : q.1 ∈ ModelAttach3, m = (hi.attach3 j ⟨q.1, hA⟩).1
  -- Radius-2 tubes on `M_mid` extending `lo.belt2` and `hi.attach3`
  loTube : ι → (Metric.closedBall (0 : Euc 2) 2 × unitSphere 3) → M_mid
  continuous_loTube : ∀ i, Continuous (loTube i)
  injective_loTube : ∀ i, Function.Injective (loTube i)
  disjoint_loTube : Pairwise (Disjoint on fun i => Set.range (loTube i))
  locallyFinite_loTube : LocallyFinite (fun i => Set.range (loTube i))
  lo_r₀ : ι → ℝ
  lo_r₀_pos : ∀ i, 0 < lo_r₀ i
  loBelt_eq_loTube : ∀ (i : ι) (q : ModelBelt2),
    lo.belt2 i q = loTube i
      (⟨(modelH2ToDiskCap (lo_r₀_pos i) ⟨q.1, q.2.1⟩).1.1, by
        have h1 : ‖(modelH2ToDiskCap (lo_r₀_pos i) ⟨q.1, q.2.1⟩).1.1‖ ≤ 1 :=
          mem_closedBall_zero_iff.mp (modelH2ToDiskCap (lo_r₀_pos i) ⟨q.1, q.2.1⟩).1.2
        rw [mem_closedBall_zero_iff]; linarith⟩,
       ⟨(modelH2ToDiskCap (lo_r₀_pos i) ⟨q.1, q.2.1⟩).2.1,
        (modelH2ToDiskCap_mem_ModelBelt2 (lo_r₀_pos i) ⟨q.1, q.2.1⟩).mpr q.2⟩)
  hiTube : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid
  continuous_hiTube : ∀ j, Continuous (hiTube j)
  injective_hiTube : ∀ j, Function.Injective (hiTube j)
  disjoint_hiTube : Pairwise (Disjoint on fun j => Set.range (hiTube j))
  locallyFinite_hiTube : LocallyFinite (fun j => Set.range (hiTube j))
  hi_r₀ : κ → ℝ
  hi_r₀_pos : ∀ j, 0 < hi_r₀ j
  hiAtt_eq_hiTube : ∀ (j : κ) (q : ModelAttach3),
    (hi.attach3 j q).1 = hiTube j
      (⟨(modelH3ToDiskCap (hi_r₀_pos j) ⟨q.1, q.2.1⟩).1.1,
        (modelH3ToDiskCap_mem_ModelAttach3 (hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2⟩,
       ⟨(modelH3ToDiskCap (hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.1, by
        have h1 : ‖(modelH3ToDiskCap (hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 :=
          mem_closedBall_zero_iff.mp (modelH3ToDiskCap (hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.2
        rw [mem_closedBall_zero_iff]; linarith⟩)

/-- **Local `C¹` Transverse Pairing Data at `{p i}`** for a `Regular23HandleCobordism5D`:
Encodes ONLY the local `C¹` transition map `Φ i` between the gnomonic belt chart `loTube i` at `(0, θ_S i)`
and the gnomonic attaching chart `hiTube (perm i)` at `(θ_T i, 0)` near each transverse intersection point
`p i` (available directly on the smooth middle level `M_mid`, completely untouched by the topological Whitney
isotopy `F` which fixes an open neighborhood `U_fix ⊇ Set.range p` pointwise!). -/
structure LocalC1TransversePairData
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ) where
  perm : ι ≃ κ
  p : ι → M_mid
  θ_S : ι → unitSphere 3
  θ_T : ι → unitSphere 3
  hp_S : ∀ i, R.loTube i (⟨0, by simp⟩, θ_S i) = p i
  hp_T : ∀ i, R.hiTube (perm i) (θ_T i, ⟨0, by simp⟩) = p i
  ρ : ι → ℝ
  hρ_pos : ∀ i, 0 < ρ i
  hρ_le : ∀ i, ρ i ≤ 1
  Φ : ι → (Euc 2 × Euc 2) → (Euc 2 × Euc 2)
  hΦ0 : ∀ i, Φ i (0, 0) = (0, 0)
  L : ι → (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2)
  hΦ_strict : ∀ i, HasStrictFDerivAt (Φ i) (L i : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0)
  A₀ : ι → Euc 2 ≃L[ℝ] Euc 2
  hA₀ : ∀ i u, (L i (u, 0)).1 = A₀ i u
  hΦ_compat : ∀ i (x y : Euc 2) (_hx : ‖x‖ ≤ ρ i) (hy : ‖y‖ ≤ ρ i),
    ∃ h1 : ‖(Φ i (x, y)).1‖ ≤ 2,
      R.loTube i (⟨(Φ i (x, y)).1, mem_closedBall_zero_iff.mpr h1⟩,
          householder3Sphere northPoleU3 (θ_S i) (gnomonicN (Φ i (x, y)).2)) =
        R.hiTube (perm i) (householder3Sphere southPoleU3 (θ_T i) (gnomonicS x),
          ⟨y, mem_closedBall_zero_iff.mpr (by linarith [hy, hρ_le i])⟩)

set_option maxHeartbeats 800000 in
/-- **4-Isotopy Middle-Level Tube Alignment Theorem (`exists_aligned_isotopy_and_radii_4d`)**:
Given `R : Regular23HandleCobordism5D`, local `C¹` transverse pairing `T : LocalC1TransversePairData R`,
and ANY **PURELY TOPOLOGICAL** `F : GlobalIsotopy M_mid` fixing an open neighborhood `U_fix ⊇ Set.range T.p`
pointwise and making the core 2-spheres geometrically transverse:
`((F.homeo 1) '' T_core j) ∩ S_core i = if T.perm i = j then {T.p i} else ∅`,
constructs `H_tot : GlobalIsotopy M_mid`, positive cap radii `r_x r_y : ι → ℝ`, and signs `sx sy : ι → Bool`
such that the twisted attaching tubes `hiAttExt i` and belt tubes `loBeltExt i` satisfy BOTH:
1. Exact cap agreement `cap_agree` on `closedBall 0 (3/2) × closedBall 0 (3/2)`, AND
2. Exact tube-intersection isolation `tubes_inter_only_cap`! -/
theorem exists_aligned_isotopy_and_radii_4d
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    [DecidableEq κ]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (T : LocalC1TransversePairData R)
    (U_fix : Set M_mid) (hU_open : IsOpen U_fix) (hp_sub : Set.range T.p ⊆ U_fix)
    (F : GlobalIsotopy M_mid) (hF_fix : ∀ t m, m ∈ U_fix → F.homeo t m = m)
    (hGeom : ∀ i j,
      ((F.homeo 1) '' Set.range (fun θ : unitSphere 3 => R.hiTube j (θ, ⟨0, by simp⟩))) ∩
        Set.range (fun θ : unitSphere 3 => R.loTube i (⟨0, by simp⟩, θ)) =
      if T.perm i = j then {T.p i} else ∅) :
    ∃ (H_tot : GlobalIsotopy M_mid) (r_x r_y : ι → ℝ) (sx sy : ι → Bool),
      (∀ i, 0 < r_x i) ∧ (∀ i, 0 < r_y i) ∧
      (∀ i (x y : Metric.closedBall (0 : Euc 2) (3 / 2)),
        H_tot.homeo 1 (R.hiTube (T.perm i)
          (householder3Sphere southPoleU3 (T.θ_T i) (diagSign3Sphere (sx i) (gnomonicS (r_x i • x.1))),
           ⟨diagSign2 (sy i) y.1, mem_closedBall_zero_iff.mpr (by
             rw [norm_diagSign2]; linarith [mem_closedBall_zero_iff.mp y.2])⟩)) =
        R.loTube i (⟨x.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp x.2])⟩,
          householder3Sphere northPoleU3 (T.θ_S i) (gnomonicN (r_y i • y.1)))) ∧
      (∀ i k (x y : Metric.closedBall (0 : Euc 2) (3 / 2)) (θ_S' θ_T' : unitSphere 3),
        R.loTube i (⟨x.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp x.2])⟩,
          householder3Sphere northPoleU3 (T.θ_S i) θ_S') =
        H_tot.homeo 1 (R.hiTube (T.perm k)
          (householder3Sphere southPoleU3 (T.θ_T k) (diagSign3Sphere (sx k) θ_T'),
           ⟨diagSign2 (sy k) y.1, mem_closedBall_zero_iff.mpr (by
             rw [norm_diagSign2]; linarith [mem_closedBall_zero_iff.mp y.2])⟩)) →
        i = k ∧ θ_S' = gnomonicN (r_y k • y.1) ∧ θ_T' = gnomonicS (r_x i • x.1)) := by
  classical
  have _ : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let S_core : ι → Set M_mid := fun i => Set.range (fun θ : unitSphere 3 => R.loTube i (⟨0, by simp⟩, θ))
  let T_core : κ → Set M_mid := fun j => Set.range (fun θ : unitSphere 3 => R.hiTube j (θ, ⟨0, by simp⟩))
  let T_core' : κ → Set M_mid := fun j => (F.homeo 1) '' T_core j
  have hT'_cl : ∀ j, IsClosed (T_core' j) := fun j => by
    have hc : IsCompact (T_core j) := isCompact_range ((R.continuous_hiTube j).comp (continuous_id.prodMk continuous_const))
    exact (hc.image (F.homeo 1).continuous).isClosed
  have hT'_lf : LocallyFinite T_core' := by
    have hT_lf : LocallyFinite T_core := R.locallyFinite_hiTube.subset fun j _ ⟨θ, hθ⟩ => ⟨(θ, ⟨0, by simp⟩), hθ⟩
    intro m
    obtain ⟨V, hVnhds, hVfin⟩ := hT_lf ((F.homeo 1).symm m)
    refine ⟨(F.homeo 1).symm ⁻¹' V, (F.homeo 1).symm.continuous.continuousAt.preimage_mem_nhds hVnhds,
      hVfin.subset fun j ⟨z, ⟨w, hwT, hzw⟩, hzV⟩ => ?_⟩
    refine ⟨w, hwT, ?_⟩
    change (F.homeo 1).symm z ∈ V at hzV
    rwa [← hzw, (F.homeo 1).symm_apply_apply] at hzV
  -- Local gnomonic chart `ψ_S i` around `T.p i` inside `R.loTube i`:
  let ψ_S : ι → (Metric.closedBall (0 : Euc 2) 2 × Euc 2) → M_mid := fun i q =>
    R.loTube i (q.1, householder3Sphere northPoleU3 (T.θ_S i) (gnomonicN q.2))
  have hψS_cont : ∀ i, Continuous (ψ_S i) := fun i =>
    (R.continuous_loTube i).comp (continuous_fst.prodMk
      ((householder3Sphere northPoleU3 (T.θ_S i)).continuous.comp (continuous_gnomonicN.comp continuous_snd)))
  have hψS_inj : ∀ i, Function.Injective (ψ_S i) := fun i q₁ q₂ hE => by
    rcases Prod.mk.inj (R.injective_loTube i hE) with ⟨hfst, hsnd⟩
    exact Prod.ext hfst (gnomonicN_inj ((householder3Sphere northPoleU3 (T.θ_S i)).injective hsnd))
  have hψS_zero : ∀ i, ψ_S i (⟨0, by simp⟩, 0) = T.p i := fun i => by
    change R.loTube i (⟨0, by simp⟩, householder3Sphere northPoleU3 (T.θ_S i) (gnomonicN 0)) = T.p i
    rw [gnomonicN_zero, householder3Sphere_apply_left, T.hp_S i]
  -- Step A: For each `i`, pick `R_loc i ∈ (0, T.ρ i]` so the closed box `K_i` lies in `U_fix` and avoids `⋃_{j ≠ perm i} T_core' j`.
  have hR_loc_ex : ∀ i : ι, ∃ R_loc : ℝ, 0 < R_loc ∧ R_loc ≤ T.ρ i ∧
      (∀ (u : Metric.closedBall (0 : Euc 2) 2) (v : Euc 2), ‖u.1‖ ≤ R_loc → ‖v‖ ≤ R_loc →
        ψ_S i (u, v) ∈ U_fix ∧ ∀ j, j ≠ T.perm i → ψ_S i (u, v) ∉ T_core' j) := fun i => by
    let Bad : Set M_mid := ⋃ (j : κ) (_ : j ≠ T.perm i), T_core' j
    have hBad_cl : IsClosed Bad :=
      (hT'_lf.subset fun j => iUnion_subset fun _ => Subset.rfl).isClosed_iUnion fun j => by
        by_cases hj : j ≠ T.perm i
        · simp [hj, hT'_cl j]
        · simp [hj]
    have hp_not_Bad : T.p i ∉ Bad := fun hmem => by
      rcases mem_iUnion₂.mp hmem with ⟨j, hne, hj⟩
      have hInt := hGeom i j
      rw [ite_eq_right hne.symm] at hInt
      have hpS : T.p i ∈ S_core i := ⟨T.θ_S i, T.hp_S i⟩
      have : T.p i ∈ (∅ : Set M_mid) := by rw [← hInt]; exact ⟨hj, hpS⟩
      exact this
    let V : Set M_mid := U_fix ∩ Badᶜ
    have hV_open : IsOpen V := hU_open.inter hBad_cl.isOpen_compl
    have hpV : T.p i ∈ V := ⟨hp_sub ⟨i, rfl⟩, hp_not_Bad⟩
    have hV_pre : {q : Metric.closedBall (0 : Euc 2) 2 × Euc 2 | ψ_S i q ∈ V} ∈ 𝓝 ((⟨0, by simp⟩, (0 : Euc 2)) : Metric.closedBall (0 : Euc 2) 2 × Euc 2) :=
      (hV_open.preimage (hψS_cont i)).mem_nhds (by simpa [hψS_zero i] using hpV)
    rw [Metric.mem_nhds_iff] at hV_pre
    obtain ⟨ε, hε_pos, hε_sub⟩ := hV_pre
    refine ⟨min (T.ρ i) (ε / 2), lt_min (T.hρ_pos i) (by positivity), min_le_left _ _, fun u v hu hv => ?_⟩
    have hmemV : ψ_S i (u, v) ∈ V :=
      hε_sub (by
        rw [Metric.mem_ball, Prod.dist_eq, Subtype.dist_eq]
        change max (dist u.1 0) (dist v 0) < ε
        rw [dist_zero_right, dist_zero_right]
        exact max_lt (lt_of_le_of_lt hu (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos)))
          (lt_of_le_of_lt hv (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos))))
    exact ⟨hmemV.1, fun j hne hj => hmemV.2 (mem_iUnion₂.mpr ⟨j, hne, hj⟩)⟩
  choose R_loc hR_loc_pos hR_loc_le hR_loc_prop using hR_loc_ex
  let φ_box : ∀ i, (Metric.closedBall (0 : Euc 2) (R_loc i) × Metric.closedBall (0 : Euc 2) (R_loc i)) → M_mid :=
    fun i q => ψ_S i (⟨q.1.1, mem_closedBall_zero_iff.mpr (by
      linarith [mem_closedBall_zero_iff.mp q.1.2, hR_loc_le i, T.hρ_le i])⟩, q.2.1)
  -- Step B: Apply `exists_compact_c1_transverse_align_isotopy_4d` for every `i`!
  have hLocAlign : ∀ i : ι,
      ∃ (H_loc : GlobalIsotopy (Euc 2 × Euc 2)) (r_box : ℝ) (sx sy : Bool),
        0 < r_box ∧ r_box ≤ min (R_loc i / 4) (T.ρ i) ∧
        (∀ t (p : Euc 2 × Euc 2), (R_loc i ≤ ‖p.1‖ ∨ R_loc i ≤ ‖p.2‖) → H_loc.homeo t p = p) ∧
        (∀ t, H_loc.homeo t (0, 0) = (0, 0)) ∧
        (∀ (p : Euc 2 × Euc 2),
          p ∈ (H_loc.homeo 1) '' {q : Euc 2 × Euc 2 | ∃ h : ‖q.1‖ ≤ R_loc i ∧ ‖q.2‖ ≤ R_loc i,
            φ_box i (⟨q.1, mem_closedBall_zero_iff.mpr h.1⟩, ⟨q.2, mem_closedBall_zero_iff.mpr h.2⟩) ∈ T_core' (T.perm i)} →
          p.1 = 0 → p = (0, 0)) ∧
        (∀ (x y : Euc 2), ‖x‖ ≤ r_box → ‖y‖ ≤ r_box →
          ‖(T.Φ i (x, y)).1‖ ≤ R_loc i ∧ ‖(T.Φ i (x, y)).2‖ ≤ R_loc i ∧
          H_loc.homeo 1 (T.Φ i (x, y)) = (diagSign2 sx x, diagSign2 sy y)) := fun i => by
    let T_set : Set (Euc 2 × Euc 2) :=
      {q : Euc 2 × Euc 2 | ∃ h : ‖q.1‖ ≤ R_loc i ∧ ‖q.2‖ ≤ R_loc i,
        φ_box i (⟨q.1, mem_closedBall_zero_iff.mpr h.1⟩, ⟨q.2, mem_closedBall_zero_iff.mpr h.2⟩) ∈ T_core' (T.perm i)}
    have hT_inter_S : ∀ q ∈ T_set, q.1 = 0 → q = (0, 0) := by
      rintro q ⟨hq, hqT⟩ hq1
      have hqS : φ_box i (⟨q.1, mem_closedBall_zero_iff.mpr hq.1⟩, ⟨q.2, mem_closedBall_zero_iff.mpr hq.2⟩) ∈ S_core i := by
        refine ⟨householder3Sphere northPoleU3 (T.θ_S i) (gnomonicN q.2), ?_⟩
        change R.loTube i (⟨0, by simp⟩, _) = R.loTube i (⟨q.1, _⟩, _)
        congr 1; exact Prod.ext (Subtype.ext hq1.symm) rfl
      have hInt := hGeom i (T.perm i)
      rw [ite_eq_left rfl] at hInt
      have hp_eq : φ_box i (⟨q.1, mem_closedBall_zero_iff.mpr hq.1⟩, ⟨q.2, mem_closedBall_zero_iff.mpr hq.2⟩) = T.p i := by
        have hmem : φ_box i (⟨q.1, mem_closedBall_zero_iff.mpr hq.1⟩, ⟨q.2, mem_closedBall_zero_iff.mpr hq.2⟩) ∈ ({T.p i} : Set M_mid) := by
          rw [← hInt]; exact ⟨hqT, hqS⟩
        exact mem_singleton_iff.mp hmem
      rw [← hψS_zero i] at hp_eq
      rcases Prod.mk.inj (hψS_inj i hp_eq) with ⟨hfst, hsnd⟩
      exact Prod.ext (congrArg Subtype.val hfst) hsnd
    have hT_near : ∀ r > 0, ∃ δ > 0, ∀ q ∈ T_set, ‖q‖ < δ → ∃ x : Euc 2, ‖x‖ ≤ r ∧ T.Φ i (x, 0) = q := by
      intro r hr
      let r' : ℝ := min r (T.ρ i)
      have hr'_pos : 0 < r' := lt_min hr (T.hρ_pos i)
      let Z : Set (unitSphere 3) := (householder3Sphere southPoleU3 (T.θ_T i) '' (gnomonicS '' Metric.ball (0 : Euc 2) r'))ᶜ
      have hZ_comp : IsCompact Z :=
        ((householder3Sphere southPoleU3 (T.θ_T i)).isOpenMap _ (isOpen_gnomonicS_ball hr'_pos)).isClosed_compl.isCompact
      let Far : Set M_mid := (fun θ : unitSphere 3 => R.hiTube (T.perm i) (θ, ⟨0, by simp⟩)) '' Z
      have hFar_cl : IsClosed Far :=
        (hZ_comp.image ((R.continuous_hiTube (T.perm i)).comp (continuous_id.prodMk continuous_const))).isClosed
      have hp_not_Far : T.p i ∉ Far := by
        rintro ⟨θ, hθZ, hθp⟩
        have hθ_eq : θ = T.θ_T i := congrArg Prod.fst (R.injective_hiTube (T.perm i) (hθp.trans (T.hp_T i).symm))
        apply hθZ
        refine ⟨gnomonicS 0, ⟨0, Metric.mem_ball_self hr'_pos, rfl⟩, ?_⟩
        rw [gnomonicS_zero, householder3Sphere_apply_left, hθ_eq]
      have hV_pre : {q : Metric.closedBall (0 : Euc 2) 2 × Euc 2 | ψ_S i q ∈ Farᶜ} ∈
          𝓝 ((⟨0, by simp⟩, (0 : Euc 2)) : Metric.closedBall (0 : Euc 2) 2 × Euc 2) :=
        (hFar_cl.isOpen_compl.preimage (hψS_cont i)).mem_nhds (by simpa [hψS_zero i] using hp_not_Far)
      rw [Metric.mem_nhds_iff] at hV_pre
      obtain ⟨ε, hε_pos, hε_sub⟩ := hV_pre
      refine ⟨min (R_loc i) ε, lt_min (hR_loc_pos i) hε_pos, fun q hqT hqn => ?_⟩
      rcases hqT with ⟨hq, hq_in⟩
      have hq_notFar : φ_box i (⟨q.1, mem_closedBall_zero_iff.mpr hq.1⟩, ⟨q.2, mem_closedBall_zero_iff.mpr hq.2⟩) ∉ Far :=
        hε_sub (by
          rw [Metric.mem_ball, Prod.dist_eq, Subtype.dist_eq]
          change max (dist q.1 0) (dist q.2 0) < ε
          rw [dist_zero_right, dist_zero_right]
          exact lt_of_lt_of_le (show max ‖q.1‖ ‖q.2‖ < min (R_loc i) ε from hqn) (min_le_right _ _))
      have hq_Ufix : φ_box i (⟨q.1, mem_closedBall_zero_iff.mpr hq.1⟩, ⟨q.2, mem_closedBall_zero_iff.mpr hq.2⟩) ∈ U_fix :=
        (hR_loc_prop i ⟨q.1, mem_closedBall_zero_iff.mpr (by linarith [hq.1, hR_loc_le i, T.hρ_le i])⟩ q.2 hq.1 hq.2).1
      rcases hq_in with ⟨m₀, ⟨θ, rfl⟩, hFm₀⟩
      have hfix : (F.homeo 1).symm (φ_box i (⟨q.1, mem_closedBall_zero_iff.mpr hq.1⟩, ⟨q.2, mem_closedBall_zero_iff.mpr hq.2⟩)) =
          φ_box i (⟨q.1, mem_closedBall_zero_iff.mpr hq.1⟩, ⟨q.2, mem_closedBall_zero_iff.mpr hq.2⟩) :=
        (F.homeo 1).symm_apply_eq.mpr (hF_fix 1 _ hq_Ufix).symm
      have hEq_T : R.hiTube (T.perm i) (θ, ⟨0, by simp⟩) =
          φ_box i (⟨q.1, mem_closedBall_zero_iff.mpr hq.1⟩, ⟨q.2, mem_closedBall_zero_iff.mpr hq.2⟩) := by
        have := congrArg (F.homeo 1).symm hFm₀
        rwa [(F.homeo 1).symm_apply_apply, hfix] at this
      have hθ_notZ : θ ∉ Z := fun hZ => hq_notFar ⟨θ, hZ, hEq_T⟩
      have hθ_in : θ ∈ householder3Sphere southPoleU3 (T.θ_T i) '' (gnomonicS '' Metric.ball (0 : Euc 2) r') :=
        not_not.mp hθ_notZ
      rcases hθ_in with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hxρ : ‖x‖ ≤ T.ρ i := (hx.le).trans (min_le_right _ _)
      obtain ⟨hΦ1, hΦeq⟩ := T.hΦ_compat i x 0 hxρ (by simp [(T.hρ_pos i).le])
      have hEq_ψ : ψ_S i (⟨(T.Φ i (x, 0)).1, mem_closedBall_zero_iff.mpr hΦ1⟩, (T.Φ i (x, 0)).2) =
          ψ_S i (⟨q.1, mem_closedBall_zero_iff.mpr (by linarith [hq.1, hR_loc_le i, T.hρ_le i])⟩, q.2) :=
        hΦeq.trans hEq_T
      rcases Prod.mk.inj (hψS_inj i hEq_ψ) with ⟨hfst, hsnd⟩
      exact ⟨x, (hx.le).trans (min_le_left _ _), Prod.ext (congrArg Subtype.val hfst) hsnd⟩
    obtain ⟨H_loc, r₀, sx, sy, hr₀_pos, hr₀_le, hHout, hH0, hH_S, hH_act⟩ :=
      exists_compact_c1_transverse_align_isotopy_4d (T.Φ i) (T.hΦ0 i) (T.L i) (T.hΦ_strict i)
        (T.A₀ i) (T.hA₀ i) (hR_loc_pos i) T_set hT_inter_S hT_near
    obtain ⟨δ_c, hδc_pos, hδc⟩ := Metric.continuousAt_iff.mp (T.hΦ_strict i).continuousAt (R_loc i) (hR_loc_pos i)
    let r_box : ℝ := min (min r₀ (T.ρ i)) (δ_c / 2)
    have hrbox_pos : 0 < r_box := lt_min (lt_min hr₀_pos (T.hρ_pos i)) (by positivity)
    refine ⟨H_loc, r_box, sx, sy, hrbox_pos,
      le_min ((min_le_left _ _).trans ((min_le_left _ _).trans hr₀_le)) ((min_le_left _ _).trans (min_le_right _ _)),
      hHout, hH0, hH_S, fun x y hx hy => ?_⟩
    have hlt_δc : dist (x, y) ((0, 0) : Euc 2 × Euc 2) < δ_c := by
      rw [show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right, Prod.norm_def]
      exact max_lt (lt_of_le_of_lt hx (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδc_pos)))
        (lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδc_pos)))
    have hΦn : ‖T.Φ i (x, y)‖ < R_loc i := by
      have h1 := hδc hlt_δc
      rwa [T.hΦ0 i, show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right] at h1
    exact ⟨((le_max_left _ _).trans_lt hΦn).le, ((le_max_right _ _).trans_lt hΦn).le,
      hH_act x y (hx.trans ((min_le_left _ _).trans (min_le_left _ _)))
        (hy.trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
  choose H_loc r_box sx sy hrbox_pos hrbox_le hHloc_out hHloc_0 hHloc_S hHloc_act using hLocAlign
  -- Lift `{H_loc i}` simultaneously to `H_al : GlobalIsotopy M_mid`!
  have hφ_cont : ∀ i, Continuous (φ_box i) := fun i =>
    (hψS_cont i).comp (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk (continuous_subtype_val.comp continuous_snd))
  have hφ_inj : ∀ i, Function.Injective (φ_box i) := fun i q₁ q₂ hE => by
    rcases Prod.mk.inj (hψS_inj i hE) with ⟨hfst, hsnd⟩
    exact Prod.ext
      (Subtype.ext (congrArg (Subtype.val : Metric.closedBall (0 : Euc 2) 2 → Euc 2) hfst))
      (Subtype.ext hsnd)
  have hφ_sub_lo : ∀ i, Set.range (φ_box i) ⊆ Set.range (R.loTube i) := fun i _ ⟨q, hq⟩ => hq ▸ ⟨_, rfl⟩
  have hφ_disj : Pairwise (Disjoint on fun i => Set.range (φ_box i)) := fun i k hne =>
    (R.disjoint_loTube hne).mono (hφ_sub_lo i) (hφ_sub_lo k)
  have hφ_lf : LocallyFinite (fun i => Set.range (φ_box i)) := R.locallyFinite_loTube.subset hφ_sub_lo
  obtain ⟨H_al, hHal_out, hHal_box⟩ :=
    exists_simultaneous_euc4_chart_isotopy R_loc hR_loc_pos φ_box hφ_cont hφ_inj hφ_disj hφ_lf H_loc hHloc_out
  let H₁ : GlobalIsotopy M_mid := H_al.comp F
  -- Check `H₁.homeo 1` on the aligned box `‖x‖ ≤ r_box i, ‖y‖ ≤ r_box i`!
  have hH₁_aligned : ∀ i (x y : Euc 2) (hx : ‖x‖ ≤ r_box i) (hy : ‖y‖ ≤ r_box i),
      H₁.homeo 1 (R.hiTube (T.perm i) (householder3Sphere southPoleU3 (T.θ_T i) (gnomonicS x),
        ⟨y, mem_closedBall_zero_iff.mpr (by linarith [hy, (hrbox_le i).trans (min_le_right _ _), T.hρ_le i])⟩)) =
      R.loTube i (⟨diagSign2 (sx i) x, mem_closedBall_zero_iff.mpr (by
          rw [norm_diagSign2]; linarith [hx, (hrbox_le i).trans (min_le_right _ _), T.hρ_le i])⟩,
        householder3Sphere northPoleU3 (T.θ_S i) (gnomonicN (diagSign2 (sy i) y))) := by
    intro i x y hx hy
    have hxρ : ‖x‖ ≤ T.ρ i := hx.trans ((hrbox_le i).trans (min_le_right _ _))
    have hyρ : ‖y‖ ≤ T.ρ i := hy.trans ((hrbox_le i).trans (min_le_right _ _))
    obtain ⟨hΦ_le2, hΦeq⟩ := T.hΦ_compat i x y hxρ hyρ
    obtain ⟨hΦ1, hΦ2, hact⟩ := hHloc_act i x y hx hy
    let qΦ : Metric.closedBall (0 : Euc 2) (R_loc i) × Metric.closedBall (0 : Euc 2) (R_loc i) :=
      (⟨(T.Φ i (x, y)).1, mem_closedBall_zero_iff.mpr hΦ1⟩, ⟨(T.Φ i (x, y)).2, mem_closedBall_zero_iff.mpr hΦ2⟩)
    have hEq_box : R.hiTube (T.perm i) (householder3Sphere southPoleU3 (T.θ_T i) (gnomonicS x),
        ⟨y, mem_closedBall_zero_iff.mpr (by linarith [hyρ, T.hρ_le i])⟩) = φ_box i qΦ := hΦeq.symm
    have hInUfix : φ_box i qΦ ∈ U_fix :=
      (hR_loc_prop i ⟨(T.Φ i (x, y)).1, mem_closedBall_zero_iff.mpr (by linarith [hΦ1, hR_loc_le i, T.hρ_le i])⟩
        (T.Φ i (x, y)).2 hΦ1 hΦ2).1
    simp only [H₁, GlobalIsotopy.comp_apply]
    rw [hEq_box, hF_fix 1 (φ_box i qΦ) hInUfix]
    obtain ⟨h1', h2', hHal_eq⟩ := hHal_box i 1 qΦ
    rw [hHal_eq]
    change R.loTube i (⟨((H_loc i).homeo 1 (T.Φ i (x, y))).1, _⟩,
      householder3Sphere northPoleU3 (T.θ_S i) (gnomonicN ((H_loc i).homeo 1 (T.Φ i (x, y))).2)) = _
    congr 1
    refine Prod.ext (Subtype.ext (congrArg Prod.fst hact)) ?_
    change householder3Sphere northPoleU3 (T.θ_S i) (gnomonicN ((H_loc i).homeo 1 (T.Φ i (x, y))).2) = _
    rw [congrArg Prod.snd hact]
  -- Check `H₁` preserves core geometric transversality!
  have hH₁_geom : ∀ i j, ((H₁.homeo 1) '' T_core j) ∩ S_core i = if T.perm i = j then {T.p i} else ∅ := by
    intro i j
    ext m; constructor
    · rintro ⟨⟨w, hwT, rfl⟩, hmS⟩
      have hm'_in : F.homeo 1 w ∈ T_core' j := ⟨w, hwT, rfl⟩
      by_cases hInBox : ∃ (k : ι) (q : Metric.closedBall (0 : Euc 2) (R_loc k) × Metric.closedBall (0 : Euc 2) (R_loc k)),
          ‖q.1.1‖ < R_loc k ∧ ‖q.2.1‖ < R_loc k ∧ φ_box k q = F.homeo 1 w
      · rcases hInBox with ⟨k, q, _, _, hq_eq⟩
        obtain ⟨h1', h2', hHal_eq⟩ := hHal_box k 1 q
        have hEq_m : H₁.homeo 1 w = φ_box k (⟨((H_loc k).homeo 1 (q.1.1, q.2.1)).1, mem_closedBall_zero_iff.mpr h1'⟩,
            ⟨((H_loc k).homeo 1 (q.1.1, q.2.1)).2, mem_closedBall_zero_iff.mpr h2'⟩) := by
          simp only [H₁, GlobalIsotopy.comp_apply, ← hq_eq]; exact hHal_eq
        have hki : k = i := by
          by_contra hne
          have h1 : H₁.homeo 1 w ∈ Set.range (R.loTube k) := hEq_m ▸ hφ_sub_lo k ⟨_, rfl⟩
          have h2 : H₁.homeo 1 w ∈ Set.range (R.loTube i) := by rcases hmS with ⟨θ, hθ⟩; exact ⟨(⟨0, by simp⟩, θ), hθ⟩
          exact Set.disjoint_left.mp (R.disjoint_loTube hne) h1 h2
        subst hki
        have hjp : T.perm k = j := by
          by_contra hne
          exact (hR_loc_prop k ⟨q.1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp q.1.2, hR_loc_le k, T.hρ_le k])⟩
            q.2.1 (mem_closedBall_zero_iff.mp q.1.2)
            (mem_closedBall_zero_iff.mp q.2.2)).2 j (Ne.symm hne) (hq_eq.symm ▸ hm'_in)
        subst hjp
        rw [ite_eq_left rfl, mem_singleton_iff]
        have h1_zero : ((H_loc k).homeo 1 (q.1.1, q.2.1)).1 = 0 := by
          rcases hmS with ⟨θ, hθ⟩
          have hlo := R.injective_loTube k (hθ.trans hEq_m)
          exact (congrArg Subtype.val (congrArg Prod.fst hlo)).symm
        have hp_zero : (H_loc k).homeo 1 (q.1.1, q.2.1) = (0, 0) :=
          hHloc_S k _ ⟨(q.1.1, q.2.1), ⟨⟨mem_closedBall_zero_iff.mp q.1.2, mem_closedBall_zero_iff.mp q.2.2⟩,
            hq_eq.symm ▸ hm'_in⟩, rfl⟩ h1_zero
        rw [hEq_m, ← hψS_zero k]
        dsimp only [φ_box]
        congr 1
        rcases Prod.mk.inj hp_zero with ⟨hp1, hp2⟩
        exact Prod.ext (Subtype.ext hp1) hp2
      · have hnotU : F.homeo 1 w ∉ ⋃ k, φ_box k '' {q | ‖q.1.1‖ < R_loc k ∧ ‖q.2.1‖ < R_loc k} := by
          intro hmem; rcases mem_iUnion.mp hmem with ⟨k, q, hq, hEq⟩; exact hInBox ⟨k, q, hq.1, hq.2, hEq⟩
        have hfix : H₁.homeo 1 w = F.homeo 1 w := by
          simp only [H₁, GlobalIsotopy.comp_apply]; exact hHal_out 1 _ hnotU
        rw [hfix] at hmS ⊢
        have hInt := hGeom i j; rw [← hInt]; exact ⟨hm'_in, hmS⟩
    · intro hm
      split_ifs at hm with hji
      · subst hji; rw [mem_singleton_iff.mp hm]
        have hfix_p : H₁.homeo 1 (T.p i) = T.p i := by
          simp only [H₁, GlobalIsotopy.comp_apply, hF_fix 1 (T.p i) (hp_sub ⟨i, rfl⟩)]
          let q0 : Metric.closedBall (0 : Euc 2) (R_loc i) × Metric.closedBall (0 : Euc 2) (R_loc i) :=
            (⟨0, by simp [(hR_loc_pos i).le]⟩, ⟨0, by simp [(hR_loc_pos i).le]⟩)
          have hq0 : φ_box i q0 = T.p i := hψS_zero i
          obtain ⟨h1', h2', hHal_eq⟩ := hHal_box i 1 q0
          rw [← hq0, hHal_eq]
          congr 1
          rcases Prod.mk.inj (hHloc_0 i 1) with ⟨h01, h02⟩
          exact Prod.ext (Subtype.ext h01) (Subtype.ext h02)
        exact ⟨⟨T.p i, ⟨T.θ_T i, T.hp_T i⟩, hfix_p⟩, ⟨T.θ_S i, T.hp_S i⟩⟩
      · exact False.elim hm
  -- Step C1: Shrink `r_x i ∈ (0, r_box i / 4]` so `N_x i` avoids `T_rest i` and `⋃_{j ≠ perm i} H₁ '' T_core j`!
  let T_core'' : κ → Set M_mid := fun j => (H₁.homeo 1) '' T_core j
  have hT''_cl : ∀ j, IsClosed (T_core'' j) := fun j =>
    ((isCompact_range ((R.continuous_hiTube j).comp (continuous_id.prodMk continuous_const))).image
      (H₁.homeo 1).continuous).isClosed
  have hT''_lf : LocallyFinite T_core'' := by
    have hT_lf : LocallyFinite T_core := R.locallyFinite_hiTube.subset fun j _ ⟨θ, hθ⟩ => ⟨(θ, ⟨0, by simp⟩), hθ⟩
    intro m
    obtain ⟨V, hVnhds, hVfin⟩ := hT_lf ((H₁.homeo 1).symm m)
    refine ⟨(H₁.homeo 1).symm ⁻¹' V, (H₁.homeo 1).symm.continuous.continuousAt.preimage_mem_nhds hVnhds,
      hVfin.subset fun j ⟨z, ⟨w, hwT, hzw⟩, hzV⟩ => ?_⟩
    refine ⟨w, hwT, ?_⟩
    change (H₁.homeo 1).symm z ∈ V at hzV
    rwa [← hzw, (H₁.homeo 1).symm_apply_apply] at hzV
  let S_far : ι → Set (unitSphere 3) := fun i =>
    (householder3Sphere southPoleU3 (T.θ_T i) '' (gnomonicS '' Metric.ball (0 : Euc 2) (r_box i / 2)))ᶜ
  have hSfar_comp : ∀ i, IsCompact (S_far i) := fun i =>
    ((householder3Sphere southPoleU3 (T.θ_T i)).isOpenMap _ (isOpen_gnomonicS_ball (half_pos (hrbox_pos i)))).isClosed_compl.isCompact
  have hrx_ex : ∀ i : ι, ∃ r_x : ℝ, 0 < r_x ∧ r_x ≤ r_box i / 4 ∧
      (∀ (x : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3), ‖x.1‖ ≤ (3 / 2) * r_x →
        (∀ θ' ∈ S_far i, R.loTube i (x, θ) ≠ H₁.homeo 1 (R.hiTube (T.perm i) (θ', ⟨0, by simp⟩))) ∧
        (∀ j, j ≠ T.perm i → R.loTube i (x, θ) ∉ T_core'' j)) := fun i => by
    let T_rest : Set M_mid := (fun θ : unitSphere 3 => H₁.homeo 1 (R.hiTube (T.perm i) (θ, ⟨0, by simp⟩))) '' S_far i
    have hTrest_cl : IsClosed T_rest :=
      ((hSfar_comp i).image ((H₁.homeo 1).continuous.comp
        ((R.continuous_hiTube (T.perm i)).comp (continuous_id.prodMk continuous_const)))).isClosed
    let BadOth : Set M_mid := ⋃ (j : κ) (_ : j ≠ T.perm i), T_core'' j
    have hBadOth_cl : IsClosed BadOth :=
      (hT''_lf.subset fun j => iUnion_subset fun _ => Subset.rfl).isClosed_iUnion fun j => by
        by_cases hj : j ≠ T.perm i
        · simp [hj, hT''_cl j]
        · simp [hj]
    let V : Set M_mid := (T_rest ∪ BadOth)ᶜ
    have hV_open : IsOpen V := (hTrest_cl.union hBadOth_cl).isOpen_compl
    have hS_sub_V : ∀ θ : unitSphere 3, R.loTube i (⟨0, by simp⟩, θ) ∈ V := by
      intro θ hmem
      rcases hmem with ⟨θ', hθ'far, hEq⟩ | hBad
      · have hInt := hH₁_geom i (T.perm i); rw [ite_eq_left rfl] at hInt
        have hp_eq : R.loTube i (⟨0, by simp⟩, θ) = T.p i := by
          have : R.loTube i (⟨0, by simp⟩, θ) ∈ ({T.p i} : Set M_mid) := by
            rw [← hInt]; exact ⟨⟨R.hiTube (T.perm i) (θ', ⟨0, by simp⟩), ⟨θ', rfl⟩, hEq⟩, ⟨θ, rfl⟩⟩
          exact mem_singleton_iff.mp this
        have hH₁_p : H₁.homeo 1 (T.p i) = T.p i := by
          have h0 := hH₁_aligned i 0 0 (by simp [(hrbox_pos i).le]) (by simp [(hrbox_pos i).le])
          simpa [gnomonicS_zero, gnomonicN_zero, householder3Sphere_apply_left, T.hp_T i, T.hp_S i, map_zero] using h0
        have hθ'_eq : θ' = T.θ_T i :=
          congrArg Prod.fst (R.injective_hiTube (T.perm i)
            ((H₁.homeo 1).injective (hEq.trans (hp_eq.trans hH₁_p.symm)) |>.trans (T.hp_T i).symm))
        apply hθ'far
        refine ⟨gnomonicS 0, ⟨0, Metric.mem_ball_self (half_pos (hrbox_pos i)), rfl⟩, ?_⟩
        rw [gnomonicS_zero, householder3Sphere_apply_left, hθ'_eq]
      · rcases mem_iUnion₂.mp hBad with ⟨j, hne, hj⟩
        have hInt := hH₁_geom i j; rw [ite_eq_right hne.symm] at hInt
        have : R.loTube i (⟨0, by simp⟩, θ) ∈ (∅ : Set M_mid) := by
          rw [← hInt]; exact ⟨hj, ⟨θ, rfl⟩⟩
        exact this
    obtain ⟨δ, hδ_pos, hδ_le, hδ_prop⟩ :=
      exists_radius_of_sphere_slice_mem_open (R.loTube i) (R.continuous_loTube i) hV_open hS_sub_V
        (by linarith [hrbox_pos i] : 0 < (3 / 2) * (r_box i / 4))
        (by linarith [(hrbox_le i).trans (min_le_right _ _), T.hρ_le i])
    refine ⟨(2 / 3) * δ, by positivity, by linarith, fun x θ hx => ?_⟩
    have hv := hδ_prop x θ (by linarith)
    exact ⟨fun θ' hθ' hE => hv (Or.inl ⟨θ', hθ', hE.symm⟩),
      fun j hne hj => hv (Or.inr (mem_iUnion₂.mpr ⟨j, hne, hj⟩))⟩
  choose r_x hrx_pos hrx_le hrx_prop using hrx_ex
  -- Step C2: Shrink `r_y k ∈ (0, r_box k / 4]` so `N_y k` avoids `⋃_{i ≠ k} N_x i`, and `S_far k × closedBall 0 ((3/2) r_y k)` avoids `N_x k`!
  let N_x : ι → Set M_mid := fun i =>
    R.loTube i '' {q : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 | ‖q.1.1‖ ≤ (3 / 2) * r_x i}
  have hNx_cl : ∀ i, IsClosed (N_x i) := fun i => by
    have _ : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
    have hS : IsClosed {q : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 | ‖q.1.1‖ ≤ (3 / 2) * r_x i} :=
      isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
    exact (hS.isCompact.image (R.continuous_loTube i)).isClosed
  have hNx_lf : LocallyFinite N_x := R.locallyFinite_loTube.subset fun i _ ⟨q, _, hq⟩ => ⟨q, hq⟩
  have hry_ex : ∀ k : ι, ∃ r_y : ℝ, 0 < r_y ∧ r_y ≤ r_box k / 4 ∧
      (∀ (θ : unitSphere 3) (y : Metric.closedBall (0 : Euc 2) 2), ‖y.1‖ ≤ (3 / 2) * r_y →
        (∀ i, i ≠ k → H₁.homeo 1 (R.hiTube (T.perm k) (θ, y)) ∉ N_x i) ∧
        (θ ∈ S_far k → H₁.homeo 1 (R.hiTube (T.perm k) (θ, y)) ∉ N_x k)) := fun k => by
    let BadNx : Set M_mid := ⋃ (i : ι) (_ : i ≠ k), N_x i
    have hBadNx_cl : IsClosed BadNx :=
      (hNx_lf.subset fun i => iUnion_subset fun _ => Subset.rfl).isClosed_iUnion fun i => by
        by_cases hi : i ≠ k
        · simp [hi, hNx_cl i]
        · simp [hi]
    have hT_sub_1 : ∀ θ ∈ (Set.univ : Set (unitSphere 3)),
        H₁.homeo 1 (R.hiTube (T.perm k) (θ, ⟨0, by simp⟩)) ∈ BadNxᶜ := by
      intro θ _ hmem
      rcases mem_iUnion₂.mp hmem with ⟨i, hik, ⟨⟨x, θ_S'⟩, hx, hEq⟩⟩
      exact (hrx_prop i x θ_S' hx).2 (T.perm k) (fun h => hik (T.perm.injective h.symm))
        ⟨R.hiTube (T.perm k) (θ, ⟨0, by simp⟩), ⟨θ, rfl⟩, hEq.symm⟩
    have hT_sub_2 : ∀ θ ∈ S_far k,
        H₁.homeo 1 (R.hiTube (T.perm k) (θ, ⟨0, by simp⟩)) ∈ (N_x k)ᶜ := by
      intro θ hθfar ⟨⟨x, θ_S'⟩, hx, hEq⟩
      exact (hrx_prop k x θ_S' hx).1 θ hθfar hEq
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_prop⟩ :=
      exists_radius_of_compact_slice_mem_open (fun q => H₁.homeo 1 (R.hiTube (T.perm k) q))
        ((H₁.homeo 1).continuous.comp (R.continuous_hiTube (T.perm k))) isCompact_univ
        hBadNx_cl.isOpen_compl hT_sub_1 (by linarith [hrbox_pos k] : 0 < (3 / 2) * (r_box k / 4))
        (by linarith [(hrbox_le k).trans (min_le_right _ _), T.hρ_le k])
    obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hδ₂_prop⟩ :=
      exists_radius_of_compact_slice_mem_open (fun q => H₁.homeo 1 (R.hiTube (T.perm k) q))
        ((H₁.homeo 1).continuous.comp (R.continuous_hiTube (T.perm k))) (hSfar_comp k)
        (hNx_cl k).isOpen_compl hT_sub_2 (by linarith [hrbox_pos k] : 0 < (3 / 2) * (r_box k / 4))
        (by linarith [(hrbox_le k).trans (min_le_right _ _), T.hρ_le k])
    refine ⟨(2 / 3) * min δ₁ δ₂, by positivity, by linarith [min_le_left δ₁ δ₂], fun θ y hy => ?_⟩
    exact ⟨fun i hik hi => hδ₁_prop θ (mem_univ _) y (by linarith [min_le_left δ₁ δ₂]) (mem_iUnion₂.mpr ⟨i, hik, hi⟩),
      fun hθfar hk => hδ₂_prop θ hθfar y (by linarith [min_le_right δ₁ δ₂]) hk⟩
  choose r_y hry_pos hry_le hry_prop using hry_ex
  have hrx_lt1 : ∀ i, r_x i < 1 := fun i => by linarith [hrx_le i, (hrbox_le i).trans (min_le_right _ _), T.hρ_le i]
  have hry_lt1 : ∀ i, r_y i < 1 := fun i => by linarith [hry_le i, (hrbox_le i).trans (min_le_right _ _), T.hρ_le i]
  -- Step D: Build radial tube isotopies `G_x` (expanding `r_x i • x ↦ x` on `loTube i`) and `G_y` (shrinking `y ↦ r_y i • y` on `hiTube (perm i)`)!
  let β_x : ι → unitSphere 3 × unitDisk 2 → M_mid := fun i q =>
    R.loTube i (⟨(2 : ℝ) • q.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]; linarith [mem_closedBall_zero_iff.mp q.2.2])⟩, q.1)
  have hβx_cont : ∀ i, Continuous (β_x i) := fun i =>
    (R.continuous_loTube i).comp
      ((Continuous.subtype_mk
          ((continuous_const : Continuous fun _ : unitSphere 3 × unitDisk 2 => (2 : ℝ)).smul
            (continuous_subtype_val.comp continuous_snd)) _).prodMk continuous_fst)
  have hβx_inj : ∀ i, Function.Injective (β_x i) := fun i q₁ q₂ hE => by
    rcases Prod.mk.inj (R.injective_loTube i hE) with ⟨hfst, hsnd⟩
    exact Prod.ext hsnd
      (Subtype.ext (smul_right_injective (Euc 2) (two_ne_zero : (2 : ℝ) ≠ 0) (congrArg Subtype.val hfst)))
  have hβx_sub : ∀ i, Set.range (β_x i) ⊆ Set.range (R.loTube i) := fun i _ ⟨q, hq⟩ => hq ▸ ⟨_, rfl⟩
  obtain ⟨G_x, _, _, hGx_lin⟩ := exists_simultaneous_disk_radial_isotopy β_x hβx_cont hβx_inj
    (fun _ _ hne => (R.disjoint_loTube hne).mono (hβx_sub _) (hβx_sub _))
    (R.locallyFinite_loTube.subset hβx_sub)
    (fun i => (3 / 4) * r_x i) (fun _ => 3 / 4)
    (fun i => mul_pos (by norm_num) (hrx_pos i)) (fun i => by linarith [hrx_lt1 i]) (fun _ => by norm_num) (fun _ => by norm_num)
  let β_y : κ → unitSphere 3 × unitDisk 2 → M_mid := fun j q =>
    R.hiTube j (q.1, ⟨(2 : ℝ) • q.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]; linarith [mem_closedBall_zero_iff.mp q.2.2])⟩)
  have hβy_cont : ∀ j, Continuous (β_y j) := fun j =>
    (R.continuous_hiTube j).comp
      (continuous_fst.prodMk
        (Continuous.subtype_mk
          ((continuous_const : Continuous fun _ : unitSphere 3 × unitDisk 2 => (2 : ℝ)).smul
            (continuous_subtype_val.comp continuous_snd)) _))
  have hβy_inj : ∀ j, Function.Injective (β_y j) := fun j q₁ q₂ hE => by
    rcases Prod.mk.inj (R.injective_hiTube j hE) with ⟨hfst, hsnd⟩
    exact Prod.ext hfst
      (Subtype.ext (smul_right_injective (Euc 2) (two_ne_zero : (2 : ℝ) ≠ 0) (congrArg Subtype.val hsnd)))
  have hβy_sub : ∀ j, Set.range (β_y j) ⊆ Set.range (R.hiTube j) := fun j _ ⟨q, hq⟩ => hq ▸ ⟨_, rfl⟩
  obtain ⟨G_y, _, _, hGy_lin⟩ := exists_simultaneous_disk_radial_isotopy β_y hβy_cont hβy_inj
    (fun _ _ hne => (R.disjoint_hiTube hne).mono (hβy_sub _) (hβy_sub _))
    (R.locallyFinite_hiTube.subset hβy_sub)
    (fun _ => 3 / 4) (fun j => (3 / 4) * r_y (T.perm.symm j))
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun j => mul_pos (by norm_num) (hry_pos (T.perm.symm j))) (fun j => by linarith [hry_lt1 (T.perm.symm j)])
  -- Helper formulas for `G_x` and `G_y` on `‖x‖ ≤ 3/2` and `‖y‖ ≤ 3/2`:
  have hGx_act : ∀ i (x : Metric.closedBall (0 : Euc 2) (3 / 2)) (θ : unitSphere 3),
      G_x.homeo 1 (R.loTube i (⟨r_x i • x.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrx_pos i)]
          nlinarith [mem_closedBall_zero_iff.mp x.2, norm_nonneg x.1, hrx_pos i, hrx_lt1 i])⟩, θ)) =
      R.loTube i (⟨x.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp x.2])⟩, θ) := by
    intro i x θ
    let y₀ : unitDisk 2 := ⟨((1 / 2) * r_x i) • x.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) (hrx_pos i))]
      nlinarith [mem_closedBall_zero_iff.mp x.2, norm_nonneg x.1, hrx_pos i, hrx_lt1 i])⟩
    have hy₀_le : ‖y₀.1‖ ≤ (3 / 4) * r_x i := by
      change ‖((1 / 2) * r_x i) • x.1‖ ≤ (3 / 4) * r_x i
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) (hrx_pos i))]
      nlinarith [mem_closedBall_zero_iff.mp x.2, hrx_pos i]
    have hL : R.loTube i (⟨r_x i • x.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrx_pos i)]
        nlinarith [mem_closedBall_zero_iff.mp x.2, norm_nonneg x.1, hrx_pos i, hrx_lt1 i])⟩, θ) = β_x i (θ, y₀) := by
      dsimp only [β_x, y₀]; congr 1; refine Prod.ext (Subtype.ext ?_) rfl
      change r_x i • x.1 = (2 : ℝ) • (((1 / 2) * r_x i) • x.1)
      rw [smul_smul]; congr 1; ring
    rw [hL, hGx_lin i θ y₀ hy₀_le]
    dsimp only [β_x, y₀]; congr 1; refine Prod.ext (Subtype.ext ?_) rfl
    change (2 : ℝ) • (((3 / 4 : ℝ) / ((3 / 4 : ℝ) * r_x i)) • (((1 / 2) * r_x i) • x.1)) = x.1
    rw [smul_smul, smul_smul]; convert one_smul ℝ x.1 using 1
    field_simp [(hrx_pos i).ne']
  have hGy_act : ∀ k (θ : unitSphere 3) (y : Metric.closedBall (0 : Euc 2) (3 / 2)),
      G_y.homeo 1 (R.hiTube (T.perm k) (θ, ⟨y.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp y.2])⟩)) =
      R.hiTube (T.perm k) (θ, ⟨r_y k • y.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hry_pos k)]
        nlinarith [mem_closedBall_zero_iff.mp y.2, norm_nonneg y.1, hry_pos k, hry_lt1 k])⟩) := by
    intro k θ y
    let y₀ : unitDisk 2 := ⟨(1 / 2 : ℝ) • y.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [mem_closedBall_zero_iff.mp y.2])⟩
    have hy₀_le : ‖y₀.1‖ ≤ 3 / 4 := by
      change ‖(1 / 2 : ℝ) • y.1‖ ≤ 3 / 4
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [mem_closedBall_zero_iff.mp y.2]
    have hL : R.hiTube (T.perm k) (θ, ⟨y.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp y.2])⟩) =
        β_y (T.perm k) (θ, y₀) := by
      dsimp only [β_y, y₀]; congr 1; refine Prod.ext rfl (Subtype.ext ?_)
      change y.1 = (2 : ℝ) • ((1 / 2 : ℝ) • y.1)
      rw [smul_smul]; norm_num
    rw [hL, hGy_lin (T.perm k) θ y₀ hy₀_le]
    dsimp only [β_y, y₀]; congr 1; refine Prod.ext rfl (Subtype.ext ?_)
    change (2 : ℝ) • ((((3 / 4 : ℝ) * r_y (T.perm.symm (T.perm k))) / (3 / 4 : ℝ)) • ((1 / 2 : ℝ) • y.1)) = r_y k • y.1
    rw [T.perm.symm_apply_apply, smul_smul, smul_smul]; congr 1; ring
  -- Final 4-isotopy composition: `H_tot := (G_x.comp H₁).comp G_y`!
  let H_tot : GlobalIsotopy M_mid := (G_x.comp H₁).comp G_y
  refine ⟨H_tot, r_x, r_y, sx, sy, hrx_pos, hry_pos, ?_, ?_⟩
  · -- (1) `cap_agree` on `closedBall 0 (3/2) × closedBall 0 (3/2)`!
    intro i x y
    simp only [H_tot, GlobalIsotopy.comp_apply]
    let y_s : Metric.closedBall (0 : Euc 2) (3 / 2) :=
      ⟨diagSign2 (sy i) y.1, mem_closedBall_zero_iff.mpr (by rw [norm_diagSign2]; exact mem_closedBall_zero_iff.mp y.2)⟩
    rw [hGy_act i _ y_s, diagSign3Sphere_gnomonicS]
    have hx_box : ‖diagSign2 (sx i) (r_x i • x.1)‖ ≤ r_box i := by
      rw [norm_diagSign2, norm_smul, Real.norm_eq_abs, abs_of_pos (hrx_pos i)]
      nlinarith [mem_closedBall_zero_iff.mp x.2, norm_nonneg x.1, hrx_pos i, hrx_le i]
    have hy_box : ‖r_y i • diagSign2 (sy i) y.1‖ ≤ r_box i := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hry_pos i), norm_diagSign2]
      nlinarith [mem_closedBall_zero_iff.mp y.2, norm_nonneg y.1, hry_pos i, hry_le i]
    rw [hH₁_aligned i (diagSign2 (sx i) (r_x i • x.1)) (r_y i • diagSign2 (sy i) y.1) hx_box hy_box]
    have hxx : diagSign2 (sx i) (diagSign2 (sx i) (r_x i • x.1)) = r_x i • x.1 := diagSign2_self _ _
    have hyy : diagSign2 (sy i) (r_y i • diagSign2 (sy i) y.1) = r_y i • y.1 := by
      rw [map_smul, diagSign2_self]
    have hEqArg :
        R.loTube i (⟨diagSign2 (sx i) (diagSign2 (sx i) (r_x i • x.1)), mem_closedBall_zero_iff.mpr (by
            rw [norm_diagSign2]; linarith [hx_box, (hrbox_le i).trans (min_le_right _ _), T.hρ_le i])⟩,
          householder3Sphere northPoleU3 (T.θ_S i) (gnomonicN (diagSign2 (sy i) (r_y i • diagSign2 (sy i) y.1)))) =
        R.loTube i (⟨r_x i • x.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrx_pos i)]
            nlinarith [mem_closedBall_zero_iff.mp x.2, norm_nonneg x.1, hrx_pos i, hrx_lt1 i])⟩,
          householder3Sphere northPoleU3 (T.θ_S i) (gnomonicN (r_y i • y.1))) := by
      congr 1; exact Prod.ext (Subtype.ext hxx) (congrArg (fun v => householder3Sphere northPoleU3 (T.θ_S i) (gnomonicN v)) hyy)
    rw [hEqArg]
    exact hGx_act i x (householder3Sphere northPoleU3 (T.θ_S i) (gnomonicN (r_y i • y.1)))
  · -- (2) `tubes_inter_only_cap`!
    intro i k x y θ_S' θ_T' hEq
    let y_s : Metric.closedBall (0 : Euc 2) (3 / 2) :=
      ⟨diagSign2 (sy k) y.1, mem_closedBall_zero_iff.mpr (by rw [norm_diagSign2]; exact mem_closedBall_zero_iff.mp y.2)⟩
    simp only [H_tot, GlobalIsotopy.comp_apply] at hEq
    rw [hGy_act k _ y_s, ← hGx_act i x (householder3Sphere northPoleU3 (T.θ_S i) θ_S')] at hEq
    have hH₁_eq := (G_x.homeo 1).injective hEq
    have hLHS_Nx : R.loTube i (⟨r_x i • x.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrx_pos i)]
        nlinarith [mem_closedBall_zero_iff.mp x.2, norm_nonneg x.1, hrx_pos i, hrx_lt1 i])⟩,
        householder3Sphere northPoleU3 (T.θ_S i) θ_S') ∈ N_x i :=
      ⟨_, by
        change ‖r_x i • x.1‖ ≤ (3 / 2) * r_x i
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrx_pos i)]
        nlinarith [mem_closedBall_zero_iff.mp x.2, hrx_pos i], rfl⟩
    let y_k : Metric.closedBall (0 : Euc 2) 2 :=
      ⟨r_y k • diagSign2 (sy k) y.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hry_pos k), norm_diagSign2]
        nlinarith [mem_closedBall_zero_iff.mp y.2, norm_nonneg y.1, hry_pos k, hry_lt1 k])⟩
    have hy_le : ‖y_k.1‖ ≤ (3 / 2) * r_y k := by
      change ‖r_y k • diagSign2 (sy k) y.1‖ ≤ (3 / 2) * r_y k
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hry_pos k), norm_diagSign2]
      nlinarith [mem_closedBall_zero_iff.mp y.2, hry_pos k]
    have hRHS_Nx : H₁.homeo 1 (R.hiTube (T.perm k)
        (householder3Sphere southPoleU3 (T.θ_T k) (diagSign3Sphere (sx k) θ_T'), y_k)) ∈ N_x i := by
      rw [← hH₁_eq]; exact hLHS_Nx
    have hik : i = k := by
      by_contra hne
      exact (hry_prop k (householder3Sphere southPoleU3 (T.θ_T k) (diagSign3Sphere (sx k) θ_T')) y_k hy_le).1
        i hne hRHS_Nx
    subst hik
    have hnotFar : householder3Sphere southPoleU3 (T.θ_T i) (diagSign3Sphere (sx i) θ_T') ∉ S_far i :=
      fun hfar => (hry_prop i (householder3Sphere southPoleU3 (T.θ_T i) (diagSign3Sphere (sx i) θ_T')) y_k hy_le).2
        hfar hRHS_Nx
    have hθ_in := not_not.mp hnotFar
    rcases hθ_in with ⟨_, ⟨x', hx', hθ'_eq⟩, hθ_eq⟩
    rw [Metric.mem_ball, dist_zero_right] at hx'
    have hx'_box : ‖x'‖ ≤ r_box i := by linarith [hrbox_pos i]
    have hy_box : ‖r_y i • diagSign2 (sy i) y.1‖ ≤ r_box i := by
      change ‖y_k.1‖ ≤ r_box i; linarith [hy_le, hry_le i, hrbox_pos i]
    rw [← hθ_eq, ← hθ'_eq, hH₁_aligned i x' (r_y i • diagSign2 (sy i) y.1) hx'_box hy_box] at hH₁_eq
    rcases Prod.mk.inj (R.injective_loTube i hH₁_eq) with ⟨hfst, hsnd⟩
    have hx_eq : r_x i • x.1 = diagSign2 (sx i) x' := congrArg Subtype.val hfst
    have hθS_eq : θ_S' = gnomonicN (r_y i • y.1) := by
      have h1 := (householder3Sphere northPoleU3 (T.θ_S i)).injective hsnd
      simpa [map_smul, diagSign2_self] using h1
    have hx'_val : x' = r_x i • diagSign2 (sx i) x.1 := by
      have h1 := congrArg (diagSign2 (sx i)) hx_eq.symm
      rwa [diagSign2_self, map_smul] at h1
    have hθT_eq : θ_T' = gnomonicS (r_x i • x.1) := by
      have h1 := (householder3Sphere southPoleU3 (T.θ_T i)).injective hθ_eq
      rw [← hθ'_eq, hx'_val, ← map_smul, ← diagSign3Sphere_gnomonicS] at h1
      exact ((diagSign3Sphere (sx i)).injective h1).symm
    exact ⟨rfl, hθS_eq, hθT_eq⟩

private lemma norm_householder3Disk (u v : unitSphere 3) (z : unitDisk 3) :
    ‖(householder3Disk u v z).1‖ = ‖z.1‖ :=
  (householder3 u v).norm_map z.1

private lemma norm_diagSign3Disk (s : Bool) (z : unitDisk 3) :
    ‖(diagSign3Disk s z).1‖ = ‖z.1‖ := by
  change ‖mkEuc3 (diagSign2 s (horiz3 z.1)) (z.1 2)‖ = ‖z.1‖
  have hsq : ‖mkEuc3 (diagSign2 s (horiz3 z.1)) (z.1 2)‖ ^ 2 = ‖z.1‖ ^ 2 := by
    rw [norm_sq_mkEuc3, norm_diagSign2, ← norm_sq_euc3_split]
  nlinarith [norm_nonneg (mkEuc3 (diagSign2 s (horiz3 z.1)) (z.1 2)), norm_nonneg z.1]

private lemma norm_diagSign2Disk (s : Bool) (y : unitDisk 2) :
    ‖(diagSign2Disk s y).1‖ = ‖y.1‖ :=
  norm_diagSign2 s y.1

private def reparamModelH2Cap {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (θ_S : unitSphere 3) :
    ModelH2 ≃ₜ ModelH2 :=
  (modelH2ToDiskCap hr₁).trans
    (((Homeomorph.refl _).prodCongr (householder3Disk northPoleU3 θ_S)).trans
      (modelH2ToDiskCap hr₀).symm)

private lemma modelH2ToDiskCap_reparamModelH2Cap {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (θ_S : unitSphere 3) (q : ModelH2) :
    modelH2ToDiskCap hr₀ (reparamModelH2Cap hr₀ hr₁ θ_S q) =
      ((modelH2ToDiskCap hr₁ q).1, householder3Disk northPoleU3 θ_S (modelH2ToDiskCap hr₁ q).2) := by
  dsimp only [reparamModelH2Cap]
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, (modelH2ToDiskCap hr₀).apply_symm_apply]
  rfl

private lemma reparamModelH2Cap_mem_ModelA2 {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (θ_S : unitSphere 3) (q : ModelH2) :
    (reparamModelH2Cap hr₀ hr₁ θ_S q).1 ∈ ModelA2 ↔ q.1 ∈ ModelA2 := by
  rw [← modelH2ToDiskCap_mem_ModelA2 hr₀, ← modelH2ToDiskCap_mem_ModelA2 hr₁,
    modelH2ToDiskCap_reparamModelH2Cap]

private lemma reparamModelH2Cap_mem_ModelBelt2 {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (θ_S : unitSphere 3) (q : ModelH2) :
    (reparamModelH2Cap hr₀ hr₁ θ_S q).1 ∈ ModelBelt2 ↔ q.1 ∈ ModelBelt2 := by
  rw [← modelH2ToDiskCap_mem_ModelBelt2 hr₀, ← modelH2ToDiskCap_mem_ModelBelt2 hr₁,
    modelH2ToDiskCap_reparamModelH2Cap]
  change (householder3Disk northPoleU3 θ_S (modelH2ToDiskCap hr₁ q).2).1 ∈ unitSphere 3 ↔ _
  simp only [unitSphere, mem_sphere_zero_iff_norm, norm_householder3Disk]

private def reparamModelH3Cap {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (sx sy : Bool) (θ_T : unitSphere 3) :
    ModelH3 ≃ₜ ModelH3 :=
  (modelH3ToDiskCap hr₁).trans
    ((((diagSign3Disk sx).trans (householder3Disk southPoleU3 θ_T)).prodCongr
        (diagSign2Disk sy)).trans
      (modelH3ToDiskCap hr₀).symm)

private lemma modelH3ToDiskCap_reparamModelH3Cap {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (sx sy : Bool) (θ_T : unitSphere 3) (q : ModelH3) :
    modelH3ToDiskCap hr₀ (reparamModelH3Cap hr₀ hr₁ sx sy θ_T q) =
      (householder3Disk southPoleU3 θ_T (diagSign3Disk sx (modelH3ToDiskCap hr₁ q).1),
       diagSign2Disk sy (modelH3ToDiskCap hr₁ q).2) := by
  dsimp only [reparamModelH3Cap]
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, (modelH3ToDiskCap hr₀).apply_symm_apply]
  rfl

private lemma reparamModelH3Cap_mem_ModelAttach3 {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (sx sy : Bool) (θ_T : unitSphere 3) (q : ModelH3) :
    (reparamModelH3Cap hr₀ hr₁ sx sy θ_T q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelAttach3 := by
  rw [← modelH3ToDiskCap_mem_ModelAttach3 hr₀, ← modelH3ToDiskCap_mem_ModelAttach3 hr₁,
    modelH3ToDiskCap_reparamModelH3Cap]
  change (householder3Disk southPoleU3 θ_T (diagSign3Disk sx (modelH3ToDiskCap hr₁ q).1)).1 ∈ unitSphere 3 ↔ _
  simp only [unitSphere, mem_sphere_zero_iff_norm, norm_householder3Disk, norm_diagSign3Disk]

private lemma reparamModelH3Cap_mem_ModelBelt3 {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (sx sy : Bool) (θ_T : unitSphere 3) (q : ModelH3) :
    (reparamModelH3Cap hr₀ hr₁ sx sy θ_T q).1 ∈ ModelBelt3 ↔ q.1 ∈ ModelBelt3 := by
  rw [← modelH3ToDiskCap_mem_ModelBelt3 hr₀, ← modelH3ToDiskCap_mem_ModelBelt3 hr₁,
    modelH3ToDiskCap_reparamModelH3Cap]
  change (diagSign2Disk sy (modelH3ToDiskCap hr₁ q).2).1 ∈ unitSphere 2 ↔ _
  simp only [unitSphere, mem_sphere_zero_iff_norm, norm_diagSign2Disk]

private def restrictModelH3ToBelt3 (e : ModelH3 ≃ₜ ModelH3)
    (hB : ∀ q : ModelH3, (e q).1 ∈ ModelBelt3 ↔ q.1 ∈ ModelBelt3) :
    ModelBelt3 ≃ₜ ModelBelt3 where
  toFun := fun q => ⟨(e ⟨q.1, q.2.1⟩).1, (hB ⟨q.1, q.2.1⟩).mpr q.2⟩
  invFun := fun q => ⟨(e.symm ⟨q.1, q.2.1⟩).1, by
    have h := (hB (e.symm ⟨q.1, q.2.1⟩)).mp
    rw [e.apply_symm_apply] at h; exact h q.2⟩
  left_inv := fun q => Subtype.ext (congrArg (Subtype.val : ModelH3 → _) (e.symm_apply_apply ⟨q.1, q.2.1⟩))
  right_inv := fun q => Subtype.ext (congrArg (Subtype.val : ModelH3 → _) (e.apply_symm_apply ⟨q.1, q.2.1⟩))
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtype_val.comp (e.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val (fun q => q.2.1)))) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtype_val.comp (e.symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val (fun q => q.2.1)))) _

private lemma restrictModelH3ToBelt3_symm_val (e : ModelH3 ≃ₜ ModelH3)
    (hB : ∀ q : ModelH3, (e q).1 ∈ ModelBelt3 ↔ q.1 ∈ ModelBelt3) (q : ModelBelt3) :
    (e ⟨((restrictModelH3ToBelt3 e hB).symm q).1, ((restrictModelH3ToBelt3 e hB).symm q).2.1⟩).1 = q.1 :=
  congrArg (Subtype.val : ModelBelt3 → _) ((restrictModelH3ToBelt3 e hB).apply_symm_apply q)

set_option maxHeartbeats 800000 in
/-- **HEADLINE STEP 5 THEOREM (`product_of_regular23_and_openFix_geomTransverse_5d`)**:
Purely topological 5D 2/3-handle alignment & cancellation directly from:
- `R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ` (Steps 1–2 regular 2/3-handle cobordism with
  split middle collar `R.C` + `R.U_bot`),
- `T : LocalC1TransversePairData R` (local `C¹` transverse transition charts near `{T.p i}` on `M_mid`),
- ANY **PURELY TOPOLOGICAL** `F : GlobalIsotopy M_mid` fixing an open neighborhood `U_fix ⊇ Set.range T.p`
  pointwise and achieving core geometric transversality
  `((F.homeo 1) '' T_core j) ∩ S_core i = if T.perm i = j then {T.p i} else ∅` (the exact output of
  `BKKPR20_Step34_CliffordDualsAndDET5D.exists_geometric_transverse_isotopy_from_DET_statement`!).

Returns a global product homeomorphism **`e : W ≃ₜ M₀ × unitInterval`** fixing the bottom boundary
`M₀ × {0}` pointwise — with **ZERO smooth structure on any collar-twisted 5-manifold `W'`** and
**ZERO quotient spaces**! -/
theorem product_of_regular23_and_openFix_geomTransverse_5d
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    [DecidableEq κ]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (T : LocalC1TransversePairData R)
    (U_fix : Set M_mid) (hU_open : IsOpen U_fix) (hp_sub : Set.range T.p ⊆ U_fix)
    (F : GlobalIsotopy M_mid) (hF_fix : ∀ t m, m ∈ U_fix → F.homeo t m = m)
    (hGeom : ∀ i j,
      ((F.homeo 1) '' Set.range (fun θ : unitSphere 3 => R.hiTube j (θ, ⟨0, by simp⟩))) ∩
        Set.range (fun θ : unitSphere 3 => R.loTube i (⟨0, by simp⟩, θ)) =
      if T.perm i = j then {T.p i} else ∅) :
    ∃ e : W ≃ₜ M₀ × unitInterval,
      ∀ m : M₀, e (R.lo.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1.1 = (m, 0) := by
  classical
  -- Step 1: Construct the 4-isotopy aligned composition `H_tot`, cap radii `r_x, r_y`, and signs `sx, sy`.
  obtain ⟨H_tot, r_x, r_y, sx, sy, hrx_pos, hry_pos, hCap, hInter⟩ :=
    exists_aligned_isotopy_and_radii_4d R T U_fix hU_open hp_sub F hF_fix hGeom
  -- Step 2: Lower model reparametrizations `e2 i : ModelH2 ≃ₜ ModelH2` (`(e2 i).symm = e2_inv i`).
  let e2_inv : ι → ModelH2 ≃ₜ ModelH2 := fun i =>
    reparamModelH2Cap (R.lo_r₀_pos i) (hry_pos i) (T.θ_S i)
  let e2 : ι → ModelH2 ≃ₜ ModelH2 := fun i => (e2_inv i).symm
  have hA2_inv : ∀ i (q : ModelH2), (e2_inv i q).1 ∈ ModelA2 ↔ q.1 ∈ ModelA2 := fun i q =>
    reparamModelH2Cap_mem_ModelA2 (R.lo_r₀_pos i) (hry_pos i) (T.θ_S i) q
  have hB2_inv : ∀ i (q : ModelH2), (e2_inv i q).1 ∈ ModelBelt2 ↔ q.1 ∈ ModelBelt2 := fun i q =>
    reparamModelH2Cap_mem_ModelBelt2 (R.lo_r₀_pos i) (hry_pos i) (T.θ_S i) q
  have hA2 : ∀ i (q : ModelH2), (e2 i q).1 ∈ ModelA2 ↔ q.1 ∈ ModelA2 := fun i q => by
    have h := hA2_inv i (e2 i q); dsimp only [e2] at h; rw [(e2_inv i).apply_symm_apply] at h; exact h.symm
  have hB2 : ∀ i (q : ModelH2), (e2 i q).1 ∈ ModelBelt2 ↔ q.1 ∈ ModelBelt2 := fun i q => by
    have h := hB2_inv i (e2 i q); dsimp only [e2] at h; rw [(e2_inv i).apply_symm_apply] at h; exact h.symm
  let lo' : Lower2HandleCobordism5D R.C.lower M₀ M_mid ι := R.lo.reparamH2 e2 hA2 hB2
  -- Step 3: Upper in-place twisted collar absorption + model reparametrizations `e3 j : ModelH3 ≃ₜ ModelH3`.
  let eAbs : (R.C.collar ∪ R.C.upper : Set W) ≃ₜ R.C.upper := inPlaceCollarAbsorbHomeo R.C R.U_bot H_tot
  let hi_abs : Upper3HandleCobordism5D (R.C.collar ∪ R.C.upper : Set W) M_mid M₁ κ :=
    R.hi.absorbTwistedCollar R.C R.U_bot H_tot
  let e3_inv : κ → ModelH3 ≃ₜ ModelH3 := fun j =>
    reparamModelH3Cap (R.hi_r₀_pos j) (hrx_pos (T.perm.symm j))
      (sx (T.perm.symm j)) (sy (T.perm.symm j)) (T.θ_T (T.perm.symm j))
  let e3 : κ → ModelH3 ≃ₜ ModelH3 := fun j => (e3_inv j).symm
  have hA3_inv : ∀ j (q : ModelH3), (e3_inv j q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelAttach3 := fun j q =>
    reparamModelH3Cap_mem_ModelAttach3 (R.hi_r₀_pos j) (hrx_pos (T.perm.symm j))
      (sx (T.perm.symm j)) (sy (T.perm.symm j)) (T.θ_T (T.perm.symm j)) q
  have hB3_inv : ∀ j (q : ModelH3), (e3_inv j q).1 ∈ ModelBelt3 ↔ q.1 ∈ ModelBelt3 := fun j q =>
    reparamModelH3Cap_mem_ModelBelt3 (R.hi_r₀_pos j) (hrx_pos (T.perm.symm j))
      (sx (T.perm.symm j)) (sy (T.perm.symm j)) (T.θ_T (T.perm.symm j)) q
  have hA3 : ∀ j (q : ModelH3), (e3 j q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelAttach3 := fun j q => by
    have h := hA3_inv j (e3 j q); dsimp only [e3] at h; rw [(e3_inv j).apply_symm_apply] at h; exact h.symm
  let hi' : Upper3HandleCobordism5D (R.C.collar ∪ R.C.upper : Set W) M_mid M₁ κ := hi_abs.reparamH3 e3 hA3
  -- Step 4: Reparametrized `loFlow'`, `hiBelt3'`, `hiFlow'`.
  have hLoDomEq :
      ((⋃ i, (fun q : ModelA2 => (lo'.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) =
      ((⋃ i, (fun q : ModelA2 => (R.lo.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) := by
    ext m₀; simp only [mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨i, q, hqNotB, hqm⟩
      refine ⟨i, ⟨(e2_inv i ⟨q.1, q.2.1⟩).1, (hA2_inv i ⟨q.1, q.2.1⟩).mpr q.2⟩,
        mt (hB2_inv i ⟨q.1, q.2.1⟩).mp hqNotB, hqm⟩
    · rintro ⟨i, q, hqNotB, hqm⟩
      let q' : ModelA2 := ⟨(e2 i ⟨q.1, q.2.1⟩).1, (hA2 i ⟨q.1, q.2.1⟩).mpr q.2⟩
      have hq'NotB : q'.1 ∉ ModelBelt2 := mt (hB2 i ⟨q.1, q.2.1⟩).mp hqNotB
      have hinv : (⟨(e2_inv i ⟨q'.1, q'.2.1⟩).1, (hA2_inv i ⟨q'.1, q'.2.1⟩).mpr q'.2⟩ : ModelA2) = q :=
        Subtype.ext (congrArg (Subtype.val : ModelH2 → _) ((e2_inv i).apply_symm_apply ⟨q.1, q.2.1⟩))
      refine ⟨i, q', hq'NotB, ?_⟩
      change (R.lo.attach2 i ⟨(e2_inv i ⟨q'.1, q'.2.1⟩).1, _⟩).1 = m₀
      rwa [hinv]
  have hLoCodEq :
      ((⋃ i, R.lo.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid) =
      ((⋃ i, lo'.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid) := by
    ext m; simp only [mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨i, q, hqNotA, hqm⟩
      let q' : ModelBelt2 := ⟨(e2 i ⟨q.1, q.2.1⟩).1, (hB2 i ⟨q.1, q.2.1⟩).mpr q.2⟩
      have hq'NotA : q'.1 ∉ ModelA2 := mt (hA2 i ⟨q.1, q.2.1⟩).mp hqNotA
      have hinv : (⟨(e2_inv i ⟨q'.1, q'.2.1⟩).1, (hB2_inv i ⟨q'.1, q'.2.1⟩).mpr q'.2⟩ : ModelBelt2) = q :=
        Subtype.ext (congrArg (Subtype.val : ModelH2 → _) ((e2_inv i).apply_symm_apply ⟨q.1, q.2.1⟩))
      refine ⟨i, q', hq'NotA, ?_⟩
      change R.lo.belt2 i ⟨(e2_inv i ⟨q'.1, q'.2.1⟩).1, _⟩ = m
      rwa [hinv]
    · rintro ⟨i, q, hqNotA, hqm⟩
      refine ⟨i, ⟨(e2_inv i ⟨q.1, q.2.1⟩).1, (hB2_inv i ⟨q.1, q.2.1⟩).mpr q.2⟩,
        mt (hA2_inv i ⟨q.1, q.2.1⟩).mp hqNotA, hqm⟩
  let loFlow' := (Homeomorph.setCongr hLoDomEq).trans (R.loFlow.trans (Homeomorph.setCongr hLoCodEq))
  let e3B_homeo : ∀ j, ModelBelt3 ≃ₜ ModelBelt3 := fun j =>
    restrictModelH3ToBelt3 (e3_inv j) (hB3_inv j)
  let hiBelt3' : κ → ModelBelt3 → M₁ := fun j q => R.hiBelt3 j (e3B_homeo j q)
  have hHiBelt3_range : ∀ j, Set.range (hiBelt3' j) = Set.range (R.hiBelt3 j) := fun j => by
    ext m₁; constructor
    · rintro ⟨q, rfl⟩; exact ⟨e3B_homeo j q, rfl⟩
    · rintro ⟨q, rfl⟩; exact ⟨(e3B_homeo j).symm q, by simp [hiBelt3']⟩
  have hHiDom_iff : ∀ m : M_mid,
      m ∈ ((⋃ j, (fun q : ModelAttach3 => (hi'.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) ↔
      (H_tot.homeo 1).symm m ∈
        ((⋃ j, (fun q : ModelAttach3 => (R.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) := by
    intro m; simp only [mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hqNotB, hqm⟩
      refine ⟨j, ⟨(e3_inv j ⟨q.1, q.2.1⟩).1, (hA3_inv j ⟨q.1, q.2.1⟩).mpr q.2⟩,
        mt (hB3_inv j ⟨q.1, q.2.1⟩).mp hqNotB, ?_⟩
      rw [(H_tot.homeo 1).eq_symm_apply]; exact hqm
    · rintro ⟨j, q, hqNotB, hqm⟩
      let q' : ModelAttach3 := ⟨(e3 j ⟨q.1, q.2.1⟩).1, (hA3 j ⟨q.1, q.2.1⟩).mpr q.2⟩
      have hq'NotB : q'.1 ∉ ModelBelt3 := by
        intro hB; apply hqNotB
        have h := (hB3_inv j ⟨q'.1, q'.2.1⟩).mpr hB
        have heq : (e3_inv j ⟨q'.1, q'.2.1⟩).1 = q.1 :=
          congrArg (Subtype.val : ModelH3 → _) ((e3_inv j).apply_symm_apply ⟨q.1, q.2.1⟩)
        rwa [heq] at h
      have hinv : (⟨(e3_inv j ⟨q'.1, q'.2.1⟩).1, (hA3_inv j ⟨q'.1, q'.2.1⟩).mpr q'.2⟩ : ModelAttach3) = q :=
        Subtype.ext (congrArg (Subtype.val : ModelH3 → _) ((e3_inv j).apply_symm_apply ⟨q.1, q.2.1⟩))
      refine ⟨j, q', hq'NotB, ?_⟩
      change H_tot.homeo 1 (R.hi.attach3 j ⟨(e3_inv j ⟨q'.1, q'.2.1⟩).1, _⟩).1 = m
      rw [hinv, hqm, (H_tot.homeo 1).apply_symm_apply]
  have hHiCodEq :
      ((⋃ j, R.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) =
      ((⋃ j, hiBelt3' j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) := by
    ext m₁; simp only [mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hqNotA, hqm⟩
      let q' : ModelBelt3 := (e3B_homeo j).symm q
      have hq'NotA : q'.1 ∉ ModelAttach3 := fun hA => hqNotA (by
        have h := (hA3_inv j ⟨q'.1, q'.2.1⟩).mpr hA
        have heq : (e3_inv j ⟨q'.1, q'.2.1⟩).1 = q.1 :=
          restrictModelH3ToBelt3_symm_val (e3_inv j) (hB3_inv j) q
        rwa [heq] at h)
      refine ⟨j, q', hq'NotA, ?_⟩
      dsimp only [hiBelt3', q']; rw [(e3B_homeo j).apply_symm_apply]; exact hqm
    · rintro ⟨j, q, hqNotA, hqm⟩
      refine ⟨j, e3B_homeo j q, mt (hA3_inv j ⟨q.1, q.2.1⟩).mp hqNotA, hqm⟩
  let hiDomTwist :
      ((⋃ j, (fun q : ModelAttach3 => (hi'.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) ≃ₜ
      ((⋃ j, (fun q : ModelAttach3 => (R.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) :=
    { toFun := fun m => ⟨(H_tot.homeo 1).symm m.1, (hHiDom_iff m.1).mp m.2⟩
      invFun := fun m => ⟨H_tot.homeo 1 m.1, (hHiDom_iff (H_tot.homeo 1 m.1)).mpr (by
        rw [(H_tot.homeo 1).symm_apply_apply]; exact m.2)⟩
      left_inv := fun m => Subtype.ext ((H_tot.homeo 1).apply_symm_apply m.1)
      right_inv := fun m => Subtype.ext ((H_tot.homeo 1).symm_apply_apply m.1)
      continuous_toFun := Continuous.subtype_mk ((H_tot.homeo 1).symm.continuous.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk ((H_tot.homeo 1).continuous.comp continuous_subtype_val) _ }
  let hiFlow' := hiDomTwist.trans (R.hiFlow.trans (Homeomorph.setCongr hHiCodEq))
  -- Step 5: Extended `3/2`-tubes `loBeltExt` and `hiAttExt`.
  let loBeltExt : ι → (Metric.closedBall (0 : Euc 2) (3 / 2) × unitSphere 3) → M_mid := fun i p =>
    R.loTube i (⟨p.1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp p.1.2])⟩,
      householder3Sphere northPoleU3 (T.θ_S i) p.2)
  let hiAttExt : ι → (unitSphere 3 × Metric.closedBall (0 : Euc 2) (3 / 2)) → M_mid := fun i p =>
    H_tot.homeo 1 (R.hiTube (T.perm i)
      (householder3Sphere southPoleU3 (T.θ_T i) (diagSign3Sphere (sx i) p.1),
       ⟨diagSign2 (sy i) p.2.1, mem_closedBall_zero_iff.mpr (by
         rw [norm_diagSign2]; linarith [mem_closedBall_zero_iff.mp p.2.2])⟩))
  -- Step 6: Assemble `AlignedCap23Data` and invoke `product_of_alignedCap23Data_5d`!
  let A : AlignedCap23Data W M₀ M_mid M₁ ι κ :=
    { W_lo := R.C.lower
      W_hi := R.C.collar ∪ R.C.upper
      isClosed_W_lo := R.C.isClosed_lower
      isClosed_W_hi := R.C.isClosed_collar.union R.C.isClosed_upper
      cover_W := by rw [← Set.union_assoc]; exact R.C.cover
      lo := lo'
      hi := hi'
      mid_agree := fun m =>
        (R.lo_top_eq m).trans (R.hi.absorbTwistedCollar_botEmb R.C R.U_bot R.hi_bot_eq H_tot m).symm
      inter_lo_hi := fun w hwL hwH => by
        rcases hwH with hwC | hwU
        · let p := R.C.collarHomeo ⟨w, hwC⟩
          have hp2 : p.2 = 0 := (R.C.inter_lower_collar ⟨w, hwC⟩).mp hwL
          have hp_eq : p = (p.1, 0) := Prod.ext rfl hp2
          refine ⟨p.1, ?_⟩
          rw [show (lo'.topEmb p.1).1 = (R.C.collarHomeo.symm (p.1, 0)).1 from R.lo_top_eq p.1, ← hp_eq]
          exact (congrArg Subtype.val (R.C.collarHomeo.symm_apply_apply ⟨w, hwC⟩)).symm
        · exact False.elim (Set.disjoint_left.mp R.C.disjoint_lower_upper hwL hwU)
      topEmb_inj := fun m₁ m₂ hE => by
        have h1 : (R.C.collarHomeo.symm (m₁, 0)).1 = (R.C.collarHomeo.symm (m₂, 0)).1 := by
          rw [← R.lo_top_eq m₁, ← R.lo_top_eq m₂]; exact congrArg Subtype.val hE
        exact congrArg Prod.fst (R.C.collarHomeo.symm.injective (Subtype.ext h1))
      botEmb_inj := fun m₁ m₂ hE => by
        have h1 : (R.C.collarHomeo.symm (m₁, 0)).1 = (R.C.collarHomeo.symm (m₂, 0)).1 := by
          rw [← R.hi.absorbTwistedCollar_botEmb R.C R.U_bot R.hi_bot_eq H_tot m₁,
              ← R.hi.absorbTwistedCollar_botEmb R.C R.U_bot R.hi_bot_eq H_tot m₂]
          exact congrArg Subtype.val hE
        exact congrArg Prod.fst (R.C.collarHomeo.symm.injective (Subtype.ext h1))
      perm := T.perm
      r_x := r_x
      r_y := r_y
      r_x_pos := hrx_pos
      r_y_pos := hry_pos
      loBeltExt := loBeltExt
      continuous_loBeltExt := fun i =>
        (R.continuous_loTube i).comp
          (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
            ((householder3Sphere northPoleU3 (T.θ_S i)).continuous.comp continuous_snd))
      injective_loBeltExt := fun i p₁ p₂ hE => by
        rcases Prod.mk.inj (R.injective_loTube i hE) with ⟨hfst, hsnd⟩
        exact Prod.ext
          (Subtype.ext (congrArg (Subtype.val : Metric.closedBall (0 : Euc 2) 2 → Euc 2) hfst))
          ((householder3Sphere northPoleU3 (T.θ_S i)).injective hsnd)
      disjoint_loBeltExt := fun i k hne =>
        (R.disjoint_loTube hne).mono (fun _ ⟨p, hp⟩ => hp ▸ ⟨_, rfl⟩) (fun _ ⟨p, hp⟩ => hp ▸ ⟨_, rfl⟩)
      locallyFinite_loBeltExt := R.locallyFinite_loTube.subset fun i _ ⟨p, hp⟩ => hp ▸ ⟨_, rfl⟩
      loBelt_eq := fun i q => by
        change R.lo.belt2 i ⟨(e2_inv i ⟨q.1, q.2.1⟩).1, _⟩ = _
        rw [R.loBelt_eq_loTube]
        dsimp only [loBeltExt]
        have heq : modelH2ToDiskCap (R.lo_r₀_pos i) (e2_inv i ⟨q.1, q.2.1⟩) =
            ((modelH2ToDiskCap (hry_pos i) ⟨q.1, q.2.1⟩).1,
             householder3Disk northPoleU3 (T.θ_S i) (modelH2ToDiskCap (hry_pos i) ⟨q.1, q.2.1⟩).2) :=
          modelH2ToDiskCap_reparamModelH2Cap (R.lo_r₀_pos i) (hry_pos i) (T.θ_S i) ⟨q.1, q.2.1⟩
        let θS0 : unitSphere 3 := ⟨(modelH2ToDiskCap (hry_pos i) ⟨q.1, q.2.1⟩).2.1,
          (modelH2ToDiskCap_mem_ModelBelt2 (hry_pos i) ⟨q.1, q.2.1⟩).mpr q.2⟩
        have h1 : (modelH2ToDiskCap (R.lo_r₀_pos i) (e2_inv i ⟨q.1, q.2.1⟩)).1.1 =
            (modelH2ToDiskCap (hry_pos i) ⟨q.1, q.2.1⟩).1.1 := by
          have h1a := congrArg (fun p : unitDisk 2 × unitDisk 3 => p.1.1) heq
          exact h1a
        have h2 : (modelH2ToDiskCap (R.lo_r₀_pos i) (e2_inv i ⟨q.1, q.2.1⟩)).2.1 =
            (householder3Sphere northPoleU3 (T.θ_S i) θS0).1 := by
          have h2a := congrArg (fun p : unitDisk 2 × unitDisk 3 => p.2.1) heq
          exact h2a.trans (householder3Disk_apply_sphere northPoleU3 (T.θ_S i) θS0)
        exact congrArg (R.loTube i) (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
      hiAttExt := hiAttExt
      continuous_hiAttExt := fun i =>
        (H_tot.homeo 1).continuous.comp ((R.continuous_hiTube (T.perm i)).comp
          (((householder3Sphere southPoleU3 (T.θ_T i)).continuous.comp
              ((diagSign3Sphere (sx i)).continuous.comp continuous_fst)).prodMk
            (((diagSign2 (sy i)).continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))
      injective_hiAttExt := fun i p₁ p₂ hE => by
        rcases Prod.mk.inj (R.injective_hiTube (T.perm i) ((H_tot.homeo 1).injective hE)) with ⟨hfst, hsnd⟩
        exact Prod.ext
          ((diagSign3Sphere (sx i)).injective ((householder3Sphere southPoleU3 (T.θ_T i)).injective hfst))
          (Subtype.ext ((diagSign2 (sy i)).injective
            (congrArg (Subtype.val : Metric.closedBall (0 : Euc 2) 2 → Euc 2) hsnd)))
      disjoint_hiAttExt := fun i k hne => by
        have hperm : T.perm i ≠ T.perm k := fun h => hne (T.perm.injective h)
        have hdisj := Set.disjoint_image_of_injective (H_tot.homeo 1).injective (R.disjoint_hiTube hperm)
        exact hdisj.mono (fun _ ⟨p, hp⟩ => hp ▸ ⟨_, ⟨_, rfl⟩, rfl⟩) (fun _ ⟨p, hp⟩ => hp ▸ ⟨_, ⟨_, rfl⟩, rfl⟩)
      locallyFinite_hiAttExt := by
        intro m
        obtain ⟨V, hVnhds, hVfin⟩ := R.locallyFinite_hiTube ((H_tot.homeo 1).symm m)
        refine ⟨(H_tot.homeo 1).symm ⁻¹' V,
          (H_tot.homeo 1).symm.continuous.continuousAt.preimage_mem_nhds hVnhds, ?_⟩
        have hfin_pre : {i : ι | T.perm i ∈ {j : κ | (Set.range (R.hiTube j) ∩ V).Nonempty}}.Finite :=
          hVfin.preimage T.perm.injective.injOn
        refine hfin_pre.subset fun i hmem => ?_
        rcases hmem with ⟨z, ⟨p, rfl⟩, hzV⟩
        change (Set.range (R.hiTube (T.perm i)) ∩ V).Nonempty
        let q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 :=
          (householder3Sphere southPoleU3 (T.θ_T i) (diagSign3Sphere (sx i) p.1),
           ⟨diagSign2 (sy i) p.2.1, mem_closedBall_zero_iff.mpr (by
             rw [norm_diagSign2]; linarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
        refine ⟨R.hiTube (T.perm i) q, ⟨q, rfl⟩, ?_⟩
        change (H_tot.homeo 1).symm (H_tot.homeo 1 (R.hiTube (T.perm i) q)) ∈ V at hzV
        rwa [(H_tot.homeo 1).symm_apply_apply] at hzV
      hiAtt_eq := fun i q => by
        change H_tot.homeo 1 (R.hi.attach3 (T.perm i) ⟨(e3_inv (T.perm i) ⟨q.1, q.2.1⟩).1, _⟩).1 = _
        rw [R.hiAtt_eq_hiTube]
        dsimp only [hiAttExt]
        have heq : modelH3ToDiskCap (R.hi_r₀_pos (T.perm i)) (e3_inv (T.perm i) ⟨q.1, q.2.1⟩) =
            (householder3Disk southPoleU3 (T.θ_T i) (diagSign3Disk (sx i) (modelH3ToDiskCap (hrx_pos i) ⟨q.1, q.2.1⟩).1),
             diagSign2Disk (sy i) (modelH3ToDiskCap (hrx_pos i) ⟨q.1, q.2.1⟩).2) := by
          dsimp only [e3_inv]
          rw [modelH3ToDiskCap_reparamModelH3Cap]
          have hsym : T.perm.symm (T.perm i) = i := T.perm.symm_apply_apply i
          generalize h : T.perm.symm (T.perm i) = i'
          rw [hsym] at h; subst h; rfl
        let θT0 : unitSphere 3 := ⟨(modelH3ToDiskCap (hrx_pos i) ⟨q.1, q.2.1⟩).1.1,
          (modelH3ToDiskCap_mem_ModelAttach3 (hrx_pos i) ⟨q.1, q.2.1⟩).mpr q.2⟩
        have hd : diagSign3Disk (sx i) (modelH3ToDiskCap (hrx_pos i) ⟨q.1, q.2.1⟩).1 =
            ⟨(diagSign3Sphere (sx i) θT0).1, Metric.sphere_subset_closedBall (diagSign3Sphere (sx i) θT0).2⟩ :=
          Subtype.ext rfl
        have h1 : (modelH3ToDiskCap (R.hi_r₀_pos (T.perm i)) (e3_inv (T.perm i) ⟨q.1, q.2.1⟩)).1.1 =
            (householder3Sphere southPoleU3 (T.θ_T i) (diagSign3Sphere (sx i) θT0)).1 := by
          have h1a := congrArg (fun p : unitDisk 3 × unitDisk 2 => p.1.1) heq
          dsimp only at h1a
          rw [hd] at h1a
          exact h1a.trans (householder3Disk_apply_sphere southPoleU3 (T.θ_T i) (diagSign3Sphere (sx i) θT0))
        have h2 : (modelH3ToDiskCap (R.hi_r₀_pos (T.perm i)) (e3_inv (T.perm i) ⟨q.1, q.2.1⟩)).2.1 =
            diagSign2 (sy i) (modelH3ToDiskCap (hrx_pos i) ⟨q.1, q.2.1⟩).2.1 :=
          congrArg (fun p : unitDisk 3 × unitDisk 2 => p.2.1) heq
        exact congrArg (fun z => H_tot.homeo 1 (R.hiTube (T.perm i) z))
          (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
      cap_agree := hCap
      tubes_inter_only_cap := fun i k x θ_S θ_T y hEq => by
        obtain ⟨hik, hS, hT⟩ := hInter i k x y θ_S θ_T hEq
        subst hik; exact ⟨rfl, hS, hT⟩
      loFlow := loFlow'
      loFlow_collar := fun m => R.loFlow_collar ⟨m.1, hLoDomEq ▸ m.2⟩
      loFlow_corner := fun i q hB hm =>
        R.loFlow_corner i ⟨(e2_inv i ⟨q.1, q.2.1⟩).1, (hA2_inv i ⟨q.1, q.2.1⟩).mpr q.2⟩
          ((hB2_inv i ⟨q.1, q.2.1⟩).mpr hB) (hLoDomEq ▸ hm)
      lo_inter_collar_H2 := fun i m t q hEq => by
        obtain ⟨hA', ht, hm⟩ := R.lo_inter_collar_H2 i m t (e2_inv i q) hEq
        have hA : q.1 ∈ ModelA2 := (hA2_inv i q).mp hA'
        exact ⟨hA, ht, hm⟩
      lo_inter_top_collar := fun m₀ t m hEq => by
        obtain ⟨ht, hm₀, hm⟩ := R.lo_inter_top_collar m₀ t m hEq
        exact ⟨ht, hLoDomEq.symm ▸ hm₀, hm⟩
      lo_inter_top_H2 := fun i m q hEq => by
        obtain ⟨hB', hm⟩ := R.lo_inter_top_H2 i m (e2_inv i q) hEq
        have hB : q.1 ∈ ModelBelt2 := (hB2_inv i q).mp hB'
        exact ⟨hB, hm⟩
      hiBelt3 := hiBelt3'
      continuous_hiBelt3 := fun j => (R.continuous_hiBelt3 j).comp (e3B_homeo j).continuous
      injective_hiBelt3 := fun j => (R.injective_hiBelt3 j).comp (e3B_homeo j).injective
      disjoint_hiBelt3 := fun j₁ j₂ hne => by
        change Disjoint (Set.range (hiBelt3' j₁)) (Set.range (hiBelt3' j₂))
        rw [hHiBelt3_range j₁, hHiBelt3_range j₂]; exact R.disjoint_hiBelt3 hne
      locallyFinite_hiBelt3 := by
        have hEq : (fun j => Set.range (hiBelt3' j)) = (fun j => Set.range (R.hiBelt3 j)) :=
          funext hHiBelt3_range
        rw [hEq]; exact R.locallyFinite_hiBelt3
      hiBelt3_collar := fun j q => by
        change eAbs.symm (R.hi.collarHiHomeo.symm (R.hiBelt3 j (e3B_homeo j q), 0)).1 =
          eAbs.symm ((R.hi.h3Chart j).symm (e3_inv j ⟨q.1, q.2.1⟩)).1
        exact congrArg eAbs.symm (R.hiBelt3_collar j (e3B_homeo j q))
      hiFlow := hiFlow'
      hiFlow_collar := fun m => by
        change eAbs.symm (R.hi.collarHiHomeo.symm ((R.hiFlow (hiDomTwist m)).1, 0)).1 =
          eAbs.symm (R.hi.botEmb ((H_tot.homeo 1).symm m.1))
        exact congrArg eAbs.symm (R.hiFlow_collar (hiDomTwist m))
      hiFlow_corner := fun j q hB hm => by
        change (R.hiFlow ⟨(H_tot.homeo 1).symm (H_tot.homeo 1 (R.hi.attach3 j ⟨(e3_inv j ⟨q.1, q.2.1⟩).1, _⟩).1), _⟩).1 =
          R.hiBelt3 j (e3B_homeo j ⟨q.1, hB⟩)
        have hsub : (⟨(H_tot.homeo 1).symm (H_tot.homeo 1 (R.hi.attach3 j ⟨(e3_inv j ⟨q.1, q.2.1⟩).1, (hA3_inv j ⟨q.1, q.2.1⟩).mpr q.2⟩).1),
            (hHiDom_iff _).mp hm⟩ :
            ((⋃ k, (fun r : ModelAttach3 => (R.hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ : Set M_mid)) =
          ⟨(R.hi.attach3 j ⟨(e3_inv j ⟨q.1, q.2.1⟩).1, (hA3_inv j ⟨q.1, q.2.1⟩).mpr q.2⟩).1, by
            have h := (hHiDom_iff _).mp hm
            change (H_tot.homeo 1).symm (H_tot.homeo 1
              (R.hi.attach3 j ⟨(e3_inv j ⟨q.1, q.2.1⟩).1, (hA3_inv j ⟨q.1, q.2.1⟩).mpr q.2⟩).1) ∈ _ at h
            rwa [(H_tot.homeo 1).symm_apply_apply] at h⟩ :=
          Subtype.ext ((H_tot.homeo 1).symm_apply_apply _)
        rw [hsub]
        exact R.hiFlow_corner j ⟨(e3_inv j ⟨q.1, q.2.1⟩).1, (hA3_inv j ⟨q.1, q.2.1⟩).mpr q.2⟩
          ((hB3_inv j ⟨q.1, q.2.1⟩).mpr hB) _
      hi_inter_collar_H3 := fun j m₁ s q hEq => by
        have h1 : (R.hi.collarHiHomeo.symm (m₁, s)).1 = ((R.hi.h3Chart j).symm (e3_inv j q)).1 :=
          eAbs.symm.injective hEq
        obtain ⟨hB', hs, hm₁⟩ := R.hi_inter_collar_H3 j m₁ s (e3_inv j q) h1
        exact ⟨(hB3_inv j q).mp hB', hs, hm₁⟩
      hi_inter_bot_collar := fun m m₁ s hEq => by
        have h1 : R.hi.botEmb ((H_tot.homeo 1).symm m) = (R.hi.collarHiHomeo.symm (m₁, s)).1 :=
          eAbs.symm.injective hEq
        obtain ⟨hs, hm', hm₁⟩ := R.hi_inter_bot_collar ((H_tot.homeo 1).symm m) m₁ s h1
        exact ⟨hs, (hHiDom_iff m).mpr hm', hm₁⟩
      hi_inter_bot_H3 := fun j m q hEq => by
        have h1 : R.hi.botEmb ((H_tot.homeo 1).symm m) = ((R.hi.h3Chart j).symm (e3_inv j q)).1 :=
          eAbs.symm.injective hEq
        obtain ⟨hA', hm'⟩ := R.hi_inter_bot_H3 j ((H_tot.homeo 1).symm m) (e3_inv j q) h1
        refine ⟨(hA3_inv j q).mp hA', ?_⟩
        change m = H_tot.homeo 1 (R.hi.attach3 j ⟨(e3_inv j q).1, hA'⟩).1
        rw [← hm', (H_tot.homeo 1).apply_symm_apply] }
  exact A.product_of_alignedCap23Data_5d

end Part4BRegular23ToProduct

/-! ## Part 5 — Concrete Non-Vacuity Witnesses & Axiom Audit -/

section Part5NonVacuity

/-- **Non-Vacuity Witness 1 (Coupled Transverse Shear Alignment on `Euc 2 × Euc 2`)**:
Executes `exists_compact_c1_transverse_align_isotopy_4d` on the coupled non-diagonal linear
transverse map `Φ (x, y) = (x + y, (1 / 2) • x + y)` (so BOTH graph straightening AND block shear
AND `GL(2)` diagonalization act nontrivially!), certifying that Part 2 is 100% non-vacuous! -/
theorem nonvacuity_c1_transverse_align_4d :
    let Φ : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => (p.1 + p.2, (1 / 2 : ℝ) • p.1 + p.2)
    ∃ (H : GlobalIsotopy (Euc 2 × Euc 2)) (r₀ : ℝ) (sx sy : Bool),
      0 < r₀ ∧
      (∀ t (p : Euc 2 × Euc 2), (1 ≤ ‖p.1‖ ∨ 1 ≤ ‖p.2‖) → H.homeo t p = p) ∧
      (∀ (x y : Euc 2), ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
        H.homeo 1 (Φ (x, y)) = (diagSign2 sx x, diagSign2 sy y)) := by
  intro Φ
  let L_fwd : (Euc 2 × Euc 2) →ₗ[ℝ] (Euc 2 × Euc 2) :=
    { toFun := Φ
      map_add' := fun p q => by
        refine Prod.ext (by simp only [Φ, Prod.fst_add, Prod.snd_add]; abel)
          (by simp only [Φ, Prod.fst_add, Prod.snd_add, smul_add]; abel)
      map_smul' := fun c p => by
        refine Prod.ext (by dsimp only [Φ]; simp [smul_add])
          (by dsimp only [Φ]; simp [smul_add, smul_smul]; ring_nf) }
  let L_inv : (Euc 2 × Euc 2) →ₗ[ℝ] (Euc 2 × Euc 2) :=
    { toFun := fun p => ((2 : ℝ) • p.1 - (2 : ℝ) • p.2, -p.1 + (2 : ℝ) • p.2)
      map_add' := fun p q => by
        refine Prod.ext (by simp [smul_add]; abel) (by simp [smul_add]; abel)
      map_smul' := fun c p => by
        refine Prod.ext (by simp [smul_sub, smul_smul]; ring_nf)
          (by simp [smul_add, smul_smul]; ring_nf) }
  let L_eq : (Euc 2 × Euc 2) ≃ₗ[ℝ] (Euc 2 × Euc 2) :=
    LinearEquiv.ofLinearMap L_fwd L_inv
      (LinearMap.ext fun p => Prod.ext
        (by change ((2 : ℝ) • p.1 - (2 : ℝ) • p.2) + (-p.1 + (2 : ℝ) • p.2) = p.1; module)
        (by change (1 / 2 : ℝ) • ((2 : ℝ) • p.1 - (2 : ℝ) • p.2) + (-p.1 + (2 : ℝ) • p.2) = p.2; module))
      (LinearMap.ext fun p => Prod.ext
        (by change (2 : ℝ) • (p.1 + p.2) - (2 : ℝ) • ((1 / 2 : ℝ) • p.1 + p.2) = p.1; module)
        (by change -(p.1 + p.2) + (2 : ℝ) • ((1 / 2 : ℝ) • p.1 + p.2) = p.2; module))
  let L : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2) := L_eq.toContinuousLinearEquiv
  have hΦ_strict : HasStrictFDerivAt Φ (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0) :=
    L.toContinuousLinearMap.hasStrictFDerivAt
  let T_set : Set (Euc 2 × Euc 2) := Set.range (fun x : Euc 2 => Φ (x, 0))
  have hT_inter_S : ∀ q ∈ T_set, q.1 = 0 → q = (0, 0) := by
    rintro _ ⟨x, rfl⟩ hx1
    have hx0 : x = 0 := by simpa [Φ] using hx1
    subst hx0; simp [Φ]
  have hT_near : ∀ r > 0, ∃ δ > 0, ∀ q ∈ T_set, ‖q‖ < δ → ∃ x : Euc 2, ‖x‖ ≤ r ∧ Φ (x, 0) = q := by
    intro r hr
    refine ⟨r, hr, ?_⟩
    rintro _ ⟨x, rfl⟩ hqn
    refine ⟨x, ?_, rfl⟩
    have h1 : ‖x‖ ≤ ‖Φ (x, 0)‖ := by
      simp [Φ, Prod.norm_def]
    linarith
  obtain ⟨H, r₀, sx, sy, hr₀, _, hHout, _, _, hHact⟩ :=
    exists_compact_c1_transverse_align_isotopy_4d Φ (by simp [Φ]) L hΦ_strict
      (ContinuousLinearEquiv.refl ℝ (Euc 2)) (fun u => by simp [L, L_eq, L_fwd, Φ])
      zero_lt_one T_set hT_inter_S hT_near
  exact ⟨H, r₀, sx, sy, hr₀, hHout, hHact⟩

/-- **Non-Vacuity Witness 2 (Concrete `Regular23HandleCobordism5D` + `LocalC1TransversePairData` on
`Euc4 × unitInterval`)**:
Instantiates `product_of_regular23_and_openFix_geomTransverse_5d` on the concrete 5-manifold
`W = Euc4 × unitInterval` (zero handles `ι = Empty`, `κ = Empty`), certifying full consistency and
non-vacuity of `Regular23HandleCobordism5D`, `LocalC1TransversePairData`, and the headline theorem! -/
theorem nonvacuity_product_of_regular23_5d :
    ∃ e : (Euc4 × unitInterval) ≃ₜ (Euc4 × unitInterval),
      ∀ m : Euc4, e (m, 0) = (m, 0) := by
  let W := Euc4 × unitInterval
  let S_lo : Set W := {p | p.2.1 ≤ 1 / 3}
  let S_mid : Set W := {p | 1 / 3 ≤ p.2.1 ∧ p.2.1 ≤ 2 / 3}
  let S_hi : Set W := {p | 2 / 3 ≤ p.2.1}
  let C₀ : CobordismMiddleCollar W Euc4 :=
    { lower := S_lo
      collar := S_mid
      upper := S_hi
      isClosed_lower := isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
      isClosed_collar := (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
      isClosed_upper := isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
      cover := by
        ext p; simp only [S_lo, S_mid, S_hi, mem_union, mem_ofPred_eq, mem_univ, iff_true]
        by_cases h1 : p.2.1 ≤ 1 / 3
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : p.2.1 ≤ 2 / 3
          · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
          · exact Or.inr (by linarith)
      disjoint_lower_upper := Set.disjoint_left.mpr fun p h1 h2 => by
        change p.2.1 ≤ 1 / 3 at h1; change 2 / 3 ≤ p.2.1 at h2; linarith
      collarHomeo :=
        { toFun := fun p => (p.1.1, ⟨3 * p.1.2.1 - 1, by linarith [p.2.1], by linarith [p.2.2]⟩)
          invFun := fun q => ⟨(q.1, ⟨(q.2.1 + 1) / 3, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩),
            by constructor <;> dsimp only <;> linarith [q.2.2.1, q.2.2.2]⟩
          left_inv := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (by ring)))
          right_inv := fun q => Prod.ext rfl (Subtype.ext (by ring))
          continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
            (continuous_induced_rng.mpr ((continuous_const.mul (continuous_subtype_val.comp
              (continuous_snd.comp continuous_subtype_val))).sub continuous_const))
          continuous_invFun := continuous_induced_rng.mpr
            (continuous_fst.prodMk (continuous_induced_rng.mpr
              (((continuous_subtype_val.comp continuous_snd).add continuous_const).div_const 3))) }
      inter_lower_collar := fun p => by
        change p.1.2.1 ≤ 1 / 3 ↔ (⟨3 * p.1.2.1 - 1, _⟩ : unitInterval) = 0
        rw [Subtype.ext_iff]; change p.1.2.1 ≤ 1 / 3 ↔ 3 * p.1.2.1 - 1 = 0
        constructor <;> intro h <;> linarith [p.2.1]
      inter_upper_collar := fun p => by
        change 2 / 3 ≤ p.1.2.1 ↔ (⟨3 * p.1.2.1 - 1, _⟩ : unitInterval) = 1
        rw [Subtype.ext_iff]; change 2 / 3 ≤ p.1.2.1 ↔ 3 * p.1.2.1 - 1 = 1
        constructor <;> intro h <;> linarith [p.2.2] }
  let sp := splitCobordismMiddleCollar C₀
  let C := sp.1
  let U_bot := sp.2
  -- Note `C.lower = C₀.lower = S_lo` and `C.upper = colHi ∪ C₀.upper = {p | 1/2 ≤ p.2.1}`!
  have hClo_eq : C.lower = S_lo := rfl
  let lo : Lower2HandleCobordism5D C.lower Euc4 Euc4 Empty :=
    { collarLo := Set.univ
      isClosed_collarLo := isClosed_univ
      collarLoHomeo :=
        { toFun := fun p => (p.1.1.1, ⟨p.1.1.2.1, p.1.1.2.2.1, p.1.2⟩)
          invFun := fun q => ⟨⟨(q.1, ⟨q.2.1, q.2.2.1, by linarith [q.2.2.2]⟩), q.2.2.2⟩, mem_univ _⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
            (Continuous.subtype_mk (continuous_subtype_val.comp
              (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) _)
          continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
            (continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)) _) _ }
      H2 := fun i => Empty.elim i
      isClosed_H2 := fun i => Empty.elim i
      disjoint_H2 := fun i => Empty.elim i
      locallyFinite_H2 := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset (fun i => Empty.elim i)⟩
      h2Chart := fun i => Empty.elim i
      cover_lo := by simp
      A := fun i => Empty.elim i
      isClosed_A := fun i => Empty.elim i
      disjoint_A := fun i => Empty.elim i
      locallyFinite_A := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset (fun i => Empty.elim i)⟩
      attach2 := fun i => Empty.elim i
      h2_attach_eq := fun i => Empty.elim i
      topEmb := fun m => ⟨(m, ⟨1 / 3, by norm_num, by norm_num⟩), by change (1 / 3 : ℝ) ≤ 1 / 3; exact le_rfl⟩
      continuous_topEmb := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
      belt2 := fun i => Empty.elim i
      continuous_belt2 := fun i => Empty.elim i
      topEmb_belt2 := fun i => Empty.elim i }
  let hi : Upper3HandleCobordism5D C.upper Euc4 Euc4 Empty :=
    { collarHi := Set.univ
      isClosed_collarHi := isClosed_univ
      collarHiHomeo :=
        { toFun := fun p => (p.1.1.1, ⟨2 * p.1.1.2.1 - 1, by
              have hge : 1 / 2 ≤ p.1.1.2.1 := by
                rcases p.1.2 with ⟨hC, hge⟩ | hU
                · change 1 / 2 ≤ 3 * p.1.1.2.1 - 1 at hge; linarith
                · change 2 / 3 ≤ p.1.1.2.1 at hU; linarith
              linarith, by linarith [p.1.1.2.2.2]⟩)
          invFun := fun q => ⟨⟨(q.1, ⟨(q.2.1 + 1) / 2, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩), by
              by_cases h : (q.2.1 + 1) / 2 ≤ 2 / 3
              · left
                refine ⟨⟨by linarith [q.2.2.1], h⟩, ?_⟩
                change 1 / 2 ≤ 3 * ((q.2.1 + 1) / 2) - 1; linarith [q.2.2.1]
              · right; change 2 / 3 ≤ (q.2.1 + 1) / 2; linarith⟩, mem_univ _⟩
          left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext (by ring))))
          right_inv := fun q => Prod.ext rfl (Subtype.ext (by ring))
          continuous_toFun := (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
            (continuous_induced_rng.mpr ((continuous_const.mul (continuous_subtype_val.comp
              (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))).sub continuous_const))
          continuous_invFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr
            (continuous_fst.prodMk (continuous_induced_rng.mpr
              (((continuous_subtype_val.comp continuous_snd).add continuous_const).div_const 2)))) }
      H3 := fun j => Empty.elim j
      isClosed_H3 := fun j => Empty.elim j
      disjoint_H3 := fun j => Empty.elim j
      locallyFinite_H3 := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset (fun j => Empty.elim j)⟩
      h3Chart := fun j => Empty.elim j
      cover_hi := by simp
      C := fun j => Empty.elim j
      isClosed_C := fun j => Empty.elim j
      disjoint_C := fun j => Empty.elim j
      locallyFinite_C := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset (fun j => Empty.elim j)⟩
      attach3 := fun j => Empty.elim j
      botEmb := fun m => (U_bot.uColHomeo.symm (m, 0)).1
      continuous_botEmb := continuous_subtype_val.comp (U_bot.uColHomeo.symm.continuous.comp (continuous_id.prodMk continuous_const))
      botEmb_attach3 := fun j => Empty.elim j }
  have hlo_top : ∀ m : Euc4, (lo.topEmb m).1 = (C.collarHomeo.symm (m, 0)).1 := fun m => by
    refine Prod.ext rfl (Subtype.ext ?_)
    change (1 / 3 : ℝ) = ((0 : ℝ) / 2 + 1) / 3; norm_num
  have hU_bot_zero : ∀ m : Euc4, ((U_bot.uColHomeo.symm (m, 0)).1 : C.upper).1 =
      (m, ⟨1 / 2, by norm_num, by norm_num⟩) := fun m => by
    refine Prod.ext rfl (Subtype.ext ?_)
    change ((1 / 2 + (0 : ℝ) / 2) + 1) / 3 = 1 / 2; norm_num
  let R : Regular23HandleCobordism5D W Euc4 Euc4 Euc4 Empty Empty :=
    { C := C
      U_bot := U_bot
      lo := lo
      hi := hi
      lo_top_eq := hlo_top
      hi_bot_eq := fun _ => rfl
      loFlow := Homeomorph.setCongr (by simp)
      loFlow_collar := fun _ => rfl
      loFlow_corner := fun i => Empty.elim i
      lo_inter_collar_H2 := fun i => Empty.elim i
      lo_inter_top_collar := fun m₀ t m hEq => by
        have h1 := congrArg (fun x : C.lower => x.1.1) hEq
        have h2 := congrArg (fun x : C.lower => x.1.2.1) hEq
        exact ⟨h2, by simp, h1.symm⟩
      lo_inter_top_H2 := fun i => Empty.elim i
      hiBelt3 := fun j => Empty.elim j
      continuous_hiBelt3 := fun j => Empty.elim j
      injective_hiBelt3 := fun j => Empty.elim j
      disjoint_hiBelt3 := fun j => Empty.elim j
      locallyFinite_hiBelt3 := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset (fun j => Empty.elim j)⟩
      hiBelt3_collar := fun j => Empty.elim j
      hiFlow := Homeomorph.setCongr (by simp)
      hiFlow_collar := fun m => by
        apply Subtype.ext
        change (m.1, ⟨((0 : ℝ) + 1) / 2, _⟩) = ((U_bot.uColHomeo.symm (m.1, 0)).1 : C.upper).1
        rw [hU_bot_zero m.1]; exact Prod.ext rfl (Subtype.ext (by norm_num))
      hiFlow_corner := fun j => Empty.elim j
      hi_inter_collar_H3 := fun j => Empty.elim j
      hi_inter_bot_collar := fun m m₁ s hEq => by
        have hval := congrArg Subtype.val hEq
        rw [hU_bot_zero m] at hval
        have h1 : m = m₁ := congrArg Prod.fst hval
        have h2 : (1 / 2 : ℝ) = (s.1 + 1) / 2 := congrArg (fun x : W => x.2.1) hval
        exact ⟨Subtype.ext (by change s.1 = 0; linarith), by simp, h1.symm⟩
      hi_inter_bot_H3 := fun j => Empty.elim j
      loTube := fun i => Empty.elim i
      continuous_loTube := fun i => Empty.elim i
      injective_loTube := fun i => Empty.elim i
      disjoint_loTube := fun i => Empty.elim i
      locallyFinite_loTube := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset (fun i => Empty.elim i)⟩
      lo_r₀ := fun i => Empty.elim i
      lo_r₀_pos := fun i => Empty.elim i
      loBelt_eq_loTube := fun i => Empty.elim i
      hiTube := fun j => Empty.elim j
      continuous_hiTube := fun j => Empty.elim j
      injective_hiTube := fun j => Empty.elim j
      disjoint_hiTube := fun j => Empty.elim j
      locallyFinite_hiTube := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset (fun j => Empty.elim j)⟩
      hi_r₀ := fun j => Empty.elim j
      hi_r₀_pos := fun j => Empty.elim j
      hiAtt_eq_hiTube := fun j => Empty.elim j }
  let T : LocalC1TransversePairData R :=
    { perm := Equiv.refl Empty
      p := fun i => Empty.elim i
      θ_S := fun i => Empty.elim i
      θ_T := fun i => Empty.elim i
      hp_S := fun i => Empty.elim i
      hp_T := fun i => Empty.elim i
      ρ := fun i => Empty.elim i
      hρ_pos := fun i => Empty.elim i
      hρ_le := fun i => Empty.elim i
      Φ := fun i => Empty.elim i
      hΦ0 := fun i => Empty.elim i
      L := fun i => Empty.elim i
      hΦ_strict := fun i => Empty.elim i
      A₀ := fun i => Empty.elim i
      hA₀ := fun i => Empty.elim i
      hΦ_compat := fun i => Empty.elim i }
  obtain ⟨e, he0⟩ := product_of_regular23_and_openFix_geomTransverse_5d R T Set.univ isOpen_univ
    (subset_univ _) (GlobalIsotopy.refl Euc4) (fun _ _ _ => rfl) (fun i => Empty.elim i)
  exact ⟨e, he0⟩

end Part5NonVacuity

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.AlignedCap23Data.product_of_alignedCap23Data_5d
#print axioms Poincare4DModern.Outer.exists_aligned_isotopy_and_radii_4d
#print axioms Poincare4DModern.Outer.product_of_regular23_and_openFix_geomTransverse_5d
#print axioms Poincare4DModern.Outer.nonvacuity_c1_transverse_align_4d
#print axioms Poincare4DModern.Outer.nonvacuity_product_of_regular23_5d
