import PCollEstimate

/-!
# LEAD-CL-PARENT-COLLAR: injectivity of the corrected corner map (proves `pcollInjTarget`)

* `cornerFwd negative d`: the corner map at a FIXED regularisation parameter `d`;
  `collarCoordR negative lam p = (p.2, cornerFwd negative (regDepth lam p.2 p.1.2) p.1)` (`collarCoordR_eq`).
* `cornerInv_fwd`: `cornerInv negative d` is an exact left inverse of `cornerFwd negative d`, for EVERY `d`.
* `regDepth_lip`: `|regDepth lam D ζ − regDepth lam D ζ'| ≤ L |‖ζ‖ − ‖ζ'‖|` for an `L`-Lipschitz profile.
* `collarCoordR_injective`: if `L (1 + 16 h) < 1` then `collarCoordR negative lam` is injective on the slab
  `|Im ζ| ≤ h` (all depths, all phases): equal images give equal `D`, `σ`, `Im ζ`; estimate E and
  `regDepth_lip` give `|ΔRe ζ| ≤ (1 + 16h) L |ΔRe ζ|`, so `Re ζ` agrees; then `cornerInv` gives the rest.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

def cornerFwd (negative : Bool) (d : ℝ) (x : ℝ × ℂ) : ℝ × ℝ × ℝ :=
  let b := collarBase negative d
    (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * x.1), x.2.re)
  collarAngle negative d (b.1, b.2, x.2.im)

theorem collarCoordR_eq (negative : Bool) (lam : ℝ → ℝ) (p : (ℝ × ℂ) × ℝ) :
    collarCoordR negative lam p = (p.2, cornerFwd negative (regDepth lam p.2 p.1.2) p.1) := rfl

theorem param_ne (negative : Bool) : rightParameter negative - leftParameter negative ≠ 0 := by
  have hg : gap = 1 / 8 := by
    simp only [BoundaryPeriodicLocal.gap, GlobalSelfPlumbing.portRadius, GlobalSelfPlumbing.normalRadius]
    norm_num
  cases negative <;> simp [BoundaryPeriodicLocal.rightParameter, BoundaryPeriodicLocal.leftParameter, hg] <;>
    nlinarith [Real.pi_pos]

theorem base_inv (negative : Bool) (d u r : ℝ) :
    collarBaseInv negative d (collarBase negative d (u, r)) = (u, r) := by
  cases negative
  · simp only [collarBaseInv, collarBase, Bool.false_eq_true, ↓reduceIte]
    ext <;> simp <;> ring
  · set b := collarBase true d (u, r) with hb
    have h1 : b.1 = (smoothGraph d (u + r / 2) - u + r / 2) / 2 := by simp [hb, collarBase]
    have h2 : b.2 = (smoothGraph d (u + r / 2) + u + 3 * r / 2) / 2 := by simp [hb, collarBase]
    have h3 : b.2 - b.1 = u + r / 2 := by rw [h1, h2]; ring
    simp only [collarBaseInv, ↓reduceIte]
    rw [h3]
    ext
    · simp only; rw [h1, h2]; ring
    · simp only; rw [h1, h2]; ring

theorem fwd_fst (negative : Bool) (d : ℝ) (x : ℝ × ℂ) :
    (cornerFwd negative d x).1 = (collarBase negative d
      (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * x.1), x.2.re)).1 := by
  simp [cornerFwd, collarAngle]

theorem im_fwd (negative : Bool) (d : ℝ) (x : ℝ × ℂ) : imOf negative (cornerFwd negative d x) = x.2.im := by
  cases negative <;> simp [imOf, cornerFwd, collarAngle, BoundaryPeriodicLocal.epsilon] <;> ring

theorem beta_fwd (negative : Bool) (d : ℝ) (x : ℝ × ℂ) :
    betaOf negative d (cornerFwd negative d x) = (collarBase negative d
      (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * x.1), x.2.re)).2 := by
  rw [betaOf, im_fwd]
  cases negative <;> simp [cornerFwd, collarAngle, BoundaryPeriodicLocal.epsilon]

theorem cornerInv_eq (negative : Bool) (d : ℝ) (y : ℝ × ℝ × ℝ) :
    cornerInv negative d y =
      (((collarBaseInv negative d (y.1, betaOf negative d y)).1 - leftParameter negative) /
          (rightParameter negative - leftParameter negative) / 2,
        ⟨(collarBaseInv negative d (y.1, betaOf negative d y)).2, imOf negative y⟩) := rfl

theorem cornerInv_fwd (negative : Bool) (d : ℝ) (x : ℝ × ℂ) :
    cornerInv negative d (cornerFwd negative d x) = x := by
  have hp := param_ne negative
  rw [cornerInv_eq, beta_fwd, fwd_fst, im_fwd]
  have hpair : ((collarBase negative d
      (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * x.1), x.2.re)).1,
      (collarBase negative d
      (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * x.1), x.2.re)).2) =
      collarBase negative d
      (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * x.1), x.2.re) := rfl
  rw [hpair, base_inv]
  ext
  · simp only [AffineMap.lineMap_apply_module]
    field_simp
    ring
  · simp

theorem regDepth_lip (lam : ℝ → ℝ) (L : ℝ) (hlam : ∀ s s', |lam s - lam s'| ≤ L * |s - s'|) (D : ℝ)
    (ζ ζ' : ℂ) : |regDepth lam D ζ - regDepth lam D ζ'| ≤ L * |‖ζ‖ - ‖ζ'‖| := by
  have h := sq_lip_abs (lam ‖ζ‖) (lam ‖ζ'‖) D
  simp only [regDepth]
  rw [add_comm (D ^ 2), add_comm (D ^ 2)]
  exact h.trans (hlam _ _)

theorem norm_sub_of_im_eq {ζ ζ' : ℂ} (h : ζ.im = ζ'.im) : |‖ζ‖ - ‖ζ'‖| ≤ |ζ.re - ζ'.re| := by
  have e : ζ - ζ' = ((ζ.re - ζ'.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [h]
  calc |‖ζ‖ - ‖ζ'‖| ≤ ‖ζ - ζ'‖ := abs_norm_sub_norm_le ζ ζ'
    _ = |ζ.re - ζ'.re| := by rw [e, Complex.norm_real, Real.norm_eq_abs]

/-- **Injectivity of the corrected corner map** on the slab `|Im ζ| ≤ h`. -/
theorem collarCoordR_injective (negative : Bool) (lam : ℝ → ℝ) (L h : ℝ) (hL : 0 ≤ L)
    (hK : L * (1 + 16 * h) < 1) (hlam : ∀ s s', |lam s - lam s'| ≤ L * |s - s'|)
    (p p' : (ℝ × ℂ) × ℝ) (hp : |p.1.2.im| ≤ h) (_hp' : |p'.1.2.im| ≤ h)
    (he : collarCoordR negative lam p = collarCoordR negative lam p') : p = p' := by
  rw [collarCoordR_eq, collarCoordR_eq] at he
  have hD : p.2 = p'.2 := congrArg Prod.fst he
  have hy : cornerFwd negative (regDepth lam p.2 p.1.2) p.1 =
      cornerFwd negative (regDepth lam p'.2 p'.1.2) p'.1 := congrArg Prod.snd he
  set y := cornerFwd negative (regDepth lam p.2 p.1.2) p.1 with hydef
  set d := regDepth lam p.2 p.1.2 with hd
  set d' := regDepth lam p'.2 p'.1.2 with hd'
  have hx : cornerInv negative d y = p.1 := cornerInv_fwd negative d p.1
  have hx' : cornerInv negative d' y = p'.1 := by rw [hy]; exact cornerInv_fwd negative d' p'.1
  have him : imOf negative y = p.1.2.im := im_fwd negative d p.1
  have hIm : p.1.2.im = p'.1.2.im := by
    have h1 : (cornerInv negative d y).2.im = imOf negative y := rfl
    have h2 : (cornerInv negative d' y).2.im = imOf negative y := rfl
    rw [hx] at h1; rw [hx'] at h2; rw [h1, h2]
  have hE := cornerInv_re_lip negative (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) y (d := d) (d' := d')
  rw [hx, hx', him] at hE
  have hdd : |d - d'| ≤ L * |p.1.2.re - p'.1.2.re| := by
    rw [hd, hd', ← hD]
    exact (regDepth_lip lam L hlam p.2 p.1.2 p'.1.2).trans
      (mul_le_mul_of_nonneg_left (norm_sub_of_im_eq hIm) hL)
  have hre : p.1.2.re = p'.1.2.re := by
    set Δ := |p.1.2.re - p'.1.2.re|
    have hΔ : 0 ≤ Δ := abs_nonneg _
    have hK' : (1 + 16 * |p.1.2.im|) * L ≤ (1 + 16 * h) * L := by nlinarith [abs_nonneg p.1.2.im]
    have h1 : Δ ≤ (1 + 16 * |p.1.2.im|) * (L * Δ) :=
      hE.trans (mul_le_mul_of_nonneg_left hdd (by positivity))
    have h2 : Δ ≤ 0 := by nlinarith
    have : Δ = 0 := le_antisymm h2 hΔ
    exact sub_eq_zero.mp (abs_eq_zero.mp this)
  have hζ : p.1.2 = p'.1.2 := Complex.ext hre hIm
  have hdeq : d = d' := by rw [hd, hd', hD, hζ]
  have h1 : p.1 = p'.1 := by rw [← hx, ← hx', hdeq]
  exact Prod.ext h1 hD

theorem pcollInj_holds : pcollInjTarget := by
  intro negative lam L h hL hK hlam p p' hp hp' he
  exact collarCoordR_injective negative lam L h hL hK hlam p p' hp hp' he

end Poincare4D.ParentCollarLead

#print axioms Poincare4D.ParentCollarLead.pcollInj_holds
