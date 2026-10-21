import ActualGrooveFaceLaws

/-! The symmetric B push and the actual two-groove quadrant homeomorphism. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.BingShrinking.Whitehead

def mirror (z : ℝ × ℂ) : ℝ × ℂ :=
  (4 * Real.pi - z.1, (z.2.im : ℂ) + (z.2.re : ℂ) * I)
@[simp] theorem mirror_re (z : ℝ × ℂ) : (mirror z).2.re = z.2.im := by simp [mirror]
@[simp] theorem mirror_im (z : ℝ × ℂ) : (mirror z).2.im = z.2.re := by simp [mirror]
@[simp] theorem mirror_mirror (z : ℝ × ℂ) : mirror (mirror z) = z := by
  apply Prod.ext
  · dsimp [mirror]; ring
  · apply Complex.ext <;> simp

theorem continuous_mirror : Continuous mirror := by unfold mirror; fun_prop

def mirrorHomeomorph : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_mirror
  right_inv := mirror_mirror
  continuous_toFun := continuous_mirror
  continuous_invFun := continuous_mirror

theorem mirror_window_iff (z : ℝ × ℂ) : (mirror z).1 ∈ windowInterval ↔ z.1 ∈ windowInterval := by
  change (thF' ≤ 4 * Real.pi - z.1 ∧ 4 * Real.pi - z.1 ≤ 2 * Real.pi + 1 / 4) ↔ _
  change _ ↔ thF' ≤ z.1 ∧ z.1 ≤ 2 * Real.pi + 1 / 4
  unfold thF'; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

@[simp] theorem norm_mirror (z : ℝ × ℂ) : ‖(mirror z).2‖ = ‖z.2‖ := by
  have h1 := nsq (mirror z).2
  have h2 := nsq z.2
  rw [mirror_re, mirror_im] at h1
  nlinarith [norm_nonneg (mirror z).2, norm_nonneg z.2]

@[simp] theorem archARadius_mirror (z : ℝ × ℂ) : archARadius (mirror z) = archBRadius z := by
  have hh : 128 * ((mirror z).1 - (2 * Real.pi + θA)) = 128 * ((2 * Real.pi + θB) - z.1) := by
    dsimp [mirror, θA, θB]; ring
  simp only [archARadius, archBRadius, mirror_re, hh]
@[simp] theorem archBRadius_mirror (z : ℝ × ℂ) : archBRadius (mirror z) = archARadius z := by
  have h := archARadius_mirror (mirror z)
  simpa only [mirror_mirror] using h.symm
@[simp] theorem aOutside_mirror (z : ℝ × ℂ) : aOutside (mirror z) ↔ bOutside z := by
  simp [aOutside, bOutside]
@[simp] theorem bOutside_mirror (z : ℝ × ℂ) : bOutside (mirror z) ↔ aOutside z := by
  simp [aOutside, bOutside]

/-- Ungrooved literal quarter cylinder, independent of any proposed map. -/
def quarterCylinder : Set (ℝ × ℂ) :=
  {z | z.1 ∈ windowInterval ∧ ‖z.2‖ ≤ 8 ∧ 0 ≤ z.2.re ∧ 0 ≤ z.2.im}

def onlyA : Set (ℝ × ℂ) :=
  {z | z.1 ∈ windowInterval ∧ ‖z.2‖ ≤ 8 ∧ 0 ≤ z.2.re ∧ 0 ≤ z.2.im ∧ aOutside z}

theorem quarterCylinder_mirror_iff (z : ℝ × ℂ) : mirror z ∈ quarterCylinder ↔ z ∈ quarterCylinder := by
  simp only [quarterCylinder, Set.mem_ofPred_eq, mirror_window_iff, norm_mirror, mirror_re, mirror_im]
  tauto

theorem onlyA_mirror_iff_afterA (z : ℝ × ℂ) : mirror z ∈ onlyA ↔ z ∈ afterA := by
  simp only [onlyA, afterA, Set.mem_ofPred_eq, mirror_window_iff, norm_mirror, mirror_re, mirror_im, aOutside_mirror]
  tauto

theorem onlyA_iff_push_quarterCylinder (z : ℝ × ℂ) :
    z ∈ onlyA ↔ aPush z ∈ quarterCylinder := by
  constructor
  · rintro ⟨hw, hn, hx, hy, ha⟩
    exact ⟨by simpa using hw, (disk_aPush_iff hx hy ha).mpr hn, by simpa using hx,
      (aPush_nonneg_iff z).mpr ((aOutside_iff_clearance hy).mp ha)⟩
  · rintro ⟨hw, hn, hx, hy⟩
    have hx0 : 0 ≤ z.2.re := by simpa using hx
    have hclear := (aPush_nonneg_iff z).mp hy
    have hy0 := (aClearance_nonneg z).trans hclear
    have ha := (aOutside_iff_clearance hy0).mpr hclear
    exact ⟨by simpa using hw, (disk_aPush_iff hx0 hy0 ha).mp hn, hx0, hy0, ha⟩

/-- Conjugation by the actual height/axis mirror is the B push. -/
def bPushHomeomorph : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) :=
  mirrorHomeomorph.trans (aPushHomeomorph.trans mirrorHomeomorph)

def bPush (z : ℝ × ℂ) : ℝ × ℂ := bPushHomeomorph z

theorem bPush_formula (z : ℝ × ℂ) : bPush z = mirror (aPush (mirror z)) := rfl

@[simp] theorem bPush_height (z : ℝ × ℂ) : (bPush z).1 = z.1 := by simp [bPush_formula, mirror]
@[simp] theorem bPush_im (z : ℝ × ℂ) : (bPush z).2.im = z.2.im := by simp [bPush_formula]

theorem afterA_iff_bPush_quarterCylinder (z : ℝ × ℂ) :
    z ∈ afterA ↔ bPush z ∈ quarterCylinder := by
  rw [← onlyA_mirror_iff_afterA, onlyA_iff_push_quarterCylinder,
    bPush_formula, quarterCylinder_mirror_iff]

def flattenB : afterA ≃ₜ quarterCylinder where
  toFun z := ⟨bPush z.val, (afterA_iff_bPush_quarterCylinder z.val).mp z.property⟩
  invFun z := ⟨bPushHomeomorph.symm z.val,
    (afterA_iff_bPush_quarterCylinder (bPushHomeomorph.symm z.val)).mpr (by
      change bPushHomeomorph (bPushHomeomorph.symm z.val) ∈ quarterCylinder
      rw [Homeomorph.apply_symm_apply]; exact z.property)⟩
  left_inv z := by
    apply Subtype.ext
    exact bPushHomeomorph.symm_apply_apply z.val
  right_inv z := by
    apply Subtype.ext
    exact bPushHomeomorph.apply_symm_apply z.val
  continuous_toFun := (bPushHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (bPushHomeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Actual one-quadrant geometric cell flattening, with both inverse maps
proved. Its floor/ceiling markings still contain the explicitly retained ribbons. -/
def flattenBoth (s : Bool) : cell s false false ≃ₜ quarterCylinder :=
  (flattenA s).trans flattenB

theorem flattenBoth_formula (s : Bool) (z : cell s false false) :
    (flattenBoth s z : ℝ × ℂ) = bPush (aPush z.val) := rfl

theorem flattenBoth_height (s : Bool) (z : cell s false false) :
    (flattenBoth s z : ℝ × ℂ).1 = (z : ℝ × ℂ).1 := by rw [flattenBoth_formula]; simp

theorem bPush_fixed_outer {z : ℝ × ℂ} (hx : 0 ≤ z.2.re) (hy : 0 ≤ z.2.im)
    (hn : ‖z.2‖ = 8) : bPush z = z := by
  rw [bPush_formula, aPush_fixed_outer (by simpa using hy) (by simpa using hx) (by simpa using hn), mirror_mirror]

theorem flattenBoth_outer (s : Bool) (z : cell s false false) (hn : ‖(z : ℝ × ℂ).2‖ = 8) :
    (flattenBoth s z : ℝ × ℂ) = (z : ℝ × ℂ) := by
  rw [flattenBoth_formula]
  change bPush (flattenA s z : ℝ × ℂ) = z.val
  rw [flattenA_outer s z hn]
  exact bPush_fixed_outer (by simpa [quadrant, sgn] using z.property.2.1)
    (by simpa [quadrant, sgn] using z.property.2.2) hn

end Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
