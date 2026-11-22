import H3YModelPsi

/-! # H3YModelSpace — `ModelFour`, open charts `modelCollar`/`modelRef`/`modelTube` (MODEL)
Used ONLY for the T2 B-active MODEL inhabitant (`bActiveModelPackageR5F`).
With `U1 = (-5/4, 5/4)² × (-1/4, 1/4)²` and `U2 = (-2, 2)² × (-3/8, 3/8)²`, the entire
`OpenAttachingRegion` (`‖w‖ < 1/8`) embeds into `U1 × {0}` with ZERO normal squeezing. -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y

theorem continuous_complex_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => (⟨f x, g x⟩ : ℂ)) := by
  have h : (fun x => (⟨f x, g x⟩ : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp
  rw [h]
  exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

def complexToStd : (ℂ × ℂ) ≃ₜ Standard where
  toFun p := ![p.1.re, p.1.im, p.2.re, p.2.im]
  invFun x := (⟨x 0, x 1⟩, ⟨x 2, x 3⟩)
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i => by
    fin_cases i
    · exact Complex.continuous_re.comp continuous_fst
    · exact Complex.continuous_im.comp continuous_fst
    · exact Complex.continuous_re.comp continuous_snd
    · exact Complex.continuous_im.comp continuous_snd
  continuous_invFun :=
    (continuous_complex_mk (continuous_apply 0) (continuous_apply 1)).prodMk
    (continuous_complex_mk (continuous_apply 2) (continuous_apply 3))

def U1 : Set Standard :=
  {x | |x 0| < 5 / 4 ∧ |x 1| < 5 / 4 ∧ |x 2| < 1 / 4 ∧ |x 3| < 1 / 4}

def U2 : Set Standard :=
  {x | |x 0| < 2 ∧ |x 1| < 2 ∧ |x 2| < 3 / 8 ∧ |x 3| < 3 / 8}

theorem isOpen_U1 : IsOpen U1 :=
  (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
   ((isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const).inter
    ((isOpen_lt (continuous_abs.comp (continuous_apply 2)) continuous_const).inter
     (isOpen_lt (continuous_abs.comp (continuous_apply 3)) continuous_const)))

theorem isOpen_U2 : IsOpen U2 :=
  (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
   ((isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const).inter
    ((isOpen_lt (continuous_abs.comp (continuous_apply 2)) continuous_const).inter
     (isOpen_lt (continuous_abs.comp (continuous_apply 3)) continuous_const)))

def ModelFourSet : Set (Standard × ℝ) :=
  {p | p.2 = 0 ∨ p.2 = 1 ∨ (p.1 ∉ U1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)}

abbrev ModelFour := {p : Standard × ℝ // p ∈ ModelFourSet}

def toModelFour0 (x : Standard) : ModelFour := ⟨(x, 0), Or.inl rfl⟩

theorem continuous_toModelFour0 : Continuous toModelFour0 :=
  (continuous_id.prodMk continuous_const).subtype_mk _

def modelCollar : OpenPartialHomeomorph Standard ModelFour where
  toFun := toModelFour0
  invFun p := p.val.1
  source := U1
  target := {p : ModelFour | p.val.1 ∈ U1 ∧ p.val.2 = 0}
  map_source' _ hx := ⟨hx, rfl⟩
  map_target' _ hp := hp.1
  left_inv' _ _ := rfl
  right_inv' p hp := Subtype.ext (Prod.ext rfl hp.2.symm)
  open_source := isOpen_U1
  open_target := by
    have heq : {p : ModelFour | p.val.1 ∈ U1 ∧ p.val.2 = 0} =
        Subtype.val ⁻¹' (U1 ×ˢ Set.Ioo (-1 : ℝ) 1) := by
      ext p; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        rcases p.property with h0 | h1' | ⟨hn, -, -⟩
        · exact ⟨h1, h0⟩
        · linarith [h2.2]
        · exact (hn h1).elim
    rw [heq]; exact (isOpen_U1.prod isOpen_Ioo).preimage continuous_subtype_val
  continuousOn_toFun := continuous_toModelFour0.continuousOn
  continuousOn_invFun := (continuous_fst.comp continuous_subtype_val).continuousOn

def modelRefHomeo : (ℂ × ℂ) ≃ₜ Standard :=
  (psi.prodCongr (Homeomorph.refl ℂ)).trans complexToStd

def modelRef : OpenPartialHomeomorph (ℂ × ℂ) Standard :=
  modelRefHomeo.toOpenPartialHomeomorph

def modelTube : OpenPartialHomeomorph (ℂ × ℂ) ModelFour :=
  modelRef.trans modelCollar

theorem modelRef_mem_U1 {z w : ℂ} (hz : ‖z‖ ≤ 2 * r0) (hw : ‖w‖ < 1 / 4) :
    modelRef (z, w) ∈ U1 := by
  have hmu : mu (psi z - c0) ≤ 1 := by
    change mu (psiFun z - c0) ≤ 1; rw [psiFun_mu]; exact (div_le_one (by positivity [r0_pos])).mpr hz
  have hhd := (mu_le_iff_halfDisk (psi z - c0)).mp hmu
  rw [sub_add_cancel] at hhd
  have h0 : |(psi z).re| < 5 / 4 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have h1 : |(psi z).im| < 5 / 4 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have h2 : |w.re| < 1 / 4 := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw
  have h3 : |w.im| < 1 / 4 := lt_of_le_of_lt (Complex.abs_im_le_norm w) hw
  simpa [U1, modelRef, modelRefHomeo, complexToStd] using (⟨h0, h1, h2, h3⟩ : |(psi z).re| < 5 / 4 ∧ |(psi z).im| < 5 / 4 ∧ |w.re| < 1 / 4 ∧ |w.im| < 1 / 4)

#print axioms modelCollar
#print axioms modelTube
#print axioms modelRef_mem_U1
end Poincare4D.H3Y.Model
