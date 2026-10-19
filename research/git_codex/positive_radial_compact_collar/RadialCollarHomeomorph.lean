import RadialCollarFormula

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped NNReal
namespace Poincare4D.PositiveRadialCompactCollar

namespace Parameters
theorem continuous_a : Continuous a := continuous_fst.comp continuous_subtype_val
theorem continuous_b : Continuous b := continuous_fst.comp
  (continuous_snd.comp continuous_subtype_val)
theorem continuous_outer : Continuous outer := continuous_snd.comp
  (continuous_snd.comp continuous_subtype_val)
theorem continuous_swap : Continuous swap := by
  exact (continuous_b.prodMk (continuous_a.prodMk continuous_outer)).subtype_mk _
end Parameters

theorem continuous_middle : Continuous (fun z : Parameters × ℝ => middle z.1 z.2) := by
  have ha := Parameters.continuous_a.comp (continuous_fst : Continuous (Prod.fst : Parameters×ℝ→Parameters))
  have hb := Parameters.continuous_b.comp (continuous_fst : Continuous (Prod.fst : Parameters×ℝ→Parameters))
  have hL := Parameters.continuous_outer.comp (continuous_fst : Continuous (Prod.fst : Parameters×ℝ→Parameters))
  exact hb.add (((hL.sub hb).div (hL.sub ha)
    (fun z => ne_of_gt (sub_pos.mpr z.1.a_lt_outer))).mul (continuous_snd.sub ha))

/-- Joint continuity includes both moving break points; no seam-continuity
assumption is supplied by the caller. -/
theorem continuous_radial : Continuous (fun z : Parameters × ℝ => radial z.1 z.2) := by
  have ha := Parameters.continuous_a.comp (continuous_fst : Continuous (Prod.fst : Parameters×ℝ→Parameters))
  have hb := Parameters.continuous_b.comp (continuous_fst : Continuous (Prod.fst : Parameters×ℝ→Parameters))
  have hL := Parameters.continuous_outer.comp (continuous_fst : Continuous (Prod.fst : Parameters×ℝ→Parameters))
  have hmiddle : Continuous (fun z : Parameters × ℝ =>
      if z.2 ≤ z.1.outer then middle z.1 z.2 else z.2) := by
    apply continuous_middle.if_le continuous_snd continuous_snd hL
    intro z hz
    change z.2 = z.1.outer at hz
    rw [hz, middle_at_outer]
  unfold radial
  apply ((hb.div ha (fun z => ne_of_gt z.1.a_pos)).mul continuous_snd).if_le
    hmiddle continuous_snd ha
  intro z hz
  change z.2 = z.1.a at hz
  change (z.1.b / z.1.a) * z.2 = if z.2 ≤ z.1.outer then middle z.1 z.2 else z.2
  rw [hz, inner_at_a, ite_eq_left (le_of_lt z.1.a_lt_outer), middle_at_a]

/-- The real extension is an actual homeomorphism, with the marked radii swapped
in its inverse. -/
def realHomeomorph (p : Parameters) : ℝ ≃ₜ ℝ where
  toFun := radial p
  invFun := radial p.swap
  left_inv := radial_swap_left p
  right_inv := radial_swap_right p
  continuous_toFun := continuous_radial.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_radial.comp (continuous_const.prodMk continuous_id)

def nonnegativeRadial (p : Parameters) (r : ℝ≥0) : ℝ≥0 :=
  ⟨radial p r, radial_nonneg p r.property⟩

@[simp] theorem coe_nonnegativeRadial (p : Parameters) (r : ℝ≥0) :
    (nonnegativeRadial p r : ℝ) = radial p r := rfl

theorem continuous_nonnegativeRadial :
    Continuous (fun z : Parameters × ℝ≥0 => nonnegativeRadial z.1 z.2) := by
  exact (continuous_radial.comp (continuous_fst.prodMk
    (NNReal.continuous_coe.comp continuous_snd))).subtype_mk _

/-- Compactly supported radial change on the nonnegative half-line. -/
def homeomorph (p : Parameters) : ℝ≥0 ≃ₜ ℝ≥0 where
  toFun := nonnegativeRadial p
  invFun := nonnegativeRadial p.swap
  left_inv := fun r => Subtype.ext (radial_swap_left p r)
  right_inv := fun r => Subtype.ext (radial_swap_right p r)
  continuous_toFun := continuous_nonnegativeRadial.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_nonnegativeRadial.comp (continuous_const.prodMk continuous_id)

@[simp] theorem homeomorph_apply (p : Parameters) (r : ℝ≥0) :
    homeomorph p r = nonnegativeRadial p r := rfl

@[simp] theorem homeomorph_symm_apply (p : Parameters) (r : ℝ≥0) :
    (homeomorph p).symm r = nonnegativeRadial p.swap r := rfl

theorem continuous_homeomorph : Continuous (fun z : Parameters × ℝ≥0 => homeomorph z.1 z.2) :=
  continuous_nonnegativeRadial

theorem continuous_homeomorph_symm :
    Continuous (fun z : Parameters × ℝ≥0 => (homeomorph z.1).symm z.2) :=
  continuous_nonnegativeRadial.comp
    ((Parameters.continuous_swap.comp continuous_fst).prodMk continuous_snd)

theorem homeomorph_fixed (p : Parameters) (r : ℝ≥0) (hr : p.outer ≤ (r : ℝ)) :
    homeomorph p r = r := Subtype.ext (radial_fixed p hr)

@[simp] theorem homeomorph_zero (p : Parameters) : homeomorph p 0 = 0 :=
  Subtype.ext (radial_zero p)

theorem homeomorph_diagonal (p : Parameters) (hab : p.b = p.a) :
    homeomorph p = Homeomorph.refl ℝ≥0 := by
  ext r
  exact radial_diagonal p hab r

theorem homeomorph_le_b_iff (p : Parameters) (r : ℝ≥0) :
    (homeomorph p r : ℝ) ≤ p.b ↔ (r : ℝ) ≤ p.a := radial_le_b_iff p r

end Poincare4D.PositiveRadialCompactCollar
