import CappedEndTransfer

/-! Explicit radial product coordinates which are the identity on the lower
half collar. This makes the proper radial slide compatible with a correction
of the original inverse homotopy along the actual bottom face. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperCobordism
open Set Metric Topology
open scoped ContinuousMap

def collarTime (t : unitInterval) : unitInterval :=
  ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, by
    apply max_le _ (by norm_num)
    linarith [t.property.2]⟩

theorem continuous_collarTime : Continuous collarTime := by
  apply Continuous.subtype_mk
  change Continuous (fun t : unitInterval => max (2 * (t : ℝ) - 1) 0)
  fun_prop

theorem collarTime_lt_one {t : unitInterval} (ht : t < 1) : collarTime t < 1 := by
  change max (2 * (t : ℝ) - 1) 0 < 1
  apply max_lt _ (by norm_num)
  change (t : ℝ) < 1 at ht
  linarith

theorem collarTime_low {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) : collarTime t = 0 := by
  apply Subtype.ext
  change max (2 * (t : ℝ) - 1) 0 = 0
  exact max_eq_right (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def collaredCapPoint (z : StandardCap E) : StandardCap E :=
  ⟨(z.val.1, collarTime z.val.2), z.property.elim
    (fun ht => Or.inl (collarTime_lt_one ht)) Or.inr⟩

omit [NormedSpace ℝ E] in
theorem continuous_collaredCapPoint : Continuous (collaredCapPoint (E := E)) := by
  apply Continuous.subtype_mk
  exact (continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_collarTime.comp (continuous_snd.comp continuous_subtype_val))

def collaredCapRadial (z : StandardCap E) : E := capRadial (collaredCapPoint z)

theorem continuous_collaredCapRadial : Continuous (collaredCapRadial (E := E)) :=
  continuous_capRadial.comp continuous_collaredCapPoint

def collaredCapUnradial (z : E × unitInterval) : StandardCap E :=
  ⟨((capUnradial (z.1, collarTime z.2)).val.1, z.2), by
    by_cases ht : z.2 < 1
    · exact Or.inl ht
    · have he : z.2 = 1 := le_antisymm z.2.property.2 (le_of_not_gt ht)
      have hτ : collarTime z.2 = 1 := by apply Subtype.ext; norm_num [collarTime, he]
      have hp := (capUnradial (z.1, collarTime z.2)).property
      rcases hp with ht' | hx
      · exact False.elim ((not_lt_of_ge (show (1 : unitInterval) ≤ 1 from le_rfl)) (hτ ▸ ht'))
      · exact Or.inr hx⟩

/-- Actual product coordinates, with no radial motion on the lower half. -/
def collaredCapEquiv : StandardCap E ≃ₜ E × unitInterval where
  toFun z := (collaredCapRadial z, z.val.2)
  invFun := collaredCapUnradial
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change (capUnradial (capRadial (collaredCapPoint z), collarTime z.val.2)).val.1 = z.val.1
      have hh := congrArg (fun w : StandardCap E => w.val.1)
        (standardCapEquiv.symm_apply_apply (collaredCapPoint z))
      exact hh
    · rfl
  right_inv z := by
    apply Prod.ext
    · have hp : collaredCapPoint (collaredCapUnradial z) =
          capUnradial (z.1, collarTime z.2) := Subtype.ext rfl
      change capRadial (collaredCapPoint (collaredCapUnradial z)) = z.1
      rw [hp]
      exact congrArg Prod.fst (standardCapEquiv.apply_symm_apply (z.1, collarTime z.2))
    · rfl
  continuous_toFun := continuous_collaredCapRadial.prodMk (by fun_prop)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (((continuous_fst.comp continuous_subtype_val).comp
      (standardCapEquiv.symm.continuous.comp
        (continuous_fst.prodMk (continuous_collarTime.comp continuous_snd)))).prodMk continuous_snd)

theorem collaredCapRadial_low (z : StandardCap E) (ht : (z.val.2 : ℝ) ≤ 1 / 2) :
    collaredCapRadial z = z.val.1 := by
  change (1 - (collarTime z.val.2 : ℝ) * min ‖z.val.1‖ 1)⁻¹ • z.val.1 = _
  rw [collarTime_low ht]
  simp

def collaredBottomMap : C(StandardCap E, StandardCap E) :=
  ⟨fun z => collaredCapEquiv.symm (collaredCapRadial z, 0),
    collaredCapEquiv.symm.continuous.comp
      (continuous_collaredCapRadial.prodMk continuous_const)⟩

def collaredBottomSlide : (ContinuousMap.id (StandardCap E)).Homotopy collaredBottomMap where
  toFun z := collaredCapEquiv.symm
    (collaredCapRadial z.2, slideTime 0 (z.1, z.2.val.2))
  continuous_toFun := collaredCapEquiv.symm.continuous.comp
    ((continuous_collaredCapRadial.comp continuous_snd).prodMk (by dsimp [slideTime]; fun_prop))
  map_zero_left z := by
    have ht : slideTime 0 (0, z.val.2) = z.val.2 := Subtype.ext (by simp [slideTime])
    rw [ht]
    exact collaredCapEquiv.symm_apply_apply z
  map_one_left z := by
    have ht : slideTime 0 (1, z.val.2) = 0 := Subtype.ext (by simp [slideTime])
    rw [ht]
    rfl

theorem proper_collaredBottomSlide : IsProperMap (collaredBottomSlide (E := E)) :=
  collaredCapEquiv.symm.isProperMap.comp
    ((proper_product_slide (X := E) 0).comp
      (isProperMap_id.prodMap collaredCapEquiv.isProperMap))

theorem collaredBottomSlide_height (s : unitInterval) (z : StandardCap E) :
    (collaredBottomSlide (s, z)).val.2 = slideTime 0 (s, z.val.2) := rfl

/-- On the entire lower half the proper slide is exactly vertical. -/
theorem collaredBottomSlide_low (s : unitInterval) (z : StandardCap E)
    (ht : (z.val.2 : ℝ) ≤ 1 / 2) :
    (collaredBottomSlide (s, z)).val.1 = z.val.1 := by
  have hs : ((slideTime 0 (s, z.val.2)) : ℝ) ≤ 1 / 2 := by
    dsimp [slideTime]
    nlinarith [s.property.1, s.property.2, z.val.2.property.1]
  change capScale (collaredCapRadial z, collarTime (slideTime 0 (s, z.val.2))) •
    collaredCapRadial z = z.val.1
  rw [collarTime_low hs, collaredCapRadial_low z ht]
  simp [capScale]

end Poincare4D.ProperCobordism
