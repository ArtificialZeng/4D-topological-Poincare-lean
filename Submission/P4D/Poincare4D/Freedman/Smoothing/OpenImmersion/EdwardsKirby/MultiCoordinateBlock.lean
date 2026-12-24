import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.RadialFixedExterior
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ParametricRadialCompactification
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ParametricAlexander
import Mathlib.Topology.Piecewise
import Mathlib.Topology.UnitInterval

noncomputable section

/-! Actual identity extension from a finite-coordinate closed rectangular
block in the native four-dimensional sup-norm space. This supplies the
common operator for index-two and index-three attaching sides. The bounded
boundary-fixed block homeomorphisms are genuine upstream input; no desired
whole-space extension or deformation is assumed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Metric Topology

namespace MultiCoordinateBlock

abbrev E4 := Fin 4 → ℝ

def carrier (I : Finset (Fin 4)) : Set E4 := {x | ∀ i ∈ I, |x i| ≤ 1}
abbrev Block (I : Finset (Fin 4)) := carrier I

def boundary (I : Finset (Fin 4)) : Set (Block I) :=
  {x | ∃ i ∈ I, |x.1 i| = 1}

def zero (I : Finset (Fin 4)) : Block I := ⟨0, by intro i _; simp⟩

theorem block_nonempty (I : Finset (Fin 4)) : Nonempty (Block I) := ⟨zero I⟩

/-- The selected coordinates, with every unselected coordinate zero. Its
native norm is the maximum of the selected absolute coordinates (and zero). -/
def projection (I : Finset (Fin 4)) (x : E4) : E4 := fun i => if i ∈ I then x i else 0

theorem continuous_projection (I : Finset (Fin 4)) : Continuous (projection I) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ I
  · simpa only [projection, ite_eq_left hi] using (continuous_apply i : Continuous (fun x : E4 => x i))
  · simpa only [projection, ite_eq_right hi] using (continuous_const : Continuous (fun _ : E4 => (0 : ℝ)))

theorem mem_carrier_iff (I : Finset (Fin 4)) (x : E4) :
    x ∈ carrier I ↔ ‖projection I x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · intro hx i
    by_cases hi : i ∈ I
    · simpa [projection, hi, Real.norm_eq_abs] using hx i hi
    · simp [projection, hi]
  · intro hx i hi
    simpa [projection, hi, Real.norm_eq_abs] using hx i

theorem boundary_iff (I : Finset (Fin 4)) (x : Block I) :
    x ∈ boundary I ↔ ‖projection I x.1‖ = 1 := by
  have hle := (mem_carrier_iff I x.1).mp x.property
  constructor
  · rintro ⟨i, hi, hx⟩
    have hl := norm_le_pi_norm (projection I x.1) i
    simp only [projection, ite_eq_left hi, Real.norm_eq_abs, hx] at hl
    exact le_antisymm hle hl
  · intro he
    by_contra hn
    have hlt : ‖projection I x.1‖ < 1 := by
      apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
      intro i
      by_cases hi : i ∈ I
      · simp only [projection, ite_eq_left hi, Real.norm_eq_abs]
        exact lt_of_le_of_ne (x.property i hi) (fun hx => hn ⟨i, hi, hx⟩)
      · simp [projection, hi]
    linarith

/-- Literal coordinatewise clamp, retaining every unselected coordinate. -/
def clamp (I : Finset (Fin 4)) (x : E4) : Block I :=
  ⟨fun i => if i ∈ I then max (-1) (min 1 (x i)) else x i, by
    intro i hi
    simp only [ite_eq_left hi]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

theorem continuous_clamp (I : Finset (Fin 4)) : Continuous (clamp I) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  by_cases hi : i ∈ I
  · simpa only [ite_eq_left hi] using
      (continuous_const.max (continuous_const.min (continuous_apply i :
        Continuous (fun x : E4 => x i))))
  · simpa only [ite_eq_right hi] using (continuous_apply i : Continuous (fun x : E4 => x i))

@[simp] theorem clamp_val (I : Finset (Fin 4)) (x : Block I) : clamp I x.1 = x := by
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ I
  · have hx := abs_le.mp (x.property i hi)
    simp only [clamp, ite_eq_left hi, min_eq_right hx.2, max_eq_right hx.1]
  · simp only [clamp, ite_eq_right hi]

private def extensionMap (I : Finset (Fin 4)) (h : Block I ≃ₜ Block I) (x : E4) : E4 :=
  if ‖projection I x‖ ≤ 1 then (h (clamp I x)).1 else x

private theorem extensionMap_mem (I : Finset (Fin 4)) (h : Block I ≃ₜ Block I)
    (x : Block I) : extensionMap I h x.1 = (h x).1 := by
  rw [extensionMap, ite_eq_left ((mem_carrier_iff I x.1).mp x.property), clamp_val]

private theorem extensionMap_notMem (I : Finset (Fin 4)) (h : Block I ≃ₜ Block I)
    {x : E4} (hx : x ∉ carrier I) : extensionMap I h x = x := by
  rw [extensionMap, ite_eq_right (fun hn => hx ((mem_carrier_iff I x).mpr hn))]

private theorem extensionMap_left_inv (I : Finset (Fin 4)) (h : Block I ≃ₜ Block I) :
    Function.LeftInverse (extensionMap I h.symm) (extensionMap I h) := by
  intro x
  by_cases hx : x ∈ carrier I
  · let y : Block I := ⟨x, hx⟩
    change extensionMap I h.symm (extensionMap I h y.1) = y.1
    rw [extensionMap_mem, extensionMap_mem, h.symm_apply_apply]
  · rw [extensionMap_notMem I h hx, extensionMap_notMem I h.symm hx]

private theorem continuous_extensionMap {P : Type*} [TopologicalSpace P]
    (I : Finset (Fin 4)) (h : P → Block I ≃ₜ Block I)
    (hc : Continuous (fun q : P × Block I => h q.1 q.2))
    (hfix : ∀ p x, x ∈ boundary I → h p x = x) :
    Continuous (fun q : P × E4 => extensionMap I (h q.1) q.2) := by
  have hh : Continuous (fun q : P × E4 => (h q.1 (clamp I q.2)).1) :=
    continuous_subtype_val.comp
      (hc.comp (continuous_fst.prodMk ((continuous_clamp I).comp continuous_snd)))
  apply hh.if_le continuous_snd ((continuous_projection I).comp continuous_snd).norm continuous_const
  intro q hq
  let x : Block I := ⟨q.2, (mem_carrier_iff I q.2).mpr hq.le⟩
  have he : clamp I q.2 = x := clamp_val I x
  change (h q.1 (clamp I q.2)).1 = q.2
  rw [he, hfix q.1 x ((boundary_iff I x).mpr hq)]

/-- Constructed whole-R4 identity extension of the actual boundary-fixed
block homeomorphism. Its inverse is the identical construction on h.symm. -/
def identityExtension (I : Finset (Fin 4)) (h : Block I ≃ₜ Block I)
    (hfix : ∀ x, x ∈ boundary I → h x = x) : E4 ≃ₜ E4 where
  toFun := extensionMap I h
  invFun := extensionMap I h.symm
  left_inv := extensionMap_left_inv I h
  right_inv := extensionMap_left_inv I h.symm
  continuous_toFun := by
    have hc := continuous_extensionMap (P := Unit) I (fun _ => h)
      (h.continuous.comp continuous_snd) (fun _ => hfix)
    exact hc.comp ((continuous_const : Continuous (fun _ : E4 => ())).prodMk continuous_id)
  continuous_invFun := by
    have hi : ∀ x, x ∈ boundary I → h.symm x = x := by
      intro x hx
      exact h.injective ((h.apply_symm_apply x).trans (hfix x hx).symm)
    have hc := continuous_extensionMap (P := Unit) I (fun _ => h.symm)
      (h.symm.continuous.comp continuous_snd) (fun _ => hi)
    exact hc.comp ((continuous_const : Continuous (fun _ : E4 => ())).prodMk continuous_id)

@[simp] theorem identityExtension_mem (I : Finset (Fin 4)) (h : Block I ≃ₜ Block I)
    (hfix : ∀ x, x ∈ boundary I → h x = x) (x : Block I) :
    identityExtension I h hfix x.1 = (h x).1 := extensionMap_mem I h x

@[simp] theorem identityExtension_symm_mem (I : Finset (Fin 4)) (h : Block I ≃ₜ Block I)
    (hfix : ∀ x, x ∈ boundary I → h x = x) (x : Block I) :
    (identityExtension I h hfix).symm x.1 = (h.symm x).1 := extensionMap_mem I h.symm x

theorem identityExtension_outside (I : Finset (Fin 4)) (h : Block I ≃ₜ Block I)
    (hfix : ∀ x, x ∈ boundary I → h x = x) {x : E4} (hx : x ∉ carrier I) :
    identityExtension I h hfix x = x ∧ (identityExtension I h hfix).symm x = x :=
  ⟨extensionMap_notMem I h hx, extensionMap_notMem I h.symm hx⟩

/-- Every selected full coordinate exterior is fixed, including its whole
attaching face. No coordinatewise interior preservation is required. -/
theorem identityExtension_coordinate_exterior (I : Finset (Fin 4))
    (h : Block I ≃ₜ Block I) (hfix : ∀ x, x ∈ boundary I → h x = x)
    (i : Fin 4) (hi : i ∈ I) :
    EqOn (identityExtension I h hfix) id {x | 1 ≤ |x i|} ∧
    EqOn (identityExtension I h hfix).symm id {x | 1 ≤ |x i|} := by
  have hf : EqOn (identityExtension I h hfix) id {x | 1 ≤ |x i|} := by
    intro x hx
    by_cases hm : x ∈ carrier I
    · let y : Block I := ⟨x, hm⟩
      change identityExtension I h hfix y.1 = y.1
      rw [identityExtension_mem, hfix y ⟨i, hi, le_antisymm (hm i hi) hx⟩]
    · exact (identityExtension_outside I h hfix hm).1
  exact ⟨hf, (identityExtension I h hfix).symm_eqOn_of_eqOn_id hf⟩

theorem identityExtension_bound (I : Finset (Fin 4)) (h : Block I ≃ₜ Block I)
    (hfix : ∀ x, x ∈ boundary I → h x = x) {C : ℝ}
    (hb : ∀ x, ‖(h x).1 - x.1‖ ≤ C) (x : E4) :
    ‖identityExtension I h hfix x - x‖ ≤ C ∧
    ‖(identityExtension I h hfix).symm x - x‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb (zero I))
  by_cases hx : x ∈ carrier I
  · constructor
    · rw [identityExtension_mem I h hfix (⟨x, hx⟩ : Block I)]
      exact hb ⟨x, hx⟩
    · rw [identityExtension_symm_mem I h hfix (⟨x, hx⟩ : Block I)]
      simpa only [h.apply_symm_apply, norm_sub_rev] using hb (h.symm ⟨x, hx⟩)
  · rw [(identityExtension_outside I h hfix hx).1,
      (identityExtension_outside I h hfix hx).2, sub_self, norm_zero]
    exact ⟨hC, hC⟩

theorem identityExtension_refl (I : Finset (Fin 4)) (h : Block I ≃ₜ Block I)
    (hfix : ∀ x, x ∈ boundary I → h x = x) (hh : h = Homeomorph.refl (Block I)) :
    identityExtension I h hfix = Homeomorph.refl E4 := by
  apply Homeomorph.ext
  intro x
  by_cases hx : x ∈ carrier I
  · rw [identityExtension_mem I h hfix (⟨x, hx⟩ : Block I), hh]
    rfl
  · exact (identityExtension_outside I h hfix hx).1

theorem continuous_identityExtension {P : Type*} [TopologicalSpace P]
    (I : Finset (Fin 4)) (h : P → Block I ≃ₜ Block I)
    (hc : Continuous (fun q : P × Block I => h q.1 q.2))
    (hci : Continuous (fun q : P × Block I => (h q.1).symm q.2))
    (hfix : ∀ p x, x ∈ boundary I → h p x = x) :
    Continuous (fun q : P × E4 => identityExtension I (h q.1) (hfix q.1) q.2) ∧
    Continuous (fun q : P × E4 => (identityExtension I (h q.1) (hfix q.1)).symm q.2) := by
  refine ⟨continuous_extensionMap I h hc hfix, ?_⟩
  apply continuous_extensionMap I (fun p => (h p).symm) hci
  intro p x hx
  exact (h p).injective (((h p).apply_symm_apply x).trans (hfix p x hx).symm)

/-- The accepted single-coordinate preservation lemma applied at every
selected coordinate retains the entire intersected rectangular block. -/
theorem mapsTo_block_of_fixed_exteriors (I : Finset (Fin 4)) (f : E4 ≃ₜ E4)
    (hfix : ∀ i ∈ I, EqOn f id {x | 1 ≤ |x i|}) :
    MapsTo f (carrier I) (carrier I) ∧ MapsTo f.symm (carrier I) (carrier I) := by
  constructor
  · intro x hx i hi
    exact ((f.mapsTo_closed_coordinate_slab_of_fixed_exterior i 1 (hfix i hi)).1
      (hx i hi))
  · intro x hx i hi
    exact ((f.mapsTo_closed_coordinate_slab_of_fixed_exterior i 1 (hfix i hi)).2
      (hx i hi))

/-- The actual unscaled, full-dimensional radial compactification preserves
this block and fixes its whole attaching boundary, in both directions. -/
theorem radial_identityExtension_preserves (I : Finset (Fin 4))
    (h : Block I ≃ₜ Block I) (hfix : ∀ x, x ∈ boundary I → h x = x)
    {C : ℝ} (hb : ∀ x, ‖(h x).1 - x.1‖ ≤ C) :
    let H := identityExtension I h hfix
    let hH := fun x => (identityExtension_bound I h hfix hb x).1
    let K := H.radialCompactification hH
    (MapsTo K (carrier I) (carrier I) ∧ MapsTo K.symm (carrier I) (carrier I)) ∧
      ∀ (x : Block I), x ∈ boundary I → K x.1 = x.1 ∧ K.symm x.1 = x.1 := by
  intro H hH K
  have he (i : Fin 4) (hi : i ∈ I) :
      EqOn K id {x | 1 ≤ |x i|} ∧ EqOn K.symm id {x | 1 ≤ |x i|} :=
    H.radialCompactification_coordinate_exterior hH i 1
      (identityExtension_coordinate_exterior I h hfix i hi).1
  refine ⟨mapsTo_block_of_fixed_exteriors I K (fun i hi => (he i hi).1), ?_⟩
  intro x hx
  obtain ⟨i, hi, hx⟩ := hx
  exact ⟨(he i hi).1 (by change 1 ≤ |x.1 i|; rw [hx]),
    (he i hi).2 (by change 1 ≤ |x.1 i|; rw [hx])⟩

end MultiCoordinateBlock
