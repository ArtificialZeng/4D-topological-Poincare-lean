import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Sets.Opens
import Mathlib.Data.Real.Basic
open Set Topology TopologicalSpace

namespace T1
variable {W M A : Type*} [TopologicalSpace W] [TopologicalSpace M] [TopologicalSpace A]

theorem lower_symm_mem {g : W → ℝ} {s : ℝ} {O : Opens W} {O' : Opens M} (e : O ≃ₜ O') {Lw : Set M}
    (hlow : ∀ y : O, g y ≤ s ↔ (e y).val ∈ Lw) (y : {y : O' // y.val ∈ Lw}) : g (e.symm y.val).val ≤ s := by
  rw [hlow, e.apply_symm_apply]
  exact y.property

theorem lower_symm_open {g : W → ℝ} {s : ℝ} {O : Opens W} (H : A ≃ₜ ({x | g x ≤ s} : Set W))
    (x : O) (hx : g x.val ≤ s) : (H (H.symm ⟨x.val, hx⟩)).val ∈ O := by
  rw [H.apply_symm_apply]
  exact x.property

def lowerRestrict (g : W → ℝ) (s : ℝ) (O : Opens W) (O' : Opens M) (e : O ≃ₜ O') (Lw : Set M)
    (hlow : ∀ y : O, g y ≤ s ↔ (e y).val ∈ Lw) (H : A ≃ₜ ({x | g x ≤ s} : Set W)) :
    {z : A // (H z).val ∈ O} ≃ₜ {y : O' // y.val ∈ Lw} where
  toFun z := ⟨e ⟨(H z.val).val, z.property⟩, (hlow ⟨(H z.val).val, z.property⟩).1 (H z.val).property⟩
  invFun y := ⟨H.symm ⟨(e.symm y.val).val, lower_symm_mem e hlow y⟩,
    lower_symm_open H (e.symm y.val) (lower_symm_mem e hlow y)⟩
  left_inv z := by
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    simp
  continuous_toFun :=
    (e.continuous.comp ((continuous_subtype_val.comp (H.continuous.comp continuous_subtype_val)).subtype_mk
      _)).subtype_mk _
  continuous_invFun :=
    (H.symm.continuous.comp ((continuous_subtype_val.comp (e.symm.continuous.comp
      continuous_subtype_val)).subtype_mk _)).subtype_mk _

end T1
