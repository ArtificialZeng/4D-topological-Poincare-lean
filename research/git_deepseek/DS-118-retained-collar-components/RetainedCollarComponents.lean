import RegularCollarSource
import RetainedClosedComponents

open Set
open scoped unitInterval
open Poincare4D.RegularCollarAttachment

namespace Poincare4D.RetainedCollarComponents

variable {X : Type} [TopologicalSpace X]
variable {g : X → ℝ} {a b : ℝ} {hab : a ≤ b}
variable (C : ProductCollar g a b hab)

/-- The closed half-space cut out by the collar parameter. -/
def A (g : X → ℝ) (a : ℝ) : Set X := {x | a ≤ g x}

private theorem mem_times_of_unitInterval (q : level g a × times a b) (t : unitInterval) :
    a + (t : ℝ) * (q.2.val - a) ∈ Icc a b := by
  constructor
  · have ht : (0 : ℝ) ≤ (t : ℝ) := t.property.1
    have hd : 0 ≤ q.2.val - a := sub_nonneg.mpr q.2.property.1
    nlinarith [mul_nonneg ht hd]
  · have ht : (t : ℝ) ≤ 1 := t.property.2
    have hd : 0 ≤ q.2.val - a := sub_nonneg.mpr q.2.property.1
    have hq : q.2.val ≤ b := q.2.property.2
    nlinarith [mul_le_of_le_one_left hd ht]

private noncomputable def gamma (q : level g a × times a b) (t : unitInterval) : X :=
  (C.homeo (q.1, ⟨a + (t : ℝ) * (q.2.val - a), mem_times_of_unitInterval q t⟩)).val

private theorem continuous_gamma (q : level g a × times a b) :
    Continuous (gamma (C := C) q) := by
  unfold gamma
  have h2 : Continuous fun t : unitInterval =>
      (⟨a + (t : ℝ) * (q.2.val - a), mem_times_of_unitInterval q t⟩ : times a b) := by
    apply Continuous.subtype_mk
    · fun_prop
  have h1 : Continuous fun _ : unitInterval => q.1 := continuous_const
  exact continuous_subtype_val.comp (C.homeo.continuous.comp (h1.prodMk h2))

private theorem gamma_zero (q : level g a × times a b) :
    gamma (C := C) q (0 : unitInterval) = q.1.val := by
  rw [gamma]
  have harg :
      (q.1, (⟨a + ((0 : unitInterval) : ℝ) * (q.2.val - a),
        mem_times_of_unitInterval q (0 : unitInterval)⟩ : times a b)) =
        face g a b hab q.1 := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [face]
  rw [harg, C.face_value]

private theorem gamma_one (q : level g a × times a b) :
    gamma (C := C) q (1 : unitInterval) = (C.homeo q).val := by
  rw [gamma]
  have harg :
      (q.1, (⟨a + ((1 : unitInterval) : ℝ) * (q.2.val - a),
        mem_times_of_unitInterval q (1 : unitInterval)⟩ : times a b)) = q := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp
  rw [harg]

private theorem gamma_mem (q : level g a × times a b) (t : unitInterval) :
    gamma (C := C) q t ∈ A g a := by
  simp only [A, Set.mem_ofPred_eq]
  rw [gamma, C.level_value]
  have ht : (0 : ℝ) ≤ (t : ℝ) := t.property.1
  have hd : 0 ≤ q.2.val - a := sub_nonneg.mpr q.2.property.1
  nlinarith [mul_nonneg ht hd]

theorem product_collar_mem_component (q : level g a × times a b) :
    (C.homeo q).val ∈ connectedComponentIn (A g a) q.1.val := by
  let γ := gamma (C := C) q
  have hγ : Continuous γ := continuous_gamma (C := C) q
  have h0 : γ (0 : unitInterval) = q.1.val := gamma_zero (C := C) q
  have hmem : range γ ⊆ A g a := by
    rintro _ ⟨t, rfl⟩
    exact gamma_mem (C := C) q t
  have hsub : range γ ⊆ connectedComponentIn (A g a) q.1.val :=
    (isPreconnected_range hγ).subset_connectedComponentIn ⟨0, h0⟩ hmem
  have h1 : γ (1 : unitInterval) ∈ connectedComponentIn (A g a) q.1.val := hsub ⟨1, rfl⟩
  simpa [γ, gamma_one (C := C) q] using h1

theorem retained_product_collar_iff (q : level g a × times a b) :
    (C.homeo q).val ∈ Poincare4D.RetainedClosedComponents.retained (A g a) ↔
      q.1.val ∈ Poincare4D.RetainedClosedComponents.retained (A g a) := by
  have hcomp : connectedComponentIn (A g a) q.1.val =
      connectedComponentIn (A g a) (C.homeo q).val :=
    connectedComponentIn_eq (product_collar_mem_component (C := C) q)
  have hqbase : q.1.val ∈ A g a := by
    simp only [A, Set.mem_ofPred_eq]
    exact q.1.property.symm.le
  have hqimage : (C.homeo q).val ∈ A g a := by
    simp only [A, Set.mem_ofPred_eq]
    rw [C.level_value]
    exact q.2.property.1
  simp only [Poincare4D.RetainedClosedComponents.retained, Set.mem_ofPred_eq]
  rw [hcomp]
  exact ⟨fun h => ⟨hqbase, h.2⟩, fun h => ⟨hqimage, h.2⟩⟩

end Poincare4D.RetainedCollarComponents
