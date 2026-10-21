import Geometric23CancellationTarget

/-!
# CX-CLAUDE-W11 checkpoint 1: dome absorption (proof)

The fibrewise rescaling `(z, t) ↦ (z, (t+1)/(φ z+1) - 1)` with inverse `(z, s) ↦ (z, (s+1)(φ z+1) - 1)` carries the
region under a continuous profile `φ ≥ 0` onto the slab. It fixes the lower face, is the identity where `φ = 0`, and
sends the top graph to the top face.

This is the final absorption step of the topological Morse cancellation lemma, applied once a cancelling 2/3 pair
is in standard position. The realization transfer and the model geometry remain OPEN (see REPORT.md).
-/

noncomputable section
set_option autoImplicit false
open Set Topology

namespace Poincare4D.Geometric23Cancellation

universe u

variable {B : Type u} [TopologicalSpace B] (φ : B → ℝ)

/-- Fibrewise forward rescaling. -/
def fwd (p : B × ℝ) : B × ℝ := (p.1, (p.2+1)/(φ p.1+1)-1)

/-- Fibrewise inverse rescaling. -/
def bwd (p : B × ℝ) : B × ℝ := (p.1, (p.2+1)*(φ p.1+1)-1)

variable {φ}

omit [TopologicalSpace B] in
theorem fwd_mem (h0 : ∀ z, 0 ≤ φ z) {p : B × ℝ} (hp : p ∈ domeRegion φ) : fwd φ p ∈ slab B := by
  obtain ⟨h1, h2⟩ := hp
  have hpos : 0 < φ p.1+1 := by linarith [h0 p.1]
  refine ⟨?_, ?_⟩
  · show -1 ≤ (p.2+1)/(φ p.1+1)-1
    have : 0 ≤ (p.2+1)/(φ p.1+1) := div_nonneg (by linarith) hpos.le
    linarith
  · show (p.2+1)/(φ p.1+1)-1 ≤ 0
    have : (p.2+1)/(φ p.1+1) ≤ 1 := (div_le_one hpos).2 (by linarith)
    linarith

omit [TopologicalSpace B] in
theorem bwd_mem (h0 : ∀ z, 0 ≤ φ z) {p : B × ℝ} (hp : p ∈ slab B) : bwd φ p ∈ domeRegion φ := by
  obtain ⟨h1, h2⟩ := hp
  have hpos : 0 < φ p.1+1 := by linarith [h0 p.1]
  refine ⟨?_, ?_⟩
  · show -1 ≤ (p.2+1)*(φ p.1+1)-1
    have : 0 ≤ (p.2+1)*(φ p.1+1) := mul_nonneg (by linarith) hpos.le
    linarith
  · show (p.2+1)*(φ p.1+1)-1 ≤ φ (bwd φ p).1
    show (p.2+1)*(φ p.1+1)-1 ≤ φ p.1
    nlinarith

omit [TopologicalSpace B] in
theorem bwd_fwd (h0 : ∀ z, 0 ≤ φ z) (p : B × ℝ) : bwd φ (fwd φ p) = p := by
  have hne : φ p.1+1 ≠ 0 := by linarith [h0 p.1]
  refine Prod.ext rfl ?_
  show ((p.2+1)/(φ p.1+1)-1+1)*(φ p.1+1)-1 = p.2
  field_simp
  ring

omit [TopologicalSpace B] in
theorem fwd_bwd (h0 : ∀ z, 0 ≤ φ z) (p : B × ℝ) : fwd φ (bwd φ p) = p := by
  have hne : φ p.1+1 ≠ 0 := by linarith [h0 p.1]
  refine Prod.ext rfl ?_
  show ((p.2+1)*(φ p.1+1)-1+1)/(φ p.1+1)-1 = p.2
  field_simp
  ring

theorem continuous_fwd (hφ : Continuous φ) (h0 : ∀ z, 0 ≤ φ z) : Continuous (fwd φ) :=
  continuous_fst.prodMk
    (((continuous_snd.add continuous_const).div ((hφ.comp continuous_fst).add continuous_const)
      fun p => ne_of_gt (show 0 < φ p.1+1 by linarith [h0 p.1])).sub continuous_const)

theorem continuous_bwd (hφ : Continuous φ) : Continuous (bwd φ) :=
  continuous_fst.prodMk
    (((continuous_snd.add continuous_const).mul
      ((hφ.comp continuous_fst).add continuous_const)).sub continuous_const)

/-- **Dome absorption.** The literal homeomorphism with all four boundary properties. -/
def domeAbsorption (hφ : Continuous φ) (h0 : ∀ z, 0 ≤ φ z) : DomeAbsorption φ where
  h :=
    { toFun := fun p => ⟨fwd φ p, fwd_mem h0 p.2⟩
      invFun := fun p => ⟨bwd φ p, bwd_mem h0 p.2⟩
      left_inv := fun p => Subtype.ext (bwd_fwd h0 p)
      right_inv := fun p => Subtype.ext (fwd_bwd h0 p)
      continuous_toFun := ((continuous_fwd hφ h0).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_bwd hφ).comp continuous_subtype_val).subtype_mk _ }
  base := fun _ => rfl
  lower_fixed := by
    intro p hp
    refine Prod.ext rfl ?_
    show ((p : B × ℝ).2+1)/(φ (p : B × ℝ).1+1)-1 = (p : B × ℝ).2
    rw [hp]
    simp
  outside_fixed := by
    intro p hp
    refine Prod.ext rfl ?_
    show ((p : B × ℝ).2+1)/(φ (p : B × ℝ).1+1)-1 = (p : B × ℝ).2
    rw [hp]
    simp
  top_to_top := by
    intro p hp
    have hne : φ (p : B × ℝ).1+1 ≠ 0 := by linarith [h0 (p : B × ℝ).1]
    show ((p : B × ℝ).2+1)/(φ (p : B × ℝ).1+1)-1 = 0
    rw [hp, div_self hne]
    ring

/-- **CX-CLAUDE-W11 checkpoint 1.** -/
theorem domeAbsorptionTarget_holds : domeAbsorptionTarget.{u} := by
  intro B _ φ hφ h0
  exact ⟨domeAbsorption hφ h0⟩

end Poincare4D.Geometric23Cancellation

#print axioms Poincare4D.Geometric23Cancellation.domeAbsorptionTarget_holds
