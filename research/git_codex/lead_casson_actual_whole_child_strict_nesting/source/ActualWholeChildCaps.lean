import ActualWholeChildTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CassonDesignRealization.ArbitraryTree
open Set Metric Topology
open ArbitraryFinite (CompactHandle finitePair)
open FiniteKinkPorts (outerRadius outerRadius_pos OuterTorus)
open CassonMarkedFamily.Arbitrary (baseRescale)
open ActualSignedRamifiedDesignBridge (unglued childPoint cap_eq_finitePair_childPoint isOpen_childPoint_image)

theorem baseRescale_normal (q : ℕ) (x : CompactHandle q) : (baseRescale q x).2 = x.2 := rfl

theorem baseRescale_mem_unglued_iff (q : ℕ) (x : CompactHandle q) :
    baseRescale q x ∈ unglued 0 ↔ x ∈ unglued q := by
  have hp : 0 < outerRadius 0 / outerRadius q := div_pos (outerRadius_pos 0) (outerRadius_pos q)
  change ‖(outerRadius 0 / outerRadius q) • (x.1 : ℂ)‖ < outerRadius 0 ↔
    ‖(x.1 : ℂ)‖ < outerRadius q
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, div_mul_eq_mul_div,
    div_lt_iff₀ (outerRadius_pos q), mul_lt_mul_iff_right₀ (outerRadius_pos 0)]

theorem baseRescale_image_unglued (q : ℕ) :
    baseRescale q '' unglued q = unglued 0 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (baseRescale_mem_unglued_iff q y).mpr hy
  · intro hx
    refine ⟨(baseRescale q).symm x, (baseRescale_mem_unglued_iff q _).mp ?_, (baseRescale q).apply_symm_apply x⟩
    rwa [(baseRescale q).apply_symm_apply]

private theorem baseRescale_zero (x : CompactHandle 0) : baseRescale 0 x = x := by
  apply Prod.ext
  · apply Subtype.ext
    change (outerRadius 0 / outerRadius 0) • (x.1 : ℂ) = (x.1 : ℂ)
    rw [div_self (outerRadius_pos 0).ne', one_smul]
  · rfl

variable {n : ℕ}

/-- The original cap at any child count has the original zero-count
adjunction read after changing its base radius alone. -/
theorem cap_eq_childPoint_rescale (sign : Fin n → Bool) (k : Fin n) (q : ℕ)
    (x : CompactHandle q) :
    cap sign k q x = finitePair sign (childPoint sign k (baseRescale q x)) := by
  have hx : capCoordinates 0 (baseRescale q x) = capCoordinates q x := by
    simp only [capCoordinates, Homeomorph.trans_apply, baseRescale_zero]
  change finitePair sign (CoreFramedTubeBridge.childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
    ⟨k, capCoordinates q x⟩) = _
  rw [← cap_eq_finitePair_childPoint]
  change _ = finitePair sign (CoreFramedTubeBridge.childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
    ⟨k, capCoordinates 0 (baseRescale q x)⟩)
  rw [hx]

theorem isOpen_cap_unglued (sign : Fin n → Bool) (k : Fin n) (q : ℕ) :
    IsOpen (cap sign k q '' unglued q) := by
  have hf : (cap sign k q : CompactHandle q → CompactHandle n) =
      finitePair sign ∘ childPoint sign k ∘ baseRescale q :=
    funext (cap_eq_childPoint_rescale sign k q)
  rw [hf, image_comp, image_comp, baseRescale_image_unglued]
  exact (finitePair sign).isOpenMap _ (isOpen_childPoint_image sign k)

/-- The entire child cap is away from the parent's attaching base sphere.
The normal coordinate remains in the full closed disk. -/
theorem range_cap_subset_unglued (sign : Fin n → Bool) (k : Fin n) (q : ℕ) :
    range (cap sign k q) ⊆ unglued n := by
  rintro y ⟨x, rfl⟩
  let p := cap sign k q x
  change ‖(p.1 : ℂ)‖ < outerRadius n
  apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.property)
  intro he
  let a : OuterTorus n := (⟨p.1.val, mem_sphere_zero_iff_norm.mpr he⟩, p.2)
  exact outer_not_mem_cap sign k q a ⟨x, rfl⟩

end Poincare4D.CassonDesignRealization.ArbitraryTree
