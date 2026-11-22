import H3XSlideSteps
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false
namespace Poincare4D.H3X
open Matrix Sum

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]

theorem SlideProduct.reindex {M : Matrix ι ι ℤ} (h : SlideProduct M) (e : ι ≃ κ) :
    SlideProduct (reindexAlgEquiv ℤ ℤ e M) := by
  induction h with
  | one => simpa using (SlideProduct.one : SlideProduct (1 : Matrix κ κ ℤ))
  | slide t =>
    rw [← TransvectionStruct.toMatrix_reindexEquiv]
    exact SlideProduct.slide _
  | signs d hd =>
    change SlideProduct (Matrix.reindex e e (diagonal d))
    rw [reindex_apply, submatrix_diagonal]
    · exact SlideProduct.signs _ (fun i => hd (e.symm i))
    · exact e.symm.injective
  | mul _ _ hA hB =>
    rw [map_mul]
    exact SlideProduct.mul hA hB

theorem SlideProduct.extend {M : Matrix ι ι ℤ} (h : SlideProduct M) :
    SlideProduct (fromBlocks M 0 0 (1 : Matrix κ κ ℤ)) := by
  induction h with
  | one => rw [fromBlocks_one]; exact SlideProduct.one
  | slide t =>
    rw [← TransvectionStruct.toMatrix_sumInl]
    exact SlideProduct.slide _
  | signs d hd =>
    rw [← diagonal_one, fromBlocks_diagonal]
    exact SlideProduct.signs _ (Sum.rec hd (fun _ => isUnit_one))
  | @mul A B _ _ hA hB =>
    have h := SlideProduct.mul hA hB
    simpa [fromBlocks_multiply] using h

private theorem clear_unit_row (M : Matrix ι ι ℤ) (i j : ι)
    (hu : IsUnit (M i j)) :
    ∃ N, SlidePath M N ∧ (∀ k, N k j = M k j) ∧ ∀ k, k ≠ j → N i k = 0 := by
  classical
  have hs : M i j * M i j = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h <;> simp [h]
  have reduce : ∀ s : Finset ι, (∀ k ∈ s, k ≠ j) →
      ∃ N, SlidePath M N ∧ (∀ k, N k j = M k j) ∧
        (∀ k ∈ s, N i k = 0) ∧ (∀ k, k ∉ s → N i k = M i k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨M, .refl, fun _ => rfl, by simp, fun _ _ => rfl⟩
    | @insert k s hk ih =>
      intro h
      have hkj := h k (Finset.mem_insert_self k s)
      obtain ⟨N, pN, hp, hz, he⟩ := ih fun l hl => h l (Finset.mem_insert_of_mem hl)
      let coeff : ℤ := -(M i k * M i j)
      let D : Matrix ι ι ℤ := N * transvection j k coeff
      have hne (r l : ι) (hl : l ≠ k) : D r l = N r l :=
        mul_transvection_apply_of_ne _ _ _ _ hl _ _
      refine ⟨D, pN.trans (SlidePath.right_step N j k hkj.symm coeff),
        fun r => (hne r j hkj.symm).trans (hp r), ?_, ?_⟩
      · intro l hl
        rcases Finset.mem_insert.mp hl with e | hl
        · subst l
          change (N * transvection j k coeff) i k = 0
          rw [mul_transvection_apply_same, he k hk, hp]
          dsimp [coeff]
          linear_combination -(M i k) * hs
        · exact (hne i l (fun e => hk (e ▸ hl))).trans (hz l hl)
      · intro l hl
        exact (hne i l (fun e => hl (e ▸ Finset.mem_insert_self k s))).trans
          (he l fun hls => hl (Finset.mem_insert_of_mem hls))
  obtain ⟨N, pN, hp, hz, _⟩ := reduce (Finset.univ.erase j)
    (fun k hk => (Finset.mem_erase.mp hk).1)
  exact ⟨N, pN, hp, fun k hk => hz k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)⟩

private theorem generation_step {n : ℕ}
    (ih : ∀ A : Matrix (Fin n) (Fin n) ℤ, IsUnit A.det → SlideProduct A)
    (M : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℤ) (hu : IsUnit M.det) :
    SlideProduct M := by
  let j : Fin n ⊕ Fin 1 := inr 0
  obtain ⟨A, pA, _, hcol⟩ := clear_column M (IsUnit.ne_zero hu) j j
  have hc : A.toBlocks₁₂ = 0 := by
    ext i k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    exact hcol (inl i) (by simp [j])
  have hdet : IsUnit (A.toBlocks₁₁.det * A.toBlocks₂₂.det) := by
    rw [← det_fromBlocks_zero₁₂ A.toBlocks₁₁ A.toBlocks₂₁ A.toBlocks₂₂, ← hc,
      A.fromBlocks_toBlocks, pA.det]
    exact hu
  have hj : IsUnit (A j j) := by
    have h := isUnit_of_dvd_unit (dvd_mul_left _ _) hdet
    rw [det_unique] at h
    change IsUnit (A (inr (0 : Fin 1)) (inr (0 : Fin 1))) at h
    exact h
  obtain ⟨D, pD, hp, hrow⟩ := clear_unit_row A j j hj
  have hD₁₂ : D.toBlocks₁₂ = 0 := by
    ext i k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    exact (hp (inl i)).trans (hcol (inl i) (by simp [j]))
  have hD₂₁ : D.toBlocks₂₁ = 0 := by
    ext i k
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hrow (inl k) (by simp [j])
  have hDdet : IsUnit (D.toBlocks₁₁.det * D.toBlocks₂₂.det) := by
    rw [← det_fromBlocks_zero₁₂ D.toBlocks₁₁ D.toBlocks₂₁ D.toBlocks₂₂, ← hD₁₂,
      D.fromBlocks_toBlocks, pD.det, pA.det]
    exact hu
  have hDsmall := ih D.toBlocks₁₁ (isUnit_of_dvd_unit (dvd_mul_right _ _) hDdet)
  let d : Fin 1 → ℤ := fun k => D (inr k) (inr k)
  have hcorner : D.toBlocks₂₂ = diagonal d := by
    ext i k
    have he : i = k := Subsingleton.elim _ _
    subst k
    simp [d, toBlocks₂₂]
  have hd : ∀ k, IsUnit (d k) := by
    intro k
    have he : k = 0 := Subsingleton.elim _ _
    subst k
    change IsUnit (D j j)
    rwa [hp]
  have hsign : SlideProduct (fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) 0 0 (diagonal d)) := by
    rw [← diagonal_one, fromBlocks_diagonal]
    exact SlideProduct.signs _ (Sum.rec (fun _ => isUnit_one) hd)
  apply SlidePath.pullback (pA.trans pD)
  rw [← D.fromBlocks_toBlocks, hD₁₂, hD₂₁, hcorner]
  have hh := SlideProduct.mul (SlideProduct.extend (κ := Fin 1) hDsmall) hsign
  simpa [fromBlocks_multiply] using hh

theorem slide_generation : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ),
    IsUnit M.det → SlideProduct M := by
  intro n
  induction n with
  | zero =>
    intro M _
    have h : M = 1 := Subsingleton.elim _ _
    rw [h]
    exact SlideProduct.one
  | succ n ih =>
    intro M hu
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let f := reindexAlgEquiv ℤ ℤ e
    have h := generation_step ih (f.symm M) (by
      change IsUnit (reindexAlgEquiv ℤ ℤ e.symm M).det
      rwa [det_reindexAlgEquiv])
    have h' := h.reindex e
    exact f.apply_symm_apply M ▸ h'

theorem linear_basis_slide_generation {n : ℕ}
    (f : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) :
    SlideProduct f.toLinearMap.toMatrix' := by
  apply slide_generation
  rw [← isUnit_iff_isUnit_det]
  refine ⟨⟨f.toLinearMap.toMatrix', f.symm.toLinearMap.toMatrix', ?_, ?_⟩, rfl⟩
  · rw [← LinearMap.toMatrix'_comp]
    simp
  · rw [← LinearMap.toMatrix'_comp]
    simp

#print axioms slide_generation
#print axioms linear_basis_slide_generation
end Poincare4D.H3X
