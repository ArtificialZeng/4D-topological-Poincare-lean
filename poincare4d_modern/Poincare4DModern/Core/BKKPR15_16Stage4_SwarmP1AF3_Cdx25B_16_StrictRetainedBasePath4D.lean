import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_14_RetainedBasePath4D

/-! Uniform positive gap along an inner-base path between strictly retained
points, by constructing the path using slightly enlarged round holes. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private lemma cdx25B_exists_small_margin (s : Finset ℝ)
    (hpos : ∀ a ∈ s, 0 < a) : ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ε < a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert a s ha ih =>
    have hap := hpos a (Finset.mem_insert_self _ _)
    obtain ⟨ε, he, hs⟩ := ih (fun b hb => hpos b (Finset.mem_insert_of_mem hb))
    refine ⟨min (a/2) ε, lt_min (half_pos hap) he, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (min_le_left _ _).trans_lt (by linarith)
    · exact (min_le_right _ _).trans_lt (hs b hb)

set_option maxHeartbeats 600000 in
/-- Uniformly positive clearance along a path lying in the strict retained
interior, instead of merely avoiding the removed open disks. -/
theorem cdx25B_exists_strict_retainedBasePath
    {n : ℕ} {R : ℝ} {u : Fin n → Euc 2} {δ : Fin n → ℝ}
    (hR : 0 < R)
    (hδ : ∀ j, 0 < δ j) (hroom : ∀ j, ‖u j‖ + δ j < R)
    (hgap : Pairwise fun i j => δ i + δ j < ‖u i-u j‖)
    {a b : Euc 2}
    (ha : ‖a‖ < R) (hb : ‖b‖ < R)
    (ha_clear : ∀ j, δ j < ‖a-u j‖) (hb_clear : ∀ j, δ j < ‖b-u j‖) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : Path a b, ∀ t : unitInterval,
      ‖γ t‖ < R ∧ ∀ j, δ j + ε ≤ ‖γ t-u j‖ := by
  classical
  let S₁ : Finset ℝ := Finset.univ.image (fun j : Fin n => R - ‖u j‖ - δ j)
  let S₂ : Finset ℝ := Finset.univ.image (fun j : Fin n => ‖a-u j‖ - δ j)
  let S₃ : Finset ℝ := Finset.univ.image (fun j : Fin n => ‖b-u j‖ - δ j)
  let S₄ : Finset ℝ := (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).image
    (fun p => (‖u p.1-u p.2‖ - δ p.1 - δ p.2)/2)
  let S := S₁ ∪ S₂ ∪ S₃ ∪ S₄
  have hS : ∀ x ∈ S, 0 < x := by
    intro x hx
    simp only [S, Finset.mem_union] at hx
    rcases hx with ((h | h) | h) | h
    · rcases Finset.mem_image.mp h with ⟨j, _, rfl⟩
      linarith [hroom j]
    · rcases Finset.mem_image.mp h with ⟨j, _, rfl⟩
      linarith [ha_clear j]
    · rcases Finset.mem_image.mp h with ⟨j, _, rfl⟩
      linarith [hb_clear j]
    · rcases Finset.mem_image.mp h with ⟨p, hp, rfl⟩
      have hne := (Finset.mem_filter.mp hp).2
      linarith [hgap hne]
  obtain ⟨ε, hε, hsmall⟩ := cdx25B_exists_small_margin S hS
  have h1 (j : Fin n) : ε < R - ‖u j‖ - δ j :=
    hsmall _ (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
      (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))))))
  have h2 (j : Fin n) : ε < ‖a-u j‖ - δ j :=
    hsmall _ (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
      (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))))))
  have h3 (j : Fin n) : ε < ‖b-u j‖ - δ j :=
    hsmall _ (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))))
  have h4 (i j : Fin n) (hne : i ≠ j) : ε < (‖u i-u j‖ - δ i - δ j)/2 :=
    hsmall _ (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)))
  obtain ⟨γ, hγ⟩ := cdx25B_exists_retainedBasePath (u := u) (δ := fun j => δ j + ε)
    hR (fun j => add_pos (hδ j) hε)
    (fun j => by linarith [h1 j])
    (fun i j hne => by linarith [h4 i j hne]) ha hb
    (fun j => by linarith [h2 j]) (fun j => by linarith [h3 j])
  exact ⟨ε, hε, γ, hγ⟩

#print axioms cdx25B_exists_strict_retainedBasePath
end Poincare4DModern.Core
