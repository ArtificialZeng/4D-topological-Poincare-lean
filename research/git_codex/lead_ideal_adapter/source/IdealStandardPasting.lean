import IdealTreePaths
import DesignDecompositionRoot

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealAdapter
open Set Function Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.ActualDepthDesign
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- Paste arbitrary boundary-fixing self-homeomorphisms in the standard tubes.
The positions and frontier facts are the existing standard-tube ones. -/
theorem exists_standard_increment (T : LevelTree) (D : ℕ)
    (P : Vertex T D → Parameters ≃ₜ Parameters)
    (hP : ∀ w a, a ∈ boundaryP → P w a = a) :
    ∃ Δ : Parameters ≃ₜ Parameters,
      (∀ w a, Δ (stdPath T D w a) = stdPath T D w (P w a)) ∧
      (∀ x, x ∉ stdTubes T D → Δ x = x) := by
  let V : Pieces T D → Parameters :=
    Sum.elim (fun x => (x : Parameters)) (fun x => stdPath T D x.1 (P x.1 x.2))
  have hVc : Continuous V := continuous_sumElim.mpr ⟨continuous_subtype_val,
    continuous_sigma fun w => (continuous_stdPath T D w).comp (P w).continuous⟩
  have hs : Surjective V := by
    intro y
    by_cases hy : y ∈ stdTubes T D
    · obtain ⟨w, c, hc⟩ := mem_iUnion.mp hy
      refine ⟨Sum.inr ⟨w, (P w).symm c⟩, ?_⟩
      change stdPath T D w (P w ((P w).symm c)) = y
      rw [Homeomorph.apply_symm_apply, hc]
    · exact ⟨Sum.inl ⟨y, subset_closure hy⟩, rfl⟩
  have compat : ∀ p p' : Pieces T D, posE T D p = posE T D p' → V p = V p' := by
    have mix : ∀ (x : outerPiece T D) w b,
        (x : Parameters) = stdPath T D w b → (x : Parameters) = stdPath T D w (P w b) := by
      intro x w b h
      obtain ⟨c, hc, hcx⟩ := outer_tube_boundary T D x x.2 w ⟨b, h.symm⟩
      have hbc : b = c := injective_stdPath T D w (h.symm.trans hcx.symm)
      rw [hbc, hP w c hc, hcx]
    rintro (x | ⟨w, b⟩) (x' | ⟨w', b'⟩) h
    · exact h
    · exact mix x w' b' h
    · exact (mix x' w b h.symm).symm
    · change stdPath T D w b = stdPath T D w' b' at h
      by_cases hw : w = w'
      · subst hw
        have hb := injective_stdPath T D w h
        subst hb
        rfl
      · exact False.elim (disjoint_left.mp (disjoint_stdPath T D hw) ⟨b, rfl⟩ ⟨b', h.symm⟩)
  have sep : ∀ p p' : Pieces T D, V p = V p' → posE T D p = posE T D p' := by
    have mix : ∀ (x : outerPiece T D) w b,
        (x : Parameters) = stdPath T D w (P w b) → (x : Parameters) = stdPath T D w b := by
      intro x w b h
      obtain ⟨c, hc, hcx⟩ := outer_tube_boundary T D x x.2 w ⟨P w b, h.symm⟩
      have hbc : P w b = c := injective_stdPath T D w (h.symm.trans hcx.symm)
      have hb : b = c := (P w).injective (hbc.trans (hP w c hc).symm)
      rw [hb, hcx]
    rintro (x | ⟨w, b⟩) (x' | ⟨w', b'⟩) h
    · exact h
    · exact mix x w' b' h
    · exact (mix x' w b h.symm).symm
    · change stdPath T D w (P w b) = stdPath T D w' (P w' b') at h
      by_cases hw : w = w'
      · subst hw
        have hb := (P w).injective (injective_stdPath T D w h)
        subst hb
        rfl
      · exact False.elim (disjoint_left.mp (disjoint_stdPath T D hw) ⟨_, rfl⟩ ⟨_, h.symm⟩)
  obtain ⟨χ, hχc, hχ⟩ := Poincare4D.ActualBoundaryPsi.exists_glue (continuous_posE T D) hVc
    (surjective_posE T D) compat
  have hi := Poincare4D.ActualBoundaryPsi.glue_injective (surjective_posE T D) sep hχ
  have hsur : Surjective χ := fun y => by
    obtain ⟨p, hp⟩ := hs y
    exact ⟨posE T D p, (hχ p).trans hp⟩
  let Δ := hχc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective χ ⟨hi, hsur⟩)
  exact ⟨Δ, fun w a => hχ (Sum.inr ⟨w, a⟩), fun x hx => hχ (Sum.inl ⟨x, subset_closure hx⟩)⟩

/-- The pasted increment preserves every shallower indexed standard tube. -/
theorem standard_increment_image (T : LevelTree) (D : ℕ)
    (P : Vertex T D → Parameters ≃ₜ Parameters) (Δ : Parameters ≃ₜ Parameters)
    (htube : ∀ w a, Δ (stdPath T D w a) = stdPath T D w (P w a))
    (hoff : ∀ x, x ∉ stdTubes T D → Δ x = x)
    (d : ℕ) (hd : d ≤ D) (u : Vertex T d) :
    Δ '' range (stdPath T d u) = range (stdPath T d u) := by
  have hsym : ∀ w a, Δ.symm (stdPath T D w a) = stdPath T D w ((P w).symm a) := by
    intro w a
    rw [Homeomorph.symm_apply_eq, htube, Homeomorph.apply_symm_apply]
  have hsoff : ∀ x, x ∉ stdTubes T D → Δ.symm x = x := by
    intro x hx
    rw [Homeomorph.symm_apply_eq, hoff x hx]
  have forward : ∀ y ∈ range (stdPath T d u), Δ y ∈ range (stdPath T d u) := by
    intro y hy
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
    by_cases hy' : y ∈ stdTubes T (d + e)
    · obtain ⟨w, b, rfl⟩ := mem_iUnion.mp hy'
      rw [htube]
      rcases nested_or_disjoint T d e u w with h | h
      · have hh := stdPath_range_subset_ancestor T d e w
        rw [h] at hh
        exact hh ⟨_, rfl⟩
      · exact False.elim (disjoint_left.mp h ⟨b, rfl⟩ hy)
    · rw [hoff y hy']
      exact hy
  have backward : ∀ y ∈ range (stdPath T d u), Δ.symm y ∈ range (stdPath T d u) := by
    intro y hy
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
    by_cases hy' : y ∈ stdTubes T (d + e)
    · obtain ⟨w, b, rfl⟩ := mem_iUnion.mp hy'
      rw [hsym]
      rcases nested_or_disjoint T d e u w with h | h
      · have hh := stdPath_range_subset_ancestor T d e w
        rw [h] at hh
        exact hh ⟨_, rfl⟩
      · exact False.elim (disjoint_left.mp h ⟨b, rfl⟩ hy)
    · rw [hsoff y hy']
      exact hy
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact forward y hy
  · intro y hy
    exact ⟨Δ.symm y, backward y hy, Δ.apply_symm_apply y⟩

end Poincare4D.IdealAdapter
