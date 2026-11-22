import H3XSlideBands
import H3XUnitPasses

/-! C3 sends each elementary factor to one geometric step.
F:3843, with the actual marked same-triad export at every step. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton H2R5 Matrix

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}

structure GeometricUnitSteps (i : ℕ) : Prop where
  band : ∀ (M : DMatrix (B := B) i) (S : PassPresentation (B := B) i M)
    (t : TransvectionStruct (DIndex (B := B) i) ℤ),
    (t.c = 1 ∨ t.c = -1) → BandSlideLeaf S t
  reversal : ∀ (M : DMatrix (B := B) i) (S : PassPresentation (B := B) i M)
    (k : DIndex (B := B) i), SignReexportLeaf S (fun j => if j = k then -1 else 1)

theorem passPresentation_of_unit_product {i : ℕ} (H : GeometricUnitSteps (B := B) i)
    {A : DMatrix (B := B) i} (h : UnitPassProduct A) :
    ∀ (M : DMatrix (B := B) i), PassPresentation (B := B) i M →
      Nonempty (PassPresentation (B := B) i (M * A)) := by
  induction h with
  | one =>
    intro M S
    simpa using (show Nonempty (PassPresentation (B := B) i M) from ⟨S⟩)
  | plus k l hkl =>
    intro M S
    obtain ⟨S', _, _⟩ := H.band M S ⟨k,l,hkl,1⟩ (Or.inl rfl)
    exact ⟨S'⟩
  | minus k l hkl =>
    intro M S
    obtain ⟨S', _, _⟩ := H.band M S ⟨k,l,hkl,-1⟩ (Or.inr rfl)
    exact ⟨S'⟩
  | reverse k =>
    intro M S
    obtain ⟨S', _⟩ := H.reversal M S k
    exact ⟨S'⟩
  | mul _ _ hA hB =>
    intro M S
    obtain ⟨S'⟩ := hA M S
    obtain ⟨S''⟩ := hB _ S'
    rw [← Matrix.mul_assoc]
    exact ⟨S''⟩

theorem c3_of_bands_and_reversals (i : ℕ)
    (f : (DIndex (B := B) i → ℤ) ≃ₗ[ℤ] (DIndex (B := B) i → ℤ))
    (H : GeometricUnitSteps (B := B) i) :
    Nonempty (PassPresentation (B := B) i f.toLinearMap.toMatrix') := by
  simpa using passPresentation_of_unit_product H
    (unit_pass_of_product (linear_basis_slide_generation f)) 1 (initialPassPresentation i)

#print axioms c3_of_bands_and_reversals
end Poincare4D.H3X
