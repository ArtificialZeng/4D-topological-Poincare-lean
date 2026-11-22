import H3XStatementsR5
import H3XSlideGeneration

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3 Matrix

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  (T : RawMiddle B.core)

abbrev DIndex (i : ℕ) := Fin (B.core.raw.Xhandles i).three

abbrev DMatrix (i : ℕ) := Matrix (DIndex (B := B) i) (DIndex (B := B) i) ℤ

/-- F:3843. The actual same-triad presentation after a prescribed change in the
descending basis, with the unchanged old middle and ascending marks. -/
structure PassPresentation (i : ℕ) (M : DMatrix (B := B) i) where
  passed : Relative23 (B.core.raw.X i)
  presentationExport : PresentationExportR21 passed
  three_eq : passed.three = (B.core.raw.Xhandles i).three
  two_eq : passed.two = (B.core.raw.Xhandles i).two
  middle_eq : passed.middle = (B.core.raw.Xhandles i).middle
  ascending_eq : ∀ (j : Fin passed.two) s, (passed.ascending j s).val =
    ((B.core.raw.Xhandles i).ascending (Fin.cast two_eq j) s).val
  boundary_eq : ∀ (v : DIndex (B := B) i → ℤ) (j : Fin passed.two),
    passed.boundary (fun k => v (Fin.cast three_eq k)) j =
      (B.core.raw.Xhandles i).boundary (M.mulVec v) (Fin.cast two_eq j)

variable {T}

def initialPassPresentation (i : ℕ) : PassPresentation (B := B) i 1 where
  passed := B.core.raw.Xhandles i
  presentationExport := B.Xexport i
  three_eq := rfl
  two_eq := rfl
  middle_eq := rfl
  ascending_eq _ _ := rfl
  boundary_eq v j := by simp

/-- The marked sheets outside the changed handle are pointwise the old sheets. -/
def PassPresentation.descendingVal {i : ℕ} {M : DMatrix (B := B) i}
    (S : PassPresentation (B := B) i M) (k : DIndex (B := B) i) (x : Sphere2) : W U :=
  (S.passed.descending (Fin.cast S.three_eq.symm k) x).val

/-- C3a, F:3843. Realize one signed unit slide on one actual input presentation.
The resulting presentation carries the same old ascending marks and exact boundary. -/
def OneSlideLeaf {i : ℕ} {M : DMatrix (B := B) i} (S : PassPresentation (B := B) i M)
    (t : TransvectionStruct (DIndex (B := B) i) ℤ) : Prop :=
  ∃ S' : PassPresentation (B := B) i (M * t.toMatrix),
    ∀ k, k ≠ t.j → ∀ x, S'.descendingVal k x = S.descendingVal k x

/-- C3b, F:3843. Realize a finite choice of orientations of the descending marks. -/
def SignReexportLeaf {i : ℕ} {M : DMatrix (B := B) i}
    (S : PassPresentation (B := B) i M) (d : DIndex (B := B) i → ℤ) : Prop :=
  ∃ S' : PassPresentation (B := B) i (M * diagonal d),
    ∀ k, Set.range (S'.descendingVal k) = Set.range (S.descendingVal k)

structure PassStepLeaves (i : ℕ) : Prop where
  slide : ∀ (M : DMatrix (B := B) i) (S : PassPresentation (B := B) i M)
    (t : TransvectionStruct (DIndex (B := B) i) ℤ), (t.c = 1 ∨ t.c = -1) → OneSlideLeaf S t
  signs : ∀ (M : DMatrix (B := B) i) (S : PassPresentation (B := B) i M)
    (d : DIndex (B := B) i → ℤ), (∀ k, IsUnit (d k)) → SignReexportLeaf S d

private theorem realize_int_slide {i : ℕ} (H : PassStepLeaves (B := B) i)
    (k l : DIndex (B := B) i) (hkl : k ≠ l) (c : ℤ) :
    ∀ (M : DMatrix (B := B) i), PassPresentation (B := B) i M →
      Nonempty (PassPresentation (B := B) i (M * transvection k l c)) := by
  induction c using Int.induction_on with
  | zero =>
    intro M S
    simpa using (show Nonempty (PassPresentation (B := B) i M) from ⟨S⟩)
  | succ c ih =>
    intro M S
    obtain ⟨S'⟩ := ih M S
    obtain ⟨S'', _⟩ := H.slide _ S' ⟨k, l, hkl, 1⟩ (Or.inl rfl)
    have hs : Nonempty (PassPresentation (B := B) i
      ((M * transvection k l (c : ℤ)) * transvection k l (1 : ℤ))) := ⟨S''⟩
    simpa [Matrix.mul_assoc, transvection_mul_transvection_same k l hkl] using hs
  | pred c ih =>
    intro M S
    obtain ⟨S'⟩ := ih M S
    obtain ⟨S'', _⟩ := H.slide _ S' ⟨k, l, hkl, -1⟩ (Or.inr rfl)
    have hs : Nonempty (PassPresentation (B := B) i
      ((M * transvection k l (-(c : ℤ))) * transvection k l (-1 : ℤ))) := ⟨S''⟩
    simpa [Matrix.mul_assoc, transvection_mul_transvection_same k l hkl,
      sub_eq_add_neg, Int.natCast_succ, neg_add_rev, add_comm] using hs

theorem passPresentation_of_product {i : ℕ} (H : PassStepLeaves (B := B) i)
    {A : DMatrix (B := B) i} (h : SlideProduct A) :
    ∀ (M : DMatrix (B := B) i), PassPresentation (B := B) i M →
      Nonempty (PassPresentation (B := B) i (M * A)) := by
  induction h with
  | one =>
    intro M S
    simpa using (show Nonempty (PassPresentation (B := B) i M) from ⟨S⟩)
  | slide t =>
    exact realize_int_slide H t.i t.j t.hij t.c
  | signs d hd =>
    intro M S
    obtain ⟨S', _⟩ := H.signs M S d hd
    exact ⟨S'⟩
  | mul _ _ hA hB =>
    intro M S
    obtain ⟨S'⟩ := hA M S
    obtain ⟨S''⟩ := hB _ S'
    rw [← Matrix.mul_assoc]
    exact ⟨S''⟩

theorem c3_of_step_leaves (i : ℕ)
    (f : (DIndex (B := B) i → ℤ) ≃ₗ[ℤ] (DIndex (B := B) i → ℤ))
    (H : PassStepLeaves (B := B) i) :
    Nonempty (PassPresentation (B := B) i f.toLinearMap.toMatrix') := by
  simpa using passPresentation_of_product H (linear_basis_slide_generation f)
    1 (initialPassPresentation i)

#print axioms initialPassPresentation
#print axioms c3_of_step_leaves
end Poincare4D.H3X
