import H3XInitialSlideHits
import H3XSlideReversal

/-! C2 lifts the proved unit-product algebra through exact signed C3 steps.
A complete geometric word still requires each named step on its actual state. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3 Matrix

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {T : RawMiddle B.core} (a : H3aCertificateR3 T) (i : ℕ)

structure SignedPresentation (A : DMatrix (B := B) i) where
  exported : PassPresentation (B := B) i A
  hits : OrientedBeltHits a exported
  read : ∀ v α, hits.table.eval v α =
    (T.unverifiedCoefficients i).intersectionMap (A.mulVec v) α

def SignedPresentation.initial (F : FlowExportR3 B) (hG : G0middleR3 F.flow T a) :
    SignedPresentation a i 1 where
  exported := initialPassPresentation i
  hits := initialOrientedHits a i F hG
  read v α := by rw [one_mulVec, initial_eval_eq_selected]

variable {a i} {M : DMatrix (B := B) i}

def SignedPresentation.afterBand (S : SignedPresentation a i M)
    {e : TransvectionStruct (DIndex (B := B) i) ℤ} (g : CertifiedBandStep S.hits e) :
    SignedPresentation a i (M * e.toMatrix) where
  exported := g.next
  hits := g.hits
  read v α := by rw [g.incidence, S.read, mulVec_mulVec]

/-- C3b geometry. The single reversal preserves all marked sphere carriers
and certifies the actual orientation read of the re-export. -/
structure CertifiedReversalStep (S : SignedPresentation a i M) (k : DIndex (B := B) i) where
  next : PassPresentation (B := B) i (M * orientationReversal k)
  unchanged : ∀ j, range (next.descendingVal j) = range (S.exported.descendingVal j)
  hits : OrientedBeltHits a next
  signed : SignedReversal S.hits.table hits.table k

def SignedPresentation.afterReversal (S : SignedPresentation a i M)
    {k : DIndex (B := B) i} (g : CertifiedReversalStep S k) :
    SignedPresentation a i (M * orientationReversal k) where
  exported := g.next
  hits := g.hits
  read v α := by rw [signed_hits_follow_reversal g.signed, S.read, mulVec_mulVec]

/-- The remaining geometric producer for each elementary request. A proposed
word needs actual inputs for its steps. This statement alone supplies none. -/
structure SignedStepLeaves (a : H3aCertificateR3 T) (i : ℕ) : Prop where
  slide : ∀ (M : DMatrix (B := B) i) (S : SignedPresentation a i M)
    (e : TransvectionStruct (DIndex (B := B) i) ℤ), (e.c = 1 ∨ e.c = -1) →
    Nonempty (CertifiedBandStep S.hits e)
  reversal : ∀ (M : DMatrix (B := B) i) (S : SignedPresentation a i M)
    (k : DIndex (B := B) i), Nonempty (CertifiedReversalStep S k)

theorem signed_product_of_steps (steps : SignedStepLeaves a i)
    {A : DMatrix (B := B) i} (h : UnitPassProduct A) :
    ∀ M : DMatrix (B := B) i, SignedPresentation a i M →
      Nonempty (SignedPresentation a i (M * A)) := by
  induction h with
  | one =>
    intro M S
    simpa using (show Nonempty (SignedPresentation a i M) from ⟨S⟩)
  | plus k l hkl =>
    intro M S
    obtain ⟨g⟩ := steps.slide M S ⟨k,l,hkl,1⟩ (Or.inl rfl)
    exact ⟨S.afterBand g⟩
  | minus k l hkl =>
    intro M S
    obtain ⟨g⟩ := steps.slide M S ⟨k,l,hkl,-1⟩ (Or.inr rfl)
    exact ⟨S.afterBand g⟩
  | reverse k =>
    intro M S
    obtain ⟨g⟩ := steps.reversal M S k
    exact ⟨S.afterReversal g⟩
  | mul _ _ hA hB =>
    intro M S
    obtain ⟨S'⟩ := hA M S
    obtain ⟨S''⟩ := hB _ S'
    rw [← Matrix.mul_assoc]
    exact ⟨S''⟩

theorem c2_signed_generation (steps : SignedStepLeaves a i)
    (F : FlowExportR3 B) (hG : G0middleR3 F.flow T a)
    (f : (DIndex (B := B) i → ℤ) ≃ₗ[ℤ] (DIndex (B := B) i → ℤ)) :
    Nonempty (SignedPresentation a i f.toLinearMap.toMatrix') := by
  simpa using signed_product_of_steps steps
    (unit_pass_of_product (linear_basis_slide_generation f)) 1
    (SignedPresentation.initial a i F hG)

#print axioms signed_product_of_steps
#print axioms c2_signed_generation
end Poincare4D.H3X
