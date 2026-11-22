import H3XSelectedCleanPath
import H3XSignedPassProduct

/-! A word runs on selected presentations that retain the actual B clearances.
Every algebraic generator is permitted. Each geometric supplier works on a
checked intermediate presentation with its own marks and signed hits. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X
open OriginalCountableMorseDecomposition Section10Skeleton
open H2F H2R5 H2R5PortBridge H3 Matrix

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}
  {I : AnchoredH3Input seed labels} {T : RawMiddle I.read.blueprint.core}
  (M : CanonicalMiddleR5 I T) (i : ℕ)

structure CheckedPassState (A : DMatrix (B := I.read.blueprint) i) where
  signed : SignedPresentation M.a i A
  off_collars : BeltsOffPushedCollars M signed.exported

def CheckedPassState.initial : CheckedPassState M i 1 where
  signed := SignedPresentation.initial M.a i I.draft.flow M.provenance
  off_collars := by
    intro k x h
    rcases h with ⟨j,st,h⟩ | ⟨j,st,h⟩
    · exact M.origD_off_plus_collar i j st k
        ⟨(T.Xsystem i).descending k x, mem_range_self x, h.symm⟩
    · exact M.origD_off_minus_collar i j st k
        ⟨(T.Xsystem i).descending k x, mem_range_self x, h.symm⟩

variable {M i} {A : DMatrix (B := I.read.blueprint) i}
  {e : TransvectionStruct (DIndex (B := I.read.blueprint) i) ℤ}

structure CheckedUnitSlide (S : CheckedPassState M i A)
    (e : TransvectionStruct (DIndex (B := I.read.blueprint) i) ℤ) where
  step : CertifiedBandStep S.signed.hits e
  off_after : BeltsOffPushedCollars M step.next

def CheckedPassState.afterSlide (S : CheckedPassState M i A) (g : CheckedUnitSlide S e) :
    CheckedPassState M i (A * e.toMatrix) :=
  ⟨S.signed.afterBand g.step,g.off_after⟩

def CheckedPassState.afterReversal (S : CheckedPassState M i A)
    (k : DIndex (B := I.read.blueprint) i) (g : CertifiedReversalStep S.signed k) :
    CheckedPassState M i (A * orientationReversal k) where
  signed := S.signed.afterReversal g
  off_collars := by
    intro j x h
    have hx := mem_range_self (f := g.next.descendingVal j) x
    obtain ⟨y,he⟩ := (g.unchanged j) ▸ hx
    have hb : S.signed.exported.beltInBare (I := I) j y = g.next.beltInBare (I := I) j x :=
      Subtype.ext he
    exact S.off_collars j y (hb.symm ▸ h)

/-- C3 primitives on the retained, checked intermediate state. -/
structure CheckedStepLeaves (M : CanonicalMiddleR5 I T) (i : ℕ) : Prop where
  slide : ∀ (A : DMatrix (B := I.read.blueprint) i) (S : CheckedPassState M i A)
    (e : TransvectionStruct (DIndex (B := I.read.blueprint) i) ℤ),
    (e.c = 1 ∨ e.c = -1) → Nonempty (CheckedUnitSlide S e)
  reversal : ∀ (A : DMatrix (B := I.read.blueprint) i) (S : CheckedPassState M i A)
    (k : DIndex (B := I.read.blueprint) i), Nonempty (CertifiedReversalStep S.signed k)

theorem checked_product_of_steps (steps : CheckedStepLeaves M i)
    {N : DMatrix (B := I.read.blueprint) i} (h : UnitPassProduct N) :
    ∀ A, CheckedPassState M i A → Nonempty (CheckedPassState M i (A * N)) := by
  induction h with
  | one =>
    intro A S
    simpa using (show Nonempty (CheckedPassState M i A) from ⟨S⟩)
  | plus k l hkl =>
    intro A S
    obtain ⟨g⟩ := steps.slide A S ⟨k,l,hkl,1⟩ (Or.inl rfl)
    exact ⟨S.afterSlide g⟩
  | minus k l hkl =>
    intro A S
    obtain ⟨g⟩ := steps.slide A S ⟨k,l,hkl,-1⟩ (Or.inr rfl)
    exact ⟨S.afterSlide g⟩
  | reverse k =>
    intro A S
    obtain ⟨g⟩ := steps.reversal A S k
    exact ⟨S.afterReversal k g⟩
  | mul _ _ hA hB =>
    intro A S
    obtain ⟨S'⟩ := hA A S
    obtain ⟨S''⟩ := hB _ S'
    rw [← Matrix.mul_assoc]
    exact ⟨S''⟩

theorem checked_c2_generation (steps : CheckedStepLeaves M i)
    (f : (DIndex (B := I.read.blueprint) i → ℤ) ≃ₗ[ℤ]
      (DIndex (B := I.read.blueprint) i → ℤ)) :
    Nonempty (CheckedPassState M i f.toLinearMap.toMatrix') := by
  simpa using checked_product_of_steps steps
    (unit_pass_of_product (linear_basis_slide_generation f)) 1 (CheckedPassState.initial M i)

#print axioms CheckedPassState.initial
#print axioms CheckedPassState.afterReversal
#print axioms checked_product_of_steps
#print axioms checked_c2_generation
end Poincare4D.H3X
