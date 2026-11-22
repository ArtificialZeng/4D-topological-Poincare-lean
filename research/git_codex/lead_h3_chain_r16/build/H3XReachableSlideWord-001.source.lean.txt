import H3XConnectedSlide
import H3XCanonicalC4

/-! C2 needs producers only on states reached from the chosen H3a
presentation. It accepts arbitrary integral elementary words on that
reachable state, without any restriction by path component. -/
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

inductive CheckedReachable :
    {A : DMatrix (B := I.read.blueprint) i} → CheckedPassState M i A → Prop
  | initial : CheckedReachable (CheckedPassState.initial M i)
  | slide {A : DMatrix (B := I.read.blueprint) i} {S : CheckedPassState M i A}
      (before : CheckedReachable S) {e : TransvectionStruct (DIndex (B := I.read.blueprint) i) ℤ}
      (unit : e.c = 1 ∨ e.c = -1) (g : CheckedUnitSlide S e) :
      CheckedReachable (S.afterSlide g)
  | reversal {A : DMatrix (B := I.read.blueprint) i} {S : CheckedPassState M i A}
      (before : CheckedReachable S) (k : DIndex (B := I.read.blueprint) i)
      (g : CertifiedReversalStep S.signed k) : CheckedReachable (S.afterReversal k g)

variable {M i} {A : DMatrix (B := I.read.blueprint) i}

/-- The supplier chooses one placement, one exact export, and the reads
on that export. Native determinant tracks name the actual derivatives. -/
structure NativeCheckedSlideInput (S : CheckedPassState M i A)
    (e : TransvectionStruct (DIndex (B := I.read.blueprint) i) ℤ) where
  placement : FramedSelectedPlacement S e
  exported : GluedBeltExport placement.marked
  parallel_read : ParallelCapRead exported
  oriented : NativeMarkedOrientationRead S.signed.hits (framedPhysicalRead parallel_read)

structure ReachableNativeStepLeaves (M : CanonicalMiddleR5 I T) (i : ℕ) : Prop where
  slide : ∀ A (S : CheckedPassState M i A), CheckedReachable M i S →
    ∀ e : TransvectionStruct (DIndex (B := I.read.blueprint) i) ℤ,
      (e.c = 1 ∨ e.c = -1) → Nonempty (NativeCheckedSlideInput S e)
  reversal : ∀ A (S : CheckedPassState M i A), CheckedReachable M i S →
    ∀ k : DIndex (B := I.read.blueprint) i, Nonempty (CertifiedReversalStep S.signed k)

theorem reachable_product_of_native_steps (steps : ReachableNativeStepLeaves M i)
    {N : DMatrix (B := I.read.blueprint) i} (h : UnitPassProduct N) :
    ∀ A (S : CheckedPassState M i A), CheckedReachable M i S →
      ∃ S' : CheckedPassState M i (A * N), CheckedReachable M i S' := by
  induction h with
  | one =>
    intro A S rS
    rw [Matrix.mul_one]
    exact ⟨S,rS⟩
  | plus k l hkl =>
    intro A S rS
    obtain ⟨P₀⟩ := steps.slide A S rS ⟨k,l,hkl,1⟩ (Or.inl rfl)
    let g := checked_slide_of_framed_export P₀.parallel_read (P₀.oriented.toSigned (Or.inl rfl))
    exact ⟨S.afterSlide g, .slide rS (Or.inl rfl) g⟩
  | minus k l hkl =>
    intro A S rS
    obtain ⟨P₀⟩ := steps.slide A S rS ⟨k,l,hkl,-1⟩ (Or.inr rfl)
    let g := checked_slide_of_framed_export P₀.parallel_read (P₀.oriented.toSigned (Or.inr rfl))
    exact ⟨S.afterSlide g, .slide rS (Or.inr rfl) g⟩
  | reverse k =>
    intro A S rS
    obtain ⟨g⟩ := steps.reversal A S rS k
    exact ⟨S.afterReversal k g, .reversal rS k g⟩
  | mul _ _ hA hB =>
    intro A S rS
    obtain ⟨S',rS'⟩ := hA A S rS
    obtain ⟨S'',rS''⟩ := hB _ S' rS'
    rw [← Matrix.mul_assoc]
    exact ⟨S'',rS''⟩

theorem reachable_c2_of_native_steps (steps : ReachableNativeStepLeaves M i)
    (f : (DIndex (B := I.read.blueprint) i → ℤ) ≃ₗ[ℤ]
      (DIndex (B := I.read.blueprint) i → ℤ)) :
    ∃ S : CheckedPassState M i f.toLinearMap.toMatrix', CheckedReachable M i S := by
  have hs := reachable_product_of_native_steps steps
    (unit_pass_of_product (linear_basis_slide_generation f)) 1
    (CheckedPassState.initial M i) (CheckedReachable.initial (M := M) (i := i))
  rwa [Matrix.one_mul] at hs

theorem final_signed_family_of_native_steps (f : PassBasis T)
    (steps : ∀ i, ReachableNativeStepLeaves M i) :
    ∃ S : FinalSignedFamily M.a f, ∀ i, BeltsOffPushedCollars M (S i).exported := by
  choose states _ using fun i => reachable_c2_of_native_steps (steps i) (f.basis i)
  exact ⟨fun i => (states i).signed, fun i => (states i).off_collars⟩

#print axioms reachable_product_of_native_steps
#print axioms reachable_c2_of_native_steps
#print axioms final_signed_family_of_native_steps
end Poincare4D.H3X
