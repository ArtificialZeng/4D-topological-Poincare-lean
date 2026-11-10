import Section10Skeleton

/-!
R2 closed-tail control statements ONLY. Original theorem INCOMPLETE.
Conditional buffering lemmas do not produce the five improved-end invariants
or any protected exchange. R1 and its receipts are left unchanged.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10SkeletonR2
open Section10Skeleton OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- Direct CLOSED-tail version of all five StepControl conditions. -/
def ClosedTailControlR2 (R : OriginalRealization U) (A B : Set (W U)) : Prop :=
  (∀ t x, x ∈ B → R.bottom_deformation (t,x) ∈ A) ∧
  (∀ t x, x ∈ B → R.top_deformation (t,x) ∈ A) ∧
  (∀ (x : W U) (γ : Path x x), (∀ t, γ t ∈ B) →
    ∃ F : γ.Homotopy (.refl x), ∀ t, F t ∈ A) ∧
  (∀ (x : P) (γ : Path x x), (∀ t, ProperCobordism.bottom (U : Set P) (γ t) ∈ B) →
    ∃ F : γ.Homotopy (.refl x), ∀ t, ProperCobordism.bottom (U : Set P) (F t) ∈ A) ∧
  (∀ (x : U) (γ : Path x x), (∀ t, ProperCobordism.top (U : Set P) (γ t) ∈ B) →
    ∃ F : γ.Homotopy (.refl x), ∀ t, ProperCobordism.top (U : Set P) (F t) ∈ A)

/-- The selected subsequence is retained as DATA. Parity is retained because
reindexing must not switch the physical end in alternating relative H2. -/
structure BufferedControlsR2 {R : OriginalRealization U} (E : ImprovedEnds R) where
  index : ℕ → ℕ
  zero : index 0 = 0
  strict : StrictMono index
  cofinal : ∀ m, ∃ n, m ≤ index n
  parity : ∀ n, index n % 2 = n % 2
  buffer : ∀ n, index n + 2 ≤ index (n+1)
  control : ∀ n, ClosedTailControlR2 R (E.tail (index n)) (E.tail (index (n+1)))

/-- Progressive exchanges and their actual preservation are still open. This
record retains raw improved ends and an explicitly closed-tail controlled
selection, without identifying them with an earlier pi0-only construction. -/
structure ImprovedEndsR2 (R : OriginalRealization U) where
  raw : ImprovedEnds R
  selected : BufferedControlsR2 raw

end Poincare4D.Section10SkeletonR2
