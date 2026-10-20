-- DS-153: actual physical compact cuts and closed shells.
--
-- This is the geometric consumer of DS152's literal cut/exhaustion/shell
-- producer.  The family `A n` is the SAME new physical refinement
-- `Poincare4D.ActualCofinalPhysicalHalfhandles.physicalTail F n` of the ONE
-- original selected cofinal family `F : CofinalFamily R`; no independent
-- exhaustion of the capped cylinder W is introduced.  All cut compactness,
-- monotonicity, closedness, shell compactness and exhaustion facts are the
-- generic DS152 theorems applied to the producer's already proved physical
-- closedness, compact-complement, antitonicity and compact escape.  No new
-- compactness hypothesis is added on the final R.
import CofinalPhysicalHalfhandles
import CofinalCompactCuts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualPhysicalCompactCuts

open Poincare4D.ActualCofinalPhysicalHalfhandles
open Poincare4D.ActualCofinalFiniteAugmentation
open Poincare4D.CofinalCompactCuts
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualPhysicalStageRefinement ActualPhysicalForestConnectivity

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

variable (F : CofinalFamily R)

/-! ## Checkpoint 1: literal actual cuts and closed physical shells -/

/-- The actual compact cut of the SAME physical tail at the original level `n`:
the literal closure of the complement of `physicalTail F n`. -/
def actualCut (n : ℕ) : Set (CappedCylinder (U:Set P)) :=
  CofinalCompactCuts.cut (physicalTail F) n

/-- Exact defining formula of the actual cut. -/
theorem actualCut_eq (n : ℕ) :
    actualCut F n = closure ((physicalTail F n)ᶜ) := rfl

/-- Literal membership formula of the actual cut. -/
@[simp] theorem mem_actualCut_iff (x : CappedCylinder (U:Set P)) (n : ℕ) :
    x ∈ actualCut F n ↔ x ∈ closure ((physicalTail F n)ᶜ) := Iff.rfl

/-- The actual physical cut is compact, using exactly the producer's compact
complement of the same physical tail. -/
theorem actualCut_isCompact (n : ℕ) : IsCompact (actualCut F n) :=
  cut_compact (physicalTail_compact_complement F) n

/-- Actual physical cuts are monotone in the original level, using exactly the
producer's antitonicity of the same physical tails. -/
theorem actualCut_monotone : Monotone (actualCut F) :=
  cut_monotone (physicalTail_antitone F)

/-- The actual closed physical shell between two original levels: the literal
outer physical tail minus the interior of the inner physical tail. -/
def actualShell (m n : ℕ) : Set (CappedCylinder (U:Set P)) :=
  CofinalCompactCuts.shell (physicalTail F) m n

/-- Exact defining formula of the actual shell. -/
theorem actualShell_eq (m n : ℕ) :
    actualShell F m n = physicalTail F m \ interior (physicalTail F n) := rfl

/-- Literal membership formula of the actual shell. -/
@[simp] theorem mem_actualShell_iff (x : CappedCylinder (U:Set P)) (m n : ℕ) :
    x ∈ actualShell F m n ↔
      x ∈ physicalTail F m ∧ x ∉ interior (physicalTail F n) := Iff.rfl

/-- The actual shell lies in its outer physical tail. -/
theorem actualShell_subset (m n : ℕ) :
    actualShell F m n ⊆ physicalTail F m :=
  CofinalCompactCuts.shell_subset m n

/-- The actual shell is closed, using exactly the producer's closedness of the
same physical tails. -/
theorem actualShell_isClosed (m n : ℕ) : IsClosed (actualShell F m n) :=
  shell_closed (physicalTail_closed F) m n

/-- The actual shell lies in the literal compact actual cut of the same
physical tail. -/
theorem actualShell_subset_cut (m n : ℕ) :
    actualShell F m n ⊆ actualCut F n :=
  CofinalCompactCuts.shell_subset_cut m n

/-- **Checkpoint 1.**  Every actual physical shell is compact, using only the
producer's physical closedness and compact complement. -/
theorem actualShell_isCompact (m n : ℕ) : IsCompact (actualShell F m n) :=
  shell_compact (physicalTail_closed F) (physicalTail_compact_complement F) m n

/-! ## Checkpoint 2: the actual adapted compact exhaustion -/

/-- **Checkpoint 2.**  The producer's recursively selected strictly monotone
index sequence and its exact `CompactExhaustion` are retained for the SAME
physical tails.  The exhaustion values are literally the closures of the
physical-tail complements at the selected original indices; no independent
exhaustion of W is chosen. -/
theorem exists_actual_adapted_exhaustion :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ StrictMono f ∧
      ∃ E : CompactExhaustion (CappedCylinder (U:Set P)),
        ∀ n, E n = closure ((physicalTail F (f n))ᶜ) := by
  obtain ⟨f, hf0, hfmono, E, hE⟩ :=
    CofinalCompactCuts.exists_strict_compact_cut_exhaustion (A := physicalTail F)
      (physicalTail_closed F) (physicalTail_compact_complement F)
      (physicalTail_antitone F) (physicalTail_escapes_compact F)
  refine ⟨f, hf0, hfmono, E, ?_⟩
  intro n
  exact (hE n).trans (CofinalCompactCuts.cut_eq_closure (A := physicalTail F) (f n))

/-! ## Checkpoint 3: original R only terminal -/

/-- **Checkpoint 3.**  From the ONE original realization `R` alone: one
`CofinalFamily R`, one strictly monotone cofinal index sequence starting at
`0`, one actual `CompactExhaustion` of the capped cylinder whose values are
exactly the physical-tail complement closures at the selected original indices,
compact actual shells between any two selected original levels, and the
producer's two physical one-step kernel controls together with the actual
compact proper physical collapse at EVERY ORIGINAL level `n`.

The kernel and collapse controls are deliberately stated at all original `n`,
not merely at the thinned adjacent selected indices `f n, f (n+1)`.  The new
physical tails are not identified with the old `CofinalFamily.tail`, and no old
homotopy is restricted to them. -/
theorem exists_original_actual_physical_compact_exhaustion
    (R : OriginalRealization U) :
    ∃ F : CofinalFamily R, ∃ f : ℕ → ℕ, f 0 = 0 ∧ StrictMono f ∧
      ∃ E : CompactExhaustion (CappedCylinder (U:Set P)),
        (∀ n, E n = closure ((physicalTail F (f n))ᶜ)) ∧
        (∀ m n, IsCompact (actualShell F (f m) (f n))) ∧
        (∀ n, OneStepKernelControl F (bottom (U:Set P)) n ∧
               OneStepKernelControl F (top (U:Set P)) n ∧
               CompactProperCollapseControl F n) := by
  obtain ⟨F⟩ := exists_cofinal_family R
  obtain ⟨f, hf0, hfmono, E, hE⟩ := exists_actual_adapted_exhaustion F
  refine ⟨F, f, hf0, hfmono, E, hE, ?_, ?_⟩
  · intro m n
    exact actualShell_isCompact F (f m) (f n)
  · intro n
    exact ⟨bottom_one_step_kernel F n, top_one_step_kernel F n,
      physical_compact_proper_collapse F n⟩

end Poincare4D.ActualPhysicalCompactCuts
