import I3ULinkedInitial
import I3CContourClosure

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The actual embedded batch gives a state with its literal reads and
the lower-edge comparisons to the original marks. -/
def anchoredBatchLinkedState {R : OriginalRealization U} {m b n : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {A : Presentation X}
    (D : AnchoredEmbeddedBatch R m b N A) (hInv : InvUpTo 2 n X) :
    {S : ExchangeState (H1.band R m b) n N //
      S.geometry = D.exchangeGeometry ∧ ExchangeGeometry.MarkedReads S.geometry} :=
  ⟨⟨hInv,D.exchangeGeometry,anchoredContourFinitenessLeaf_holds R m b X N A D⟩,
    rfl,anchored_embedded_batch_marked_reads D⟩

/-- At one original mark there is no separation premise. The actual
collar and embedded disk produce a nonempty linked initial family. -/
theorem original_singleton_produces_initial_linked_state {R : OriginalRealization U}
    {m b n : ℕ} {X : Set (W U)} {N : NeatFrontier U X} {A : Presentation X}
    (hA : OriginalDisks R m b A) (hOne : A.count = 1) (hInv : InvUpTo 2 n X) :
    ∃ S : ExchangeState (H1.band R m b) n N,
      S.geometry.presentation = A ∧ S.geometry.presentation.count = 1 ∧
        ExchangeGeometry.MarkedReads S.geometry := by
  obtain ⟨F,hF⟩ := disjoint_anchored_collars_of_at_most_one_mark (N := N) hA (by omega)
  obtain ⟨D⟩ := embedded_batch_of_disjoint_anchored_collars R m b DGP.diskGeneralPosition_holds F hF
  let S := anchoredBatchLinkedState D hInv
  have hP : S.val.geometry.presentation = A := rfl
  exact ⟨S.val,hP,(congrArg Presentation.count hP).trans hOne,S.property.2⟩

theorem original_produces_initial_linked_state_of_boundary_extension (R : OriginalRealization U)
    (hExt : AnchoredBoundaryExtensionLeaf R) (m n b₀ : ℕ)
    {X : Set (W U)} {N : NeatFrontier U X} (hInv : InvUpTo 2 n X)
    (A : Presentation X) (hA : OriginalDisks R m b₀ A) :
    ∃ b ≥ b₀, ∃ S : ExchangeState (H1.band R m b) n N,
      S.geometry.presentation = A ∧ ExchangeGeometry.MarkedReads S.geometry := by
  let b := b₀+1
  have hb : b₀ ≤ b := Nat.le_succ _
  have hCollars := disjoint_anchored_collars_of_disjoint_boundaries
    (disjoint_anchored_boundaries_of_extension R hExt)
  obtain ⟨F,hF⟩ := hCollars m b X N A (original_disks_widen_upper_band R m b₀ b hb hA)
  obtain ⟨D⟩ := embedded_batch_of_disjoint_anchored_collars R m b DGP.diskGeneralPosition_holds F hF
  let S := anchoredBatchLinkedState D hInv
  exact ⟨b,hb,S.val,rfl,S.property.2⟩

end Poincare4D.H1.Handle.I3U
