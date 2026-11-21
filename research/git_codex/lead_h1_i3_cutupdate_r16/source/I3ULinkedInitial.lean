import I3UMarkedPresentation
import I3CExchangeClose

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

theorem anchored_embedded_batch_marked_reads {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {A : Presentation X}
    (D : AnchoredEmbeddedBatch R m b N A) : ExchangeGeometry.MarkedReads D.exchangeGeometry :=
  anchored_embedded_batch_disk_mark_comparison D

def LinkedExchangeStateAt (B : Set (W U)) (n : ℕ) (X : Set (W U))
    (N : NeatFrontier U X) (k : ℕ) : Prop :=
  ∃ S : ExchangeState B n N, S.complexity = k ∧ ExchangeGeometry.MarkedReads S.geometry

/-- On the anchored realization, the actual disk producer gives the extra
comparison required by the corrected states. -/
theorem linked_initial_of_anchored_collars_and_finite_contours (R : OriginalRealization U)
    (hCollars : DisjointAnchoredCollarsLeaf R) (hFinite : AnchoredContourFinitenessLeaf R)
    (m n b₀ : ℕ) {X : Set (W U)} {N : NeatFrontier U X} (hInv : InvUpTo 2 n X)
    (A : Presentation X) (hOrig : OriginalDisks R m b₀ A) :
    ∃ b ≥ b₀, ∃ k, LinkedExchangeStateAt (H1.band R m b) n X N k := by
  let b := b₀ + 1
  have hb : b₀ ≤ b := Nat.le_succ _
  obtain ⟨F,hF⟩ := hCollars m b X N A (original_disks_widen_upper_band R m b₀ b hb hOrig)
  obtain ⟨D⟩ := embedded_batch_of_disjoint_anchored_collars R m b DGP.diskGeneralPosition_holds F hF
  let S : ExchangeState (H1.band R m b) n N := ⟨hInv,D.exchangeGeometry,hFinite m b X N A D⟩
  exact ⟨b,hb,S.complexity,S,rfl,anchored_embedded_batch_marked_reads D⟩

/-- A cut in the actual embedded batch provides both the linked geometry
and a request for its literal disk. -/
theorem anchored_cut_supplies_linked_request {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {A : Presentation X}
    (D : AnchoredEmbeddedBatch R m b N A) (i : Fin A.count)
    (C : InteriorCutCircle N (D.disk i).read) :
    ExchangeGeometry.MarkedReads D.exchangeGeometry ∧
      ∃ mode, ∃ Q : InteriorDiskRequest (H1.band R m b) X N mode,
        Q.seed '' cutDisk = (D.disk i).read '' C.closedCut := by
  refine ⟨anchored_embedded_batch_marked_reads D,?_⟩
  obtain ⟨mode,Q,hDisk,_⟩ := interior_request_of_actual_circle_cut (D.disk i)
    (exchange_band_open R m b) (fun _ hz => hz.2) C
  exact ⟨mode,Q,hDisk⟩

end Poincare4D.H1.Handle.I3U
