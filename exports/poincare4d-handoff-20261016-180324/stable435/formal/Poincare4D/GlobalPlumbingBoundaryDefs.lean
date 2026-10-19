import Poincare4D.GlobalPlumbingInterior

/-! The actual complement of the intrinsic interior, with its inherited
subspace topology and its actual compact two-piece quotient presentation. -/

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.GlobalSelfPlumbing Poincare4D.GlobalPlumbingInterior

namespace Poincare4D.GlobalPlumbingBoundaryDefs

def boundarySet (negative : Bool) : Set (Space negative) := (interiorSet negative)ᶜ
abbrev BoundarySpace (negative : Bool) := boundarySet negative

def localBoundary (negative : Bool) : Set (LocalPatch negative) := (localGood negative)ᶜ
def outsideBoundary : Set Outside := outsideGoodᶜ

theorem isClosed_boundarySet (negative : Bool) : IsClosed (boundarySet negative) :=
  (isOpen_interiorSet negative).isClosed_compl

theorem isClosed_localBoundary (negative : Bool) : IsClosed (localBoundary negative) :=
  (isOpen_localGood negative).isClosed_compl

theorem isClosed_outsideBoundary : IsClosed outsideBoundary := isOpen_outsideGood.isClosed_compl

instance (negative : Bool) : CompactSpace (BoundarySpace negative) :=
  isCompact_iff_compactSpace.mp (isClosed_boundarySet negative).isCompact
instance (negative : Bool) : CompactSpace (localBoundary negative) :=
  isCompact_iff_compactSpace.mp (isClosed_localBoundary negative).isCompact
instance : CompactSpace outsideBoundary :=
  isCompact_iff_compactSpace.mp isClosed_outsideBoundary.isCompact

theorem localInclusion_mem_iff (negative : Bool) (p : LocalPatch negative) :
    localInclusion negative p ∈ boundarySet negative ↔ p ∈ localBoundary negative :=
  not_congr (GlobalPlumbingInterior.localInclusion_mem_iff negative p)

theorem outsideInclusion_mem_iff (negative : Bool) (p : Outside) :
    outsideInclusion negative p ∈ boundarySet negative ↔ p ∈ outsideBoundary :=
  not_congr (GlobalPlumbingInterior.outsideInclusion_mem_iff negative p)

def localBoundaryInclusion (negative : Bool) : localBoundary negative → BoundarySpace negative :=
  fun p => ⟨localInclusion negative p, (localInclusion_mem_iff negative p).mpr p.2⟩

def outsideBoundaryInclusion (negative : Bool) : outsideBoundary → BoundarySpace negative :=
  fun p => ⟨outsideInclusion negative p, (outsideInclusion_mem_iff negative p).mpr p.2⟩

theorem continuous_localBoundaryInclusion (negative : Bool) :
    Continuous (localBoundaryInclusion negative) :=
  ((isClosedEmbedding_localInclusion negative).continuous.comp continuous_subtype_val).subtype_mk _

theorem continuous_outsideBoundaryInclusion (negative : Bool) :
    Continuous (outsideBoundaryInclusion negative) :=
  ((isClosedEmbedding_outsideInclusion negative).continuous.comp continuous_subtype_val).subtype_mk _

def boundaryMk (negative : Bool) : localBoundary negative ⊕ outsideBoundary → BoundarySpace negative :=
  Sum.elim (localBoundaryInclusion negative) (outsideBoundaryInclusion negative)

theorem continuous_boundaryMk (negative : Bool) : Continuous (boundaryMk negative) :=
  Continuous.sumElim (continuous_localBoundaryInclusion negative)
    (continuous_outsideBoundaryInclusion negative)

theorem surjective_boundaryMk (negative : Bool) : Function.Surjective (boundaryMk negative) := by
  intro p
  obtain ⟨q, hq⟩ := (isQuotientMap_adjunctionMk (localPorts negative) outsidePorts).surjective p.1
  cases q with
  | inl q =>
    change localInclusion negative q = p.1 at hq
    have hp : q ∈ localBoundary negative := (localInclusion_mem_iff negative q).mp (by rw [hq]; exact p.2)
    exact ⟨Sum.inl ⟨q, hp⟩, Subtype.ext hq⟩
  | inr q =>
    change outsideInclusion negative q = p.1 at hq
    have hp : q ∈ outsideBoundary := (outsideInclusion_mem_iff negative q).mp (by rw [hq]; exact p.2)
    exact ⟨Sum.inr ⟨q, hp⟩, Subtype.ext hq⟩

/-- The boundary's actual topology is the quotient topology of its two
compact boundary pieces; no boundary-manifold assumption is used. -/
theorem isQuotientMap_boundaryMk (negative : Bool) : IsQuotientMap (boundaryMk negative) :=
  IsQuotientMap.of_surjective_continuous (surjective_boundaryMk negative)
    (continuous_boundaryMk negative)

end Poincare4D.GlobalPlumbingBoundaryDefs
