import I3URetainedMarkedRead

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev ExchangeGeometry.MarkedReads {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) : Prop :=
  ∀ i, Nonempty (DiskMarkComparison E.presentation i (E.disk i).read)

/-- A presentation of the new tail indexed by precisely the same reads. -/
structure RebasedDiskPresentation {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (Y : Set (W U)) where
  presentation : Presentation Y
  index : Fin presentation.count ≃ Fin E.presentation.count
  side_exact : ∀ j, (presentation.mark j).side = (E.presentation.mark (index j)).side
  comparison : ∀ j, Nonempty (DiskMarkComparison presentation j (E.disk (index j)).read)

theorem marked_relations_of_retained_reads {X : Set (W U)} {N : NeatFrontier U X}
    {A : Presentation X} (f : Fin A.count → Disk 2 → W U)
    (hLink : ∀ i, Nonempty (DiskMarkComparison A i (f i)))
    (D : ∀ i, ExchangeBoundaryMark N (A.mark i).side (f i))
    (hCont : ∀ i, ContinuousOn (f i) (closedBall 0 1))
    (hX : ∀ i, MapsTo (f i) (closedBall 0 1) X) :
    MarkedRelations (Subset.rfl : X ⊆ X) A := by
  intro i
  obtain ⟨C⟩ := hLink i
  obtain ⟨δ,hδ⟩ := retained_marked_read_relation C (D i) (hCont i) (hX i)
  let M := A.mark i
  let e := (intoTail M.side X).continuous
  let j := (intoSide M.side (Subset.rfl : X ⊆ X)).continuous
  refine ⟨δ.map j,?_⟩
  have hP : M.path.map (inc X X Subset.rfl).continuous = M.path := Path.ext rfl
  have hOut : ((δ.map j).map e) = δ.map e := Path.ext rfl
  change (M.path.map (inc X X Subset.rfl).continuous).Homotopic ((δ.map j).map e)
  rw [hP,hOut]
  exact hδ

end Poincare4D.H1.Handle.I3U
