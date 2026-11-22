import I4XControlledReduction
import I4XCompactSide
import I4XCompactFinite
import I4XPreservation

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem i4GeometryWR21_of_remaining_leaves (R : OriginalRealization U)
    (hcompact : CompactSideBufferLeaf R) (hfg : CompactSideAbsoluteFiniteLeaf R)
    (habs : AbsoluteDiskImageLeaf R) (hboundary : ConnectingDiskImageLeaf R)
    (hbatch : BatchRealizationLeaf R) (hh1 : CorePairH1Leaf R)
    (hpreserve : CocoreRemovalPreserveLeaf R) : i4GeometryWR21 R :=
  i4GeometryWR21_of_pair_image_leaves R
    (compactSideExcisionLeaf_of_buffer R hcompact)
    (compactPairFinite_of_absolute R hfg)
    habs hboundary hbatch hh1 (preserveLeaf_of_cocore_removal R hpreserve)

end Poincare4D.H1.Handle.I4X
