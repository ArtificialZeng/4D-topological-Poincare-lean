import I4XReduction
import I4XTracePush
import I4XDiskGeneration

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem inv4_of_controlled_batch {R : OriginalRealization U} {m n b h : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N}
    (res : BatchResult B) (hclosed : IsClosed X) (hspan : BatchGenerates B)
    (hh1 : CorePairH1Leaf R) (hbound : h ≤ b) (hdeep : originalTail R h ⊆ X) :
    Inv4 n res.tail := by
  have hcore := coreBase_vanishes R B hclosed hh1 hspan
  have htrace : Subsingleton (integralRelativeHomology 2 (traceBase res)) :=
    (controlledTracePushLeaf_holds R res hbound hdeep).2.subsingleton
  have hnew : Subsingleton (integralRelativeHomology 2 (minusBoundary n res.tail)) :=
    (controlledSurgeryExcisionLeaf_holds R res hbound hdeep).1.subsingleton
  by_cases odd : n % 2 = 1 <;> simpa only [Inv4, minusBoundary, minusSide, odd,
    ite_true, ite_false, sideSet] using hnew

/-- Remaining I4 inputs after the initial and post-subtraction comparisons. -/
theorem i4GeometryWR21_of_controlled_leaves (R : OriginalRealization U)
    (hcompact : CompactSideExcisionLeaf R) (hfg : CompactPairFiniteLeaf R)
    (hdisks : DiskGenerationLeaf R) (hbatch : BatchRealizationLeaf R)
    (hh1 : CorePairH1Leaf R) (hpreserve : PreserveLeaf R) : i4GeometryWR21 R := by
  have hfinite := finiteGeneration_of_compact_pair R (collarExcisionLeaf_holds R) hcompact hfg
  obtain ⟨d, hbatch⟩ := hbatch
  refine ⟨d, ?_⟩
  intro m n hn X N hclosed hprev hmeet habove h hdeep
  have hin : TailInput R d m n h X := ⟨hn, hclosed, hprev, hmeet, habove, hdeep⟩
  have hd := finiteDiskSpan_of_finite n X (hfinite d m n h X N hin)
    (hdisks d m n h X N hin)
  obtain ⟨b, hb, B, hBg⟩ := hbatch m n h X N hin hd
  refine ⟨b, hb, 1, ?_⟩
  change stepW i4Allowed (band R m b) X N (fun Y _ => InvUpTo 4 n Y)
  refine ⟨.subtract, B.j, B.sites, (fun i => ⟨rfl, B.index_two i⟩), B.disjoint,
    B.support, B.open_support, B.cores_in_support, B.support_in_band, ?_⟩
  intro res
  have hp := hpreserve res hclosed hprev
  have h4 := inv4_of_controlled_batch res hclosed hBg hh1 hb hdeep
  exact ⟨fun _ => hp.1 (by decide), fun _ => hp.2.1 (by decide),
    fun _ => hp.2.2.1 (by decide), fun _ => h4, fun h => by omega⟩

theorem i4GeometryWR21_of_pair_image_leaves (R : OriginalRealization U)
    (hcompact : CompactSideExcisionLeaf R) (hfg : CompactPairFiniteLeaf R)
    (habs : AbsoluteDiskImageLeaf R) (hboundary : ConnectingDiskImageLeaf R)
    (hbatch : BatchRealizationLeaf R) (hh1 : CorePairH1Leaf R)
    (hpreserve : PreserveLeaf R) : i4GeometryWR21 R :=
  i4GeometryWR21_of_controlled_leaves R hcompact hfg
    (diskGeneration_of_pair_images R habs hboundary) hbatch hh1 hpreserve

end Poincare4D.H1.Handle.I4X
