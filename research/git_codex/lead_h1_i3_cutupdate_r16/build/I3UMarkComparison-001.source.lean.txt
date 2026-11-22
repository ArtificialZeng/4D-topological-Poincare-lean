import I3CExchangeClose
import I3CAnchoredRetention

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3DiskSource I3AttachingCircle

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The associated lower edge represents the mark with physical-side
whiskers, in the current tail. -/
structure DiskMarkComparison {X : Set (W U)} (A : Presentation X)
    (i : Fin A.count) (f : Disk 2 → W U) where
  p : W U
  q : W U
  left : Path p (A.mark i).left.val
  right : Path (A.mark i).right.val q
  left_mem : ∀ t, left t ∈ X ∩ sideSet U (A.mark i).side
  right_mem : ∀ t, right t ∈ X ∩ sideSet U (A.mark i).side
  lower : Path p q
  read_lower : ∀ t : unitInterval,
    lower t = f (Complex.orthonormalBasisOneI.repr (lowerSemicircle t).val)
  compare : ((left.trans (A.ambientMark i)).trans right).Homotopy lower
  compare_mem : ∀ z, compare z ∈ X

/-- The actual anchored family supplies the missing comparison even before
its reads have been retained. -/
theorem anchored_embedded_batch_disk_mark_comparison {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {A : Presentation X}
    (F : AnchoredEmbeddedBatch R m b N A) (i : Fin A.count) :
    Nonempty (DiskMarkComparison A i (F.disk i).read) := by
  let C := F.collars.raw i
  let D := F.collars.admitted i
  let L := C.ηL.trans ((C.T.lowerHom.trans C.E.improved.homotopy).trans
    (longitudeHom C.E.improved.lower))
  refine ⟨{
    p := C.p'
    q := C.q'
    left := C.left
    right := C.right
    left_mem := fun t => (C.left_mem t).1
    right_mem := fun t => (C.right_mem t).1
    lower := longitudePath C.E.improved.lower
    read_lower := ?_
    compare := L
    compare_mem := ?_ }⟩
  · intro t
    exact ((relative_result_reads_actual_annulus D (F.disk i) _ (I3Collar.lower_diskRadius t)).trans
      (D.annulus.lower_read C.E D.upper t)).symm
  · exact I3Collar.trans_mem _ _ (fun z => (C.ηL_mem z).1)
      (I3Collar.trans_mem _ _ (fun z => (C.E.improved.old_class z).1)
        (longitudeHom_mem _ (fun t => (neat_interior_eq N).symm ▸
          (show C.E.improved.lower t ∈ {w | N.c < N.ρ w} from
            (C.E.improved.lower_in_strict_band t).1)) |> fun h => fun z => interior_subset (h z)))

end Poincare4D.H1.Handle.I3U
