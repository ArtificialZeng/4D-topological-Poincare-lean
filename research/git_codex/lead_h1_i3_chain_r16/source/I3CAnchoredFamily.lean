import I3CAnchoredCollars
import I3CDiskGeneralPosition

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

def Presentation.ambientMark {X : Set (W U)} (A : Presentation X) (i : Fin A.count) :
    Path (A.mark i).left.val (A.mark i).right.val :=
  (A.mark i).path.map (f := (Subtype.val : X → W U)) continuous_subtype_val

structure AnchoredCollarBatch (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)}
    (N : NeatFrontier U X) (A : Presentation X) where
  δ : ∀ i, Path (A.mark i).left.val (A.mark i).right.val
  Δ : ∀ i, (A.ambientMark i).Homotopy (δ i)
  raw : ∀ i, I3A.CollaredDisk R m b X N (A.mark i).side (A.ambientMark i) (δ i) (Δ i)
  admitted : ∀ i, ActualAdmittedCollar (raw i)

theorem original_disks_produce_anchored_collars {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} (A : Presentation X) (h : OriginalDisks R m b A) :
    Nonempty (AnchoredCollarBatch R m b N A) := by
  obtain ⟨δ,Δ,C,⟨D⟩⟩ := original_disks_admit_regular_collars (N := N) A h
  exact ⟨⟨δ,Δ,C,D⟩⟩

def AnchoredCollarBatch.disjointShells {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {A : Presentation X} (F : AnchoredCollarBatch R m b N A) : Prop :=
  Pairwise (fun i j => Disjoint
    ((F.admitted i).diskTwo.seed '' DGP.shell (Disk 2) (F.admitted i).diskTwo.r)
    ((F.admitted j).diskTwo.seed '' DGP.shell (Disk 2) (F.admitted j).diskTwo.r))

def DisjointAnchoredCollarsLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b : ℕ) (X : Set (W U)) (N : NeatFrontier U X) (A : Presentation X),
    OriginalDisks R m b A → ∃ F : AnchoredCollarBatch R m b N A, F.disjointShells

theorem disjoint_anchored_collars_of_at_most_one_mark {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {A : Presentation X} (h : OriginalDisks R m b A)
    (hCount : A.count ≤ 1) : ∃ F : AnchoredCollarBatch R m b N A, F.disjointShells := by
  obtain ⟨F⟩ := original_disks_produce_anchored_collars (N := N) A h
  refine ⟨F,?_⟩
  intro i j hij
  exact (hij (Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega))).elim

structure AnchoredEmbeddedBatch (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)}
    (N : NeatFrontier U X) (A : Presentation X) where
  collars : AnchoredCollarBatch R m b N A
  disk : ∀ i, DGP.RelativeDiskResult (collars.admitted i).diskTwo
  disjoint : Pairwise (fun i j => Disjoint
    ((disk i).read '' closedBall 0 1) ((disk j).read '' closedBall 0 1))

/-- Run one simultaneous DGP call on the actual anchored family, including
the exact retained shell and phase for each original mark. -/
theorem embedded_batch_of_disjoint_anchored_collars (R : OriginalRealization U) (m b : ℕ)
    {X : Set (W U)} {N : NeatFrontier U X} {A : Presentation X}
    (hDGP : DGP.DiskGeneralPosition U) (F : AnchoredCollarBatch R m b N A)
    (h : F.disjointShells) : Nonempty (AnchoredEmbeddedBatch R m b N A) := by
  let B := H1.band R m b
  have hB : IsOpen B :=
    (isOpen_lt continuous_const R.data.smooth.continuous).inter
      (isOpen_lt R.data.smooth.continuous continuous_const)
  obtain ⟨D,hD⟩ := hDGP (Disk 2) Complex.orthonormalBasisOneI.repr N B hB
    (k := A.count) (fun _ => B ∩ interiorStratum U)
    (fun _ => hB.inter DGP.interior_open) (fun _ => Subset.rfl)
    (fun i => (F.admitted i).diskTwo) h
  exact ⟨⟨F,D,hD⟩⟩

end Poincare4D.H1.Handle.I3C
