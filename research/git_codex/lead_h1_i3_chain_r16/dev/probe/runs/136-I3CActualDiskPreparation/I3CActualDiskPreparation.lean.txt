import I3CPairedObstruction
import I3CMarkedInteriorPush

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3Collar
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The paired collar preparation consumes exactly the original disk producer's
homotopies, with their own boundary paths and the fixed band. -/
theorem actual_collaredDiskFamily {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} (N : NeatFrontier U X) (A : Presentation X)
    (h : OriginalDisks R m b A) :
    let γ := fun i : Fin A.count => (A.mark i).path.map
      (f := (Subtype.val : X → W U)) continuous_subtype_val
    ∃ δ : ∀ i, Path (A.mark i).left.val (A.mark i).right.val,
      ∃ Δ : ∀ i, (γ i).Homotopy (δ i),
        Nonempty (∀ i, I3A.CollaredDisk R m b X N (A.mark i).side (γ i) (δ i) (Δ i)) := by
  obtain ⟨δ,Δ,D,hδ,hD,hRead,_,hLower,hUpper⟩ := h
  refine ⟨δ,Δ,⟨fun i => (collaredDisk_of_controlled_side_homotopy (A.mark i).side _
    (δ i) (Δ i) ?_ ?_ ?_).some⟩⟩
  · intro t
    exact ⟨((A.mark i).path t).property,hLower i t ▸ hD i (lowerSemicircle t)⟩
  · intro t
    exact ⟨hδ i t, hUpper i t ▸ hD i (upperSemicircle t)⟩
  · intro z
    exact hRead i z ▸ hD i (diskQuotient z)

/-- The failed paired input is inhabited by the original producer even
though its specified smooth output is empty for a positive batch. -/
theorem paired_interiorEmbedding_refuted_by_originalDisks {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} (N : NeatFrontier U X) (A : Presentation X)
    (h : OriginalDisks R m b A) (hpos : 0 < A.count) :
    ¬ I3A.RelativeDiskInteriorEmbeddingLeaf R := by
  intro H
  obtain ⟨δ,Δ,⟨C⟩⟩ := actual_collaredDiskFamily N A h
  obtain ⟨p',q',left,right,L,η,hL,hR,hη,⟨F⟩⟩ :=
    H m b X N (fun i => (A.mark i).side)
      (fun i => (A.mark i).left.val) (fun i => (A.mark i).right.val) _ δ Δ C
  exact (paired_smoothDiskFamily_isEmpty hpos _ p' q' L).false F

/-- A continuously filled marked disk already has a representative whose
open disk is in the physical interior. This uses the actual admitted collar
producer, with no smoothness assumed on the new disk's middle. -/
theorem actual_collaredDisk_interior_read {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {s : Side} {p q : W U}
    {γ δ : Path p q} {Δ : γ.Homotopy δ} (C : I3A.CollaredDisk R m b X N s γ δ Δ) :
    ∃ G : C(ClosedDisk,W U), (∀ z, G z ∈ H1.band R m b) ∧
      (∀ z, diskRadius z < 1 → G z ∈ interiorStratum U) ∧
      (∀ z (hz : C.v ≤ diskRadius z),
        G z = C.M.collar (diskInAnnulus z (C.hv.le.trans hz))) :=
  marked_filling_with_interior_read C.M C.hv C.hv₁ C.F C.F_band C.F_shell

/-- The actual old tail has compact frontier under the upper endpoint
condition already used in the finite-presentation leaf. -/
theorem compact_frontier_of_high_tail (R : OriginalRealization U) (h : ℕ) {X : Set (W U)}
    (hHigh : {w | R.inputs.level h ≤ R.function w} ⊆ X) :
    IsCompact (frontier X) := by
  refine (R.exhaustion.isCompact h).of_isClosed_subset isClosed_frontier ?_
  intro w hw
  rw [R.exhaustion_eq]
  change R.function w ≤ R.inputs.level h
  by_contra! hh
  have hOpen : IsOpen {x | R.inputs.level h < R.function x} :=
    isOpen_lt continuous_const R.data.smooth.continuous
  apply hw.2
  refine mem_interior.mpr ⟨{x | R.inputs.level h < R.function x},?_,hOpen,hh⟩
  intro x hx
  exact hHigh (show R.inputs.level h ≤ R.function x from
    (show R.inputs.level h < R.function x from hx).le)

end Poincare4D.H1.Handle.I3C
