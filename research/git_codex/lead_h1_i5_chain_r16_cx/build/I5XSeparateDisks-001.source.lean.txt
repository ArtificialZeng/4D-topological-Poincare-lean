import I5XMarkedDisks

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

theorem exists_pairwise_disjoint_open_neighborhoods {Z ι : Type} [TopologicalSpace Z] [T2Space Z]
    [Finite ι] (K : ι → Set Z) (hK : ∀ i, IsCompact (K i)) (hDisj : Pairwise (fun i j => Disjoint (K i) (K j)))
    {B : Set Z} (hB : IsOpen B) (hKB : ∀ i, K i ⊆ B) :
    ∃ O : ι → Set Z, (∀ i, IsOpen (O i) ∧ K i ⊆ O i ∧ O i ⊆ B) ∧
      Pairwise (fun i j => Disjoint (O i) (O j)) := by
  classical
  have h (i j : ι) : ∃ Q R : Set Z, IsOpen Q ∧ IsOpen R ∧ K i ⊆ Q ∧ K j ⊆ R ∧
      (i ≠ j → Disjoint Q R) := by
    by_cases he : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _, fun h => (h he).elim⟩
    · obtain ⟨Q, R, hQ, hR, hi, hj, hd⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hDisj he)
      exact ⟨Q,R,hQ,hR,hi,hj,fun _ => hd⟩
  choose Q R hQ hR hQi hRj hd using h
  let O : ι → Set Z := fun i => B ∩ ⋂ j, (Q i j ∩ R j i)
  refine ⟨O, fun i => ⟨hB.inter (isOpen_iInter_of_finite (fun j => (hQ i j).inter (hR j i))), ?_,
    inter_subset_left⟩, ?_⟩
  · intro z hz
    exact ⟨hKB i hz, mem_iInter.mpr (fun j => ⟨hQi i j hz, hRj j i hz⟩)⟩
  · intro i j hij
    exact (hd i j hij).mono
      (fun _ hz => ((mem_iInter.mp hz.2) j).1)
      (fun _ hz => ((mem_iInter.mp hz.2) i).2)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual canonical disks inhabit the paired boundary-transverse geometry. -/
def boundaryTransverseDiskOfCanonical {B X : Set (W U)} {N : NeatFrontier U X}
    (D : FrontierDisk B X N) : I5C.BoundaryTransverseDisk X N B :=
  let D' := D.toPaired
  ⟨D'.map, D'.smooth, D'.injOn, D'.immersion, D'.in_band, D'.in_interior,
    D'.boundary_frontier, D'.transverse_boundary⟩

/-- The finite-family disjointness adds no transversality premise. Use the single-disk result
in pairwise disjoint open neighborhoods of the actual closed disk images. -/
theorem disjointInteriorTransversalityLeaf_of_single (hReg : I5C.InteriorTransversalityLeaf U) :
    I5C.DisjointInteriorTransversalityLeaf U := by
  intro X N hX B hB r D hDisj
  let K := fun i => (D i).disk
  have hK (i : Fin r) : IsCompact (K i) :=
    (isCompact_closedBall (0 : Disk 2) 1).image (D i).smooth.continuous
  obtain ⟨O, hO, hOdisj⟩ := exists_pairwise_disjoint_open_neighborhoods K hK hDisj
    hB (fun i => (D i).in_band)
  let narrow (i : Fin r) : I5C.BoundaryTransverseDisk X N (O i) :=
    { D i with in_band := (hO i).2.1 }
  have h (i : Fin r) : ∃ E : I5C.TransverseInteriorDisk X N (O i),
      E.disk ⊆ O i ∧ EqOn E.map (D i).map (sphere 0 1) :=
    hReg X N hX (O i) (hO i).1 (narrow i)
  choose E hE hBdry using h
  let enlarge (i : Fin r) : I5C.TransverseInteriorDisk X N B :=
    { E i with in_band := ((E i).in_band).trans (hO i).2.2 }
  exact ⟨enlarge, fun i j hij => (hOdisj hij).mono (hE i) (hE j), hBdry⟩

theorem interiorInitialDiskFamilyTarget_of_marked_circles_and_single
    (hMarks : markedFrontierEmbeddedCirclesLeaf U)
    (hFill : I5C.SmoothEmbeddedDisksLeaf U)
    (hReg : I5C.InteriorTransversalityLeaf U) :
    interiorInitialDiskFamilyTarget U :=
  interiorInitialDiskFamilyTarget_of_marked_circles hMarks hFill
    (disjointInteriorTransversalityLeaf_of_single hReg)

end Poincare4D.H1.Handle.I5X
