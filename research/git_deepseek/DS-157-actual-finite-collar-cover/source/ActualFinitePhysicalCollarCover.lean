import ActualFrontierClosedCollarData
import ActualProtectedCollarSupports
import ConnellyPeakedCutoffs

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualFinitePhysicalCollarCover

open ProperCobordism OriginalCountableMorseDecomposition ActualFinitePhysicalHalfhandleFamily
  ActualPhysicalStageRefinement ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles
  Poincare4D.ActualFrontierClosedCollarData
  Poincare4D.ActualProtectedCollarSupports
  Poincare4D.ActualStrictPhysicalTails
  Poincare4D.ClosedFrontierOneSidedCollar

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} (F : CofinalFamily R) (n : ℕ)

/-- CP1 -/
theorem exists_physical_closed_collar_patch (x : frontier (physicalTail F (n+1))) :
    ∃ d : ClosedCollarPatch (physicalTail F (n+1)) (physicalTail_closed F (n+1))
        (actualBand F n) x,
      (∀ z, d.collar z ∈ range (frontierInA (physicalTail_closed F (n+1))) ↔ (z.2:ℝ)=0) ∧
      (∀ z, (d.collar z : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P)) ↔
             (z.1 : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P))) ∧
      (∀ z, (d.collar z : CappedCylinder (U:Set P)) ∈ range (top (U:Set P)) ↔
             (z.1 : CappedCylinder (U:Set P)) ∈ range (top (U:Set P))) := by
  classical
  let D := F.stage (n+1)
  let Q := physicalRefinement D
  have hO : IsOpen (actualBand F n) := actualBand_isOpen F n
  have hxO : (x : CappedCylinder (U:Set P)) ∈ actualBand F n :=
    physicalFrontier_next_subset_actualBand F n x.property
  obtain ⟨d, hd, hb, ht⟩ := exists_actual_closed_physical_collar_patch D Q x
    (actualBand F n) hO hxO
  refine ⟨d, hd, ?_, ?_⟩
  · intro z
    have h := hb z
    simp only [bottomMark, Set.mem_preimage, boundaryInclusion, frontierInclusion_coe] at h
    convert h using 2
  · intro z
    have h := ht z
    simp only [topMark, Set.mem_preimage, boundaryInclusion, frontierInclusion_coe] at h
    convert h using 2

/-- CP2 -/
theorem exists_finite_physical_collar_cover :
    ∃ m : ℕ, ∃ centers : Fin m → frontier (physicalTail F (n+1)),
      ∃ d : ∀ i, ClosedCollarPatch (physicalTail F (n+1)) (physicalTail_closed F (n+1))
        (actualBand F n) (centers i),
      (∀ b : frontier (physicalTail F (n+1)), ∃ i, b ∈ (d i).inner) ∧
      (∀ i z, (d i).collar z ∈ range (frontierInA (physicalTail_closed F (n+1))) ↔
        (z.2:ℝ)=0) ∧
      (∀ i z, ((d i).collar z : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P)) ↔
             (z.1 : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P))) ∧
      (∀ i z, ((d i).collar z : CappedCylinder (U:Set P)) ∈ range (top (U:Set P)) ↔
             (z.1 : CappedCylinder (U:Set P)) ∈ range (top (U:Set P))) := by
  classical
  letI : CompactSpace (frontier (physicalTail F (n+1))) :=
    isCompact_iff_compactSpace.mp (physicalFrontier_isCompact F (n+1))
  have hpt : ∀ x : frontier (physicalTail F (n+1)),
      ∃ d : ClosedCollarPatch (physicalTail F (n+1)) (physicalTail_closed F (n+1))
          (actualBand F n) x,
        (∀ z, d.collar z ∈ range (frontierInA (physicalTail_closed F (n+1))) ↔
          (z.2:ℝ)=0) ∧
        (∀ z, (d.collar z : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P)) ↔
               (z.1 : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P))) ∧
        (∀ z, (d.collar z : CappedCylinder (U:Set P)) ∈ range (top (U:Set P)) ↔
               (z.1 : CappedCylinder (U:Set P)) ∈ range (top (U:Set P))) :=
    fun x => exists_physical_closed_collar_patch F n x
  let patch : (x : frontier (physicalTail F (n+1))) →
      ClosedCollarPatch (physicalTail F (n+1)) (physicalTail_closed F (n+1))
        (actualBand F n) x :=
    fun x => Classical.choose (hpt x)
  have hcov : (univ : Set (frontier (physicalTail F (n+1)))) ⊆
      ⋃ x, (patch x).inner := by
    intro b hb
    exact mem_iUnion.mpr ⟨b, (patch b).center_mem⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : frontier (physicalTail F (n+1)) => (patch x).inner)
    (fun x => (patch x).inner_open) hcov
  let m := Fintype.card t
  let e : Fin m ≃ t := (Fintype.equivFin t).symm
  let centers : Fin m → frontier (physicalTail F (n+1)) := fun i => (e i).val
  let d : ∀ i, ClosedCollarPatch (physicalTail F (n+1)) (physicalTail_closed F (n+1))
      (actualBand F n) (centers i) := fun i => patch (centers i)
  refine ⟨m, centers, d, ?_, ?_, ?_, ?_⟩
  · intro b
    have hb : b ∈ ⋃ x ∈ (t : Set (frontier (physicalTail F (n+1)))), (patch x).inner :=
      ht (mem_univ b)
    rw [Set.mem_iUnion] at hb
    obtain ⟨x, hb⟩ := hb
    rw [Set.mem_iUnion] at hb
    obtain ⟨hxt, hbx⟩ := hb
    let i : Fin m := e.symm ⟨x, hxt⟩
    have hi : centers i = x := by simp [centers, i]
    refine ⟨i, ?_⟩
    have hdi : (d i).inner = (patch x).inner := by
      dsimp [d]
      rw [hi]
    rwa [hdi]
  · intro i z
    exact (Classical.choose_spec (hpt (centers i))).1 z
  · intro i z
    exact (Classical.choose_spec (hpt (centers i))).2.1 z
  · intro i z
    exact (Classical.choose_spec (hpt (centers i))).2.2 z

/-- CP3 -/
theorem exists_actual_finite_physical_collar_cover :
    ∃ m : ℕ, ∃ centers : Fin m → frontier (physicalTail F (n+1)),
      ∃ d : ∀ i, ClosedCollarPatch (physicalTail F (n+1)) (physicalTail_closed F (n+1))
        (actualBand F n) (centers i),
      (∀ b : frontier (physicalTail F (n+1)), ∃ i, b ∈ (d i).inner) ∧
      (∀ i z, (d i).collar z ∈ range (frontierInA (physicalTail_closed F (n+1))) ↔
        (z.2:ℝ)=0) ∧
      (∀ i z, ((d i).collar z : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P)) ↔
             (z.1 : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P))) ∧
      (∀ i z, ((d i).collar z : CappedCylinder (U:Set P)) ∈ range (top (U:Set P)) ↔
             (z.1 : CappedCylinder (U:Set P)) ∈ range (top (U:Set P))) ∧
      ∃ l : Fin m → C(frontier (physicalTail F (n+1)), ℝ),
        (∀ i, tsupport (l i) ⊆ (d i).inner) ∧
        (∀ i b, l i b ∈ Icc (0:ℝ) 1) ∧
        (∀ b, ∃ i, l i b = 1) := by
  classical
  obtain ⟨m, centers, d, hcover, hbd, hbot, htop⟩ :=
    exists_finite_physical_collar_cover F n
  letI : CompactSpace (frontier (physicalTail F (n+1))) :=
    isCompact_iff_compactSpace.mp (physicalFrontier_isCompact F (n+1))
  obtain ⟨l, hs, hr, hp, _hn⟩ :=
    Poincare4D.ConnellyFiniteCoverLowering.exists_peaked_cutoffs_of_compact_finite_cover
      (fun i => (d i).inner) (fun i => (d i).inner_open) hcover
  exact ⟨m, centers, d, hcover, hbd, hbot, htop, l, hs, hr, hp⟩

end Poincare4D.ActualFinitePhysicalCollarCover
