import ActualOppositeClosedCollarData
import ActualOppositePhysicalFrontier
import ConnellyPeakedCutoffs

/-!
# Finite actual closed-collar cover of the actual opposite physical frontier

For the *same* original selected cofinal family `F : CofinalFamily R` and the
*same* original index `n`, put

`C = oppositePhysicalTail F n = closure ((physicalTail F (n+1))ᶜ)`.

The preceding actual opposite packet supplies, at every point `x : frontier C`,
ONE honest closed collar patch

`d : ClosedCollarPatch C (oppositePhysicalTail_isClosed F n) (actualBand F n) x`

with the literal zero-time frontier, whole-closed-product control in the SAME
protected band `actualBand F n`, and BOTH literal physical-end laws on the SAME
`d`.  This module performs the remaining finite compact work only:

* the actual compactness of `frontier C` comes from
  `oppositePhysicalTail_frontier F n` and the already proved
  `physicalFrontier_isCompact F (n+1)`;
* one pointwise patch is chosen once and the SAME family is restricted to
  `Fin m` by `Fintype.equivFin` after a finite subcover;
* the supplied `ConnellyFiniteCoverLowering.exists_peaked_cutoffs_of_compact_finite_cover`
  is applied to the SAME `(d i).inner` family, yielding same-index peaked
  cutoffs.

No global outside collar, ambient bicollar, exterior collar, shell-manifold or
relative-exchange structure is produced here, and no collar, cover, compactness,
exhaustion, `F`/`Q` or desired-cutoff hypothesis is added.  The original
Poincare theorem remains incomplete.
-/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualFiniteOppositePhysicalCollarCover

open ProperCobordism OriginalCountableMorseDecomposition ActualFinitePhysicalHalfhandleFamily
  ActualPhysicalStageRefinement ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles
  Poincare4D.ActualFrontierClosedCollarData
  Poincare4D.ActualProtectedCollarSupports
  Poincare4D.ActualStrictPhysicalTails
  Poincare4D.ActualOppositePhysicalFrontier
  Poincare4D.ActualOppositeClosedCollarData
  Poincare4D.ClosedFrontierOneSidedCollar

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- The actual opposite physical frontier is compact in the literal capped
ambient cylinder: the frontier identification is the already proved
`oppositePhysicalTail_frontier`, and compactness is the original physical
frontier compactness `physicalFrontier_isCompact F (n+1)`.  No compactness
premise is added. -/
theorem oppositePhysicalFrontier_isCompact (F : CofinalFamily R) (n : ℕ) :
    IsCompact (frontier (oppositePhysicalTail F n)) := by
  rw [oppositePhysicalTail_frontier F n]
  exact physicalFrontier_isCompact F (n+1)

/-- Finite closed-collar cover of the actual opposite physical frontier, with
the SAME `F`, the SAME `n`, the SAME actual protected band and the SAME
selection of one actual patch at each covered point.  All properties are
inherited from the pointwise actual opposite supplier; the only new work is the
finite subcover restriction by `Fintype.equivFin`.  The empty-frontier case is
included with `m = 0` and no nonempty hypothesis. -/
theorem exists_finite_actual_opposite_physical_collar_cover
    (F : CofinalFamily R) (n : ℕ) :
    ∃ m : ℕ, ∃ centers : Fin m → frontier (oppositePhysicalTail F n),
      ∃ d : ∀ i, ClosedCollarPatch (oppositePhysicalTail F n)
        (oppositePhysicalTail_isClosed F n) (actualBand F n) (centers i),
      (∀ b : frontier (oppositePhysicalTail F n), ∃ i, b ∈ (d i).inner) ∧
      (∀ i z, (d i).collar z ∈ range (frontierInA (oppositePhysicalTail_isClosed F n)) ↔
        (z.2:ℝ)=0) ∧
      (∀ i z, ((d i).collar z : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P)) ↔
             (z.1 : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P))) ∧
      (∀ i z, ((d i).collar z : CappedCylinder (U:Set P)) ∈ range (top (U:Set P)) ↔
             (z.1 : CappedCylinder (U:Set P)) ∈ range (top (U:Set P))) := by
  classical
  letI : CompactSpace (frontier (oppositePhysicalTail F n)) :=
    isCompact_iff_compactSpace.mp (oppositePhysicalFrontier_isCompact F n)
  have hpt : ∀ x : frontier (oppositePhysicalTail F n),
      ∃ d : ClosedCollarPatch (oppositePhysicalTail F n)
          (oppositePhysicalTail_isClosed F n) (actualBand F n) x,
        (∀ z, d.collar z ∈ range (frontierInA (oppositePhysicalTail_isClosed F n)) ↔
          (z.2:ℝ)=0) ∧
        (∀ z, (d.collar z : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P)) ↔
               (z.1 : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P))) ∧
        (∀ z, (d.collar z : CappedCylinder (U:Set P)) ∈ range (top (U:Set P)) ↔
               (z.1 : CappedCylinder (U:Set P)) ∈ range (top (U:Set P))) :=
    fun x => exists_actual_closed_opposite_physical_collar_patch F n x
  let patch : (x : frontier (oppositePhysicalTail F n)) →
      ClosedCollarPatch (oppositePhysicalTail F n)
        (oppositePhysicalTail_isClosed F n) (actualBand F n) x :=
    fun x => Classical.choose (hpt x)
  have hcov : (univ : Set (frontier (oppositePhysicalTail F n))) ⊆
      ⋃ x, (patch x).inner := by
    intro b hb
    exact mem_iUnion.mpr ⟨b, (patch b).center_mem⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : frontier (oppositePhysicalTail F n) => (patch x).inner)
    (fun x => (patch x).inner_open) hcov
  let m := Fintype.card t
  let e : Fin m ≃ t := (Fintype.equivFin t).symm
  let centers : Fin m → frontier (oppositePhysicalTail F n) := fun i => (e i).val
  let d : ∀ i, ClosedCollarPatch (oppositePhysicalTail F n)
      (oppositePhysicalTail_isClosed F n) (actualBand F n) (centers i) :=
    fun i => patch (centers i)
  refine ⟨m, centers, d, ?_, ?_, ?_, ?_⟩
  · intro b
    have hb : b ∈ ⋃ x ∈ (t : Set (frontier (oppositePhysicalTail F n))), (patch x).inner :=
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

/-- The exact actual opposite finite collar cover: the finite same-`F`/same-`n`
family of actual closed patches covering the actual opposite physical frontier,
with the literal frontier/bottom/top laws on the SAME patches and one
same-index peaked cutoff family on the SAME open inner patches.

This is the complete finite compact input needed by the outside Connelly
constructions.  It is not a global outside collar, an ambient bicollar, or a
product structure. -/
theorem exists_actual_finite_opposite_physical_collar_cover
    (F : CofinalFamily R) (n : ℕ) :
    ∃ m : ℕ, ∃ centers : Fin m → frontier (oppositePhysicalTail F n),
      ∃ d : ∀ i, ClosedCollarPatch (oppositePhysicalTail F n)
        (oppositePhysicalTail_isClosed F n) (actualBand F n) (centers i),
      (∀ b : frontier (oppositePhysicalTail F n), ∃ i, b ∈ (d i).inner) ∧
      (∀ i z, (d i).collar z ∈ range (frontierInA (oppositePhysicalTail_isClosed F n)) ↔
        (z.2:ℝ)=0) ∧
      (∀ i z, ((d i).collar z : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P)) ↔
             (z.1 : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P))) ∧
      (∀ i z, ((d i).collar z : CappedCylinder (U:Set P)) ∈ range (top (U:Set P)) ↔
             (z.1 : CappedCylinder (U:Set P)) ∈ range (top (U:Set P))) ∧
      ∃ l : Fin m → C(frontier (oppositePhysicalTail F n), ℝ),
        (∀ i, tsupport (l i) ⊆ (d i).inner) ∧
        (∀ i b, l i b ∈ Icc (0:ℝ) 1) ∧
        (∀ b, ∃ i, l i b = 1) := by
  classical
  obtain ⟨m, centers, d, hcover, hbd, hbot, htop⟩ :=
    exists_finite_actual_opposite_physical_collar_cover F n
  letI : CompactSpace (frontier (oppositePhysicalTail F n)) :=
    isCompact_iff_compactSpace.mp (oppositePhysicalFrontier_isCompact F n)
  obtain ⟨l, hs, hr, hp, _hn⟩ :=
    Poincare4D.ConnellyFiniteCoverLowering.exists_peaked_cutoffs_of_compact_finite_cover
      (fun i => (d i).inner) (fun i => (d i).inner_open) hcover
  exact ⟨m, centers, d, hcover, hbd, hbot, htop, l, hs, hr, hp⟩

end Poincare4D.ActualFiniteOppositePhysicalCollarCover
