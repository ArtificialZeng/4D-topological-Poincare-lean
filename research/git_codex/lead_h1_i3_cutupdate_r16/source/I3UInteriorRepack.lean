import I3UInteriorRegular
import I3UMarkedPresentation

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

theorem interior_state_of_rebased_marked_disks {B X : Set (W U)} {N : NeatFrontier U X}
    {n : ℕ} (S : ExchangeState B n N) (hB : IsOpen B)
    (i : Fin S.geometry.presentation.count) (C : InteriorCutCircle N (S.geometry.disk i).read)
    (M : InteriorExchange B N) (r : M.Result)
    (hInv : InvUpTo 2 n r.tail) (hCore : M.site.disk = (S.geometry.disk i).read '' C.closedCut)
    (hBoundary : Disjoint (observedDiskBoundaries S.geometry) (closure M.window))
    (hSafe : S.geometry.observed ∩ closure M.window ⊆ M.site.disk ∪ exchangeSafe M.mode X)
    (hFront : S.geometry.observed ∩ frontier r.tail =
      S.geometry.observed ∩ (frontier X \ M.site.disk))
    (A : RebasedDiskPresentation S.geometry r.tail) :
    ∃ T : ExchangeState B n r.neat, T.complexity < S.complexity ∧
      ExchangeGeometry.MarkedReads T.geometry := by
  let E := S.geometry
  let f (j : Fin A.presentation.count) := (E.disk (A.index j)).read
  have hReg (j : Fin A.presentation.count) : DiskRegularAt r.neat (f j) :=
    interior_survivor_regular E M r hSafe hFront (A.index j)
  let D (j : Fin A.presentation.count) : ExchangeBoundaryMark r.neat (A.presentation.mark j).side (f j) := by
    rw [A.side_exact j]
    exact boundary_mark_off_exchange r.outside (E.boundary (A.index j))
      (hBoundary.mono_left (subset_iUnion (fun k => (E.disk k).read '' cutCircle) (A.index j)))
  let F : ExchangeGeometry B r.neat :=
    { presentation := A.presentation
      V := fun j => E.V (A.index j)
      openV := fun j => E.openV (A.index j)
      inV := fun j => E.inV (A.index j)
      input := fun j => rebuildDiskInput (E.disk (A.index j)) (hReg j)
      disk := fun j => rebuildDiskResult (E.disk (A.index j)) (hReg j)
      disjoint := fun _ _ h => E.disjoint (A.index.injective.ne h)
      boundary := D
      retained := marked_relations_of_retained_reads f A.comparison D
        (fun j => (E.disk (A.index j)).smooth.continuousOn) }
  have hCuts : F.Components ≃ IndexedContours (fun j => diskFrontierPreimage r.neat (E.disk j).read) :=
    Equiv.sigmaCongr A.index (fun _ => Equiv.refl _)
  have hDecrease := survivor_contours_finite_and_smaller S hB (L := r.neat) i C
    (hCore ▸ hFront)
  letI := hDecrease.1
  let T : ExchangeState B n r.neat :=
    { inv := hInv, geometry := F, finite_contours := Finite.of_equiv _ hCuts.symm }
  refine ⟨T,?_ ,A.comparison⟩
  change Nat.card F.Components < S.complexity
  rw [Nat.card_congr hCuts]
  exact hDecrease.2

end Poincare4D.H1.Handle.I3U
