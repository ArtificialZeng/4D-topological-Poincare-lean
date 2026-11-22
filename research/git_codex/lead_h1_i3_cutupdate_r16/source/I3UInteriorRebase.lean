import I3UExactMarks
import I3UInteriorPi1
import I3UInteriorUpdate
import I3CBoundaryImages

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3DiskSource
open I3A (interiorStratum_disjoint_side)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem same_side_slices_of_interior_support {X Y O : Set (W U)}
    (h : Y \ O = X \ O) (hO : O ⊆ interiorStratum U) :
    SameSideSlices X Y := by
  intro s
  ext x
  constructor
  · rintro ⟨hx,hs⟩
    have hNo : x ∉ O := fun hz => disjoint_left.mp (interiorStratum_disjoint_side s) (hO hz) hs
    exact ⟨(h.symm ▸ (show x ∈ X \ O from ⟨hx,hNo⟩)).1,hs⟩
  · rintro ⟨hx,hs⟩
    have hNo : x ∉ O := fun hz => disjoint_left.mp (interiorStratum_disjoint_side s) (hO hz) hs
    exact ⟨(h ▸ (show x ∈ Y \ O from ⟨hx,hNo⟩)).1,hs⟩

theorem rebase_marked_reads_after_interior {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (hLink : ExchangeGeometry.MarkedReads E)
    (M : InteriorExchange B N) (r : M.Result)
    (hPhys : closure M.window ⊆ interiorStratum U)
    (hBoundary : Disjoint (observedDiskBoundaries E) (closure M.window)) :
    Nonempty (RebasedDiskPresentation E r.tail) := by
  classical
  have hSide := same_side_slices_of_interior_support r.outside (subset_closure.trans hPhys)
  let C (i : Fin E.presentation.count) := Classical.choice (hLink i)
  let A := lowerEdgePresentation E.presentation C
  have hm : M.mode = .attach ∨ M.mode = .subtract := by
    cases M with
    | mk mode site index placement window open_window disk_in band_in =>
      cases mode <;> simp
  rcases hm with hm | hm
  · have hXY : X ⊆ r.tail := by simpa only [hm,Nested] using r.nested
    let D := pushPresentation hXY hSide (interior_attach_tail_pi1_surj M r hm) A
    refine ⟨⟨D,Equiv.refl _,fun _ => rfl,fun i => ?_⟩⟩
    apply mark_comparison_of_exact_lower
    intro t
    change (C i).lower t = _
    exact (C i).read_lower t
  · have hYX : r.tail ⊆ X := by simpa only [hm,Nested] using r.nested
    have hPres (i : Fin E.presentation.count) (t : unitInterval) :
        ((A.mark i).path t).val ∈ r.tail := by
      let z := Complex.orthonormalBasisOneI.repr (lowerSemicircle t).val
      have hz : z ∈ cutCircle := by
        rw [mem_sphere_zero_iff_norm]
        change ‖Complex.orthonormalBasisOneI.repr (lowerSemicircle t).val‖ = 1
        rw [Complex.orthonormalBasisOneI.repr.norm_map]
        exact I3Collar.lower_diskRadius t
      let x := (E.disk i).read z
      have hObs : x ∈ observedDiskBoundaries E := mem_iUnion.mpr ⟨i,mem_image_of_mem _ hz⟩
      have hNo : x ∉ M.window := fun hw => disjoint_left.mp hBoundary hObs (subset_closure hw)
      have hOld : x ∈ X := by
        rw [N.eq]
        exact (E.boundary i).lower_strict t |>.le
      change (C i).lower t ∈ r.tail
      rw [(C i).read_lower t]
      exact (r.outside.symm ▸ (show x ∈ X \ M.window from ⟨hOld,hNo⟩)).1
    let D := pullPresentation hYX (fun s => (hSide s).symm)
      (fun a => ((interior_subtract_tail_pi1_iso M r hm).2.2 a).1) A
      (fun i => restrictMark (A.mark i) (hPres i))
      (fun i => (map_restrictMark hYX (A.mark i) (hPres i)).symm)
    refine ⟨⟨D,Equiv.refl _,fun _ => rfl,fun i => ?_⟩⟩
    apply mark_comparison_of_exact_lower
    intro t
    change (C i).lower t = _
    exact (C i).read_lower t

theorem interiorMarkedPresentationTransportLeaf_holds (R : OriginalRealization U) :
    InteriorMarkedPresentationTransportLeaf R := by
  intro m b n X N S hLink i C M r _ hPhys hBoundary _
  exact rebase_marked_reads_after_interior S.geometry hLink M r hPhys hBoundary

theorem linkedInteriorCutUpdateLeaf_holds (R : OriginalRealization U) :
    LinkedInteriorCutUpdateLeaf R :=
  linkedInteriorCutUpdate_of_markedPresentationTransport R
    (interiorMarkedPresentationTransportLeaf_holds R)

end Poincare4D.H1.Handle.I3U
