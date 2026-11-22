import I3VHalfPatchLeaf
import I3UHalfCount
import I3UInteriorUpdate
import I3UInteriorRepack
import I3UInteriorIsolation
import I3UInteriorRebase
import I3URebuildDisk

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3V

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U I3DiskSource I3AttachingCircle

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Reduction of `LinkedHalfCutUpdateLeafR2` and `i3GeometryW` to `HalfPatchCircleLeaf` -/

private theorem cut_closedCut_cast {X : Set (W U)} {N : NeatFrontier U X} {f g : Disk 2 → W U}
    (h : f = g) (C : InteriorCutCircle N f) :
    g '' (h ▸ C : InteriorCutCircle N g).closedCut = f '' C.closedCut := by
  subst h; rfl

private theorem lower_marks_in_half_result {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCut E) (M : HalfExchange B N) (r : M.Result)
    (hOther : ∀ j, j ≠ C.i → Disjoint ((E.disk j).read '' cutDisk) (closure M.window))
    (hLower : Disjoint (range (lowerBoundaryRead E C.i)) (closure M.window))
    (comp : ∀ j, DiskMarkComparison E.presentation j (E.disk j).read) :
    ∀ j t, (((lowerEdgePresentation E.presentation comp).mark j).path t).val ∈ r.tail := by
  intro j t
  let x := lowerBoundaryRead E j t
  have hEq : (((lowerEdgePresentation E.presentation comp).mark j).path t).val = x :=
    (comp j).read_lower t
  rw [hEq]
  have hOld : x ∈ X := (Set.ext_iff.mp N.eq x).mpr ((E.boundary j).lower_strict t).le
  have hOut : x ∉ M.window := by
    intro hw
    by_cases hj : j = C.i
    · subst hj
      exact disjoint_left.mp hLower (mem_range_self t) (subset_closure hw)
    · exact disjoint_left.mp (hOther j hj)
        (mem_image_of_mem _ (DGP.diskMap Complex.orthonormalBasisOneI.repr (lowerSemicircle t).property))
        (subset_closure hw)
  exact (r.outside.symm ▸ (show x ∈ X \ M.window from ⟨hOld, hOut⟩)).1

/-- Complete reduction of the repaired leaf `LinkedHalfCutUpdateLeafR2` to the pure
geometric disk-patching sub-leaf `HalfPatchCircleLeaf`, assembling `half_subtract_pull_presentation`
(in `.subtract` mode) and `two_move_attach_push_presentation` (in `.attach` mode). -/
theorem linkedHalfCutUpdateLeafR2_of_halfPatchCircleLeaf (R : OriginalRealization U)
    (hPatch : HalfPatchCircleLeaf R) : LinkedHalfCutUpdateLeafR2 R := by
  classical
  intro m b n X N S hLink C
  have hB := I5X.isOpen_band R m b
  obtain ⟨M, hSide, hFlat, hOther, hLower⟩ := isolated_half_exchange C.toBoundaryCut hB
  refine ⟨M, hSide, hFlat, fun r hInv => ?_⟩
  let comp (j : Fin S.geometry.presentation.count) := Classical.choice (hLink j)
  let A₀ := lowerEdgePresentation S.geometry.presentation comp
  have hModeDisj : M.mode = .subtract ∨ M.mode = .attach := by
    cases M.mode <;> simp
  rcases hModeDisj with hm | hm
  · obtain ⟨P⟩ := (hPatch m b n X N S hLink C M hSide hFlat hOther hLower r hInv).1 hm
    have hMarksIn := lower_marks_in_half_result C.toBoundaryCut M r hOther hLower comp
    let A' : Presentation r.tail := half_subtract_pull_presentation M r hm A₀ hMarksIn
    have hSurv := unchanged_marked_reads_after_half C.toBoundaryCut M r hOther hLower
    let hReg (j : Fin S.geometry.presentation.count) (hj : j ≠ C.i) :
        DiskRegularAt r.neat (S.geometry.disk j).read := (hSurv.1 j hj).2
    let entry (j : Fin S.geometry.presentation.count) :
        Σ (V : Set (W U)) (Q : DGP.AdmittedDisk r.neat (H1.band R m b) V (Disk 2)),
          DGP.RelativeDiskResult Q :=
      if hj : j = C.i then ⟨P.V, P.input, P.disk⟩
      else ⟨S.geometry.V j, rebuildDiskInput (S.geometry.disk j) (hReg j hj),
        rebuildDiskResult (S.geometry.disk j) (hReg j hj)⟩
    have hReadAt (j : Fin S.geometry.presentation.count) :
        (entry j).2.2.read = if j = C.i then P.disk.read else (S.geometry.disk j).read := by
      dsimp only [entry]
      by_cases hj : j = C.i
      · rw [dite_eq_left_of_eq_true (eq_true hj), ite_eq_left_iff.mpr fun h => (h hj).elim]
      · rw [dite_eq_right_of_eq_false (eq_false hj), ite_eq_right_iff.mpr fun h => (hj h).elim]; rfl
    have hComp' (j : Fin S.geometry.presentation.count) : Nonempty (DiskMarkComparison A' j (entry j).2.2.read) := by
      apply mark_comparison_of_exact_lower
      intro t
      change (comp j).lower t = (entry j).2.2.read _
      rw [(comp j).read_lower t, hReadAt j]
      split_ifs with hj
      · subst hj; exact (P.lower_eq t).symm
      · rfl
    let D' (j : Fin S.geometry.presentation.count) : ExchangeBoundaryMark r.neat (A'.mark j).side (entry j).2.2.read := by
      rw [hReadAt j]
      by_cases hj : j = C.i
      · subst hj; rw [ite_eq_left_iff.mpr fun h => (h rfl).elim]; exact P.boundary
      · rw [ite_eq_right_iff.mpr fun h => (hj h).elim]
        exact boundary_mark_off_exchange r.outside (S.geometry.boundary j)
          ((hOther j hj).mono_left (image_mono sphere_subset_closedBall))
    let E' : ExchangeGeometry (H1.band R m b) r.neat :=
      { presentation := A'
        V := fun j => (entry j).1
        openV := fun j => by dsimp only [entry]; split_ifs; exact P.openV; exact S.geometry.openV j
        inV := fun j => by dsimp only [entry]; split_ifs; exact P.inV; exact S.geometry.inV j
        input := fun j => (entry j).2.1
        disk := fun j => (entry j).2.2
        disjoint := fun (j k : Fin S.geometry.presentation.count) hjk => by
          dsimp only
          rw [hReadAt j, hReadAt k]
          by_cases hj : j = C.i <;> by_cases hk : k = C.i
          · exact (hjk (hj.trans hk.symm)).elim
          · rw [ite_eq_left_iff.mpr fun h => (h hj).elim, ite_eq_right_iff.mpr fun h => (hk h).elim]
            exact P.disjoint_other k hk
          · rw [ite_eq_right_iff.mpr fun h => (hj h).elim, ite_eq_left_iff.mpr fun h => (h hk).elim]
            exact (P.disjoint_other j hj).symm
          · rw [ite_eq_right_iff.mpr fun h => (hj h).elim, ite_eq_right_iff.mpr fun h => (hk h).elim]
            exact S.geometry.disjoint hjk
        boundary := D'
        retained := marked_relations_of_retained_reads (A := A') (fun j => (entry j).2.2.read) hComp' D'
          (fun j => (entry j).2.2.smooth.continuousOn) }
    obtain ⟨e, he⟩ := P.contour_inj
    have hCount := half_patch_contours_finite_and_le S C.toBoundaryCut M r P.disk.read hOther e he
    have hCompEq : E'.Components = IndexedContours (fun j : Fin S.geometry.presentation.count =>
        diskFrontierPreimage r.neat (if j = C.i then P.disk.read else (S.geometry.disk j).read)) := by
      dsimp only [ExchangeGeometry.Components, IndexedContours, contourComponents]
      congr 1; funext j; change {C // _} = {C // _}; rw [hReadAt j]
    let T : ExchangeState (H1.band R m b) n r.neat :=
      { inv := hInv, geometry := E', finite_contours := hCompEq.symm ▸ hCount.1 }
    have hCost : T.complexity ≤ S.complexity := by
      change Nat.card E'.Components ≤ S.complexity; rw [hCompEq]; exact hCount.2
    have hReadCi : P.disk.read = (E'.disk C.i).read := by
      change P.disk.read = (entry C.i).2.2.read
      rw [hReadAt C.i, ite_eq_left_iff.mpr fun h => (h rfl).elim]
    let cut' : InteriorCutCircle r.neat (E'.disk C.i).read := hReadCi ▸ P.cut
    have hQ' : P.request.seed '' cutDisk = (E'.disk C.i).read '' cut'.closedCut :=
      P.request_eq.trans (cut_closedCut_cast hReadCi P.cut).symm
    obtain ⟨M', hMode', hSite', hSecond⟩ :=
      linkedInteriorCutUpdateLeaf_holds R m b n r.tail r.neat T hComp' C.i cut' .subtract P.request hQ'
    refine ⟨T.geometry, C.i, cut', M', hMode'.trans hm.symm, hSite'.trans hQ', fun r' hInv' => ?_⟩
    obtain ⟨S', hLt, hS'⟩ := hSecond r' hInv'
    exact ⟨S', hLt.trans_le hCost, hS'⟩
  · obtain ⟨A⟩ := half_attach_mode_has_arc C.toBoundaryCut M hSide hFlat hm
    obtain ⟨P⟩ := (hPatch m b n X N S hLink C M hSide hFlat hOther hLower r hInv).2 hm A
    obtain ⟨M', hMode', hSite', hPhys, hBoundary, hSafe, hFront⟩ :=
      isolated_signed_interior_exchange P.E' hB (P.idx C.i) P.cut .attach P.request P.request_eq
    have hCore' : M'.site.disk = (P.E'.disk (P.idx C.i)).read '' P.cut.closedCut :=
      hSite'.trans P.request_eq
    refine ⟨P.E', P.idx C.i, P.cut, M', hMode'.trans hm.symm, hCore', fun r' hInv' => ?_⟩
    have hXr : X ⊆ r.tail := by simpa only [hm, Nested] using r.nested
    have hrr' : r.tail ⊆ r'.tail := by simpa only [hMode', Nested] using r'.nested
    have hDr : M.site.disk ⊆ r.tail :=
      (by simpa only [hm, CoreDone] using r.core_done 0 : M.site.disk ⊆ interior r.tail).trans interior_subset
    have hQr' : P.request.seed '' cutDisk ⊆ r'.tail :=
      (by simpa only [hMode', CoreDone, hSite'] using r'.core_done 0 :
        P.request.seed '' cutDisk ⊆ interior r'.tail).trans interior_subset
    have hArc' := arcHomotopicIntoOld_mono P.arc_cancelled
      (union_subset (union_subset (hXr.trans hrr') (hDr.trans hrr')) hQr')
    let A'' : Presentation r'.tail :=
      two_move_attach_push_presentation M r hm A M' r' hMode' hPhys hArc' A₀
    let f (j : Fin S.geometry.presentation.count) := (P.E'.disk (P.idx j)).read
    have hReg (j : Fin S.geometry.presentation.count) : DiskRegularAt r'.neat (f j) :=
      interior_survivor_regular P.E' M' r' hSafe (hFront r') (P.idx j)
    let D'' (j : Fin S.geometry.presentation.count) : ExchangeBoundaryMark r'.neat (A''.mark j).side (f j) := by
      have hs : (A''.mark j).side = (P.E'.presentation.mark (P.idx j)).side := (P.side_eq j).symm
      rw [hs]
      exact boundary_mark_off_exchange r'.outside (P.E'.boundary (P.idx j))
        (hBoundary.mono_left (subset_iUnion (fun k => (P.E'.disk k).read '' cutCircle) (P.idx j)))
    have hComp'' (j : Fin S.geometry.presentation.count) : Nonempty (DiskMarkComparison A'' j (f j)) := by
      apply mark_comparison_of_exact_lower
      intro t
      change (comp j).lower t = f j _
      rw [(comp j).read_lower t]
      by_cases hj : j = C.i
      · subst hj; exact (P.lower_eq t).symm
      · exact congrFun (P.other_read j hj).symm _
    let F' : ExchangeGeometry (H1.band R m b) r'.neat :=
      { presentation := A''
        V := fun j => P.E'.V (P.idx j)
        openV := fun j => P.E'.openV (P.idx j)
        inV := fun j => P.E'.inV (P.idx j)
        input := fun j => rebuildDiskInput (P.E'.disk (P.idx j)) (hReg j)
        disk := fun j => rebuildDiskResult (P.E'.disk (P.idx j)) (hReg j)
        disjoint := fun _ _ h => P.E'.disjoint (P.idx.injective.ne h)
        boundary := D''
        retained := marked_relations_of_retained_reads (A := A'') f hComp'' D''
          (fun j => (P.E'.disk (P.idx j)).smooth.continuousOn) }
    obtain ⟨e, he⟩ := P.contour_inj
    have hMid := half_patch_contours_finite_and_le S C.toBoundaryCut M r (f C.i) hOther e he
    have hFamEq : (fun j : Fin S.geometry.presentation.count => diskFrontierPreimage r.neat (f j)) =
        fun j => diskFrontierPreimage r.neat (if j = C.i then f C.i else (S.geometry.disk j).read) := by
      funext j
      by_cases hj : j = C.i
      · subst hj; rw [ite_eq_left_iff.mpr fun h => (h rfl).elim]
      · rw [ite_eq_right_iff.mpr fun h => (hj h).elim]; dsimp only [f]; rw [P.other_read j hj]
    have hMidFin : Finite (IndexedContours (fun j : Fin S.geometry.presentation.count =>
        diskFrontierPreimage r.neat (f j))) := hFamEq.symm ▸ hMid.1
    have hMidCard : Nat.card (IndexedContours (fun j : Fin S.geometry.presentation.count =>
        diskFrontierPreimage r.neat (f j))) ≤ S.complexity := by
      rw [hFamEq]; exact hMid.2
    obtain ⟨hDropI, hDropO⟩ :=
      preimages_after_isolated_interior P.E' hB (P.idx C.i) P.cut (hCore' ▸ hFront r')
    obtain ⟨p₀, hp₀⟩ := P.cut.connected_level.nonempty
    have hDrop := contour_count_strictly_drops (i := C.i)
      (cut_contour_subset_level P.cut hp₀) hMidFin
      (hDropI.trans (by rw [cut_contour_is_component P.cut hp₀]))
      (fun j hj => hDropO (P.idx j) (P.idx.injective.ne hj))
    exact ⟨{ inv := hInv', geometry := F', finite_contours := hDrop.1 },
      hDrop.2.trans_le hMidCard, hComp''⟩

/-- Full reduction of the frozen goal `i3GeometryW` to the pure geometric disk-patching
sub-leaf `HalfPatchCircleLeaf`. -/
theorem i3GeometryW_of_halfPatchCircleLeaf (R : OriginalRealization U)
    (hPatch : HalfPatchCircleLeaf R) : i3GeometryW R :=
  i3GeometryW_of_linked_half_cut_updateR2 R
    (linkedHalfCutUpdateLeafR2_of_halfPatchCircleLeaf R hPatch)

end Poincare4D.H1.Handle.I3V
