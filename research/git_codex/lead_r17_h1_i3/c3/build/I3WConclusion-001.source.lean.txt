import I3WPostMove2Patch
import I3WReductionR3
import I3VHalfSubtractRebase
import I3VTwoMoveAttachRebase
import I3UHalfCount

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PlanarJordan Schoenflies
open NativeComparisonTransport I3C I3U I3V I3DiskSource I3AttachingCircle I5X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Assembly of `LinkedHalfCutUpdateLeafR3` and unconditional closure of `i3GeometryW` -/

private theorem lower_marks_in_half_result' {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCut E) (M : HalfExchange B N) (r : M.Result)
    (hOther : ∀ j, j ≠ C.i → Disjoint ((E.disk j).read '' cutDisk) (closure M.window))
    (hLower : Disjoint (range (lowerBoundaryRead E C.i)) (closure M.window))
    (comp : ∀ j, DiskMarkComparison E.presentation j (E.disk j).read) :
    ∀ j t, (((lowerEdgePresentation E.presentation comp).mark j).path t).val ∈ r.tail := by
  intro j t
  let x := lowerBoundaryRead E j t
  rw [show (((lowerEdgePresentation E.presentation comp).mark j).path t).val = x from (comp j).read_lower t]
  have hOld : x ∈ X := (Set.ext_iff.mp N.eq x).mpr ((E.boundary j).lower_strict t).le
  have hOut : x ∉ M.window := fun hw => by
    by_cases hj : j = C.i
    · subst hj; exact disjoint_left.mp hLower (mem_range_self t) (subset_closure hw)
    · exact disjoint_left.mp (hOther j hj)
        (mem_image_of_mem _ (DGP.diskMap Complex.orthonormalBasisOneI.repr (lowerSemicircle t).property))
        (subset_closure hw)
  exact (r.outside.symm ▸ (show x ∈ X \ M.window from ⟨hOld, hOut⟩)).1

private theorem lower_marks_in_move2_subtract {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCut E) (M : HalfExchange B N) (r : M.Result)
    (M' : InteriorExchange B r.neat) (r' : M'.Result)
    (hOther : ∀ j, j ≠ C.i → Disjoint ((E.disk j).read '' cutDisk) (closure M.window))
    (hLower : Disjoint (range (lowerBoundaryRead E C.i)) (closure M.window))
    (hOther' : ∀ j, j ≠ C.i → Disjoint ((E.disk j).read '' cutDisk) (closure M'.window))
    (hLower' : Disjoint (range (lowerBoundaryRead E C.i)) (closure M'.window))
    (comp : ∀ j, DiskMarkComparison E.presentation j (E.disk j).read)
    (hm : M.mode = .subtract) :
    let A' := half_subtract_pull_presentation M r hm (lowerEdgePresentation E.presentation comp)
      (lower_marks_in_half_result' C M r hOther hLower comp)
    ∀ j t, ((A'.mark j).path t).val ∈ r'.tail := by
  intro A' j t
  let x := lowerBoundaryRead E j t
  have hInR : x ∈ r.tail :=
    (show (((lowerEdgePresentation E.presentation comp).mark j).path t).val = x from (comp j).read_lower t) ▸
      lower_marks_in_half_result' C M r hOther hLower comp j t
  have hOut' : x ∉ M'.window := fun hw => by
    by_cases hj : j = C.i
    · subst hj; exact disjoint_left.mp hLower' (mem_range_self t) (subset_closure hw)
    · exact disjoint_left.mp (hOther' j hj)
        (mem_image_of_mem _ (DGP.diskMap Complex.orthonormalBasisOneI.repr (lowerSemicircle t).property))
        (subset_closure hw)
  have hEq : ((A'.mark j).path t).val = x := (comp j).read_lower t
  rw [hEq]
  exact (r'.outside.symm ▸ (show x ∈ r.tail \ M'.window from ⟨hInR, hOut'⟩)).1

/-- Complete proof of the repaired leaf `LinkedHalfCutUpdateLeafR3` on every `OriginalRealization U`. -/
theorem linkedHalfCutUpdateLeafR3_holds (R : OriginalRealization U) :
    LinkedHalfCutUpdateLeafR3 R := by
  classical
  intro m b n X N S hLink hFX C
  have hB := I5X.isOpen_band R m b
  obtain ⟨M, W_car, hSide, hFlat, hClB, hOther, hLower, hRest, hWOpen, hCarrW, hOpp, hFar⟩ :=
    isolated_half_exchange_R3_sharp S C hB
  refine ⟨M, hSide, hFlat, hClB, fun r hInv => ?_⟩
  obtain ⟨F, hFC, hFB, hFD, hUp, hLo⟩ := boundaryCutR2_schoenflies C
  obtain ⟨c, R_rad, hRpos, hDSubBall, hCarrOut, hSphereVopp, hSurvFr, H_shift, hSh0, hSh1, hShMem⟩ :=
    half_result_shifted_patch C M W_car hFlat hRest hOpp hFar hWOpen hCarrW r F hFC hFB hFD hUp hLo
  obtain ⟨M', hm', hClB', hOther', hSelf', hAfter⟩ :=
    isolated_move2_exchange S hB hFX C M hFlat hClB hOther r F hFC hFD hUp hLo hSurvFr H_shift hSh0 hSh1 hShMem
  refine ⟨M', hm', hClB'.trans inter_subset_left, fun r' hInv' => ?_⟩
  obtain ⟨hArcFun, p₁, H_p, hHp0, hHp1, hHpMem⟩ := hAfter r'
  obtain ⟨V_new, Q_new, G_new, ⟨hBdryNew⟩, hVnewOpen, hVnewSub, hEqCirc, hDisjNew, hPreNew⟩ :=
    post_move2_patched_disk S hB C M W_car hFlat hLower hRest hOpp hFar r F hRpos hDSubBall hSphereVopp hSurvFr
      M' hm' hSelf' r' H_p hHp0 hHp1 hHpMem
  -- Build presentation `A_final : Presentation r'.tail`.
  let comp (j : Fin S.geometry.presentation.count) := Classical.choice (hLink j)
  let A₀ := lowerEdgePresentation S.geometry.presentation comp
  have hLower' : Disjoint (range (lowerBoundaryRead S.geometry C.i)) (closure M'.window) := by
    refine hSelf'.mono_left ?_
    rintro _ ⟨t, rfl⟩
    let z := Complex.orthonormalBasisOneI.repr (lowerSemicircle t).val
    have hzS : z ∈ cutCircle := by
      rw [mem_sphere_zero_iff_norm, Complex.orthonormalBasisOneI.repr.norm_map]; exact I3Collar.lower_diskRadius t
    exact ⟨z, ⟨sphere_subset_closedBall hzS, fun hzU =>
      (mem_ball_zero_iff.mp (hDSubBall (image_mono ball_subset_closedBall hzU))).ne (mem_sphere_zero_iff_norm.mp hzS)⟩, rfl⟩
  have hModeDisj : M.mode = .subtract ∨ M.mode = .attach := by cases M.mode <;> simp
  have hPresEx : ∃ (A_fin : Presentation r'.tail) (hCountEq : A_fin.count = S.geometry.presentation.count),
      (∀ j : Fin S.geometry.presentation.count,
        (A_fin.mark (Fin.cast hCountEq.symm j)).side = (S.geometry.presentation.mark j).side) ∧
      (∀ j : Fin S.geometry.presentation.count, ∀ t : unitInterval,
        ((A_fin.mark (Fin.cast hCountEq.symm j)).path t).val = lowerBoundaryRead S.geometry j t) := by
    rcases hModeDisj with hm | hm
    · let A1 := half_subtract_pull_presentation M r hm A₀
        (lower_marks_in_half_result' C.toBoundaryCut M r hOther hLower comp)
      have hm'' : M'.mode = .subtract := hm'.trans hm
      have hYr : r'.tail ⊆ r.tail := by simpa only [hm'', Nested] using r'.nested
      have hSide2 := same_side_slices_of_interior_support r'.outside (subset_closure.trans (hClB'.trans inter_subset_right))
      have hMarks2 := lower_marks_in_move2_subtract C.toBoundaryCut M r M' r' hOther hLower hOther' hLower' comp hm
      let A2 := pullPresentation hYr (fun s => (hSide2 s).symm)
        (fun a => ((interior_subtract_tail_pi1_iso M' r' hm'').2.2 a).1) A1
        (fun j => restrictMark (A1.mark j) (hMarks2 j))
        (fun j => (map_restrictMark hYr (A1.mark j) (hMarks2 j)).symm)
      exact ⟨A2, rfl, fun _ => rfl, fun j t => (comp j).read_lower t⟩
    · obtain ⟨A⟩ := half_attach_mode_has_arc C.toBoundaryCut M hSide hFlat hm
      have hm'' : M'.mode = .attach := hm'.trans hm
      let A2 := two_move_attach_push_presentation M r hm A M' r' hm'' (hClB'.trans inter_subset_right)
        (hArcFun hm A) A₀
      exact ⟨A2, rfl, fun _ => rfl, fun j t => (comp j).read_lower t⟩
  obtain ⟨A_fin, hCountEq, hSideEq, hPathEq⟩ := hPresEx
  -- Now rebuild `ExchangeGeometry` on `r'.neat`!
  have hSurvOther (j : Fin S.geometry.presentation.count) (hj : j ≠ C.i) :
      diskFrontierPreimage r'.neat (S.geometry.disk j).read = diskFrontierPreimage N (S.geometry.disk j).read ∧
      DiskRegularAt r'.neat (S.geometry.disk j).read := by
    have h1 := disk_survives_off_exchange (L := r.neat) r.outside (S.geometry.disk j) (hOther j hj)
    have h2 := disk_survives_off_exchange (L := r'.neat) r'.outside (rebuildDiskResult (S.geometry.disk j) h1.2) (hOther' j hj)
    exact ⟨h2.1.trans h1.1, h2.2⟩
  let idx (k : Fin A_fin.count) : Fin S.geometry.presentation.count := ⟨k.val, hCountEq ▸ k.isLt⟩
  let entry (k : Fin A_fin.count) :
      Σ (V : Set (W U)) (Q : DGP.AdmittedDisk r'.neat (H1.band R m b) V (Disk 2)),
        DGP.RelativeDiskResult Q :=
    if hk : idx k = C.i then ⟨V_new, Q_new, G_new⟩
    else ⟨S.geometry.V (idx k), rebuildDiskInput (S.geometry.disk (idx k)) (hSurvOther (idx k) hk).2,
      rebuildDiskResult (S.geometry.disk (idx k)) (hSurvOther (idx k) hk).2⟩
  have hReadAt (k : Fin A_fin.count) :
      (entry k).2.2.read = if idx k = C.i then G_new.read else (S.geometry.disk (idx k)).read := by
    dsimp only [entry]; by_cases h : idx k = C.i
    · rw [dif_pos h, if_pos h]
    · rw [dif_neg h, if_neg h]; rfl
  have hCompFin (k : Fin A_fin.count) : Nonempty (DiskMarkComparison A_fin k (entry k).2.2.read) := by
    apply mark_comparison_of_exact_lower
    intro t
    have hkCast : Fin.cast hCountEq.symm (idx k) = k := Fin.ext rfl
    have hPath : ((A_fin.mark k).path t).val = lowerBoundaryRead S.geometry (idx k) t :=
      hkCast ▸ hPathEq (idx k) t
    change ((A_fin.mark k).path t).val = (entry k).2.2.read (Complex.orthonormalBasisOneI.repr (lowerSemicircle t).val)
    rw [hPath, hReadAt k]
    split_ifs with hci
    · rw [hci]
      have hzS : Complex.orthonormalBasisOneI.repr (lowerSemicircle t).val ∈ cutCircle := by
        rw [mem_sphere_zero_iff_norm, Complex.orthonormalBasisOneI.repr.norm_map]; exact I3Collar.lower_diskRadius t
      exact (hEqCirc hzS).symm
    · rfl
  let D_fin (k : Fin A_fin.count) : ExchangeBoundaryMark r'.neat (A_fin.mark k).side (entry k).2.2.read := by
    have hkCast : Fin.cast hCountEq.symm (idx k) = k := Fin.ext rfl
    have hS : (A_fin.mark k).side = (S.geometry.presentation.mark (idx k)).side :=
      hkCast ▸ hSideEq (idx k)
    rw [hS, hReadAt k]
    split_ifs with hci
    · rw [hci]; exact hBdryNew
    · let hB1 : ExchangeBoundaryMark r.neat (S.geometry.presentation.mark (idx k)).side (S.geometry.disk (idx k)).read :=
        boundary_mark_off_exchange r.outside (S.geometry.boundary (idx k))
          ((hOther (idx k) hci).mono_left (image_mono sphere_subset_closedBall))
      exact boundary_mark_off_exchange r'.outside hB1
        ((hOther' (idx k) hci).mono_left (image_mono sphere_subset_closedBall))
  let E_fin : ExchangeGeometry (H1.band R m b) r'.neat :=
    { presentation := A_fin
      V := fun k => (entry k).1
      openV := fun k => by dsimp only [entry]; split_ifs; exact hVnewOpen; exact S.geometry.openV (idx k)
      inV := fun k => by dsimp only [entry]; split_ifs; exact hVnewSub; exact S.geometry.inV (idx k)
      input := fun k => (entry k).2.1
      disk := fun k => (entry k).2.2
      disjoint := fun k₁ k₂ hk12 => by
        dsimp only; rw [hReadAt k₁, hReadAt k₂]
        have hIdxNe : idx k₁ ≠ idx k₂ := fun h =>
          hk12 (Fin.ext (congrArg (fun x : Fin S.geometry.presentation.count => x.val) h))
        by_cases h1 : idx k₁ = C.i <;> by_cases h2 : idx k₂ = C.i
        · exact (hIdxNe (h1.trans h2.symm)).elim
        · rw [if_pos h1, if_neg h2]; exact hDisjNew (idx k₂) h2
        · rw [if_neg h1, if_pos h2]; exact (hDisjNew (idx k₁) h1).symm
        · rw [if_neg h1, if_neg h2]; exact S.geometry.disjoint hIdxNe
      boundary := D_fin
      retained := marked_relations_of_retained_reads (A := A_fin) (fun k => (entry k).2.2.read) hCompFin D_fin
        (fun k => (entry k).2.2.smooth.continuousOn) }
  have hDrop := contour_count_strictly_drops
    (new := fun j => diskFrontierPreimage r'.neat (if j = C.i then G_new.read else (S.geometry.disk j).read))
    (i := C.i) (p := C.curved 0) (C.curved_level 0)
    S.finite_contours
    (by rw [if_pos rfl, hPreNew, boundaryCutR2_curved_is_component C])
    (fun j hj => by rw [if_neg hj]; exact (hSurvOther j hj).1)
  let eIdx : Fin A_fin.count ≃ Fin S.geometry.presentation.count :=
    { toFun := idx, invFun := fun j => ⟨j.val, hCountEq.symm ▸ j.isLt⟩,
      left_inv := fun _ => Fin.ext rfl, right_inv := fun _ => Fin.ext rfl }
  have hCompEquiv : E_fin.Components ≃
      IndexedContours (fun j => diskFrontierPreimage r'.neat (if j = C.i then G_new.read else (S.geometry.disk j).read)) :=
    Equiv.sigmaCongr eIdx fun k => Equiv.subtypeEquiv (Equiv.refl _) fun _ => by rw [hReadAt k]; rfl
  let _ := hDrop.1
  let S' : ExchangeState (H1.band R m b) n r'.neat :=
    { inv := hInv', geometry := E_fin, finite_contours := Finite.of_equiv _ hCompEquiv.symm }
  refine ⟨S', ?_, hCompFin⟩
  change Nat.card E_fin.Components < S.complexity
  rw [Nat.card_congr hCompEquiv]
  exact hDrop.2

/-- Unconditional closure of the frozen I3 target `i3GeometryW` on every `OriginalRealization U`. -/
theorem i3GeometryW_holds (R : OriginalRealization U) : i3GeometryW R :=
  i3GeometryW_of_linked_half_cut_updateR3 R (linkedHalfCutUpdateLeafR3_holds R)

end Poincare4D.H1.Handle.I3W
