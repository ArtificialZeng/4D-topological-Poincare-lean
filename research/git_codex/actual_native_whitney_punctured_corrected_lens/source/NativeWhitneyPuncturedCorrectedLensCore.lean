import NativeWhitneyPuncturedCorrectedLensLiteral
import NativeWhitneyAddedMixedCellFamilyCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyPuncturedCorrectedLens
open ActualNativeWhitneyAddedMixedCellFamily (nativeWhitneyAddedMixedCellFamilyTarget_holds)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalFiniteMixedPlumbing (mixedCell mixedCell_subset_neighborhood)
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)

theorem nativeWhitneyPuncturedCorrectedLensTarget_holds :
    nativeWhitneyPuncturedCorrectedLensTarget := by
  intro X ι _ _ _ _ S g R E i j D C hS hRank hG hSphereFin hGeom d x
  obtain ⟨s,h,V,P,hFin,hInj,hV,hVDisj,hKDisj,hCompactK,hProtected⟩ :=
    nativeWhitneyAddedMixedCellFamilyTarget_holds X ι S g R E i j D C hS hRank hG hSphereFin hGeom
  let r := fun q : addedSource C.m => (P q).plumbing.plumbing.radius
  let K := fun q : addedSource C.m => mixedCell (P q).plumbing
  let A := complexLens \ ⋃ q, ball (x q) (r q)
  have hPre (q : addedSource C.m) (z : ℂ) :
      z ∈ closedBall (x q) (r q) ↔ z ∈ complexLens ∧ d z ∈ K q := by
    change z ∈ closedBall (x q) (r q) ↔ z ∈ complexLens ∩ d ⁻¹' K q
    rw [(P q).disk_original_preimage]
  have hFeet : Pairwise (fun q q' => Disjoint (closedBall (x q) (r q)) (closedBall (x q') (r q'))) := by
    intro q q' hne
    exact disjoint_left.mpr fun z hz hz' =>
      disjoint_left.mp (hKDisj hne) ((hPre q z).mp hz).2 ((hPre q' z).mp hz').2
  have hLens : IsCompact complexLens := by
    rw [show complexLens = planeCoordinates.symm '' lens by
      ext z
      constructor
      · intro hz
        exact ⟨planeCoordinates z,hz,planeCoordinates.symm_apply_apply z⟩
      · rintro ⟨y,hy,rfl⟩
        change planeCoordinates (planeCoordinates.symm y) ∈ lens
        rwa [planeCoordinates.apply_symm_apply]]
    exact isCompact_lens.image planeCoordinates.symm.continuous
  have hA : IsCompact A := hLens.diff (isOpen_iUnion (fun _ => isOpen_ball))
  have hFrontier : frontier complexLens ⊆ A := by
    intro z hz
    refine ⟨hLens.isClosed.frontier_subset hz,?_⟩
    intro hHole
    obtain ⟨q,hq⟩ := mem_iUnion.mp hHole
    have hCell := ((hPre q z).mp (ball_subset_closedBall hq)).2
    exact disjoint_left.mp hProtected (mem_iUnion.mpr ⟨q,hCell⟩) (Or.inl ⟨z,hz,rfl⟩)
  have hRim (q : addedSource C.m) : A ∩ d ⁻¹' K q = sphere (x q) (r q) := by
    ext z
    constructor
    · rintro ⟨⟨hzL,hzNot⟩,hzK⟩
      have hzClosed := (hPre q z).mpr ⟨hzL,hzK⟩
      have hzNotBall : z ∉ ball (x q) (r q) := fun hz => hzNot (mem_iUnion.mpr ⟨q,hz⟩)
      exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hzClosed)
        (le_of_not_gt (fun h => hzNotBall (mem_ball.mpr h))))
    · intro hz
      have hzB := (hPre q z).mp (mem_closedBall.mpr (mem_sphere.mp hz).le)
      refine ⟨⟨hzB.1,?_⟩,hzB.2⟩
      intro hHole
      obtain ⟨q',hq'⟩ := mem_iUnion.mp hHole
      by_cases he : q = q'
      · subst q'
        exact (mem_ball.mp hq').ne (mem_sphere.mp hz)
      · exact disjoint_left.mp (hFeet he) (mem_closedBall.mpr (mem_sphere.mp hz).le)
          (ball_subset_closedBall hq')
  have hChart (q : addedSource C.m) (z : ℂ) (hz : z ∈ closedBall (x q) (r q)) :
      (P q).plumbing.plumbing.normalForm.chart (d z) = (z - x q,0) :=
    (P q).plumbing.left_entire_axis z ((hPre q z).mp hz).1
      (mixedCell_subset_neighborhood (P q).plumbing ((hPre q z).mp hz).2)
  refine ⟨s,h,V,P,hFin,hInj,hV,hVDisj,hKDisj,hCompactK,hProtected,hFeet,hA,hFrontier,?_⟩
  intro q
  refine ⟨hRim q,?_⟩
  intro z hz
  have hzClosed := mem_closedBall.mpr (mem_sphere.mp hz).le
  have hzB := (hPre q z).mp hzClosed
  have hzChart := hChart q z hzClosed
  refine ⟨⟨hzB.2,?_⟩,hzChart⟩
  intro hzS
  have hCommon : d z ∈ (d '' complexLens ∩ range S) ∩ K q := ⟨⟨⟨z,hzB.1,rfl⟩,hzS⟩,hzB.2⟩
  rw [(P q).common_image] at hCommon
  have hzEq : d z = d (x q) := mem_singleton_iff.mp hCommon
  have hCenterChart := hChart q (x q)
    (mem_closedBall_self (P q).plumbing.plumbing.radius_pos.le)
  rw [hzEq,hCenterChart] at hzChart
  have heq : x q - x q = z - x q := congrArg Prod.fst hzChart
  have hSourceEq : z = x q := by
    rw [sub_self] at heq
    exact sub_eq_zero.mp heq.symm
  have hRad := mem_sphere.mp hz
  rw [hSourceEq,dist_self] at hRad
  exact (P q).plumbing.plumbing.radius_pos.ne hRad

end Poincare4D.ActualNativeWhitneyPuncturedCorrectedLens
#print axioms Poincare4D.ActualNativeWhitneyPuncturedCorrectedLens.nativeWhitneyPuncturedCorrectedLensTarget_holds
