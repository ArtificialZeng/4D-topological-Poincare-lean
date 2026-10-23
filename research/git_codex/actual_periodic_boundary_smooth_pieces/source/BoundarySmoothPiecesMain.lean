import BoundarySmoothPiecesMaps

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPeriodicBoundarySmoothPieces
open Set Topology
open scoped ContDiff
open GlobalSelfPlumbing

/-- All three real parameters and every closed stratum, including its seams. -/
theorem periodicBoundarySmoothPiecesTarget_holds : periodicBoundarySmoothPiecesTarget := by
  intro negative
  refine ⟨⟨cell negative, extension negative, ?_, cells_cover negative⟩,
    outsidePhysical_contDiff negative⟩
  intro k
  exact ⟨cell_closed negative k, cell_convex negative k,
    extension_contDiff negative k, extension_agrees negative k⟩

/-- The representative of the ORIGINAL boundary point in its original local plumbing patch. -/
def localRepresentative (negative : Bool) (p : Coordinates)
    (hp : (BoundaryPeriodicLocal.localCoordinates negative p).1 ∈
      Icc (-BoundaryPeriodicLocal.gap) BoundaryPeriodicLocal.gap) : LocalPatch negative :=
  (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
    (BoundaryPeriodicLocal.physicalPoint (BoundaryPeriodicLocal.localCoordinates negative p) hp)).val

theorem localRepresentative_original (negative : Bool) (p : Coordinates)
    (hp : (BoundaryPeriodicLocal.localCoordinates negative p).1 ∈
      Icc (-BoundaryPeriodicLocal.gap) BoundaryPeriodicLocal.gap) :
    localInclusion negative (localRepresentative negative p hp) =
      (BoundaryPeriodicLocal.closedBoundaryPoint negative p hp).val := rfl

theorem localRepresentative_realization (negative : Bool) (p : Coordinates)
    (hp : (BoundaryPeriodicLocal.localCoordinates negative p).1 ∈
      Icc (-BoundaryPeriodicLocal.gap) BoundaryPeriodicLocal.gap) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (localRepresentative negative p hp) = localPhysical negative p := by
  exact congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)

/-- A smooth branch realizes the SAME original boundary point on the WHOLE closed piece. -/
theorem extension_realizes_original (negative : Bool) (k : Piece) (p : Coordinates)
    (hc : p ∈ cell negative k)
    (hp : (BoundaryPeriodicLocal.localCoordinates negative p).1 ∈
      Icc (-BoundaryPeriodicLocal.gap) BoundaryPeriodicLocal.gap) :
    extension negative k p =
      KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
        (localRepresentative negative p hp) :=
  (extension_agrees negative k hc).trans (localRepresentative_realization negative p hp).symm

/-- The actual outside branch, with no change to either transverse coordinate. -/
theorem outsidePoint_realization (negative : Bool) (t : unitInterval)
    (q : BoundaryPeriodicFamily.Transverse) :
    (((BoundaryPeriodicFamily.outsidePoint negative t q).1 : Plane),
      ((BoundaryPeriodicFamily.outsidePoint negative t q).2 : Plane)) =
        outsidePhysical negative (t,q.1,q.2) := rfl

/-- The local arc actually used by the periodic family is covered with all normal parameters. -/
theorem originalArc_has_smooth_piece (negative : Bool) (t : unitInterval)
    (q : BoundaryPeriodicLocal.Transverse) :
    ∃ k : Piece,
      (BoundaryPeriodicLocal.longitudinal negative t,(q.1:ℝ),q.2) ∈ cell negative k ∧
      ContDiff ℝ ∞ (extension negative k) ∧
      extension negative k (BoundaryPeriodicLocal.longitudinal negative t,(q.1:ℝ),q.2) =
        localPhysical negative (BoundaryPeriodicLocal.longitudinal negative t,(q.1:ℝ),q.2) := by
  have hc : (BoundaryPeriodicLocal.longitudinal negative t,(q.1:ℝ),q.2) ∈
      ⋃ k, cell negative k := by rw [cells_cover]; trivial
  obtain ⟨k,hk⟩ := mem_iUnion.mp hc
  exact ⟨k,hk,extension_contDiff negative k,extension_agrees negative k hk⟩

end Poincare4D.ActualPeriodicBoundarySmoothPieces
