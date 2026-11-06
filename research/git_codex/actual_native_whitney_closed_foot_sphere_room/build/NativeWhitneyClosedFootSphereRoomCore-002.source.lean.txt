import NativeWhitneyClosedFootSphereRoomLiteral
import MixedCellGeometry

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology
open scoped ContDiff Manifold

namespace Poincare4D.ActualNativeWhitneyClosedFootSphereRoom
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyAddedSphereSourceRoom (addedSphereBranch)
open ActualNativeWhitneyAddedClosedMixedCell (correctedMixedDisk)
open ActualOriginalFiniteMixedPlumbing (mixedCell mixedCell_subset_neighborhood)

theorem nativeWhitneyClosedFootSphereRoomTarget_holds : nativeWhitneyClosedFootSphereRoomTarget := by
  intro X ι _ _ _ _ S g R E i j D C a s V _ha d x hs P foot cap roomRead
  have hd : Continuous d := C.twist.smooth.continuous
  let U := d ⁻¹' P.plumbing.neighborhood
  have hU : IsOpen U := P.plumbing.neighborhood_open.preimage hd
  have hFootCell (z : ℂ) (hz : z ∈ foot) : d z ∈ mixedCell P.plumbing := by
    have h : z ∈ complexLens ∩ correctedMixedDisk C ⁻¹' mixedCell P.plumbing := by
      rw [P.disk_original_preimage]
      exact hz
    exact h.2
  have hFoot : foot ⊆ U := fun z hz =>
    mixedCell_subset_neighborhood P.plumbing (hFootCell z hz)
  have hUnique (z : ℂ) (hz : z ∈ U ∩ complexLens) (hzS : d z ∈ range S) : z = x := by
    obtain ⟨q,hq⟩ := hzS
    have hSRoom : S q ∈ P.sphere_room.room :=
      hq.symm ▸ P.neighborhood_in_sphere_room hz.1
    obtain ⟨w,hw,hParam⟩ := P.sphere_room.room_source_exhaustive q hSRoom
    have hBranch : addedSphereBranch S s w = d z :=
      (congrArg S hParam).trans hq
    have hBranchRoom : addedSphereBranch S s w ∈ P.plumbing.neighborhood :=
      hBranch.symm ▸ hz.1
    have hLeft := P.plumbing.left_entire_axis z hz.2 hz.1
    have hRight := P.plumbing.right_entire_axis w (ball_subset_closedBall hw) hBranchRoom
    have hPair : (z-x,(0 : ℂ)) = ((0 : ℂ),w-0) :=
      hLeft.symm.trans
        ((congrArg (fun b : X => P.plumbing.plumbing.normalForm.chart b) hBranch.symm).trans hRight)
    exact sub_eq_zero.mp (congrArg Prod.fst hPair)
  refine ⟨⟨U,hU,hFoot,Subset.rfl,hUnique⟩,?_⟩
  intro hg hDisjoint
  have hCapClosed : IsClosed cap :=
    ((isCompact_closedBall (0 : ℂ) R).image hg.continuous).isClosed
  let W := U ∩ d ⁻¹' capᶜ
  have hW : IsOpen W := hU.inter (hCapClosed.isOpen_compl.preimage hd)
  have hFootW : foot ⊆ W := fun z hz =>
    ⟨hFoot hz,Set.disjoint_left.mp hDisjoint (hFootCell z hz)⟩
  exact ⟨W,⟨hW,hFootW,inter_subset_left,fun z hz => hUnique z ⟨hz.1.1,hz.2⟩⟩,
    fun _ hz => hz.2⟩

end Poincare4D.ActualNativeWhitneyClosedFootSphereRoom

#print axioms Poincare4D.ActualNativeWhitneyClosedFootSphereRoom.nativeWhitneyClosedFootSphereRoomTarget_holds
