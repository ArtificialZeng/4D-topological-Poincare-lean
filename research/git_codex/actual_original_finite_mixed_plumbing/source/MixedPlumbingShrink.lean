import FiniteMixedPlumbingTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalFiniteMixedPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualDoublePointPlumbing

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {f g : ℂ → X} {S K : Set ℂ} {x y : ℂ} {q : X}

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- The already constructed positive closed source disks give actual interior
points; no compactness or regularity of the source sets is added. -/
theorem isolated_source_interiors (P : IsolatedMixedPlumbing f g S K x y q) :
    x∈interior S ∧ y∈interior K := by
  constructor
  · apply mem_interior_iff_mem_nhds.mpr
    refine Metric.mem_nhds_iff.mpr ⟨P.plumbing.radius,P.plumbing.radius_pos,?_⟩
    intro z hz
    have hu : z-x∈closedBall (0:ℂ) P.plumbing.radius := by
      simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using
        (le_of_lt (mem_ball.mp hz))
    have heq : x+(z-x)=z := by abel
    simpa only [heq] using P.left_actual_source (z-x) hu
  · apply mem_interior_iff_mem_nhds.mpr
    refine Metric.mem_nhds_iff.mpr ⟨P.plumbing.radius,P.plumbing.radius_pos,?_⟩
    intro z hz
    have hu : z-y∈closedBall (0:ℂ) P.plumbing.radius := by
      simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using
        (le_of_lt (mem_ball.mp hz))
    have heq : y+(z-y)=z := by abel
    simpa only [heq] using P.right_actual_source (z-y) hu

/-- Shrink the genuine existing plumbing at the SAME normal form. Both closed
physical cells enter the caller's open set and are actual old subcells. -/
theorem mixedPlumbingShrinkTarget_holds : mixedPlumbingShrinkTarget := by
  intro X _ _ _ _ f g hf hg S K x y q P U hU hqU
  obtain ⟨hx,hy⟩ := isolated_source_interiors P
  let N := P.neighborhood∩U
  have hN : IsOpen N := P.neighborhood_open.inter hU
  have hqN : q∈N := ⟨P.center_mem,hqU⟩
  obtain ⟨R,hR,hRc,hRT,hRL,hRR,hRS,hRK⟩ :=
    controlled_mixed_plumbing_radius P.plumbing.normalForm S K hx hy N hN hqN
  let r := min R (P.plumbing.radius/2)
  have hr : 0<r := lt_min hR (half_pos P.plumbing.radius_pos)
  have hrR : r≤R := min_le_left _ _
  have hrOld : r<P.plumbing.radius :=
    (min_le_right _ _).trans_lt (half_lt_self P.plumbing.radius_pos)
  have hpolyR : closedPolydisk r⊆closedPolydisk R := fun _ hz =>
    ⟨closedBall_subset_closedBall hrR hz.1,closedBall_subset_closedBall hrR hz.2⟩
  have hpolyOld : closedPolydisk r⊆closedPolydisk P.plumbing.radius := fun _ hz =>
    ⟨closedBall_subset_closedBall hrOld.le hz.1,closedBall_subset_closedBall hrOld.le hz.2⟩
  obtain ⟨Q,hQC,hQr⟩ := plumbing_at_radius hf hg P.plumbing.normalForm r hr
    (hrR.trans_lt hRc) (hpolyR.trans hRT)
  let P' : IsolatedMixedPlumbing f g S K x y q := {
    plumbing := Q
    neighborhood := N
    neighborhood_open := hN
    center_mem := hqN
    neighborhood_chart := by
      rw [hQC]
      exact fun _ hz => P.neighborhood_chart hz.1
    left_closed_in := by
      rw [hQC,hQr]
      exact fun _ hz => hRL (hpolyR hz)
    right_closed_in := by
      rw [hQC,hQr]
      exact fun _ hz => hRR (hpolyR hz)
    left_actual_source := by
      simpa only [hQr] using (fun u hu => hRS u (closedBall_subset_closedBall hrR hu))
    right_actual_source := by
      simpa only [hQr] using (fun u hu => hRK u (closedBall_subset_closedBall hrR hu))
    left_source_isolation := by
      simpa only [hQC] using (fun z hz hzN => P.left_source_isolation z hz hzN.1)
    right_source_isolation := by
      simpa only [hQC] using (fun z hz hzN => P.right_source_isolation z hz hzN.1)
    left_entire_axis := by
      simpa only [hQC] using (fun z hz hzN => P.left_entire_axis z hz hzN.1)
    right_entire_axis := by
      simpa only [hQC] using (fun z hz hzN => P.right_entire_axis z hz hzN.1) }
  refine ⟨P',hQC,?_,Subset.rfl,?_⟩
  · simpa only [P',hQr] using hrOld
  · change (H0 Q.normalForm '' closedPolydisk Q.radius) ∪
      (H1 Q.normalForm '' closedPolydisk Q.radius) ⊆ _
    rw [hQC,hQr]
    exact union_subset_union (image_mono hpolyOld) (image_mono hpolyOld)

end Poincare4D.ActualOriginalFiniteMixedPlumbing
#print axioms Poincare4D.ActualOriginalFiniteMixedPlumbing.mixedPlumbingShrinkTarget_holds
