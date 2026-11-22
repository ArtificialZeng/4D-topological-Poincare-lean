import I5XPairedDisk
import I5XIsolatedContour
import I5XActualInputs

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem protected_avoids_frontier {X : Set (W U)} (N : NeatFrontier U X) (mode : Mode) :
    Disjoint (protectedSide mode X) (frontier X) := by
  apply disjoint_left.mpr
  intro w hw hF
  cases mode
  · exact hF.2 hw
  · exact hw ((neat_isClosed N).frontier_subset hF)

/-- With the exact paired planar input, this constructs the actual canonical
isolated-contour packet from the marked disk that has an inner level. -/
theorem isolatedContour_of_paired_subdisk (hSelect : I5C.InnermostSubdiskLeaf U)
    {B X : Set (W U)} {N : NeatFrontier U X} (D : DiskFamily B X N)
    (hc : ∃ i, (innerLevel N (D.disk i).core).Nonempty) : Nonempty (IsolatedContour D) := by
  obtain ⟨i, hi⟩ := hc
  let A := D.disk i
  let A₀ := A.toPaired
  have h₀ : (I5C.interiorMeet X A₀).Nonempty := by rwa [paired_interiorMeet_eq]
  obtain ⟨mode, e, V, he, hei, hed, hel, hV, hVb, heV, heb, hinner, htrans, houter⟩ :=
    hSelect X N B A₀ h₀
  let F := e '' closedBall 0 1
  have hball : F ⊆ ball (0 : Disk 2) 1 := hel
  have hF : F ⊆ closedBall (0 : Disk 2) 1 := hel.trans ball_subset_closedBall
  have hem (z : Disk 2) (hz : z ∈ closedBall 0 1) : e z ∈ closedBall 0 1 :=
    hF (mem_image_of_mem e hz)
  let C : InteriorTwoCore X N mode := {
    core := A.core ∘ e
    smooth := A.smooth.comp he
    injOn := A.injOn.comp hei hem
    immersion := by
      intro z hz
      have he' : mfderiv 𝓘(ℝ, Disk 2) 𝓘(ℝ, Disk 2) e z = fderiv ℝ e z := by
        apply (mfderiv_eq_fderiv (f := e) (x := z)).trans
        apply ContinuousLinearMap.ext
        intro v
        rfl
      rw [mfderiv_comp z (A.smooth.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)), he']
      exact (A.immersion (e z) (hem z hz)).comp (hed z hz)
    in_stratum := by
      rintro _ ⟨z, hz, rfl⟩
      exact (A.in_band_interior (mem_image_of_mem _ (hem z hz))).2
    attaching := by
      rintro _ ⟨z, hz, rfl⟩
      exact (heb (mem_image_of_mem _ hz)).2
    side := by
      rw [closedBall_sdiff_sphere]
      rintro _ ⟨z, hz, rfl⟩
      exact hinner ⟨e z, mem_image_of_mem e hz, rfl⟩
    transverse := htrans }
  have hcore : C.site.disk = A.core '' F := by
    change (A.core ∘ e) '' closedBall 0 1 = A.core '' (e '' closedBall 0 1)
    rw [image_image]
    rfl
  have hband : C.site.disk ⊆ B := by
    rw [hcore]
    exact (image_mono hF).trans (fun _ hw => (A.in_band_interior hw).1)
  have hcollar : A.core '' (V \ F) ⊆ protectedSide mode X := by
    cases mode <;> exact houter
  have hclears : A.core '' (ball 0 1 ∩ V) ⊆ C.site.disk ∪ protectedSide mode X := by
    rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
    by_cases hzF : z ∈ F
    · left
      rw [hcore]
      exact mem_image_of_mem _ hzF
    · exact Or.inr (hcollar (mem_image_of_mem _ ⟨hz, hzF⟩))
  have hsep : Disjoint C.site.disk
      (protectedDiskImages D i ∪ A.core '' (closedBall 0 1 \ V)) := by
    rw [hcore]
    apply disjoint_left.mpr
    rintro w ⟨z, hz, rfl⟩ hw
    rcases hw with (hw | hw) | hw
    · obtain ⟨q, hq, heq⟩ := hw
      have hqz := A.injOn (sphere_subset_closedBall hq) (hF hz) heq
      subst q
      exact (not_lt_of_ge (le_of_eq (mem_sphere_zero_iff_norm.mp hq).symm))
        (mem_ball_zero_iff.mp (hball hz))
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hw
      exact disjoint_left.mp (D.disjoint (Ne.symm j.property)) (mem_image_of_mem _ (hF hz)) hj
    · obtain ⟨q, ⟨hq, hqV⟩, heq⟩ := hw
      exact hqV ((A.injOn hq (hF hz) heq).symm ▸ heV hz)
  have hrem : (innerLevel N A.core ∩ V).Nonempty := by
    let z := I5C.circleBase.val
    have hz : z ∈ sphere (0 : Disk 2) 1 := I5C.circleBase.property
    have ht := heb (mem_image_of_mem _ hz)
    have hLevel : e z ∈ innerLevel N A.core := ⟨ht.1, N.frontier_subset ht.2⟩
    exact ⟨e z, hLevel, heV (mem_image_of_mem _ (sphere_subset_closedBall hz))⟩
  have hcl : IsClopen {z : innerLevel N A.core | z.val ∉ V} := by
    refine ⟨hV.isClosed_compl.preimage continuous_subtype_val, ?_⟩
    have hEq : {z : innerLevel N A.core | z.val ∉ V} = Subtype.val ⁻¹' Fᶜ := by
      ext z
      constructor
      · exact fun hz hF => hz (heV hF)
      · intro hn hV
        have hside := hcollar (mem_image_of_mem A.core ⟨hV, hn⟩)
        have hfr : A.core z.val ∈ frontier X := by rw [neat_frontier_eq N]; exact z.property.2
        exact disjoint_left.mp (protected_avoids_frontier N mode) hside hfr
    rw [hEq]
    exact ((isCompact_closedBall (0 : Disk 2) 1).image he.continuous).isClosed.isOpen_compl.preimage
      continuous_subtype_val
  exact ⟨⟨i, mode, C, hband, V, hV, hclears, hsep, hrem, hcl⟩⟩

theorem rankedTradeTarget_of_paired_subdisk (h : I5C.InnermostSubdiskLeaf U) :
    rankedTradeTarget U := by
  apply rankedTradeTarget_of_withInnerContours
  intro B X hB N D hc
  obtain ⟨S⟩ := isolatedContour_of_paired_subdisk h D hc
  obtain ⟨M, hM⟩ := rankedTrade_of_isolatedContour hB D S
  exact ⟨S.mode, M, hM⟩

theorem rankCostAtLeastTwo_of_paired_subdisk (h : I5C.InnermostSubdiskLeaf U) :
    rankedTradeCostAtLeastTwoTarget U := by
  intro B X hB N D hc
  exact rankedTradeTarget_of_paired_subdisk h B X hB N D (by omega)

end Poincare4D.H1.Handle.I5X
