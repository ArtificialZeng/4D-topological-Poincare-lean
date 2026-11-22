import I5CNeatTransverse

/-!
# §10 H1 Improvement 5 (`I5C`) — Clean peeling step for an innermost sub-disk

Given an innermost sub-disk `(mode, e, V)` of a `TransverseInteriorDisk X N B`, this module:
* constructs the `HandleSiteR2 X N mode` with `k = 2`, `placement = .interior`, `core = D.map ∘ e`;
* proves `peel_step`: after any `HandleResultR2` whose support closure avoids `D.map '' (closedBall \ V)`,
  `D` transfers to `TransverseInteriorDisk Res.tail Res.neat B`, `interiorMeet` loses exactly
  `e '' sphere 0 1`, and `interiorMeetComps` loses exactly `{e '' sphere 0 1}`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I5C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Build the interior 2-handle site from an innermost sub-disk `e` of `D`. -/
def peelSite {X B : Set (W U)} {N : NeatFrontier U X}
    (D : TransverseInteriorDisk X N B) {mode : Mode} {e : Disk 2 → Disk 2}
    (he_smooth : ContMDiff 𝓘(ℝ, Disk 2) 𝓘(ℝ, Disk 2) ∞ e)
    (he_inj : InjOn e (closedBall 0 1))
    (he_imm : ∀ z ∈ closedBall (0 : Disk 2) 1, Injective (fderiv ℝ e z))
    (he_ball : e '' closedBall 0 1 ⊆ ball 0 1)
    (he_sphere : e '' sphere 0 1 ⊆ interiorMeet X D)
    (he_side : D.map '' (e '' ball 0 1) ⊆ coreSide X mode)
    (he_trans : ∀ z ∈ sphere (0 : Disk 2) 1, Transverse mode (N.ρ ∘ D.map ∘ e) z) :
    HandleSiteR2 X N mode where
  k := 2
  one_le := by omega
  le_two := le_rfl
  placement := .interior
  core := D.map ∘ e
  smooth := D.smooth.comp he_smooth
  injOn := D.injOn.comp he_inj (fun _ hu => ball_subset_closedBall (he_ball ⟨_, hu, rfl⟩))
  immersion := fun z hz => by
    have hD : MDifferentiableAt 𝓘(ℝ, Disk 2) nativeModel D.map (e z) :=
      D.smooth.mdifferentiableAt (by simp)
    have he : MDifferentiableAt 𝓘(ℝ, Disk 2) 𝓘(ℝ, Disk 2) e z :=
      he_smooth.mdifferentiableAt (by simp)
    rw [mfderiv_comp z hD he, mfderiv_eq_fderiv]
    exact (D.immersion (e z) (ball_subset_closedBall (he_ball ⟨z, hz, rfl⟩))).comp (he_imm z hz)
  in_stratum := by
    change (D.map ∘ e) '' closedBall 0 1 ⊆ interiorStratum U
    rw [image_comp]
    exact (image_mono (he_ball.trans ball_subset_closedBall)).trans D.in_interior
  attaching := by
    change (D.map ∘ e) '' sphere 0 1 ⊆ frontier X
    rw [image_comp]
    rintro w ⟨u, hu, rfl⟩
    exact (he_sphere hu).2
  side := by
    have hdiff : coreDom .interior 2 \ attachArc .interior 2 = ball (0 : Disk 2) 1 := by
      simp [coreDom, attachArc, closedBall_diff_sphere]
    rw [hdiff, image_comp]
    exact he_side
  transverse := he_trans
  face_transverse := trivial

theorem peel_step {X B O : Set (W U)} {N : NeatFrontier U X}
    (D : TransverseInteriorDisk X N B) {mode : Mode} {e : Disk 2 → Disk 2} {V : Set (Disk 2)}
    (he_smooth : ContMDiff 𝓘(ℝ, Disk 2) 𝓘(ℝ, Disk 2) ∞ e)
    (hV_open : IsOpen V) (hV_ball : V ⊆ ball 0 1) (he_V : e '' closedBall 0 1 ⊆ V)
    (he_sphere : e '' sphere 0 1 ⊆ interiorMeet X D)
    (he_side : D.map '' (e '' ball 0 1) ⊆ coreSide X mode)
    (hV_opp : D.map '' (V \ e '' closedBall 0 1) ⊆ oppositeSide X mode)
    (hO_avoid : Disjoint (D.map '' (closedBall 0 1 \ V)) (closure O))
    (S : Fin 1 → HandleSiteR2 X N mode) (hS_disk : (S 0).disk = D.map '' (e '' closedBall 0 1))
    (Res : HandleResultR2 X N mode S O) :
    ∃ D' : TransverseInteriorDisk Res.tail Res.neat B,
      D'.map = D.map ∧
      interiorMeet Res.tail D' = interiorMeet X D \ (e '' sphere 0 1) ∧
      e '' sphere 0 1 ∈ interiorMeetComps X D ∧
      interiorMeetComps Res.tail D' = interiorMeetComps X D \ {e '' sphere 0 1} := by
  have hV_no_frY : ∀ z ∈ V, D.map z ∉ frontier Res.tail := by
    intro z hz hfrY
    by_cases hze : z ∈ e '' closedBall 0 1
    · have hmem : D.map z ∈ (S 0).disk := by rw [hS_disk]; exact ⟨z, hze, rfl⟩
      have hdone := Res.core_done 0
      cases mode with
      | attach => exact hfrY.2 (hdone hmem)
      | subtract => exact disjoint_left.mp hdone hmem (Res.closed.frontier_subset hfrY)
    · have hopp : D.map z ∈ oppositeSide X mode := hV_opp ⟨z, ⟨hz, hze⟩, rfl⟩
      cases mode with
      | attach => exact hfrY.2 (interior_mono Res.nested hopp)
      | subtract => exact hopp (Res.nested (Res.closed.frontier_subset hfrY))
  have hAV : interiorMeet X D ∩ V = e '' sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨⟨hzb, hfrX⟩, hzV⟩
      by_cases hze : z ∈ e '' closedBall 0 1
      · obtain ⟨u, hu, rfl⟩ := hze
        by_cases hub : u ∈ ball (0 : Disk 2) 1
        · have hs : D.map (e u) ∈ coreSide X mode := he_side ⟨e u, ⟨u, hub, rfl⟩, rfl⟩
          cases mode with
          | attach => exact absurd ((neat_isClosed N).frontier_subset hfrX) hs
          | subtract => exact absurd hs hfrX.2
        · exact ⟨u, mem_sphere_zero_iff_norm.mpr
            (le_antisymm (mem_closedBall_zero_iff.mp hu) (not_lt.mp fun h => hub (mem_ball_zero_iff.mpr h))), rfl⟩
      · have hopp : D.map z ∈ oppositeSide X mode := hV_opp ⟨z, ⟨hzV, hze⟩, rfl⟩
        cases mode with
        | attach => exact absurd hopp hfrX.2
        | subtract => exact absurd ((neat_isClosed N).frontier_subset hfrX) hopp
    · intro hz
      exact ⟨he_sphere hz, he_V (image_mono sphere_subset_closedBall hz)⟩
  let D' : TransverseInteriorDisk Res.tail Res.neat B := {
    map := D.map
    smooth := D.smooth
    injOn := D.injOn
    immersion := D.immersion
    in_band := D.in_band
    in_interior := D.in_interior
    boundary_frontier := by
      rintro w ⟨z, hz, rfl⟩
      have hnzV : z ∉ V := fun h => (mem_sphere_zero_iff_norm.mp hz).not_lt
        (mem_ball_zero_iff.mp (hV_ball h))
      have hout : D.map z ∉ closure O :=
        disjoint_left.mp hO_avoid ⟨z, ⟨sphere_subset_closedBall hz, hnzV⟩, rfl⟩
      exact (frontier_eq_off_closure Res.outside hout).mpr (D.boundary_frontier ⟨z, hz, rfl⟩)
    transverse_level := by
      intro z hz hfrY
      have hnzV : z ∉ V := fun h => hV_no_frY z h hfrY
      have hout : D.map z ∉ closure O := disjoint_left.mp hO_avoid ⟨z, ⟨hz, hnzV⟩, rfl⟩
      have hfrX := (frontier_eq_off_closure Res.outside hout).mp hfrY
      obtain ⟨r, hr, heq⟩ := neat_comp_fderiv_pos_mul N Res.neat Res.outside D.smooth
        (D.in_interior ⟨z, hz, rfl⟩) hfrX hout
      rw [heq]; exact smul_ne_zero (ne_of_gt hr) (D.transverse_level z hz hfrX)
    transverse_boundary := by
      intro z hz
      have hnzV : z ∉ V := fun h => (mem_sphere_zero_iff_norm.mp hz).not_lt
        (mem_ball_zero_iff.mp (hV_ball h))
      have hcb : z ∈ closedBall (0 : Disk 2) 1 := sphere_subset_closedBall hz
      have hout : D.map z ∉ closure O := disjoint_left.mp hO_avoid ⟨z, ⟨hcb, hnzV⟩, rfl⟩
      obtain ⟨r, hr, heq⟩ := neat_comp_fderiv_pos_mul N Res.neat Res.outside D.smooth
        (D.in_interior ⟨z, hcb, rfl⟩) (D.boundary_frontier ⟨z, hz, rfl⟩) hout
      rw [heq, smul_apply, smul_eq_mul]
      exact mul_ne_zero (ne_of_gt hr) (D.transverse_boundary z hz) }
  have hmeet : interiorMeet Res.tail D' = interiorMeet X D \ (e '' sphere 0 1) := by
    ext z
    constructor
    · rintro ⟨hzb, hfrY⟩
      have hnzV : z ∉ V := fun h => hV_no_frY z h hfrY
      have hout : D.map z ∉ closure O :=
        disjoint_left.mp hO_avoid ⟨z, ⟨ball_subset_closedBall hzb, hnzV⟩, rfl⟩
      exact ⟨⟨hzb, (frontier_eq_off_closure Res.outside hout).mp hfrY⟩,
        fun h => hnzV (he_V (image_mono sphere_subset_closedBall h))⟩
    · rintro ⟨⟨hzb, hfrX⟩, hns⟩
      have hnzV : z ∉ V := fun h => hns (hAV ▸ ⟨⟨hzb, hfrX⟩, h⟩)
      have hout : D.map z ∉ closure O :=
        disjoint_left.mp hO_avoid ⟨z, ⟨ball_subset_closedBall hzb, hnzV⟩, rfl⟩
      exact ⟨hzb, (frontier_eq_off_closure Res.outside hout).mpr hfrX⟩
  have hC0_conn : IsConnected (e '' sphere (0 : Disk 2) 1) := by
    have hrank : 1 < Module.rank ℝ (Disk 2) := by
      rw [← Module.finrank_eq_rank', finrank_euclideanSpace_fin]; norm_num
    exact (isConnected_sphere hrank (0 : Disk 2) zero_le_one).image e he_smooth.continuous.continuousOn
  have hC0_closed : IsClosed (e '' sphere (0 : Disk 2) 1) :=
    ((isCompact_sphere (0 : Disk 2) 1).image he_smooth.continuous).isClosed
  have hC0_comp : ∀ z ∈ e '' sphere 0 1,
      connectedComponentIn (interiorMeet X D) z = e '' sphere 0 1 := by
    intro z hz
    apply Subset.antisymm
    · have hconn_c := isPreconnected_connectedComponentIn (F := interiorMeet X D) (x := z)
      have hsubV : connectedComponentIn (interiorMeet X D) z ⊆ V := by
        intro w hw
        by_contra hnwV
        have hnwC : w ∉ e '' sphere (0 : Disk 2) 1 :=
          fun h => hnwV (he_V (image_mono sphere_subset_closedBall h))
        have hcov : connectedComponentIn (interiorMeet X D) z ⊆ V ∪ (e '' sphere (0 : Disk 2) 1)ᶜ := by
          intro q _
          by_cases hq : q ∈ V
          · exact Or.inl hq
          · exact Or.inr fun hc => hq (he_V (image_mono sphere_subset_closedBall hc))
        obtain ⟨y, hyC, hyV, hynC⟩ := hconn_c V (e '' sphere (0 : Disk 2) 1)ᶜ
          hV_open hC0_closed.isOpen_compl hcov
          ⟨z, mem_connectedComponentIn (he_sphere hz), he_V (image_mono sphere_subset_closedBall hz)⟩
          ⟨w, hw, hnwC⟩
        exact hynC (hAV ▸ ⟨connectedComponentIn_subset _ _ hyC, hyV⟩)
      intro w hw
      exact hAV ▸ ⟨connectedComponentIn_subset _ _ hw, hsubV hw⟩
    · exact hC0_conn.isPreconnected.subset_connectedComponentIn hz he_sphere
  have hC0_mem : e '' sphere 0 1 ∈ interiorMeetComps X D :=
    ⟨e (circlePoint 0), he_sphere ⟨circlePoint 0, circlePoint_mem_sphere 0, rfl⟩,
      (hC0_comp _ ⟨circlePoint 0, circlePoint_mem_sphere 0, rfl⟩).symm⟩
  have hcomp_other : ∀ z ∈ interiorMeet X D \ (e '' sphere 0 1),
      connectedComponentIn (interiorMeet X D \ (e '' sphere 0 1)) z =
        connectedComponentIn (interiorMeet X D) z := by
    intro z hz
    apply Subset.antisymm (connectedComponentIn_mono z diff_subset)
    have hsub : connectedComponentIn (interiorMeet X D) z ⊆ interiorMeet X D \ (e '' sphere 0 1) := by
      intro w hw
      refine ⟨connectedComponentIn_subset _ _ hw, fun hws => ?_⟩
      have heq := connectedComponentIn_eq hw
      rw [hC0_comp w hws] at heq
      exact hz.2 (heq ▸ mem_connectedComponentIn hz.1)
    exact (isPreconnected_connectedComponentIn (F := interiorMeet X D) (x := z)).subset_connectedComponentIn
      (mem_connectedComponentIn hz.1) hsub
  refine ⟨D', rfl, hmeet, hC0_mem, ?_⟩
  ext C
  simp only [interiorMeetComps, hmeet, mem_setOf_eq, mem_diff, mem_singleton_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, hz.1, (hcomp_other z hz).trans rfl⟩, ?_⟩
    intro heq
    have hzmem : z ∈ connectedComponentIn (interiorMeet X D \ (e '' sphere 0 1)) z :=
      mem_connectedComponentIn hz
    rw [heq] at hzmem; exact hz.2 hzmem
  · rintro ⟨⟨z, hz, rfl⟩, hne⟩
    have hnz : z ∉ e '' sphere 0 1 := fun h => hne (hC0_comp z h)
    exact ⟨z, ⟨hz, hnz⟩, (hcomp_other z ⟨hz, hnz⟩).symm⟩

end Poincare4D.H1.Handle.I5C
