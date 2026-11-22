import I5XUncutFamily
import I5XIsolatedContourData

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff BigOperators

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem rankedTrade_of_isolatedContour {B X : Set (W U)} (hB : IsOpen B)
    {N : NeatFrontier U X} (D : DiskFamily B X N) (S : IsolatedContour D) :
    ∃ M : TradeMove B X N S.mode, ∀ Res : M.Result, frontierTradePi1 M Res →
      ∃ D' : DiskFamily B Res.tail Res.neat, D'.cost < D.cost := by
  classical
  let i := S.diskIndex
  let A := D.disk i
  let K := protectedDiskImages D i ∪ A.core '' (closedBall 0 1 \ S.region)
  have hk₁ : IsCompact (protectedDiskImages D i) := by
    refine ((isCompact_sphere (0 : Disk 2) 1).image A.smooth.continuous).union ?_
    exact isCompact_iUnion (fun j : {j : Fin D.count | j ≠ i} =>
      (isCompact_closedBall (0 : Disk 2) 1).image (D.disk j.val).smooth.continuous)
  have hk₂ : IsCompact (A.core '' (closedBall 0 1 \ S.region)) :=
    ((isCompact_closedBall (0 : Disk 2) 1).diff S.region_open).image A.smooth.continuous
  obtain ⟨M, hM, hK⟩ := exists_tradeMove_avoiding_compact hB S.core S.core_in_band (hk₁.union hk₂)
    S.disjoint_protected
  refine ⟨M, fun Res hπ => ?_⟩
  have hclear : A.core '' (ball 0 1 ∩ S.region) ⊆ M.core.site.disk ∪ protectedSide S.mode X := by
    rw [hM]
    exact S.clears
  have hkeep (z : Disk 2) (hz : z ∈ ball 0 1) (hn : z ∉ S.region) :
      A.core z ∉ closure M.support :=
    fun hw => disjoint_left.mp hK hw (Or.inr (mem_image_of_mem _ ⟨ball_subset_closedBall hz, hn⟩))
  have hbdy (z : Disk 2) (hz : z ∈ sphere 0 1) : A.core z ∉ closure M.support :=
    fun hw => disjoint_left.mp hK hw (Or.inl (Or.inl (mem_image_of_mem _ hz)))
  have hoff (j : Fin D.count) (hne : j ≠ i) (w : W U)
      (hw : w ∈ (D.disk j).core '' closedBall 0 1) : w ∉ closure M.support :=
    fun hO => disjoint_left.mp hK hO (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, hne⟩, hw⟩)))
  have hEq := M.innerLevel_eq_sdiff_of_cleared_region Res A.core S.region hclear hkeep
  let : Finite (ConnectedComponents (innerLevel N A.core)) := A.finitely_many
  obtain ⟨hfinite, hlt⟩ := M.innerLevel_finite_card_lt_of_cleared_region Res A.core S.region
    hclear hkeep S.retained_clopen S.removed
  let A' : FrontierDisk B Res.tail Res.neat := {
    core := A.core
    smooth := A.smooth
    injOn := A.injOn
    immersion := A.immersion
    in_band_interior := A.in_band_interior
    attaching := by
      rintro _ ⟨z, hz, rfl⟩
      exact (M.frontier_eq_off_closure Res (hbdy z hz)).mp
        (A.attaching (mem_image_of_mem _ hz))
    regular := by
      intro z hz hNew
      have hF' : A.core z ∈ frontier Res.tail := by rw [neat_frontier_eq Res.neat]; exact hNew
      have hO : A.core z ∉ closure M.support := by
        by_cases hs : z ∈ sphere 0 1
        · exact hbdy z hs
        · have hi : z ∈ ball 0 1 := by
            have ht : z ∈ closedBall 0 1 \ sphere 0 1 := ⟨hz, hs⟩
            rwa [closedBall_sdiff_sphere] at ht
          have hn : z ∈ innerLevel Res.neat A.core := ⟨hi, hNew⟩
          rw [hEq] at hn
          exact hkeep z hi hn.2
      have hF := (M.frontier_eq_off_closure Res hO).mpr hF'
      exact M.regular_persists_off_support Res A.smooth z hF
        (A.in_band_interior (mem_image_of_mem _ hz)).2 hO (A.regular z hz (N.frontier_subset hF))
    finitely_many := hfinite }
  let next (j : Fin D.count) : FrontierDisk B Res.tail Res.neat :=
    if hj : j = i then A' else (D.disk j).transfer_off_support M Res (hoff j hj)
  have hnext (j : Fin D.count) : (next j).core = (D.disk j).core := by
    by_cases h : j = i
    · subst j
      change (next i).core = A.core
      simp [next, A']
    · simp [next, h, FrontierDisk.transfer_off_support]
  let E : DiskFamily B Res.tail Res.neat := {
    count := D.count
    disk := next
    disjoint := by
      intro j k hjk
      rw [hnext, hnext]
      exact D.disjoint hjk
    generates := by
      apply frontier_normal_generators_after_trade M Res hπ D (fun j => (next j).boundary)
      intro j
      exact Or.inl ⟨j, fun z => congrFun (hnext j) z.val⟩ }
  have hstrict :
      Nat.card (ConnectedComponents (innerLevel Res.neat (E.disk i).core)) <
        Nat.card (ConnectedComponents (innerLevel N (D.disk i).core)) := by
    rw [show (E.disk i).core = A.core from hnext i]
    exact hlt
  have hle (j : Fin D.count) :
      Nat.card (ConnectedComponents (innerLevel Res.neat (E.disk j).core)) ≤
        Nat.card (ConnectedComponents (innerLevel N (D.disk j).core)) := by
    by_cases h : j = i
    · subst j
      exact hstrict.le
    · rw [show (E.disk j).core = (D.disk j).core from hnext j]
      rw [M.innerLevel_eq_sdiff_of_cleared_region Res (D.disk j).core ∅
        (by simp) (fun z hz _ => hoff j h _ (mem_image_of_mem _ (ball_subset_closedBall hz))), sdiff_empty]
  refine ⟨E, ?_⟩
  unfold DiskFamily.cost
  exact Nat.add_lt_add_left
    (Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hstrict⟩) D.count

end Poincare4D.H1.Handle.I5X
