import I5XContourRank
import I5XRegularGerms
import I5XBoundaryTransport
import I5XRankOne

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

/-- An untouched disk can be used with the actual new defining function. -/
def FrontierDisk.transfer_off_support {B X : Set (W U)} {N : NeatFrontier U X}
    {mode : Mode} (M : TradeMove B X N mode) (Res : M.Result) (D : FrontierDisk B X N)
    (hoff : ∀ w ∈ D.core '' closedBall 0 1, w ∉ closure M.support) :
    FrontierDisk B Res.tail Res.neat where
  core := D.core
  smooth := D.smooth
  injOn := D.injOn
  immersion := D.immersion
  in_band_interior := D.in_band_interior
  attaching := by
    rintro _ ⟨z, hz, rfl⟩
    exact (M.frontier_eq_off_closure Res (hoff _ (mem_image_of_mem _ (sphere_subset_closedBall hz)))).mp
      (D.attaching (mem_image_of_mem _ hz))
  regular := by
    intro z hz hEq
    have hCL := mem_image_of_mem D.core hz
    have hF' : D.core z ∈ frontier Res.tail := by rw [neat_frontier_eq Res.neat]; exact hEq
    have hO := hoff _ hCL
    have hF := (M.frontier_eq_off_closure Res hO).mpr hF'
    exact M.regular_persists_off_support Res D.smooth z hF (D.in_band_interior hCL).2 hO
      (D.regular z hz (N.frontier_subset hF))
  finitely_many := by
    have hEq := M.innerLevel_eq_sdiff_of_cleared_region Res D.core ∅
      (by simp) (fun z hz _ => hoff _ (mem_image_of_mem _ (ball_subset_closedBall hz)))
    rw [hEq, sdiff_empty]
    exact D.finitely_many

private theorem cost_eq_count_of_uncut {B X : Set (W U)} {N : NeatFrontier U X}
    (D : DiskFamily B X N) (hu : ∀ i, innerLevel N (D.disk i).core = ∅) :
    D.cost = D.count := by
  unfold DiskFamily.cost
  have hsum : (∑ i, Nat.card (ConnectedComponents (innerLevel N (D.disk i).core))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hu i]
    let : IsEmpty (ConnectedComponents (∅ : Set (Disk 2))) :=
      ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
    let : Finite (ConnectedComponents (∅ : Set (Disk 2))) :=
      Finite.of_injective (fun _ => (0 : Fin 1)) (fun x _ _ => isEmptyElim x)
    exact (Finite.card_eq_zero_iff).mpr inferInstance
  rw [hsum, add_zero]

/-- The whole family of uncut disks has a strictly shorter family after
surgery on any chosen member. Every other disk is geometrically unchanged. -/
theorem rankedTrade_of_all_uncut {B X : Set (W U)} (hB : IsOpen B)
    {N : NeatFrontier U X} (D : DiskFamily B X N)
    (hu : ∀ i, innerLevel N (D.disk i).core = ∅) (hpos : 0 < D.cost) :
    ∃ mode, ∃ M : TradeMove B X N mode, ∀ Res : M.Result, frontierTradePi1 M Res →
      ∃ D' : DiskFamily B Res.tail Res.neat, D'.cost < D.cost := by
  classical
  have hj : 0 < D.count := (cost_eq_count_of_uncut D hu) ▸ hpos
  let i : Fin D.count := ⟨0, hj⟩
  let J := {j : Fin D.count | j ≠ i}
  let K := ⋃ j : J, (D.disk j.val).core '' closedBall 0 1
  have hK : IsCompact K := isCompact_iUnion (fun j : J =>
    (isCompact_closedBall (0 : Disk 2) 1).image (D.disk j.val).smooth.continuous)
  obtain ⟨mode, M₀, hM₀⟩ := exists_tradeMove_of_uncut_disk hB (D.disk i) (hu i)
  let C := M₀.core
  have hd : C.site.disk = (D.disk i).core '' closedBall 0 1 := by
    change C.core '' closedBall 0 1 = (D.disk i).core '' closedBall 0 1
    rw [show C.core = (D.disk i).core from hM₀]
  have hCB : C.site.disk ⊆ B := (M₀.contains_core.trans M₀.within).trans inter_subset_left
  have hdisj : Disjoint C.site.disk K := by
    rw [hd]
    exact disjoint_iUnion_right.mpr (fun j : J => D.disjoint (Ne.symm j.property))
  obtain ⟨M, hM, hMK⟩ := exists_tradeMove_avoiding_compact hB C hCB hK hdisj
  refine ⟨mode, M, fun Res hπ => ?_⟩
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hoff (j : J) : ∀ w ∈ (D.disk j.val).core '' closedBall 0 1, w ∉ closure M.support :=
    fun w hw hw' => disjoint_left.mp hMK hw' (mem_iUnion.mpr ⟨j, hw⟩)
  let d (j : Fin (Fintype.card J)) :=
    (D.disk (e j).val).transfer_off_support M Res (hoff (e j))
  let E : DiskFamily B Res.tail Res.neat := {
    count := Fintype.card J
    disk := d
    disjoint := by
      intro j k hjk
      exact D.disjoint (fun h => hjk (e.injective (Subtype.ext h)))
    generates := by
      apply frontier_normal_generators_after_trade M Res hπ D (fun j => (d j).boundary)
      intro k
      by_cases hk : k = i
      · subst k
        right
        intro x a ha hX
        obtain ⟨hX', _, _, _, hker⟩ := hπ
        have hBoundary : diskBoundary M.core.core M.core.smooth.continuous M.core.attaching =
            (D.disk i).boundary := by
          apply ContinuousMap.ext
          intro z
          apply Subtype.ext
          exact congrFun ((congrArg InteriorTwoCore.core hM).trans hM₀) (z : Disk 2)
        have hm : a ∈ (FundamentalGroup.map (inc (frontier X) (trace mode X Res.tail) hX') x).ker := by
          rw [hker, hBoundary]
          exact Subgroup.subset_normalClosure ha
        exact hm
      · left
        refine ⟨e.symm ⟨k, hk⟩, ?_⟩
        intro z
        change (D.disk (e (e.symm ⟨k, hk⟩)).val).core z.val = (D.disk k).core z.val
        rw [e.apply_symm_apply] }
  have hu' (j : Fin E.count) : innerLevel Res.neat (E.disk j).core = ∅ := by
    change innerLevel Res.neat (D.disk (e j).val).core = ∅
    rw [M.innerLevel_eq_sdiff_of_cleared_region Res _ ∅ (by simp)
      (fun z hz _ => hoff (e j) _ (mem_image_of_mem _ (ball_subset_closedBall hz))), sdiff_empty]
    exact hu _
  have hi : Injective (Subtype.val : J → Fin D.count) := Subtype.val_injective
  have hn : ¬ Surjective (Subtype.val : J → Fin D.count) := fun h => by
    obtain ⟨j, hj⟩ := h i
    exact j.property hj
  have hlt : Fintype.card J < D.count := by
    simpa using Fintype.card_lt_of_injective_not_surjective _ hi hn
  refine ⟨E, ?_⟩
  rw [cost_eq_count_of_uncut E hu', cost_eq_count_of_uncut D hu]
  exact hlt

variable (U) in
/-- Remaining rank step for families that actually meet the old frontier
along an interior contour. -/
def rankedTradeWithInnerContoursTarget : Prop :=
  ∀ (B X : Set (W U)) (_ : IsOpen B) (N : NeatFrontier U X)
    (D : DiskFamily B X N), (∃ i, (innerLevel N (D.disk i).core).Nonempty) →
    ∃ mode, ∃ M : TradeMove B X N mode, ∀ Res : M.Result,
      frontierTradePi1 M Res →
        ∃ D' : DiskFamily B Res.tail Res.neat, D'.cost < D.cost

theorem rankedTradeTarget_of_withInnerContours (h : rankedTradeWithInnerContoursTarget U) :
    rankedTradeTarget U := by
  intro B X hB N D hpos
  by_cases hcut : ∃ i, (innerLevel N (D.disk i).core).Nonempty
  · exact h B X hB N D hcut
  · apply rankedTrade_of_all_uncut hB D _ hpos
    intro i
    exact Set.not_nonempty_iff_eq_empty.mp (fun hi => hcut ⟨i, hi⟩)

end Poincare4D.H1.Handle.I5X
