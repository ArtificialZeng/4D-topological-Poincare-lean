import H1HandleTargetR21

/-! Compact cores and finite separation. No tubular-neighborhood theorem is
assumed or asserted in this module. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle

theorem ht_continuous_fc (k : ℕ) : Continuous (@fc k) := by
  unfold fc
  split_ifs with h
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin k) ⟨0, h⟩).continuous
  · exact continuous_const

theorem ht_isCompact_coreDom (p : Placement) (k : ℕ) :
    IsCompact (coreDom p k) := by
  cases p with
  | interior => exact isCompact_closedBall 0 1
  | half s => exact isCompact_closedBall 0 1
  | mixed s =>
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const (ht_continuous_fc k))

/-- Finite disjoint compact sets admit disjoint open neighborhoods inside any
given open neighborhood. Hausdorffness suffices. -/
theorem ht_finite_disjoint_open {A : Type*} [TopologicalSpace A] [T2Space A]
    {ι : Type*} [Finite ι] (K : ι → Set A) (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (G : Set A) (hG : IsOpen G) (hKG : ∀ i, K i ⊆ G) :
    ∃ V : ι → Set A, (∀ i, IsOpen (V i)) ∧ (∀ i, K i ⊆ V i) ∧
      (∀ i, V i ⊆ G) ∧ Pairwise (fun i j => Disjoint (V i) (V j)) := by
  have hs : Pairwise (fun i j => Disjoint (𝓝ˢ (K i)) (𝓝ˢ (K j))) := by
    intro i j hij
    exact (SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij)).disjoint_nhdsSet
  obtain ⟨B, hB, hBd⟩ := hs.exists_mem_filter_of_disjoint
  have hopen : ∀ i, ∃ V : Set A, IsOpen V ∧ K i ⊆ V ∧ V ⊆ B i := by
    intro i
    exact mem_nhdsSet_iff_exists.mp (hB i)
  choose V hVo hKV hVB using hopen
  refine ⟨fun i => V i ∩ G, fun i => (hVo i).inter hG,
    fun i => ?_, fun i => inter_subset_right, ?_⟩
  · exact fun x hx => ⟨hKV i hx, hKG i hx⟩
  · intro i j hij
    exact (hBd hij).mono
      (inter_subset_left.trans (hVB i)) (inter_subset_left.trans (hVB j))

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem HandleSiteR2.ht_isCompact_disk {X : Set (W U)} {N : NeatFrontier U X}
    {mode : Mode} (S : HandleSiteR2 X N mode) : IsCompact S.disk := by
  exact (ht_isCompact_coreDom S.placement S.k).image S.smooth.continuous

/-- All finite-batch support separation is proved from the frozen hypotheses. -/
theorem ht_disjoint_core_neighborhoods {X : Set (W U)} {N : NeatFrontier U X}
    {j : ℕ} (S : Fin j → HandleSiteR2 X N .attach)
    (hd : Pairwise (fun i i' => Disjoint (S i).disk (S i').disk))
    {O : Set (W U)} (C : CollarData X N S O) :
    ∃ V : Fin j → Set (W U), (∀ i, IsOpen (V i)) ∧
      (∀ i, (S i).disk ⊆ V i) ∧ (∀ i, V i ⊆ C.G) ∧
      Pairwise (fun i i' => Disjoint (V i) (V i')) := by
  exact ht_finite_disjoint_open (fun i => (S i).disk)
    (fun i => (S i).ht_isCompact_disk) hd C.G C.isOpen C.cores

end Poincare4D.H1.Handle
