import ActualRetainedFootDisks
import FiniteCompactNeighborhoods

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.ActualRetainedFootDisks
open ManifoldArcRealization RegularEmbeddedArcTube
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualFilledRegularTailIdentity

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Simultaneously on the SAME original bottom end: finite many actual regular
tube feet at level `m`, with injective actual centers and pairwise disjoint open
neighborhoods, give pairwise disjoint closed normal 3-foot disks whose actual
bottom images all lie in the retained frontier. -/
theorem exists_simultaneous_bottom_retained_foot_disks
    (R : OriginalRealization U) (m : ℕ) {ι : Type*} [Finite ι]
    {D : Set P} {p q : ι → P}
    (T : ∀ i, RegularArcTube D (p i) (q i)) (t : ι → ℝ)
    (hcinj : Function.Injective (fun i => (T i).center (t i)))
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (hlevel : ∀ i, R.bottom_function ((T i).center (t i)) = R.inputs.level m)
    (hanchor : ∀ i, bottom (U : Set P) ((T i).center (t i)) ∈ retainedSet R m)
    (htrans : ∀ i, deriv (fun s => R.bottom_function ((T i).center s)) (t i) ≠ 0)
    {A : Set P} (hA : IsOpen A) (hcA : ∀ i, (T i).center (t i) ∈ A) :
    ∃ V : ι → Set P,
      (∀ i, IsOpen (V i) ∧ (T i).center (t i) ∈ V i ∧ V i ⊆ A) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      ∃ B : ∀ i, CalibratedFootDisk (T i) R.bottom_function (R.inputs.level m) (t i) (V i),
        (∀ i (v : NormalFootBall (B i).radius),
          bottom (U : Set P) ((B i).map v) ∈ frontier (retainedSet R m)) ∧
        (∀ i, (B i).map (B i).zero = (T i).center (t i)) ∧
        (∀ i, 0 < (B i).radius ∧ (B i).radius ≤ (T i).radius) ∧
        (∀ i (v : NormalFootBall (B i).radius),
          ((B i).calibration ((t i), (v : Fin 3 → ℝ))).2 = (v : Fin 3 → ℝ)) ∧
        Pairwise (fun i j =>
          Disjoint (Set.range ((B i).map)) (Set.range ((B j).map))) := by
  classical
  let c : ι → P := fun i => (T i).center (t i)
  have hcA' : ∀ i, c i ∈ A := fun i => hcA i
  have hdisj : Pairwise fun i j => Disjoint ({c i} : Set P) ({c j} : Set P) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    simp only [Set.mem_singleton_iff] at hx hy
    exact hij (hcinj (hx.symm.trans hy))
  obtain ⟨V, hV, hVdisj⟩ :=
    FiniteCompactNeighborhoods.exists_pairwise_disjoint_open_neighborhoods
      (K := fun i => ({c i} : Set P)) hA
      (fun i => isCompact_singleton)
      (fun i => by
        intro x hx
        simp only [Set.mem_singleton_iff] at hx
        rw [hx]
        exact hcA' i)
      hdisj
  have hVc : ∀ i, c i ∈ V i := fun i => (hV i).2.1 (Set.mem_singleton (c i))
  choose B hB using fun i =>
    exists_original_bottom_retained_foot_disk (R := R) (m := m) (T := T i)
      (t₀ := t i) (ht i) (hlevel i) (hanchor i) (htrans i)
      (hV i).1 (hVc i)
  refine ⟨V, ?_, hVdisj, B, hB, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hV i).1, hVc i, (hV i).2.2⟩
  · intro i
    exact (B i).map_zero
  · intro i
    exact ⟨(B i).radius_pos, (B i).radius_le⟩
  · intro i v
    exact (B i).normal_labels v
  · intro i j hij
    exact (hVdisj hij).mono
      (Set.range_subset_iff.2 fun v => (B i).image_mem v)
      (Set.range_subset_iff.2 fun v => (B j).image_mem v)

/-- Simultaneously on the SAME original top end, the literal top-baseline copy
of the bottom result. -/
theorem exists_simultaneous_top_retained_foot_disks
    (R : OriginalRealization U) (m : ℕ) {ι : Type*} [Finite ι]
    {D : Set U} {p q : ι → U}
    (T : ∀ i, RegularArcTube D (p i) (q i)) (t : ι → ℝ)
    (hcinj : Function.Injective (fun i => (T i).center (t i)))
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (hlevel : ∀ i, R.top_function ((T i).center (t i)) = R.inputs.level m)
    (hanchor : ∀ i, top (U : Set P) ((T i).center (t i)) ∈ retainedSet R m)
    (htrans : ∀ i, deriv (fun s => R.top_function ((T i).center s)) (t i) ≠ 0)
    {A : Set U} (hA : IsOpen A) (hcA : ∀ i, (T i).center (t i) ∈ A) :
    ∃ V : ι → Set U,
      (∀ i, IsOpen (V i) ∧ (T i).center (t i) ∈ V i ∧ V i ⊆ A) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      ∃ B : ∀ i, CalibratedFootDisk (T i) R.top_function (R.inputs.level m) (t i) (V i),
        (∀ i (v : NormalFootBall (B i).radius),
          top (U : Set P) ((B i).map v) ∈ frontier (retainedSet R m)) ∧
        (∀ i, (B i).map (B i).zero = (T i).center (t i)) ∧
        (∀ i, 0 < (B i).radius ∧ (B i).radius ≤ (T i).radius) ∧
        (∀ i (v : NormalFootBall (B i).radius),
          ((B i).calibration ((t i), (v : Fin 3 → ℝ))).2 = (v : Fin 3 → ℝ)) ∧
        Pairwise (fun i j =>
          Disjoint (Set.range ((B i).map)) (Set.range ((B j).map))) := by
  classical
  let c : ι → U := fun i => (T i).center (t i)
  have hcA' : ∀ i, c i ∈ A := fun i => hcA i
  have hdisj : Pairwise fun i j => Disjoint ({c i} : Set U) ({c j} : Set U) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    simp only [Set.mem_singleton_iff] at hx hy
    exact hij (hcinj (hx.symm.trans hy))
  obtain ⟨V, hV, hVdisj⟩ :=
    FiniteCompactNeighborhoods.exists_pairwise_disjoint_open_neighborhoods
      (K := fun i => ({c i} : Set U)) hA
      (fun i => isCompact_singleton)
      (fun i => by
        intro x hx
        simp only [Set.mem_singleton_iff] at hx
        rw [hx]
        exact hcA' i)
      hdisj
  have hVc : ∀ i, c i ∈ V i := fun i => (hV i).2.1 (Set.mem_singleton (c i))
  choose B hB using fun i =>
    exists_original_top_retained_foot_disk (R := R) (m := m) (T := T i)
      (t₀ := t i) (ht i) (hlevel i) (hanchor i) (htrans i)
      (hV i).1 (hVc i)
  refine ⟨V, ?_, hVdisj, B, hB, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hV i).1, hVc i, (hV i).2.2⟩
  · intro i
    exact (B i).map_zero
  · intro i
    exact ⟨(B i).radius_pos, (B i).radius_le⟩
  · intro i v
    exact (B i).normal_labels v
  · intro i j hij
    exact (hVdisj hij).mono
      (Set.range_subset_iff.2 fun v => (B i).image_mem v)
      (Set.range_subset_iff.2 fun v => (B j).image_mem v)

end Poincare4D.ActualRetainedFootDisks
