import Poincare4D.CountableChartBallCover
import Mathlib.Topology.PartitionOfUnity

/-! A genuine subordinate partition of unity on the constructed chart-ball cover.
Each partition function has compact support because its closed support lies
inside the corresponding actual precompact chart ball. No intersection of
chart balls is asserted contractible. -/

noncomputable section
set_option autoImplicit false

open Set Topology Metric
open scoped ContinuousMap

namespace Poincare4D.PunctureNumerableCover

universe u v

/-- A locally finite actual chart-ball cover has a subordinate partition of
unity, with compact support for every individual weight. -/
theorem exists_subordinate_partition
    {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    {ι : Type v} (φ : ι → EuclideanSpace ℝ (Fin n) → X)
    (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hcover : (⋃ i, chartBall (φ i)) = univ)
    (hfinite : LocallyFinite (fun i => chartBall (φ i))) :
    ∃ ρ : PartitionOfUnity ι X univ,
      ρ.IsSubordinate (fun i => chartBall (φ i)) ∧ ∀ i, HasCompactSupport (ρ i) := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ (fun i => chartBall (φ i))
    (fun i => (chartBall_properties (φ i) (hφ i)).1) hfinite (by rw [hcover])
  refine ⟨ρ, hρ, fun i => ?_⟩
  exact (chartBall_properties (φ i) (hφ i)).2.1.of_isClosed_subset
    isClosed_closure ((hρ i).trans subset_closure)

/-- A Hausdorff second-countable Euclidean atlas yields an actual numerable,
countable, locally finite precompact contractible chart-ball cover. -/
theorem exists_numerable_chartBall_cover
    {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [SecondCountableTopology X] :
    ∃ (ι : Type u), Countable ι ∧
      ∃ φ : ι → EuclideanSpace ℝ (Fin n) → X,
        (∀ i, IsOpenEmbedding (φ i)) ∧
        (⋃ i, chartBall (φ i)) = univ ∧
        LocallyFinite (fun i => chartBall (φ i)) ∧
        LocallyFinite (fun i => closure (chartBall (φ i))) ∧
        (∀ i, IsOpen (chartBall (φ i)) ∧ IsCompact (closure (chartBall (φ i))) ∧
          ContractibleSpace (chartBall (φ i))) ∧
        ∃ ρ : PartitionOfUnity ι X univ,
          ρ.IsSubordinate (fun i => chartBall (φ i)) ∧ ∀ i, HasCompactSupport (ρ i) := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) X
  let : SigmaCompactSpace X := inferInstance
  let : ParacompactSpace X := inferInstance
  let : NormalSpace X := inferInstance
  obtain ⟨ι, hcount, φ, hφ, hcover, hfinite, hclosure, hproperties⟩ :=
    exists_countable_locallyFinite_chartBall_cover (n := n) (X := X)
  exact ⟨ι, hcount, φ, hφ, hcover, hfinite, hclosure, hproperties,
    exists_subordinate_partition φ hφ hcover hfinite⟩

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]

/-- No CW/ANR premise is used for this numerable cover on the original puncture. -/
theorem exists_puncture_numerable_chartBall_cover
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ (ι : Type u), Countable ι ∧
      ∃ φ : ι → Euclidean4 → ({p}ᶜ : Set M),
        (∀ i, IsOpenEmbedding (φ i)) ∧
        (⋃ i, chartBall (φ i)) = univ ∧
        LocallyFinite (fun i => chartBall (φ i)) ∧
        LocallyFinite (fun i => closure (chartBall (φ i))) ∧
        (∀ i, IsOpen (chartBall (φ i)) ∧ IsCompact (closure (chartBall (φ i))) ∧
          ContractibleSpace (chartBall (φ i))) ∧
        ∃ ρ : PartitionOfUnity ι ({p}ᶜ : Set M) univ,
          ρ.IsSubordinate (fun i => chartBall (φ i)) ∧ ∀ i, HasCompactSupport (ρ i) := by
  let := PunctureCWBridge.secondCountable_puncture h p
  let := PunctureCWBridge.punctureChartedSpace p
  exact exists_numerable_chartBall_cover (n := 4)

end Poincare4D.PunctureNumerableCover
