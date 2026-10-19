import Poincare4D.InfiniteLinearTower
import Poincare4D.FiniteTowerBoundary

/-! The literal boundary of the actual infinite signed linear quotient.
Finite physical boundaries are compatible under every real system map.
Full quotient representative comparison gives exact inclusion preimages,
and actual finite charts produce compatible charts on the actual limit. -/

noncomputable section
set_option autoImplicit false
open scoped Manifold

namespace Poincare4D.InfiniteActualTower.Boundary

open Set Topology
open HalfSpaceBoundaryRestriction

abbrev Model := EuclideanHalfSpace 4

def openBoundary (sign : ℕ → Bool) (n : ℕ) : Set (OpenStage sign n) :=
  Subtype.val ⁻¹' FiniteActualTower.Boundary.physicalBoundary sign n

def physicalBoundaryLimit (sign : ℕ → Bool) : Set (Limit sign) :=
  ⋃ n, (system sign).incl n '' openBoundary sign n

theorem step_mem_openBoundary_iff (sign : ℕ → Bool) (n : ℕ) (x : OpenStage sign n) :
    step sign n x ∈ openBoundary sign (n + 1) ↔ x ∈ openBoundary sign n :=
  FiniteActualTower.Boundary.step_boundary_iff_of_not_mem_attachingMap sign n x.val x.property

theorem map_mem_openBoundary_iff (sign : ℕ → Bool) {k ℓ : ℕ} (h : k ≤ ℓ)
    (x : OpenStage sign k) :
    (system sign).map h x ∈ openBoundary sign ℓ ↔ x ∈ openBoundary sign k := by
  induction ℓ, h using Nat.le_induction with
  | base => rw [(system sign).map_self]
  | succ ℓ hkℓ ih =>
    rw [← (system sign).map_map hkℓ (Nat.le_succ ℓ), system_map_succ]
    exact (step_mem_openBoundary_iff sign ℓ ((system sign).map hkℓ x)).trans ih

theorem incl_mem_physicalBoundaryLimit_iff (sign : ℕ → Bool) (n : ℕ)
    (x : OpenStage sign n) :
    (system sign).incl n x ∈ physicalBoundaryLimit sign ↔
      x.val ∈ FiniteActualTower.Boundary.physicalBoundary sign n := by
  constructor
  · intro hx
    obtain ⟨m, y, hy, he⟩ := mem_iUnion.mp hx
    obtain ⟨k, hm, hn, heq⟩ := Quotient.exact he
    have hyk : (system sign).map hm y ∈ openBoundary sign k :=
      (map_mem_openBoundary_iff sign hm y).mpr hy
    have hxk : (system sign).map hn x ∈ openBoundary sign k := heq ▸ hyk
    exact (map_mem_openBoundary_iff sign hn x).mp hxk
  · intro hx
    exact mem_iUnion.mpr ⟨n, x, hx, rfl⟩

theorem preimage_incl_physicalBoundaryLimit (sign : ℕ → Bool) (n : ℕ) :
    (system sign).incl n ⁻¹' physicalBoundaryLimit sign = openBoundary sign n := by
  ext x
  exact incl_mem_physicalBoundaryLimit_iff sign n x

theorem isClosed_openBoundary (sign : ℕ → Bool) (n : ℕ) : IsClosed (openBoundary sign n) :=
  (FiniteActualTower.Boundary.isClosed_physicalBoundary sign n).preimage continuous_subtype_val

/-- Closedness is proved by the actual sequential quotient topology and
its complete inclusion preimages, without a C¹ chart-independence theorem. -/
theorem isClosed_physicalBoundaryLimit (sign : ℕ → Bool) : IsClosed (physicalBoundaryLimit sign) := by
  rw [← isOpen_compl_iff, (system sign).isOpen_iff_incl]
  intro n
  rw [preimage_compl, preimage_incl_physicalBoundaryLimit]
  exact (isClosed_openBoundary sign n).isOpen_compl

theorem exists_compatible_chart_limit (sign : ℕ → Bool) (z : Limit sign) :
    ∃ e : OpenPartialHomeomorph (Limit sign) Model,
      z ∈ e.source ∧ Compatible e (physicalBoundaryLimit sign) := by
  obtain ⟨n, x, rfl⟩ := (system sign).exists_incl_eq z
  let : Nonempty (OpenStage sign n) := ⟨x⟩
  obtain ⟨e, he, hcomp⟩ := FiniteActualTower.Boundary.exists_compatible_chart sign n x.val
  have hs := (isOpen_openStage sign n).isOpenEmbedding_subtypeVal
  have ht := (system sign).incl_isOpenEmb n
  refine ⟨ActualAttachmentAtlas.transportChart _ hs _ ht e,
    ActualAttachmentAtlas.transportChart_mem _ hs _ ht e x he, ?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  intro y hy
  exact (hcomp y.val hy).trans (incl_mem_physicalBoundaryLimit_iff sign n y).symm

def boundaryChart_limit (sign : ℕ → Bool) (z : Limit sign) :
    OpenPartialHomeomorph (Limit sign) Model :=
  (exists_compatible_chart_limit sign z).choose

theorem boundaryChart_limit_mem_source (sign : ℕ → Bool) (z : Limit sign) :
    z ∈ (boundaryChart_limit sign z).source := (exists_compatible_chart_limit sign z).choose_spec.1

theorem boundaryChart_limit_compatible (sign : ℕ → Bool) (z : Limit sign) :
    Compatible (boundaryChart_limit sign z) (physicalBoundaryLimit sign) :=
  (exists_compatible_chart_limit sign z).choose_spec.2

@[instance_reducible]
def boundaryChartedSpace_limit (sign : ℕ → Bool) : ChartedSpace Model (Limit sign) where
  atlas := range (boundaryChart_limit sign)
  chartAt z := boundaryChart_limit sign z
  mem_chart_source z := boundaryChart_limit_mem_source sign z
  chart_mem_atlas z := mem_range_self z

theorem isBoundaryPoint_iff (sign : ℕ → Bool) (z : Limit sign) :
    letI := boundaryChartedSpace_limit sign
    (𝓡∂ 4).IsBoundaryPoint z ↔ z ∈ physicalBoundaryLimit sign := by
  let : ChartedSpace Model (Limit sign) := boundaryChartedSpace_limit sign
  change (boundaryChart_limit sign z z).val ∈ frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (boundaryChart_limit sign z z).val 0 ↔ _
  simpa only [eq_comm] using
    boundaryChart_limit_compatible sign z z (boundaryChart_limit_mem_source sign z)

theorem manifoldBoundary_eq (sign : ℕ → Bool) :
    letI := boundaryChartedSpace_limit sign
    (𝓡∂ 4).boundary (Limit sign) = physicalBoundaryLimit sign := by
  let : ChartedSpace Model (Limit sign) := boundaryChartedSpace_limit sign
  ext z
  exact isBoundaryPoint_iff sign z

theorem isManifold_zero (sign : ℕ → Bool) :
    letI := boundaryChartedSpace_limit sign
    IsManifold (𝓡∂ 4) 0 (Limit sign) := by
  infer_instance

end Poincare4D.InfiniteActualTower.Boundary
