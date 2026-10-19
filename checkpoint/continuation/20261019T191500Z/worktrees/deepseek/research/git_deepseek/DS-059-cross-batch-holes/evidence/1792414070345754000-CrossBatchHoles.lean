import ActualPerforatedCompactExtension
import OriginalAnnularBuffer
import TubeAssembly

noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open DS057OriginalPerforatedCarrier (TopFaces)
open LashofActualPerforatedCompactExtension

namespace DS059CrossBatchHoles

/-- Copy of the checkpoint-1 specification (specification text only). -/
def ActualBatchPlacementSpec : Prop :=
  ∀ {M : Type} [TopologicalSpace M]
    (K : CompactExhaustion M) (n : ℕ)
    (χ : OpenPartialHomeomorph Euclidean4 M) (D F : Set M) (B C : Set Euclidean4)
    (g : BufferedShellData χ D F B C) (d : OriginalHoleFamily g)
    {ι : Type} (oldDouble : ι → Set M),
    χ '' B ⊆ interior (K (n+3)) \ (K n ∪ ⋃ i, oldDouble i) →
    (∀ s : TopFaces g.S g.L, d.charts s '' closedBall 0 2 ⊆
      interior (K (n+3)) \ (K n ∪ ⋃ i, oldDouble i)) ∧
    (∀ s : TopFaces g.S g.L, ∀ i, Disjoint
      (d.charts s '' closedBall 0 2) (oldDouble i))

/-- Monotonicity of an exhaustion, derived from its successor inclusion. -/
theorem exhaustion_mono {M : Type*} [TopologicalSpace M] (K : CompactExhaustion M)
    {a b : ℕ} (hab : a ≤ b) : K a ⊆ K b := by
  induction b, hab using Nat.le_induction with
  | base => exact subset_rfl
  | succ b _ ih =>
    exact ih.trans ((CompactExhaustion.subset_interior_succ K b).trans interior_subset)

/-- Checkpoint 1 proved. -/
theorem actual_batch_placement_spec : ActualBatchPlacementSpec := by
  intro M _ K n χ D F B C g d ι oldDouble hplace
  have hdouble : ∀ s : TopFaces g.S g.L,
      d.charts s '' closedBall (0 : Euclidean4) 2 ⊆ χ '' B := by
    intro s
    refine (d.doubleInside s).trans ?_
    apply Set.image_mono
    intro x hx
    exact (((g.selected s.val s.property.1).1) (interior_subset hx)).2
  have hsub : ∀ s : TopFaces g.S g.L,
      d.charts s '' closedBall (0 : Euclidean4) 2 ⊆
        interior (K (n + 3)) \ (K n ∪ ⋃ i, oldDouble i) :=
    fun s => (hdouble s).trans hplace
  refine ⟨hsub, fun s i => ?_⟩
  rw [Set.disjoint_left]
  intro y hy hyi
  exact (hsub s hy).2 (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, hyi⟩))

end DS059CrossBatchHoles

#print axioms DS059CrossBatchHoles.actual_batch_placement_spec
