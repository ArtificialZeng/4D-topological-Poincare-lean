import H1Band
import ActualClosedCompactComponentDeletion

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1I1
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1
open ActualClosedTailCompactRegion ActualClosedCompactComponentDeletion

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The literal union of compact components of the original closed tail. -/
def deletedSet (R : OriginalRealization U) (k : ℕ) : Set (W U) :=
  originalTail R k \ retainedSet R k

theorem retained_clopen (R : OriginalRealization U) (k : ℕ) :
    IsClopen ((Subtype.val : originalTail R k → W U) ⁻¹' retainedSet R k) := by
  let : LocallyConnectedSpace (W U) :=
    ActualImprovedCompactEndComponents.actual_locallyConnectedSpace
  obtain ⟨D⟩ := ActualRegularTailPush.original_regular_tail_push R k
  exact RetainedClosedComponents.isClopen_preimage_retained
    (A := originalTail R k) (B := {x | R.inputs.level k < R.function x})
    (isClosed_le continuous_const R.data.smooth.continuous)
    (isOpen_lt continuous_const R.data.smooth.continuous)
    (by
      intro x hx
      change R.inputs.level k ≤ R.function x
      exact hx.le) D.deformation D.zero D.positive

theorem deleted_clopen (R : OriginalRealization U) (k : ℕ) :
    IsClopen ((Subtype.val : originalTail R k → W U) ⁻¹' deletedSet R k) := by
  convert (retained_clopen R k).compl using 1
  ext x
  simp [deletedSet]

theorem deleted_closed (R : OriginalRealization U) (k : ℕ) :
    IsClosed (deletedSet R k) := by
  have hA : IsClosed (originalTail R k) :=
    isClosed_le continuous_const R.data.smooth.continuous
  have h := hA.isClosedMap_subtype_val _ (deleted_clopen R k).1
  have he : (Subtype.val : originalTail R k → W U) ''
      ((Subtype.val : originalTail R k → W U) ⁻¹' deletedSet R k) = deletedSet R k := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hx.1⟩, hx, rfl⟩
  rwa [he] at h

theorem deleted_compact (R : OriginalRealization U) (k : ℕ) :
    IsCompact (deletedSet R k) :=
  (isCompact_closure_retained_compl R k).of_isClosed_subset (deleted_closed R k)
    (fun _ hx => subset_closure hx.2)

theorem deleted_disjoint (R : OriginalRealization U) (k : ℕ) :
    Disjoint (retainedSet R k) (deletedSet R k) := by
  exact disjoint_left.mpr (fun _ hx hy => hy.2 hx)

theorem retained_eq_diff (R : OriginalRealization U) (k : ℕ) :
    retainedSet R k = originalTail R k \ deletedSet R k := by
  ext x
  constructor
  · intro hx; exact ⟨hx.1, fun h => h.2 hx⟩
  · rintro ⟨hx, hn⟩
    by_contra h; exact hn ⟨hx, h⟩

theorem retained_closed (R : OriginalRealization U) (k : ℕ) :
    IsClosed (retainedSet R k) := (original_retention_topology R k).1

theorem retained_inv1 (R : OriginalRealization U) (k : ℕ) :
    Inv1 (retainedSet R k) := by
  intro x hc
  apply retained_component_noncompact R k x.val x.property
  rw [connectedComponentIn_eq_image x.property]
  exact hc.image continuous_subtype_val

theorem retained_invUpTo_one (R : OriginalRealization U) (k n : ℕ) :
    InvUpTo 1 n (retainedSet R k) := by
  exact ⟨fun _ => retained_inv1 R k, by omega, by omega, by omega, by omega⟩

/-- Every component of the original closed tail is clopen in that tail. -/
theorem component_clopen (R : OriginalRealization U) (k : ℕ) (x : originalTail R k) :
    IsClopen (connectedComponent x) := by
  let : LocallyConnectedSpace (W U) :=
    ActualImprovedCompactEndComponents.actual_locallyConnectedSpace
  obtain ⟨D⟩ := ActualRegularTailPush.original_regular_tail_push R k
  exact InstantPushClopenLocus.isClopen_component_of_instant_push
    (A := originalTail R k) (B := {x | R.inputs.level k < R.function x})
    (isClosed_le continuous_const R.data.smooth.continuous)
    (isOpen_lt continuous_const R.data.smooth.continuous)
    (by intro y hy; change R.inputs.level k ≤ R.function y; exact hy.le)
    D.deformation D.zero D.positive x

/-- Finitely many representatives account for every compact component of the
original closed tail; the representatives themselves lie in compact components. -/
theorem finite_compact_components (R : OriginalRealization U) (k : ℕ) :
    ∃ s : Finset (originalTail R k),
      (∀ x ∈ s, IsCompact (connectedComponentIn (originalTail R k) x.val)) ∧
      ∀ x : originalTail R k,
        IsCompact (connectedComponentIn (originalTail R k) x.val) →
        ∃ y ∈ s, connectedComponent x = connectedComponent y := by
  classical
  let C : Set (originalTail R k) := Subtype.val ⁻¹' deletedSet R k
  have hA : IsClosed (originalTail R k) :=
    isClosed_le continuous_const R.data.smooth.continuous
  have hC : IsCompact C := hA.isClosedEmbedding_subtypeVal.isCompact_preimage
    (deleted_compact R k)
  have hcover : C ⊆ ⋃ x ∈ C, connectedComponent x := by
    intro x hx
    exact mem_iUnion_of_mem x (mem_iUnion_of_mem hx mem_connectedComponent)
  obtain ⟨S, hSC, hSfin, hScov⟩ := hC.elim_finite_subcover_image
    (b := C) (c := fun x => connectedComponent x)
    (fun x _ => (component_clopen R k x).2) hcover
  refine ⟨hSfin.toFinset, ?_, ?_⟩
  · intro x hx
    have hxC : x ∈ C := hSC (by simpa only [Set.Finite.mem_toFinset] using hx)
    by_contra hn
    exact hxC.2 ⟨x.property, hn⟩
  · intro x hx
    have hxC : x ∈ C := ⟨x.property, fun hr => hr.2 hx⟩
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hScov hxC)
    obtain ⟨hyS, hxy⟩ := mem_iUnion.mp hy
    exact ⟨y, by simpa only [Set.Finite.mem_toFinset] using hyS,
      (connectedComponent_eq hxy).symm⟩

/-- A retained tail contains a sufficiently deep original tail. -/
theorem retained_deep (R : OriginalRealization U) (k hi : ℕ) :
    ∃ b, hi ≤ b ∧ originalTail R b ⊆ retainedSet R k := by
  obtain ⟨m, hm⟩ := R.exhaustion.exists_superset_of_isCompact
    (isCompact_closure_retained_compl R k)
  refine ⟨max hi (m+1), le_max_left _ _, ?_⟩
  intro x hx
  by_contra hn
  have hmem := hm (subset_closure hn)
  have hf := (mem_exhaustion R m x).mp hmem
  have hlt := level_strictMono R (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right hi (m+1)))
  have hx' : R.inputs.level (max hi (m+1)) ≤ R.function x := hx
  exact (not_lt_of_ge (hx'.trans hf)) hlt

/-- The given compact exhaustion supplies precisely the instance needed for cutoffs. -/
theorem sigmaCompact (R : OriginalRealization U) : SigmaCompactSpace (W U) := by
  apply SigmaCompactSpace_iff_exists_compact_covering.mpr
  exact ⟨R.exhaustion, R.exhaustion.isCompact, R.exhaustion.iUnion_eq⟩

end Poincare4D.H1I1
