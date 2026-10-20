import ActualCountableWholeImages

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCountableHalfhandleLocalFiniteness
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualCofinalFiniteAugmentation OriginalFinitePi0Augmentation

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} (F : CofinalFamily R)

/-- Only finitely many actual branch labels occur below any finite stage bound.
The dependent stage fibres may be empty; no nonempty/count bound is assumed. -/
theorem finite_below_stage (N : ℕ) : {b : BranchIndex F | b.1 < N}.Finite := by
  classical
  let cover : (Σ n : Fin N, StageIndex F n.val) → BranchIndex F :=
    fun b => ⟨b.1.val,b.2⟩
  apply (Set.finite_range cover).subset
  rintro ⟨n,s⟩ hn
  exact ⟨⟨⟨n,hn⟩,s⟩,rfl⟩

/-- Every compact set is disjoint from ALL actual whole images at sufficiently
late stages. The same nested A_n and original compact escape supply the bound. -/
theorem wholeImage_eventually_disjoint_compact
    (K : Set (CappedCylinder (U:Set P))) (hK : IsCompact K) :
    ∃ N : ℕ, ∀ b : BranchIndex F, N ≤ b.1 → Disjoint K (wholeImage F b) := by
  obtain ⟨N,hN⟩ := F.eventually_disjoint_compact K hK
  refine ⟨N,?_⟩
  intro b hb
  apply hN.mono_right
  exact (wholeImage_subset_tail F b).trans (F.antitone_tail hb)

/-- The actual labels of all whole branches meeting ANY compact K form a finite
set. This counts saved branches themselves, not merely distinct image sets. -/
theorem wholeImage_finite_inter_compact
    (K : Set (CappedCylinder (U:Set P))) (hK : IsCompact K) :
    {b : BranchIndex F | (wholeImage F b ∩ K).Nonempty}.Finite := by
  obtain ⟨N,hN⟩ := wholeImage_eventually_disjoint_compact F K hK
  apply (finite_below_stage F N).subset
  intro b hb
  by_contra hlt
  have hNb : N ≤ b.1 := Nat.le_of_not_gt hlt
  obtain ⟨z,hz,hzK⟩ := hb
  exact Set.disjoint_left.mp (hN b hNb) hzK hz

/-- Genuine local finiteness in the SAME literal native capped W. Actual local
compactness gives a compact neighborhood, then the proved compact-intersection
bound supplies the finite set of saved whole branches meeting it. -/
theorem wholeImage_locallyFinite : LocallyFinite (wholeImage F) := by
  let _ : LocallyCompactSpace (CappedCylinder (U:Set P)) :=
    ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  intro x
  obtain ⟨K,hK,hKx⟩ := exists_compact_mem_nhds x
  exact ⟨K,hKx,wholeImage_finite_inter_compact F K hK⟩

end Poincare4D.ActualCountableHalfhandleLocalFiniteness
