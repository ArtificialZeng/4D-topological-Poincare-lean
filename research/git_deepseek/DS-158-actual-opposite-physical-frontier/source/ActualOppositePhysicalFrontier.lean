import ActualGlobalProtectedCollar
import CollaredSideRegularClosed

/-!
# The actual opposite physical closed side has the original frontier and compact cut

For the *same* original selected cofinal family `F : CofinalFamily R` and the
*same* original index `n`, put `A = physicalTail F (n+1)` and define the literal
opposite closed side

`oppositePhysicalTail F n = closure (Aᶜ)`.

The supplied actual global protected collar of `A` (`ActualGlobalProtectedCollar`)
is the genuine one-sided collar required by the generic theorem
`CollaredSideRegularClosed.closure_interior_eq` / `opposite_frontier_eq`.  Hence

* `physicalTail_regularClosed` : `closure (interior A) = A`,
* `oppositePhysicalTail_frontier` : `frontier (closure (Aᶜ)) = frontier A`,

and the opposite side is literally the next original compact cut
`exactCompactExhaustion F (n+1)`, with the same union/inter/frontier
decomposition of the ambient `CappedCylinder`.

No collar, regularity, compactness, atlas or exhaustion datum is assumed: the
collar is internally produced on the same `F`, `n` and `A`.  This module does
*not* construct an ambient bicollar, an exterior collar, a global exchange, a
Whitney/DET argument, a product structure, or the Poincaré theorem.
-/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualOppositePhysicalFrontier
open ProperCobordism OriginalCountableMorseDecomposition ActualFinitePhysicalHalfhandleFamily
  ActualPhysicalStageRefinement ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles
  Poincare4D.ActualFrontierClosedCollarData
  Poincare4D.ActualProtectedCollarSupports
  Poincare4D.ActualStrictPhysicalTails
  Poincare4D.ActualGlobalProtectedCollar
  Poincare4D.CollaredSideRegularClosed

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- The two literal zero times agree; they differ only in proof-irrelevant
subtype proofs, so no collar or time transport is assumed. -/
private theorem collarZeroTime_bridge :
    CollaredSideRegularClosed.zeroTime = ConnellyCollarExtraction.zeroTime :=
  Subtype.ext rfl

/-- The supplied protected boundary inclusion is literally the frontier
inclusion, so its ambient value is the original boundary point. -/
private theorem protectedBoundaryInclusion_val (F : CofinalFamily R) (n : ℕ)
    (b : frontier (physicalTail F (n+1))) :
    (protectedBoundaryInclusion F n b : CappedCylinder (U:Set P)) = b.val :=
  frontierInclusion_coe _ b

/-- The literal actual closed side opposite to `physicalTail F (n+1)` inside
the same ambient capped cylinder: the closure of its set complement.  It is not
a reindexed family, a chosen cut, or an assumed collar target. -/
def oppositePhysicalTail (F : CofinalFamily R) (n : ℕ) : Set (CappedCylinder (U:Set P)) :=
  closure ((physicalTail F (n+1))ᶜ)

/-- One actual collar witness supplies both consequences at once: the closed
physical side is regular closed, and its literal opposite closure has exactly
the same frontier.  The collar is the genuine actual global protected collar of
`physicalTail F (n+1)`; nothing about it is assumed. -/
private theorem regularClosed_and_opposite_frontier (F : CofinalFamily R) (n : ℕ) :
    closure (interior (physicalTail F (n+1))) = physicalTail F (n+1) ∧
      frontier (oppositePhysicalTail F n) = frontier (physicalTail F (n+1)) := by
  obtain ⟨c, _hc, hzero, hboundary, _hcontrol, _hbot, _htop⟩ :=
    exists_actual_global_protected_collar F n
  have hzero' : ∀ b : frontier (physicalTail F (n+1)),
      (c (b, CollaredSideRegularClosed.zeroTime) : CappedCylinder (U:Set P)) = b.val := by
    intro b
    have h := congrArg Subtype.val (hzero b)
    rw [← collarZeroTime_bridge] at h
    exact h.trans (protectedBoundaryInclusion_val F n b)
  have hboundary' :
      ∀ q : frontier (physicalTail F (n+1)) × CollaredSideRegularClosed.CollarTime,
        (c q : CappedCylinder (U:Set P)) ∈ frontier (physicalTail F (n+1)) ↔
          (q.2 : ℝ) = 0 := by
    intro q
    have h := hboundary q
    change c q ∈ range (frontierInclusion (physicalTail_closed F (n+1))) ↔
      (q.2 : ℝ) = 0 at h
    rw [ActualFrontierClosedCollarData.frontierInclusion_range] at h
    simpa only [Set.mem_preimage] using h
  exact ⟨CollaredSideRegularClosed.closure_interior_eq (physicalTail_closed F (n+1))
      c hzero' hboundary',
    CollaredSideRegularClosed.opposite_frontier_eq (physicalTail_closed F (n+1))
      c hzero' hboundary'⟩

/-- The actual physical tail is regular closed, internally from its actual
global protected collar.  No compactness, atlas, collar or regularity premise
is added. -/
theorem physicalTail_regularClosed (F : CofinalFamily R) (n : ℕ) :
    closure (interior (physicalTail F (n+1))) = physicalTail F (n+1) :=
  (regularClosed_and_opposite_frontier F n).1

/-- The outside closed side has exactly the original physical frontier, not a
smaller regularization. -/
theorem oppositePhysicalTail_frontier (F : CofinalFamily R) (n : ℕ) :
    frontier (oppositePhysicalTail F n) = frontier (physicalTail F (n+1)) :=
  (regularClosed_and_opposite_frontier F n).2

/-- The opposite side is literally the already supplied original compact cut at
the same original level, with no reindexing or independent exhaustion. -/
theorem oppositePhysicalTail_eq_exactCompactExhaustion (F : CofinalFamily R) (n : ℕ) :
    oppositePhysicalTail F n = exactCompactExhaustion F (n+1) :=
  (exactCompactExhaustion_apply F (n+1)).symm

theorem oppositePhysicalTail_isClosed (F : CofinalFamily R) (n : ℕ) :
    IsClosed (oppositePhysicalTail F n) :=
  isClosed_closure

theorem oppositePhysicalTail_isCompact (F : CofinalFamily R) (n : ℕ) :
    IsCompact (oppositePhysicalTail F n) :=
  physicalTail_compact_complement F (n+1)

/-- The same physical tail and its literal opposite closure exhaust the ambient
capped cylinder. -/
theorem physicalTail_union_oppositePhysicalTail (F : CofinalFamily R) (n : ℕ) :
    physicalTail F (n+1) ∪ oppositePhysicalTail F n = univ := by
  ext x
  constructor
  · intro _; exact mem_univ x
  · intro _
    by_cases hx : x ∈ physicalTail F (n+1)
    · exact Or.inl hx
    · exact Or.inr (subset_closure (by simpa using hx))

/-- The two closed sides meet exactly in the original frontier. -/
theorem physicalTail_inter_oppositePhysicalTail (F : CofinalFamily R) (n : ℕ) :
    physicalTail F (n+1) ∩ oppositePhysicalTail F n = frontier (physicalTail F (n+1)) := by
  ext x
  rw [mem_inter_iff]
  have hop : x ∈ oppositePhysicalTail F n ↔ x ∉ interior (physicalTail F (n+1)) := by
    simp only [oppositePhysicalTail, closure_compl, mem_compl_iff]
  constructor
  · rintro ⟨hxA, hxop⟩
    exact (mem_frontier_iff_notMem_interior hxA).mpr (hop.mp hxop)
  · intro hxfr
    have hxA : x ∈ physicalTail F (n+1) :=
      (physicalTail_closed F (n+1)).frontier_subset hxfr
    exact ⟨hxA, hop.mpr ((mem_frontier_iff_notMem_interior hxA).mp hxfr)⟩

/-- All actual same-side geometric facts, keeping the *same* original `F`, the
*same* original `n`, the *same* actual global protected collar and both literal
physical markers.  The opposite closed side is not assumed: it is the closure of
the complement of the same physical tail, and its frontier and compact cut are
proved.  This is not an ambient bicollar, an exterior collar or a global
exchange. -/
theorem exists_actual_opposite_physical_frontier (F : CofinalFamily R) (n : ℕ) :
    ∃ c : C(frontier (physicalTail F (n+1)) × CollaredSideRegularClosed.CollarTime,
        physicalTail F (n+1)),
      IsOpenEmbedding c ∧
      (∀ b, (c (b, CollaredSideRegularClosed.zeroTime) :
        CappedCylinder (U:Set P)) = b.val) ∧
      (∀ q, (c q : CappedCylinder (U:Set P)) ∈ frontier (physicalTail F (n+1)) ↔
        (q.2 : ℝ) = 0) ∧
      (∀ q, (c q : CappedCylinder (U:Set P)) ∈ actualBand F n) ∧
      (∀ q, (c q : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P)) ↔
        (q.1 : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P))) ∧
      (∀ q, (c q : CappedCylinder (U:Set P)) ∈ range (top (U:Set P)) ↔
        (q.1 : CappedCylinder (U:Set P)) ∈ range (top (U:Set P))) ∧
      closure (interior (physicalTail F (n+1))) = physicalTail F (n+1) ∧
      frontier (oppositePhysicalTail F n) = frontier (physicalTail F (n+1)) ∧
      oppositePhysicalTail F n = exactCompactExhaustion F (n+1) ∧
      IsClosed (oppositePhysicalTail F n) ∧
      IsCompact (oppositePhysicalTail F n) ∧
      physicalTail F (n+1) ∪ oppositePhysicalTail F n = univ ∧
      physicalTail F (n+1) ∩ oppositePhysicalTail F n = frontier (physicalTail F (n+1)) := by
  obtain ⟨c, hc, hzero, hboundary, hcontrol, hbot, htop⟩ :=
    exists_actual_global_protected_collar F n
  have hzero' : ∀ b : frontier (physicalTail F (n+1)),
      (c (b, CollaredSideRegularClosed.zeroTime) : CappedCylinder (U:Set P)) = b.val := by
    intro b
    have h := congrArg Subtype.val (hzero b)
    rw [← collarZeroTime_bridge] at h
    exact h.trans (protectedBoundaryInclusion_val F n b)
  have hboundary' :
      ∀ q : frontier (physicalTail F (n+1)) × CollaredSideRegularClosed.CollarTime,
        (c q : CappedCylinder (U:Set P)) ∈ frontier (physicalTail F (n+1)) ↔
          (q.2 : ℝ) = 0 := by
    intro q
    have h := hboundary q
    change c q ∈ range (frontierInclusion (physicalTail_closed F (n+1))) ↔
      (q.2 : ℝ) = 0 at h
    rw [ActualFrontierClosedCollarData.frontierInclusion_range] at h
    simpa only [Set.mem_preimage] using h
  exact ⟨c, hc, hzero', hboundary', fun q => hcontrol ⟨q, rfl⟩, hbot, htop,
    physicalTail_regularClosed F n, oppositePhysicalTail_frontier F n,
    oppositePhysicalTail_eq_exactCompactExhaustion F n, oppositePhysicalTail_isClosed F n,
    oppositePhysicalTail_isCompact F n, physicalTail_union_oppositePhysicalTail F n,
    physicalTail_inter_oppositePhysicalTail F n⟩

end Poincare4D.ActualOppositePhysicalFrontier
