import CofinalPhysicalHalfhandles
import ActualRetainedNeighborhood

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualStrictPhysicalTails
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles
  ActualOpenHalfhandleFootPairChart ActualPhysicalForestConnectivity
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- The original buffered regular levels are genuinely strictly increasing. -/
theorem original_levels_strict (R : OriginalRealization U) : StrictMono R.inputs.level :=
  strictMono_nat_of_lt_succ (fun n => (R.inputs.lower n).trans (R.inputs.upper n))

/-- Real strict retention neighborhoods; raw superlevels are used only in the
actual open retention neighborhood supplied by the original component deletion. -/
theorem retained_subset_interior_retained {m n : ℕ} (hmn : m<n) :
    retainedSet R n ⊆ interior (retainedSet R m) := by
  obtain ⟨V,hV,hretV,hactual⟩ := exists_actual_retention_neighborhood R m
  let O : Set (CappedCylinder (U:Set P)) := V ∩ {x | R.inputs.level m < R.function x}
  have hO : IsOpen O := hV.inter (isOpen_lt continuous_const R.data.smooth.continuous)
  have hsub : O ⊆ retainedSet R m := by
    intro x hx
    exact (hactual x hx.1).mpr hx.2.le
  intro x hx
  exact interior_maximal hsub hO
    ⟨hretV (original_retained_stage_antitone R hmn.le hx),
      (original_levels_strict R hmn).trans_le hx.1⟩

variable (F : CofinalFamily R)

/-- SAME physical stages are nested in INTERIORS; no arbitrary thinning. -/
theorem physicalTail_next_subset_interior (n : ℕ) :
    physicalTail F (n+1) ⊆ interior (physicalTail F n) :=
  (physicalTail_subset_lower F (n+1)).trans
    ((retained_subset_interior_retained (R:=R) (F.interleaved n).2).trans
      (interior_mono (middle_subset_physicalTail F n)))

/-- The true original deep stage is protected away from the NEW frontier. -/
theorem deep_retained_subset_interior (n : ℕ) :
    retainedSet R (F.j (n+1)) ⊆ interior (physicalTail F n) :=
  (retained_subset_interior_retained (R:=R) (F.interleaved n).2).trans
    (interior_mono (middle_subset_physicalTail F n))

def compactCut (n : ℕ) : Set (CappedCylinder (U:Set P)) :=
  closure ((physicalTail F n)ᶜ)

theorem compactCut_isCompact (n : ℕ) : IsCompact (compactCut F n) :=
  physicalTail_compact_complement F n

/-- Strict nesting supplies the exact cut exhaustion at EVERY original n. -/
theorem compactCut_subset_interior_succ (n : ℕ) :
    compactCut F n ⊆ interior (compactCut F (n+1)) := by
  have hsub : compactCut F n ⊆ (physicalTail F (n+1))ᶜ := by
    intro x hx hnext
    have hout : x ∉ interior (physicalTail F n) := by
      simpa only [compactCut,closure_compl,Set.mem_compl_iff] using hx
    exact hout (physicalTail_next_subset_interior F n hnext)
  exact hsub.trans (interior_maximal subset_closure (physicalTail_closed F (n+1)).isOpen_compl)

theorem compactCut_iUnion_eq : (⋃ n : ℕ, compactCut F n)=univ := by
  apply eq_univ_iff_forall.mpr
  intro x
  obtain ⟨n,hn⟩ := physicalTail_escapes_compact F {x} (isCompact_singleton)
  exact mem_iUnion.mpr ⟨n,subset_closure (show x ∉ physicalTail F n from
    fun hx => Set.disjoint_left.mp hn (by simp) hx)⟩

/-- No reindexing or independent exhaustion: literally closure(tail_n complement). -/
def exactCompactExhaustion : CompactExhaustion (CappedCylinder (U:Set P)) where
  toFun := compactCut F
  isCompact' := compactCut_isCompact F
  subset_interior_succ' := compactCut_subset_interior_succ F
  iUnion_eq' := compactCut_iUnion_eq F

theorem exactCompactExhaustion_apply (n : ℕ) :
    exactCompactExhaustion F n = closure ((physicalTail F n)ᶜ) := rfl

/-- The actual new frontier is compact, not the noncompact retained tail. -/
theorem physicalFrontier_isCompact (n : ℕ) : IsCompact (frontier (physicalTail F n)) :=
  (compactCut_isCompact F n).of_isClosed_subset isClosed_frontier (by
    intro x hx
    simpa only [compactCut,closure_compl,Set.mem_compl_iff] using hx.2)

theorem physicalFrontier_disjoint_deep (n : ℕ) :
    Disjoint (frontier (physicalTail F n)) (retainedSet R (F.j (n+1))) := by
  apply Set.disjoint_left.mpr
  intro x hx hd
  exact hx.2 (deep_retained_subset_interior F n hd)

theorem physicalFrontier_disjoint_next (n : ℕ) :
    Disjoint (frontier (physicalTail F n)) (physicalTail F (n+1)) := by
  apply Set.disjoint_left.mpr
  intro x hx hn
  exact hx.2 (physicalTail_next_subset_interior F n hn)

/-- Original R-only output keeps all original indices, component kernels and
canonical NEW-family proper collapses; no collar/exchange/product input. -/
theorem exists_original_strict_physical_exhaustion (R : OriginalRealization U) :
    ∃ F : CofinalFamily R, ∃ E : CompactExhaustion (CappedCylinder (U:Set P)),
      (∀n, E n=closure ((physicalTail F n)ᶜ)) ∧
      (∀n, physicalTail F (n+1) ⊆ interior (physicalTail F n)) ∧
      (∀n, IsCompact (frontier (physicalTail F n)) ∧
        Disjoint (frontier (physicalTail F n)) (retainedSet R (F.j (n+1)))) ∧
      ∀n, OneStepKernelControl F (bottom (U:Set P)) n ∧
        OneStepKernelControl F (top (U:Set P)) n ∧ CompactProperCollapseControl F n := by
  obtain ⟨F⟩ := exists_cofinal_family R
  exact ⟨F,exactCompactExhaustion F,exactCompactExhaustion_apply F,
    physicalTail_next_subset_interior F,
    fun n => ⟨physicalFrontier_isCompact F n,physicalFrontier_disjoint_deep F n⟩,
    fun n => ⟨bottom_one_step_kernel F n,top_one_step_kernel F n,
      physical_compact_proper_collapse F n⟩⟩

end Poincare4D.ActualStrictPhysicalTails
