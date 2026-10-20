import ActualStrictPhysicalTails
import LocalFiniteCollarSupports
import OriginalCompactEndControl

/-!
# Actual protected collar supports on the original physical tails

This module specializes the generic locally finite collar supports of
`LocalFiniteCollarSupports` to the actual physical tails
`physicalTail F n` of the *same* original selected cofinal family
`F : CofinalFamily R`, using the genuine geometric input of the imported
original physical-tail API and the new strict-interior theorem of the root
module `ActualStrictPhysicalTails`:

* `physicalTail_closed F` (the actual physical stage is closed),
* `physicalTail_next_subset_interior F`
  (the next actual physical tail lies in the interior of the previous one),
* `physicalTail_compact_complement F`
  (the closure of the complement of each actual tail is compact),
* `physicalTail_escapes_compact F`
  (every compact set avoids some actual physical tail).

No additional thinning `f`, no replacement family and no independent
exhaustion are introduced.  The band at original level `n` is

`actualBand F n = interior (physicalTail F n) \ physicalTail F (n + 2)`.

Every assertion below concerns only these actual sets.  In particular the
frontier statement starts at `n + 1` (the paper's levels `n > 0`); it makes no
claim about `frontier (physicalTail F 0)`.  No shell manifold structure, no
collar homeomorphism, no relative exchange or rounding is asserted.  These
are the actual support neighborhoods into which the independently compiled
local collar maps of the root assembly will land.

The local compactness of the literal capped cylinder is supplied internally
from `ActualImprovedCompactEndComponents.actual_locallyCompactSpace`; the
terminal theorem imposes no `LocallyCompactSpace` hypothesis on `R` or on the
final ambient space.

Reference: M. H. Freedman, *The topology of four-dimensional manifolds*,
J. Differential Geom. 17 (1982), 357--453, protected staged modifications
pp. 440--441.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualProtectedCollarSupports

open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles
  ActualOpenHalfhandleFootPairChart ActualPhysicalForestConnectivity
  Poincare4D.ActualStrictPhysicalTails
  Poincare4D.LocalFiniteCollarSupports

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- The actual protected collar band of the same selected physical-tail
family at the original level `n`: the open `n`-collar minus the next-but-one
actual physical tail.  Local compactness of the literal capped cylinder is
supplied by the original capped open model, not assumed on `R`. -/
def actualBand (F : CofinalFamily R) (n : ℕ) :
    Set (CappedCylinder (U:Set P)) :=
  letI : LocallyCompactSpace (CappedCylinder (U:Set P)) :=
    ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  LocalFiniteCollarSupports.band (physicalTail F) n

/-- Exact defining formula of the actual protected band; it is literally the
generic band of the actual physical tails, not a new independent family. -/
theorem actualBand_eq (F : CofinalFamily R) (n : ℕ) :
    actualBand F n = interior (physicalTail F n) \ physicalTail F (n + 2) :=
  rfl

/-- Each actual protected band is open, using exactly actual physical
closedness. -/
theorem actualBand_isOpen (F : CofinalFamily R) (n : ℕ) :
    IsOpen (actualBand F n) := by
  letI : LocallyCompactSpace (CappedCylinder (U:Set P)) :=
    ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  exact LocalFiniteCollarSupports.band_isOpen (physicalTail_closed F) n

/-- Each actual protected band lies in its outer actual physical tail. -/
theorem actualBand_subset_outer (F : CofinalFamily R) (n : ℕ) :
    actualBand F n ⊆ physicalTail F n := by
  letI : LocallyCompactSpace (CappedCylinder (U:Set P)) :=
    ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  exact LocalFiniteCollarSupports.band_subset_outer n

/-- Each actual protected band avoids the actual physical tail two levels
deeper; no weaker displacement or abstract collar is substituted. -/
theorem actualBand_avoids_deep (F : CofinalFamily R) (n : ℕ) :
    Disjoint (actualBand F n) (physicalTail F (n + 2)) := by
  letI : LocallyCompactSpace (CappedCylinder (U:Set P)) :=
    ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  exact LocalFiniteCollarSupports.band_avoids_inner n

/-- The actual new physical frontier at level `n + 1` is covered by the
actual protected band at the preceding original level `n`.  The paper's
levels `n > 0` are exactly these `n + 1`; level `0` is not claimed. -/
theorem physicalFrontier_next_subset_actualBand (F : CofinalFamily R) (n : ℕ) :
    frontier (physicalTail F (n + 1)) ⊆ actualBand F n := by
  letI : LocallyCompactSpace (CappedCylinder (U:Set P)) :=
    ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  exact LocalFiniteCollarSupports.frontier_next_subset_band
    (physicalTail_closed F) (physicalTail_next_subset_interior F) n

/-- The closure of each actual protected band is compact, using exactly the
actual compact complement closures. -/
theorem actualBand_compact_closure (F : CofinalFamily R) (n : ℕ) :
    IsCompact (closure (actualBand F n)) := by
  letI : LocallyCompactSpace (CappedCylinder (U:Set P)) :=
    ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  exact LocalFiniteCollarSupports.closure_band_isCompact
    (physicalTail_compact_complement F) n

/-- Actual bands whose original indices differ by at least two are disjoint,
using exactly the strict interior nesting of the same physical tails. -/
theorem distant_actualBands_disjoint (F : CofinalFamily R) {m n : ℕ}
    (hmn : m + 2 ≤ n) : Disjoint (actualBand F m) (actualBand F n) := by
  letI : LocallyCompactSpace (CappedCylinder (U:Set P)) :=
    ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  exact LocalFiniteCollarSupports.distant_bands_disjoint
    (physicalTail_next_subset_interior F) hmn

/-- The even-indexed actual protected bands are pairwise disjoint. -/
theorem even_actualBands_pairwise_disjoint (F : CofinalFamily R) :
    Pairwise (fun i j : ℕ => Disjoint (actualBand F (2 * i)) (actualBand F (2 * j))) := by
  letI : LocallyCompactSpace (CappedCylinder (U:Set P)) :=
    ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  exact LocalFiniteCollarSupports.even_bands_pairwise_disjoint
    (physicalTail_next_subset_interior F)

/-- The odd-indexed actual protected bands are pairwise disjoint. -/
theorem odd_actualBands_pairwise_disjoint (F : CofinalFamily R) :
    Pairwise
      (fun i j : ℕ => Disjoint (actualBand F (2 * i + 1)) (actualBand F (2 * j + 1))) := by
  letI : LocallyCompactSpace (CappedCylinder (U:Set P)) :=
    ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  exact LocalFiniteCollarSupports.odd_bands_pairwise_disjoint
    (physicalTail_next_subset_interior F)

/-- The closures of the actual protected bands form a locally finite family,
using the actual escape of every compact set from the same physical tails. -/
theorem locallyFinite_actualBand_closures (F : CofinalFamily R) :
    LocallyFinite (fun n => closure (actualBand F n)) := by
  letI : LocallyCompactSpace (CappedCylinder (U:Set P)) :=
    ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  exact LocalFiniteCollarSupports.locallyFinite_closure_bands
    (physicalTail_closed F) (physicalTail_next_subset_interior F)
    (physicalTail_escapes_compact F)

/-- The actual protected bands themselves form a locally finite family, using
the actual compact escape of the same physical tails. -/
theorem locallyFinite_actualBands (F : CofinalFamily R) :
    LocallyFinite (fun n => actualBand F n) := by
  letI : LocallyCompactSpace (CappedCylinder (U:Set P)) :=
    ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  exact LocalFiniteCollarSupports.locallyFinite_bands
    (physicalTail_closed F) (physicalTail_next_subset_interior F)
    (physicalTail_escapes_compact F)

/-- **Terminal.**  From the ONE original realization `R` alone: the same
already selected `CofinalFamily R`, its literal exact compact exhaustion
`E n = closure ((physicalTail F n)ᶜ)` at every original index, the strict
actual interior nesting, the actual protected band package on the original
indices (compact frontier included from level `n + 1` on), local finiteness of
the closed bands, gap-two disjointness, and the two original end
component-kernel controls together with the actual proper relative collapse
of each physical stage.  No independent desired support, arbitrary
exhaustion, locally finite family, thinning `f` or extra terminal hypothesis
is chosen. -/
theorem exists_original_protected_collar_supports (R : OriginalRealization U) :
    ∃ F : CofinalFamily R, ∃ E : CompactExhaustion (CappedCylinder (U:Set P)),
      (∀ n, E n = closure ((physicalTail F n)ᶜ)) ∧
      (∀ n, physicalTail F (n + 1) ⊆ interior (physicalTail F n)) ∧
      (∀ n, IsCompact (frontier (physicalTail F (n + 1))) ∧
        IsOpen (actualBand F n) ∧
        frontier (physicalTail F (n + 1)) ⊆ actualBand F n ∧
        IsCompact (closure (actualBand F n)) ∧
        actualBand F n ⊆ physicalTail F n ∧
        Disjoint (actualBand F n) (physicalTail F (n + 2))) ∧
      LocallyFinite (fun n => closure (actualBand F n)) ∧
      (∀ m n, m + 2 ≤ n → Disjoint (actualBand F m) (actualBand F n)) ∧
      (∀ n, OneStepKernelControl F (bottom (U:Set P)) n ∧
        OneStepKernelControl F (top (U:Set P)) n ∧
        CompactProperCollapseControl F n) := by
  obtain ⟨F⟩ := exists_cofinal_family R
  refine ⟨F, exactCompactExhaustion F, exactCompactExhaustion_apply F,
    physicalTail_next_subset_interior F, ?_,
    locallyFinite_actualBand_closures F,
    fun m n hmn => distant_actualBands_disjoint F hmn, ?_⟩
  · intro n
    exact ⟨physicalFrontier_isCompact F (n + 1), actualBand_isOpen F n,
      physicalFrontier_next_subset_actualBand F n, actualBand_compact_closure F n,
      actualBand_subset_outer F n, actualBand_avoids_deep F n⟩
  · intro n
    exact ⟨bottom_one_step_kernel F n, top_one_step_kernel F n,
      physical_compact_proper_collapse F n⟩

end Poincare4D.ActualProtectedCollarSupports
