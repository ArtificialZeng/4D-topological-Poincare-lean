import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Locally finite compact collar supports

Let `X` be a locally compact Hausdorff space and let `A : ℕ → Set X` be a
strictly nested sequence of closed sets whose strict predecessor relation is
`A (n + 1) ⊆ interior (A n)`, whose outgoing complements have compact
closures, and which escapes every compact set.  The collar band at level `n`
is

`band A n = interior (A n) \ A (n + 2)`.

This file proves the elementary support facts used for Freedman's locally
finite collar step (Freedman 1982, pp. 440--441): each band is open and lies
in the outer level; its closed neighbour boundary lies in it; its closure is
compact; distant bands are disjoint; even and odd bands are pairwise disjoint;
and the bands and their closures form a locally finite family.  No manifold,
collar, or locally finite family assumption is made.

The frontier statement covers `frontier (A (n + 1))`, i.e. the paper's levels
with `n > 0`.  It does not assert anything about `frontier (A 0)`.  No global
collar, compact support, or relative exchange is assumed or concluded.
-/

set_option linter.unusedSectionVars false

namespace Poincare4D.LocalFiniteCollarSupports

open Set Function Filter

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
variable {A : ℕ → Set X}

/-- The open collar band between level `n` and level `n + 2`. -/
def band (A : ℕ → Set X) (n : ℕ) : Set X :=
  interior (A n) \ A (n + 2)

/-- A collar band is contained in its outer level. -/
theorem band_subset_outer (n : ℕ) : band A n ⊆ A n := by
  intro x hx
  exact interior_subset hx.1

/-- A collar band avoids the next-but-one level. -/
theorem band_avoids_inner (n : ℕ) : Disjoint (band A n) (A (n + 2)) := by
  rw [Set.disjoint_left]
  intro x hx
  exact hx.2

/-- A collar band is open when every level is closed. -/
theorem band_isOpen (hclosed : ∀ n, IsClosed (A n)) (n : ℕ) : IsOpen (band A n) :=
  isOpen_interior.sdiff (hclosed (n + 2))

/-- The frontier of the next level lies in the collar band. -/
theorem frontier_next_subset_band (hclosed : ∀ n, IsClosed (A n))
    (hstrict : ∀ n, A (n + 1) ⊆ interior (A n)) (n : ℕ) :
    frontier (A (n + 1)) ⊆ band A n := by
  intro x hx
  rw [frontier, Set.mem_sdiff] at hx
  have hxcl : x ∈ closure (A (n + 1)) := hx.1
  have hxnot : x ∉ interior (A (n + 1)) := hx.2
  have hxAn : x ∈ A (n + 1) := by
    rw [(hclosed (n + 1)).closure_eq] at hxcl
    exact hxcl
  refine ⟨hstrict n hxAn, ?_⟩
  intro hx2
  exact hxnot (hstrict (n + 1) hx2)

/-- The closure of a collar band is compact. -/
theorem closure_band_isCompact
    (hcompact : ∀ n, IsCompact (closure ((A n)ᶜ))) (n : ℕ) :
    IsCompact (closure (band A n)) := by
  refine (hcompact (n + 2)).of_isClosed_subset isClosed_closure ?_
  refine closure_mono ?_
  intro x hx
  exact hx.2

/-- Strict nesting gives antitonicity of the levels. -/
theorem antitone_A (hstrict : ∀ n, A (n + 1) ⊆ interior (A n)) : Antitone A :=
  antitone_nat_of_succ_le fun n => (hstrict n).trans interior_subset

/-- Collar bands whose indices differ by at least two are disjoint. -/
theorem distant_bands_disjoint (hstrict : ∀ n, A (n + 1) ⊆ interior (A n))
    {m n : ℕ} (hmn : m + 2 ≤ n) : Disjoint (band A m) (band A n) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  have hAnti : Antitone A := antitone_A hstrict
  have hAn : A n ⊆ A (m + 2) := hAnti hmn
  exact hxm.2 (hAn (band_subset_outer n hxn))

/-- Even-indexed collar bands are pairwise disjoint. -/
theorem even_bands_pairwise_disjoint
    (hstrict : ∀ n, A (n + 1) ⊆ interior (A n)) :
    Pairwise (fun i j : ℕ => Disjoint (band A (2 * i)) (band A (2 * j))) := by
  change Pairwise (Disjoint on fun i : ℕ => band A (2 * i))
  rw [pairwise_disjoint_on]
  intro i j hij
  have h : 2 * i + 2 ≤ 2 * j := by omega
  exact distant_bands_disjoint hstrict h

/-- Odd-indexed collar bands are pairwise disjoint. -/
theorem odd_bands_pairwise_disjoint
    (hstrict : ∀ n, A (n + 1) ⊆ interior (A n)) :
    Pairwise (fun i j : ℕ => Disjoint (band A (2 * i + 1)) (band A (2 * j + 1))) := by
  change Pairwise (Disjoint on fun i : ℕ => band A (2 * i + 1))
  rw [pairwise_disjoint_on]
  intro i j hij
  have h : 2 * i + 1 + 2 ≤ 2 * j + 1 := by omega
  exact distant_bands_disjoint hstrict h

/-- The closures of the collar bands form a locally finite family. -/
theorem locallyFinite_closure_bands (hclosed : ∀ n, IsClosed (A n))
    (hstrict : ∀ n, A (n + 1) ⊆ interior (A n))
    (hescape : ∀ K : Set X, IsCompact K → ∃ n, Disjoint K (A n)) :
    LocallyFinite (fun n => closure (band A n)) := by
  intro x
  rcases local_compact_nhds (x := x) (n := univ) univ_mem with ⟨K, hKx, -, hK⟩
  rcases hescape K hK with ⟨n, hn⟩
  rcases mem_nhds_iff.mp hKx with ⟨U, hUK, hUopen, hxU⟩
  refine ⟨U, hUopen.mem_nhds hxU, ?_⟩
  refine (Set.finite_Iio n).subset ?_
  intro m hm
  by_contra hmn
  have hmn' : n ≤ m := Nat.le_of_not_lt (by simpa using hmn)
  rcases hm with ⟨y, hyclosure, hyU⟩
  have hAnti : Antitone A := antitone_A hstrict
  have hyA : y ∈ A m :=
    ((hclosed m).closure_subset_iff.mpr (band_subset_outer m)) hyclosure
  have hyAn : y ∈ A n := hAnti hmn' hyA
  exact Set.disjoint_left.mp hn (hUK hyU) hyAn

/-- The open collar bands themselves form a locally finite family. -/
theorem locallyFinite_bands (hclosed : ∀ n, IsClosed (A n))
    (hstrict : ∀ n, A (n + 1) ⊆ interior (A n))
    (hescape : ∀ K : Set X, IsCompact K → ∃ n, Disjoint K (A n)) :
    LocallyFinite (band A) :=
  (locallyFinite_closure_bands hclosed hstrict hescape).subset fun _ => subset_closure

/-- The complete elementary collar-support package for a strict closed tail
system: openness, outer containment, avoidance of the next-but-one level,
frontier containment, compact closures, distant disjointness, the two parity
families, and local finiteness of the open bands and of their closures. -/
theorem collar_support_facts (hclosed : ∀ n, IsClosed (A n))
    (hstrict : ∀ n, A (n + 1) ⊆ interior (A n))
    (hcompact : ∀ n, IsCompact (closure ((A n)ᶜ)))
    (hescape : ∀ K : Set X, IsCompact K → ∃ n, Disjoint K (A n)) :
    (∀ n, IsOpen (band A n)) ∧
    (∀ n, band A n ⊆ A n) ∧
    (∀ n, Disjoint (band A n) (A (n + 2))) ∧
    (∀ n, frontier (A (n + 1)) ⊆ band A n) ∧
    (∀ n, IsCompact (closure (band A n))) ∧
    (∀ m n, m + 2 ≤ n → Disjoint (band A m) (band A n)) ∧
    Pairwise (fun i j : ℕ => Disjoint (band A (2 * i)) (band A (2 * j))) ∧
    Pairwise (fun i j : ℕ => Disjoint (band A (2 * i + 1)) (band A (2 * j + 1))) ∧
    LocallyFinite (band A) ∧
    LocallyFinite (fun n => closure (band A n)) :=
  ⟨fun n => band_isOpen hclosed n,
   fun n => band_subset_outer n,
   fun n => band_avoids_inner n,
   fun n => frontier_next_subset_band hclosed hstrict n,
   fun n => closure_band_isCompact hcompact n,
   fun _ _ hmn => distant_bands_disjoint hstrict hmn,
   even_bands_pairwise_disjoint hstrict,
   odd_bands_pairwise_disjoint hstrict,
   locallyFinite_bands hclosed hstrict hescape,
   locallyFinite_closure_bands hclosed hstrict hescape⟩

end Poincare4D.LocalFiniteCollarSupports
