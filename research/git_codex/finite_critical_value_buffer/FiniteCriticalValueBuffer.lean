import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Basic

/-!
# A regular right-hand buffer for locally finite real critical values

The only finiteness assumption is on the original closed interval. The forbidden
set may be infinite outside it, and its right endpoint is allowed to be forbidden.
For the actual countable Morse supplier, the set is the union of the critical
values of the original interior and both original boundary restrictions.
-/

namespace Poincare4D.FiniteCriticalValueBuffer

open Set
open scoped Topology

/-- A non-forbidden left endpoint of an interval containing only finitely many
forbidden values has a strictly smaller nontrivial closed right-hand buffer
which avoids the entire forbidden set. -/
theorem exists_right_buffer {B : Set ℝ} {a b : ℝ} (hab : a < b)
    (hfin : (B ∩ Set.Icc a b).Finite) (ha : a ∉ B) :
    ∃ s : ℝ, a < s ∧ s < b ∧ Disjoint (Set.Icc a s) B := by
  have ha' : a ∈ (B ∩ Set.Icc a b)ᶜ := by
    exact fun h => ha h.1
  obtain ⟨l, u, halu, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hfin.isClosed.isOpen_compl.mem_nhds ha')
  obtain ⟨s, has, hs⟩ := exists_between (lt_min hab halu.2)
  have hsb : s < b := hs.trans_le (min_le_left b u)
  have hsu : s < u := hs.trans_le (min_le_right b u)
  refine ⟨s, has, hsb, Set.disjoint_left.mpr ?_⟩
  intro t hts htB
  exact (hsub ⟨halu.1.trans_le hts.1, hts.2.trans_lt hsu⟩)
    ⟨htB, hts.1, hts.2.trans (le_of_lt hsb)⟩

end Poincare4D.FiniteCriticalValueBuffer
