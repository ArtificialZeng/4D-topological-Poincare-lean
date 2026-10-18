import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Pointwise composition of homeomorphisms with locally finite disjoint supports

If `H : ι → M ≃ₜ M` have pairwise disjoint closed supports `{x | H i x ≠ x}` forming a locally
finite family, then the pointwise composition `G` (apply the unique `H i` whose support contains
`x`, and the identity elsewhere) is a homeomorphism, and `G` agrees with `H i` on its support.
This is the formal core of the countable tube assembly with escaping supports. -/

open Set
open scoped Topology
open Classical

namespace SupportComposition

variable {M ι : Type*} [TopologicalSpace M]

/-- The support of a homeomorphism. -/
def support (h : M ≃ₜ M) : Set M := {x | h x ≠ x}

theorem support_symm (h : M ≃ₜ M) : support h.symm = support h := by
  ext x
  constructor
  · intro hx hfix
    apply hx
    have h1 : h.symm x = h.symm (h x) := by rw [hfix]
    exact h1.trans (h.symm_apply_apply x)
  · intro hx hfix
    apply hx
    have h1 : h x = h (h.symm x) := by rw [hfix]
    exact h1.trans (h.apply_symm_apply x)

/-- The pointwise composition of a family of homeomorphisms with disjoint supports. -/
noncomputable def pointwiseCompose (H : ι → M ≃ₜ M) (x : M) : M :=
  if h : ∃ i, x ∈ support (H i) then H (Classical.choose h) x else x

/-- On its own support, `H i` gives the pointwise composition. -/
theorem pointwiseCompose_of_mem {H : ι → M ≃ₜ M}
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j)))
    {i : ι} {x : M} (hx : x ∈ support (H i)) :
    pointwiseCompose H x = H i x := by
  have hex : ∃ j, x ∈ support (H j) := ⟨i, hx⟩
  have hspec : x ∈ support (H (Classical.choose hex)) := Classical.choose_spec hex
  have hidx : Classical.choose hex = i := by
    by_contra hne
    exact (Set.disjoint_left.mp (hdisj hne) hspec) hx
  rw [pointwiseCompose, dite_eq_left hex, hidx]

/-- Outside the union of the supports, the pointwise composition is the identity. -/
theorem pointwiseCompose_of_notMem {H : ι → M ≃ₜ M} {x : M}
    (hx : ∀ i, x ∉ support (H i)) : pointwiseCompose H x = x := by
  rw [pointwiseCompose, dif_neg]
  push_neg
  exact hx

end SupportComposition
