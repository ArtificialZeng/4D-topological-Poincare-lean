import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Comparing two genuine open coordinate maps on the same nonempty space. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.OpenCoordinateComparison
open Set Topology

variable {S X Y : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
  [Nonempty S]

def comparison (f : S → X) (g : S → Y) (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) : OpenPartialHomeomorph X Y :=
  (hf.toOpenPartialHomeomorph f).symm.trans (hg.toOpenPartialHomeomorph g)

theorem comparison_source (f : S → X) (g : S → Y) (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) : (comparison f g hf hg).source = range f := by
  simp [comparison]

theorem comparison_apply (f : S → X) (g : S → Y) (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (s : S) : comparison f g hf hg (f s) = g s := by
  change (hg.toOpenPartialHomeomorph g) ((hf.toOpenPartialHomeomorph f).symm (f s)) = _
  rw [hf.toOpenPartialHomeomorph_left_inv f]
  rfl

theorem comparison_mem_source (f : S → X) (g : S → Y) (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (s : S) : f s ∈ (comparison f g hf hg).source := by
  rw [comparison_source]
  exact mem_range_self s

end Poincare4D.OpenCoordinateComparison
