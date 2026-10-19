import Poincare4D.FiniteShrinking
import Mathlib.Topology.Compactness.SigmaCompact

/-!
The diameter filtration of singular values used in the infinite shrinking
argument. Compactness of the large-fiber sets is proved, not assumed.
-/

namespace Poincare4D

open Set Metric

/-- Values whose fibers contain two points at least `δ` apart. -/
def LargeFiberValues {X Y : Type*} [MetricSpace X] (f : X → Y) (δ : ℝ) : Set Y :=
  {y | ∃ x x', f x = y ∧ f x' = y ∧ δ ≤ dist x x'}

theorem isCompact_largeFiberValues
    {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y}
    (hf : Continuous f) (δ : ℝ) : IsCompact (LargeFiberValues f δ) := by
  let C : Set (X × X) := {p | f p.1 = f p.2 ∧ δ ≤ dist p.1 p.2}
  have hC : IsCompact C :=
    ((isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)).inter
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd))).isCompact
  have heq : (fun p : X × X => f p.1) '' C = LargeFiberValues f δ := by
    ext y
    constructor
    · rintro ⟨⟨x, x'⟩, ⟨hxx', hd⟩, hxy⟩
      exact ⟨x, x', hxy, hxx'.symm.trans hxy, hd⟩
    · rintro ⟨x, x', hx, hx', hd⟩
      exact ⟨(x, x'), ⟨hx.trans hx'.symm, hd⟩, hx⟩
  rw [← heq]
  exact hC.image (hf.comp continuous_fst)

theorem largeFiberValues_subset_singularValues
    {X Y : Type*} [MetricSpace X] {f : X → Y} {δ : ℝ} (hδ : 0 < δ) :
    LargeFiberValues f δ ⊆ SingularValues f := by
  rintro y ⟨x, x', hx, hx', hd⟩
  refine ⟨x, x', ?_, hx, hx'⟩
  intro heq
  simp only [heq, dist_self] at hd
  exact (not_le_of_gt hδ) hd

theorem singularValues_eq_iUnion_largeFiberValues
    {X Y : Type*} [MetricSpace X] (f : X → Y) :
    SingularValues f = ⋃ n : ℕ, LargeFiberValues f (1 / ((n : ℝ) + 1)) := by
  ext y
  constructor
  · rintro ⟨x, x', hne, hx, hx'⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    exact mem_iUnion.mpr ⟨n, x, x', hx, hx', hn.le⟩
  · intro hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    exact largeFiberValues_subset_singularValues (by positivity) hn

theorem isSigmaCompact_singularValues
    {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) :
    IsSigmaCompact (SingularValues f) := by
  rw [singularValues_eq_iUnion_largeFiberValues]
  exact isSigmaCompact_iUnion_of_isCompact _ (fun n => isCompact_largeFiberValues hf _)

/-- In an admissible shrinking diagram the large values in one separated
singular part form a compact set, so finite local replacements suffice at one scale. -/
theorem isCompact_largeFiberValues_inter_of_separated
    {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f)
    {δ : ℝ} (hδ : 0 < δ) {A C : Set Y}
    (hcover : SingularValues f ⊆ A ∪ C)
    (hseparated : Disjoint (closure A) C) :
    IsCompact (LargeFiberValues f δ ∩ A) := by
  have heq : LargeFiberValues f δ ∩ A = LargeFiberValues f δ ∩ closure A := by
    apply Subset.antisymm (inter_subset_inter_right _ subset_closure)
    intro y hy
    refine ⟨hy.1, ?_⟩
    rcases hcover (largeFiberValues_subset_singularValues hδ hy.1) with hA | hC
    · exact hA
    · exact False.elim (disjoint_left.mp hseparated hy.2 hC)
  rw [heq]
  exact (isCompact_largeFiberValues hf δ).inter_right isClosed_closure

end Poincare4D
