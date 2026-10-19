import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section

set_option autoImplicit false

namespace DS063CompactRadialClearance

open Set Metric
open scoped ENNReal

/-- Compact/closed radial separation for one tagged family.

If `A` is compact, `K` and `F` are closed, and no point of `A` which is
spatially tagged by `K` has height in `F`, then there is a positive radius
which uniformly separates all such heights from `F`.  No positive clearance is
assumed: it is produced from compactness and closedness alone. -/
theorem exists_uniform_radial_clearance
    {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    (A : Set Z) (K : Set X) (F : Set ℝ)
    (spatial : Z → X) (height : Z → ℝ)
    (hA : IsCompact A) (hK : IsClosed K) (hF : IsClosed F)
    (hs : Continuous spatial) (hh : Continuous height)
    (havoid : ∀ x ∈ A, spatial x ∈ K → height x ∉ F) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, spatial x ∈ K →
      ∀ a ∈ F, r ≤ dist (height x) a := by
  let S : Set Z := A ∩ spatial ⁻¹' K
  have hS : IsCompact S := hA.inter_right (IsClosed.preimage hs hK)
  let T : Set ℝ := height '' S
  have hT : IsCompact T := hS.image hh
  have hdisj : Disjoint T F := by
    rw [Set.disjoint_left]
    rintro y ⟨x, ⟨hxA, hxK⟩, rfl⟩ hyF
    exact havoid x hxA hxK hyF
  obtain ⟨r, hr, hsep⟩ := Metric.exists_pos_forall_lt_edist hT hF hdisj
  refine ⟨(r : ℝ), by exact_mod_cast hr, ?_⟩
  intro x hxA hxK a ha
  have hlt : (r : ℝ) < dist (height x) a := by
    have h' : (r : ℝ≥0∞) < edist (height x) a :=
      hsep (height x) ⟨x, ⟨hxA, hxK⟩, rfl⟩ a ha
    rw [edist_dist] at h'
    rw [← ENNReal.ofReal_coe_nnreal] at h'
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp h').1
  exact le_of_lt hlt

/-- Compact/closed radial separation for two finite tagged families.

The conclusion is simultaneous in the two finite index types, including the
empty cases; the uniform radius is a finite positive minimum of the radii
supplied by `exists_uniform_radial_clearance` for each closed gap box. -/
theorem exists_finite_uniform_radial_clearance
    {Z X I J : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    [Finite I] [Finite J]
    (A : I → Set Z) (K : J → Set X) (F : J → Set ℝ)
    (spatial : Z → X) (height : Z → ℝ)
    (hA : ∀ i, IsCompact (A i)) (hK : ∀ j, IsClosed (K j))
    (hF : ∀ j, IsClosed (F j))
    (hs : Continuous spatial) (hh : Continuous height)
    (havoid : ∀ i j x, x ∈ A i → spatial x ∈ K j → height x ∉ F j) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j x, x ∈ A i → spatial x ∈ K j →
      ∀ a ∈ F j, r ≤ dist (height x) a := by
  classical
  let U : Set Z := ⋃ i, A i
  have hU : IsCompact U := isCompact_iUnion hA
  have hsingle : ∀ j : J, ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ U, spatial x ∈ K j → ∀ a ∈ F j, r ≤ dist (height x) a := by
    intro j
    refine exists_uniform_radial_clearance U (K j) (F j) spatial height hU
      (hK j) (hF j) hs hh ?_
    intro x hxU hxK
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxU
    exact havoid i j x hi hxK
  choose r hrpos hrbound using hsingle
  by_cases hJ : Nonempty J
  · obtain ⟨jmin, -, hmin⟩ :=
      Set.exists_min_image (Set.univ : Set J) r Set.finite_univ
        (by obtain ⟨j⟩ := hJ; exact ⟨j, Set.mem_univ j⟩)
    refine ⟨r jmin, hrpos jmin, ?_⟩
    intro i j x hx hxK a ha
    have hxU : x ∈ U := Set.mem_iUnion.mpr ⟨i, hx⟩
    exact (hmin j (Set.mem_univ j)).trans (hrbound j x hxU hxK a ha)
  · refine ⟨1, one_pos, ?_⟩
    intro i j x hx hxK a ha
    exact (hJ ⟨j⟩).elim

end DS063CompactRadialClearance

#print axioms DS063CompactRadialClearance.exists_uniform_radial_clearance
#print axioms DS063CompactRadialClearance.exists_finite_uniform_radial_clearance
