import Submission.P4D.Port436
import Submission.P4D.GridCellParameterization

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! A closed cubical grid actually subordinate to an arbitrary open cover of
the whole parameter cube. The mesh and cover assignment are constructed. -/
noncomputable section
set_option autoImplicit false
open Set Topology Metric Function LashofHandleContract LashofCubicalGrid

namespace LashofSubordinateCubicalGrid

/-- Entire closed-cell coordinate bound; boundary equality is allowed. -/
theorem coordinate_dist_le_of_mem_cell {k N : ℕ} (hN : 0 < N)
    (a : GridIndex k N) {x y : Cube (k+1)} (hx : x ∈ cell a) (hy : y ∈ cell a)
    (i : Fin (k+1)) : dist (x i) (y i) ≤ 1/(N : ℝ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Subtype.dist_eq,Real.dist_eq]
  apply (le_div_iff₀ hNR).mpr
  by_cases hxy : (x i : ℝ) ≤ (y i : ℝ)
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    nlinarith [(hx i).1,(hy i).2]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hxy))]
    nlinarith [(hy i).1,(hx i).2]

/-- Max metric bound on the WHOLE actual closed cell in original parameters. -/
theorem dist_le_of_mem_parameterCell {k N : ℕ} (hN : 0 < N)
    (a : GridIndex k N) {x y : Cube k × unitInterval}
    (hx : x ∈ parameterCell a) (hy : y ∈ parameterCell a) :
    dist x y ≤ 1/(N : ℝ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Prod.dist_eq]
  apply max_le
  · apply (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ 1/(N : ℝ))).mpr
    intro i
    exact coordinate_dist_le_of_mem_cell hN a hx hy i.succ
  · exact coordinate_dist_le_of_mem_cell hN a hx hy 0

/-- For an actual arbitrary open cover, produce one positive grid mesh and a
literal assignment of EVERY whole closed grid cell to a covering member. -/
theorem exists_subordinate_grid {ι : Type*} (k : ℕ)
    (U : ι → TopologicalSpace.Opens (Cube k × unitInterval))
    (hcover : ∀ z : Cube k × unitInterval, ∃ i : ι, z ∈ U i) :
    ∃ N : ℕ, 0 < N ∧ ∃ c : GridIndex k N → ι,
      ∀ a, parameterCell a ⊆ U (c a) := by
  classical
  obtain ⟨δ,hδ,hball⟩ := lebesgue_number_lemma_of_metric
    (s := (univ : Set (Cube k × unitInterval))) isCompact_univ
    (fun i => (U i).isOpen) (by
      intro z _
      obtain ⟨i,hi⟩ := hcover z
      exact Set.mem_iUnion.mpr ⟨i,hi⟩)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  let N := n+1
  have hN : 0 < N := by omega
  have hsmall : 1/(N : ℝ) < δ := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using hn
  let center (a : GridIndex k N) := parameterization hN a (0,0)
  have hcenter (a : GridIndex k N) : center a ∈ parameterCell a := by
    rw [←range_parameterization hN a]
    exact ⟨(0,0),rfl⟩
  choose c hc using (fun a : GridIndex k N => hball (center a) (mem_univ _))
  refine ⟨N,hN,c,?_⟩
  intro a x hx
  apply hc a
  exact (dist_le_of_mem_parameterCell hN a hx (hcenter a)).trans_lt hsmall

/-- The actual small parameter maps into the chosen cover opens, retaining the
same literal affine grid parameterizations for the downstream chart consumer. -/
theorem exists_subordinate_cell_maps {ι : Type*} (k : ℕ)
    (U : ι → TopologicalSpace.Opens (Cube k × unitInterval))
    (hcover : ∀ z : Cube k × unitInterval, ∃ i : ι, z ∈ U i) :
    ∃ (N : ℕ) (hN : 0 < N) (c : GridIndex k N → ι),
      (∀ a, parameterCell a ⊆ U (c a)) ∧
      ∃ b : ∀ a, C(Cube k × unitInterval,U (c a)),
        ∀ a z, (b a z).val = parameterization hN a z := by
  obtain ⟨N,hN,c,hc⟩ := exists_subordinate_grid k U hcover
  have hmem (a : GridIndex k N) (z : Cube k × unitInterval) :
      parameterization hN a z ∈ U (c a) :=
    hc a (by rw [←range_parameterization hN a]; exact ⟨z,rfl⟩)
  let b : ∀ a, C(Cube k × unitInterval,U (c a)) := fun a =>
    ⟨fun z => ⟨parameterization hN a z,hmem a z⟩,
      (parameterization hN a).continuous.subtype_mk _⟩
  exact ⟨N,hN,c,hc,b,fun _ _ => rfl⟩

end LashofSubordinateCubicalGrid
