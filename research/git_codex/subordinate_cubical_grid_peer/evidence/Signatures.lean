import SubordinateCubicalGrid
open Set Metric LashofHandleContract LashofCubicalGrid LashofSubordinateCubicalGrid
#check @coordinate_dist_le_of_mem_cell
#check @dist_le_of_mem_parameterCell
#check @exists_subordinate_grid
#check @exists_subordinate_cell_maps
example {N : ℕ} (hN : 0 < N) (a : GridIndex 0 N) {x y : Cube 0 × unitInterval}
    (hx : x ∈ parameterCell a) (hy : y ∈ parameterCell a) :
    dist x y ≤ 1/(N : ℝ) := dist_le_of_mem_parameterCell hN a hx hy
example {k : ℕ} (a : GridIndex k 1) {x y : Cube k × unitInterval}
    (hx : x ∈ parameterCell a) (hy : y ∈ parameterCell a) : dist x y ≤ 1 := by
  simpa using dist_le_of_mem_parameterCell (by decide : 0 < 1) a hx hy
#print axioms exists_subordinate_cell_maps
