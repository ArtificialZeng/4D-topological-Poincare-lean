import Submission.P4D.Port436
import Submission.P4D.ContractibleEnclosingCore
import Submission.P4D.DifferentialGeometry.Topology.Engulfing.NewmanTheorem
import Submission.P4D.Assembly

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! # DS-005: the public contractible-cell engulfing theorem

The exact contract target: for a contractible charted metric manifold, a compact protected set
`B` inside the old open cell `range u`, and a finite complex `K` of dimension `≤ 1` (each face
of cardinal `≤ 2`), there is an actual ambient homeomorphism `H` fixing `B`, engulfing `j`'s
complex into `H '' range u`, with compact moved closure.  No `hconn`/`hnewman`/desired-`H` is an
input: the connectivity comes from the contractible enclosing core, the Newman input from
`relative_newman_at (n=4, p=1, q=2)`.
-/

open Set
open scoped Topology

namespace DSCellEngulfing

/-- **The DS-005 theorem.**  All three conclusions retained. -/
theorem exists_contractible_cell_engulfing_retaining_compact
    {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [ContractibleSpace M]
    {u j : EuclideanSpace ℝ (Fin 4) → M} (hu : Topology.IsOpenEmbedding u)
    (hj : Topology.IsOpenEmbedding j)
    {B : Set M} (hB : IsCompact B) (hBU : B ⊆ Set.range u)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))) (hK : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ B, H x = x) ∧
      j '' K.space ⊆ ⇑H '' Set.range u ∧
      IsCompact (closure {x : M | H x ≠ x}) := by
  have hnewman : ∀ C : Set M,
      DifferentialGeometry.Topology.Engulfing.relativeNewmanAt (↑Cᶜ) 4 1 2 := fun C =>
    DifferentialGeometry.Topology.Engulfing.relative_newman_at (↑Cᶜ) 4 1 2
  exact exists_cell_engulfing_of_uniform_newman hu hj hB hBU K hK hdim hnewman

end DSCellEngulfing
