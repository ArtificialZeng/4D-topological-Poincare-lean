import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.Engulfing.ProtectedPolyhedron
import Submission.P4D.ContractibleEnclosingCore

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! # DS-005: the full actual-H assembly for the contractible-cell engulfing

This file contains the **assembly step** of the DS-005 target
`exists_contractible_cell_engulfing_retaining_compact`: given the enclosing core `C` (the output
of the contractible enclosing-core lemma, owned by Codex) and the Newman input
`relativeNewmanAt (Cᶜ) 4 1 2`, the repository's protected-polyhedron producer yields the actual
ambient homeomorphism `H` with **all three** conclusions retained:

* the original compact protected set `B` is fixed pointwise (`B ⊆ C` and `H` fixes `C`);
* the original chart `j`'s finite 1-dimensional complex is engulfed into `H '' range u`;
* the moved set has compact closure.

The two inputs are parameters of this *internal* assembly only; the public DS-005 theorem must
discharge them (the core lemma from Codex's scope, and `relative_newman_at`, which is currently
environment-blocked — see the handoff).  No identity-satisfied substitute is stated.
-/

open Set
open scoped Topology

namespace DSCellEngulfing

/-- **Assembly** of the actual engulfing homeomorphism from the enclosing core and the Newman
input.  All three conclusions of the protected producer are retained. -/
theorem exists_cell_engulfing_of_core
    {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    {u j : EuclideanSpace ℝ (Fin 4) → M} (hu : Topology.IsOpenEmbedding u)
    (hj : Topology.IsOpenEmbedding j)
    {B C : Set M} (hB : IsCompact B) (hC : IsClosed C) (hBC : B ⊆ C)
    (hCu : C ⊆ Set.range u)
    (hconn : DifferentialGeometry.Topology.Engulfing.NewmanConnectivity
      (↑Cᶜ) (Subtype.val ⁻¹' Set.range u) 1)
    (hnewman : DifferentialGeometry.Topology.Engulfing.relativeNewmanAt (↑Cᶜ) 4 1 2)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))) (hK : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ B, H x = x) ∧
      j '' K.space ⊆ ⇑H '' Set.range u ∧
      IsCompact (closure {x : M | H x ≠ x}) := by
  obtain ⟨H, hfixC, hKengulf, hcompact⟩ :=
    DifferentialGeometry.Topology.Engulfing.exists_protected_chart_polyhedron_engulfing
      (n := 4) (p := 1) hC hu.isOpen_range hCu (by norm_num) hconn hnewman K hK hdim hj
  exact ⟨H, fun x hx => hfixC x (hBC hx), hKengulf, hcompact⟩

/-- **Full DS-005 assembly against the contractible enclosing core.**  From `ContractibleSpace M`
and the actual protected compact `B` inside the old open cell `range u`, Codex's core produces
the enclosing `C` and the connectivity; the protected producer then yields the actual `H` with
all three conclusions.  The only remaining input is the uniform relative-Newman statement
(internal parameter; the public DS-005 theorem discharges it with `relative_newman_at`). -/
theorem exists_cell_engulfing_of_uniform_newman
    {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [ContractibleSpace M]
    {u j : EuclideanSpace ℝ (Fin 4) → M} (hu : Topology.IsOpenEmbedding u)
    (hj : Topology.IsOpenEmbedding j)
    {B : Set M} (hB : IsCompact B) (hBU : B ⊆ Set.range u)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))) (hK : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2)
    (hnewman : ∀ C : Set M,
      DifferentialGeometry.Topology.Engulfing.relativeNewmanAt (↑Cᶜ) 4 1 2) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ B, H x = x) ∧
      j '' K.space ⊆ ⇑H '' Set.range u ∧
      IsCompact (closure {x : M | H x ≠ x}) := by
  obtain ⟨C, hCcompact, hBC, hCu, hconn⟩ :=
    ContractibleEnclosingCore.exists_contractible_enclosing_core_with_connectivity
      (n := 4) (p := 1) (by norm_num) hu hB hBU
  obtain ⟨H, hfixC, hKengulf, hcompact⟩ :=
    DifferentialGeometry.Topology.Engulfing.exists_protected_chart_polyhedron_engulfing
      (n := 4) (p := 1) hCcompact.isClosed hu.isOpen_range hCu (by norm_num) hconn
      (hnewman C) K hK hdim hj
  exact ⟨H, fun x hx => hfixC x (hBC hx), hKengulf, hcompact⟩

end DSCellEngulfing
