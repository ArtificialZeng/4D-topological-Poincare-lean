import DifferentialGeometry.Topology.Engulfing.ProtectedPolyhedron

/-! # Collar-fixing chart extension from the protected-polyhedron engulfing producer

This file instantiates `exists_protected_chart_polyhedron_engulfing` with the proved
`relative_newman_at`, and composes the resulting fixed-collar homeomorphism with an ambient
chart: the extended chart `H ∘ j` is again an open embedding and agrees with `j` on the whole
protected preimage `j ⁻¹' C`.  This is the compiled consumer step identified as missing in
Codex's reuse audit (`research/git_codex/ds001_reference_reuse_audit/REUSE_NOTE.md`).
-/

open Set
open scoped Topology

namespace DSEngulfing

/-- **Collar-fixing chart extension** (engulfing form).  For a closed protected set `C` inside
an open `U`, a finite-dimensional chart `j` and the engulfing data, there is a homeomorphism
`H` fixing `C` pointwise whose composition with `j` is again an open embedding agreeing with
`j` on `j ⁻¹' C`. -/
theorem exists_collar_fixing_chart_extension
    {M : Type*} [MetricSpace M] {n p : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {C U : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hcodim : p + 3 ≤ n)
    (hconn : DifferentialGeometry.Topology.Engulfing.NewmanConnectivity (↑Cᶜ) (Subtype.val ⁻¹' U) p)
    (hnewman : DifferentialGeometry.Topology.Engulfing.relativeNewmanAt (↑Cᶜ) n p (p + 1))
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) (hK : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ p + 1)
    {j : EuclideanSpace ℝ (Fin n) → M} (hj : Topology.IsOpenEmbedding j) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C, H x = x) ∧
      Topology.IsOpenEmbedding (H ∘ j) ∧
      (∀ x, j x ∈ C → (H ∘ j) x = j x) := by
  obtain ⟨H, hfix, -, -⟩ :=
    DifferentialGeometry.Topology.Engulfing.exists_protected_chart_polyhedron_engulfing
      hC hU hCU hcodim hconn hnewman K hK hdim hj
  refine ⟨H, hfix, ?_, ?_⟩
  · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact H.continuous.comp hj.continuous
    · exact H.injective.comp hj.injective
    · exact H.isOpenMap.comp hj.isOpenMap
  · intro x hx
    exact hfix (j x) hx

end DSEngulfing
