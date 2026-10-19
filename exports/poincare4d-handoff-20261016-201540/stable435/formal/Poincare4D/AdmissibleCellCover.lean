import Poincare4D.AdmissibleTopology
import Poincare4D.QuantitativeCubicalCover
import Poincare4D.FlatCellTopology

/-!
The actual finite disjoint-cell selection for one admissible shrinking scale.
The cells refine the derived open fiber-rectangle cover, avoid all target
singular values, and have clean boundaries and compact inner large-value cores.
No finite cell cover is assumed as an input.
-/

namespace Poincare4D.AdmissibleDiagram

open Set Metric Topology
open QuantitativeCubicalCover FlatCellTopology

/-- Select the actual small disjoint cells needed for one global shrinking
scale, with each complete fiber rectangle inside the original neighborhood. -/
theorem exists_shrinking_cell_cover
    (d : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {N : Relation DiagramSphere DiagramSphere} (hN : IsOpen N) (hRN : d.relation ⊆ N) :
    ∃ n : ℕ, ∃ φ : Fin n → EuclideanSpace ℝ (Fin 4) → DiagramSphere,
      (∀ i, IsOpenEmbedding (φ i)) ∧
      (LargeFiberValues d.r δ ∩ (SingularValues d.r \ SingularValues d.s)) ⊆
        ⋃ i, φ i '' ball 0 1 ∧
      Pairwise (fun i j => Disjoint (φ i '' closedBall 0 1) (φ j '' closedBall 0 1)) ∧
      (∀ i, Disjoint (SingularValues d.r ∪ SingularValues d.s) (φ i '' sphere 0 1)) ∧
      (∀ i, diam (φ i '' closedBall 0 1) < η) ∧
      (∀ i, Disjoint (φ i '' closedBall 0 1) (closure (SingularValues d.s))) ∧
      (∀ i, (d.r ⁻¹' (φ i '' closedBall 0 1)) ×ˢ
        (d.s ⁻¹' (φ i '' closedBall 0 1)) ⊆ N) := by
  classical
  let C := LargeFiberValues d.r δ ∩ (SingularValues d.r \ SingularValues d.s)
  have hC : IsCompact C := d.isCompact_large_leftPart hδ
  have hCA : C ⊆ SingularValues d.r ∪ SingularValues d.s := fun x hx => Or.inl hx.2.1
  choose V hV hpoint hVs hrect using fun a : C =>
    d.exists_open_rectangle_at_leftPart hN hRN a.property.2
  have hCV : C ⊆ ⋃ a : C, V a := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hpoint ⟨x, hx⟩⟩
  have hregular := d.singular_union_regular
  obtain ⟨n, φ, hφ, hcover, hdisj, hboundary, hdiam, hrefine⟩ :=
    exists_finite_disjoint_small_flat_cell_cover_sphere4_refining
      hregular.1 hregular.2.1 hregular.2.2 hC hCA V hV hCV hη
  refine ⟨n, φ, hφ, hcover, hdisj, hboundary, hdiam, ?_, ?_⟩
  · intro i
    obtain ⟨a, ha⟩ := hrefine i
    exact disjoint_left.mpr fun x hx hsing => hVs a (ha hx) hsing
  · intro i
    obtain ⟨a, ha⟩ := hrefine i
    exact fun p hp => hrect a ⟨ha hp.1, ha hp.2⟩

/-- The compact large-value trace in each selected cell lies in its interior.
Boundary avoidance of the singular set itself suffices; no closure-flatness
assumption is introduced for the inner core. -/
theorem large_leftPart_cell_trace
    {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (d : AdmissibleDiagram X Y Z) {δ : ℝ} (hδ : 0 < δ)
    {φ : EuclideanSpace ℝ (Fin 4) → Z} (hφ : IsOpenEmbedding φ)
    (hboundary : Disjoint (SingularValues d.r ∪ SingularValues d.s) (φ '' sphere 0 1)) :
    IsCompact ((LargeFiberValues d.r δ ∩ (SingularValues d.r \ SingularValues d.s)) ∩
      (φ '' closedBall 0 1)) ∧
    ((LargeFiberValues d.r δ ∩ (SingularValues d.r \ SingularValues d.s)) ∩
      (φ '' closedBall 0 1)) ⊆ φ '' ball 0 1 := by
  have hB : IsClosed (φ '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hφ.continuous).isClosed
  refine ⟨(d.isCompact_large_leftPart hδ).inter_right hB, ?_⟩
  intro x hx
  by_contra hnot
  have hxfront : x ∈ frontier (φ '' closedBall 0 1) := by
    rw [hB.frontier_eq, interior_chart_closedBall hφ]
    exact ⟨hx.2, hnot⟩
  rw [frontier_chart_closedBall hφ] at hxfront
  exact disjoint_left.mp hboundary (Or.inl hx.1.2.1) hxfront

end Poincare4D.AdmissibleDiagram
