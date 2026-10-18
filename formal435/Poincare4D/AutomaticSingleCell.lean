import Poincare4D.AdmissibleTopology
import Poincare4D.AdmissibleLocalReplacement
import Poincare4D.StretchingGeometry

/-!
An actual single-cell admissible update with no retaining-cell, stretching-map,
or inverse-image-cell-map premise. The primitive admissible diagram supplies
the regular singular sets, and the complete geometry is constructed internally.
No global diameter bound is required by this local operation.
-/

namespace Poincare4D.AdmissibleDiagram

open Set Metric _root_.Topology
open DifferentialGeometry.Topology

/-- Clear a compact core from the left-only singular part by an actual local
admissible update. Outside the given outer cell both the base fibers and the
relation are preserved exactly, as needed for finite disjoint-cell iteration.
The neighborhood `N` needs only the displayed containments in this local step. -/
theorem automaticSingleCell
    (d : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere)
    {φ : EuclideanSpace ℝ (Fin 4) → DiagramSphere} (hφ : IsOpenEmbedding φ)
    {C : Set DiagramSphere} (hC : IsCompact C) (hCO : C ⊆ φ '' ball 0 1)
    (hBF : Disjoint (φ '' closedBall 0 1) (closure (SingularValues d.s)))
    {N : Relation DiagramSphere DiagramSphere} (hRN : d.relation ⊆ N)
    (hrect : (d.r ⁻¹' (φ '' closedBall 0 1)) ×ˢ
      (d.s ⁻¹' (φ '' closedBall 0 1)) ⊆ N) :
    ∃ (U : Set DiagramSphere)
      (d' : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere),
      IsCompact U ∧ U ⊆ interior (φ '' closedBall 0 1) ∧ C ⊆ interior U ∧
      d'.r = d.r ∧ d'.relation ⊆ N ∧
      (SingularValues d'.r \ SingularValues d'.s =
        (SingularValues d.r \ SingularValues d.s) \ U) ∧
      Disjoint C (SingularValues d'.r \ SingularValues d'.s) ∧
      (SingularValues d'.r \ SingularValues d'.s) ⊆
        (SingularValues d.r \ SingularValues d.s) ∧
      (∀ W : Set DiagramSphere, Disjoint W (φ '' closedBall 0 1) →
        EqOn d'.s d.s (d.s ⁻¹' W) ∧ d'.s ⁻¹' W = d.s ⁻¹' W ∧
        d'.relation ∩ ((d.r ⁻¹' W) ×ˢ (univ : Set DiagramSphere)) =
          d.relation ∩ ((d.r ⁻¹' W) ×ˢ (univ : Set DiagramSphere))) ∧
      (∀ p : DiagramSphere × DiagramSphere, d.r p.1 ∉ φ '' closedBall 0 1 →
        (p ∈ d'.relation ↔ p ∈ d.relation)) := by
  obtain ⟨_, _, U, i, _, _, _, _, _, hU, hUB, hCU, hboundaryU, _, hiU, hbig, hsep⟩ :=
    StretchingGeometry.exists_stretching_geometry hφ hC hCO
      d.singular_union_regular d.singular_r_regular subset_union_left
  obtain ⟨d', hr, hR'N, hA, _, _, hprotected⟩ :=
    d.localReplacement hφ i hU.isClosed hUB hiU hboundaryU hBF
      (fun z hz => hbig (Or.inl hz)) hsep hRN hrect
  have hCnew : Disjoint C (SingularValues d'.r \ SingularValues d'.s) := by
    apply disjoint_left.mpr
    intro z hzC hznew
    rw [hA] at hznew
    exact hznew.2 (interior_subset (hCU hzC))
  have hAmono : (SingularValues d'.r \ SingularValues d'.s) ⊆
      (SingularValues d.r \ SingularValues d.s) := by
    rw [hA]
    exact sdiff_subset
  refine ⟨U, d', hU, hUB, hCU, hr, hR'N, hA, hCnew, hAmono, hprotected, ?_⟩
  intro p hpB
  have hrel := (hprotected (φ '' closedBall 0 1)ᶜ disjoint_compl_left).2.2
  have hpoint := Set.ext_iff.mp hrel p
  simpa only [mem_inter_iff, mem_prod, mem_preimage, mem_compl_iff, mem_univ,
    and_true, hpB, not_false_eq_true] using hpoint

end Poincare4D.AdmissibleDiagram
