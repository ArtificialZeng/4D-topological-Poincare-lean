import Poincare4D.FlatReplacementCellMap
import Poincare4D.LocalReplacement

/-!
The local replacement with its inverse-image-cell map constructed internally.
The remaining geometric input is the actual stretching homeomorphism and the
stated placement and regularity of its cells, not an assumed extension map.
Full admissible-diagram preservation and finite patching remain separate.
-/

namespace Poincare4D

open Set Metric Topology
open FlatReplacementCellMap

/-- Geometric local replacement without an assumed inverse-image-cell
homeomorphism or assumed boundary-extension identity. Those are proved from
the actual chart, stretching map, and regularity hypotheses. -/
theorem exists_localReplacement_of_flat_geometry
    {X Y Z : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TopologicalSpace Z] [T2Space Z]
    (eX : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
    (r : X → Z) (s : Y → Z) (hr : Continuous r) (hs : Continuous s)
    (hrsurj : Function.Surjective r) (hssurj : Function.Surjective s)
    {φ : EuclideanSpace ℝ (Fin 4) → Z} (hφ : IsOpenEmbedding φ)
    (i : Z ≃ₜ Z) {U : Set Z} (hU : IsClosed U)
    (hUB : U ⊆ interior (φ '' closedBall 0 1))
    (hiU : ∀ a ∈ U, i a = a)
    (hsregular : Disjoint (φ '' closedBall 0 1) (SingularValues s))
    (hrboundary : Disjoint (i '' (φ '' sphere 0 1)) (closure (SingularValues r)))
    (hrU : Disjoint (U \ interior U) (SingularValues r))
    {ε : ℝ} (hε : 0 < ε)
    {R N : Relation X Y} (hR : IsClosed R) (hRN : R ⊆ N)
    (hbase : ∀ p ∈ R, r p.1 = s p.2)
    (hleft : ∀ x, ∃ y, (x, y) ∈ R) (hright : ∀ y, ∃ x, (x, y) ∈ R)
    (hrect : (r ⁻¹' (φ '' closedBall 0 1)) ×ˢ
      (s ⁻¹' (φ '' closedBall 0 1)) ⊆ N)
    (houtside : ∀ y, s y ∉ φ '' closedBall 0 1 → diam (rightFiber R y) < ε)
    (hannulus : ∀ a ∈ φ '' closedBall 0 1, a ∉ U → diam (r ⁻¹' {a}) < ε) :
    ∃ (R' : Relation X Y) (s' : Y → Z),
      IsClosed R' ∧ Continuous s' ∧ Function.Surjective s' ∧
      (∀ x, ∃ y, (x, y) ∈ R') ∧ (∀ y, ∃ x, (x, y) ∈ R') ∧
      (∀ p ∈ R', r p.1 = s' p.2) ∧ R' ⊆ N ∧
      (∀ y, diam (rightFiber R' y) < ε) := by
  obtain ⟨j, hj⟩ := exists_localReplacement_map_of_flat_geometry
    eX r s hr hs hrsurj hssurj hφ i hsregular hrboundary
  have hB : IsClosed (φ '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hφ.continuous).isClosed
  have hB' : IsClosed (i '' (φ '' closedBall 0 1)) := i.isClosedMap _ hB
  have hsingle : ∀ x x', r x ∈ U → r x ∉ interior U → r x = r x' → x = x' := by
    intro x x' hx hxI hxx'
    by_contra hne
    exact disjoint_left.mp hrU ⟨hx, hxI⟩ ⟨x, x', hne, rfl, hxx'.symm⟩
  exact exists_localReplacement r s (φ '' closedBall 0 1)
    (i '' (φ '' closedBall 0 1)) U i j hr hs hrsurj hB hB' hU hε
    hUB hiU rfl hj hsingle hR hRN hbase hleft hright hrect houtside hannulus

end Poincare4D
