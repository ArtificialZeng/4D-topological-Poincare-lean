import ActualOrderedSlabAttachments
import DifferentialGeometry.Topology.Attachment.Union

/-! The literal original bottom half-handle, with its entire attaching face,
attached to the original whole lower sublevel. This is a local union theorem,
not a homeomorphism onto the entire original upper sublevel. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualHCEndHalf
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseHandleAttachment ProperMorseSlabCrossing ProperJointHandles

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ, Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ} {f : P → ℝ}
  {a b : ℝ} {N : Set (CappedCylinder (U : Set P))}
variable (F : BottomFamily U g f a b N)
  (p : {x | f x ∈ Icc a b ∧ IsCriticalPointAt (𝓘(ℝ, Euclidean4)) f x})

abbrev halfCell := StandardHandle (F.k p) (4 - F.k p) × unitInterval
abbrev fullFace := {q : halfCell F p //
  ‖(q.1.1 : EuclideanSpace ℝ (Fin (F.k p)))‖ = 1}

def halfMap : halfCell F p → CappedCylinder (U : Set P) :=
  bottomHalf U (closedHandle (F.D p)) (F.e p) ∘ bentParameters (F.D p) (F.e p)

def lowerSet : Set (CappedCylinder (U : Set P)) :=
  {z | g z ≤ f p.val - handleHeight (F.D p) / 2}

omit [T2Space P] [IsManifold (𝓘(ℝ, Euclidean4)) ∞ P] in
theorem halfMap_mem_lower_iff (q : halfCell F p) :
    halfMap F p q ∈ lowerSet F p ↔
      ‖(q.1.1 : EuclideanSpace ℝ (Fin (F.k p)))‖ = 1 := F.bent_lower p q

def attaching : fullFace F p → lowerSet F p :=
  fun q => ⟨halfMap F p q.val, (halfMap_mem_lower_iff F p q.val).mpr q.property⟩

/-- A literal full-face adjunction, with all normal-disk and inward-time
parameters retained. The codomain is exactly the lower-plus-half-handle union. -/
def unionHomeomorph (hg : Continuous g) :
    AdjunctionSpace (Subtype.val : fullFace F p → halfCell F p) (attaching F p) ≃ₜ
      (lowerSet F p ∪ range (halfMap F p) : Set (CappedCylinder (U : Set P))) :=
  adjunctionHomeomorphUnionImage _ _ _ (fun _ => rfl)
    (F.bent_embedding p).injective (F.bent_embedding p).continuous
    (fun q hq => ⟨⟨q, (halfMap_mem_lower_iff F p q).mp hq⟩, rfl⟩)
    (isClosed_le hg continuous_const)

omit [IsManifold (𝓘(ℝ, Euclidean4)) ∞ P] in
theorem unionHomeomorph_lower (hg : Continuous g) (x : lowerSet F p) :
    (unionHomeomorph F p hg (adjunctionLower (attaching F p) x)).val = x.val := by
  exact congrArg Subtype.val (adjunctionHomeomorphUnionImage_lower _ _ _ _ _ _ _ _ x)

omit [IsManifold (𝓘(ℝ, Euclidean4)) ∞ P] in
theorem unionHomeomorph_cell (hg : Continuous g) (q : halfCell F p) :
    (unionHomeomorph F p hg
      (adjunctionCell (Subtype.val : fullFace F p → halfCell F p) (attaching F p) q)).val =
      halfMap F p q := rfl

omit [T2Space P] [IsManifold (𝓘(ℝ, Euclidean4)) ∞ P] in
theorem halfMap_mem_original_neighborhood (q : halfCell F p) : halfMap F p q ∈ N :=
  F.in_neighborhood p (bentParameters (F.D p) (F.e p) q)

omit [T2Space P] [IsManifold (𝓘(ℝ, Euclidean4)) ∞ P] in
theorem halfMap_original_band (q : halfCell F p) :
    a < g (halfMap F p q) ∧ g (halfMap F p q) < b :=
  F.band p (bentParameters (F.D p) (F.e p) q)

omit [IsManifold (𝓘(ℝ, Euclidean4)) ∞ P] in
/-- Exact end bookkeeping allows the new half-handle contribution; it does not
assert that an end-critical crossing has only the old lower end. -/
theorem unionHomeomorph_trace (hg : Continuous g)
    (Q : Set (CappedCylinder (U : Set P)))
    (z : AdjunctionSpace (Subtype.val : fullFace F p → halfCell F p) (attaching F p)) :
    (unionHomeomorph F p hg z).val ∈ Q ↔
      (∃ x : lowerSet F p, x.val ∈ Q ∧ z = adjunctionLower (attaching F p) x) ∨
      (∃ q : halfCell F p, halfMap F p q ∈ Q ∧ z =
        adjunctionCell (Subtype.val : fullFace F p → halfCell F p) (attaching F p) q) := by
  constructor
  · intro hz
    obtain ⟨q, rfl⟩ := Quot.exists_rep z
    rcases q with q | x
    · exact Or.inr ⟨q, hz, rfl⟩
    · exact Or.inl ⟨x, hz, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨q, hq, rfl⟩)
    · simpa only [unionHomeomorph_lower] using hx
    · simpa only [unionHomeomorph_cell] using hq

omit [T2Space P] [IsManifold (𝓘(ℝ, Euclidean4)) ∞ P] in
theorem halfMap_zero_time (q : StandardHandle (F.k p) (4 - F.k p)) :
    halfMap F p (q, 0) = bottom (U : Set P)
      (closedHandle (F.D p) (bentParameters (F.D p) (F.e p) (q, 0)).1) := by
  have ht : (bentParameters (F.D p) (F.e p) (q, 0)).2 = 0 := by
    apply Subtype.ext
    simp [bentParameters]
  change bottomHalf U (closedHandle (F.D p)) (F.e p)
    (bentParameters (F.D p) (F.e p) (q, 0)) = _
  have he : bentParameters (F.D p) (F.e p) (q, 0) =
      ((bentParameters (F.D p) (F.e p) (q, 0)).1, 0) := by
    apply Prod.ext
    · rfl
    · exact ht
  exact (congrArg (bottomHalf U (closedHandle (F.D p)) (F.e p)) he).trans (F.zero p _)

end Poincare4D.ActualHCEndHalf
