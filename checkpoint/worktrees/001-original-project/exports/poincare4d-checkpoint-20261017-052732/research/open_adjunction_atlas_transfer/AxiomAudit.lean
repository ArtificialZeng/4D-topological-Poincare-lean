import Poincare4D.ActualAttachmentAtlas
import Poincare4D.OpenAdjunctionCoordinates
import Poincare4D.AdjunctionOffTrace

/-! A local comparison with one already charted adjunction transports actual
half-space charts to a second adjunction. The shared open parent piece contains
the entire attaching trace. Off-trace parent points use the original parent
charts. No target chart, coverage assertion, or manifold structure is input. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.OpenAdjunctionAtlasTransfer

open Set Topology Function DifferentialGeometry.Topology

abbrev Model := EuclideanHalfSpace 4

variable {A B X Y P : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace P]
variable (i : A → B) (f : A → X) (g : A → Y) (j : A → P)
  (p : P → X) (q : P → Y)
  (hpf : ∀ a, p (j a) = f a) (hqg : ∀ a, q (j a) = g a)

def leftMap : AdjunctionSpace i j → AdjunctionSpace i f :=
  OpenAdjunctionCoordinates.map i f i j id p (fun _ => rfl) hpf

def rightMap : AdjunctionSpace i j → AdjunctionSpace i g :=
  OpenAdjunctionCoordinates.map i g i j id q (fun _ => rfl) hqg

omit [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace P] in
theorem leftMap_cell (b : B) :
    leftMap i f j p hpf (adjunctionCell i j b) = adjunctionCell i f b := rfl

omit [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace P] in
theorem rightMap_cell (b : B) :
    rightMap i g j q hqg (adjunctionCell i j b) = adjunctionCell i g b := rfl

theorem isOpenEmbedding_leftMap (hp : IsOpenEmbedding p) (hi : Injective i)
    (hf : Injective f) : IsOpenEmbedding (leftMap i f j p hpf) :=
  OpenAdjunctionCoordinates.isOpenEmbedding_map i f i j id p IsOpenEmbedding.id hp
    (fun _ => rfl) hpf hi hf

theorem isOpenEmbedding_rightMap (hq : IsOpenEmbedding q) (hi : Injective i)
    (hg : Injective g) : IsOpenEmbedding (rightMap i g j q hqg) :=
  OpenAdjunctionCoordinates.isOpenEmbedding_map i g i j id q IsOpenEmbedding.id hq
    (fun _ => rfl) hqg hi hg

include hpf hqg in
/-- The full new child, including every seam point, inherits charts from
the concrete two-piece model through a common actual open adjunction. -/
theorem exists_chart_cell (hp : IsOpenEmbedding p) (hq : IsOpenEmbedding q)
    (hi : Injective i) (hf : Injective f) (hg : Injective g)
    (hmodel : ∀ x : AdjunctionSpace i f,
      ∃ e : OpenPartialHomeomorph (AdjunctionSpace i f) Model, x ∈ e.source)
    (b : B) :
    ∃ e : OpenPartialHomeomorph (AdjunctionSpace i g) Model,
      adjunctionCell i g b ∈ e.source := by
  let : Nonempty (AdjunctionSpace i j) := ⟨adjunctionCell i j b⟩
  obtain ⟨e, he⟩ := hmodel (adjunctionCell i f b)
  have hl := isOpenEmbedding_leftMap i f j p hpf hp hi hf
  have hr := isOpenEmbedding_rightMap i g j q hqg hq hi hg
  refine ⟨ActualAttachmentAtlas.transportChart _ hl _ hr e, ?_⟩
  exact ActualAttachmentAtlas.transportChart_mem _ hl _ hr e (adjunctionCell i j b) he

include hpf hqg in
/-- Every target quotient point is covered. Original parent points outside
the attaching image use an actual open branch; points on it are child points
by the actual adjunction coherence equation. -/
theorem exists_chart (hp : IsOpenEmbedding p) (hq : IsOpenEmbedding q)
    (hi : Injective i) (hf : Injective f) (hg : Injective g)
    (hgClosed : IsClosed (range g))
    (hparent : ∀ y : Y, ∃ e : OpenPartialHomeomorph Y Model, y ∈ e.source)
    (hmodel : ∀ x : AdjunctionSpace i f,
      ∃ e : OpenPartialHomeomorph (AdjunctionSpace i f) Model, x ∈ e.source)
    (z : AdjunctionSpace i g) :
    ∃ e : OpenPartialHomeomorph (AdjunctionSpace i g) Model, z ∈ e.source := by
  classical
  induction z using Quot.ind with
  | mk z =>
    cases z with
    | inl b => exact exists_chart_cell i f g j p q hpf hqg hp hq hi hf hg hmodel b
    | inr y =>
      by_cases hy : y ∈ range g
      · obtain ⟨a, rfl⟩ := hy
        change ∃ e : OpenPartialHomeomorph (AdjunctionSpace i g) Model,
          adjunctionLower (i := i) g (g a) ∈ e.source
        rw [← adjunction_coherence i g a]
        exact exists_chart_cell i f g j p q hpf hqg hp hq hi hf hg hmodel (i a)
      · let a : AdjunctionOffTrace.ParentAway g := ⟨y, hy⟩
        let : Nonempty (AdjunctionOffTrace.ParentAway g) := ⟨a⟩
        have hs : IsOpenEmbedding (Subtype.val : AdjunctionOffTrace.ParentAway g → Y) :=
          hgClosed.isOpen_compl.isOpenEmbedding_subtypeVal
        have ht := AdjunctionOffTrace.isOpenEmbedding_parentAwayMap i g hi hgClosed
        obtain ⟨e, he⟩ := hparent y
        exact ⟨ActualAttachmentAtlas.transportChart _ hs _ ht e,
          ActualAttachmentAtlas.transportChart_mem _ hs _ ht e a he⟩

end Poincare4D.OpenAdjunctionAtlasTransfer

#print axioms Poincare4D.OpenAdjunctionAtlasTransfer.Model
#print axioms Poincare4D.OpenAdjunctionAtlasTransfer.leftMap
#print axioms Poincare4D.OpenAdjunctionAtlasTransfer.rightMap
#print axioms Poincare4D.OpenAdjunctionAtlasTransfer.leftMap_cell
#print axioms Poincare4D.OpenAdjunctionAtlasTransfer.rightMap_cell
#print axioms Poincare4D.OpenAdjunctionAtlasTransfer.isOpenEmbedding_leftMap
#print axioms Poincare4D.OpenAdjunctionAtlasTransfer.isOpenEmbedding_rightMap
#print axioms Poincare4D.OpenAdjunctionAtlasTransfer.exists_chart_cell
#print axioms Poincare4D.OpenAdjunctionAtlasTransfer.exists_chart
