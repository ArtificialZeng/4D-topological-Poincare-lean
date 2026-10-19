import Poincare4D.OpenAdjunctionAtlasTransfer
import Poincare4D.BoundaryChartTransport
import Poincare4D.MarkedAdjunctionBoundary

/-! Whole-source marked-set compatibility survives the actual common-open-
adjunction comparison. Target charts and coverage are conclusions. The set
inputs are literal branch subsets with explicit trace compatibility; old
parent/model charts carry only their already proved old-set identification. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.CompatibleAdjunctionTransfer

open Set Topology Function DifferentialGeometry.Topology
open HalfSpaceBoundaryRestriction
open OpenAdjunctionAtlasTransfer (Model leftMap rightMap)

variable {A B X Y P : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace P]

omit [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P] in
theorem mapped_mem_iff
    (i : A → B) (f : A → X) (g : A → Y) (j : A → P) (p : P → X) (q : P → Y)
    (hpf : ∀ a, p (j a) = f a) (hqg : ∀ a, q (j a) = g a)
    (hi : Injective i) (hf : Injective f) (hg : Injective g)
    (BC : Set B) (BX : Set X) (BY : Set Y) (K : Set A)
    (hC : ∀ a, i a ∈ BC ↔ a ∈ K)
    (hX : ∀ a, f a ∈ BX ↔ a ∈ K) (hY : ∀ a, g a ∈ BY ↔ a ∈ K)
    (hmatch : ∀ y, p y ∈ BX ↔ q y ∈ BY) (z : AdjunctionSpace i j) :
    leftMap i f j p hpf z ∈ MarkedAdjunctionBoundary.quotientSet i f BC BX ↔
      rightMap i g j q hqg z ∈ MarkedAdjunctionBoundary.quotientSet i g BC BY := by
  induction z using Quot.ind with
  | mk z =>
    cases z with
    | inl b =>
      exact (MarkedAdjunctionBoundary.cell_mem_iff i f hi hf BC BX K hC hX b).trans
        (MarkedAdjunctionBoundary.cell_mem_iff i g hi hg BC BY K hC hY b).symm
    | inr y =>
      exact (MarkedAdjunctionBoundary.lower_mem_iff i f hi hf BC BX K hC hX (p y)).trans
        ((hmatch y).trans
          (MarkedAdjunctionBoundary.lower_mem_iff i g hi hg BC BY K hC hY (q y)).symm)

theorem exists_compatible_chart_cell
    (i : A → B) (f : A → X) (g : A → Y) (j : A → P) (p : P → X) (q : P → Y)
    (hpf : ∀ a, p (j a) = f a) (hqg : ∀ a, q (j a) = g a)
    (hp : IsOpenEmbedding p) (hq : IsOpenEmbedding q)
    (hi : Injective i) (hf : Injective f) (hg : Injective g)
    (BC : Set B) (BX : Set X) (BY : Set Y) (K : Set A)
    (hC : ∀ a, i a ∈ BC ↔ a ∈ K)
    (hX : ∀ a, f a ∈ BX ↔ a ∈ K) (hY : ∀ a, g a ∈ BY ↔ a ∈ K)
    (hmatch : ∀ y, p y ∈ BX ↔ q y ∈ BY)
    (hmodel : ∀ x : AdjunctionSpace i f,
      ∃ e : OpenPartialHomeomorph (AdjunctionSpace i f) Model,
        x ∈ e.source ∧ Compatible e (MarkedAdjunctionBoundary.quotientSet i f BC BX))
    (b : B) :
    ∃ e : OpenPartialHomeomorph (AdjunctionSpace i g) Model,
      adjunctionCell i g b ∈ e.source ∧
        Compatible e (MarkedAdjunctionBoundary.quotientSet i g BC BY) := by
  let : Nonempty (AdjunctionSpace i j) := ⟨adjunctionCell i j b⟩
  obtain ⟨e, he, hcomp⟩ := hmodel (adjunctionCell i f b)
  have hl := OpenAdjunctionAtlasTransfer.isOpenEmbedding_leftMap i f j p hpf hp hi hf
  have hr := OpenAdjunctionAtlasTransfer.isOpenEmbedding_rightMap i g j q hqg hq hi hg
  refine ⟨ActualAttachmentAtlas.transportChart _ hl _ hr e,
    ActualAttachmentAtlas.transportChart_mem _ hl _ hr e (adjunctionCell i j b) he, ?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  intro z hz
  exact (hcomp _ hz).trans
    (mapped_mem_iff i f g j p q hpf hqg hi hf hg BC BX BY K hC hX hY hmatch z)

/-- Every actual target quotient point receives a chart whose entire
source identifies normal zero with the explicit marked quotient subset. -/
theorem exists_compatible_chart
    (i : A → B) (f : A → X) (g : A → Y) (j : A → P) (p : P → X) (q : P → Y)
    (hpf : ∀ a, p (j a) = f a) (hqg : ∀ a, q (j a) = g a)
    (hp : IsOpenEmbedding p) (hq : IsOpenEmbedding q)
    (hi : Injective i) (hf : Injective f) (hg : Injective g) (hgClosed : IsClosed (range g))
    (BC : Set B) (BX : Set X) (BY ParentBoundary : Set Y) (K : Set A)
    (hC : ∀ a, i a ∈ BC ↔ a ∈ K)
    (hX : ∀ a, f a ∈ BX ↔ a ∈ K) (hY : ∀ a, g a ∈ BY ↔ a ∈ K)
    (hmatch : ∀ y, p y ∈ BX ↔ q y ∈ BY)
    (houtside : ∀ y, y ∉ range g → (y ∈ BY ↔ y ∈ ParentBoundary))
    (hparent : ∀ y : Y, ∃ e : OpenPartialHomeomorph Y Model,
      y ∈ e.source ∧ Compatible e ParentBoundary)
    (hmodel : ∀ x : AdjunctionSpace i f,
      ∃ e : OpenPartialHomeomorph (AdjunctionSpace i f) Model,
        x ∈ e.source ∧ Compatible e (MarkedAdjunctionBoundary.quotientSet i f BC BX))
    (z : AdjunctionSpace i g) :
    ∃ e : OpenPartialHomeomorph (AdjunctionSpace i g) Model,
      z ∈ e.source ∧ Compatible e (MarkedAdjunctionBoundary.quotientSet i g BC BY) := by
  classical
  induction z using Quot.ind with
  | mk z =>
    cases z with
    | inl b =>
      exact exists_compatible_chart_cell i f g j p q hpf hqg hp hq hi hf hg
        BC BX BY K hC hX hY hmatch hmodel b
    | inr y =>
      by_cases hy : y ∈ range g
      · obtain ⟨a, rfl⟩ := hy
        change ∃ e : OpenPartialHomeomorph (AdjunctionSpace i g) Model,
          adjunctionLower (i := i) g (g a) ∈ e.source ∧ _
        rw [← adjunction_coherence i g a]
        exact exists_compatible_chart_cell i f g j p q hpf hqg hp hq hi hf hg
          BC BX BY K hC hX hY hmatch hmodel (i a)
      · let a : AdjunctionOffTrace.ParentAway g := ⟨y, hy⟩
        let : Nonempty (AdjunctionOffTrace.ParentAway g) := ⟨a⟩
        have hs : IsOpenEmbedding (Subtype.val : AdjunctionOffTrace.ParentAway g → Y) :=
          hgClosed.isOpen_compl.isOpenEmbedding_subtypeVal
        have ht := AdjunctionOffTrace.isOpenEmbedding_parentAwayMap i g hi hgClosed
        obtain ⟨e, he, hcomp⟩ := hparent y
        refine ⟨ActualAttachmentAtlas.transportChart _ hs _ ht e,
          ActualAttachmentAtlas.transportChart_mem _ hs _ ht e a he, ?_⟩
        apply ActualAttachmentBoundary.transportChart_compatible
        intro w hw
        exact (hcomp w.val hw).trans ((houtside w.val w.property).symm.trans
          (MarkedAdjunctionBoundary.lower_mem_iff i g hi hg BC BY K hC hY w.val).symm)

end Poincare4D.CompatibleAdjunctionTransfer
