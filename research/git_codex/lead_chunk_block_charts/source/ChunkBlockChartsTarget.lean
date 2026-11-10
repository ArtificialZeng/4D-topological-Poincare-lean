import CompactBlockStageTarget
import Mathlib.Topology.Constructions

/-!
LEAD-CX-H7 fallback target. The output is the glued product model, NOT P × I.
No marked identification of that model with P × I is assumed or proved here.
See STATEMENT.md for the exact missing geometric normalization.
-/
noncomputable section
set_option autoImplicit false
open Set Topology

namespace Poincare4D.ChunkBlockCharts
universe u v

/-- Raw compact chunk products and a prescribed seam relation. The normal form
is an equality test in W, not a family of charts in a pre-existing target.
`line` records whole product lines, so the index bound is stronger than a bound
on the number of pieces meeting at a single seam point. -/
structure ChunkProducts (W : Type u) [TopologicalSpace W]
    (F : ℕ → Type v) [∀ i, TopologicalSpace (F i)] where
  Z : ℕ → Set W
  compact : ∀ i, IsCompact (Z i)
  locallyFinite : LocallyFinite Z
  cover : ∀ w : W, ∃ i, w ∈ Z i
  product : ∀ i, Z i ≃ₜ (F i × unitInterval)
  seam : Setoid (Σ i, F i × unitInterval)
  normalForm : ∀ (i j) (a : F i × unitInterval) (b : F j × unitInterval),
    seam.r ⟨i, a⟩ ⟨j, b⟩ ↔
      ((product i).symm a : W) = ((product j).symm b : W)
  face : ∀ (i j) (a : F i × unitInterval) (b : F j × unitInterval),
    i ≠ j → seam.r ⟨i, a⟩ ⟨j, b⟩ →
      (a.2 = 1 ∧ b.2 = 0) ∨ (a.2 = 0 ∧ b.2 = 1)
  line : Setoid (Σ i, F i)
  seam_line : ∀ (i j) (a : F i × unitInterval) (b : F j × unitInterval),
    seam.r ⟨i, a⟩ ⟨j, b⟩ → line.r ⟨i, a.1⟩ ⟨j, b.1⟩
  consecutive : ∀ a b, line.r a b →
    a.1 = b.1 ∨ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1

/-- The quotient of the disjoint raw prisms by the specified face seams,
with its quotient topology. This is not identified with a marked P × I. -/
abbrev GluedProducts {W : Type u} [TopologicalSpace W]
    {F : ℕ → Type v} [∀ i, TopologicalSpace (F i)] (D : ChunkProducts W F) :=
  Quotient D.seam

/-- Strongest output frozen in this packet: a faithful quotient realization
and compact block charts to it, preserving every original chunk coordinate.
The consumer's P × I conclusion remains OPEN. -/
def chunkBlockChartsTarget : Prop :=
  ∀ {W : Type u} [TopologicalSpace W] [T2Space W]
    {F : ℕ → Type v} [∀ i, TopologicalSpace (F i)] (D : ChunkProducts W F),
    ∃ E : W ≃ₜ GluedProducts D,
      (∀ i (a : F i × unitInterval),
        E ((D.product i).symm a : W) = Quotient.mk D.seam ⟨i, a⟩) ∧
      ∃ C : CompactBlockStage.CompactBlockCharts W (GluedProducts D),
        C.B = D.Z ∧ ∀ i (x : C.B i), (C.chart i x : GluedProducts D) = E (x : W)

end Poincare4D.ChunkBlockCharts
