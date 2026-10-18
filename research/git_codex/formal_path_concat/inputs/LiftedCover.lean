import Pieces
import ClosedRepresentativePasting
import FormalSpatialGerms

noncomputable section
open Set Function
open LashofFormalSpatialGerms
open PunctureSmoothing PunctureSmoothing.Microbundle

namespace DS028

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {P : Type*} [TopologicalSpace P]
  {X : Set M}

/-- The lifted left half in the base of the family bundle over a spatial open set. -/
def liftLeft (W : TopologicalSpace.Opens M) : Set ((P × unitInterval) × W) :=
  {a | (a.1.2 : ℝ) ≤ 1/2}

/-- The lifted right half. -/
def liftRight (W : TopologicalSpace.Opens M) : Set ((P × unitInterval) × W) :=
  {a | (1/2 : ℝ) ≤ a.1.2}

theorem isClosed_liftLeft (W : TopologicalSpace.Opens M) : IsClosed (liftLeft (P := P) W) :=
  isClosed_le (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)) continuous_const

theorem isClosed_liftRight (W : TopologicalSpace.Opens M) : IsClosed (liftRight (P := P) W) :=
  isClosed_le continuous_const (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))

theorem lift_cover (W : TopologicalSpace.Opens M) :
    liftLeft (P := P) W ∪ liftRight (P := P) W = univ := by
  ext a
  simp only [liftLeft, liftRight, mem_union, mem_setOf_eq, mem_univ, iff_true]
  exact le_total (a.1.2 : ℝ) (1/2)

end DS028
