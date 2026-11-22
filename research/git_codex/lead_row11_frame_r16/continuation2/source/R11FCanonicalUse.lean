import R11FCanonicalH5
import R11FFitEquiv

noncomputable section

namespace Poincare4D.R11F

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open OriginalCountableMorseDecomposition Section10Skeleton H2R5PortBridge
open H3 H45 H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (C : CanonicalReturns seed)

/-- The single compatible atlas is selected only after separation is proved.
All its charts, extensions and belts therefore keep the same witness. -/
def canonicalAtlas (h : canonicalRoomsLeaf C) :
    { atlas : CanonicalChartFamily C // CanonicalRooms C atlas } :=
  ⟨h.choose,h.choose_spec⟩

theorem canonicalChartFamily_iff :
    Nonempty (CanonicalChartFamily C) ↔
      (∀ i j, canonicalBProductFitLeaf C i j) ∧ (∀ i j, canonicalXProductFitLeaf C i j) := by
  constructor
  · rintro ⟨D⟩
    exact ⟨fun i j => (canonicalB_fit_iff_marked C i j).2 ⟨D.b i j⟩,
      fun i j => (canonicalX_fit_iff_marked C i j).2 ⟨D.x i j⟩⟩
  · rintro ⟨b,x⟩
    exact ⟨⟨fun i j => ((canonicalB_fit_iff_marked C i j).1 (b i j)).some,
      fun i j => ((canonicalX_fit_iff_marked C i j).1 (x i j)).some⟩⟩

theorem canonicalH5_moves_active_hit (A : ActiveCanonicalReturns seed)
    (D : CanonicalH5Output A.returns) :
    (D.moves.b.side.whitney (A.i+1)).map 1 (A.returns.bFirst A.i A.j).val ≠
      (A.returns.bFirst A.i A.j).val := by
  let m := D.charts.bMove A.returns A.i A.j
  rw [D.moves.b.agree A.i A.j 1 _ m.first_in_support]
  exact fun h => m.first_moves (Subtype.ext h)

theorem canonicalFrozenBelts_empty (A : ActiveCanonicalReturns seed)
    (b : CanonicalBAction A.returns) :
    IsEmpty (FinalBeltDataR4 A.returns.joint.flowExport.flow A.returns.h3.toR3.a b.Bmove b.whitney) :=
  frozen_belts_active_b_impossible A.returns.h3.toR3 b (A.i+1) A.j

/-- The local contract is unchanged for an old wrapper providing the same
literal returned chart. No equality of the two placement records is required. -/
theorem canonicalB_marked_iff_old_same_return (Ho : H4OutputR4 C.h3) (i : ℕ) (j : C.BIndex i)
    (h : C.bReturn i j = Ho.Hm.chosen i j) :
    canonicalBMarkedDiskLeaf C i j ↔ bMarkedDiskLeaf C.h3 Ho i j := by
  change Nonempty (MarkedDisk (C.bReturn i j) (C.bRead i j)
    (range (C.bD i j)) (range (C.bA i j)) (C.bSheets i) (C.bFirst i j) (C.bSecond i j)) ↔ _
  rw [h]
  rfl

theorem canonicalX_marked_iff_old_same_return (Ho : H4OutputR4 C.h3) (i : ℕ) (j : C.XIndex i)
    (h : C.xReturn i j = Ho.H.Xchosen i j) :
    canonicalXMarkedDiskLeaf C i j ↔ xMarkedDiskLeaf C.h3 Ho i j := by
  change Nonempty (MarkedDisk (C.xReturn i j) (C.xRead i j)
    (range (C.xD i j)) (range (C.xA i j)) (C.xSheets i) (C.xFirst i j) (C.xSecond i j)) ↔ _
  rw [h]
  rfl

end Poincare4D.R11F
