import ActualRetainedQuotient
import ActualSBDefiningData

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CorrectedPresentation
open Set Topology FiniteBranchingPlumbingTower PlacementContractR3 ActualSBDefining

variable {T : LevelTree} (D : SBDefiningData T)

theorem limit_sub_original_interiors (n : ℕ) :
    D.limitSet ⊆ ⋃ v, interior (D.region n v) := by
  intro x hx
  obtain ⟨v,hv⟩ := mem_iUnion.mp (mem_iInter.mp hx (n+1))
  exact mem_iUnion.mpr ⟨(T.children (n+1) v).1, D.nested n v hv⟩

theorem finiteModel_not_mem_limit (n : ℕ) (x : PlacementContractR3.Stage T n) :
    (D.finiteModel n x).val ∉ D.limitSet :=
  fun h => (D.finiteModel n x).property (limit_sub_original_interiors D n h)

/-- The original finite point map is a genuine embedding in the defining quotient. -/
theorem actual_finitePoint_embedding (hregion : D.region = definingRegion T) (n : ℕ) :
    IsEmbedding (D.finitePoint n) := by
  let : T2Space D.K := definingQuotientT2 D hregion
  have hc : Continuous (D.finitePoint n) :=
    D.q.continuous.comp (continuous_subtype_val.comp (D.finiteModel n).continuous)
  have hi : Function.Injective (D.finitePoint n) := by
    intro x y he
    apply (D.finiteModel n).injective
    apply Subtype.ext
    exact (quotient_singleton_off_limit D hregion (finiteModel_not_mem_limit D n y)
      (D.finiteModel n x).val).mp he
  exact (hc.isClosedEmbedding hi).isEmbedding

/-- Stable finite-stage coverage with no successful chosen defining datum input. -/
theorem actual_original_stableFinitePoint_cover (T : LevelTree)
    (hT : CoreCassonTarget.NoTerminalVertices T)
    (y : (actualSBDefiningData T hT).Retained) :
    ∃ (n : ℕ) (z : PlacementContractR3.Stage T n),
      y.val = (actualSBDefiningData T hT).finitePoint n z ∧
      y ∈ interior ((actualSBDefiningData T hT).retainedFiniteImage n) :=
  actual_stableFinitePoint_cover _ (actualSBDefiningData_region T hT) y

def actual_original_retainedHomeomorph (T : LevelTree)
    (hT : CoreCassonTarget.NoTerminalVertices T) :
    rawRetained (actualSBDefiningData T hT) ≃ₜ (actualSBDefiningData T hT).Retained :=
  actualRetainedHomeomorph _ (actualSBDefiningData_region T hT)

theorem actual_original_retainedHomeomorph_read (T : LevelTree)
    (hT : CoreCassonTarget.NoTerminalVertices T)
    (x : rawRetained (actualSBDefiningData T hT)) :
    (actual_original_retainedHomeomorph T hT x).val = (actualSBDefiningData T hT).q x.val :=
  rfl

end Poincare4D.CorrectedPresentation
