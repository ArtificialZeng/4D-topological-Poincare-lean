import DerivedChartNormBridge

noncomputable section
open Set Metric Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyDerivedHandlePair LashofNormChartBridge

namespace DSTopCellShell

abbrev E4 := EuclideanSpace ℝ (Fin 4)

theorem subsingleton_roundSecond : Subsingleton (EuclideanSpace ℝ (Fin (4 - 4))) := by
  have h : (4 - 4 : ℕ) = 0 := rfl
  rw [h]
  infer_instance

attribute [local instance] subsingleton_roundSecond

/-- A point with both coordinates strictly inside the unit balls is interior to the round core. -/
theorem mem_interior_roundCore {x : RoundFactors 4}
    (h1 : ‖x.1‖ < 1) (h2 : ‖x.2‖ < 1) : x ∈ interior (roundCore 4) := by
  have hcont : Continuous (fun y : RoundFactors 4 => ‖y.1‖) :=
    continuous_norm.comp continuous_fst
  have hcont2 : Continuous (fun y : RoundFactors 4 => ‖y.2‖) :=
    continuous_norm.comp continuous_snd
  have hopen : IsOpen {y : RoundFactors 4 | ‖y.1‖ < 1 ∧ ‖y.2‖ < 1} :=
    (isOpen_lt hcont continuous_const).inter (isOpen_lt hcont2 continuous_const)
  exact interior_maximal (by intro y hy; exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩) hopen ⟨h1, h2⟩

end DSTopCellShell
