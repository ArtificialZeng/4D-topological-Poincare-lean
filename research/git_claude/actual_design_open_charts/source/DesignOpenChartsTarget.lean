import DesignLevelTube

/-!
# CL-ACTUAL-DESIGN-OPEN-CHARTS: frozen targets (standardness lane, leaf S4d)

Consumer row: "3D charts as `OpenPartialHomeomorph (S¹ × ℂ)` on an open neighbourhood, as `levelProd` needs", in
`coord/handoffs/CL-STANDARDNESS-STEP1-CONSUMER-SPEC-20261107.md` (`3ca06d928`). `Whitehead.levelProd e h` turns a 3D
chart `e : OpenPartialHomeomorph (S¹ × ℂ) (S¹ × ℂ)` and a level homeomorphism `h` into the 4D chart consumed by
`nearHomeomorphism_of_standardLevelStages`.

* `toPair a = (a.1, a.2)` reads a coface parameter as a point of `S¹ × ℂ`.
* **`childOpenChartTarget`.** Every S4b child chart is the restriction of a global homeomorphism of `S¹ × ℂ`.
* **`openStageChartTarget`.** Along the ORIGINAL tree, every standard stage parametrization `stdPath T D w` is the
  restriction of an `OpenPartialHomeomorph (S¹ × ℂ) (S¹ × ℂ)`. Its source contains the closed model torus
  `{‖z‖ ≤ 2}`, and its image of that torus is exactly the stage tube.

Not claimed: the 4D level charts and Cantor levels, the decomposition map, `hvert`/`hslab`, Theorem 7.4 for the
design, Casson standardness, DET or Poincaré.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignOpenCharts

open Set Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualDepthDesign
open Poincare4D.ActualDesignDatum (childChart)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- A coface parameter, read as a point of `S¹ × ℂ`. -/
def toPair (a : Parameters) : Real.Angle × ℂ := (a.1, (a.2 : ℂ))

/-- **Every child chart is the restriction of a global homeomorphism of `S¹ × ℂ`.** -/
def childOpenChartTarget : Prop :=
  ∀ {n : ℕ} (sign : Fin n → Bool) (k : Fin n),
    ∃ Ψ : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ), ∀ b : Parameters, Ψ (toPair b) = toPair (childChart sign k b)

/-- **Every standard stage parametrization is the restriction of an open partial homeomorphism of `S¹ × ℂ`.** -/
def openStageChartTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T D),
    ∃ e : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ),
      {x : Real.Angle × ℂ | ‖x.2‖ ≤ 2} ⊆ e.source ∧
      (∀ a : Parameters, e (toPair a) = toPair (stdPath T D w a)) ∧
      e '' {x : Real.Angle × ℂ | ‖x.2‖ ≤ 2} = toPair '' range (stdPath T D w)

end Poincare4D.ActualDesignOpenCharts

#print axioms Poincare4D.ActualDesignOpenCharts.childOpenChartTarget
#print axioms Poincare4D.ActualDesignOpenCharts.openStageChartTarget
