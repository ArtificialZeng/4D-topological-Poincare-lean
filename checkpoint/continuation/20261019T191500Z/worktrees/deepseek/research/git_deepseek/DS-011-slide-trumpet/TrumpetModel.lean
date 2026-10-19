import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.NormedSpace.Basic
import Mathlib.Topology.Algebra.Order.Field

noncomputable section
open Set Filter Topology

namespace DSTubeModel

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Model := ℝ × E3

/-- The model half-space (axial coordinate non-negative). -/
def halfSpace : Set Model := {p | 0 ≤ p.1}

/-- The trumpet (cone) region: axial coordinate above -2, transverse radius below 2 r s. -/
def Umodel (r : ℝ → ℝ) : Set Model := {p | -2 < p.1 ∧ ‖p.2‖ < 2 * r p.1}

/-- The axial chart `s ↦ log (s + 2)` on `(-2, ∞)`. -/
def axial (s : ℝ) : ℝ := Real.log (s + 2)

/-- The radial ball-to-space map `w ↦ w / (1 - ‖w‖)`. -/
def radial (w : E3) : E3 := w / (1 - ‖w‖)

/-- The candidate trumpet map (on the ambient model; its inverse on the cone). -/
def trumpetFun (r : ℝ → ℝ) (p : Model) : Model :=
  (axial p.1, radial (p.2 / (2 * r p.1)))

/-- The candidate inverse. -/
def trumpetInv (r : ℝ → ℝ) (q : Model) : Model :=
  (Real.exp q.1 - 2, (2 * r (Real.exp q.1 - 2)) • radialInv q.2)

/-- The radial inverse `u ↦ u / (1 + ‖u‖)`. -/
def radialInv (u : E3) : E3 := u / (1 + ‖u‖)

end DSTubeModel
