import Mathlib.Topology.MetricSpace.Bounded

namespace Poincare4D

/-- A relation is represented by its graph in a product. -/
abbrev Relation (X Y : Type*) := Set (X × Y)

/-- The values related to a fixed point of the first space. -/
def leftFiber {X Y : Type*} (R : Relation X Y) (x : X) : Set Y :=
  {y | (x, y) ∈ R}

/-- The points related to a fixed point of the second space. -/
def rightFiber {X Y : Type*} (R : Relation X Y) (y : Y) : Set X :=
  {x | (x, y) ∈ R}

end Poincare4D
