import DifferentialGeometry.Topology.Homeomorph.RadialCompactification
import DifferentialGeometry.Topology.InvarianceOfDomainManifold
import DifferentialGeometry.Topology.Manifold.ModelTransport
import Init
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Basic.Real.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD	{m}	{← findOLean m}"
