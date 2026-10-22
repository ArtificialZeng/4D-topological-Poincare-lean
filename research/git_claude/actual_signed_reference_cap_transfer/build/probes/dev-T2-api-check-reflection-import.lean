import OriginalReferenceRawTarget
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
open Poincare4D.ActualSmoothMorseNormalProducts (E2 E3)
#check @Submodule.reflection_sub
example : DifferentialGeometry.Topology.CellBoundary 3 = ↥{x : E3 | ‖x‖ = 1} := rfl
#check @PartialDiffeomorph.contMDiffOn_invFun
