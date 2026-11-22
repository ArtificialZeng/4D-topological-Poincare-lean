import B2CStatementsR3b
import B2SLiteralLocalBirth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.B2S Poincare4D
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
#print MorseNormalChart
#check morseNorm
#check morseQuadratic
#print birth
#check ContinuousLinearEquiv.smulOfNeZero
#check ContinuousLinearMap.proj
#check hasFDerivAt_pi
#check hasFDerivAt_pi'
#check PartialDiffeomorph.toOpenPartialHomeomorph
#check OpenPartialHomeomorph.contDiffAt_symm
#check OpenPartialHomeomorph.restrOpen
#check contMDiffOn_iff_contDiffOn
#check OpenPartialHomeomorph.symm_symm
#check contDiffOn_iff_contDiffAt
#check ContDiffAt.eventually_contDiffAt
#check SmoothnessAt.isLocalDiffeomorphAt
#check secondCountableTopology_of_countable_cover
#check sigmaCompactSpace_of_locallyCompact_secondCountable
