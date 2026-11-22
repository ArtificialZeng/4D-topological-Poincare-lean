import B2CStripFormulaR3b
import B2CBirthCoordinateChartR3b
import B2SNativeBirthField
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.B2S Poincare4D Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.ModelField
#check MorseNormalChart.pullback_push_modelY
#check MorseNormalChart.push_apply_of_mem
#check MorseNormalChart.modelY
#check MorseNormalChart.push
#check MorseNormalChart.mem_of_pushFun_bumpY_ne_zero
#check MorseNormalChart.pushFun_bumpY_chart_eq_one
#check MorseNormalChart.bumpY
#print modelPart
#print bumpFun
#print glued
#check fderiv_birth
#check birthD
#check RelativeGradientFlow
#check modelChange
#check mkRelativeGradientFlow
#check nativeFlowOfCompleteFamily
#check PiLp.norm_sq_eq_of_L2
#check mul_div_cancel_left₀
