import NativeNoCommonTrajectories

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

#check @relative_flow_eq_of_agree
#check @relative_flow_eq_of_agree_neg
#check @RelativeGradientFlow.exists_exit_asc
#check @RelativeGradientFlow.f_flow_le_f_p_of_posPart_eq_zero
#check @RelativeGradientFlow.f_flow_eq_sub_of_levels
#check @RelativeGradientFlow.f_flow_eq_sub_of_avoid_uIcc
#check @RelativeGradientFlow.flow_level_unique
#check @RelativeGradientFlow.sub_le_f_flow
#check @RelativeGradientFlow.le_f_flow_of_nonpos
#check @RelativeGradientFlow.f_flow_antitone
#check @RelativeGradientFlow.f_flow_le
#check @GradientLikeStrip.rightTube
#check @GradientLikeStrip.leftTube
#check @rightTube_eq
#check @leftTube_eq
#check @GradientLikeStrip.dfV_eq_neg_one_of_level
#check @MorseNormalChart.morseNorm_le_of_sq_le
#check @morseNormalForm_split
#check @morseNorm_sq_eq_negPart_add_posPart
#check @ModelField.morseNorm_nonneg
#check @GradientLikeStrip.rm_pos
#check @GradientLikeStrip.hrm
#check @GradientLikeStrip.f_mem_Ioo

end Poincare4D.NativeRelativeCriticalSwap
