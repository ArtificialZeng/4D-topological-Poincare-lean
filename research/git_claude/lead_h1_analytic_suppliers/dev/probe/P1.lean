import HCCollar
import HTCollar
import HTEquivalence
import HCFlow
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
#check @height
#print height
#check @openSubtypePartialDiffeomorph
#check @DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
#check @mfderiv_subtype_coe_Icc_one
#check @contMDiff_subtypeVal_Icc
#check @neatLevelTarget_holds
#check @NativeBoundaryFlow.exists_capped_complete_solution_family
#print PartialDiffeomorph
#check @openSubtypePartialDiffeomorph_target
#print bottom
#print top
#print CappedCylinder
#check @Poincare4D.RegularSlabFields.exists_interior_local_field
#check @Poincare4D.RegularSlabFields.exists_local_horizontal_transport
#check @hc_uniform_capped_flow
#print nativeModel
end Poincare4D.H1.Handle
