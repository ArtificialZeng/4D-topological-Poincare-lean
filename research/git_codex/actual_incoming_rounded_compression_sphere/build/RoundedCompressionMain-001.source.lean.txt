import RoundedCompressionCore
import CompressionHemisphereRankMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIncomingJointCollar

/-- All original premises only. The actual source projection theorem is now
proved and discharged; no conditional immersion or desired sphere remains. -/
theorem actualRoundedCompressionSphereTarget_holds : actualRoundedCompressionSphereTarget :=
  originalRoundedCompression_from_source_projection
    ActualCompressionHemisphereRank.original_capCoord_derivative_injective

end Poincare4D.ActualIncomingJointCollar
#print axioms Poincare4D.ActualIncomingJointCollar.actualRoundedCompressionSphereTarget_holds
