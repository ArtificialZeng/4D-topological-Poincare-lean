import HNFCMain
import HNFAssembly
import HNFSignControl
import H1AChain
import H1ASuppliers

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- HA0c, with all three analytic suppliers discharged. -/
theorem handleNormalFormTarget_holds : handleNormalFormTarget U :=
  handleNormalFormTarget_of_HNF hnf_signControlTarget_holds hnf_coordinatesTarget_holds hnf_domainTarget_holds

/-- The frozen H1 model-existence target, with no normal-form hypothesis. -/
theorem handleModelExistsTargetR21_holds : handleModelExistsTargetR21 U :=
  handleModelExistsTargetR21_of_normalForm handleNormalFormTarget_holds

/-- Both H1 handle modes, with all accepted suppliers composed. -/
theorem handleNeatTargetR2_holds : ∀ mode, handleNeatTargetR2 U mode :=
  handleNeatTargetR2_of_normalForm handleNormalFormTarget_holds

end Poincare4D.H1.Handle
