import GivenJetsSupportedFamily
import GivenAssemblyCompatibility
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualGlobalPlumbingPasting
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem given_jets_global_compatibility (d : ℂ → X) (S : Set ℂ) (hS : IsCompact S)
    (P : IsolatedDoublePointPacket d S)
    (hcenters : ∀ i : P.representatives,i.val.val.1∈interior S ∧ i.val.val.2∈interior S)
    (J : PlumbingJetData d S P) : ∃ G : CompatiblePlumbingData d S P,G.jets=J := by
  obtain ⟨W,hW⟩ := given_jets_supported_family d S P hcenters J
  obtain ⟨G,hG⟩ := assemble_compatibility_preserving_jets (assemble_actual_family W) hS hcenters
  exact ⟨G,hG.trans hW⟩
end Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
