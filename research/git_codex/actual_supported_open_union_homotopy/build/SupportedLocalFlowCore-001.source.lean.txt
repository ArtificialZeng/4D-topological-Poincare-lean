import SupportedOpenTubeCore
import SupportedCellInteriorCore
import OpenPatchGluingCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedOpenUnionHomotopy
open Set Function Filter Metric Topology unitInterval
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalTubeWindows ActualOriginalAttachingCollar
open ActualOriginalOpenWindows ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate
open ActualResidualFamilyPhysicalRoom ActualOriginalSupportedEndpointCollars
open ActualSupportedEndpointMatchingWindows ActualOriginalSupportedOverlap
open ActualSupportedCrossOverlapScaling ActualNativeCellCollapse ActualOriginalOpenNeighborhood
open ActualSupportedSourceCoreControl
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}


def transportFlow {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (f : I × A → A) : I × B → B := fun q => e (f (q.1,e.symm q.2))

lemma transport_flow_continuous {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (f : I × A → A) (hf : Continuous f) : Continuous (transportFlow e f) :=
  e.continuous.comp (hf.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))

lemma transport_flow_formula {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (f : I × A → A) (t : I) (a : A) :
    transportFlow e f (t,e a) = e (f (t,a)) := by simp [transportFlow]

def callerSourceFlow (Oc Og : Set ℂ) (rho : ℝ) (tag : Bool) :
    I × callerSourceDomain Oc Og rho tag → callerSourceDomain Oc Og rho tag :=
  fun q => ⟨tubeNormalScale q.1 q.2.val,caller_domain_scale Oc Og rho tag q.1 q.2.property⟩

lemma caller_source_flow_continuous (Oc Og : Set ℂ) (rho : ℝ) (tag : Bool) :
    Continuous (callerSourceFlow Oc Og rho tag) :=
  (tube_normal_scale_joint_continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

variable (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Lold : WindowLocalizedResidualTubes D B H)
  (Cx : AllOriginalCrossCollapses D B H Lold)
  (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
  (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
  (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
  (Cs : SupportedCrossOverlapScaling D B H Lold Cx Q P RC RO E)


variable (Oc Og : Set ℂ) (rho : ℝ)
  (hOc : IsOpen Oc) (hOg : IsOpen Og)
  (hC : Oc ⊆ Cs.localization.refinements.cap.room.coordinate.base)
  (hO : Og ⊆ Cs.localization.refinements.opposing.room.coordinate.base)
  (hr : rho ≤ overlapCommonRadius D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
    (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements)

def callerTubeFlow (tag : Bool) : I × callerTubeImage D B H Q P Oc Og rho tag →
    callerTubeImage D B H Q P Oc Og rho tag :=
  transportFlow (callerTubeChart D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hr tag)
    (callerSourceFlow Oc Og rho tag)

lemma caller_tube_flow_continuous (tag : Bool) :
    Continuous (callerTubeFlow D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hr tag) :=
  transport_flow_continuous _ _ (caller_source_flow_continuous Oc Og rho tag)

lemma caller_tube_flow_formula (tag : Bool) (p : ℂ × ℂ)
    (hp : p ∈ callerSourceDomain Oc Og rho tag)
    (hx : supportedFamilyEndpoint D B H Q P tag p ∈ callerTubeImage D B H Q P Oc Og rho tag)
    (t : I) :
    (callerTubeFlow D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hr tag
      (t,⟨supportedFamilyEndpoint D B H Q P tag p,hx⟩)).val =
      supportedFamilyEndpoint D B H Q P tag (tubeNormalScale t p) := by
  let e := callerTubeChart D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hr tag
  have he : (⟨supportedFamilyEndpoint D B H Q P tag p,hx⟩ : callerTubeImage D B H Q P Oc Og rho tag) = e ⟨p,hp⟩ :=
    Subtype.ext rfl
  change (transportFlow e (callerSourceFlow Oc Og rho tag) _).val = _
  rw [he,transport_flow_formula]
  rfl

end Poincare4D.ActualSupportedOpenUnionHomotopy
#print axioms Poincare4D.ActualSupportedOpenUnionHomotopy.caller_tube_flow_formula
