import SupportedOpenUnionTarget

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

include hC hO hr in
lemma caller_domain_subset (tag : Bool) : callerSourceDomain Oc Og rho tag ⊆
    overlapFamilyDomain D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
      (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements tag := by
  intro p hp
  cases tag
  · exact ⟨hO hp.1,ball_subset_ball hr hp.2⟩
  · exact ⟨hC hp.1,ball_subset_ball hr hp.2⟩

lemma caller_domain_scale (tag : Bool) (t : I) : MapsTo (tubeNormalScale t)
    (callerSourceDomain Oc Og rho tag) (callerSourceDomain Oc Og rho tag) :=
  tube_normal_scale_product _ _ t

include hOc hOg in
lemma caller_source_open (tag : Bool) : IsOpen (callerSourceDomain Oc Og rho tag) := by
  cases tag
  · exact hOg.prod isOpen_ball
  · exact hOc.prod isOpen_ball

include hOc hOg hC hO hr in
/-- Restrict the actual physical embedding, retaining the supplied endpoint map. -/
lemma caller_endpoint_open_embedding (tag : Bool) : IsOpenEmbedding
    (fun p : callerSourceDomain Oc Og rho tag => supportedFamilyEndpoint D B H Q P tag p.val) := by
  have hs := caller_domain_subset D B H Lold Cx Q P RC RO E Cs Oc Og rho hC hO hr tag
  cases tag
  · have hsub : callerSourceDomain Oc Og rho false ⊆
        Cs.localization.refinements.opposing.room.coordinate.base ×ˢ
          ball (0:ℂ) Cs.localization.refinements.opposing.room.coordinate.radius :=
      fun p hp => overlap_opposing_domain D B H Q P RC RO E _ _ Cs.matching
        Cs.localization.refinements (hs hp)
    let inc := Set.inclusion hsub
    have hi : IsOpenEmbedding inc := IsOpenEmbedding.of_comp inc
      (Cs.localization.refinements.opposing.room.coordinate.base_open.prod isOpen_ball).isOpenEmbedding_subtypeVal
      (caller_source_open Oc Og rho hOc hOg false).isOpenEmbedding_subtypeVal
    exact (Cs.localization.refinements.opposing.room.physical_open_embedding 1
      (Cs.localization.refinements.opposing.room.coordinate.time_contains ⟨zero_le_one,le_rfl⟩)).comp hi
  · have hsub : callerSourceDomain Oc Og rho true ⊆
        Cs.localization.refinements.cap.room.coordinate.base ×ˢ
          ball (0:ℂ) Cs.localization.refinements.cap.room.coordinate.radius :=
      fun p hp => overlap_cap_domain D B H Q P RC RO E _ _ Cs.matching
        Cs.localization.refinements (hs hp)
    let inc := Set.inclusion hsub
    have hi : IsOpenEmbedding inc := IsOpenEmbedding.of_comp inc
      (Cs.localization.refinements.cap.room.coordinate.base_open.prod isOpen_ball).isOpenEmbedding_subtypeVal
      (caller_source_open Oc Og rho hOc hOg true).isOpenEmbedding_subtypeVal
    exact (Cs.localization.refinements.cap.room.physical_open_embedding 1
      (Cs.localization.refinements.cap.room.coordinate.time_contains ⟨zero_le_one,le_rfl⟩)).comp hi

include hOc hOg hC hO hr in
lemma caller_tube_open (tag : Bool) : IsOpen (callerTubeImage D B H Q P Oc Og rho tag) := by
  have hi := caller_endpoint_open_embedding D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hr tag
  have he : range (fun p : callerSourceDomain Oc Og rho tag => supportedFamilyEndpoint D B H Q P tag p.val) =
      callerTubeImage D B H Q P Oc Og rho tag := by ext x; simp [callerTubeImage]
  exact he ▸ hi.isOpen_range

/-- Actual inverse endpoint chart, obtained from the restricted physical embedding. -/
def callerTubeChart (tag : Bool) : callerSourceDomain Oc Og rho tag ≃ₜ
    callerTubeImage D B H Q P Oc Og rho tag :=
  (caller_endpoint_open_embedding D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hr tag).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (by ext x; simp [callerTubeImage]))

lemma caller_tube_chart_value (tag : Bool) (p : callerSourceDomain Oc Og rho tag) :
    (callerTubeChart D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hr tag p).val =
      supportedFamilyEndpoint D B H Q P tag p.val := rfl

include hC hO hr in
lemma caller_tubes_disjoint : Disjoint (callerTubeImage D B H Q P Oc Og rho true)
    (callerTubeImage D B H Q P Oc Og rho false) := by
  apply D.tube_images_disjoint.mono
  · rintro x ⟨p,hp,rfl⟩
    exact overlap_family_old_image D B H Q P RC RO E _ _ Cs.matching Cs.localization.refinements true
      (caller_domain_subset D B H Lold Cx Q P RC RO E Cs Oc Og rho hC hO hr true hp)
  · rintro x ⟨p,hp,rfl⟩
    exact overlap_family_old_image D B H Q P RC RO E _ _ Cs.matching Cs.localization.refinements false
      (caller_domain_subset D B H Lold Cx Q P RC RO E Cs Oc Og rho hC hO hr false hp)

include hC hO in
lemma caller_zero_value (tag : Bool) (z : ℂ) (hz : z ∈ if tag = true then Oc else Og) :
    supportedFamilyEndpoint D B H Q P tag (z,0) = familyMap cap g tag z := by
  cases tag
  · exact Cs.localization.refinements.opposing.room.physical_zero 1
      (Cs.localization.refinements.opposing.room.coordinate.time_contains ⟨zero_le_one,le_rfl⟩) z (hO hz)
  · exact Cs.localization.refinements.cap.room.physical_zero 1
      (Cs.localization.refinements.cap.room.coordinate.time_contains ⟨zero_le_one,le_rfl⟩) z (hC hz)

end Poincare4D.ActualSupportedOpenUnionHomotopy
#print axioms Poincare4D.ActualSupportedOpenUnionHomotopy.caller_endpoint_open_embedding
#print axioms Poincare4D.ActualSupportedOpenUnionHomotopy.callerTubeChart
