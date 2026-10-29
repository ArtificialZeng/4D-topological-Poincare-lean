import SupportedOuterZeroTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedOuterClipZeroFamily
open Set Function Filter Metric Topology unitInterval
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalTubeWindows ActualOriginalAttachingCollar
open ActualOriginalOpenWindows ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate
open ActualResidualFamilyPhysicalRoom ActualOriginalSupportedEndpointCollars
open ActualSupportedEndpointMatchingWindows ActualOriginalSupportedOverlap
open ActualSupportedCrossOverlapScaling ActualNativeCellCollapse ActualOriginalOpenNeighborhood
open ActualSupportedSourceCoreControl ActualSupportedOpenUnionHomotopy ActualOuterOnlySourceClip
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

lemma family_radius_positive {rc rg : ℝ} (hc : 0 < rc) (hg : 0 < rg) (tag : Bool) :
    0 < familyRadius rc rg tag := by cases tag <;> assumption

lemma family_disk_eq (rc rg : ℝ) (tag : Bool) :
    closedBall (0:ℂ) (familyRadius rc rg tag) = familySource (closedBall 0 rc) (closedBall 0 rg) tag := by
  cases tag <;> rfl

lemma clip_zero_source_continuous {rc rg : ℝ} (hc : 0 < rc) (hg : 0 < rg) (tag : Bool) :
    Continuous (clipZeroSource rc rg tag) := by
  have h : Continuous (fun q : I × (ℂ × ℂ) => ((q.1:ℝ),q.2.1)) := by fun_prop
  exact ((outer_homotopy_continuous (family_radius_positive hc hg tag)).comp h).prodMk continuous_const

variable (rc rg : ℝ) {cap g : ℂ → X}
  {J : JointFinitePlumbing cap g (closedBall 0 rc) (closedBall 0 rg)}
  (D : ResidualTubePair cap g (closedBall 0 rc) (closedBall 0 rg) J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Lold : WindowLocalizedResidualTubes D B H)
  (Cx : AllOriginalCrossCollapses D B H Lold)
  (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
  (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
  (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
  (Cs : SupportedCrossOverlapScaling D B H Lold Cx Q P RC RO E)


lemma produce_outer_caller_rooms (hc : 0 < rc) (hg : 0 < rg) (hResidual : ResidualEmbedded J) :
    ∃ _ : OuterOnlyInvariantRoom rc (capResidual J) Cs.localization.refinements.cap.room.coordinate.base,
    Nonempty (OuterOnlyInvariantRoom rg (opposingResidual J) Cs.localization.refinements.opposing.room.coordinate.base) := by
  obtain ⟨Cc⟩ := outerOnlyInvariantRoomTarget_holds rc (capResidual J)
    Cs.localization.refinements.cap.room.coordinate.base hc hResidual.1 (fun _ hz => hz.1)
    Cs.localization.refinements.cap.room.coordinate.base_open
    Cs.localization.refinements.cap.room.coordinate.source_contains
  obtain ⟨Cg⟩ := outerOnlyInvariantRoomTarget_holds rg (opposingResidual J)
    Cs.localization.refinements.opposing.room.coordinate.base hg hResidual.2.1 (fun _ hz => hz.1)
    Cs.localization.refinements.opposing.room.coordinate.base_open
    Cs.localization.refinements.opposing.room.coordinate.source_contains
  exact ⟨Cc,⟨Cg⟩⟩

variable (Cc : OuterOnlyInvariantRoom rc (capResidual J) Cs.localization.refinements.cap.room.coordinate.base)
  (Cg : OuterOnlyInvariantRoom rg (opposingResidual J) Cs.localization.refinements.opposing.room.coordinate.base)
  (rho : ℝ) (hRho : 0 < rho)
  (hRhoLe : rho ≤ overlapCommonRadius D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
    (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements)

include hRhoLe in
lemma outer_caller_domain (tag : Bool) : callerSourceDomain Cc.U Cg.U rho tag ⊆
    overlapFamilyDomain D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
      (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements tag := by
  intro p hp
  cases tag
  · exact ⟨Cg.caller_in hp.1,ball_subset_ball hRhoLe hp.2⟩
  · exact ⟨Cc.caller_in hp.1,ball_subset_ball hRhoLe hp.2⟩

include hRho in
lemma outer_caller_clip (tag : Bool) (s : I) : MapsTo (fun p => clipZeroSource rc rg tag (s,p))
    (callerSourceDomain Cc.U Cg.U rho tag) (callerSourceDomain Cc.U Cg.U rho tag) := by
  intro p hp
  cases tag
  · exact ⟨Cg.invariant (s:ℝ) s.property hp.1,mem_ball_self hRho⟩
  · exact ⟨Cc.invariant (s:ℝ) s.property hp.1,mem_ball_self hRho⟩

include hRho hRhoLe in
lemma local_zero_clip_continuous (hc : 0 < rc) (hg : 0 < rg) (tag : Bool) :
    ContinuousOn (localZeroClip rc rg D B H Q P tag) (univ ×ˢ callerSourceDomain Cc.U Cg.U rho tag) := by
  have hm : MapsTo (clipZeroSource rc rg tag) (univ ×ˢ callerSourceDomain Cc.U Cg.U rho tag)
      (overlapFamilyDomain D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
        (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements tag) := by
    intro q hq
    exact outer_caller_domain rc rg D B H Lold Cx Q P RC RO E Cs Cc Cg rho hRhoLe tag
      (outer_caller_clip rc rg D B H Lold Cx Q P RC RO E Cs Cc Cg rho hRho tag q.1 hq.2)
  cases tag
  · exact (Cs.localization.refinements.opposing.room.physical_native_smooth 1
      (Cs.localization.refinements.opposing.room.coordinate.time_contains ⟨zero_le_one,le_rfl⟩)).continuousOn.comp
      (clip_zero_source_continuous hc hg false).continuousOn
      (fun q hq => overlap_opposing_domain D B H Q P RC RO E _ _ Cs.matching Cs.localization.refinements (hm hq))
  · exact (Cs.localization.refinements.cap.room.physical_native_smooth 1
      (Cs.localization.refinements.cap.room.coordinate.time_contains ⟨zero_le_one,le_rfl⟩)).continuousOn.comp
      (clip_zero_source_continuous hc hg true).continuousOn
      (fun q hq => overlap_cap_domain D B H Q P RC RO E _ _ Cs.matching Cs.localization.refinements (hm hq))

include hRho in
lemma local_zero_clip_in_tube (tag : Bool) (s : I) (p : ℂ × ℂ)
    (hp : p ∈ callerSourceDomain Cc.U Cg.U rho tag) :
    localZeroClip rc rg D B H Q P tag (s,p) ∈ callerTubeImage D B H Q P Cc.U Cg.U rho tag :=
  ⟨clipZeroSource rc rg tag (s,p),outer_caller_clip rc rg D B H Lold Cx Q P RC RO E Cs Cc Cg rho hRho tag s hp,rfl⟩

lemma local_zero_clip_start (tag : Bool) (p : ℂ × ℂ) :
    localZeroClip rc rg D B H Q P tag (0,p) = supportedFamilyEndpoint D B H Q P tag (p.1,0) := by
  unfold localZeroClip clipZeroSource
  rw [show ((0:I):ℝ)=0 by rfl,outer_homotopy_start]

lemma local_zero_clip_finish (tag : Bool) (p : ℂ × ℂ)
    (hp : p ∈ callerSourceDomain Cc.U Cg.U rho tag) :
    localZeroClip rc rg D B H Q P tag (1,p) ∈ originalCore cap g (closedBall 0 rc) (closedBall 0 rg) := by
  cases tag
  · have he : localZeroClip rc rg D B H Q P false (1,p) = g (outerOnlyClip rg p.1) := by
      change supportedFamilyEndpoint D B H Q P false (outerOnlyHomotopy rg (1,p.1),0) = _
      rw [Cg.geometry.finish]
      exact Cs.localization.refinements.opposing.room.physical_zero 1
        (Cs.localization.refinements.opposing.room.coordinate.time_contains ⟨zero_le_one,le_rfl⟩) _
        (Cg.caller_in (Cg.endpoint_in hp.1).1)
    exact Or.inr ⟨_,Cg.geometry.clip_range (mem_univ p.1),he.symm⟩
  · have he : localZeroClip rc rg D B H Q P true (1,p) = cap (outerOnlyClip rc p.1) := by
      change supportedFamilyEndpoint D B H Q P true (outerOnlyHomotopy rc (1,p.1),0) = _
      rw [Cc.geometry.finish]
      exact Cs.localization.refinements.cap.room.physical_zero 1
        (Cs.localization.refinements.cap.room.coordinate.time_contains ⟨zero_le_one,le_rfl⟩) _
        (Cc.caller_in (Cc.endpoint_in hp.1).1)
    exact Or.inl ⟨_,Cc.geometry.clip_range (mem_univ p.1),he.symm⟩

variable (SC : SupportedSourceCoreControl D B H Lold Cx Q P RC RO E Cs)

include SC in
lemma local_zero_clip_fixed_disk (hc : 0 < rc) (hg : 0 < rg) (tag : Bool) (s : I) (z : ℂ)
    (hz : z ∈ familySource (closedBall 0 rc) (closedBall 0 rg) tag) :
    localZeroClip rc rg D B H Q P tag (s,(z,0)) = familyMap cap g tag z := by
  have hd : z ∈ closedBall (0:ℂ) (familyRadius rc rg tag) := family_disk_eq rc rg tag ▸ hz
  change supportedFamilyEndpoint D B H Q P tag (outerOnlyHomotopy (familyRadius rc rg tag) ((s:ℝ),z),0) = _
  rw [outer_homotopy_fixed (family_radius_positive hc hg tag) (s:ℝ) hd]
  exact SC.zero_value tag z hz

include SC hRhoLe in
lemma local_zero_clip_cell_agreement (hc : 0 < rc) (hg : 0 < rg) (tag : Bool)
    (j : JointIndex cap g (closedBall 0 rc) (closedBall 0 rg)) (p : ℂ × ℂ)
    (hp : p ∈ callerSourceDomain Cc.U Cg.U rho tag)
    (hx : supportedFamilyEndpoint D B H Q P tag p ∈ jointCells J.mixed J.capSelf J.opposingSelf j) (s : I) :
    localZeroClip rc rg D B H Q P tag (s,p) =
      (Cx.cells.homotopy j (1,⟨supportedFamilyEndpoint D B H Q P tag p,hx⟩)).val := by
  have hpNew := outer_caller_domain rc rg D B H Lold Cx Q P RC RO E Cs Cc Cg rho hRhoLe tag hp
  have hz := SC.overlap_source tag j p hpNew hx
  have hd : p.1 ∈ closedBall (0:ℂ) (familyRadius rc rg tag) := family_disk_eq rc rg tag ▸ hz
  have he : localZeroClip rc rg D B H Q P tag (s,p) = supportedFamilyEndpoint D B H Q P tag (p.1,0) := by
    change supportedFamilyEndpoint D B H Q P tag (outerOnlyHomotopy (familyRadius rc rg tag) ((s:ℝ),p.1),0) = _
    rw [outer_homotopy_fixed (family_radius_positive hc hg tag) (s:ℝ) hd]
  have hCell := Cs.cell_agreement tag j p hpNew hx 1
  rw [Cs.finish] at hCell
  exact he.trans hCell.symm

end Poincare4D.ActualSupportedOuterClipZeroFamily
#print axioms Poincare4D.ActualSupportedOuterClipZeroFamily.local_zero_clip_cell_agreement
