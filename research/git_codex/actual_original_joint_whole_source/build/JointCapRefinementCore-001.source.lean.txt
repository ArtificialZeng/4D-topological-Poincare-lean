import JointOppositeAvoidanceCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalJointWholeSource
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalFiniteSelfPlumbing
open ActualOriginalCutOpposingSelfPlumbing ActualOriginalInteriorSelfPlumbing
open ActualOriginalJointPlumbing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual cap-only refinement; both other records are LITERALLY unchanged.
The original source branches are recorded explicitly; HEq compares native normal
forms whose TYPES depend on those branch markings, not a weakened chart image. -/
theorem refine_cap_models (cap g : ℂ → X) (hcap : ContMDiff IPlane JFour ∞ cap)
    (hg : ContMDiff IPlane JFour ∞ g) (S C : Set ℂ) (hC : IsCompact C)
    (J : JointFinitePlumbing cap g S C) :
    ∃ J' : JointFinitePlumbing cap g S C,
      J'.mixed=J.mixed ∧ J'.opposingSelf=J.opposingSelf ∧
      (∀ q, J'.capSelf.leftPoint q=J.capSelf.leftPoint q ∧
        J'.capSelf.rightPoint q=J.capSelf.rightPoint q ∧
        HEq (J'.capSelf.localData q).localData.plumbing.normalForm
          (J.capSelf.localData q).localData.plumbing.normalForm ∧
        (J'.capSelf.localData q).localData.plumbing.radius<
          (J.capSelf.localData q).localData.plumbing.radius ∧
        (J'.capSelf.localData q).localData.neighborhood⊆
          (J.capSelf.localData q).localData.neighborhood∩(g '' C)ᶜ ∧
        selfCell (J'.capSelf.localData q)⊆selfCell (J.capSelf.localData q)) ∧
      (∀ q, Disjoint (J'.capSelf.localData q).localData.neighborhood (g '' C)) := by
  let : Finite (MixedPairs cap g S C) := J.mixed.finite_pairs.to_subtype
  let : Finite (SelfCenters cap S) := J.capSelf.finite_images.to_subtype
  let : Finite (SelfCenters g C) := J.opposingSelf.finite_images.to_subtype
  have hAvoid := capSelfImagesAvoidOpposingTarget_holds X cap g S C J
  have hOpen : IsOpen (g '' C)ᶜ := (hC.image hg.continuous).isClosed.isOpen_compl
  have hCenter (q : SelfCenters cap S) : q.val∈(g '' C)ᶜ :=
    fun hz => Set.disjoint_left.mp hAvoid q.property hz
  choose P _hLeft _hRight hChart hRadius hN hCell using
    (fun q : SelfCenters cap S => selfPlumbingShrinkTarget_holds X cap hcap S
      (J.capSelf.leftPoint q) (J.capSelf.rightPoint q) q.val (J.capSelf.localData q)
      (g '' C)ᶜ hOpen (hCenter q))
  have hF (q : SelfCenters cap S) :
      selfFootprints (P q)⊆selfFootprints (J.capSelf.localData q) :=
    union_subset_union (closedBall_subset_closedBall (hRadius q).le)
      (closedBall_subset_closedBall (hRadius q).le)
  have hD : Pairwise (fun q q' =>
      Disjoint (P q).localData.neighborhood (P q').localData.neighborhood) := by
    intro q q' hne
    exact (J.capSelf.neighborhoods_disjoint hne).mono
      (fun _ hz => (hN q hz).1) (fun _ hz => (hN q' hz).1)
  have hAvoidN : ∀ q, Disjoint (P q).localData.neighborhood (g '' C) := by
    intro q
    exact Set.disjoint_left.mpr (fun _ hz hzG => (hN q hz).2 hzG)
  let Ac : FiniteSelfAvoidingAtlas cap S ∅ := {
    finite_images := J.capSelf.finite_images
    leftPoint := J.capSelf.leftPoint
    rightPoint := J.capSelf.rightPoint
    left_mem := J.capSelf.left_mem
    right_mem := J.capSelf.right_mem
    source_distinct := J.capSelf.source_distinct
    left_value := J.capSelf.left_value
    right_value := J.capSelf.right_value
    all_preimages := J.capSelf.all_preimages
    localData := P
    neighborhoods_disjoint := hD
    cells_disjoint := by
      intro q q' hne
      exact (J.capSelf.cells_disjoint hne).mono (hCell q) (hCell q')
    source_unions_disjoint := by
      intro q q' hne
      exact (J.capSelf.source_unions_disjoint hne).mono (hF q) (hF q')
    avoids_obstacle := fun _ => disjoint_empty _
    compact_support := isCompact_iUnion (fun q => mixedCell_isCompact (P q).localData) }
  have hNsub : ∀ i, jointNeighborhoods J.mixed Ac J.opposingSelf i⊆
      jointNeighborhoods J.mixed J.capSelf J.opposingSelf i := by
    rintro (p|qc|qg) z hz
    · exact hz
    · exact (hN qc hz).1
    · exact hz
  have hCellSub : ∀ i, jointCells J.mixed Ac J.opposingSelf i⊆
      jointCells J.mixed J.capSelf J.opposingSelf i := by
    rintro (p|qc|qg)
    · exact Subset.rfl
    · exact hCell qc
    · exact Subset.rfl
  have hCapSub : ∀ i, capFootprints J.mixed Ac i⊆capFootprints J.mixed J.capSelf i := by
    rintro (p|q)
    · exact Subset.rfl
    · exact hF q
  let J' : JointFinitePlumbing cap g S C := {
    mixed := J.mixed
    mixed_recognized := J.mixed_recognized
    capSelf := Ac
    opposingSelf := J.opposingSelf
    neighborhoods_disjoint := by
      intro i j hne
      exact (J.neighborhoods_disjoint hne).mono (hNsub i) (hNsub j)
    cells_disjoint := by
      intro i j hne
      exact (J.cells_disjoint hne).mono (hCellSub i) (hCellSub j)
    cap_source_disjoint := by
      intro i j hne
      exact (J.cap_source_disjoint hne).mono (hCapSub i) (hCapSub j)
    opposing_source_disjoint := J.opposing_source_disjoint
    cap_feet_interior := fun i => (hCapSub i).trans (J.cap_feet_interior i)
    opposing_feet_interior := J.opposing_feet_interior
    compact_support := by
      apply isCompact_iUnion
      rintro (p|qc|qg)
      · exact mixedCell_isCompact (J.mixed.localData p)
      · exact mixedCell_isCompact (P qc).localData
      · exact mixedCell_isCompact (J.opposingSelf.localData qg).localData }
  exact ⟨J',rfl,rfl,fun q => ⟨rfl,rfl,heq_of_eq (hChart q),hRadius q,hN q,hCell q⟩,hAvoidN⟩

end Poincare4D.ActualOriginalJointWholeSource
#print axioms Poincare4D.ActualOriginalJointWholeSource.refine_cap_models
