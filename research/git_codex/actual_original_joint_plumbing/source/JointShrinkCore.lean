import JointCentreCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalJointPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalFiniteSelfPlumbing
open ActualOriginalCutOpposingSelfPlumbing ActualOriginalInteriorSelfPlumbing

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- Convert the actual translated-source certificate to the centered closed foot. -/
theorem actual_left_foot {f g : ℂ → X} {S C : Set ℂ} {x y : ℂ} {q : X}
    (P : IsolatedMixedPlumbing f g S C x y q) :
    closedBall x P.plumbing.radius⊆S := by
  intro z hz
  have hu : z-x∈closedBall (0:ℂ) P.plumbing.radius := by
    simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using hz
  have heq : x+(z-x)=z := by abel
  simpa only [heq] using P.left_actual_source (z-x) hu

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem actual_right_foot {f g : ℂ → X} {S C : Set ℂ} {x y : ℂ} {q : X}
    (P : IsolatedMixedPlumbing f g S C x y q) :
    closedBall y P.plumbing.radius⊆C := by
  intro z hz
  have hu : z-y∈closedBall (0:ℂ) P.plumbing.radius := by
    simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using hz
  have heq : y+(z-y)=z := by abel
  simpa only [heq] using P.right_actual_source (z-y) hu

/-- Strict shrinking gives an ENTIRE closed foot in the interior, with no
regularity assumption on the actual source set. -/
theorem strict_foot_interior {S : Set ℂ} {x : ℂ} {r R : ℝ}
    (hR : r<R) (hS : closedBall x R⊆S) : closedBall x r⊆interior S :=
  (closedBall_subset_ball hR).trans (isOpen_ball.subset_interior_iff.mpr
    (ball_subset_closedBall.trans hS))

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem self_feet_mapsTo {f : ℂ → X} {S : Set ℂ} {x y : ℂ} {q : X}
    (P : IsolatedSelfPlumbing f S x y q) :
    MapsTo f (selfFootprints P) P.localData.neighborhood := by
  rintro z (hz|hz)
  · exact left_source_mapsTo P.localData hz
  · exact right_source_mapsTo P.localData hz

/-- One ALL-kind physical separation, then actual chart-preserving shrinking.
No global separation/injection/interior-foot success assumption is introduced. -/
theorem jointFinitePlumbingTarget_holds : jointFinitePlumbingTarget := by
  intro X _ _ _ _ cap g hcap hg S C Q Ac Ag
  let : Finite (MixedPairs cap g S C) := Q.finite_pairs.to_subtype
  let : Finite (SelfCenters cap S) := Ac.finite_images.to_subtype
  let : Finite (SelfCenters g C) := Ag.finite_images.to_subtype
  obtain ⟨V,hOpen,hCenter,hDisj⟩ := finite_injective_open_separation
    (jointCenter cap g S C) (jointCentersInjectiveTarget_holds X cap g S C Q Ac Ag)
  choose Pm _hMC hMR hMN _hMcell using
    (fun p : MixedPairs cap g S C => mixedPlumbingShrinkTarget_holds X cap g hcap hg
      S C p.val.1 p.val.2 (cap p.val.1) (Q.localData p)
      (V (Sum.inl p)) (hOpen _) (hCenter _))
  choose Pc _hCL _hCR _hCC hCR hCN _hCcell using
    (fun q : SelfCenters cap S => selfPlumbingShrinkTarget_holds X cap hcap S
      (Ac.leftPoint q) (Ac.rightPoint q) q.val (Ac.localData q)
      (V (Sum.inr (Sum.inl q))) (hOpen _) (hCenter _))
  choose Pg _hGL _hGR _hGC hGR hGN _hGcell using
    (fun q : SelfCenters g C => selfPlumbingShrinkTarget_holds X g hg C
      (Ag.leftPoint q) (Ag.rightPoint q) q.val (Ag.localData q)
      (V (Sum.inr (Sum.inr q))) (hOpen _) (hCenter _))
  have hmD : Pairwise (fun p p' => Disjoint (Pm p).neighborhood (Pm p').neighborhood) := by
    intro p p' hne
    exact (@hDisj (Sum.inl p) (Sum.inl p') (fun heq => hne (Sum.inl.inj heq))).mono
      (fun _ hz => (hMN p hz).2) (fun _ hz => (hMN p' hz).2)
  have hcD : Pairwise (fun q q' =>
      Disjoint (Pc q).localData.neighborhood (Pc q').localData.neighborhood) := by
    intro q q' hne
    exact (@hDisj (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inl q')) (fun heq => hne (Sum.inl.inj (Sum.inr.inj heq)))).mono
      (fun _ hz => (hCN q hz).2) (fun _ hz => (hCN q' hz).2)
  have hgD : Pairwise (fun q q' =>
      Disjoint (Pg q).localData.neighborhood (Pg q').localData.neighborhood) := by
    intro q q' hne
    exact (@hDisj (Sum.inr (Sum.inr q)) (Sum.inr (Sum.inr q')) (fun heq => hne (Sum.inr.inj (Sum.inr.inj heq)))).mono
      (fun _ hz => (hGN q hz).2) (fun _ hz => (hGN q' hz).2)
  let Q' : FiniteMixedPlumbingFamily cap g S C := {
    finite_pairs := Q.finite_pairs
    physical_image_injective := Q.physical_image_injective
    localData := Pm
    neighborhoods_disjoint := hmD
    cells_disjoint := by
      intro p p' hne
      exact (hmD hne).mono (mixedCell_subset_neighborhood _) (mixedCell_subset_neighborhood _)
    left_source_disjoint := by
      intro p p' hne
      exact Set.disjoint_left.mpr (fun _ hz hz' =>
        Set.disjoint_left.mp (hmD hne) (left_source_mapsTo _ hz) (left_source_mapsTo _ hz'))
    right_source_disjoint := by
      intro p p' hne
      exact Set.disjoint_left.mpr (fun _ hz hz' =>
        Set.disjoint_left.mp (hmD hne) (right_source_mapsTo _ hz) (right_source_mapsTo _ hz'))
    compact_support := isCompact_iUnion (fun p => mixedCell_isCompact (Pm p)) }
  let Ac' : FiniteSelfAvoidingAtlas cap S ∅ := {
    finite_images := Ac.finite_images
    leftPoint := Ac.leftPoint
    rightPoint := Ac.rightPoint
    left_mem := Ac.left_mem
    right_mem := Ac.right_mem
    source_distinct := Ac.source_distinct
    left_value := Ac.left_value
    right_value := Ac.right_value
    all_preimages := Ac.all_preimages
    localData := Pc
    neighborhoods_disjoint := hcD
    cells_disjoint := by
      intro q q' hne
      exact (hcD hne).mono (mixedCell_subset_neighborhood _) (mixedCell_subset_neighborhood _)
    source_unions_disjoint := by
      intro q q' hne
      exact Set.disjoint_left.mpr (fun _ hz hz' =>
        Set.disjoint_left.mp (hcD hne) (self_feet_mapsTo _ hz) (self_feet_mapsTo _ hz'))
    avoids_obstacle := fun _ => disjoint_empty _
    compact_support := isCompact_iUnion (fun q => mixedCell_isCompact (Pc q).localData) }
  let Ag' : FiniteSelfAvoidingAtlas g C (cap '' S) := {
    finite_images := Ag.finite_images
    leftPoint := Ag.leftPoint
    rightPoint := Ag.rightPoint
    left_mem := Ag.left_mem
    right_mem := Ag.right_mem
    source_distinct := Ag.source_distinct
    left_value := Ag.left_value
    right_value := Ag.right_value
    all_preimages := Ag.all_preimages
    localData := Pg
    neighborhoods_disjoint := hgD
    cells_disjoint := by
      intro q q' hne
      exact (hgD hne).mono (mixedCell_subset_neighborhood _) (mixedCell_subset_neighborhood _)
    source_unions_disjoint := by
      intro q q' hne
      exact Set.disjoint_left.mpr (fun _ hz hz' =>
        Set.disjoint_left.mp (hgD hne) (self_feet_mapsTo _ hz) (self_feet_mapsTo _ hz'))
    avoids_obstacle := by
      intro q
      exact (Ag.avoids_obstacle q).mono (fun _ hz => (hGN q hz).1) Subset.rfl
    compact_support := isCompact_iUnion (fun q => mixedCell_isCompact (Pg q).localData) }
  have hNV : ∀ i, jointNeighborhoods Q' Ac' Ag' i⊆V i := by
    rintro (p|qc|qg) z hz
    · exact (hMN p hz).2
    · exact (hCN qc hz).2
    · exact (hGN qg hz).2
  have hND : Pairwise (fun i j =>
      Disjoint (jointNeighborhoods Q' Ac' Ag' i) (jointNeighborhoods Q' Ac' Ag' j)) := by
    intro i j hne
    exact (hDisj hne).mono (hNV i) (hNV j)
  have hCellN : ∀ i, jointCells Q' Ac' Ag' i⊆jointNeighborhoods Q' Ac' Ag' i := by
    rintro (p|qc|qg)
    · exact mixedCell_subset_neighborhood (Pm p)
    · exact mixedCell_subset_neighborhood (Pc qc).localData
    · exact mixedCell_subset_neighborhood (Pg qg).localData
  have hCapMaps : ∀ i, MapsTo cap (capFootprints Q' Ac' i)
      (jointNeighborhoods Q' Ac' Ag' (Sum.elim Sum.inl (fun q => Sum.inr (Sum.inl q)) i)) := by
    rintro (p|q)
    · exact left_source_mapsTo (Pm p)
    · exact self_feet_mapsTo (Pc q)
  have hGMaps : ∀ i, MapsTo g (opposingFootprints Q' Ag' i)
      (jointNeighborhoods Q' Ac' Ag' (Sum.elim Sum.inl (fun q => Sum.inr (Sum.inr q)) i)) := by
    rintro (p|q)
    · exact right_source_mapsTo (Pm p)
    · exact self_feet_mapsTo (Pg q)
  have hCapIdx : Injective (Sum.elim Sum.inl (fun q : SelfCenters cap S =>
      Sum.inr (Sum.inl q)) : (MixedPairs cap g S C⊕SelfCenters cap S)→JointIndex cap g S C) := by
    rintro (p|q) (p'|q') heq <;> simp_all
  have hGIdx : Injective (Sum.elim Sum.inl (fun q : SelfCenters g C =>
      Sum.inr (Sum.inr q)) : (MixedPairs cap g S C⊕SelfCenters g C)→JointIndex cap g S C) := by
    rintro (p|q) (p'|q') heq <;> simp_all
  refine ⟨{
    mixed := Q'
    mixed_recognized := finiteMixedPairRecognitionTarget_holds X cap g S C Q'
    capSelf := Ac'
    opposingSelf := Ag'
    neighborhoods_disjoint := hND
    cells_disjoint := fun i j hne => (hND hne).mono (hCellN i) (hCellN j)
    cap_source_disjoint := ?_
    opposing_source_disjoint := ?_
    cap_feet_interior := ?_
    opposing_feet_interior := ?_
    compact_support := ?_ }⟩
  · intro i j hne
    exact Set.disjoint_left.mpr (fun _ hz hz' =>
      Set.disjoint_left.mp (hND (hCapIdx.ne hne)) (hCapMaps i hz) (hCapMaps j hz'))
  · intro i j hne
    exact Set.disjoint_left.mpr (fun _ hz hz' =>
      Set.disjoint_left.mp (hND (hGIdx.ne hne)) (hGMaps i hz) (hGMaps j hz'))
  · rintro (p|q)
    · exact strict_foot_interior (hMR p) (actual_left_foot (Q.localData p))
    · exact union_subset
        (strict_foot_interior (hCR q) ((actual_left_foot (Ac.localData q).localData).trans (Ac.localData q).left_subset))
        (strict_foot_interior (hCR q) ((actual_right_foot (Ac.localData q).localData).trans (Ac.localData q).right_subset))
  · rintro (p|q)
    · exact strict_foot_interior (hMR p) (actual_right_foot (Q.localData p))
    · exact union_subset
        (strict_foot_interior (hGR q) ((actual_left_foot (Ag.localData q).localData).trans (Ag.localData q).left_subset))
        (strict_foot_interior (hGR q) ((actual_right_foot (Ag.localData q).localData).trans (Ag.localData q).right_subset))
  · apply isCompact_iUnion
    rintro (p|qc|qg)
    · exact mixedCell_isCompact (Pm p)
    · exact mixedCell_isCompact (Pc qc).localData
    · exact mixedCell_isCompact (Pg qg).localData

end Poincare4D.ActualOriginalJointPlumbing
#print axioms Poincare4D.ActualOriginalJointPlumbing.jointFinitePlumbingTarget_holds
