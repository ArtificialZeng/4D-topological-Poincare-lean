import OriginalFamilyCrossAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval BigOperators
namespace Poincare4D.ActualOriginalFamilyCrossPreparation
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
open CleanSphereArcs WhiskeredWhitney SignedWhitneyFillings SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries DifferentialGeometry.Topology
attribute [local instance] TopologicalSpace.Opens.instChartedSpace




open ActualOriginalFamilyBoundaryAvoidance ActualOriginalCrossDiskResidualNext
open ActualTargetCurveRankExclusion ActualMovableFiniteSheets
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover

/-- Genuine one-disk step against the current original finite family: all
other disks remain fixed and all original target-boundary avoidance is retained. -/
theorem prepare_one_original_family_disk
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {ι : Type} [Fintype ι] {r s : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
    {Q : Opens X} {S₂ : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
    {a : NormalBall r} {b : NormalBall s}
    (A : ι → TubeArcData O T Q S₂ a b)
    (C : ∀ i, WholeCollar O T Q S₂ a b (A i))
    (F : ι → C(Lens,X)) (N : ι → Set WholeWhitneyCollar.Plane)
    (B : ∀ i, ProtectedGenericDisk (C i) (F i) (N i))
    (havoid : ∀ i j, i≠j → Disjoint ((B i).beta '' (planeCoordinates⁻¹'lens))
      (range (circleMap (A j).arcs.pair))) (k : ι) :
    ∃ (V : Set ℂ) (Bnew : ProtectedGenericDisk (C k) (F k) (N k)),
      (IsOpen V ∧ (planeCoordinates⁻¹'frontier lens)⊆V ∧
        V⊆planeCoordinates⁻¹'interior (B k).K ∧
        V⊆planeCoordinates⁻¹'interior Bnew.K ∧ EqOn Bnew.beta (B k).beta V ∧
        RelativeReplacement (B k).beta Bnew.beta
          ((planeCoordinates⁻¹'interior lens)\closure V)) ∧
      (∀ j, k≠j → Disjoint (Bnew.beta '' (planeCoordinates⁻¹'lens))
        (range (circleMap (A j).arcs.pair))) ∧
      ∀ j, k≠j →
        {p : ℂ × ℂ | p.1∈planeCoordinates⁻¹'lens ∧ p.2∈planeCoordinates⁻¹'lens ∧
          Bnew.beta p.1=(B j).beta p.2}.Finite := by
  classical
  let J := {j : ι // j≠k}
  let e : J → ℂ → X := fun j => (B j.val).beta
  let K : J → Set ℂ := fun _ => planeCoordinates⁻¹'lens
  have hS : IsCompact (planeCoordinates⁻¹'lens) := compact_coordinate_preimage isCompact_lens
  have hAS : planeCoordinates⁻¹'frontier lens ⊆ planeCoordinates⁻¹'lens := by
    intro z hz
    exact isClosed_lens.closure_eq ▸ hz.1
  have hfront : ∀ j z, z∈planeCoordinates⁻¹'frontier lens → (B k).beta z∉e j '' K j := by
    intro j z hz hhit
    have hb : (B k).beta z∈range (circleMap (A k).arcs.pair) := by
      rw [←protected_disk_frontier_image (B k)]
      exact ⟨z,hz,rfl⟩
    exact (disjoint_left.mp (havoid j.val k j.property)) hhit hb
  obtain ⟨R⟩ := originalProtectedCrossResidualTarget_holds X r s O T Q S₂ a b
    (A k) (C k) (F k) (N k) (B k) J e K (fun j => (B j.val).smooth) (fun _ => hS) hfront
  let g : J ⊕ (J × Bool) → CellBoundary 3 → X := Sum.elim
    (fun j => e j ∘ lensSphereParameter)
    (fun js => (if js.2 then (A js.1.val).arcs.leftExtension
      else (A js.1.val).arcs.rightExtension) ∘ theta)
  have hg : ∀ j, ContMDiff SphereModel JFour ∞ (g j) := by
    intro j
    rcases j with j | ⟨j,side⟩
    · exact (B j.val).smooth.comp smooth_lensSphereParameter
    · cases side
      · exact (A j.val).arcs.right_smooth.comp smooth_theta
      · exact (A j.val).arcs.left_smooth.comp smooth_theta
  have hmov : ∀ j q, q∈originalMixedCoincidences (B k).beta (g j) (planeCoordinates⁻¹'lens) →
      q.1∈(planeCoordinates⁻¹'interior lens)\closure R.V := by
    intro j q hq
    rcases j with j | ⟨j,side⟩
    · apply (R.old_movable j q.1 hq.1.1 ?_).2
      refine ⟨lensSphereParameter q.2, ?_, hq.2.symm⟩
      change lensSphereParameter q.2∈planeCoordinates⁻¹'lens
      exact range_lensSphereParameter ▸ mem_range_self q.2
    · have hb : g (Sum.inr (j,side)) q.2∈range (circleMap (A j.val).arcs.pair) := by
        rw [circle_range_eq_extension_images]
        have ht : theta q.2∈Icc (0:ℝ) 1 := range_theta ▸ mem_range_self q.2
        cases side
        · exact Or.inr ⟨theta q.2,ht,rfl⟩
        · exact Or.inl ⟨theta q.2,ht,rfl⟩
      rw [←protected_disk_frontier_image (B j.val)] at hb
      obtain ⟨w,hw,heq⟩ := hb
      exact (R.old_movable j q.1 hq.1.1 ⟨w,hAS hw,heq.trans hq.2.symm⟩).2
  have hfrontcompact : IsCompact (planeCoordinates⁻¹'frontier lens) :=
    compact_coordinate_preimage (isCompact_lens.of_isClosed_subset isClosed_frontier
      (fun z hz => isClosed_lens.closure_eq ▸ hz.1))
  obtain ⟨β,hβ,hr,hi,ht,hn,hb,hrep,hmixed⟩ :=
    movableFiniteFixedSheetsPreparationTarget_holds X (J ⊕ (J × Bool)) g (B k).beta hg (B k).smooth
      (planeCoordinates⁻¹'lens) (planeCoordinates⁻¹'lens)
      ((planeCoordinates⁻¹'interior lens)\closure R.V) (planeCoordinates⁻¹'frontier lens)
      hS hS subset_rfl R.open_permitted hfrontcompact hAS
      (B k).rank (B k).interior_target (B k).transverse (B k).no_triples (B k).boundary_clean hmov
  obtain ⟨V,Bnew,hB,hVo,hVf,hVold,hVnew,hEq,hrel,_hcl⟩ :=
    protected_disk_of_actual_replacement (B k) R.V R.open_V R.frontier_V β hβ
      hr hi ht hn hb hrep
  refine ⟨V,Bnew,⟨hVo,hVf,hVold,hVnew,hEq,hrel⟩,?_,?_⟩
  · intro j hkj
    rw [hB,circle_range_eq_extension_images]
    apply disjoint_left.mpr
    rintro y ⟨z,hz,hzy⟩ (⟨t,htt,hty⟩ | ⟨t,htt,hty⟩)
    · exact target_curve_disjoint_of_native_mixed β (A j).arcs.leftExtension hβ
        (A j).arcs.left_smooth (planeCoordinates⁻¹'lens)
        (hmixed (Sum.inr (⟨j,hkj.symm⟩,true))) z hz t htt (hzy.trans hty.symm)
    · exact target_curve_disjoint_of_native_mixed β (A j).arcs.rightExtension hβ
        (A j).arcs.right_smooth (planeCoordinates⁻¹'lens)
        (hmixed (Sum.inr (⟨j,hkj.symm⟩,false))) z hz t htt (hzy.trans hty.symm)
  · intro j hkj
    rw [hB]
    exact finite_lens_parameter_pairs β (B j).beta hβ (B j).smooth
      (hmixed (Sum.inl ⟨j,hkj.symm⟩))

end Poincare4D.ActualOriginalFamilyCrossPreparation
