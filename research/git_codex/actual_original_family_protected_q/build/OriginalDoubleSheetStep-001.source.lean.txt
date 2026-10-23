import OriginalFamilyMixedAlgebra
import MovingCollarIsolation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval BigOperators
namespace Poincare4D.ActualOriginalFamilyProtectedQ
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
open CleanSphereArcs WhiskeredWhitney SignedWhitneyFillings SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries DifferentialGeometry.Topology
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualNativeDualClearingNext ActualOriginalFamilyMixedPosition

open ActualOriginalFamilyCrossPreparation ActualOriginalFamilyBoundaryAvoidance
open ActualOriginalCrossDiskResidualNext ActualOriginalCollarSheetIsolation
open ActualTargetCurveRankExclusion ActualMovableFiniteSheets
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover

/-- Process one original disk. The old finite surface-hit set is genuinely
supplied by previous steps; all other whole disks remain fixed. -/
theorem prepare_one_original_family_double_sheet
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {ι : Type} [Fintype ι] {r s : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
    {Q : Opens X} {S₂ : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
    {a : NormalBall r} {b : NormalBall s}
    (A : ι → TubeArcData O T Q S₂ a b)
    (gammaL gammaR : ι → ℝ → CellBoundary 3)
    (E : ∀ i, OpenTwoMatchedEdges O T Q S₂ a b (A i) (gammaL i) (gammaR i))
    (W : ∀ i, OpenWholeCollar O T Q S₂ a b (E i))
    (F : ι → C(Lens,X)) (N : ι → Set WholeWhitneyCollar.Plane)
    (B : ∀ i, ProtectedGenericDisk (W i).collar (F i) (N i))
    (hW : ∀ i, RichBoundaryGeometry (W i))
    (f g : C(CleanSphereArcs.SphereTwo,X))
    (hf : ∀ u, f u = normalSlice O T a (cellBoundary3Sphere.symm u))
    (hg : ∀ u, g u = normalSlice Q S₂ b (cellBoundary3Sphere.symm u))
    (harcs : ∀ i, SphereSheetArcConclusion f g
      ((A i).arcs.leftExtension 0) ((A i).arcs.leftExtension 1) (A i).arcs.pair)
    (havoid : ∀ i j, i≠j → Disjoint ((B i).beta '' (planeCoordinates⁻¹'lens))
      (range (circleMap (A j).arcs.pair)))
    (hfg : (range (normalSlice O T a) ∩ range (normalSlice Q S₂ b)).Finite)
    (t : Finset ι) (k : ι) (hkt : k∉t)
    (hfinite : ∀ j∈t, (originalInteriorSheetPairs (B j).beta (normalSlice O T a)).Finite) :
    ∃ (V : Set ℂ) (Bnew : ProtectedGenericDisk (W k).collar (F k) (N k)),
      (IsOpen V ∧ (planeCoordinates⁻¹'frontier lens)⊆V ∧
        V⊆planeCoordinates⁻¹'interior (B k).K ∧
        V⊆planeCoordinates⁻¹'interior Bnew.K ∧ EqOn Bnew.beta (B k).beta V ∧
        RelativeReplacement (B k).beta Bnew.beta
          ((planeCoordinates⁻¹'interior lens)\closure V)) ∧
      (∀ j, k≠j → Disjoint (Bnew.beta '' (planeCoordinates⁻¹'lens))
        (range (circleMap (A j).arcs.pair))) ∧
      (∀ j, k≠j →
        {p : ℂ × ℂ | p.1∈planeCoordinates⁻¹'lens ∧ p.2∈planeCoordinates⁻¹'lens ∧
          Bnew.beta p.1=(B j).beta p.2}.Finite) ∧
      ((originalInteriorSheetPairs Bnew.beta (normalSlice O T a)).Finite ∧
        ∀ q ∈ originalInteriorSheetPairs Bnew.beta (normalSlice O T a),
          ∀ h : normalSlice O T a q.2 = Bnew.beta q.1,
          IsCompl (mfderiv IPlane JFour Bnew.beta q.1).range
            (((tangentTransport h).toContinuousLinearMap.comp
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) JFour (normalSlice O T a) q.2)).range)) ∧
      (∀ j∈t, ∀ z∈planeCoordinates⁻¹'lens, Bnew.beta z∈range (normalSlice O T a) →
        Bnew.beta z∉(B j).beta '' (planeCoordinates⁻¹'lens)) ∧
      (originalInteriorSheetPairs Bnew.beta (normalSlice Q S₂ b)).Finite ∧
      ∀ z, planeCoordinates z∈interior lens → Bnew.beta z∈range (normalSlice O T a) →
        Bnew.beta z∉range (normalSlice Q S₂ b) := by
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
  obtain ⟨G,hGo,hGf,_hGK,hGavoid⟩ :=
    collarIsolationTarget_holds X r s O T Q S₂ a b (A k) (gammaL k) (gammaR k)
      (E k) (W k) (F k) (N k) (B k) (hW k) f g hf hg (harcs k)
  obtain ⟨GM,hGMo,hGMf,_hGMK,hGMavoid⟩ :=
    original_moving_collar_isolation (W k) (B k) f g hg (harcs k)
  obtain ⟨R⟩ := compactObstacleResidualTarget_holds X J (B k).beta (B k).smooth.continuous
    e K (fun j => (B j.val).smooth.continuous) (fun _ => hS) hfront
    (G ∩ GM ∩ planeCoordinates⁻¹'interior (B k).K)
    ((hGo.inter hGMo).inter (isOpen_interior.preimage planeCoordinates.continuous))
    (fun z hz => ⟨⟨hGf hz,hGMf hz⟩,(B k).frontier_K hz⟩)
  let Cwork := (planeCoordinates⁻¹'lens)\R.V
  let U := (planeCoordinates⁻¹'interior lens)\closure R.V
  let Jold := {j : ι // j∈t}
  let Pairs (j : Jold) := {q : ℂ × CellBoundary 3 //
    q∈originalInteriorSheetPairs (B j.val).beta (normalSlice O T a)}
  let (j : Jold) : Fintype (Pairs j) := (hfinite j.val j.property).fintype
  let P := Σ j : Jold, Pairs j
  have hPk (p : P) : p.1.val≠k := fun h => hkt (h ▸ p.1.property)
  let point (p : P) := (B p.1.val).beta p.2.val.1
  have hpoint (p : P) : point p∈e ⟨p.1.val,hPk p⟩ '' K ⟨p.1.val,hPk p⟩ := by
    exact ⟨p.2.val.1,(show planeCoordinates p.2.val.1∈lens from interior_subset p.2.property.1),rfl⟩
  let Common := {y : X // y∈range (normalSlice O T a) ∩ range (normalSlice Q S₂ b)}
  let : Fintype Common := hfg.fintype
  let κ := Bool ⊕ (J ⊕ ((J × Bool) ⊕ (P ⊕ Common)))
  let sheets : κ → CellBoundary 3 → X := Sum.elim (fun side => if side then normalSlice Q S₂ b else normalSlice O T a)
    (Sum.elim (fun j => e j ∘ lensSphereParameter)
      (Sum.elim (fun js => (if js.2 then (A js.1.val).arcs.leftExtension
        else (A js.1.val).arcs.rightExtension) ∘ theta) (Sum.elim (fun p _ => point p) (fun y _ => y.val))))
  have hsheets : ∀ i, ContMDiff SphereModel JFour ∞ (sheets i) := by
    rintro (side | j | ⟨j,side⟩ | p | y)
    · cases side
      · exact normalSlice_smooth O T a
      · exact normalSlice_smooth Q S₂ b
    · exact (B j.val).smooth.comp smooth_lensSphereParameter
    · cases side
      · exact (A j.val).arcs.right_smooth.comp smooth_theta
      · exact (A j.val).arcs.left_smooth.comp smooth_theta
    · exact contMDiff_const
    · exact contMDiff_const
  have hmov : ∀ i q, q∈originalMixedCoincidences (B k).beta (sheets i) Cwork → q.1∈U := by
    rintro (side | j | ⟨j,side⟩ | p | y) q hq
    · refine ⟨R.residual_interior hq.1.1,?_⟩
      intro hcl
      cases side
      · exact hGavoid q.1 (R.closure_sub hcl).1.1 (R.residual_interior hq.1.1) ⟨q.2,hq.2.symm⟩
      · exact hGMavoid q.1 (R.closure_sub hcl).1.2 (R.residual_interior hq.1.1) ⟨q.2,hq.2.symm⟩
    · apply (R.old_movable j q.1 hq.1.1.1 ?_).2
      refine ⟨lensSphereParameter q.2,?_,hq.2.symm⟩
      change lensSphereParameter q.2∈planeCoordinates⁻¹'lens
      exact range_lensSphereParameter ▸ mem_range_self q.2
    · have hb : sheets (Sum.inr (Sum.inr (Sum.inl (j,side)))) q.2∈
          range (circleMap (A j.val).arcs.pair) := by
        rw [circle_range_eq_extension_images]
        have ht : theta q.2∈Icc (0:ℝ) 1 := range_theta ▸ mem_range_self q.2
        cases side
        · exact Or.inr ⟨theta q.2,ht,rfl⟩
        · exact Or.inl ⟨theta q.2,ht,rfl⟩
      rw [←protected_disk_frontier_image (B j.val)] at hb
      obtain ⟨w,hw,heq⟩ := hb
      exact (R.old_movable j q.1 hq.1.1.1 ⟨w,hAS hw,heq.trans hq.2.symm⟩).2
    · exact (R.old_movable ⟨p.1.val,hPk p⟩ q.1 hq.1.1.1 (hq.2.symm ▸ hpoint p)).2
    · refine ⟨R.residual_interior hq.1.1,?_⟩
      intro hcl
      exact hGavoid q.1 (R.closure_sub hcl).1.1 (R.residual_interior hq.1.1)
        (hq.2.symm ▸ y.property.1)
  have hfrontcompact : IsCompact (planeCoordinates⁻¹'frontier lens) :=
    compact_coordinate_preimage (isCompact_lens.of_isClosed_subset isClosed_frontier
      (fun z hz => isClosed_lens.closure_eq ▸ hz.1))
  obtain ⟨β,hβ,hr,hi,ht,hn,hb,hrep,hmixed⟩ :=
    movableFiniteFixedSheetsPreparationTarget_holds X κ sheets (B k).beta hsheets (B k).smooth
      (planeCoordinates⁻¹'lens) Cwork U (planeCoordinates⁻¹'frontier lens)
      hS R.compact_residual (fun _ hz => hz.1) R.open_permitted hfrontcompact hAS
      (B k).rank (B k).interior_target (B k).transverse (B k).no_triples (B k).boundary_clean hmov
  have hcap : ∀ j z, z∈planeCoordinates⁻¹'lens → β z∈e j '' K j → z∈Cwork :=
    R.replacement_capture β hrep
  have hsurfacecap : ∀ q∈originalInteriorSheetPairs β (normalSlice O T a), q.1∈Cwork := by
    intro q hq
    refine ⟨(show planeCoordinates q.1∈lens from interior_subset hq.1),?_⟩
    intro hv
    have heq := R.replacement_fixed β hrep (subset_closure hv)
    exact hGavoid q.1 (R.closure_sub (subset_closure hv)).1.1 hq.1 ⟨q.2,hq.2.symm.trans heq⟩
  have hmovingcap : ∀ q∈originalInteriorSheetPairs β (normalSlice Q S₂ b), q.1∈Cwork := by
    intro q hq
    refine ⟨(show planeCoordinates q.1∈lens from interior_subset hq.1),?_⟩
    intro hv
    have heq := R.replacement_fixed β hrep (subset_closure hv)
    exact hGMavoid q.1 (R.closure_sub (subset_closure hv)).1.2 hq.1 ⟨q.2,hq.2.symm.trans heq⟩
  have hnewAvoid : ∀ j, k≠j → Disjoint (β '' (planeCoordinates⁻¹'lens))
      (range (circleMap (A j).arcs.pair)) := by
    intro j hkj
    rw [circle_range_eq_extension_images]
    apply disjoint_left.mpr
    rintro y ⟨z,hz,hzy⟩ (⟨v,hv,hvy⟩ | ⟨v,hv,hvy⟩)
    · have hhit : β z∈(B j).beta '' (planeCoordinates⁻¹'lens) := by
        have hc : β z∈range (circleMap (A j).arcs.pair) := by
          rw [circle_range_eq_extension_images]
          exact Or.inl ⟨v,hv,hvy.trans hzy.symm⟩
        rw [←protected_disk_frontier_image (B j)] at hc
        exact image_mono hAS hc
      exact target_curve_disjoint_of_native_mixed β (A j).arcs.leftExtension hβ
        (A j).arcs.left_smooth Cwork (hmixed (Sum.inr (Sum.inr (Sum.inl (⟨j,hkj.symm⟩,true)))))
        z (hcap ⟨j,hkj.symm⟩ z hz hhit) v hv (hzy.trans hvy.symm)
    · have hhit : β z∈(B j).beta '' (planeCoordinates⁻¹'lens) := by
        have hc : β z∈range (circleMap (A j).arcs.pair) := by
          rw [circle_range_eq_extension_images]
          exact Or.inr ⟨v,hv,hvy.trans hzy.symm⟩
        rw [←protected_disk_frontier_image (B j)] at hc
        exact image_mono hAS hc
      exact target_curve_disjoint_of_native_mixed β (A j).arcs.rightExtension hβ
        (A j).arcs.right_smooth Cwork (hmixed (Sum.inr (Sum.inr (Sum.inl (⟨j,hkj.symm⟩,false)))))
        z (hcap ⟨j,hkj.symm⟩ z hz hhit) v hv (hzy.trans hvy.symm)
  have hnewNo : ∀ j∈t, ∀ z∈planeCoordinates⁻¹'lens, β z∈range (normalSlice O T a) →
      β z∉(B j).beta '' (planeCoordinates⁻¹'lens) := by
    intro j hj z hz hsurf hhit
    have hjk : j≠k := fun h => hkt (h ▸ hj)
    obtain ⟨y,hy,hey⟩ := hhit
    by_cases hyi : planeCoordinates y∈interior lens
    · obtain ⟨q,hq⟩ := hsurf
      let p : P := ⟨⟨j,hj⟩,⟨(y,q),hyi,hey.trans hq.symm⟩⟩
      exact target_curve_disjoint_of_native_mixed β (fun _ : ℝ => point p) hβ contMDiff_const
        Cwork (hmixed (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))
        z (hcap ⟨j,hjk⟩ z hz ⟨y,hy,hey⟩) 0 ⟨le_rfl,zero_le_one⟩ hey.symm
    · have hfronty : y∈planeCoordinates⁻¹'frontier lens := ⟨subset_closure hy,hyi⟩
      have hc : β z∈range (circleMap (A j).arcs.pair) := by
        rw [←protected_disk_frontier_image (B j)]
        exact ⟨y,hfronty,hey⟩
      exact disjoint_left.mp (hnewAvoid j hjk.symm) ⟨z,hz,rfl⟩ hc
  obtain ⟨V,Bnew,hB,hVo,hVf,hVold,hVnew,hEq,hrel,_hcl⟩ :=
    protected_disk_of_actual_replacement (B k) R.V R.open_V R.frontier_V β hβ hr hi ht hn hb hrep
  refine ⟨V,Bnew,⟨hVo,hVf,hVold,hVnew,hEq,hrel⟩,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hB] using hnewAvoid
  · intro j hkj
    rw [hB]
    exact finite_lens_pairs_of_capture β (B j).beta hβ (B j).smooth Cwork R.compact_residual
      (hmixed (Sum.inr (Sum.inl ⟨j,hkj.symm⟩))) (hcap ⟨j,hkj.symm⟩)
  · rw [hB]
    refine ⟨(finite_original_mixed_coincidences β (normalSlice O T a) hβ
      (normalSlice_smooth O T a) Cwork R.compact_residual (hmixed (Sum.inl false))).subset ?_,?_⟩
    · intro q hq
      exact ⟨hsurfacecap q hq,hq.2⟩
    · intro q hq heq
      exact native_mixed_complementary β (normalSlice O T a) hβ (normalSlice_smooth O T a)
        (Cwork ×ˢ univ) (hmixed (Sum.inl false)) q ⟨hsurfacecap q hq,mem_univ _⟩ heq
  · simpa only [hB] using hnewNo
  · rw [hB]
    apply (finite_original_mixed_coincidences β (normalSlice Q S₂ b) hβ
      (normalSlice_smooth Q S₂ b) Cwork R.compact_residual (hmixed (Sum.inl true))).subset
    intro q hq
    exact ⟨hmovingcap q hq,hq.2⟩
  · rw [hB]
    intro z hz hfhit hghit
    let y : Common := ⟨β z,hfhit,hghit⟩
    obtain ⟨v,hv⟩ := hfhit
    exact target_curve_disjoint_of_native_mixed β (fun _ : ℝ => y.val) hβ contMDiff_const
      Cwork (hmixed (Sum.inr (Sum.inr (Sum.inr (Sum.inr y)))))
      z (hsurfacecap (z,v) ⟨hz,hv.symm⟩) 0 ⟨le_rfl,zero_le_one⟩ rfl

end Poincare4D.ActualOriginalFamilyProtectedQ
