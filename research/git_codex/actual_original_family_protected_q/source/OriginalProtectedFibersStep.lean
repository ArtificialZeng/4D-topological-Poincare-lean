import OriginalFamilyFibersAlgebra
import ControlledMixedTripleCore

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


open ActualNativeDualClearingNext ActualOriginalFamilySheetFibers

open ActualOriginalFamilyCrossPreparation ActualOriginalFamilyBoundaryAvoidance
open ActualOriginalCrossDiskResidualNext ActualOriginalCollarSheetIsolation
open ActualTargetCurveRankExclusion ActualMovableFiniteSheets
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover

open ActualOriginalMixedPositionAssembly ActualMixedTripleExclusion

theorem restore_one_original_family_protected_fibers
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
    (k : ι)
    (hcomp : ∀ q∈originalInteriorSheetPairs (B k).beta (normalSlice O T a),
      ∀ h : normalSlice O T a q.2=(B k).beta q.1,
      IsCompl (mfderiv IPlane JFour (B k).beta q.1).range
        (((tangentTransport h).toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) JFour (normalSlice O T a) q.2)).range))
    (hfamily : ∀ z∈planeCoordinates⁻¹'lens,
      (B k).beta z∈range (normalSlice O T a) → ∀ j, j≠k →
      (B k).beta z∉(B j).beta '' (planeCoordinates⁻¹'lens))
    (hcommon : ∀ z, planeCoordinates z∈interior lens →
      (B k).beta z∈range (normalSlice O T a) → (B k).beta z∉range (normalSlice Q S₂ b)) :
    ∃ (V : Set ℂ) (Bnew : ProtectedGenericDisk (W k).collar (F k) (N k)),
      (IsOpen V ∧ (planeCoordinates⁻¹'frontier lens)⊆V ∧
        V⊆planeCoordinates⁻¹'interior (B k).K ∧
        V⊆planeCoordinates⁻¹'interior Bnew.K ∧ EqOn Bnew.beta (B k).beta V ∧
        RelativeReplacement (B k).beta Bnew.beta
          ((planeCoordinates⁻¹'interior lens)\closure V)) ∧
      originalInteriorSheetPosition Bnew.beta (normalSlice O T a) ∧
      (∀ j, j≠k → ∀ z w : ℂ, w∈planeCoordinates⁻¹'lens →
        (Bnew.beta z=(B j).beta w ↔ (B k).beta z=(B j).beta w)) ∧
      ∀ z y, y∈range (normalSlice Q S₂ b) → (Bnew.beta z=y ↔ (B k).beta z=y) := by
  classical
  let D : Set ℂ := planeCoordinates⁻¹'lens
  have hD : IsCompact D := compact_coordinate_preimage isCompact_lens
  let H : Set X := (⋃ j : {j : ι // j≠k}, (B j).beta '' D) ∪ range (normalSlice Q S₂ b)
  have hH : IsClosed H :=
    (isCompact_iUnion (fun j : {j : ι // j≠k} => hD.image (B j).smooth.continuous)).isClosed.union
      (normalSlice_closedEmbedding Q S₂ b).isClosed_range
  obtain ⟨G,hGo,hGf,_hGK,havoid⟩ := collarIsolationTarget_holds X r s O T Q S₂ a b
    (A k) (gammaL k) (gammaR k) (E k) (W k) (F k) (N k) (B k) (hW k) f g hf hg (harcs k)
  obtain ⟨V₀,hV₀o,hV₀f,hVG,_hVcompact,hC,hCi,hU,hmove,hcontain⟩ :=
    prepare_original_mixed_region (B k) G hGo hGf havoid
  let Cwork : Set ℂ := D \ V₀
  let Afront : Set ℂ := planeCoordinates⁻¹'frontier lens
  let U₀ : Set ℂ := (planeCoordinates⁻¹'interior lens) \ closure V₀
  let U : Set ℂ := U₀ ∩ (B k).beta ⁻¹' Hᶜ
  have hUo : IsOpen U := hU.inter (hH.isOpen_compl.preimage (B k).smooth.continuous)
  have hCS : Cwork⊆D := fun _ hz=>hz.1
  have hfront : IsCompact (frontier lens) := isCompact_lens.of_isClosed_subset
    isClosed_frontier (fun z hz=>isClosed_lens.closure_eq ▸ hz.1)
  have hA : IsCompact Afront := compact_coordinate_preimage hfront
  have hAS : Afront⊆D := by
    intro z hz
    change planeCoordinates z∈lens
    exact isClosed_lens.closure_eq ▸ hz.1
  have hsmooth := normalSlice_smooth O T a
  have hmixed : NativeMixedSurjectiveOn (B k).beta (normalSlice O T a) (Cwork ×ˢ univ) := by
    apply native_mixed_of_complementary _ _ (B k).smooth hsmooth
    intro q hq heq
    exact hcomp q ⟨hCi hq.1,heq.symm⟩ heq
  have hfree (z : ℂ) (hz : z∈D) (hzi : planeCoordinates z∈interior lens) (hs : (B k).beta z∈range (normalSlice O T a)) :
      (B k).beta z∉H := by
    intro hhit
    rcases hhit with hhit|hhit
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hhit
      exact hfamily z hz hs j.val j.property hj
    · exact hcommon z hzi hs hhit
  have hmovetriples : ∀ q∈mixedTriples (B k).beta (normalSlice O T a) D,
      q.1∈U ∧ q.2.1∈U := by
    intro q hq
    have old : q.1∈U₀ ∧ q.2.1∈U₀ :=
      original_replacement_mixed_triples_movable (B k) G V₀ hVG havoid
        (B k).beta (B k).boundary_clean (relativeReplacement_refl (B k).beta (B k).smooth.continuous U₀) q hq
    rcases hq with ⟨hx,hy,_hne,hxy,hxg⟩
    exact ⟨⟨old.1,hfree q.1 hx old.1.1 ⟨q.2.2,hxg.symm⟩⟩,
      ⟨old.2,hfree q.2.1 hy old.2.1 ⟨q.2.2,hxg.symm.trans hxy⟩⟩⟩
  obtain ⟨β,hβ,hβr,hβi,hβt,hβn,hβb,hrep,_hβmix,hβnomix,hβfin,hβcomp,_hβunique,hcross⟩ :=
    controlledMixedTripleTarget_holds X (B k).beta (normalSlice O T a) (B k).smooth hsmooth
      D Cwork Afront U hD hC hA hCS hAS hUo (B k).rank (B k).interior_target
      (B k).transverse (B k).no_triples (B k).boundary_clean hmixed hmovetriples
      H hH (fun _ hz=>hz.2)
  have hrel : RelativeReplacement (B k).beta β U₀ :=
    relativeReplacement_mono hrep inter_subset_left
  have hpos : originalInteriorSheetPosition β (normalSlice O T a) := by
    refine ⟨hβfin.subset ?_,?_,?_⟩
    · intro q hq
      exact ⟨hcontain β hrel q hq,hq.2⟩
    · intro q hq he
      exact hβcomp q ⟨hcontain β hrel q hq,mem_univ _⟩ he
    · intro q hq z hz he
      exact unique_disk_preimage_at_fixed_sheet β (normalSlice O T a) D hβnomix
        q.1 (show planeCoordinates q.1∈lens from interior_subset hq.1) q.2 hq.2 z hz he
  obtain ⟨V,Bnew,hBβ,hVo,hVf,hVB,hVBnew,hEq,hrelnew,_hVcl⟩ :=
    protected_disk_of_actual_replacement (B k) V₀ hV₀o hV₀f β hβ hβr hβi hβt hβn hβb hrel
  refine ⟨V,Bnew,⟨hVo,hVf,hVB,hVBnew,hEq,hrelnew⟩,?_,?_,?_⟩
  · simpa only [hBβ] using hpos
  · intro j hj z w hw
    simpa only [hBβ] using hcross z ((B j).beta w)
      (Or.inl (mem_iUnion.mpr ⟨⟨j,hj⟩,⟨w,hw,rfl⟩⟩))

  · intro z y hy
    simpa only [hBβ] using hcross z y (Or.inr hy)

end Poincare4D.ActualOriginalFamilyProtectedQ
