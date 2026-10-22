import CornerGerms
import CornerSourceCoordinates
import OpenRegularRoom
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualInsertedWholeCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting ActualOriginalDiskIsolation ActualTwistInsertionDispatch
open ActualGlobalBoundaryTwistInsertion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings
open ActualSheetCrossingTransversalitySpec ActualNativeTwistRoomFull ActualPostInsertionSelfpairSpec
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}




open PrescribedLocalCornerPatch

theorem shrink_corner_square {κ : WholeWhitneyCollar.Plane→WholeWhitneyCollar.Plane}
    (hc : Continuous κ) {p : WholeWhitneyCollar.Plane} (h0 : κ (0,0)=p)
    {M : Set WholeWhitneyCollar.Plane} (hM : IsOpen M) (hp : p∈M)
    {H K : WholeWhitneyCollar.Plane→X} (heq : H =ᶠ[𝓝 p] K)
    {δ₀ : ℝ} (hδ₀ : 0<δ₀) :
    ∃ δ : ℝ, 0<δ ∧ δ≤δ₀ ∧ δ≤1/8 ∧
      ∀ z∈openSquare δ, κ z∈M ∧ H (κ z)=K (κ z) := by
  have ht : Tendsto κ (𝓝 (0,0)) (𝓝 p) := h0 ▸ hc.continuousAt.tendsto
  have hnM : ∀ᶠ z in 𝓝 (0,0), κ z∈M := ht (hM.mem_nhds hp)
  have hn := hnM.and (heq.comp_tendsto ht)
  obtain ⟨e,he,hsub⟩ := Metric.mem_nhds_iff.mp hn
  let δ := min δ₀ (min (e/2) (1/8))
  have hd : 0<δ := lt_min hδ₀ (lt_min (by linarith) (by norm_num))
  have hd0 : δ≤δ₀ := min_le_left _ _
  have hde : δ≤e/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hd8 : δ≤1/8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hd,hd0,hd8,?_⟩
  intro z hz
  apply hsub
  change dist z (0,0)<e
  rw [Prod.dist_eq]
  simp only [Real.dist_eq,sub_zero]
  apply max_lt
  · exact (abs_lt.mpr ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩)
  · exact (abs_lt.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩)

theorem retain_original_prescribed_corners
    {M : Set WholeWhitneyCollar.Plane} (hM : IsOpen M) (hfront : frontier lens⊆M)
    {H : WholeWhitneyCollar.Plane→X}
    (h0 : H =ᶠ[𝓝 ((0:ℝ),(0:ℝ))] W.collar.map)
    (h1 : H =ᶠ[𝓝 ((1:ℝ),(0:ℝ))] W.collar.map) :
    AgreedCornerGerms O T Q S a b A M H := by
  have hf0 : ((0:ℝ),(0:ℝ))∈frontier lens :=
    (CollarFillingInsertion.lens_frontier_iff (lensDiam 0)).mpr (Or.inl rfl)
  have hf1 : ((1:ℝ),(0:ℝ))∈frontier lens :=
    (CollarFillingInsertion.lens_frontier_iff (lensDiam 1)).mpr (Or.inl rfl)
  obtain ⟨⟨C0,e0,d0,K0,hd0,hde0,hpatch0,_,_,he0⟩,
    ⟨C1,e1,d1,K1,hd1,hde1,hpatch1,_,_,he1⟩⟩ := W.collar.corners
  have hc0 : Continuous cornerSourceZero := by unfold cornerSourceZero; fun_prop
  have hc1 : Continuous cornerSourceOne := by unfold cornerSourceOne; fun_prop
  obtain ⟨δ0,hδ0,hδd0,hδ8,hδprop0⟩ :=
    shrink_corner_square hc0 (by norm_num [cornerSourceZero]) hM (hfront hf0) h0 hd0
  obtain ⟨δ1,hδ1,hδd1,hδ18,hδprop1⟩ :=
    shrink_corner_square hc1 (by norm_num [cornerSourceOne]) hM (hfront hf1) h1 hd1
  refine ⟨⟨C0,e0,δ0,K0,hδ0,hδd0.trans hde0,hpatch0,
    (source_corner_images_open hδ8).1,?_,?_⟩,
    ⟨C1,e1,δ1,K1,hδ1,hδd1.trans hde1,hpatch1,
    (source_corner_images_open hδ18).2,?_,?_⟩⟩
  · rintro z ⟨q,hq,rfl⟩; exact (hδprop0 q hq).1
  · intro z hz
    exact (hδprop0 z hz).2.trans (he0 z (openSquare_mono hδd0 hz))
  · rintro z ⟨q,hq,rfl⟩; exact (hδprop1 q hq).1
  · intro z hz
    exact (hδprop1 z hz).2.trans (he1 z (openSquare_mono hδd1 hz))

theorem replacement_regular_neighborhood (d : ℂ→X)
    (hd : ContMDiff IPlane JFour ∞ d)
    (hr : ∀ z∈complexLens, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z∈complexLens, JFour.IsInteriorPoint (d z)) :
    ∃ M : Set WholeWhitneyCollar.Plane, IsOpen M ∧ frontier lens⊆M ∧
      ContMDiffOn WholeWhitneyCollar.planeModel JFour ∞ (d ∘ planeCoordinates.symm) M ∧
      (∀ z∈M, Injective (mfderiv WholeWhitneyCollar.planeModel JFour (d ∘ planeCoordinates.symm) z)) ∧
      ∀ z∈M, JFour.IsInteriorPoint (d (planeCoordinates.symm z)) := by
  obtain ⟨R⟩ := ActualSmoothNormalQuotientBundle.regularRoom_of_native_rank d hd complexLens hr hi
  refine ⟨planeCoordinates.symm ⁻¹' (R.omega : Set ℂ),
    R.omega.isOpen.preimage planeCoordinates.symm.continuous,?_,
    (smooth_to_plane d hd).contMDiffOn,?_,?_⟩
  · intro z hz
    apply R.contains
    change planeCoordinates (planeCoordinates.symm z)∈lens
    rw [planeCoordinates.apply_symm_apply]
    exact CollarFillingInsertion.isClosed_lens.closure_eq ▸ hz.1
  · intro z hz
    exact rank_to_plane d hd z (R.injective_derivative _ hz)
  · intro z hz; exact R.native_interior _ hz
#print axioms retain_original_prescribed_corners
#print axioms replacement_regular_neighborhood
end Poincare4D.ActualInsertedWholeCollar
