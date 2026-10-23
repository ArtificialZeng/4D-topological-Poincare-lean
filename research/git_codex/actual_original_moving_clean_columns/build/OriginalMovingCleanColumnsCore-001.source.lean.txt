import MovingRightSheetEndpoints
import OriginalNativeCleanColumnsCore
import ClearedSourceChartTangentCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualOriginalMovingCleanColumns
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open NormalTubeParallelTransversality ActualNativeStartData ActualNativeRoundPositionProducer
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open ActualOpenEdgeWhitney ActualOriginalHalfDiskTangentTransport
open ActualOriginalNativeCleanColumns ActualClearedSourceChartTangent
open ActualNativeColumnChartTransport ActualOriginalMovingSourceChart
open WhitneyBoundaryRealization CleanArcRealization CollarFillingInsertion
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

/-- The original right sheet intersection holds on the entire closed edge.
Only its interior case is read from RichBoundaryGeometry; endpoints use the
actual two original corner maps. -/
theorem closed_moving_sheet_line (W : OpenWholeCollar O T Q S a b E)
    (hRich : RichBoundaryGeometry W) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    (mfderiv planeModel JFour W.collar.map (upper u)).range ⊓
      originalSheetTangent Q S b (γR u) =
      ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) JFour A.arcs.rightExtension u 1) := by
  by_cases h0 : u = 0
  · subst u
    exact zero_moving_sheet_line W
  by_cases h1 : u = 1
  · subst u
    exact one_moving_sheet_line W
  have hi : u ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hu.1 (Ne.symm h0),lt_of_le_of_ne hu.2 h1⟩
  exact (hRich.2.2.2 u hi).2.2.1

/-- The actual original halfdisk has the original upper-edge tangent plane
and injective derivative on its entire real boundary. -/
theorem original_real_halfdisk_tangent
    (W : OpenWholeCollar O T Q S a b E) {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}
    (B : ProtectedGenericDisk W.collar F N) (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
    (mfderiv IPlane JFour (globalHalfDiskMap B.beta) (t:ℂ)).range =
      (mfderiv planeModel JFour W.collar.map (upper ((t+1)/2))).range ∧
    Injective (mfderiv IPlane JFour (globalHalfDiskMap B.beta) (t:ℂ)) := by
  have hz : (t:ℂ) ∈ upperHalfDisk := by
    constructor
    · simp only [Complex.normSq_ofReal]
      nlinarith [ht.1,ht.2]
    · simp
  have hu : (t+1)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
  have hf : upper ((t+1)/2) ∈ frontier lens :=
    (lens_frontier_iff (lensUpper ⟨(t+1)/2,hu⟩)).mpr (Or.inr rfl)
  have hpoint : originalCoordinateChart (t:ℂ) =
      planeCoordinates.symm (upper ((t+1)/2)) := by
    rw [originalCoordinateChart_apply,originalCoordinates_real]
  constructor
  · rw [original_halfDisk_range B _ hz,hpoint]
    exact original_disk_range B _ (B.frontier_K hf)
  · rw [globalHalfDiskMap_mfderiv B.beta (upperHalfDisk_subset_strip hz)]
    exact actual_original_halfDisk_rank B _ hz

/-- The SAME chosen right chart supplies native clean columns on the closed
axis; it is not reselected to fit the linear-independence conclusion. -/
theorem moving_columns_of_original_chart
    (W : OpenWholeCollar O T Q S a b E) {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}
    (B : ProtectedGenericDisk W.collar F N) (hRich : RichBoundaryGeometry W)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (cM : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞)
    (J : Set ℝ) (hJ : IsOpen J) (hIJ : Icc (-1:ℝ) 1 ⊆ J)
    (htarg : ∀ t ∈ J, (t:ℂ) ∈ cM.target)
    (haxis : ∀ t : ℝ, cM.symm (t:ℂ) = γR ((t+1)/2))
    (hshared : ∀ t ∈ J, originalSphereMap Q S b (cM.symm (t:ℂ)) =
      globalHalfDiskMap B.beta (t:ℂ))
    (hambient : ∀ t ∈ Icc (-1:ℝ) 1,
      originalSphereMap Q S b (cM.symm (t:ℂ)) ∈ Φ.target) :
    ∀ t ∈ Icc (-1:ℝ) 1, LinearIndependent ℝ
      (boundaryColumns (Φ.symm ∘ globalHalfDiskMap B.beta)
        (Φ.symm ∘ originalSphereMap Q S b ∘ cM.symm) t) := by
  intro t ht
  let δ : ℂ → X := globalHalfDiskMap B.beta
  let χ : ℂ → X := originalSphereMap Q S b ∘ cM.symm
  have hδ : ContMDiffAt IPlane JFour ∞ δ (t:ℂ) :=
    (globalHalfDiskMap_smooth B.smooth).contMDiffAt
  have hχ := clearedSourceChartTangentTarget_holds X s Q S b cM
    (originalSphereMap Q S b) (t:ℂ) (htarg t (hIJ ht)) Filter.EventuallyEq.rfl
  have hcommonGerm : (fun q : ℝ => δ (q:ℂ)) =ᶠ[𝓝 t] (fun q : ℝ => χ (q:ℂ)) := by
    filter_upwards [hJ.mem_nhds (hIJ ht)] with q hq
    exact (hshared q hq).symm
  have hcommon := common_real_column_of_germ δ χ t hδ hχ.1 hcommonGerm
  have hδdata := original_real_halfdisk_tangent W B t ht
  have hu : (t+1)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
  have hline : (mfderiv IPlane JFour δ (t:ℂ)).range ⊓
      (mfderiv IPlane JFour χ (t:ℂ)).range =
      ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) JFour A.arcs.rightExtension ((t+1)/2) 1) := by
    dsimp [δ,χ]
    rw [hδdata.1,hχ.2.2,haxis]
    exact closed_moving_sheet_line W hRich _ hu
  have hnative := three_columns_of_old_arc_line
    (mfderiv IPlane JFour δ (t:ℂ)) (mfderiv IPlane JFour χ (t:ℂ))
    (mfderiv 𝓘(ℝ,ℝ) JFour A.arcs.rightExtension ((t+1)/2) 1)
    hδdata.2 hχ.2.1 hcommon hline
  have hpoint : δ (t:ℂ) = χ (t:ℂ) := (hshared t (hIJ ht)).symm
  have hx : δ (t:ℂ) ∈ Φ.target := hpoint ▸ hambient t ht
  exact nativeColumnChartTransportTarget_holds X Φ δ χ t hx hδ hχ.1 hpoint hnative

end Poincare4D.ActualOriginalMovingCleanColumns
