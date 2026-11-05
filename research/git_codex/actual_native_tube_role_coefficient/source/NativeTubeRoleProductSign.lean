import NativeTubeRoleProductModelBasis
import NativeTubeRoleOrientationTests

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open ActualSmoothMorseNormalProducts ActualWhitneyMeetingEndpointSignComparison TransverseSphereIntersections
open ActualNativeOrientationNextSpec ActualNativeEndpointOrientation

theorem actual_normal_plane_rank : 2 = Module.finrank ℝ NativeTwo := by simp [NativeTwo]
theorem actual_product_sum_rank_four : Module.finrank ℝ NativeTwo + Module.finrank ℝ NativeTwo = 4 := by
  simp [NativeTwo]
theorem actual_product_rank_four : Module.finrank ℝ (NativeTwo × NativeTwo) = 4 := by
  simp [NativeTwo,Module.finrank_prod]

def actualPositivePlaneRankBasis : Basis (Fin (Module.finrank ℝ NativeTwo)) ℝ NativeTwo :=
  cast (congrArg (fun k => Basis (Fin k) ℝ NativeTwo) actual_normal_plane_rank) actualStandardNormalPlaneBasis

def actualNegativeSourceRankBasis : Basis (Fin (Module.finrank ℝ NativeTwo)) ℝ NativeTwo :=
  cast (congrArg (fun k => Basis (Fin k) ℝ NativeTwo) actual_normal_plane_rank)
    (actualStandardNormalPlaneBasis.unitsSMul (Function.update 1 (0 : Fin 2) (-1)))

def actualProductRankNormalize
    (o : Orientation ℝ (NativeTwo × NativeTwo)
      (Fin (Module.finrank ℝ NativeTwo + Module.finrank ℝ NativeTwo))) :
    Orientation ℝ (NativeTwo × NativeTwo) (Fin (Module.finrank ℝ (NativeTwo × NativeTwo))) :=
  cast (congrArg (fun k => Orientation ℝ (NativeTwo × NativeTwo) (Fin k)) actual_product_rank_four.symm)
    (cast (congrArg (fun k => Orientation ℝ (NativeTwo × NativeTwo) (Fin k)) actual_product_sum_rank_four) o)

theorem actual_product_rank_normalize_value
    (o : Orientation ℝ (NativeTwo × NativeTwo)
      (Fin (Module.finrank ℝ NativeTwo + Module.finrank ℝ NativeTwo))) :
    (by simpa [NativeTwo,Module.finrank_prod] using o :
      Orientation ℝ (NativeTwo × NativeTwo) (Fin (Module.finrank ℝ (NativeTwo × NativeTwo)))) =
      actualProductRankNormalize o := by
  rfl

theorem actual_product_rank_normalize_of_raw (o : Orientation ℝ (NativeTwo × NativeTwo) (Fin 4)) :
    actualProductRankNormalize
      (cast (congrArg (fun k => Orientation ℝ (NativeTwo × NativeTwo) (Fin (k+k))) actual_normal_plane_rank) o) =
      cast (congrArg (fun k => Orientation ℝ (NativeTwo × NativeTwo) (Fin k)) actual_product_rank_four.symm) o := by
  unfold actualProductRankNormalize
  simp only [cast_cast]

theorem actual_positive_plane_rank_basis_orientation :
    actualPositivePlaneRankBasis.orientation =
      (by simpa [NativeTwo] using actualStandardNormalPlaneBasis.orientation :
        Orientation ℝ NativeTwo (Fin (Module.finrank ℝ NativeTwo))) :=
  actual_basis_cast_orientation actual_normal_plane_rank actualStandardNormalPlaneBasis

theorem actual_raw_product_reference :
    cast (congrArg (fun k => Orientation ℝ (NativeTwo × NativeTwo) (Fin k)) actual_product_rank_four.symm)
      actualStandardNormalProductBasis.orientation = actualNormalProductReferenceOrientation :=
  actual_standard_product_basis_reference

/-- Positive/negative cases use internally constructed real tangent bases;
neither a compatible product frame nor its desired sign is a raw input. -/
theorem actual_product_smooth_value_positive (s : ℝ) (b : NormalBall s) (u : CellBoundary 3)
    (hpos : actualNativeSphereOutwardField (sourceSphere u) = actualStandardNormalPlaneBasis.orientation) :
    (actualNormalSphereProductSmoothOrientation s).val (b,u) = actualNormalProductReferenceOrientation := by
  have hn := actual_positive_plane_rank_basis_orientation
  have hc : actualPositivePlaneRankBasis.orientation =
      (by simpa [NativeTwo] using actualNativeSphereOutwardField (sourceSphere u) :
        Orientation ℝ NativeTwo (Fin (Module.finrank ℝ NativeTwo))) := by
    simpa only [hpos] using hn
  have hf := actual_product_smooth_from_model_bases s b u
    actualPositivePlaneRankBasis actualPositivePlaneRankBasis hn hc
  rw [actual_product_rank_normalize_value] at hf
  have hr := congrArg actualProductRankNormalize
    (actual_product_basis_rank_transport actual_normal_plane_rank
      actualStandardNormalPlaneBasis actualStandardNormalPlaneBasis)
  change actualProductRankNormalize
      (((actualPositivePlaneRankBasis.prod actualPositivePlaneRankBasis).reindex finSumFinEquiv).orientation) = _ at hr
  rw [actual_product_rank_normalize_of_raw] at hr
  exact hf.trans (hr.trans actual_raw_product_reference)

theorem actual_product_smooth_value_negative (s : ℝ) (b : NormalBall s) (u : CellBoundary 3)
    (hneg : actualNativeSphereOutwardField (sourceSphere u) = -actualStandardNormalPlaneBasis.orientation) :
    (actualNormalSphereProductSmoothOrientation s).val (b,u) = -actualNormalProductReferenceOrientation := by
  have hn := actual_positive_plane_rank_basis_orientation
  have hc : actualNegativeSourceRankBasis.orientation =
      (by simpa [NativeTwo] using actualNativeSphereOutwardField (sourceSphere u) :
        Orientation ℝ NativeTwo (Fin (Module.finrank ℝ NativeTwo))) := by
    rw [hneg]
    have h := actual_basis_cast_orientation actual_normal_plane_rank
      (actualStandardNormalPlaneBasis.unitsSMul (Function.update 1 (0 : Fin 2) (-1)))
    rw [Basis.orientation_neg_single] at h
    change actualNegativeSourceRankBasis.orientation =
      cast (congrArg (fun k => Orientation ℝ NativeTwo (Fin k)) actual_normal_plane_rank)
        (-actualStandardNormalPlaneBasis.orientation)
    exact h
  have hf := actual_product_smooth_from_model_bases s b u
    actualPositivePlaneRankBasis actualNegativeSourceRankBasis hn hc
  rw [actual_product_rank_normalize_value] at hf
  have hr := congrArg actualProductRankNormalize
    (actual_product_basis_rank_transport actual_normal_plane_rank actualStandardNormalPlaneBasis
      (actualStandardNormalPlaneBasis.unitsSMul (Function.update 1 (0 : Fin 2) (-1))))
  change actualProductRankNormalize
      (((actualPositivePlaneRankBasis.prod actualNegativeSourceRankBasis).reindex finSumFinEquiv).orientation) = _ at hr
  rw [actual_product_rank_normalize_of_raw] at hr
  have he := congrArg
    (fun o : Orientation ℝ (NativeTwo × NativeTwo) (Fin 4) =>
      cast (congrArg (fun k => Orientation ℝ (NativeTwo × NativeTwo) (Fin k)) actual_product_rank_four.symm) o)
    actual_negative_source_product_basis_orientation
  have hnraw := actual_orientation_cast_neg actual_product_rank_four.symm actualStandardNormalProductBasis.orientation
  exact hf.trans (hr.trans (he.trans (hnraw.trans (congrArg Neg.neg actual_raw_product_reference))))

/-- Reindexing a real orientation map preserves its opposite. -/
theorem actual_tangent_orientation_neg {A B : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (e : A ≃ₗ[ℝ] B)
    (o : Orientation ℝ A (Fin (Module.finrank ℝ A))) :
    tangentOrientationEquiv e (-o) = -tangentOrientationEquiv e o := by
  simp only [tangentOrientationEquiv,Equiv.trans_apply,Orientation.map_neg,Orientation.reindex_neg]

/-- The product orientation's ACTUAL folded native reading is the genuine
normal-inclusion sign times the exact outward source chart sign. -/
theorem actual_product_native_reference_test (s : ℝ) (b : NormalBall s) (u : CellBoundary 3) :
    nativeOrientationTest
      (tangentOrientationEquiv productFourEquiv.toLinearEquiv
        ((actualNormalSphereProductSmoothOrientation s).val (b,u))) standardNativeOrientation =
      integerSign (normalBallMatrix b).det *
        ActualSphereHomologyOutwardComparison.outwardChartSign (sourceSphere u) (sourceSphere u)
          (mem_chart_source ActualSphereChartLocalIndex.E (sourceSphere u)) := by
  have hk : integerSign (normalBallMatrix b).det = 1 := by
    unfold normalBallMatrix
    rw [actual_normalBallValueDerivative_eq_refl]
    change integerSign (ActualSheetCoefficients.sourceJacobianMatrix (ContinuousLinearMap.id ℝ NativeTwo)).det = 1
    rw [source_matrix_id,Matrix.det_one]
    norm_num [integerSign]
  have hn4 : standardNativeOrientation ≠ -standardNativeOrientation := Module.Ray.ne_neg_self _
  have hn2 : actualStandardNormalPlaneBasis.orientation ≠ -actualStandardNormalPlaneBasis.orientation :=
    Module.Ray.ne_neg_self _
  rcases Orientation.eq_or_eq_neg (actualNativeSphereOutwardField (sourceSphere u))
      actualStandardNormalPlaneBasis.orientation (by simp [NativeTwo]) with hp|hp
  · rw [actual_product_smooth_value_positive s b u hp,actual_fold_reference_orientation,hk,
      actual_outwardChartSign_self_eq,hp]
    simp [nativeOrientationTest]
  · rw [actual_product_smooth_value_negative s b u hp,actual_tangent_orientation_neg,
      actual_fold_reference_orientation,hk,actual_outwardChartSign_self_eq,hp]
    simp [nativeOrientationTest,Ne.symm hn4,Ne.symm hn2]

#print axioms actual_product_smooth_value_positive
#print axioms actual_product_smooth_value_negative
#print axioms actual_product_native_reference_test
end Poincare4D.ActualNativeTubeRoleCoefficient
