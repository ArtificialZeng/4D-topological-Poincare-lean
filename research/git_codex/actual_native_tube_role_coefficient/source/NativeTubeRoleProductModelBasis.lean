import NativeTubeRoleTangentRead
import NativeTubeRoleProductNativeValue
import NativeTubeRoleProductChartBasis

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open ActualSmoothMorseNormalProducts ActualWhitneyMeetingEndpointSignComparison TransverseSphereIntersections

/-- A model basis mapped back through an ACTUAL chart inverse reads back to
the same orientation. This is a true basis construction, not compatibility input. -/
theorem actual_inverse_chart_basis_read {A B ι : Type}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] [Fintype ι] [DecidableEq ι]
    (e : A ≃ₗ[ℝ] B) (BN : Basis ι ℝ B) :
    Orientation.map ι e (BN.map e.symm).orientation = BN.orientation := by
  rw [Basis.orientation_map]
  simpa only [Orientation.map_symm] using (Orientation.map ι e).apply_symm_apply BN.orientation

/-- Normalizing both factor index types normalizes the complete ordered
product orientation, including its genuine Fin-sum ordering. -/
theorem actual_product_basis_rank_transport {n m : ℕ} (h : n = m)
    (BN BC : Basis (Fin n) ℝ NativeTwo) :
    (((cast (congrArg (fun k => Basis (Fin k) ℝ NativeTwo) h) BN).prod
      (cast (congrArg (fun k => Basis (Fin k) ℝ NativeTwo) h) BC)).reindex finSumFinEquiv).orientation =
      cast (congrArg (fun k => Orientation ℝ (NativeTwo × NativeTwo) (Fin (k+k))) h)
        (((BN.prod BC).reindex finSumFinEquiv).orientation) := by
  cases h
  rfl

/-- Calculation under internally constructed factor bases. The full producer
below will choose these bases from the actual factor orientations; this lemma
is the real productOrientation characterization transported through actual charts. -/
theorem actual_product_smooth_from_model_bases (s : ℝ) (b : NormalBall s) (u : CellBoundary 3)
    (BN BC : Basis (Fin (Module.finrank ℝ NativeTwo)) ℝ NativeTwo)
    (hN : BN.orientation = (by simpa [NativeTwo] using actualStandardNormalPlaneBasis.orientation :
      Orientation ℝ NativeTwo (Fin (Module.finrank ℝ NativeTwo))))
    (hC : BC.orientation = (by simpa [NativeTwo] using actualNativeSphereOutwardField (sourceSphere u) :
      Orientation ℝ NativeTwo (Fin (Module.finrank ℝ NativeTwo)))) :
    (actualNormalSphereProductSmoothOrientation s).val (b,u) =
      (by simpa [NativeTwo,Module.finrank_prod] using (((BN.prod BC).reindex finSumFinEquiv).orientation) :
        Orientation ℝ (NativeTwo × NativeTwo) (Fin (Module.finrank ℝ (NativeTwo × NativeTwo)))) := by
  let AN := BN.map (chartTangentEquiv 𝓘(ℝ,NativeTwo) b).symm.toLinearEquiv
  let AC := BC.map (chartTangentEquiv 𝓘(ℝ,NativeTwo) u).symm.toLinearEquiv
  have hAN : AN.orientation = (actualNormalBallManifoldOrientation s).orientation b := by
    apply (Orientation.map (Fin (Module.finrank ℝ NativeTwo))
      (chartTangentEquiv 𝓘(ℝ,NativeTwo) b).toLinearEquiv).injective
    exact (actual_inverse_chart_basis_read (chartTangentEquiv 𝓘(ℝ,NativeTwo) b).toLinearEquiv BN).trans
      (hN.trans (actual_normal_ball_manifold_native_value b).symm)
  have hAC : AC.orientation = actualCellSphereManifoldOrientation.orientation u := by
    apply (Orientation.map (Fin (Module.finrank ℝ NativeTwo))
      (chartTangentEquiv 𝓘(ℝ,NativeTwo) u).toLinearEquiv).injective
    exact (actual_inverse_chart_basis_read (chartTangentEquiv 𝓘(ℝ,NativeTwo) u).toLinearEquiv BC).trans
      (hC.trans (actual_cell_sphere_manifold_native_value u).symm)
  have hc := actual_normal_product_orientation_characterization s b u AN AC hAN hAC
  have hm := congrArg (fun o => Orientation.map
    (Fin (Module.finrank ℝ NativeTwo + Module.finrank ℝ NativeTwo))
    (chartTangentEquiv NormalProductModel (b,u)).toLinearEquiv o) hc
  rw [←Basis.orientation_map,actual_product_own_chart_basis s b u BN BC] at hm
  rw [actual_product_smooth_own_chart_value]
  exact congrArg (fun o : Orientation ℝ (NativeTwo × NativeTwo)
      (Fin (Module.finrank ℝ NativeTwo + Module.finrank ℝ NativeTwo)) =>
    (by simpa [NativeTwo,Module.finrank_prod] using o :
      Orientation ℝ (NativeTwo × NativeTwo) (Fin (Module.finrank ℝ (NativeTwo × NativeTwo))))) hm.symm

#print axioms actual_inverse_chart_basis_read
#print axioms actual_product_basis_rank_transport
#print axioms actual_product_smooth_from_model_bases
end Poincare4D.ActualNativeTubeRoleCoefficient
