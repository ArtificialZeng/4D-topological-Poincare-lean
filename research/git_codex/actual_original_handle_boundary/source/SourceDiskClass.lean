import HandleBoundaryTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory
open scoped Classical
namespace Poincare4D.ActualOriginalHandleBoundary
open DifferentialGeometry.Topology ActualSphereHomologyOutwardComparison

/-- Contractibility of the actual closed source disk, from its actual convexity. -/
instance coreDiskContractible : ContractibleSpace CoreDisk := by
  have hc : Convex ℝ {x : EuclideanSpace ℝ (Fin 3) | ‖x‖≤1} := by
    have he : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖≤1}=Metric.closedBall 0 1 := by
      ext x
      simp only [Metric.mem_closedBall,dist_zero_right,Set.mem_ofPred_eq]
    rw [he]
    exact convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 : ℝ)
  exact hc.contractibleSpace ⟨0,by simp⟩

/-- Actual canonical boundary class remains primitive through the literal homeomorphism. -/
theorem coreBoundaryClass_primitive : Bijective (fun k : ℤ=>k • coreBoundaryClass) := by
  let E := integralSingularHomologyHomotopyEquiv 2 coreBoundarySphere.toHomotopyEquiv
  have heq : (fun k : ℤ=>k • coreBoundaryClass)=E ∘ (fun k : ℤ=>k • integralCanonicalSphereClass) := by
    funext k
    rw [Function.comp_apply,map_zsmul]
    rfl
  rw [heq]
  exact E.bijective.comp integral_canonical_sphere_primitive

/-- Actual disk generator normalized by the true connecting map to the SAME canonical sphere. -/
def coreFundamentalClass : integralRelativeHomology 3 coreBoundary :=
  (integralRelativeConnectingEquivOfContractible 2 (by decide) coreBoundary).symm coreBoundaryClass

theorem coreFundamentalClass_boundary :
    integralRelativeConnecting 2 coreBoundary coreFundamentalClass=coreBoundaryClass :=
  (integralRelativeConnectingEquivOfContractible 2 (by decide) coreBoundary).apply_symm_apply _

theorem coreFundamentalClass_primitive : Bijective (fun k : ℤ=>k • coreFundamentalClass) := by
  let E := (integralRelativeConnectingEquivOfContractible 2 (by decide) coreBoundary).symm
  have heq : (fun k : ℤ=>k • coreFundamentalClass)=E ∘ (fun k : ℤ=>k • coreBoundaryClass) := by
    funext k
    rw [Function.comp_apply,map_zsmul]
    rfl
  rw [heq]
  exact E.bijective.comp coreBoundaryClass_primitive

theorem coreFundamentalClassTarget_holds : coreFundamentalClassTarget :=
  ⟨coreFundamentalClass,coreFundamentalClass_primitive,coreFundamentalClass_boundary⟩

end Poincare4D.ActualOriginalHandleBoundary
