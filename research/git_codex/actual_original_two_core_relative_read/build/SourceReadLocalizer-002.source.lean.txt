import ClosedDiskRadial
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace CategoryTheory
open scoped Classical
namespace Poincare4D.ActualOriginalTwoCoreRelativeRead
open DifferentialGeometry.Topology

instance sourceDiskContractible : ContractibleSpace (ClosedCell 2) := by
  have hc : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | ‖x‖≤1} := by
    have he : {x : EuclideanSpace ℝ (Fin 2) | ‖x‖≤1}=Metric.closedBall 0 1 := by
      ext x
      simp only [Metric.mem_closedBall,dist_zero_right,Set.mem_ofPred_eq]
    rw [he]
    exact convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)
  exact hc.contractibleSpace ⟨0,by simp⟩

theorem sourceBoundary_subset_punctured : sourceBoundary⊆sourcePuncturedDisk := by
  intro x hx
  change x.val≠0
  intro hz
  have hn : ‖x.val‖=1 := hx
  rw [hz,norm_zero] at hn
  norm_num at hn

/-- Actual inclusion of original subspaces, identity on the SAME closed disk. -/
def sourceLocalization : integralRelativeHomology 2 sourceBoundary →ₗ[ℤ]
    integralRelativeHomology 2 sourcePuncturedDisk :=
  integralRelativeHomologyMap 2 (ContinuousMap.id (ClosedCell 2)) sourceBoundary_subset_punctured

/-- The source localization is an isomorphism because the actual boundary
inclusion is the forward map of the proved radial CLOSED-disk homotopy equivalence. -/
theorem sourceLocalization_bijective : Bijective sourceLocalization := by
  let E := integralSingularHomologyHomotopyEquiv 1 puncturedClosedDiskBoundaryHomotopyEquiv
  let EA := integralRelativeConnectingEquivOfContractible 1 (by decide) sourceBoundary
  let EB := integralRelativeConnectingEquivOfContractible 1 (by decide) sourcePuncturedDisk
  have hr : singularPairRestriction (ContinuousMap.id (ClosedCell 2))
      sourceBoundary_subset_punctured=boundaryIntoPunctured := by
    ext x
    rfl
  have hn := integralRelativeConnecting_natural 1 (ContinuousMap.id (ClosedCell 2))
    sourceBoundary_subset_punctured
  rw [hr] at hn
  have hc : Bijective ((integralRelativeConnecting 1 sourcePuncturedDisk).comp sourceLocalization) := by
    unfold sourceLocalization
    rw [←hn]
    exact E.bijective.comp EA.bijective
  constructor
  · intro a b hab
    exact hc.injective (congrArg (integralRelativeConnecting 1 sourcePuncturedDisk) hab)
  · intro b
    obtain ⟨a,ha⟩ := hc.surjective (integralRelativeConnecting 1 sourcePuncturedDisk b)
    exact ⟨a,EB.injective ha⟩

end Poincare4D.ActualOriginalTwoCoreRelativeRead
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceLocalization_bijective
