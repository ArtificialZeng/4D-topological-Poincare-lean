import H2FSidedCoreR3

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F.SidedCarrier

open H2R5 Section10Skeleton ProperCobordism NativeComparisonTransport
open DifferentialGeometry.Topology.Handle
open CompactTriadInterface (Corner5 triadModel)
open TriadContractR5.Cylinder (X)
open TriadContractR51.Cylinder (noHandles51)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def sidedCarrierHomeo : sidedCore.carrier ≃ₜ X :=
  sidedCore.final_embedding.isEmbedding.toHomeomorph.symm

instance sidedCarrierCharts : ChartedSpace Corner5 sidedCore.carrier :=
  chartedSpaceOfHomeomorph sidedCarrierHomeo

instance sidedCarrierManifold : IsManifold triadModel ∞ sidedCore.carrier :=
  isManifoldOfHomeomorph triadModel sidedCarrierHomeo

def sidedCarrierDiffeo : sidedCore.carrier ≃ₘ^∞⟮triadModel,triadModel⟯ X where
  toEquiv := sidedCarrierHomeo.toEquiv
  contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph
    sidedCarrierHomeo triadModel ∞
  contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph
    sidedCarrierHomeo triadModel ∞

theorem sidedVal_eq :
    (Subtype.val : sidedCore.carrier → W fullCap) = sidedFinal ∘ sidedCarrierDiffeo := by
  funext x
  exact (congrArg Subtype.val (sidedCarrierHomeo.symm_apply_apply x)).symm

/-- NON-VACUOUS smooth cornered carrier of the alternative sided test body. -/
def sidedCarrierPiece : CorneredPiece sidedCore.carrier where
  charts := sidedCarrierCharts
  manifold := sidedCarrierManifold
  inclusion_smooth := by
    rw [sidedVal_eq]
    exact sidedFinal_smooth.comp sidedCarrierDiffeo.contMDiff
  inclusion_tangent := by
    intro x
    rw [sidedVal_eq,mfderiv_comp x (sidedFinal_smooth.mdifferentiableAt (by simp))
      (sidedCarrierDiffeo.contMDiff.mdifferentiableAt (by simp))]
    exact (sidedFinal_tangent (sidedCarrierDiffeo x)).comp
      (sidedCarrierDiffeo.mfderivToContinuousLinearEquiv (by simp) x).injective

end Poincare4D.H2F.SidedCarrier
