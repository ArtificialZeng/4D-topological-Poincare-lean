import OriginalTwoHandleCollapseMain
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option profiler true
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalTwoCoreRelativeRead
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualOriginalTwoHandleCollapse
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

def sourceBoundary : Set (ClosedCell 2) := {u | ‖u.val‖=1}
def targetPoint : Set (OnePoint OpenCore) := {OnePoint.infty}

section Chart
variable {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [T2Space X]
  [ChartedSpace H X] {I : ModelWithCorners ℝ (MorseModel 5) H} {g : X → ℝ} {c : ℝ}

/-- Literal core (u,0) of the SAME existing physical2handle, with original source parameters. -/
def sourceCoreIntoCarrier (D : MorseChart 5 2 (by decide) c I g) : C(ClosedCell 2,carrier D) := by
  let F : ClosedCell 2 → DifferentialGeometry.Topology.Handle.StandardHandle 2 (5-2) :=
    fun u=>(u,⟨0,by simp⟩)
  have hF : Continuous F := continuous_id.prodMk continuous_const
  exact ⟨fun u=>handlePoint D (F u),
    ((isClosedEmbedding_closedHandle D).continuous.comp hF).subtype_mk _⟩

/-- The actual new physical read on the actual SAME source core; no chosen homology value. -/
def sourceCoreRead (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g) :
    C(ClosedCell 2,OnePoint OpenCore) :=
  (actualCarrierCollapse D hg).comp (sourceCoreIntoCarrier D)

theorem sourceCoreRead_boundary_maps (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g) :
    MapsTo (sourceCoreRead D hg) sourceBoundary targetPoint := by
  intro u hu
  change actualCarrierCollapse D hg (handlePoint D (u,⟨0,by simp⟩))=OnePoint.infty
  apply (actualCarrierCollapse_infty_iff D hg _).2
  exact (closedHandle_lower_iff D (u,⟨0,by simp⟩)).mpr hu

/-- Genuine pair map on actual integral relative singular homology, BEFORE any isomorphism proof. -/
def sourceCoreRelativeRead (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g) :
    integralRelativeHomology 2 sourceBoundary →ₗ[ℤ] integralRelativeHomology 2 targetPoint :=
  integralRelativeHomologyMap 2 (sourceCoreRead D hg) (sourceCoreRead_boundary_maps D hg)

end Chart

/-- No successful relative read, source basis or quotient theorem is supplied as an input. -/
def sourceCoreRelativeReadIsoTarget : Prop :=
  ∀ (H X : Type) [TopologicalSpace H] [TopologicalSpace X] [T2Space X]
    [ChartedSpace H X] (I : ModelWithCorners ℝ (MorseModel 5) H)
    (g : X → ℝ) (c : ℝ) (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g),
    Bijective (sourceCoreRelativeRead D hg)

def originalSourceCoreRelativeReadIsoTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (c : ℝ) (D : MorseChart 5 2 (by decide) c fiveModel g),
    Bijective (sourceCoreRelativeRead D hg.continuous)

end Poincare4D.ActualOriginalTwoCoreRelativeRead
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRelativeReadIsoTarget
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.originalSourceCoreRelativeReadIsoTarget
