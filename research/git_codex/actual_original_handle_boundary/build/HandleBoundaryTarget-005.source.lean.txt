import OriginalBandNativeCountMain
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps
import Mathlib.Analysis.Convex.Contractible

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option profiler true
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalHandleBoundary
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment DifferentialGeometry.Topology.Handle
open ProperCobordism ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualSphereHomologyOutwardComparison ActualWhitneyMeetingEndpointSignComparison CleanSphereArcs
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

abbrev CoreDisk := ClosedCell 3
abbrev CoreSphere := CleanSphereArcs.SphereTwo
/-- Actual boundary subset of the actual original source disk. -/
def coreBoundary : Set CoreDisk := {u | ‖u.val‖=1}

/-- Literal same ambient vectors; the metric sphere and disk-boundary subspace. -/
def coreBoundarySphere : CoreSphere ≃ₜ coreBoundary where
  toFun p := ⟨⟨p.val,(norm_eq_of_mem_sphere p).le⟩,norm_eq_of_mem_sphere p⟩
  invFun u := ⟨u.val.val,by simpa only [Metric.mem_sphere,dist_zero_right,coreBoundary,Set.mem_ofPred_eq] using u.property⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv u := by apply Subtype.ext; apply Subtype.ext; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- SAME canonical sphere class transported by the actual boundary homeomorphism. -/
def coreBoundaryClass : integralSingularHomology 2 coreBoundary :=
  integralSingularHomologyMap 2 (⟨coreBoundarySphere,coreBoundarySphere.continuous⟩ : C(CoreSphere,coreBoundary)) integralCanonicalSphereClass

section ActualOriginalChart
variable {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [T2Space X]
  [ChartedSpace H X] {I : ModelWithCorners ℝ (MorseModel 5) H} {g : X → ℝ} {c : ℝ}

/-- Actual SAME critical sublevel and actual SAME attaching lower sublevel. -/
def coreUpper (_D : MorseChart 5 3 (by decide) c I g) : Set X := {x | g x≤c}
def coreLower (D : MorseChart 5 3 (by decide) c I g) : Set X := {x | g x≤c-handleHeight D}
def lowerInUpper (D : MorseChart 5 3 (by decide) c I g) : Set (coreUpper D) :=
  Subtype.val ⁻¹' coreLower D

omit [T2Space X] in
theorem actualCore_mem_upper (D : MorseChart 5 3 (by decide) c I g) (u : CoreDisk) :
    handleCore D u∈coreUpper D := by
  change g (handleCore D u)≤c
  rw [handleCore_value D u]
  exact sub_le_self _ (mul_nonneg (by unfold handleHeight; positivity : 0≤handleHeight D) (sq_nonneg _))

def actualCore (D : MorseChart 5 3 (by decide) c I g) : C(CoreDisk,coreUpper D) where
  toFun u := ⟨handleCore D u,actualCore_mem_upper D u⟩
  continuous_toFun := (isClosedEmbedding_handleCore D).continuous.subtype_mk (actualCore_mem_upper D)

def actualAttaching (D : MorseChart 5 3 (by decide) c I g) : C(CoreSphere,coreLower D) := by
  let F : CoreSphere → AttachingRegion 3 (5-3) := fun p=>(cellSphereDiffeomorph.symm p,⟨0,by simp⟩)
  have hF : Continuous F := cellSphereDiffeomorph.symm.continuous.prodMk continuous_const
  exact ⟨fun p=>⟨handleAttaching D (F p),(handleAttaching_value D (F p)).le⟩,
    ((isClosedEmbedding_handleAttaching D).continuous.comp hF).subtype_mk _⟩

/-- The actual lower subset inside upper, identified with the SAME lower. -/
def lowerSubspaceHomeomorph (D : MorseChart 5 3 (by decide) c I g) :
    lowerInUpper D ≃ₜ coreLower D where
  toFun u := ⟨u.val.val,u.property⟩
  invFun x := ⟨⟨x.val,x.property.trans (sub_le_self _ (by unfold handleHeight; positivity : 0≤handleHeight D))⟩,x.property⟩
  left_inv u := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A literal map of the actual disk-boundary pair, not a homology identity premise. -/
theorem actualCore_boundary_maps (D : MorseChart 5 3 (by decide) c I g) :
    MapsTo (actualCore D) coreBoundary (lowerInUpper D) := by
  intro u hu
  change g (handleCore D u)≤c-handleHeight D
  rw [handleCore_value D u,show ‖u.val‖=1 from hu]
  simp

/-- True image of the original source relative disk class. -/
def actualCoreClass (D : MorseChart 5 3 (by decide) c I g)
    (a : integralRelativeHomology 3 coreBoundary) : integralRelativeHomology 3 (lowerInUpper D) :=
  integralRelativeHomologyMap 3 (actualCore D) (actualCore_boundary_maps D) a

/-- Actual triple boundary: actual LES connecting map, actual lower-subspace
homeomorphism, then actual absolute-to-relative projection. No desired count appears. -/
def actualTripleBoundary (D : MorseChart 5 3 (by decide) c I g) (A : Set X) :
    integralRelativeHomology 3 (lowerInUpper D) →ₗ[ℤ]
      integralRelativeHomology 2 (Subtype.val ⁻¹' A : Set (coreLower D)) :=
  (integralAbsoluteToRelative 2 (Subtype.val ⁻¹' A : Set (coreLower D))).comp
    ((integralSingularHomologyMap 2 (⟨lowerSubspaceHomeomorph D,(lowerSubspaceHomeomorph D).continuous⟩ : C(lowerInUpper D,coreLower D))).comp
      (integralRelativeConnecting 2 (lowerInUpper D)))

end ActualOriginalChart

/-- Actual source generator, with its true canonical boundary value. -/
def coreFundamentalClassTarget : Prop :=
  ∃ a : integralRelativeHomology 3 coreBoundary,
    Bijective (fun k : ℤ=>k • a) ∧ integralRelativeConnecting 2 coreBoundary a=coreBoundaryClass

/-- The actual source class is constructed internally, fixed before ALL original
W/g/Morse charts and sublevel triples, with SAME canonical boundary generator. -/
def originalHandleBoundaryTarget : Prop :=
  ∃ a : integralRelativeHomology 3 coreBoundary,
    Bijective (fun k : ℤ=>k • a) ∧ integralRelativeConnecting 2 coreBoundary a=coreBoundaryClass ∧
    ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
      (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
      (_hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
      (D : MorseChart 5 3 (by decide) c fiveModel g) (A : Set (CappedCylinder (U:Set P))),
      A⊆coreLower D →
      actualTripleBoundary D A (actualCoreClass D a)=
        integralAbsoluteToRelative 2 (Subtype.val ⁻¹' A : Set (coreLower D))
          (integralSingularHomologyMap 2 (actualAttaching D) integralCanonicalSphereClass)

end Poincare4D.ActualOriginalHandleBoundary
#print axioms Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClassTarget
#print axioms Poincare4D.ActualOriginalHandleBoundary.originalHandleBoundaryTarget
