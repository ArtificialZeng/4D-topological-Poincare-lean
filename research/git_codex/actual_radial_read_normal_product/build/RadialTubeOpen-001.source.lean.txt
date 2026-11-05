import RadialTubeGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRadialReadNormalProduct
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
  {c : ℝ} (D : MorseChart 5 2 two_le_five c fiveModel g) (ε a : ℝ)

theorem isOpen_radialTubeSet : IsOpen (radialTubeSet U g D ε a) := by
  have hO : IsOpen {z : FullLevel U g (c+ε) | z.val∈D.χ.target} :=
    D.χ.open_target.preimage continuous_subtype_val
  have hchi : ContinuousOn (fun z : FullLevel U g (c+ε)=>D.χ.symm z.val)
      {z | z.val∈D.χ.target} :=
    D.χ.symm.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hz=>hz)
  have hnorm : Continuous (morseNorm 5) := continuous_norm.comp (PiLp.continuous_toLp 2 _)
  have hmodel : IsOpen {y : MorseModel 5 | morseNorm 5 y<Real.sqrt (2*ε+2*a^2) ∧
      ‖negPart two_le_five y‖<a} :=
    (isOpen_lt hnorm continuous_const).inter
      (isOpen_lt (continuous_negPart two_le_five).norm continuous_const)
  exact hchi.isOpen_inter_preimage hO hmodel


#print axioms isOpen_radialTubeSet

def radialTubeOpen : Opens (FullLevel U g (c+ε)) :=
  ⟨radialTubeSet U g D ε a,isOpen_radialTubeSet U g D ε a⟩


end Poincare4D.ActualRadialReadNormalProduct
