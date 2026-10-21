import NativeCancelOutsideTarget
import NativePBallNonzero
import NativeCompactGradientSlab

/-! Specification only: actual uniform separation of the original transverse
coordinate from zero on the canonical p-annulus with positive axial defect.
No nonzero, compactness or lower-bound certificate is an input. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelZetaLowerBoundTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Reference CancelGoodExists.exists_mζ on the SAME actual native D/F and
canonical middle parameters. This is a positive separation OUTPUT; it does
not assert Good for the currently chosen widths or escape of the new field. -/
def nativeCancelZetaLowerBoundTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q)
    (C : CanonicalFullCancelConsts D F hp hq ε),
    let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
    ∃ m : ℝ, 0<m ∧ ∀ y : Fin 5→ℝ,
      C.cone.data.ρA≤morseNorm 5 y → morseNorm 5 y≤C.cone.data.ρB →
      C.consts.τ^2/4≤CancelModel.axialDefect C.cone.e₁ y →
      (D.chart p hp).χ y∈k.middle.orientedTube →
      ‖k.middle.ζ ((D.chart p hp).χ y)‖≤C.consts.δ' →
      m≤‖k.middle.ζ ((D.chart p hp).χ y)‖

#check @nativeCancelZetaLowerBoundTarget
#print nativeCancelZetaLowerBoundTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelZetaLowerBoundTargets
