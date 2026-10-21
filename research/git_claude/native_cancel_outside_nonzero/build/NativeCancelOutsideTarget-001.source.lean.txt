import NativeCanonicalMiddleParameters
import NativeCancelFieldAssembly

/-! Typed successor specification only. The canonical full constants are the
actual output of `exists_canonical_full_cancel_consts` on the same D/F.
No nonzero, axis-identification or coefficient-control certificate is input.
Only the indispensable literal canonical-to-assembly constructor is defined.
The outside nonzero proposition below is OPEN, with no axiom or proof stub. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelOutsideTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}

/-- The same actual S: V plus literal p/q chart pushes and the actual middle
indicator. Every scale, sign, axis and lambda is the existing canonical choice. -/
def canonicalFieldParameters [T2Space P]
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q)
    (C : CanonicalFullCancelConsts D F hp hq ε) :
    NativeCancelFieldAssembly.Parameters D F hp hq := {
  middle := C.middleParameters hg hε hchart hlt
  ε := ε
  τ := C.consts.τ
  e₁ := C.cone.e₁
  hg := hg
  hkp := C.cone.data.hkp
  hε := hε
  hchart := hchart
  hgap := hlt
  h4δ := C.consts.hδsq
  hτ := C.consts.hτ
  hτ2 := C.consts.hτ1
  he₁ := C.cone.e₁_unit }

/-- Exact successor of reference CancelField.lean:1961--2003. The requested
proof must construct all zero-to-axis and fade-region arguments internally.
`C` is the previously produced canonical full-constants record; it contains no
nonzero assertion about S. The strip is the closed actual D-height strip. -/
def nativeCancelOutsideTarget [_instT2 : T2Space P] : Prop :=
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
    ∀ x : CappedCylinder (U:Set P), g x∈Icc a b →
      x∉(D.chart p hp).χ '' {y | morseNorm 5 y^2<3*ε} →
      x∉(D.chart q hq).χ '' {y | morseNorm 5 y^2<3*ε} →
      k.field x≠0

#check @canonicalFieldParameters
#check @nativeCancelOutsideTarget
#print nativeCancelOutsideTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelOutsideTargets
