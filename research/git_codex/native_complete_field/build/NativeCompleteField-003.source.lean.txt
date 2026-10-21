import NativeActualPBallField
import NativeQAxisNonzero
import NativeQNonaxisField
import NativeCancelOutside
import NativeCanonicalFieldPackage

/-! This closes only the faithful original cancellation FIELD construction.
Actual compact support and no zeros on the original strip do not by themselves
prove orbit escape, a modified Morse function, cancellation, or a product. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CompleteNativeField
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeCancelFieldAssembly.Parameters NativePBallNonzeroTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ}
  (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q)
  (C : CanonicalFullCancelConsts D F hp hq ε)


/-- Entire original closed height strip, SAME canonical field in all cases. -/
theorem field_ne_zero {x : CappedCylinder (U:Set P)} (hx : g x∈Icc a b) :
    let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
    k.field x≠0 := by
  classical
  by_cases hxp : x∈(D.chart p hp).χ '' {y | morseNorm 5 y^2<3*ε}
  · obtain ⟨y,hy,rfl⟩ := hxp
    exact ActualPBallField.actual_field_pball_nonzero D F hp hq hg hε hchart hlt C hy
  by_cases hxq : x∈(D.chart q hq).χ '' {y | morseNorm 5 y^2<3*ε}
  · obtain ⟨y,hy,rfl⟩ := hxq
    by_cases hv : posPart (D.chart q hq).hk y=0
    · exact NativeQAxisNonzero.nativeQAxisNonzeroTarget_holds D F hp hq hg hε hchart hlt C y hy hv
    · exact NativeQNonaxisFieldTargets.nativeQNonaxisFieldTarget_proof D F hp hq hg hε hchart hlt C y hy hv
  exact CancelOutside.nativeCancelOutsideTarget_holds D F hp hq hg hε hchart hlt C x hx hxp hxq

/-- Produce the SAME actual smooth compactly supported field, from original
raw good-pair data, with all nonzero and relative-end conclusions as OUTPUTS.
No compact slab, successful field, nonzero, capture or escape certificate is input. -/
theorem exists_native_canonical_field_nonzero
    (hgood : F.nativeGoodPairAt ε p q hp hq) :
    ∃ C : CanonicalFullCancelConsts D F hp hq ε,
      let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
      ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5→ℝ)) ∞
        (fun x => (⟨x,k.field x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) ∧
      IsCompact k.carrier ∧ IsCompact (tsupport k.field) ∧
      tsupport (fun x => k.field x-D.V x)⊆k.carrier ∧
      (∀ x∈k.carrier, nativeModel.IsInteriorPoint x) ∧
      (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)), k.field x=D.V x) ∧
      (∀ x∉k.carrier, k.field x=D.V x) ∧
      (∀ x : CappedCylinder (U:Set P), g x∈Icc a b → k.field x≠0) := by
  obtain ⟨C,hsm,hK,hS,hsupp,hint,hend,hout⟩ :=
    CanonicalFieldPackage.exists_native_canonical_field D F hg hp hq hε hgood hchart hlt
  exact ⟨C,hsm,hK,hS,hsupp,hint,hend,hout,
    fun x hx => field_ne_zero D F hp hq hg hε hchart hlt C hx⟩

end Poincare4D.NativeRelativeCriticalSwap.CompleteNativeField
