import NativeCancelOutsideTarget
import NativePBallNonzero

/-! The same actual ambient field, not a replacement local model. The only
new argument matches the literal canonical assembly pullback with Claude's
proved whole p-ball model, and maps a proposed actual zero through mfderiv. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.ActualPBallField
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

/-- Definition correspondence between the actual pullback and the already
proved literal p-ball formula; no new geometric certificate is input. -/
theorem pullback_canonical_field_p {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*ε) :
    let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
    mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart p hp).χ.symm ((D.chart p hp).χ y)
      (k.field ((D.chart p hp).χ y)) = pChartCancellationModel C.cone C.consts y := by
  classical
  let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
  change mfderiv _ _ _ _ (k.field _) = _
  rw [k.pullback_field_p_of_sq_lt hy]
  simp only [k,canonicalFieldParameters,CanonicalFullCancelConsts.middleParameters,
    rp,rq,pModel,mprime,ρA,ρB,ε₁,ε₂,η,pChartZ,
    NativeMiddleField.Parameters.orientedTube,NativeMiddleField.Parameters.tube,
    NativeMiddleField.Parameters.β,NativeMiddleField.Parameters.β',
    NativeMiddleField.Parameters.ψ,NativeMiddleField.Parameters.ψ',
    NativeMiddleField.Parameters.lo₁,NativeMiddleField.Parameters.lo₂,
    NativeMiddleField.Parameters.hi₁,NativeMiddleField.Parameters.hi₂,
    NativeMiddleField.Parameters.ζ,pChartCancellationModel,
    NativeLevelTransitionTargets.pChartZ, C.cone.rhoA_eq,C.cone.rhoB_eq,
    CancelBufferCone.rhoA,CancelBufferCone.rhoB,bufferEta,lowerEps,upperEps,
    CancelAxisTube.AxisData.orientedTube,CancelAxisTube.AxisData.qUq,
    C.cone.lo_eq,C.cone.hi_eq,C.cone.gamma_eq,C.cone.nu_eq]
  rfl

/-- The SAME actual ambient field is nonzero on the WHOLE p-ball. -/
theorem actual_field_pball_nonzero {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*ε) :
    let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
    k.field ((D.chart p hp).χ y) ≠ 0 := by
  let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
  change k.field _ ≠ 0
  intro hzero
  have he := pullback_canonical_field_p D F hp hq hg hε hchart hlt C hy
  have hn := PBallNonzero.nativePBallNonzeroTarget_holds D F hg hp hq hε hchart hlt C.cone C.consts y hy
  apply hn
  rw [← he]
  change mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart p hp).χ.symm _ (k.field _) = 0
  rw [hzero]
  exact map_zero _

end Poincare4D.NativeRelativeCriticalSwap.ActualPBallField
