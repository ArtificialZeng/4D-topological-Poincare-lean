import NativeQRegionExit

/-! SPEC ONLY. The exact next q-side consumer after finite qRegion exit is
the designated-face conclusion in reference CancelFlowQ2 121–170.
No whole-qBall entry/exit or middle-entry conclusion is substituted. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQRegionFaceTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeFullCancelConstsTargets NativeLevelTransitionTargets NativeCancelHdBTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open GoodCancelConsts NativeQRegionGeometryTargets

section SameData
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}

/-- Literal reference qLowerExitRegion; the closed 3ε model ball is intentional. -/
def qLowerExitRegion (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) : Set (CappedCylinder (U:Set P)) :=
  (D.chart q hq).χ '' {y | morseNorm 5 y^2≤3*ε ∧
    C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y≤-(2*K.δ)}

/-- Literal reference union of the lower signed exit region and the hi₁ sublevel. -/
def qExitSet (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) : Set (CappedCylinder (U:Set P)) :=
  qLowerExitRegion C K ∪ {x | g x≤(GoodCancelConsts.parameters C K hg hε hchart hlt).middle.hi₁}
end SameData

/-- OPEN exact native version of reference exists_exit_qRegion_face.
SAME C/K/G and the GIVEN actual same-S Phi are retained. Desired stay,
barrier/first-hit/axis sign/entry/exit conclusions are not input certificates.
At time t the point is still in closed Q and hits one designated face; the
statement does not incorrectly demand that this endpoint be outside Q. -/
def nativeQRegionFaceTarget [T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (_G : GoodCancelConsts.NativeGood C K hg hε hchart hlt),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    ∀ Φ : Flow ℝ (CappedCylinder (U:Set P)),
      (∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
      ∀ x∈NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt,
        ∃ t : ℝ, 0≤t ∧
          (∀ s∈Icc 0 t, Φ s x∈NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt) ∧
          (∀ s∈Ico 0 t, Φ s x∉qExitSet C K hg hε hchart hlt) ∧
          (C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ t x))=-(2*K.δ) ∨
            g (Φ t x)=k.middle.hi₁)

#check @qLowerExitRegion
#check @qExitSet
#check @nativeQRegionFaceTarget
#print nativeQRegionFaceTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeQRegionFaceTargets
