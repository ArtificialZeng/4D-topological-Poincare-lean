import NativePFirstAxialEntry
import NativeQPositiveFaceTarget

/-! LEAD-006: literal native crossing sets and reference Lyapunov function,
CancelFlowExit.lean:28–1000. Both raw targets use the original capped W,
one supplied radius/control tuple and any actual same-field Flow. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCrossingRegionTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativeLevelTransitionTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

section Regions
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}

def pClosedAnnulus (C : CanonicalBufferCone D F hp hq ε) (ρs : ℝ) : Set (CappedCylinder (U:Set P)) :=
  (D.chart p hp).χ '' {y | ρs≤morseNorm 5 y ∧ morseNorm 5 y≤C.data.ρB}

def pBall (C : CanonicalBufferCone D F hp hq ε) : Set (CappedCylinder (U:Set P)) :=
  (D.chart p hp).χ '' {y | morseNorm 5 y^2<3*ε}

def qBall (C : CanonicalBufferCone D F hp hq ε) : Set (CappedCylinder (U:Set P)) :=
  (D.chart q hq).χ '' {y | morseNorm 5 y^2<3*ε}

def sheetAxialDefect (C : CanonicalBufferCone D F hp hq ε)
    (v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) : ℝ :=
  CancelModel.axialDefect C.e₁
    (pChartTransition F hp hq (g p+C.data.γ) (g q-C.data.ν) C.data.ν C.data.u₀ v)

def rζ (C : CanonicalBufferCone D F hp hq ε) (y : Fin 5→ℝ) : ℝ :=
  -C.data.ν+Real.sqrt (C.data.ν^2+NativeQPositiveFaceTargets.qNormProductSq C y)

def ζhat (C : CanonicalBufferCone D F hp hq ε) (y : Fin 5→ℝ) :
    EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)) :=
  (Real.sqrt (rζ C y)*‖posPart (D.chart q hq).hk y‖⁻¹) • posPart (D.chart q hq).hk y

def qAxialDefect (C : CanonicalBufferCone D F hp hq ε) (y : Fin 5→ℝ) : ℝ :=
  sheetAxialDefect C (ζhat C y)

def qNonpositiveChartRegion (C : CanonicalBufferCone D F hp hq ε) : Set (CappedCylinder (U:Set P)) :=
  (D.chart q hq).χ '' {y | morseNorm 5 y^2≤3*ε ∧
    C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y≤0}

variable (C : CanonicalBufferCone D F hp hq ε) (K : NativeFullCancelConsts C.data C.σ ε)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q)

def middle : Set (CappedCylinder (U:Set P)) :=
  let k := parameters C K hg hε hchart hlt
  k.middle.carrier∩g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁

def crossingRegion (ρs : ℝ) : Set (CappedCylinder (U:Set P)) :=
  pClosedAnnulus C ρs∪middle C K hg hε hchart hlt∪
    NativeQPositiveFaceTargets.qPositiveRegion C K hg hε hchart hlt

def lyapunovFunction (x : CappedCylinder (U:Set P)) : ℝ :=
  let k := parameters C K hg hε hchart hlt
  if x∈pBall C then CancelModel.axialDefect C.e₁ ((D.chart p hp).χ.symm x)
  else if x∈qBall C then qAxialDefect C ((D.chart q hq).χ.symm x)
  else if x∈k.middle.orientedTube then sheetAxialDefect C (k.middle.ζ x) else 0

def crossingExitSet (ρs : ℝ) : Set (CappedCylinder (U:Set P)) :=
  (D.chart p hp).χ '' {y | morseNorm 5 y=ρs}∪
    (NativeQPositiveFaceTargets.qPositiveRegion C K hg hε hchart hlt∩qNonpositiveChartRegion C)
end Regions

/-- Reference :356. All preceding orbit membership is the segment premise
of the monotonicity statement itself, not a raw successful-exit hypothesis. -/
def nativeCrossingLyapunovAntitoneTarget [T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) (_G : NativeGood C K hg hε hchart hlt)
    (ρs : ℝ) (_hAs : C.data.ρA≤ρs) (_hsB : ρs<C.data.ρB)
    (_hcut : ∀ y : Fin 5→ℝ, morseNorm 5 y≤ρs → 9/10≤CancelModel.ψp C.data.ρA C.data.ρB y)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))),
    let k := parameters C K hg hε hchart hlt
    (∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
    ∀ (x : CappedCylinder (U:Set P)) (T : ℝ),
      (∀ s∈Icc 0 T, Φ s x∈crossingRegion C K hg hε hchart hlt ρs) →
      AntitoneOn (fun s=>lyapunovFunction C K hg hε hchart hlt (Φ s x)) (Icc 0 T)

/-- Reference :996, on the same original capped W with the full closed
preceding crossing-region stay segment as an output. -/
def nativeCrossingRegionHitTarget [T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) (_G : NativeGood C K hg hε hchart hlt)
    (ρs : ℝ) (_hAs : C.data.ρA≤ρs) (_hsB : ρs<C.data.ρB)
    (_hcut : ∀ y : Fin 5→ℝ, morseNorm 5 y≤ρs → 9/10≤CancelModel.ψp C.data.ρA C.data.ρB y)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))),
    let k := parameters C K hg hε hchart hlt
    (∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
    ∀ x∈crossingRegion C K hg hε hchart hlt ρs,
      ∃ t : ℝ, 0≤t ∧ Φ t x∈crossingExitSet C K hg hε hchart hlt ρs ∧
        ∀ s∈Icc 0 t, Φ s x∈crossingRegion C K hg hε hchart hlt ρs

#check @nativeCrossingLyapunovAntitoneTarget
#print nativeCrossingLyapunovAntitoneTarget
#check @nativeCrossingRegionHitTarget
#print nativeCrossingRegionHitTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeCrossingRegionTargets
