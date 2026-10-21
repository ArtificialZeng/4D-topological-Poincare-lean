import NativeLevelTransition

/-! OPEN specification only. The next actual consumer of the proved native
level transition is the strict axial-defect inequality on the whole oriented
p-ball. No successful derivative, field scaling, or hdB certificate is input.
The sign selects the very same actual q arm used by the flow-entry equality.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelHdBTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeLevelTransitionTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Literal reference `CancelModel.axialDefectDeriv`, using the already
defined actual Euclidean axial continuous linear map. -/
def axialDefectDifferential (e₁ y : Fin 5→ℝ) : (Fin 5→ℝ) →L[ℝ] ℝ :=
  (transitionAxial e₁ y / morseNorm 5 y^3) • LevelTransition.axialL y -
    (morseNorm 5 y)⁻¹ • LevelTransition.axialL e₁

def negativeCoordinate {k : ℕ} (hk : k≤5) (hk1 : k=1) (y : Fin 5→ℝ) : ℝ :=
  negPart hk y ⟨0,by omega⟩

/-- First independently useful stage: actual field homogeneity along an
index-zero flow ray. The deformation, Z and both endpoint tubes are literal.
This is an OPEN goal, not an assumption of `nativeCancelHdBTarget`. -/
def nativePChartZRadialTarget : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D),
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g →
    ∀ (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
      (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))),
    (D.chart p hp).k=0 → (D.chart q hq).k=1 →
    ∀ {ν lo hi : ℝ}, 0<ν → g q-ν∈Ioo a b → g q-ν∈Ioo lo hi →
    g p+(D.chart p hp).r₀^2/2<lo →
    (g ⁻¹' Ioo lo hi⊆F.regularFlowDomain (g q-ν)) →
    ∀ (y : Fin 5→ℝ) (t : ℝ), morseNorm 5 y<D.rm p hp →
    (D.chart p hp).χ y∈nativeTransverseTube F hq lo hi (g q-ν) →
    0<t → t≤1 →
    (D.chart p hp).χ (t • y)∈nativeTransverseTube F hq lo hi (g q-ν) →
    pChartZ F hp hq (g q-ν) ν (t • y)=t • pChartZ F hp hq (g q-ν) ν y

/-- Genuine p-ball hdB, with all raw level, band, radius, arm and flow data.
The conclusion is exactly the strict inequality consumed in CancelConsts.hdB;
delta-prime is subsequently chosen smaller than the produced delta-zero.
The `lo` inequality is the raw exclusion of the p critical core, not a
successful cone or derivative assumption. -/
def nativeCancelHdBTarget : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D),
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g →
    ∀ (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
      (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))),
    (D.chart p hp).k=0 → ∀ (hkq : (D.chart q hq).k=1),
    ∀ {ε ν γ lo hi : ℝ}, 0<ε → 0<ν → 0<γ →
    2*γ<3*ε → 3*ε<D.rm p hp^2 →
    g p+(D.chart p hp).r₀^2/2<lo →
    let c₁ := g p+γ
    let c₂ := g q-ν
    lo<c₁ ∧ c₁<c₂ ∧ c₂<hi → c₁∈Ioo a b → c₂∈Ioo a b →
    (g ⁻¹' Ioo lo hi⊆F.regularFlowDomain c₂) →
    ∀ (u₀ y₀ : Fin 5→ℝ),
    morseNorm 5 u₀<D.rm q hq → posPart (D.chart q hq).hk u₀=0 →
    morseNorm 5 u₀^2=2*ν → morseNorm 5 y₀<D.rm p hp →
    morseNorm 5 y₀^2=2*γ →
    F.flow (c₂-c₁) ((D.chart q hq).χ u₀)=(D.chart p hp).χ y₀ →
    ∀ σ : ℝ, (σ=1 ∨ σ=-1) →
    0<σ*negativeCoordinate (D.chart q hq).hk hkq u₀ →
    ∃ δ₀ : ℝ, 0<δ₀ ∧
      ∀ y : Fin 5→ℝ, morseNorm 5 y^2<3*ε →
        (D.chart p hp).χ y∈nativeTransverseTube F hq lo hi c₂ →
        0<σ*negativeCoordinate (D.chart q hq).hk hkq
          (nativeTransverseCoordinates F hq c₂ ((D.chart p hp).χ y)) →
        0<‖nativeTransverseZeta F hq c₂ ((D.chart p hp).χ y)‖ →
        ‖nativeTransverseZeta F hq c₂ ((D.chart p hp).χ y)‖<δ₀ →
        axialDefectDifferential (transitionAxis y₀) y (pChartZ F hp hq c₂ ν y)<0

#check @nativeCancelHdBTarget
#check @nativePChartZRadialTarget
#print nativeCancelHdBTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelHdBTargets
