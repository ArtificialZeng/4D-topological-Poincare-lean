import NativeCancelOutsideTarget

/-! Faithful native version of reference CancelConsts.Good. This module only
defines its complete geometric record and the OPEN original-data producer
target. No existence, escape, cancellation or product proof is asserted. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.GoodCancelConsts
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

section SameData
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}

/-- The actual assembled-field parameters on the SAME fixed cone C and K. -/
abbrev parameters (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) : NativeCancelFieldAssembly.Parameters D F hp hq :=
  canonicalFieldParameters D F hp hq hg hε hchart hlt ⟨C,K⟩

/-- Literal reference qNormProductBound/(2*ε₂-η) square root. -/
def νm (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) : ℝ :=
  Real.sqrt (K.δ'^2*(2*C.data.ν+K.δ'^2)/(2*C.data.ν-bufferEta D hp hq ε))

/-- Literal reference ν, evaluated at the final selected δ. -/
def νMax (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) : ℝ :=
  Real.sqrt ((νm C K)^2+K.τ^2*(parameters C K hg hε hchart hlt).uB^2+2*K.δ^2)

/-- ALL fields of reference Flow/CancelGood.lean:76--96 on the original
native D/F and the same canonical attaching data. The support carrier is the
actual p/q support union and closed middle flow tube. -/
structure NativeGood (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) where
  δ'' : ℝ
  hδ'δ'' : K.δ'<δ''
  hδ''ε : δ''^2<ε
  hHσ : ∀ v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)), ‖v‖<δ'' →
    ‖v‖^2<ε ∧
      flowedTransitionSheet F hq (g p+C.data.γ) (g q-C.data.ν) C.data.ν C.data.u₀ v∈
        (D.chart p hp).χ '' {y | morseNorm 5 y^2<3*ε} ∧
      0<transitionAxial C.e₁
        (pChartTransition F hp hq (g p+C.data.γ) (g q-C.data.ν) C.data.ν C.data.u₀ v)
  hLσ : ∀ v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)), v≠0 → ‖v‖<δ'' →
    axialDefectDifferential C.e₁
      (pChartTransition F hp hq (g p+C.data.γ) (g q-C.data.ν) C.data.ν C.data.u₀ v)
      (pChartZ F hp hq (g q-C.data.ν) C.data.ν
        (pChartTransition F hp hq (g p+C.data.γ) (g q-C.data.ν) C.data.ν C.data.u₀ v))<0
  hδ'8 : 8*K.δ'^2≤ε
  hζmin : ∀ y : Fin 5→ℝ, C.data.ρA≤morseNorm 5 y → morseNorm 5 y≤C.data.ρB →
    K.τ^2/4≤CancelModel.axialDefect C.e₁ y →
    (D.chart p hp).χ y∈(parameters C K hg hε hchart hlt).middle.orientedTube →
    2*K.δ≤‖(parameters C K hg hε hchart hlt).middle.ζ ((D.chart p hp).χ y)‖
  hδq : 4*K.δ^2<3*ε-(1+2*K.τ^2)*(parameters C K hg hε hchart hlt).uB^2-2*(νm C K)^2
  ρ₁ : ℝ
  T₂ : ℝ
  hρ₁ : 0<ρ₁
  hT₂ : 0≤T₂
  harm : ∀ y : Fin 5→ℝ, morseNormalForm (D.chart q hq).hk (g q) y=g q-ε →
    C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y<0 →
    4*(‖negPart (D.chart q hq).hk y‖^2*‖posPart (D.chart q hq).hk y‖^2)≤ρ₁^4 →
    (∀ s∈Icc 0 T₂, F.flow s ((D.chart q hq).χ y)∉(parameters C K hg hε hchart hlt).carrier) ∧
      g (F.flow T₂ ((D.chart q hq).χ y))<a
  hδarm : 16*K.δ^2*(νMax C K hg hε hchart hlt)^2≤ρ₁^4
end SameData

/-- OPEN faithful existence target: choose K internally on the SAME supplied
canonical cone C. No full-constants choice, escape family, ζ-separation or
successful Good field is supplied as a premise. -/
def nativeGoodCancelConstsTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    {ε : ℝ} (hε : 0<ε) (_hgood : F.nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε),
    ∃ K : NativeFullCancelConsts C.data C.σ ε, Nonempty (NativeGood C K hg hε hchart hlt)

#check @NativeGood
#check @NativeGood.hHσ
#check @NativeGood.hLσ
#check @NativeGood.hζmin
#check @NativeGood.harm
#check @NativeGood.hδarm
#print nativeGoodCancelConstsTarget
end Poincare4D.NativeRelativeCriticalSwap.GoodCancelConsts
