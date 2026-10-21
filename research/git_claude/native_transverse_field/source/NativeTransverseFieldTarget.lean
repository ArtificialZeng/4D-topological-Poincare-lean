import NativeCancellationTransit
import NativeNormalChartInterior

/-! Specification only: the actual native transverse deformation/field.
This is the first genuine field supplier needed by CancelField. The raw
regular-domain input will later be instantiated by DS184, whose numeric
buffer, avoidance and closed-ball margin proofs are outside this task. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeTransverseFieldTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

def nativeTransverseTube {D : GradientLikeStrip fiveModel g a b crit}
    (F : RelativeGradientFlow D) {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    (lo hi c₂ : ℝ) : Set (CappedCylinder (U:Set P)) :=
  (g ⁻¹' Ioo lo hi) ∩ (F.π c₂) ⁻¹'
    ((D.chart q hq).χ '' {y | morseNorm 5 y<D.rm q hq})

def nativeTransverseCoordinates {D : GradientLikeStrip fiveModel g a b crit}
    (F : RelativeGradientFlow D) {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    (c₂ : ℝ) (x : CappedCylinder (U:Set P)) : Fin 5→ℝ :=
  (D.chart q hq).χ.symm (F.π c₂ x)

def nativeTransverseZeta {D : GradientLikeStrip fiveModel g a b crit}
    (F : RelativeGradientFlow D) {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    (c₂ : ℝ) (x : CappedCylinder (U:Set P)) : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)) :=
  posPart (D.chart q hq).hk (nativeTransverseCoordinates F hq c₂ x)

def nativeTransverseLevelLift {D : GradientLikeStrip fiveModel g a b crit}
    {q : CappedCylinder (U:Set P)} (hq : q∈crit) (ν r : ℝ) (y : Fin 5→ℝ) : Fin 5→ℝ :=
  recombine (D.chart q hq).hk
    ((Real.sqrt (Real.exp (-2*r)*‖posPart (D.chart q hq).hk y‖^2+2*ν) /
      Real.sqrt (‖posPart (D.chart q hq).hk y‖^2+2*ν)) • negPart (D.chart q hq).hk y)
    (Real.exp (-r) • posPart (D.chart q hq).hk y)

def nativeLevelDeformation {D : GradientLikeStrip fiveModel g a b crit}
    (F : RelativeGradientFlow D) {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    (c₂ ν r : ℝ) (x : CappedCylinder (U:Set P)) : CappedCylinder (U:Set P) :=
  F.flow (c₂-g x) ((D.chart q hq).χ
    (nativeTransverseLevelLift (D:=D) hq ν r (nativeTransverseCoordinates F hq c₂ x)))

def nativeLevelDeformationDomain {D : GradientLikeStrip fiveModel g a b crit}
    (F : RelativeGradientFlow D) {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    (lo hi c₂ ν : ℝ) : Set (ℝ×CappedCylinder (U:Set P)) :=
  {z | z.2∈nativeTransverseTube F hq lo hi c₂ ∧
    morseNorm 5 (nativeTransverseLevelLift (D:=D) hq ν z.1
      (nativeTransverseCoordinates F hq c₂ z.2))<D.rm q hq}

def nativeTransverseField {D : GradientLikeStrip fiveModel g a b crit}
    (F : RelativeGradientFlow D) {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    (c₂ ν : ℝ) (x : CappedCylinder (U:Set P)) : TangentSpace fiveModel x :=
  mfderiv 𝓘(ℝ,ℝ) fiveModel (fun r => nativeLevelDeformation F hq c₂ ν r x) 0 (1:ℝ)

/-- Exact successor contract. The field is the actual derivative of the
explicit level deformation above. No field, deformation, smoothness,
derivative or native-interiority certificate is an input. -/
def nativeTransverseFieldTarget : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D),
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g →
    ∀ (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))), (D.chart q hq).k=1 →
    ∀ {ν lo hi : ℝ}, 0<ν → g q-ν∈Ioo a b → lo<g q-ν ∧ g q-ν<hi →
    (g ⁻¹' Ioo lo hi⊆F.regularFlowDomain (g q-ν)) →
    let c₂ := g q-ν
    let tube := nativeTransverseTube F hq lo hi c₂
    let w := nativeTransverseCoordinates F hq c₂
    let ζ := nativeTransverseZeta F hq c₂
    let G := nativeLevelDeformation F hq c₂ ν
    let Z := nativeTransverseField F hq c₂ ν
    let Ω := nativeLevelDeformationDomain F hq lo hi c₂ ν
    IsOpen tube ∧ (∀ x∈tube, nativeModel.IsInteriorPoint x) ∧
    ContMDiffOn fiveModel 𝓘(ℝ,Fin 5→ℝ) ∞ w tube ∧
    ContMDiffOn fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) ∞ ζ tube ∧
    IsOpen Ω ∧ (∀ x∈tube, (0,x)∈Ω ∧ G 0 x=x) ∧
    ContMDiffOn (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
      (fun z : ℝ×CappedCylinder (U:Set P) => G z.1 z.2) Ω ∧
    ContMDiffOn fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5→ℝ)) ∞
      (fun x => (⟨x,Z x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) tube ∧
    (∀ x∈tube,
      (∀ᶠ r in 𝓝 (0:ℝ), G r x∈tube ∧ g (G r x)=g x ∧ ζ (G r x)=Real.exp (-r) • ζ x) ∧
      dfV fiveModel g Z x=0 ∧
      (NormedSpace.fromTangentSpace (ζ x))
        (mfderiv fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) ζ x (Z x))=-ζ x ∧
      (NormedSpace.fromTangentSpace (ζ x))
        (mfderiv fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) ζ x (D.V x))=0 ∧
      (Z x=0 ↔ ζ x=0)) ∧
    (∀ x∈tube, ∀ s : ℝ, F.flow s x∈tube → ζ (F.flow s x)=ζ x)

#check @nativeTransverseFieldTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeTransverseFieldTargets
