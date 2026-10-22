import InteriorCorridorUniform

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.MonotoneConnectorTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap InteriorCorridorTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Honest original monotone arc input. Smoothness is only required on an
actual open neighbourhood of the enlarged closed parameter interval. -/
structure MonotoneArc (g : CappedCylinder (U:Set P)→ℝ)
    (O : Set (CappedCylinder (U:Set P))) (a b delta : ℝ)
    (gamma : ℝ→CappedCylinder (U:Set P)) : Prop where
  ordered : a<b
  margin : 0<delta
  smoothNear : ∃ J : Set ℝ,IsOpen J ∧ Icc (a-delta) (b+delta)⊆J ∧
    ContMDiffOn 𝓘(ℝ,ℝ) nativeModel ∞ gamma J
  inside : ∀ t∈Icc (a-delta) (b+delta),gamma t∈O
  height : ∀ t∈Icc (a-delta) (b+delta),g (gamma t)=t

/-- Exact local extension checkpoint, without a successful extension input. -/
structure LocalVelocityExtension {g : CappedCylinder (U:Set P)→ℝ}
    (O : Set (CappedCylinder (U:Set P))) (a b : ℝ)
    (gamma : ℝ→CappedCylinder (U:Set P)) (t : ℝ) where
  N : Set (CappedCylinder (U:Set P))
  openN : IsOpen N
  contains : gamma t∈N
  subset : N⊆O
  V : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x
  smooth : ContMDiffOn nativeModel nativeModel.tangent ∞
    (fun x=>(⟨x,V x⟩ : TangentBundle nativeModel _)) N
  agrees : ∀ s∈Icc a b,gamma s∈N→V (gamma s)=mfderiv 𝓘(ℝ,ℝ) nativeModel gamma s (1:ℝ)
  positive : ∀ x∈N,(0:ℝ)<(mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x) : ℝ)

/-- Full raw target. Every successful field and complete flow is an OUTPUT. -/
def actualMonotoneConnectorTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O)
    (hInt : ∀ x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀ x∈O,¬IsCriticalPointAt nativeModel g x)
    (a b delta : ℝ) (gamma : ℝ→CappedCylinder (U:Set P))
    (hArc : MonotoneArc g O a b delta gamma),
    ∃ (A : InteriorField g (gamma '' Icc a b) O) (F : CompleteCorridorFlow A),
      (∀ t∈Icc a b,A.V (gamma t)=mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)) ∧
      (∀ s∈Icc a b,∀ t∈Icc a b,F.flow (t-s) (gamma s)=gamma t) ∧
      (∀ s∈Icc a b,∀ t∈Icc a b,∀ r∈uIcc 0 (t-s),
        s+r∈Icc a b ∧ F.flow r (gamma s)=gamma (s+r)) ∧
      (∀ x∈A.endOpen,∀ r : ℝ,F.flow r x=x)

/-- Raw local checkpoint; a supplied velocity extension is NOT a premise. -/
def actualLocalVelocityExtensionTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O)
    (hInt : ∀ x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀ x∈O,¬IsCriticalPointAt nativeModel g x)
    (a b delta : ℝ) (gamma : ℝ→CappedCylinder (U:Set P))
    (hArc : MonotoneArc g O a b delta gamma) (t : ℝ) (ht : t∈Icc a b),
    Nonempty (LocalVelocityExtension (g:=g) O a b gamma t)

#print actualMonotoneConnectorTarget
#print actualLocalVelocityExtensionTarget
end Poincare4D.MonotoneConnectorTargets
