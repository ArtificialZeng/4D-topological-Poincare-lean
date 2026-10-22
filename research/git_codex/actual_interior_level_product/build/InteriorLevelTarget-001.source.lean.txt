import InteriorCorridorUniform

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.InteriorLevelTargets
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

/-- OUTPUT: actual product of a signed time interval with the SAME old level.
The open image is defined without imposing a closed level equality. -/
structure InteriorLevelProduct {K O : Set (CappedCylinder (U:Set P))}
    (A : InteriorField g K O) (F : CompleteCorridorFlow A) (a : ℝ) where
  T : ℝ
  uniform : UniformCorridor A F T
  tau : ℝ
  tau_eq : tau=T/2
  positive : 0<tau
  V : Set (CappedCylinder (U:Set P))
  room : V={x | ∀ s∈Icc (-T) T,F.flow s x∈A.N}
  openV : IsOpen V
  containsV : K⊆V
  subsetV : V⊆O
  Y : Set (CappedCylinder (U:Set P))
  image : Y={y | |g y-a|<tau ∧ F.flow (-(g y-a)) y∈V}
  openY : IsOpen Y
  containsY : K⊆Y
  subsetY : Y⊆O
  H : (Ioo (-tau) tau × {x : CappedCylinder (U:Set P) // x∈V ∧ g x=a}) ≃ₜ Y
  forward : ∀ p,(H p : CappedCylinder (U:Set P))=F.flow p.1 p.2
  inverse_time : ∀ y,((H.symm y).1 : ℝ)=g y-a
  inverse_base : ∀ y,((H.symm y).2 : CappedCylinder (U:Set P))=F.flow (-(g y-a)) y
  height : ∀ p,g (H p)=a+(p.1 : ℝ)
  zero : ∀ (x : {x : CappedCylinder (U:Set P) // x∈V ∧ g x=a})
    (h0 : (0:ℝ)∈Ioo (-tau) tau),(H (⟨0,h0⟩,x) : CappedCylinder (U:Set P))=x

/-- Raw source-faithful target. Field, flow, time, rooms and full homeomorphism
are all internally produced. Empty K is allowed. No supplied product/flow success. -/
def actualInteriorLevelProductTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁)
    (K : Set (CappedCylinder (U:Set P))) (hK : IsCompact K)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O) (hKO : K⊆O)
    (hInt : ∀ x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀ x∈O,¬IsCriticalPointAt nativeModel g x)
    (a : ℝ) (hLevel : ∀ x∈K,g x=a),
    ∃ (A : InteriorField g K O) (F : CompleteCorridorFlow A),
      Nonempty (InteriorLevelProduct A F a)

#print actualInteriorLevelProductTarget
end Poincare4D.InteriorLevelTargets
