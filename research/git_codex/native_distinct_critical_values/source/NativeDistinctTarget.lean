import ActualNonzeroShift

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeDistinctTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

def criticalSet (g : CappedCylinder (U:Set P)→ℝ) : Set (CappedCylinder (U:Set P)) :=
  {x | IsCriticalPointAt nativeModel g x}

/-- OUTPUT clauses shared by finite and countable perturbations. The literal
original record supplies actual smoothness, properness and compact sublevels. -/
structure Preservation (g h : CappedCylinder (U:Set P)→ℝ) : Prop where
  critical : ∀ x,IsCriticalPointAt nativeModel h x ↔ IsCriticalPointAt nativeModel g x
  index : ∀ x,IsCriticalPointAt nativeModel g x → morseIndex nativeModel h x=morseIndex nativeModel g x
  openEnds : ∃ O : Set (CappedCylinder (U:Set P)),IsOpen O ∧
    range (bottom (U:Set P)) ∪ range (top (U:Set P)) ⊆ O ∧ EqOn h g O

/-- TRUE raw FINAL: no finite critical-set premise and no desired shift,
distinctness, successful assembly or Boundaryless-W certificate. -/
def nativeDistinctCriticalValuesTarget : Prop :=
  ∀ [_resident : Nonempty P] (D₀ : OriginalMorseData U g f₀ f₁),
    ∃ (h : CappedCylinder (U:Set P)→ℝ) (Dh : OriginalMorseData U h f₀ f₁),
      Preservation g h ∧ (∀ x,|h x-g x|<(1:ℝ)/2) ∧ InjOn h (criticalSet g)

/-- TRUE finite CP1: S may be empty. All original critical points/indices
are preserved, including outside S, whose values remain unchanged. -/
def nativeFiniteDistinctTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁)
    (S : Finset (CappedCylinder (U:Set P))) (hS : (S:Set _)⊆criticalSet g)
    (η : ℝ) (hη : 0<η),
    ∃ (h : CappedCylinder (U:Set P)→ℝ) (Dh : OriginalMorseData U h f₀ f₁)
      (K : Set (CappedCylinder (U:Set P))),
      IsCompact K ∧ (∀ x∈K,nativeModel.IsInteriorPoint x) ∧ EqOn h g Kᶜ ∧
      Preservation g h ∧ (∀ x,|h x-g x|<η) ∧ InjOn h (S:Set _) ∧
      (∀ x,IsCriticalPointAt nativeModel g x→x∉S→h x=g x) ∧
      Dh.neighborhood=D₀.neighborhood ∧
      Dh.bottom_neighborhood=D₀.bottom_neighborhood\K ∧
      Dh.top_neighborhood=D₀.top_neighborhood\K

/-- The countability/local-finiteness leaf of CP2, from actual compact
sublevels and finite-on-compact. This does not assert a support assembly. -/
def nativeCriticalCountabilityTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁),
    (criticalSet g).Countable ∧ (g '' criticalSet g).Countable ∧
    (∀ c : ℝ,{x | g x≤c ∧ IsCriticalPointAt nativeModel g x}.Finite) ∧
    (∀ x : CappedCylinder (U:Set P),∃ O : Set (CappedCylinder (U:Set P)),
      IsOpen O ∧ x∈O ∧ (O∩criticalSet g).Finite) ∧
    (∀ c : ℝ,(Iic c∩(g '' criticalSet g)).Finite)

#print nativeDistinctCriticalValuesTarget
#print nativeFiniteDistinctTarget
#print nativeCriticalCountabilityTarget
end Poincare4D.NativeDistinctTargets
