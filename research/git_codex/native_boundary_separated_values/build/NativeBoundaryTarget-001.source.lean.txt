import NativeDistinctConsumers

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeBoundaryTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open NativeDistinctTargets NativeDistinctFamilyTargets NativeDistinctFamily
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

def endValues (f₀ : P→ℝ) (f₁ : U→ℝ) : Set ℝ :=
  (f₀ '' {x | IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x}) ∪
  (f₁ '' {x | IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x})

def EndSeparated (g h : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ) : Prop :=
  ∀ p,IsCriticalPointAt nativeModel g p→
    (∀ x,IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x→h p≠f₀ x) ∧
    (∀ x,IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x→h p≠f₁ x)

/-- TRUE raw Final: only original data and an actual resident. The end
functions are fixed; their event values may coincide with one another. -/
def nativeBoundarySeparatedValuesTarget : Prop :=
  ∀ [_resident : Nonempty P] (D₀ : OriginalMorseData U g f₀ f₁),
    ∃ (h : CappedCylinder (U:Set P)→ℝ) (Dh : OriginalMorseData U h f₀ f₁),
      Preservation g h ∧ (∀ x,|h x-g x|<(1:ℝ)/2) ∧ InjOn h (criticalSet g) ∧
      EndSeparated g h f₀ f₁

/-- TRUE CP1: arbitrary finite forbidden VALUES in a genuine open region;
all single-shift preservation comes from the sealed original supplier. -/
def nativeFiniteForbiddenShiftTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁) (p : criticalSet g)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O) (hpO : p.val∈O)
    (F : Set ℝ) (hF : F.Finite),
    ∃ A : PointPacket D₀ p,A.K⊆O ∧
      A.h p.val∈Ioo (g p.val-1/4) (g p.val+1/4) ∧ A.h p.val∉F

/-- OUTPUT only: an original three-stratum event window, with centre
regularity of the end functions proved rather than inferred from a puncture. -/
structure IsolatedEventWindow (h : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (p : CappedCylinder (U:Set P)) (δ : ℝ) : Prop where
  positive : 0<δ
  bound : δ≤1
  left : RegularAt (g:=h) (f₀:=f₀) (f₁:=f₁) (h p-δ)
  right : RegularAt (g:=h) (f₀:=f₀) (f₁:=f₁) (h p+δ)
  strip : MorseStrip nativeModel h (h p-δ) (h p+δ)
  native : ∀ x,(h x∈Icc (h p-δ) (h p+δ) ∧ IsCriticalPointAt nativeModel h x)↔x=p
  bottom : ∀ x,f₀ x∈Icc (h p-δ) (h p+δ)→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x
  top : ∀ x,f₁ x∈Icc (h p-δ) (h p+δ)→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x

/-- TRUE CP2 raw consumer, from original data rather than an isolated-window
success certificate. -/
def nativeBoundaryIsolatedWindowsTarget : Prop :=
  ∀ [_resident : Nonempty P] (D₀ : OriginalMorseData U g f₀ f₁),
    ∃ (h : CappedCylinder (U:Set P)→ℝ) (Dh : OriginalMorseData U h f₀ f₁),
      Preservation g h ∧ (∀ x,|h x-g x|<(1:ℝ)/2) ∧ InjOn h (criticalSet g) ∧
      EndSeparated g h f₀ f₁ ∧ ∀ p,IsCriticalPointAt nativeModel h p→
        ∃ δ : ℝ,IsolatedEventWindow h f₀ f₁ p δ

#print nativeBoundarySeparatedValuesTarget
#print nativeFiniteForbiddenShiftTarget
#print nativeBoundaryIsolatedWindowsTarget
end Poincare4D.NativeBoundaryTargets
