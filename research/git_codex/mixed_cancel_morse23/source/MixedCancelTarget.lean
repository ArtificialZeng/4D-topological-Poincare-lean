import NativeHighPairPreservation
import CancelOriginalMorseFinal
import Mathlib.Logic.Encodable.Basic

/-! CONDITIONAL selected mixed cancellation. Original pair geometry,
disjoint scheduling and critical coverage are explicit raw inputs. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.MixedCancelTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFiniteDisjointCancelTargets NativeHighPairTargets NativeNegativeDualFlow
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Exactly the ORIGINAL high inputs of NativeHighPairTarget, bundled.
The reversed flow is the deterministic producer on these old D/F and strip.
No successful reversed RawCancelPair, modified function or new flow is stored. -/
structure RawHighPair (g : CappedCylinder (U:Set P)→ℝ) (a b : ℝ) where
  p : CappedCylinder (U:Set P)
  q : CappedCylinder (U:Set P)
  strip : MorseStrip fiveModel g a b
  D : GradientLikeStrip fiveModel g a b {p,q}
  F : RelativeGradientFlow D
  hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))
  hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))
  hp5 : (D.chart p hp).k=5
  hq4 : (D.chart q hq).k=4
  ε : ℝ
  hε : 0<ε
  good : (reversedFlow strip D F).nativeGoodPairAt ε p q hp hq
  chart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2
  gap : -g p+2*ε< -g q

/-- The tag records an original low pair OR original high geometric inputs. -/
abbrev RawMixedPair (g : CappedCylinder (U:Set P)→ℝ) (a b : ℝ) :=
  RawCancelPair (U:=U) g a b ⊕ RawHighPair (U:=U) g a b

def mixedLocalTarget : Prop :=
  ∀ (D₀ : OriginalMorseData U g f₀ f₁) (a b : ℝ) (_hab : a<b)
    (_data : RawMixedPair (U:=U) g a b),
    MorseStrip fiveModel g a b ∧ ∃ h, WindowResult g h a b

/-- Global output on the original W with literal OriginalMorseData, exact
native survivors and indices. Empty selected families return h=g. -/
structure MixedPreservation {I : Type} (a b : I→ℝ)
    (h : CappedCylinder (U:Set P)→ℝ) : Prop where
  batch : BatchConclusion (g:=g) a b h
  smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ h
  proper : IsProperMap h
  sublevels : ∀ c : ℝ, IsCompact {x | h x≤c}
  original : Nonempty (OriginalMorseData U h f₀ f₁)
  critical : ∀ x, IsCriticalPointAt nativeModel h x ↔
    IsCriticalPointAt nativeModel g x ∧ ∀ i, g x∉Ioo (a i) (b i)
  germ : ∀ x, IsCriticalPointAt nativeModel h x → h=ᶠ[𝓝 x] g
  index : ∀ x, IsCriticalPointAt nativeModel h x → morseIndex nativeModel h x=morseIndex nativeModel g x
  openEnds : ∃ O : Set (CappedCylinder (U:Set P)), IsOpen O ∧
    range (bottom (U:Set P))∪range (top (U:Set P))⊆O ∧ EqOn h g O
  empty_eq : IsEmpty I → h=g

def mixedPreservationTarget [Nonempty P] : Prop :=
  ∀ (I : Type) [Countable I] (D₀ : OriginalMorseData U g f₀ f₁) (a b : I→ℝ)
    (_hab : ∀ i, a i<b i) (_data : ∀ i, RawMixedPair (U:=U) g (a i) (b i))
    (_hd : Pairwise (fun i j=>Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (_hlf : LocallyFinite (fun i=>Icc (a i) (b i))),
    ∃ h, MixedPreservation (g:=g) (f₀:=f₀) (f₁:=f₁) a b h

/-- ORIGINAL critical coverage is a substantive assumption, not a producer. -/
def OriginalCriticalCoverage {I : Type} (a b : I→ℝ) : Prop :=
  ∀ x, IsCriticalPointAt nativeModel g x →
    (morseIndex nativeModel g x=2 ∨ morseIndex nativeModel g x=3) ∨
    ∃ i, g x∈Ioo (a i) (b i)

/-- CONDITIONAL normalization from an explicitly selected, scheduled,
covering mixed raw family; no arbitrary-g pair selection is claimed. -/
def mixedMorse23Target [Nonempty P] : Prop :=
  ∀ (I : Type) [Countable I] (D₀ : OriginalMorseData U g f₀ f₁) (a b : I→ℝ)
    (_hab : ∀ i, a i<b i) (_data : ∀ i, RawMixedPair (U:=U) g (a i) (b i))
    (_hd : Pairwise (fun i j=>Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (_hlf : LocallyFinite (fun i=>Icc (a i) (b i)))
    (_coverage : OriginalCriticalCoverage (g:=g) a b),
    ∃ h, MixedPreservation (g:=g) (f₀:=f₀) (f₁:=f₁) a b h ∧
      ∀ x, IsCriticalPointAt nativeModel h x →
        morseIndex nativeModel h x=2 ∨ morseIndex nativeModel h x=3

end Poincare4D.NativeRelativeCriticalSwap.MixedCancelTargets
