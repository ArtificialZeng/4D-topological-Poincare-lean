import B2SLocalStatements

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U} (D : BoundaryData Z)

def B2S1 : Prop := Nonempty (MorseState D)

def B2S2 : Prop := ∀ S : MorseState D, ∃ T : MorseState D,
  Changes S T ∧ Ordered T ∧ Crit T = Crit S ∧
  (∀ x ∈ Crit T, Index T x = Index S x)

/-- One complete transverse connecting orbit for the ACTUAL native strip.
The stable and unstable pieces are in the same regular level of S.f. -/
structure OneCrossing {D : BoundaryData Z} {S : MorseState D} (C : NativePair S) where
  gamma : ℝ → W U
  orbit : ∀ t a, gamma (t+a) = C.flow.flow t (gamma a)
  lower_limit : Tendsto gamma atTop (nhds C.p)
  upper_limit : Tendsto gamma atBot (nhds C.q)
  in_tube : range gamma ⊆ C.tube
  unique : ∀ x : W U,
    Tendsto (fun t => C.flow.flow t x) atTop (nhds C.p) →
    Tendsto (fun t => C.flow.flow t x) atBot (nhds C.q) →
    ∃ a : ℝ, x = gamma a
  critical_exact : ∀ x, S.f x ∈ Ioo C.a C.b →
    (IsCriticalPointAt nativeModel S.f x ↔ x = C.p ∨ x = C.q)
  u : (Fin (Index S C.q - 1) → ℝ) → W U
  v : (Fin (5 - Index S C.p - 1) → ℝ) → W U
  u_smooth : ContMDiff 𝓘(ℝ,Fin (Index S C.q - 1) → ℝ) nativeModel ∞ u
  v_smooth : ContMDiff 𝓘(ℝ,Fin (5 - Index S C.p - 1) → ℝ) nativeModel ∞ v
  u_zero : u 0 = gamma 0
  v_zero : v 0 = gamma 0
  u_level : ∀ z ∈ Metric.ball 0 1, S.f (u z) = S.f (gamma 0)
  v_level : ∀ z ∈ Metric.ball 0 1, S.f (v z) = S.f (gamma 0)
  u_limit : ∀ z ∈ Metric.ball 0 1,
    Tendsto (fun t => C.flow.flow t (u z)) atBot (nhds C.q)
  v_limit : ∀ z ∈ Metric.ball 0 1,
    Tendsto (fun t => C.flow.flow t (v z)) atTop (nhds C.p)
  u_immersion : Injective (mfderiv 𝓘(ℝ,Fin (Index S C.q - 1) → ℝ) nativeModel u 0)
  v_immersion : Injective (mfderiv 𝓘(ℝ,Fin (5 - Index S C.p - 1) → ℝ) nativeModel v 0)
  transverse : LinearMap.range
      (mfderiv 𝓘(ℝ,Fin (Index S C.q - 1) → ℝ) nativeModel u 0).toLinearMap ⊔
      LinearMap.range (mfderiv 𝓘(ℝ,Fin (5 - Index S C.p - 1) → ℝ) nativeModel v 0).toLinearMap =
      LinearMap.ker (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f (gamma 0)).toLinearMap

/-- Side-relative first cancellation: geometric input, actual changed smooth height. -/
def B2S7 : Prop := ∀ (S : MorseState D) (C : NativePair S), OneCrossing C →
  ∃ T : MorseState D, Changes S T ∧ Crit T = Crit S \ {C.p,C.q} ∧
    (∀ x ∈ Crit T, Index T x = Index S x)

def countIndex {D : BoundaryData Z} (S : MorseState D) (k : ℕ) : ℕ :=
  (Crit S ∩ {x | Index S x = k}).ncard

/-- Connectivity is on the SAME chunk; B1-to-component/path transport is explicit. -/
def B2S3 : Prop := B2S7 D → Pi1Data Z → ∀ S : MorseState D, Ordered S →
  ∃ T : MorseState D, Changes S T ∧ Allowed T {k | 1 ≤ k} ∧
    (∀ k, 2 ≤ k → countIndex T k = countIndex S k)

/-- Actual low-index trading producer, including its exact count output.
Birth, isotopy and cancellation are dependencies, not unnamed certificates. -/
def B2S6 : Prop := B2S4 → B2S5 → B2S7 D → Pi1Data Z →
  ∀ S : MorseState D, Ordered S → Allowed S {k | 1 ≤ k} →
  ∃ T : MorseState D, Changes S T ∧ Allowed T {k | 2 ≤ k} ∧
    countIndex T 3 = countIndex S 3 + countIndex S 1 ∧
    (∀ k, k ≠ 0 → k ≠ 1 → k ≠ 3 → countIndex T k = countIndex S k)

/-- First dual producer: reverse faces and prescribed collar height in SAME W. -/
def B2S8Reverse : Prop := ∃ (Z' : RelTriad U) (D' : BoundaryData Z'),
  Z'.carrier = Z.carrier ∧ Z'.lower = Z.upper ∧ Z'.upper = Z.lower ∧
  Z'.side = Z.side ∧ D'.N = D.N ∧ D'.base = fun x => 1 - D.base x

/-- Second dual producer: use the low pipeline upside down, retaining no indices
0 or 1. Ordering is subsequently provided by B2S2. -/
def B2S8Eliminate : Prop := B2S2 D → B2S3 D → B2S4 → B2S5 → B2S6 D → B2S7 D →
  Pi1Data Z → ∀ S : MorseState D, Allowed S {k | 2 ≤ k} →
  ∃ T : MorseState D, Changes S T ∧ Allowed T {2,3}

def B2S8 : Prop := B2S8Reverse D ∧ B2S8Eliminate D
end Poincare4D.B2S
