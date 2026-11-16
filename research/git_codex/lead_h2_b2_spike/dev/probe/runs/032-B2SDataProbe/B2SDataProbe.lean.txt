import H2R5TargetR21
import OriginalNativeRelativeSwap

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- A smooth prescribed height on a neighbourhood of ALL marked faces.
The open set N is fixed throughout every subsequent operation. -/
structure BoundaryData (Z : RelTriad U) where
  base : W U → ℝ
  smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ base
  N : Set (W U)
  open_N : IsOpen N
  faces_in : Z.boundary ⊆ N
  lower : ∀ x ∈ Z.lower, base x = 0
  upper : ∀ x ∈ Z.upper, base x = 1
  side : ∀ x : Z.side, base x.val = ((Z.side_chart x).2 : ℝ)
  regular : ∀ x ∈ N ∩ Z.carrier, ¬ IsCriticalPointAt nativeModel base x
  range : ∀ x ∈ Z.carrier, base x ∈ Icc 0 1
  Vref : (x : W U) → TangentSpace fiveModel x
  Vref_smooth : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5 → ℝ)) ∞
    (fun x => (⟨x,Vref x⟩ : TangentBundle fiveModel (W U)))
  Vref_negative : ∀ x ∈ N ∩ Z.carrier,
    (NormedSpace.fromTangentSpace (base x)) ((mfderiv fiveModel 𝓘(ℝ,ℝ) base x) (Vref x)) < 0
  /-- Interior-side tangency is given by actual smooth curves, not a set label. -/
  side_tangent : ∀ x ∈ Z.side \ (Z.lower ∪ Z.upper),
    ∃ c : ℝ → W U, ContMDiff 𝓘(ℝ,ℝ) fiveModel ∞ c ∧ c 0 = x ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t, |t| < ε → c t ∈ Z.side) ∧
      mfderiv 𝓘(ℝ,ℝ) fiveModel c 0 1 = Vref x

/-- Supports are compact in the SAME cylinder, strictly inside the SAME chunk. -/
def InteriorSupport (Z : RelTriad U) (D : BoundaryData Z) (K : Set (W U)) : Prop :=
  IsCompact K ∧ K ⊆ interior Z.carrier \ D.N

structure MorseState {Z : RelTriad U} (D : BoundaryData Z) where
  f : W U → ℝ
  smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f
  fixed : EqOn f D.base D.N
  range : ∀ x ∈ Z.carrier, f x ∈ Icc 0 1
  critical : {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel f x}.Finite
  nondegenerate : ∀ x ∈ Z.carrier, IsCriticalPointAt nativeModel f x →
    IsNondegenerateCriticalPointAt nativeModel f x
  critical_interior : ∀ x ∈ Z.carrier, IsCriticalPointAt nativeModel f x →
    x ∈ interior Z.carrier \ D.N
  support : ∃ K, InteriorSupport Z D K ∧ EqOn f D.base Kᶜ
  V : (x : W U) → TangentSpace fiveModel x
  V_smooth : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5 → ℝ)) ∞
    (fun x => (⟨x,V x⟩ : TangentBundle fiveModel (W U)))
  V_fixed : ∀ x ∈ D.N, V x = D.Vref x
  negative : ∀ x ∈ Z.carrier, ¬ IsCriticalPointAt nativeModel f x →
    (NormedSpace.fromTangentSpace (f x)) ((mfderiv fiveModel 𝓘(ℝ,ℝ) f x) (V x)) < 0
  chart : ∀ x, x ∈ Z.carrier → IsCriticalPointAt nativeModel f x → MorseNormalChart fiveModel f x
  model : ∀ x hx hc y, ‖y‖ < (chart x hx hc).r₀ →
    mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) (chart x hx hc).χ.symm ((chart x hx hc).χ y)
      (V ((chart x hx hc).χ y)) =
      ModelField.modelField (chart x hx hc).k (chart x hx hc).r₀ y
  joint_support : ∃ K, InteriorSupport Z D K ∧ EqOn f D.base Kᶜ ∧
    ∀ x, x ∉ K → V x = D.Vref x

abbrev Crit {Z : RelTriad U} {D : BoundaryData Z} (S : MorseState D) : Set (W U) :=
  {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel S.f x}
abbrev Index {Z : RelTriad U} {D : BoundaryData Z} (S : MorseState D) (x : W U) :=
  morseIndex nativeModel S.f x

def Allowed {Z : RelTriad U} {D : BoundaryData Z} (S : MorseState D)
    (A : Set ℕ) : Prop := ∀ x ∈ Crit S, Index S x ∈ A

def Ordered {Z : RelTriad U} {D : BoundaryData Z} (S : MorseState D) : Prop :=
  ∀ p ∈ Crit S, ∀ q ∈ Crit S, Index S p < Index S q → S.f p < S.f q

/-- A transition retains one prescribed neighbourhood, not just side membership. -/
def Changes {Z : RelTriad U} {D : BoundaryData Z} (S T : MorseState D) : Prop :=
  ∃ K, InteriorSupport Z D K ∧ EqOn T.f S.f Kᶜ ∧
    ∀ x, x ∉ K → T.V x = S.V x

structure Pi1Data (Z : RelTriad U) : Prop where
  lower : Pi1Iso Z.lower Z.carrier Z.lower_in
  upper : Pi1Iso Z.upper Z.carrier Z.upper_in
  lower_meets : ∀ x : Z.carrier, ∃ y : Z.lower, Nonempty (Path x ⟨y.val,Z.lower_in y.property⟩)
  upper_meets : ∀ x : Z.carrier, ∃ y : Z.upper, Nonempty (Path x ⟨y.val,Z.upper_in y.property⟩)

/-- Native strip data is explicitly supplied, never inferred from pi1. -/
structure NativePair {Z : RelTriad U} {D : BoundaryData Z} (S : MorseState D) where
  p : W U
  q : W U
  distinct : p ≠ q
  pcrit : p ∈ Crit S
  qcrit : q ∈ Crit S
  adjacent : Index S q = Index S p + 1
  a : ℝ
  b : ℝ
  window : 0 < a ∧ a < S.f p ∧ S.f p < S.f q ∧ S.f q < b ∧ b < 1
  strip : GradientLikeStrip fiveModel S.f a b {p,q}
  flow : RelativeGradientFlow strip
  /-- Full saturated trajectory tube must avoid the fixed collar. -/
  tube : Set (W U)
  tube_compact : IsCompact tube
  tube_in : tube ⊆ interior Z.carrier \ D.N

/-- B2's actual Morse output. B3 still has to turn this into OneTriad51. -/
def RelativeMorse23 {Z : RelTriad U} (D : BoundaryData Z) : Prop :=
  ∃ S : MorseState D, Allowed S {2,3} ∧ Ordered S

/-- This is the literal frozen ChunkMorse consumer, with its actual presentation. -/
def Consumer {Z : RelTriad U} (Q : Relative23 Z) : Prop :=
  ∃ C : H2R5.PresentationExportR21 Q, H2R5.ChunkMorse C.canonical

/-- Explicit B3 gap: no proof of this bridge is supplied by B2. -/
def PresentationBridge {Z : RelTriad U} (D : BoundaryData Z) (Q : Relative23 Z) : Prop :=
  RelativeMorse23 D → Consumer Q
end Poincare4D.B2S
