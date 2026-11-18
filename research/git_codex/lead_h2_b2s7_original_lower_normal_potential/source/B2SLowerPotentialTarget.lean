import B2SCrossingEscapeConsumer
import NativeModelFlowConfinement

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

open scoped RealInnerProductSpace

omit [T2Space P] in
theorem lower_mem (C : NativePair S) : C.p ∈ ({C.p,C.q} : Finset (W U)) := by simp

abbrev lowerChart (C : NativePair S) := C.strip.chart C.p (lower_mem C)

def lowerCoordinates (X : OneCrossing C) (t : ℝ) : Fin 5 → ℝ :=
  (lowerChart C).χ.symm (X.gamma t)

def lowerDirection (X : OneCrossing C) (T : ℝ) :
    EuclideanSpace ℝ (Fin (5 - (lowerChart C).k)) :=
  ‖posPart (lowerChart C).hk (lowerCoordinates X T)‖⁻¹ •
    posPart (lowerChart C).hk (lowerCoordinates X T)

def lowerClock (X : OneCrossing C) (T t : ℝ) : ℝ :=
  ∫ s in T..t, ModelField.theta (lowerChart C).r₀ (lowerCoordinates X s)

def lowerRadius (X : OneCrossing C) (T t : ℝ) : ℝ :=
  Real.exp (-lowerClock X T t) * ‖posPart (lowerChart C).hk (lowerCoordinates X T)‖

def lowerArc (X : OneCrossing C) (T : ℝ) (y : Fin 5 → ℝ) : ℝ :=
  ⟪posPart (lowerChart C).hk y, lowerDirection X T⟫

def lowerPerp (X : OneCrossing C) (T : ℝ) (y : Fin 5 → ℝ) :
    EuclideanSpace ℝ (Fin (5 - (lowerChart C).k)) :=
  posPart (lowerChart C).hk y - lowerArc X T y • lowerDirection X T

def lowerQuad (X : OneCrossing C) (T η : ℝ) (y : Fin 5 → ℝ) : ℝ :=
  ‖negPart (lowerChart C).hk y‖ ^ 2 - η * ‖lowerPerp X T y‖ ^ 2

def lowerQuadRate (X : OneCrossing C) (T η : ℝ) (y : Fin 5 → ℝ) : ℝ :=
  ModelField.theta (lowerChart C).r₀ y *
    (2 * ‖negPart (lowerChart C).hk y‖ ^ 2 + 2 * η * ‖lowerPerp X T y‖ ^ 2)

/-- The actual forward tail, parameterized by the integral of the true
positive rate in the coordinates of the original lower Morse chart. -/
structure OriginalLowerTail (X : OneCrossing C) where
  T : ℝ
  positive_time : 0 < T
  anchor_nonzero : posPart (lowerChart C).hk (lowerCoordinates X T) ≠ 0
  direction_unit : ‖lowerDirection X T‖ = 1
  core : ∀ t ≥ T, X.gamma t ∈ (lowerChart C).χ '' {y | morseNorm 5 y < (lowerChart C).r₀ / 2}
  ode : ∀ t ≥ T, HasDerivAt (lowerCoordinates X)
    (ModelField.modelField (lowerChart C).k (lowerChart C).r₀ (lowerCoordinates X t)) t
  negative_zero : ∀ t ≥ T, negPart (lowerChart C).hk (lowerCoordinates X t) = 0
  ray : ∀ t ≥ T, 0 < lowerRadius X T t ∧
    lowerCoordinates X t = recombine (lowerChart C).hk 0 (lowerRadius X T t • lowerDirection X T) ∧
    X.gamma t = (lowerChart C).χ
      (recombine (lowerChart C).hk 0 (lowerRadius X T t • lowerDirection X T))

/-- The terminal potential uses the direction of the actual lower tail. -/
def OriginalLowerPotential (X : OneCrossing C) : Prop :=
  ∃ tail : OriginalLowerTail X, ∀ η : ℝ, ∀ y : Fin 5 → ℝ,
    fderiv ℝ (lowerQuad X tail.T η) y
      (ModelField.modelField (lowerChart C).k (lowerChart C).r₀ y) = lowerQuadRate X tail.T η y ∧
    (morseNorm 5 y < C.strip.rm C.p (lower_mem C) →
      dfV fiveModel (lowerQuad X tail.T η ∘ (lowerChart C).χ.symm) C.strip.V
        ((lowerChart C).χ y) = lowerQuadRate X tail.T η y ∧
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (lowerQuad X tail.T η y)
        (mfderiv nativeModel 𝓘(ℝ,ℝ) (lowerQuad X tail.T η ∘ (lowerChart C).χ.symm)
          ((lowerChart C).χ y) (toNativeField C.strip.V ((lowerChart C).χ y))) =
          lowerQuadRate X tail.T η y) ∧
    (0 < η → (negPart (lowerChart C).hk y ≠ 0 ∨ lowerPerp X tail.T y ≠ 0) →
      0 < lowerQuadRate X tail.T η y)

end Poincare4D.B2S
