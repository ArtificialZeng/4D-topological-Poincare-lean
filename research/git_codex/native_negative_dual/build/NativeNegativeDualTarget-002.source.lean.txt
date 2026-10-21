import NativeRelativeGradientFlow
import Mathlib.Data.Fin.Rev

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Literal coordinate reversal, interchanging negative and positive blocks. -/
def reverseCoords (y : Fin 5→ℝ) (i : Fin 5) : ℝ := y i.rev

/-- Full chart checkpoint on the original W, with no reversed chart or
criticality certificate among the raw inputs. -/
def nativeNegativeDualChartTarget [T2Space P] : Prop :=
  ∀ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hab : a<b)
    (hM : MorseStrip fiveModel g a b)
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D),
    ∀ p hp, ∃ d : MorseNormalChart fiveModel (fun x=>-g x) p,
      d.k=5-(D.chart p hp).k ∧ d.R=(D.chart p hp).R ∧
      d.R'=(D.chart p hp).R' ∧ d.r₀=(D.chart p hp).r₀ ∧
      (∀ y,d.χ y=(D.chart p hp).χ (reverseCoords y)) ∧
      (∀ x,d.χ.symm x=reverseCoords ((D.chart p hp).χ.symm x)) ∧
      (∀ r : ℝ,d.χ '' Metric.ball 0 r=(D.chart p hp).χ '' Metric.ball 0 r) ∧
      (∀ r : ℝ,d.χ '' {y | morseNorm 5 y≤r}=(D.chart p hp).χ '' {y | morseNorm 5 y≤r})

/-- Actual negative height, negative field and reversed time on the SAME W.
All original radii, coordinate carriers and both physical ends are retained.
The full RelativeGradientFlow record supplies all ten native/five laws. -/
def nativeNegativeDualTarget [T2Space P] : Prop :=
  ∀ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hab : a<b)
    (hM : MorseStrip fiveModel g a b)
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D),
    ∃ (Drev : GradientLikeStrip fiveModel (fun x=>-g x) (-b) (-a) crit)
      (Frev : RelativeGradientFlow Drev),
      MorseStrip fiveModel (fun x=>-g x) (-b) (-a) ∧
      (∀ x,Drev.V x= -D.V x) ∧
      (∀ x,toNativeField Drev.V x= -toNativeField D.V x) ∧
      (∀ t x,Frev.flow t x=F.flow (-t) x) ∧
      (∀ p hp,(Drev.chart p hp).k=5-(D.chart p hp).k ∧
        (Drev.chart p hp).R=(D.chart p hp).R ∧
        (Drev.chart p hp).R'=(D.chart p hp).R' ∧
        (Drev.chart p hp).r₀=(D.chart p hp).r₀ ∧ Drev.rm p hp=D.rm p hp ∧
        (∀ y,(Drev.chart p hp).χ y=(D.chart p hp).χ (reverseCoords y)) ∧
        (∀ x,(Drev.chart p hp).χ.symm x=reverseCoords ((D.chart p hp).χ.symm x)) ∧
        (∀ r : ℝ,(Drev.chart p hp).χ '' Metric.ball 0 r=(D.chart p hp).χ '' Metric.ball 0 r) ∧
        (∀ r : ℝ,(Drev.chart p hp).χ '' {y | morseNorm 5 y≤r}=(D.chart p hp).χ '' {y | morseNorm 5 y≤r})) ∧
      ∀ x t,(Frev.flow t x∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
        (Frev.flow t x∈range (top (U:Set P)) ↔ x∈range (top (U:Set P)))

#print nativeNegativeDualChartTarget
#print nativeNegativeDualTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualTargets
