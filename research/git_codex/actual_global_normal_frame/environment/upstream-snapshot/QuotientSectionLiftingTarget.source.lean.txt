import CompactFrameAtlas
import NormalQuotientCoordinates
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.VectorBundle.Constructions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualQuotientSectionLifting
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualNormalQuotientCoordinates

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- A genuine relatively open original-source patch, including when S has boundary. -/
def chartPatch {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x) (S : Set ℂ) : Set S :=
  {z | (z : ℂ)-x ∈ ball 0 C.radius}

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem chartPoint_mem {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x)
    {z : ℂ} (hz : z-x ∈ ball 0 C.radius) : d z ∈ C.chart.source := by
  simpa only [add_sub_cancel] using C.source_mem (z-x) hz

/-- The actual inverse-chart derivative, not a supplied local right inverse. -/
def chartSplitting {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x)
    (z : ℂ) (hz : z-x ∈ ball 0 C.radius) :
    (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (d z) :=
  ((chartMDifferentiable C.chart).mfderiv (chartPoint_mem C hz)).symm

theorem chartSplitting_tangent {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x)
    (z : ℂ) (hz : z-x ∈ ball 0 C.radius) (a : ℂ) :
    chartSplitting C z hz (a,0) = mfderiv IPlane JFour d z a := by
  let D := (chartMDifferentiable C.chart).mfderiv (chartPoint_mem C hz)
  apply D.injective
  change D (D.symm (a,0)) = D (mfderiv IPlane JFour d z a)
  rw [D.apply_symm_apply]
  have heq :
      (show EuclideanSpace ℝ (Fin 4) →L[ℝ] (ℂ × ℂ) from
        mfderiv JFour ICoord C.chart (d z)).comp
        (mfderiv IPlane JFour d z) = ContinuousLinearMap.inl ℝ ℂ ℂ := by
    have hraw := disk_chart_derivative hd C ⟨z-x,hz⟩
    have hpoint : x+(z-x)=z := by abel
    have heqpoint := congrArg (fun y : ℂ =>
      (show EuclideanSpace ℝ (Fin 4) →L[ℝ] (ℂ × ℂ) from
        mfderiv JFour ICoord C.chart (d y)).comp
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d y)) hpoint
    exact heqpoint.symm.trans hraw
  exact (congrArg (fun L : ℂ →L[ℝ] (ℂ × ℂ) => L a) heq).symm

/-- Literal quotient coordinates from the canonical quotient CLE supplier. -/
def chartQuotientCoordinates {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x)
    (z : ℂ) (hz : z-x ∈ ball 0 C.radius) : DiskNormalQuotient d z ≃L[ℝ] ℂ :=
  by
    let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour d z
    let E : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := chartSplitting C z hz
    have hE : ∀ a, E (a,0)=A a := chartSplitting_tangent hd C z hz
    let Q := canonicalNormalQuotientEquiv A E hE
    exact Q

/-- Genuine quotient-section continuity in actual local normal coordinates.
No local chart, atlas, tangent lift or splitting is supplied as raw data.
Universal chart continuity permits the raw rank-only producer to choose its own atlas. -/
def QuotientSectionContinuousInCharts (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (σ : ∀ z : S, DiskNormalQuotient d z) : Prop :=
  ∀ (x : ℂ) (C : ImmersionChart d x),
    Continuous (fun z : chartPatch C S =>
      chartQuotientCoordinates hd C z.val z.property (σ z.val))

abbrev NativePullback (d : ℂ → X) (S : Set ℂ) :=
  TotalSpace (EuclideanSpace ℝ (Fin 4))
    (Bundle.Pullback (fun z : S => d z) (TangentSpace JFour))

/-- Frozen original rank-only section-lifting target. Compactness supplies the
finite actual atlas internally. The output is continuous in the actual pullback
of the native total tangent bundle, and lifts σ in each literal quotient. -/
def rawTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (_hS : IsCompact S)
    (_himm : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (_hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z))
    (σ : ∀ z : S, DiskNormalQuotient d z)
    (_hσ : QuotientSectionContinuousInCharts d hd S σ),
    ∃ v : ∀ z : S, TangentSpace JFour (d z),
      Continuous (fun z : S => (⟨z,v z⟩ : NativePullback d S)) ∧
      (∀ z : S, (Submodule.Quotient.mk (v z) : DiskNormalQuotient d z) = σ z)

end Poincare4D.ActualQuotientSectionLifting
