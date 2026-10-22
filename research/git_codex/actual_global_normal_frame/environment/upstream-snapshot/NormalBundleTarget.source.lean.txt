import ActualImmersionFrame
import CompactFrameAtlas
import NormalTransition
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
open Set Function Metric Bundle Topology
open scoped Manifold ContDiff Bundle
namespace Poincare4D.ActualNormalQuotientBundle
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

abbrev NativePullback (d : ℂ → X) (S : Set ℂ) :=
  TotalSpace (EuclideanSpace ℝ (Fin 4)) (Bundle.Pullback (fun z : S => d z) (TangentSpace JFour))

abbrev NormalFiber (d : ℂ → X) (S : Set ℂ) (z : S) := DiskNormalQuotient d z
abbrev NormalTotal (d : ℂ → X) (S : Set ℂ) := TotalSpace ℂ (NormalFiber d S)

/-- Quotient of the actual pullback tangent bundle; the base point is unchanged. -/
def nativeQuotient (d : ℂ → X) (S : Set ℂ) : NativePullback d S → NormalTotal d S :=
  fun p => ⟨p.proj,Submodule.Quotient.mk p.2⟩

/-- The topology is fixed BEFORE any atlas is constructed. -/
instance normalTotalTopology (d : ℂ → X) (S : Set ℂ) : TopologicalSpace (NormalTotal d S) :=
  TopologicalSpace.coinduced (nativeQuotient d S) inferInstance

/-- Both bundle structures use the canonical quotient topology and literal quotient fibres.
Local coordinates are normal projections of the ACTUAL ambient chart derivative. -/
structure ActualNormalBundle (d : ℂ → X) (S : Set ℂ) where
  fiberBundle : FiberBundle ℂ (NormalFiber d S)
  vectorBundle : letI := fiberBundle; VectorBundle ℝ ℂ (NormalFiber d S)
  quotient_continuous : Continuous (nativeQuotient d S)
  quotient_open : IsOpenMap (nativeQuotient d S)
  local_chart : ∀ x : S, ∃ C : ImmersionChart d x,
    ∃ e : Trivialization ℂ (π ℂ (NormalFiber d S)),
      e.baseSet = {z : S | (z : ℂ)-(x : ℂ) ∈ ball 0 C.radius} ∧
      e.IsLinear ℝ ∧
      (∀ (z : S) (hz : (z : ℂ)-(x : ℂ) ∈ ball 0 C.radius)
        (v : TangentSpace JFour (d z)),
        (e ⟨z,Submodule.Quotient.mk v⟩).2 = (mfderiv JFour ICoord C.chart (d z) v).2) ∧
      (∀ (z : S) (hz : (z : ℂ)-(x : ℂ) ∈ ball 0 C.radius) (a : ℂ),
        e ⟨z,Submodule.Quotient.mk
          (mfderiv ICoord JFour C.chart.symm (C.chart (d z)) (0,a))⟩ = (z,a))

/-- Frozen RAW target. No local atlas, overlap continuity, bundle or global frame is assumed. -/
def actualNormalBundleTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (_hS : IsCompact S)
    (_himm : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (_hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z)), Nonempty (ActualNormalBundle d S)
end Poincare4D.ActualNormalQuotientBundle
