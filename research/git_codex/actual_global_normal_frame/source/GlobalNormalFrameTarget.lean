import NormalBundleConsumers
import CompactContractibleLinear
import QuotientSectionLiftingTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalNormalFrame
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualQuotientSectionLifting

def globalQuotientBasisTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (d z)),
    ∃ B : ActualNormalBundle d S,
      ∃ e : Trivialization ℂ (π ℂ (NormalFiber d S)),
        e.baseSet=univ ∧ e.IsLinear ℝ ∧
        ∃ b : ∀ z : S, Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
          (∀ z i, e ⟨z,b z i⟩=(z,Complex.basisOneI i)) ∧
          (∀ i, Continuous (fun z : S=> (⟨z,b z i⟩ : NormalTotal d S)))

def globalChartContinuousBasisTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (d z)),
    ∃ B : ActualNormalBundle d S,
      ∃ e : Trivialization ℂ (π ℂ (NormalFiber d S)),
        e.baseSet=univ ∧ e.IsLinear ℝ ∧
        ∃ b : ∀ z : S, Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
          (∀ z i, e ⟨z,b z i⟩=(z,Complex.basisOneI i)) ∧
          (∀ i, Continuous (fun z : S=> (⟨z,b z i⟩ : NormalTotal d S))) ∧
          (∀ i, QuotientSectionContinuousInCharts d hd S (fun z=>b z i))

def globalNativeNormalFrameTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (d z)),
    ∃ B : ActualNormalBundle d S,
      ∃ e : Trivialization ℂ (π ℂ (NormalFiber d S)),
        e.baseSet=univ ∧ e.IsLinear ℝ ∧
        ∃ b : ∀ z : S, Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
          (∀ z i, e ⟨z,b z i⟩=(z,Complex.basisOneI i)) ∧
          (∀ i, Continuous (fun z : S=> (⟨z,b z i⟩ : NormalTotal d S))) ∧
          (∀ i, QuotientSectionContinuousInCharts d hd S (fun z=>b z i)) ∧
          ∃ v : Fin 2→∀ z : S, TangentSpace JFour (d z),
            (∀ i, Continuous (fun z : S=> (⟨z,v i z⟩ : ActualQuotientSectionLifting.NativePullback d S))) ∧
            (∀ (z : S) (i : Fin 2), (Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z)=b z i)

end Poincare4D.ActualGlobalNormalFrame
