import GlobalChartCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalNormalFrame
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualQuotientSectionLifting

theorem rawGlobalChartConsumer :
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
          (∀ i, QuotientSectionContinuousInCharts d hd S (fun z=>b z i)) := globalChartContinuousBasisTarget_holds

end Poincare4D.ActualGlobalNormalFrame
