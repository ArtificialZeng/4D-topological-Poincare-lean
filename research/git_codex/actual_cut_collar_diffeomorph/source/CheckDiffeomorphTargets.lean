import ActualHalfspaceCollarMaps

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Classical
open Poincare4D Poincare4D.ProperCobordism
open Poincare4D.OriginalCountableMorseDecomposition Poincare4D.NativeComparisonTransport
open Poincare4D.ActualCompactSlabCorners Poincare4D.ActualSmoothCutCollars
open Poincare4D.ActualCutCollarDiffeomorph Poincare4D.RegularLevelSmoothTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

#check (∀ (R : OriginalRealization U) (n m : ℕ)
  (hab : R.inputs.level n<R.inputs.level m) (ε : ℝ) (hε : 0<ε)
  (hεab : ε<R.inputs.level m-R.inputs.level n)
  (B : SmoothRegularFlow U R.function (R.inputs.level n) (R.inputs.level n+ε))
  (A : FiniteMarkedSlabCornerAtlas R n m),
  let _ := finiteSlabChartedSpace A
  let _ := lowerFaceChartedSpace R n m hab
  ContMDiff ((𝓡∂ 4).prod (𝓡∂ 1)) cornerModel5 ∞
    (lowerHalfspaceHomeomorph R n m hab hε hεab B) ∧
  ContMDiff cornerModel5 ((𝓡∂ 4).prod (𝓡∂ 1)) ∞
    (lowerHalfspaceHomeomorph R n m hab hε hεab B).symm)

#check (∀ (R : OriginalRealization U) (n m : ℕ)
  (hab : R.inputs.level n<R.inputs.level m) (ε : ℝ) (hε : 0<ε)
  (hεab : ε<R.inputs.level m-R.inputs.level n)
  (B : SmoothRegularFlow U R.function (R.inputs.level m-ε) (R.inputs.level m))
  (A : FiniteMarkedSlabCornerAtlas R n m),
  let _ := finiteSlabChartedSpace A
  let _ := upperFaceChartedSpace R n m hab
  ContMDiff ((𝓡∂ 4).prod (𝓡∂ 1)) cornerModel5 ∞
    (upperHalfspaceHomeomorph R n m hab hε hεab B) ∧
  ContMDiff cornerModel5 ((𝓡∂ 4).prod (𝓡∂ 1)) ∞
    (upperHalfspaceHomeomorph R n m hab hε hεab B).symm)
