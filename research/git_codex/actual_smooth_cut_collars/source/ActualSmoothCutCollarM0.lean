import ActualCutFaceSmoothStructure
import NativeCompleteFamilySmooth

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmoothCutCollars
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualCompactSlabCorners ActualSlabCutCollars ActualRegularMiddleLevelBoundary

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Smoothness on the literal original lower cut face means smoothness in
its pinned canonical actual regular-level charts, via the displayed literal
face/full-level identification. The extension is smooth for every real time,
so its restriction includes both t=0 and the half-open inward parameter. -/
structure SmoothLowerCutCollar (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) (ε : ℝ) (hε : 0<ε) where
  topological : LowerCutCollar R n m ε hε
  extension : lowerFace R n m × ℝ → CappedCylinder (U:Set P)
  extension_eq : ∀q : lowerFace R n m × Ico (0:ℝ) ε,
    extension (q.1,q.2.val)=(topological.homeo q).val.val
  smooth : let _ := endpointLevelChartedSpace R n
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) nativeModel ∞
      (fun q : FullLevel U R.function (R.inputs.level n) × ℝ =>
        extension ((lowerFaceFullLevel R n m hab).symm q.1,q.2))

/-- The upper analogue uses the same canonical regular-level structure on
the entire original upper cut face, including its physical boundary. -/
structure SmoothUpperCutCollar (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) (ε : ℝ) (hε : 0<ε) where
  topological : UpperCutCollar R n m ε hε
  extension : upperFace R n m × ℝ → CappedCylinder (U:Set P)
  extension_eq : ∀q : upperFace R n m × Ico (0:ℝ) ε,
    extension (q.1,q.2.val)=(topological.homeo q).val.val
  smooth : let _ := endpointLevelChartedSpace R m
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) nativeModel ∞
      (fun q : FullLevel U R.function (R.inputs.level m) × ℝ =>
        extension ((upperFaceFullLevel R n m hab).symm q.1,q.2))

end Poincare4D.ActualSmoothCutCollars
