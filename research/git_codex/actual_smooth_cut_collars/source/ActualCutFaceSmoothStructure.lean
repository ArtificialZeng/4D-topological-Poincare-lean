import ActualUpperCutCollar
import ActualFullLevelSmoothStructure

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmoothCutCollars
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualCompactSlabCorners ActualSlabCutCollars ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Literal full lower face, with no physical-boundary points removed. -/
def lowerFaceFullLevel (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n < R.inputs.level m) :
    lowerFace R n m ≃ₜ FullLevel U R.function (R.inputs.level n) where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,by change R.function x.val∈Icc (R.inputs.level n) (R.inputs.level m)
                         rw [x.property]; exact ⟨le_rfl,hab.le⟩⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Literal full upper face, with no physical-boundary points removed. -/
def upperFaceFullLevel (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n < R.inputs.level m) :
    upperFace R n m ≃ₜ FullLevel U R.function (R.inputs.level m) where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,by change R.function x.val∈Icc (R.inputs.level n) (R.inputs.level m)
                         rw [x.property]; exact ⟨hab.le,le_rfl⟩⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Endpoint regularity of the original native function. -/
theorem endpointNativeRegular (R : OriginalRealization U) (k : ℕ)
    (w : FullLevel U R.function (R.inputs.level k))
    (_ : nativeModel.IsInteriorPoint w.val) :
    ¬IsCriticalPointAt nativeModel R.function w.val :=
  R.inputs.regular k w.val (by rw [w.property]; exact ⟨le_rfl,(R.inputs.lower k).le⟩)

theorem endpointBottomRegular (R : OriginalRealization U) (k : ℕ)
    (p : P) (hp : R.function (bottom (U:Set P) p)=R.inputs.level k) :
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : P => R.function (bottom (U:Set P) x)) p := by
  have he : (fun x : P => R.function (bottom (U:Set P) x))=R.bottom_function :=
    funext R.bottom_baseline
  rw [R.bottom_baseline p] at hp
  rw [he]
  exact R.inputs.bottom_regular k p (by rw [hp]; exact ⟨le_rfl,(R.inputs.lower k).le⟩)

theorem endpointTopRegular (R : OriginalRealization U) (k : ℕ)
    (p : U) (hp : R.function (top (U:Set P) p)=R.inputs.level k) :
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : U => R.function (top (U:Set P) x)) p := by
  have he : (fun x : U => R.function (top (U:Set P) x))=R.top_function :=
    funext R.top_baseline
  rw [R.top_baseline p] at hp
  rw [he]
  exact R.inputs.top_regular k p (by rw [hp]; exact ⟨le_rfl,(R.inputs.lower k).le⟩)

/-- The exact previously proved canonical actual regular-level atlas. -/
@[reducible] def endpointLevelChartedSpace (R : OriginalRealization U) (k : ℕ) :
    ChartedSpace (EuclideanHalfSpace 4) (FullLevel U R.function (R.inputs.level k)) :=
  actualFullLevelSmoothChartedSpace U R.function R.data.smooth (R.inputs.level k)
    (endpointNativeRegular R k) (endpointBottomRegular R k) (endpointTopRegular R k)

theorem endpointLevel_isManifold (R : OriginalRealization U) (k : ℕ) :
    let _ := endpointLevelChartedSpace R k
    IsManifold (𝓡∂ 4) ∞ (FullLevel U R.function (R.inputs.level k)) :=
  actualFullLevel_isManifold U R.function R.data.smooth (R.inputs.level k)
    (endpointNativeRegular R k) (endpointBottomRegular R k) (endpointTopRegular R k)

/-- Compatibility with the original W is proved by the actual regular-level
inclusion theorem; it is not inferred from a topological collar. -/
theorem endpointLevel_inclusion_smooth (R : OriginalRealization U) (k : ℕ) :
    let _ := endpointLevelChartedSpace R k
    ContMDiff (𝓡∂ 4) nativeModel ∞
      (Subtype.val : FullLevel U R.function (R.inputs.level k) → CappedCylinder (U:Set P)) :=
  actualFullLevel_native_inclusion_smooth U R.function R.data.smooth (R.inputs.level k)
    (endpointNativeRegular R k) (endpointBottomRegular R k) (endpointTopRegular R k)

end Poincare4D.ActualSmoothCutCollars
