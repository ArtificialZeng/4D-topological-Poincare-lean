import ActualSmoothCutCollars
import ActualCutFaceChartTransport

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmoothCutCollars
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualCompactSlabCorners ActualSlabCutCollars ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- The literal full original lower cut face is a smooth manifold with
boundary in the explicit transported canonical regular-level structure. -/
theorem lowerFace_isManifold (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) :
    let _ := lowerFaceChartedSpace R n m hab
    IsManifold (𝓡∂ 4) ∞ (lowerFace R n m) := by
  let _ := endpointLevelChartedSpace R n
  let _ := endpointLevel_isManifold R n
  exact cutTransport_isManifold (lowerFaceFullLevel R n m hab) (𝓡∂ 4)

theorem upperFace_isManifold (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) :
    let _ := upperFaceChartedSpace R n m hab
    IsManifold (𝓡∂ 4) ∞ (upperFace R n m) := by
  let _ := endpointLevelChartedSpace R m
  let _ := endpointLevel_isManifold R m
  exact cutTransport_isManifold (upperFaceFullLevel R n m hab) (𝓡∂ 4)

/-- Actual compatibility of the literal original lower face inclusion into
W. This is proved from the original regular-level inclusion theorem. -/
theorem lowerFace_inclusion_smooth (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) :
    let _ := lowerFaceChartedSpace R n m hab
    ContMDiff (𝓡∂ 4) nativeModel ∞
      (fun x : lowerFace R n m => x.val.val) := by
  let _ := endpointLevelChartedSpace R n
  let _ := lowerFaceChartedSpace R n m hab
  exact (endpointLevel_inclusion_smooth R n).comp
    (cutTransport_to_smooth (lowerFaceFullLevel R n m hab) (𝓡∂ 4))

theorem upperFace_inclusion_smooth (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) :
    let _ := upperFaceChartedSpace R n m hab
    ContMDiff (𝓡∂ 4) nativeModel ∞
      (fun x : upperFace R n m => x.val.val) := by
  let _ := endpointLevelChartedSpace R m
  let _ := upperFaceChartedSpace R n m hab
  exact (endpointLevel_inclusion_smooth R m).comp
    (cutTransport_to_smooth (upperFaceFullLevel R n m hab) (𝓡∂ 4))

/-- The lower face's boundary is exactly its two original physical edges. -/
theorem lowerFace_boundary_iff (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) (x : lowerFace R n m) :
    let _ := lowerFaceChartedSpace R n m hab
    (𝓡∂ 4).IsBoundaryPoint x ↔
      x.val∈bottomFace R n m ∪ topFace R n m := by
  let _ := endpointLevelChartedSpace R n
  let _ := lowerFaceChartedSpace R n m hab
  exact actualFullLevel_boundary_iff U R.function R.data.smooth (R.inputs.level n)
    (endpointNativeRegular R n) (endpointBottomRegular R n) (endpointTopRegular R n)
    (lowerFaceFullLevel R n m hab x)

theorem upperFace_boundary_iff (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) (x : upperFace R n m) :
    let _ := upperFaceChartedSpace R n m hab
    (𝓡∂ 4).IsBoundaryPoint x ↔
      x.val∈bottomFace R n m ∪ topFace R n m := by
  let _ := endpointLevelChartedSpace R m
  let _ := upperFaceChartedSpace R n m hab
  exact actualFullLevel_boundary_iff U R.function R.data.smooth (R.inputs.level m)
    (endpointNativeRegular R m) (endpointBottomRegular R m) (endpointTopRegular R m)
    (upperFaceFullLevel R n m hab x)

variable {R : OriginalRealization U} {n m : ℕ}
  {hab : R.inputs.level n<R.inputs.level m} {ε : ℝ} {hε : 0<ε}

/-- The actual ambient extension is C∞ directly on the literal full lower
face times real time, in its explicitly proved canonical charts. -/
theorem SmoothLowerCutCollar.extension_smooth (C : SmoothLowerCutCollar R n m hab ε hε) :
    let _ := lowerFaceChartedSpace R n m hab
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) nativeModel ∞ C.extension := by
  let _ := endpointLevelChartedSpace R n
  let _ := lowerFaceChartedSpace R n m hab
  have hp : ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ∞
      (fun q : lowerFace R n m × ℝ => (lowerFaceFullLevel R n m hab q.1,q.2)) :=
    ((cutTransport_to_smooth (lowerFaceFullLevel R n m hab) (𝓡∂ 4)).comp contMDiff_fst).prodMk
      contMDiff_snd
  have h := C.smooth.comp hp
  convert h using 1
  funext q
  exact congrArg (fun x => C.extension (x,q.2))
    ((lowerFaceFullLevel R n m hab).symm_apply_apply q.1).symm

theorem SmoothUpperCutCollar.extension_smooth (C : SmoothUpperCutCollar R n m hab ε hε) :
    let _ := upperFaceChartedSpace R n m hab
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) nativeModel ∞ C.extension := by
  let _ := endpointLevelChartedSpace R m
  let _ := upperFaceChartedSpace R n m hab
  have hp : ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ∞
      (fun q : upperFace R n m × ℝ => (upperFaceFullLevel R n m hab q.1,q.2)) :=
    ((cutTransport_to_smooth (upperFaceFullLevel R n m hab) (𝓡∂ 4)).comp contMDiff_fst).prodMk
      contMDiff_snd
  have h := C.smooth.comp hp
  convert h using 1
  funext q
  exact congrArg (fun x => C.extension (x,q.2))
    ((upperFaceFullLevel R n m hab).symm_apply_apply q.1).symm

/-- In particular this is C∞ on the full half-open collar parameter,
including the new t=0 cut and its physical corner edges. -/
theorem SmoothLowerCutCollar.collar_smooth (C : SmoothLowerCutCollar R n m hab ε hε) :
    let _ := lowerFaceChartedSpace R n m hab
    ContMDiffOn ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) nativeModel ∞ C.extension
      (univ ×ˢ Ico (0:ℝ) ε) := by
  let _ := lowerFaceChartedSpace R n m hab
  exact C.extension_smooth.contMDiffOn

theorem SmoothUpperCutCollar.collar_smooth (C : SmoothUpperCutCollar R n m hab ε hε) :
    let _ := upperFaceChartedSpace R n m hab
    ContMDiffOn ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) nativeModel ∞ C.extension
      (univ ×ˢ Ico (0:ℝ) ε) := by
  let _ := upperFaceChartedSpace R n m hab
  exact C.extension_smooth.contMDiffOn

end Poincare4D.ActualSmoothCutCollars
