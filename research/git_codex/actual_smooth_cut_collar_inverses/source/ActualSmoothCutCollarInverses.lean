import ActualInverseFlowCoordinates
import ActualFullLevelSmoothFactor

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmoothCutCollarInverses
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualCompactSlabCorners ActualSlabCutCollars ActualSmoothCutCollars
open ActualRegularMiddleLevelBoundary ActualRegularMiddleLevelSmooth RegularLevelSmoothTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Lift the actual lower inverse-flow face coordinate to the SAME pinned
canonical FullLevel structure. The source uses the finite whole-slab atlas. -/
theorem lowerInverseFullLevel_smooth (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level n) (R.inputs.level n+ε))
    (A : FiniteMarkedSlabCornerAtlas R n m) :
    let _ := finiteSlabChartedSpace A
    let _ := endpointLevelChartedSpace R n
    ContMDiff cornerModel5 (𝓡∂ 4) ∞
      (fun z : lowerCutOpen R n m ε =>
        lowerFaceFullLevel R n m hab (lowerInverseCoordinates R n m hab hε hεab B z).1) := by
  let _ := finiteSlabChartedSpace A
  let _ := finiteSlab_isManifold A
  let _ := endpointLevelChartedSpace R n
  have hn : ContMDiff cornerModel5 nativeModel ∞
      (fun z : lowerCutOpen R n m ε =>
        B.flow z.val.val (R.function z.val.val-R.inputs.level n)) :=
    (nativeInverseFlow_smooth R n m A B (R.inputs.level n)).comp contMDiff_subtype_val
  have hv : ContMDiff cornerModel5 nativeModel ∞
      (fun z : lowerCutOpen R n m ε =>
        (lowerFaceFullLevel R n m hab (lowerInverseCoordinates R n m hab hε hεab B z).1).val) := by
    convert hn using 1
    funext z
    exact lowerInverseCoordinates_face_value R n m hab hε hεab B z
  exact (actualFullLevel_contMDiff_iff U R.function R.data.smooth (R.inputs.level n)
    (endpointNativeRegular R n) (endpointBottomRegular R n) (endpointTopRegular R n)
    le_rfl).2 hv

/-- The upper face coordinate is lifted into its SAME canonical FullLevel
structure using the actual signed native inverse flow g-b. -/
theorem upperInverseFullLevel_smooth (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level m-ε) (R.inputs.level m))
    (A : FiniteMarkedSlabCornerAtlas R n m) :
    let _ := finiteSlabChartedSpace A
    let _ := endpointLevelChartedSpace R m
    ContMDiff cornerModel5 (𝓡∂ 4) ∞
      (fun z : upperCutOpen R n m ε =>
        upperFaceFullLevel R n m hab (upperInverseCoordinates R n m hab hε hεab B z).1) := by
  let _ := finiteSlabChartedSpace A
  let _ := finiteSlab_isManifold A
  let _ := endpointLevelChartedSpace R m
  have hn : ContMDiff cornerModel5 nativeModel ∞
      (fun z : upperCutOpen R n m ε =>
        B.flow z.val.val (R.function z.val.val-R.inputs.level m)) :=
    (nativeInverseFlow_smooth R n m A B (R.inputs.level m)).comp contMDiff_subtype_val
  have hv : ContMDiff cornerModel5 nativeModel ∞
      (fun z : upperCutOpen R n m ε =>
        (upperFaceFullLevel R n m hab (upperInverseCoordinates R n m hab hε hεab B z).1).val) := by
    convert hn using 1
    funext z
    exact upperInverseCoordinates_face_value R n m hab hε hεab B z
  exact (actualFullLevel_contMDiff_iff U R.function R.data.smooth (R.inputs.level m)
    (endpointNativeRegular R m) (endpointBottomRegular R m) (endpointTopRegular R m)
    le_rfl).2 hv

/-- The actual lower collar inverse has C∞ literal face and real clock
coordinates from the inherited finite slab atlas, including cut and physical edges. -/
theorem lowerInverseCoordinates_smooth (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level n) (R.inputs.level n+ε))
    (A : FiniteMarkedSlabCornerAtlas R n m) :
    let _ := finiteSlabChartedSpace A
    let _ := lowerFaceChartedSpace R n m hab
    ContMDiff cornerModel5 ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ∞
      (lowerInverseCoordinates R n m hab hε hεab B) := by
  let _ := finiteSlabChartedSpace A
  let _ := finiteSlab_isManifold A
  let _ := endpointLevelChartedSpace R n
  let _ := lowerFaceChartedSpace R n m hab
  have hf : ContMDiff cornerModel5 (𝓡∂ 4) ∞
      (fun z => (lowerInverseCoordinates R n m hab hε hεab B z).1) := by
    have h := (cutTransport_from_smooth (lowerFaceFullLevel R n m hab) (𝓡∂ 4)).comp
      (lowerInverseFullLevel_smooth R n m hab hε hεab B A)
    convert h using 1
    funext z
    exact ((lowerFaceFullLevel R n m hab).symm_apply_apply
      (lowerInverseCoordinates R n m hab hε hεab B z).1).symm
  have hi : ContMDiff cornerModel5 nativeModel ∞
      (fun z : lowerCutOpen R n m ε => z.val.val) :=
    (finiteSlab_native_inclusion_smooth A).comp contMDiff_subtype_val
  have ht : ContMDiff cornerModel5 𝓘(ℝ,ℝ) ∞
      (fun z => (lowerInverseCoordinates R n m hab hε hεab B z).2) := by
    convert (R.data.smooth.comp hi).sub contMDiff_const using 1
    funext z
    exact lowerInverseCoordinates_time R n m hab hε hεab B z
  exact hf.prodMk ht

/-- The same inverse-coordinate conclusion for the original upper cut collar. -/
theorem upperInverseCoordinates_smooth (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level m-ε) (R.inputs.level m))
    (A : FiniteMarkedSlabCornerAtlas R n m) :
    let _ := finiteSlabChartedSpace A
    let _ := upperFaceChartedSpace R n m hab
    ContMDiff cornerModel5 ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ∞
      (upperInverseCoordinates R n m hab hε hεab B) := by
  let _ := finiteSlabChartedSpace A
  let _ := finiteSlab_isManifold A
  let _ := endpointLevelChartedSpace R m
  let _ := upperFaceChartedSpace R n m hab
  have hf : ContMDiff cornerModel5 (𝓡∂ 4) ∞
      (fun z => (upperInverseCoordinates R n m hab hε hεab B z).1) := by
    have h := (cutTransport_from_smooth (upperFaceFullLevel R n m hab) (𝓡∂ 4)).comp
      (upperInverseFullLevel_smooth R n m hab hε hεab B A)
    convert h using 1
    funext z
    exact ((upperFaceFullLevel R n m hab).symm_apply_apply
      (upperInverseCoordinates R n m hab hε hεab B z).1).symm
  have hi : ContMDiff cornerModel5 nativeModel ∞
      (fun z : upperCutOpen R n m ε => z.val.val) :=
    (finiteSlab_native_inclusion_smooth A).comp contMDiff_subtype_val
  have ht : ContMDiff cornerModel5 𝓘(ℝ,ℝ) ∞
      (fun z => (upperInverseCoordinates R n m hab hε hεab B z).2) := by
    convert contMDiff_const.sub (R.data.smooth.comp hi) using 1
    funext z
    exact upperInverseCoordinates_time R n m hab hε hεab B z
  exact hf.prodMk ht

/-- Original R produces the common width and both actual compact-field smooth
flows internally. Their SAME literal collar inverses have C∞ face/real-clock
coordinates in every proved finite slab atlas. No native flow, product,
collar, nonempty-face or smooth-factor certificate is an extra premise. -/
theorem exists_actual_smooth_cut_collar_inverse_coordinates
    (R : OriginalRealization U) (n m : ℕ) (hab : R.inputs.level n<R.inputs.level m) :
    ∃ ε : ℝ, ∃ hε : 0<ε, ∃ hεab : ε<R.inputs.level m-R.inputs.level n,
      ∃ Bl : SmoothRegularFlow U R.function (R.inputs.level n) (R.inputs.level n+ε),
      ∃ Bu : SmoothRegularFlow U R.function (R.inputs.level m-ε) (R.inputs.level m),
        (∀ A : FiniteMarkedSlabCornerAtlas R n m,
          let _ := finiteSlabChartedSpace A
          let _ := lowerFaceChartedSpace R n m hab
          ContMDiff cornerModel5 ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ∞
            (lowerInverseCoordinates R n m hab hε hεab Bl)) ∧
        (∀ A : FiniteMarkedSlabCornerAtlas R n m,
          let _ := finiteSlabChartedSpace A
          let _ := upperFaceChartedSpace R n m hab
          ContMDiff cornerModel5 ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ∞
            (upperInverseCoordinates R n m hab hε hεab Bu)) := by
  obtain ⟨ε,hε,hεab,hl,hu⟩ := exists_actual_cut_regular_bands R n m hab
  obtain ⟨Bl⟩ := exists_actual_ds177_regular_flow R (R.inputs.level n) (R.inputs.level n+ε)
    (fun x hx => (hl _ hx).1 x rfl)
    (fun x hx => (hl _ hx).2.1 x rfl)
    (fun x hx => (hl _ hx).2.2 x rfl)
  obtain ⟨Bu⟩ := exists_actual_ds177_regular_flow R (R.inputs.level m-ε) (R.inputs.level m)
    (fun x hx => (hu _ hx).1 x rfl)
    (fun x hx => (hu _ hx).2.1 x rfl)
    (fun x hx => (hu _ hx).2.2 x rfl)
  exact ⟨ε,hε,hεab,Bl,Bu,
    fun A => lowerInverseCoordinates_smooth R n m hab hε hεab Bl A,
    fun A => upperInverseCoordinates_smooth R n m hab hε hεab Bu A⟩

end Poincare4D.ActualSmoothCutCollarInverses
