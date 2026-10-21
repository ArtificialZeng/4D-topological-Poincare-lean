import ActualDS177RegularFlow

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmoothCutCollars
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualCompactSlabCorners ActualSlabCutCollars ActualRegularMiddleLevelBoundary
open RegularLevelSmoothTransport RegularCollarAttachment RegularLevelTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- The same-flow lower literal slab collar has the ambient smooth extension
Φ(x,-t), in the pinned canonical original lower-level charts. -/
def smoothLowerCutCollarOfFlow (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level n) (R.inputs.level n+ε)) :
    SmoothLowerCutCollar R n m hab ε hε := by
  let D := nativeCollarDataOfSmoothFlow B R.data.smooth.continuous
    (le_add_of_nonneg_right hε.le) (R.data.sublevels (R.inputs.level n+ε))
  refine { topological := lowerCutCollarOfProduct R n m hab hε hεab D
           extension := fun q => B.flow q.1.val.val (-q.2)
           extension_eq := ?_
           smooth := ?_ }
  · intro q
    change B.flow q.1.val.val (-q.2.val)=
      B.flow q.1.val.val (R.inputs.level n-(R.inputs.level n+q.2.val))
    congr 1
    ring
  · let _ := endpointLevelChartedSpace R n
    change ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) nativeModel ∞
      (fun q : FullLevel U R.function (R.inputs.level n) × ℝ => B.flow q.1.val (-q.2))
    have hp : ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓘(ℝ,ℝ).prod nativeModel) ∞
        (fun q : FullLevel U R.function (R.inputs.level n) × ℝ => (-q.2,q.1.val)) :=
      contMDiff_snd.neg.prodMk ((endpointLevel_inclusion_smooth R n).comp contMDiff_fst)
    exact B.smooth.comp hp

/-- Rebase the actual same-flow upper product and identify its extension as
Φ(x,t). This equality is proved by the fiber inverse and actual flow law. -/
def smoothUpperCutCollarOfFlow (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level m-ε) (R.inputs.level m)) :
    SmoothUpperCutCollar R n m hab ε hε := by
  let D := nativeCollarDataOfSmoothFlow B R.data.smooth.continuous
    (sub_le_self _ hε.le) (R.data.sublevels (R.inputs.level m))
  refine { topological := upperCutCollarOfProduct R n m hab hε hεab D
           extension := fun q => B.flow q.1.val.val q.2
           extension_eq := ?_
           smooth := ?_ }
  · intro q
    let hb : R.inputs.level m∈Icc (R.inputs.level m-ε) (R.inputs.level m) :=
      ⟨sub_le_self _ hε.le,le_rfl⟩
    let s := sliceHomeomorph D.product (R.inputs.level m) hb
    let x : level R.function (R.inputs.level m) := ⟨q.1.val.val,q.1.property⟩
    have h := congrArg Subtype.val (s.apply_symm_apply x)
    change B.flow (s.symm x).val ((R.inputs.level m-ε)-R.inputs.level m)=q.1.val.val at h
    change B.flow q.1.val.val q.2.val=
      B.flow (s.symm x).val ((R.inputs.level m-ε)-(R.inputs.level m-q.2.val))
    symm
    calc
      B.flow (s.symm x).val ((R.inputs.level m-ε)-(R.inputs.level m-q.2.val)) =
          B.flow (B.flow (s.symm x).val ((R.inputs.level m-ε)-R.inputs.level m)) q.2.val := by
            rw [←B.add]
            congr 1
            ring
      _ = B.flow q.1.val.val q.2.val := by rw [h]
  · let _ := endpointLevelChartedSpace R m
    change ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) nativeModel ∞
      (fun q : FullLevel U R.function (R.inputs.level m) × ℝ => B.flow q.1.val q.2)
    have hp : ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓘(ℝ,ℝ).prod nativeModel) ∞
        (fun q : FullLevel U R.function (R.inputs.level m) × ℝ => (q.2,q.1.val)) :=
      contMDiff_snd.prodMk ((endpointLevel_inclusion_smooth R m).comp contMDiff_fst)
    exact B.smooth.comp hp

/-- Complete original lower and upper cut collars with genuine ambient-W
C∞ extensions, in their proved canonical original regular-level charts.
Widths, regular bands, compact normalized fields, complete smooth flows,
product homeomorphisms, and exact end laws are all constructed internally. -/
theorem exists_actual_smooth_cut_collars (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) :
    ∃ ε : ℝ, ∃ hε : 0<ε, ε<R.inputs.level m-R.inputs.level n ∧
      Nonempty (SmoothLowerCutCollar R n m hab ε hε) ∧
      Nonempty (SmoothUpperCutCollar R n m hab ε hε) := by
  obtain ⟨ε,hε,hεab,hl,hu⟩ := exists_actual_cut_regular_bands R n m hab
  obtain ⟨Bl⟩ := exists_actual_ds177_regular_flow R (R.inputs.level n) (R.inputs.level n+ε)
    (fun x hx => (hl _ hx).1 x rfl)
    (fun x hx => (hl _ hx).2.1 x rfl)
    (fun x hx => (hl _ hx).2.2 x rfl)
  obtain ⟨Bu⟩ := exists_actual_ds177_regular_flow R (R.inputs.level m-ε) (R.inputs.level m)
    (fun x hx => (hu _ hx).1 x rfl)
    (fun x hx => (hu _ hx).2.1 x rfl)
    (fun x hx => (hu _ hx).2.2 x rfl)
  exact ⟨ε,hε,hεab,⟨smoothLowerCutCollarOfFlow R n m hab hε hεab Bl⟩,
    ⟨smoothUpperCutCollarOfFlow R n m hab hε hεab Bu⟩⟩

end Poincare4D.ActualSmoothCutCollars
