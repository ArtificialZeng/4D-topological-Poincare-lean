import ActualSmoothCutCollarDirect

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmoothCutCollarInverses
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualCompactSlabCorners ActualSlabCutCollars ActualSmoothCutCollars
open ActualRegularMiddleLevelBoundary RegularLevelSmoothTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- The literal lower thin neighborhood, open in the complete original slab. -/
def lowerCutOpen (R : OriginalRealization U) (n m : ℕ) (ε : ℝ) : Opens (Slab R n m) :=
  ⟨lowerNeighborhood R n m ε,
    isOpen_lt (R.data.smooth.continuous.comp continuous_subtype_val) continuous_const⟩

/-- The literal upper thin neighborhood, open in the complete original slab. -/
def upperCutOpen (R : OriginalRealization U) (n m : ℕ) (ε : ℝ) : Opens (Slab R n m) :=
  ⟨upperNeighborhood R n m ε,
    isOpen_lt continuous_const (R.data.smooth.continuous.comp continuous_subtype_val)⟩

/-- The actual lower homeomorphism inverse, with its time coordinate in ℝ. -/
def lowerInverseCoordinates (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level n) (R.inputs.level n+ε)) :
    lowerCutOpen R n m ε → lowerFace R n m × ℝ := fun z =>
  let q := (smoothLowerCutCollarOfFlow R n m hab hε hεab B).topological.homeo.symm z
  (q.1,q.2.val)

/-- The actual upper homeomorphism inverse, with its time coordinate in ℝ. -/
def upperInverseCoordinates (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level m-ε) (R.inputs.level m)) :
    upperCutOpen R n m ε → upperFace R n m × ℝ := fun z =>
  let q := (smoothUpperCutCollarOfFlow R n m hab hε hεab B).topological.homeo.symm z
  (q.1,q.2.val)

/-- The real clock of the actual lower inverse is the original height minus a. -/
theorem lowerInverseCoordinates_time (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level n) (R.inputs.level n+ε))
    (z : lowerCutOpen R n m ε) :
    (lowerInverseCoordinates R n m hab hε hεab B z).2=
      R.function z.val.val-R.inputs.level n := by
  let C := smoothLowerCutCollarOfFlow R n m hab hε hεab B
  have h := C.topological.height (C.topological.homeo.symm z)
  have hp := congrArg (fun w : lowerNeighborhood R n m ε => R.function w.val.val)
    (C.topological.homeo.apply_symm_apply z)
  have hh := hp.symm.trans h
  change R.function z.val.val=R.inputs.level n+
    (lowerInverseCoordinates R n m hab hε hεab B z).2 at hh
  linarith

/-- The real clock of the actual upper inverse is b minus original height. -/
theorem upperInverseCoordinates_time (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level m-ε) (R.inputs.level m))
    (z : upperCutOpen R n m ε) :
    (upperInverseCoordinates R n m hab hε hεab B z).2=
      R.inputs.level m-R.function z.val.val := by
  let C := smoothUpperCutCollarOfFlow R n m hab hε hεab B
  have h := C.topological.height (C.topological.homeo.symm z)
  have hp := congrArg (fun w : upperNeighborhood R n m ε => R.function w.val.val)
    (C.topological.homeo.apply_symm_apply z)
  have hh := hp.symm.trans h
  change R.function z.val.val=R.inputs.level m-
    (upperInverseCoordinates R n m hab hε hεab B z).2 at hh
  linarith

/-- The literal face coordinate of the SAME lower collar inverse is the
backwards-to-a native flow formula. This uses its actual forward equality. -/
theorem lowerInverseCoordinates_face_value (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level n) (R.inputs.level n+ε))
    (z : lowerCutOpen R n m ε) :
    (lowerInverseCoordinates R n m hab hε hεab B z).1.val.val=
      B.flow z.val.val (R.function z.val.val-R.inputs.level n) := by
  let C := smoothLowerCutCollarOfFlow R n m hab hε hεab B
  let q := C.topological.homeo.symm z
  have hp := congrArg (fun w : lowerNeighborhood R n m ε => w.val.val)
    (C.topological.homeo.apply_symm_apply z)
  change (C.topological.homeo q).val.val=z.val.val at hp
  have hf : B.flow q.1.val.val (-q.2.val)=z.val.val := by
    change C.extension (q.1,q.2.val)=z.val.val
    exact (C.extension_eq q).trans hp
  have ht : q.2.val=R.function z.val.val-R.inputs.level n :=
    lowerInverseCoordinates_time R n m hab hε hεab B z
  change q.1.val.val=B.flow z.val.val (R.function z.val.val-R.inputs.level n)
  calc
    q.1.val.val=B.flow (B.flow q.1.val.val (-q.2.val)) q.2.val := by
      rw [←B.add,add_neg_cancel,B.zero]
    _=B.flow z.val.val (R.function z.val.val-R.inputs.level n) := by rw [hf,ht]

/-- Upper rebasing has the same genuine inverse formula with signed time g-b. -/
theorem upperInverseCoordinates_face_value (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (B : SmoothRegularFlow U R.function (R.inputs.level m-ε) (R.inputs.level m))
    (z : upperCutOpen R n m ε) :
    (upperInverseCoordinates R n m hab hε hεab B z).1.val.val=
      B.flow z.val.val (R.function z.val.val-R.inputs.level m) := by
  let C := smoothUpperCutCollarOfFlow R n m hab hε hεab B
  let q := C.topological.homeo.symm z
  have hp := congrArg (fun w : upperNeighborhood R n m ε => w.val.val)
    (C.topological.homeo.apply_symm_apply z)
  change (C.topological.homeo q).val.val=z.val.val at hp
  have hf : B.flow q.1.val.val q.2.val=z.val.val := by
    change C.extension (q.1,q.2.val)=z.val.val
    exact (C.extension_eq q).trans hp
  have ht : -q.2.val=R.function z.val.val-R.inputs.level m := by
    have h := upperInverseCoordinates_time R n m hab hε hεab B z
    change q.2.val=R.inputs.level m-R.function z.val.val at h
    linarith
  change q.1.val.val=B.flow z.val.val (R.function z.val.val-R.inputs.level m)
  calc
    q.1.val.val=B.flow (B.flow q.1.val.val q.2.val) (-q.2.val) := by
      rw [←B.add,neg_add_cancel,B.zero]
    _=B.flow z.val.val (R.function z.val.val-R.inputs.level m) := by rw [hf,ht]

/-- The actual inverse-flow formula is ambient-W C∞ on the complete slab,
in ANY proved finite slab atlas. No claim that its value lies on a level away
from its regular band is made. -/
theorem nativeInverseFlow_smooth (R : OriginalRealization U) (n m : ℕ)
    (A : FiniteMarkedSlabCornerAtlas R n m) {a b : ℝ}
    (B : SmoothRegularFlow U R.function a b) (c : ℝ) :
    let _ := finiteSlabChartedSpace A
    ContMDiff cornerModel5 nativeModel ∞
      (fun z : Slab R n m => B.flow z.val (R.function z.val-c)) := by
  let _ := finiteSlabChartedSpace A
  have hi := finiteSlab_native_inclusion_smooth A
  exact B.smooth.comp (((R.data.smooth.comp hi).sub contMDiff_const).prodMk hi)

end Poincare4D.ActualSmoothCutCollarInverses
