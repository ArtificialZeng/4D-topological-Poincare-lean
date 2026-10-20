import ActualClosedCompactComponentDeletion
import RetainedCollarComponents

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualRetainedRegularCollar
open ProperCobordism OriginalCountableMorseDecomposition CountableBufferedAttachments
  RegularCollarAttachment ActualClosedTailCompactRegion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Reuse the actual product collar already built by the original countable
attachment producer, including its original point and physical-end laws. -/
def originalCollar (R : OriginalRealization U) (n : ℕ) :
    NativeCollarData U R.function (R.inputs.level n) (R.inputs.buffer n)
      (R.inputs.lower n).le :=
  (nextData R.inputs R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline n
    (stages R.inputs R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline n)).collar

/-- The actual original collar restricts to the retained noncompact components.
The source is the retained ORIGINAL level and the image is the retained
ORIGINAL slab. No collar, saturation or component certificate is a premise. -/
theorem exists_original_retained_product_collar (R : OriginalRealization U) (n : ℕ) :
    ∃ e :
      ({q : level R.function (R.inputs.level n) // q.val∈retainedSet R n} ×
        times (R.inputs.level n) (R.inputs.buffer n)) ≃ₜ
      {x : CappedCylinder (U:Set P) //
        R.function x∈Icc (R.inputs.level n) (R.inputs.buffer n) ∧ x∈retainedSet R n},
      (∀q, R.function (e q).val=q.2.val) ∧
      (∀q : {q : level R.function (R.inputs.level n) // q.val∈retainedSet R n},
        (e (q,⟨R.inputs.level n,le_rfl,(R.inputs.lower n).le⟩)).val=q.val.val) ∧
      (∀q, (e q).val∈range (bottom (U:Set P)) ↔
        q.1.val.val∈range (bottom (U:Set P))) ∧
      (∀q, (e q).val∈range (top (U:Set P)) ↔
        q.1.val.val∈range (top (U:Set P))) := by
  let D := originalCollar R n
  let C := D.product
  let S := retainedSet R n
  let L := {q : level R.function (R.inputs.level n) // q.val∈S}
  let T := times (R.inputs.level n) (R.inputs.buffer n)
  let Q := {q : level R.function (R.inputs.level n) × T // q.1.val∈S}
  let E : L × T ≃ₜ Q := {
    toFun := fun q => ⟨(q.1.val,q.2),q.1.property⟩
    invFun := fun q => (⟨q.val.1,q.property⟩,q.val.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    continuous_invFun := by
      exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val) }
  have hret (q : level R.function (R.inputs.level n) × T) :
      q.1.val∈S ↔ (C.homeo q).val∈S :=
    (RetainedCollarComponents.retained_product_collar_iff C q).symm
  let G : Q ≃ₜ {x : {x : CappedCylinder (U:Set P) //
      R.function x∈Icc (R.inputs.level n) (R.inputs.buffer n)} // x.val∈S} :=
    C.homeo.subtype hret
  let F : {x : {x : CappedCylinder (U:Set P) //
      R.function x∈Icc (R.inputs.level n) (R.inputs.buffer n)} // x.val∈S} ≃ₜ
      {x : CappedCylinder (U:Set P) //
        R.function x∈Icc (R.inputs.level n) (R.inputs.buffer n) ∧ x∈S} := {
    toFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
    invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let e := E.trans (G.trans F)
  refine ⟨e,?_,?_,?_,?_⟩
  · intro q
    change R.function (C.homeo (q.1.val,q.2)).val=q.2.val
    exact C.level_value (q.1.val,q.2)
  · intro q
    change (C.homeo (q.val,⟨R.inputs.level n,le_rfl,(R.inputs.lower n).le⟩)).val=q.val.val
    exact C.face_value q.val
  · intro q
    change (C.homeo (q.1.val,q.2)).val∈range (bottom (U:Set P)) ↔
      q.1.val.val∈range (bottom (U:Set P))
    exact D.bottom_collar (q.1.val,q.2)
  · intro q
    change (C.homeo (q.1.val,q.2)).val∈range (top (U:Set P)) ↔
      q.1.val.val∈range (top (U:Set P))
    exact D.top_collar (q.1.val,q.2)

end Poincare4D.ActualRetainedRegularCollar
