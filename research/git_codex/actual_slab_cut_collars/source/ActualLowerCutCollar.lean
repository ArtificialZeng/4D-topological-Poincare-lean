import ActualSlabCutRegularBands

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSlabCutCollars
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualCompactSlabCorners RegularCollarAttachment RegularLevelTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

def lowerNeighborhood (R : OriginalRealization U) (n m : ℕ) (ε : ℝ) : Set (Slab R n m) :=
  {w | R.function w.val<R.inputs.level n+ε}
def upperNeighborhood (R : OriginalRealization U) (n m : ℕ) (ε : ℝ) : Set (Slab R n m) :=
  {w | R.inputs.level m-ε<R.function w.val}

/-- Actual lower cut collar, including its original physical-boundary
points, zero inclusion, exact old height, and whole-time physical marks. -/
structure LowerCutCollar (R : OriginalRealization U) (n m : ℕ) (ε : ℝ) (hε : 0<ε) where
  homeo : (lowerFace R n m × Ico (0:ℝ) ε) ≃ₜ lowerNeighborhood R n m ε
  zero : ∀x : lowerFace R n m,(homeo (x,⟨0,le_rfl,hε⟩)).val=x.val
  height : ∀q,R.function (homeo q).val.val=R.inputs.level n+q.2.val
  bottom : ∀q,(homeo q).val∈bottomFace R n m ↔ q.1.val∈bottomFace R n m
  top : ∀q,(homeo q).val∈topFace R n m ↔ q.1.val∈topFace R n m

private def lowerDomainHomeo (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) (ε : ℝ) (hε : 0<ε) :
    (lowerFace R n m × Ico (0:ℝ) ε) ≃ₜ
      {q : collar R.function (R.inputs.level n) (R.inputs.level n+ε) //
        q.2.val<R.inputs.level n+ε} where
  toFun q := ⟨(⟨q.1.val.val,q.1.property⟩,
    ⟨R.inputs.level n+q.2.val,by constructor <;> linarith [q.2.property.1,q.2.property.2]⟩),
      by linarith [q.2.property.2]⟩
  invFun q := (⟨⟨q.val.1.val,by change R.function q.val.1.val∈Icc (R.inputs.level n) (R.inputs.level m); rw [q.val.1.property]; exact ⟨le_rfl,hab.le⟩⟩,q.val.1.property⟩,
    ⟨q.val.2.val-R.inputs.level n,by constructor <;> linarith [q.val.2.property.1,q.property]⟩)
  left_inv q := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change R.inputs.level n+q.2.val-R.inputs.level n=q.2.val
      ring
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change R.inputs.level n+(q.val.2.val-R.inputs.level n)=q.val.2.val
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def lowerRangeHomeo (R : OriginalRealization U) (n m : ℕ)
    (ε : ℝ) (hε : ε<R.inputs.level m-R.inputs.level n) :
    {z : {w : CappedCylinder (U:Set P) //
      R.function w∈Icc (R.inputs.level n) (R.inputs.level n+ε)} //
        R.function z.val<R.inputs.level n+ε} ≃ₜ lowerNeighborhood R n m ε where
  toFun z := ⟨⟨z.val.val,⟨z.val.property.1,by linarith [z.val.property.2]⟩⟩,z.property⟩
  invFun z := ⟨⟨z.val.val,⟨z.val.property.1,z.property.le⟩⟩,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Restrict the already constructed global native product to the
half-open inward parameter and the literal neighborhood of the whole
lower face in S. No chartwise or interior replacement is made. -/
def lowerCutCollarOfProduct (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (D : NativeCollarData U R.function (R.inputs.level n) (R.inputs.level n+ε)
      (le_add_of_nonneg_right hε.le)) : LowerCutCollar R n m ε hε := by
  let A := lowerDomainHomeo R n m hab ε hε
  let B : {q : collar R.function (R.inputs.level n) (R.inputs.level n+ε) //
      q.2.val<R.inputs.level n+ε} ≃ₜ
      {z : {w : CappedCylinder (U:Set P) // R.function w∈Icc (R.inputs.level n) (R.inputs.level n+ε)} //
        R.function z.val<R.inputs.level n+ε} := D.product.homeo.subtype (fun q =>
    show q.2.val<R.inputs.level n+ε ↔ R.function (D.product.homeo q).val<R.inputs.level n+ε by
      rw [D.product.level_value])
  let C := lowerRangeHomeo R n m ε hεab
  let H := (A.trans B).trans C
  refine ⟨H,?_,?_,?_,?_⟩
  · intro x
    apply Subtype.ext
    change (D.product.homeo (⟨x.val.val,x.property⟩,
      ⟨R.inputs.level n+0,_⟩)).val=x.val.val
    have hh : R.inputs.level n+(0:ℝ)=R.inputs.level n := add_zero _
    simp only [hh]
    exact D.product.face_value ⟨x.val.val,x.property⟩
  · intro q
    exact D.product.level_value (A q).val
  · intro q
    exact D.bottom_collar (A q).val
  · intro q
    exact D.top_collar (A q).val

end Poincare4D.ActualSlabCutCollars
