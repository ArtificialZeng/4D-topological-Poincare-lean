import ActualLowerCutCollar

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

structure UpperCutCollar (R : OriginalRealization U) (n m : ℕ) (ε : ℝ) (hε : 0<ε) where
  homeo : (upperFace R n m × Ico (0:ℝ) ε) ≃ₜ upperNeighborhood R n m ε
  zero : ∀x : upperFace R n m,(homeo (x,⟨0,le_rfl,hε⟩)).val=x.val
  height : ∀q,R.function (homeo q).val.val=R.inputs.level m-q.2.val
  bottom : ∀q,(homeo q).val∈bottomFace R n m ↔ q.1.val∈bottomFace R n m
  top : ∀q,(homeo q).val∈topFace R n m ↔ q.1.val∈topFace R n m

private def upperDomainHomeo (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) (ε : ℝ) (hε : 0<ε) :
    (upperFace R n m × Ico (0:ℝ) ε) ≃ₜ
      {q : level R.function (R.inputs.level m) × times (R.inputs.level m-ε) (R.inputs.level m) //
        R.inputs.level m-ε<q.2.val} where
  toFun q := ⟨(⟨q.1.val.val,q.1.property⟩,
    ⟨R.inputs.level m-q.2.val,by constructor <;> linarith [q.2.property.1,q.2.property.2]⟩),
      by linarith [q.2.property.2]⟩
  invFun q := (⟨⟨q.val.1.val,by change R.function q.val.1.val∈Icc (R.inputs.level n) (R.inputs.level m); rw [q.val.1.property]; exact ⟨hab.le,le_rfl⟩⟩,q.val.1.property⟩,
    ⟨R.inputs.level m-q.val.2.val,by constructor <;> linarith [q.val.2.property.2,q.property]⟩)
  left_inv q := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change R.inputs.level m-(R.inputs.level m-q.2.val)=q.2.val
      ring
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change R.inputs.level m-(R.inputs.level m-q.val.2.val)=q.val.2.val
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def upperRangeHomeo (R : OriginalRealization U) (n m : ℕ)
    (ε : ℝ) (hε : ε<R.inputs.level m-R.inputs.level n) :
    {z : {w : CappedCylinder (U:Set P) //
      R.function w∈Icc (R.inputs.level m-ε) (R.inputs.level m)} //
        R.inputs.level m-ε<R.function z.val} ≃ₜ upperNeighborhood R n m ε where
  toFun z := ⟨⟨z.val.val,⟨by linarith [z.val.property.1],z.val.property.2⟩⟩,z.property⟩
  invFun z := ⟨⟨z.val.val,⟨z.property.le,z.val.property.2⟩⟩,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The same genuine native narrow-band product is rebased at its upper
fiber, then restricted to inward parameter b-t and the literal whole-S
upper neighborhood. Its zero law is the actual fiber inverse law. -/
def upperCutCollarOfProduct (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) {ε : ℝ} (hε : 0<ε)
    (hεab : ε<R.inputs.level m-R.inputs.level n)
    (D : NativeCollarData U R.function (R.inputs.level m-ε) (R.inputs.level m)
      (sub_le_self _ hε.le)) : UpperCutCollar R n m ε hε := by
  let hb : R.inputs.level m∈Icc (R.inputs.level m-ε) (R.inputs.level m) :=
    ⟨sub_le_self _ hε.le,le_rfl⟩
  let s := sliceHomeomorph D.product (R.inputs.level m) hb
  let G := (Homeomorph.prodCongr s.symm (Homeomorph.refl (times (R.inputs.level m-ε)
    (R.inputs.level m)))).trans D.product.homeo
  have hG : ∀q,R.function (G q).val=q.2.val := fun q => D.product.level_value (s.symm q.1,q.2)
  let A := upperDomainHomeo R n m hab ε hε
  let B : {q : level R.function (R.inputs.level m) × times (R.inputs.level m-ε) (R.inputs.level m) //
      R.inputs.level m-ε<q.2.val} ≃ₜ
      {z : {w : CappedCylinder (U:Set P) // R.function w∈Icc (R.inputs.level m-ε) (R.inputs.level m)} //
        R.inputs.level m-ε<R.function z.val} := G.subtype (fun q =>
    show R.inputs.level m-ε<q.2.val ↔ R.inputs.level m-ε<R.function (G q).val by rw [hG])
  let C := upperRangeHomeo R n m ε hεab
  let H := (A.trans B).trans C
  refine ⟨H,?_,?_,?_,?_⟩
  · intro x
    apply Subtype.ext
    change (D.product.homeo (s.symm ⟨x.val.val,x.property⟩,
      ⟨R.inputs.level m-0,_⟩)).val=x.val.val
    simp only [sub_zero]
    exact congrArg Subtype.val (s.apply_symm_apply ⟨x.val.val,x.property⟩)
  · intro q
    exact hG (A q).val
  · intro q
    exact (sweep_ends D (R.inputs.level m) hb (A q).val).1
  · intro q
    exact (sweep_ends D (R.inputs.level m) hb (A q).val).2

/-- Both complete original cut-face collars, with one internally produced
uniform positive width. All global native regular-product inputs are
produced from R at its two endpoints. No whole-window regularity, product,
collar, nonempty-face or end-preservation certificate is assumed. -/
theorem exists_actual_slab_cut_collars (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) :
    ∃ ε : ℝ, ∃ hε : 0<ε, ε<R.inputs.level m-R.inputs.level n ∧
      Nonempty (LowerCutCollar R n m ε hε) ∧ Nonempty (UpperCutCollar R n m ε hε) := by
  obtain ⟨ε,hε,hεab,⟨Dlo⟩,⟨Dhi⟩⟩ := exists_actual_cut_product_data R n m hab
  exact ⟨ε,hε,hεab,⟨lowerCutCollarOfProduct R n m hab hε hεab Dlo⟩,
    ⟨upperCutCollarOfProduct R n m hab hε hεab Dhi⟩⟩

end Poincare4D.ActualSlabCutCollars
