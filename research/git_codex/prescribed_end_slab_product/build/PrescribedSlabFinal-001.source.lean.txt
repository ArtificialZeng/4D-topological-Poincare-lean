import PrescribedSlabFlow

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabFinal
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFiniteDisjointCancelTargets PrescribedEndSlabTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Only subtype proof transport; every underlying original W point is fixed. -/
private def carrierHomeo (A B : Set (CappedCylinder (U:Set P)))
    (he : ∀ x, x∈A ↔ x∈B) : A ≃ₜ B where
  toFun := fun x=>⟨x.val,(he x.val).mp x.property⟩
  invFun := fun x=>⟨x.val,(he x.val).mpr x.property⟩
  left_inv := fun _=>Subtype.ext rfl
  right_inv := fun _=>Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- The prescribed native product is transferred to literal ORIGINAL
carriers. In particular, the old-F formula survives the identity transport. -/
theorem prescribed_original_slab_product {a b : ℝ} (data : RawCancelPair (U:=U) g a b)
    {h : CappedCylinder (U:Set P)→ℝ}
    (hd : RelativeCancelledHeight (g:=g) (f₀:=f₀) (f₁:=f₁) a b h)
    (S : PrescribedField data h) : PrescribedOriginalSlabProduct data h := by
  obtain ⟨H,hheight,hinv,hid,hB,hT,hprescribed⟩ :=
    PrescribedSlabFlow.native_product_with_prescribed_ends data hd S
  have hLeft (x : CappedCylinder (U:Set P)) : h x=a ↔ g x=a := by
    change x∈h ⁻¹' {a} ↔ x∈g ⁻¹' {a}
    rw [hd.1.preimage_singleton_left]
  have hRight (x : CappedCylinder (U:Set P)) : h x=b ↔ g x=b := by
    change x∈h ⁻¹' {b} ↔ x∈g ⁻¹' {b}
    rw [hd.1.preimage_singleton_right]
  have hClosed (x : CappedCylinder (U:Set P)) : h x∈Icc a b ↔ g x∈Icc a b := by
    change x∈h ⁻¹' Icc a b ↔ x∈g ⁻¹' Icc a b
    rw [hd.1.preimage_Icc]
  let eL := carrierHomeo {x : CappedCylinder (U:Set P) | g x=a}
    {x : CappedCylinder (U:Set P) | h x=a} (fun x=>(hLeft x).symm)
  let eS := carrierHomeo {x : CappedCylinder (U:Set P) | h x∈Icc a b}
    {x : CappedCylinder (U:Set P) | g x∈Icc a b} hClosed
  let eDom := eL.prodCongr (Homeomorph.refl {t : ℝ//t∈Icc a b})
  let H₀ := (eDom.trans H).trans eS
  have hcoord (q : {x : CappedCylinder (U:Set P)//g x=a} × {t : ℝ//t∈Icc a b}) :
      h (H₀ q).val=q.2.val := by
    change h (H (eDom q)).val=q.2.val
    exact hheight (eDom q)
  refine ⟨H₀,hcoord,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z
    change (H.symm (eS.symm z)).2.val=h z.val
    exact hinv (eS.symm z)
  · intro q hqa
    change (H (eDom q)).val=q.1.val
    exact hid (eDom q) hqa
  · intro q
    rw [←hLeft,hcoord]
  · intro q
    rw [←hRight,hcoord]
  · intro q
    change (H (eDom q)).val∈range (bottom (U:Set P)) ↔ q.1.val∈range (bottom (U:Set P))
    exact hB (eDom q)
  · intro q
    change (H (eDom q)).val∈range (top (U:Set P)) ↔ q.1.val∈range (top (U:Set P))
    exact hT (eDom q)
  · intro q hx
    change (H (eDom q)).val=data.F.flow (a-q.2.val) q.1.val
    exact hprescribed (eDom q) hx

/-- Raw original D₀ + original RawCancelPair are the ONLY Final inputs.
The prescribed field and its complete native flow are internally produced. -/
theorem nativePrescribedEndSlabProductTarget_holds :
    nativePrescribedEndSlabProductTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ a b data
  obtain ⟨h,hd,⟨S⟩⟩ := PrescribedFieldPatch.nativePrescribedUnitFieldTarget_holds D₀ a b data
  exact ⟨h,hd,prescribed_original_slab_product data hd S⟩

end Poincare4D.NativeRelativeCriticalSwap.PrescribedSlabFinal
