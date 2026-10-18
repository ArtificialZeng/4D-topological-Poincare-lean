import NativeSlabRate
import NativeCompleteFlowContinuity

noncomputable section
set_option autoImplicit false
open Set Function Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeRegularSlabProduct
open ProperCobordism NativeFlow NativeBoundaryFlow RegularSlabFields
variable {P:Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable (U:Opens P)

/-- The literal entire original slab product, tied to the SAME native V and
its actual complete family. It records the forward and inverse formulas,
the level formula and each original end separately. This is a proved OUTPUT. -/
def NativeSlabProductRealization (g:CappedCylinder (U:Set P)→ℝ)
    (V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (a b:ℝ) : Prop :=
  ∃Φ:CappedCylinder (U:Set P)→ℝ→CappedCylinder (U:Set P),
    (∀x,Φ x 0=x) ∧ (∀x,IsMIntegralCurve (Φ x) V) ∧
    (∀x s t,Φ x (t+s)=Φ (Φ x s) t) ∧
    Continuous (fun q:ℝ×CappedCylinder (U:Set P)=>Φ q.2 q.1) ∧
    (∀x t,(Φ x t∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
      (Φ x t∈range (top (U:Set P)) ↔ x∈range (top (U:Set P))) ∧
      (Φ x t∈tsupport V ↔ x∈tsupport V)) ∧
    (∀x,x∉tsupport V→∀t,Φ x t=x) ∧
    ∃H:({x:CappedCylinder (U:Set P)//g x=a} × {t:ℝ//t∈Icc a b}) ≃ₜ
      {z:CappedCylinder (U:Set P)//g z∈Icc a b},
      (∀q,(H q).val=Φ q.1.val (a-q.2.val)) ∧
      (∀z,(H.symm z).1.val=Φ z.val (g z.val-a)) ∧
      (∀z,(H.symm z).2.val=g z.val) ∧
      (∀q,g (H q).val=q.2.val) ∧
      (∀q,(H q).val∈range (bottom (U:Set P)) ↔ q.1.val∈range (bottom (U:Set P))) ∧
      (∀q,(H q).val∈range (top (U:Set P)) ↔ q.1.val∈range (top (U:Set P)))

omit [T2Space P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
/-- Construct the homeomorphism on the ENTIRE original closed slab. The
joint continuity and scalar confinement/rate are produced from the actual
completed family and the original derivative inequalities. -/
theorem native_slab_product_of_complete_family
    (g:CappedCylinder (U:Set P)→ℝ)
    (hg:ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (V:(z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    {a b:ℝ} (hab:a<b) (hc:IsCompact (tsupport V))
    (hrate:∀z,g z∈Icc a b→NormedSpace.fromTangentSpace (g z)
      (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) g z (V z))=-1)
    (hbounds:∀z,-1≤NormedSpace.fromTangentSpace (g z)
      (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) g z (V z)) ∧
      NormedSpace.fromTangentSpace (g z)
      (mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) g z (V z))≤0)
    (hfamily:HasNativeCompleteSolutionFamily U V) : NativeSlabProductRealization U g V a b := by
  obtain ⟨Φ,hzero,hcurve,hadd,hcont,hends,hstationary⟩:=
    exists_continuous_native_complete_family U V hc hfamily
  have hvalue (x:CappedCylinder (U:Set P)) (t:ℝ) (hx:g x∈Icc a b)
      (ht:g x-t∈Icc a b) : g (Φ x t)=g x-t := by
    have h:=native_integralCurve_slab_rate g hg V hrate hbounds (hcurve x) t
      (by simpa only [hzero] using hx) (by simpa only [hzero] using ht)
    simpa only [hzero] using h.1
  let L := {x:CappedCylinder (U:Set P)//g x=a}
  let B := {z:CappedCylinder (U:Set P)//g z∈Icc a b}
  let T := {t:ℝ//t∈Icc a b}
  have hf (q:L×T) : g (Φ q.1.val (a-q.2.val))=q.2.val := by
    have h:=hvalue q.1.val (a-q.2.val)
      (by rw [q.1.property]; exact ⟨le_rfl,hab.le⟩)
      (by rw [q.1.property,sub_sub_cancel]; exact q.2.property)
    simpa only [q.1.property,sub_sub_cancel] using h
  have hi (z:B) : g (Φ z.val (g z.val-a))=a := by
    have h:=hvalue z.val (g z.val-a) z.property
      (by rw [sub_sub_cancel]; exact ⟨le_rfl,hab.le⟩)
    simpa only [sub_sub_cancel] using h
  let F:L×T→B := fun q=>⟨Φ q.1.val (a-q.2.val),by rw [hf q]; exact q.2.property⟩
  let G:B→L×T := fun z=>(⟨Φ z.val (g z.val-a),hi z⟩,⟨g z.val,z.property⟩)
  have hFcont:Continuous F := by
    apply Continuous.subtype_mk
    exact hcont.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp continuous_fst))
  have hGcont:Continuous G := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact hcont.comp (((hg.continuous.comp continuous_subtype_val).sub continuous_const).prodMk
        continuous_subtype_val)
    · exact (hg.continuous.comp continuous_subtype_val).subtype_mk _
  let H:L×T ≃ₜ B :=
    { toFun:=F
      invFun:=G
      left_inv:=by
        intro q
        apply Prod.ext
        · apply Subtype.ext
          change Φ (Φ q.1.val (a-q.2.val)) (g (Φ q.1.val (a-q.2.val))-a)=q.1.val
          rw [hf,←hadd]
          rw [show (q.2.val-a)+(a-q.2.val)=0 by ring,hzero]
        · apply Subtype.ext
          exact hf q
      right_inv:=by
        intro z
        apply Subtype.ext
        change Φ (Φ z.val (g z.val-a)) (a-g z.val)=z.val
        rw [←hadd,show (a-g z.val)+(g z.val-a)=0 by ring,hzero]
      continuous_toFun:=hFcont
      continuous_invFun:=hGcont }
  exact ⟨Φ,hzero,hcurve,hadd,hcont,hends,hstationary,H,
    fun _=>rfl,fun _=>rfl,fun _=>rfl,hf,
    fun q=>(hends q.1.val (a-q.2.val)).1,
    fun q=>(hends q.1.val (a-q.2.val)).2.1⟩
end Poincare4D.NativeRegularSlabProduct
