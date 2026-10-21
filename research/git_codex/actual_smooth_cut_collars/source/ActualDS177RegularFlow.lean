import ActualSmoothCutCollarM0
import NativeSmoothRegularFlow

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmoothCutCollars
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualCompactSlabCorners ActualSlabCutCollars ActualRegularMiddleLevelBoundary
open NativeFlow NativeBoundaryFlow NativeRegularSlabProduct ActualNativeRegularSlabProducts
open RegularSlabFields DifferentialGeometry.Topology.Morse RegularLevelSmoothTransport
open RegularCollarAttachment

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Rebuild the actual normalized compact field and retain its actual smooth
complete flow. The arbitrary-time C∞ assertion is exactly the DS177 supplier. -/
theorem exists_actual_ds177_regular_flow (R : OriginalRealization U) (a b : ℝ)
    (hreg : ∀x,R.function x∈Icc a b→¬IsCriticalPointAt nativeModel R.function x)
    (hBreg : ∀x,R.bottom_function x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function x)
    (hTreg : ∀x,R.top_function x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function x) :
    Nonempty (SmoothRegularFlow U R.function a b) := by
  obtain ⟨V,hV,hcompact,hrate,hbounds,htan,_hnonzero⟩ :=
    exists_actual_native_regular_slab_field U R.function R.bottom_function R.top_function
      R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline a b hreg hBreg hTreg
  have hcomplete := exists_capped_complete_solution_family U V hV htan hcompact
  obtain ⟨Φ,hzero,hcurve,hadd,hsm,hends,hstationary⟩ :=
    NativeRegularSlabProduct.exists_smooth_native_complete_family U V hcompact hcomplete
  refine ⟨⟨V,hV,hcompact,Φ,hzero,hcurve,hadd,hsm,
    fun x t => ⟨(hends x t).1,(hends x t).2.1⟩,hstationary,?_⟩⟩
  intro x t hx ht
  have h := native_integralCurve_slab_rate R.function R.data.smooth V hrate hbounds
    (hcurve x) t (by simpa only [hzero] using hx) (by simpa only [hzero] using ht)
  simpa only [hzero] using h.1

variable {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}

/-- Genuine product of a regular band using this same smooth complete flow.
Both directions are explicitly the flow at opposite signed height times. -/
def smoothFlowBandHomeomorph (B : SmoothRegularFlow U g a b)
    (hg : Continuous g) (hab : a≤b) :
    collar g a b ≃ₜ {x : CappedCylinder (U:Set P) // g x∈Icc a b} where
  toFun q := ⟨B.flow q.1.val (a-q.2.val),by
    have h := B.value q.1.val (a-q.2.val) (by rw [q.1.property]; exact ⟨le_rfl,hab⟩)
      (by rw [q.1.property]; simpa only [sub_sub_cancel] using q.2.property)
    rw [h,q.1.property,sub_sub_cancel]
    exact q.2.property⟩
  invFun z := (⟨B.flow z.val (g z.val-a),by
    have h := B.value z.val (g z.val-a) z.property (by
      rw [sub_sub_cancel]; exact ⟨le_rfl,hab⟩)
    rw [h,sub_sub_cancel]⟩,⟨g z.val,z.property⟩)
  left_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      change B.flow (B.flow q.1.val (a-q.2.val))
        (g (B.flow q.1.val (a-q.2.val))-a)=q.1.val
      have h := B.value q.1.val (a-q.2.val) (by rw [q.1.property]; exact ⟨le_rfl,hab⟩)
        (by rw [q.1.property]; simpa only [sub_sub_cancel] using q.2.property)
      rw [h,q.1.property,sub_sub_cancel,←B.add,show (q.2.val-a)+(a-q.2.val)=0 by ring,B.zero]
    · apply Subtype.ext
      exact (B.value q.1.val (a-q.2.val) (by rw [q.1.property]; exact ⟨le_rfl,hab⟩)
        (by rw [q.1.property]; simpa only [sub_sub_cancel] using q.2.property)).trans
        (by rw [q.1.property]; ring)
  right_inv z := by
    apply Subtype.ext
    change B.flow (B.flow z.val (g z.val-a)) (a-g z.val)=z.val
    rw [←B.add,show (a-g z.val)+(g z.val-a)=0 by ring,B.zero]
  continuous_toFun := by
    have hF := B.smooth.continuous
    exact (hF.comp (show Continuous (fun q : collar g a b =>
      (a-q.2.val,q.1.val)) by fun_prop)).subtype_mk _
  continuous_invFun := by
    have hF := B.smooth.continuous
    have hp : Continuous (fun z : {x : CappedCylinder (U:Set P) // g x∈Icc a b} =>
        B.flow z.val (g z.val-a)) :=
      hF.comp (show Continuous (fun z : {x : CappedCylinder (U:Set P) // g x∈Icc a b} =>
        (g z.val-a,z.val)) by fun_prop)
    exact (hp.subtype_mk _).prodMk ((hg.comp continuous_subtype_val).subtype_mk _)

/-- Package the displayed same-flow product for the already proved literal
slab restrictions. This is new actual product data, never an arbitrary old
TOP homeomorphism whose smoothness is being presumed. -/
def nativeCollarDataOfSmoothFlow (B : SmoothRegularFlow U g a b)
    (hg : Continuous g) (hab : a≤b) (hsub : IsCompact {x | g x≤b}) :
    NativeCollarData U g a b hab := by
  let C : ProductCollar g a b hab := {
    homeo := smoothFlowBandHomeomorph B hg hab
    face_value := by intro q; change B.flow q.val (a-a)=q.val; rw [sub_self,B.zero]
    level_value := by
      intro q
      change g (B.flow q.1.val (a-q.2.val))=q.2.val
      rw [B.value _ _ (by rw [q.1.property]; exact ⟨le_rfl,hab⟩)
        (by rw [q.1.property]; simpa only [sub_sub_cancel] using q.2.property),q.1.property]
      ring }
  let E := Classical.choice (exists_collar_attachment g a b hab C hg hsub)
  exact ⟨C,E,fun q => (B.ends q.1.val (a-q.2.val)).1,
    fun q => (B.ends q.1.val (a-q.2.val)).2⟩

end Poincare4D.ActualSmoothCutCollars
