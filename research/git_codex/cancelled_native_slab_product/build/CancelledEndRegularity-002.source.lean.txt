import CancelledNativeSlabTarget
import NativeCancelEndHeights

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelledEndRegularity
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFiniteDisjointCancelTargets CancelledNativeSlabTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

theorem original_bottom (D₀ : OriginalMorseData U g f₀ f₁) (x : P) :
    g (bottom (U:Set P) x)=f₀ x := by
  simpa [bottom] using D₀.bottom_form (D₀.bottom_in ⟨x,rfl⟩)

theorem original_top (D₀ : OriginalMorseData U g f₀ f₁) (x : U) :
    g (top (U:Set P) x)=f₁ x := by
  simpa [top,x.property] using D₀.top_form (D₀.top_in ⟨x,rfl⟩)

theorem original_smooth_five (D₀ : OriginalMorseData U g f₀ f₁) :
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g := by
  exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
    (I:=nativeModel) fiveCoordinates).mpr D₀.smooth

/-- Actual open-subtype inclusion followed by the original product projection. -/
theorem base_projection_smooth :
    ContMDiff nativeModel 𝓘(ℝ,Euclidean4) ∞
      (fun z : CappedCylinder (U:Set P) => z.val.1) := by
  change ContMDiff nativeModel 𝓘(ℝ,Euclidean4) ∞
    (fun z : CappedBoundary.cappedOpen U => z.val.1)
  exact contMDiff_fst.comp (contMDiff_subtype_val (I:=nativeModel)
    (U:=CappedBoundary.cappedOpen U))

set_option backward.isDefEq.respectTransparency false in
private theorem critical_curve_hasDerivAt_zero
    {Q : Type} [TopologicalSpace Q] [ChartedSpace Euclidean4 Q]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ Q]
    {f : Q→ℝ} (hf : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f)
    {γ : ℝ→Q} (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Euclidean4) ∞ γ)
    {p : Q} (hγ0 : γ 0=p) (hc : IsCriticalPointAt 𝓘(ℝ,Euclidean4) f p) :
    HasDerivAt (fun t=>f (γ t)) 0 0 := by
  have hc' : mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) f (γ 0)=0 := by
    rw [hγ0]
    exact hc
  have h := ((hf (γ 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
    ((hγ 0).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [hc',ContinuousLinearMap.zero_comp] at h
  have hfd : HasFDerivAt (fun t=>f (γ t)) (0 : ℝ→L[ℝ]ℝ) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.mp h
  rw [hasDerivAt_iff_hasFDerivAt]
  simpa using hfd

theorem bottom_band_regular (D₀ : OriginalMorseData U g f₀ f₁)
    {a b : ℝ} (data : RawCancelPair (U:=U) g a b)
    (x : P) (hx : f₀ x∈Icc a b) : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x := by
  let ψ := fun t : ℝ => data.F.flow t (bottom (U:Set P) x)
  let γ := fun t : ℝ => (ψ t).val.1
  have hψ : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ ψ :=
    data.F.native_smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Euclidean4) ∞ γ := base_projection_smooth.comp hψ
  have hγ0 : γ 0=x := by simp [γ,ψ,data.F.initial,bottom]
  have hlift (t : ℝ) : bottom (U:Set P) (γ t)=ψ t := by
    obtain ⟨y,hy⟩ := (data.F.ends (bottom (U:Set P) x) t).1.mpr ⟨x,rfl⟩
    apply Subtype.ext
    change ((ψ t).val.1,(0:unitInterval))=(ψ t).val
    change ((data.F.flow t (bottom (U:Set P) x)).val.1,0)=
      (data.F.flow t (bottom (U:Set P) x)).val
    rw [←hy]
    rfl
  have hfun : (fun t=>f₀ (γ t))=(fun t=>g (ψ t)) := by
    funext t
    rw [←original_bottom D₀ (γ t),hlift t]
  have hxg : g (bottom (U:Set P) x)∈Icc a b := by rw [original_bottom D₀ x]; exact hx
  have hr : dfV fiveModel g data.D.V (bottom (U:Set P) x)=-1 :=
    data.D.dfV_eq_neg_one_of_mem_unitRegion
      (NativeCancelPhysicalEnds.physical_end_mem_unitRegion data.D (Or.inl ⟨x,rfl⟩) hxg)
  have hn : HasDerivAt (fun t=>g (ψ t)) (-1) 0 := by
    simpa only [ψ,data.F.initial,hr] using
      data.F.hasDerivAt_f_flow (original_smooth_five D₀) (bottom (U:Set P) x) 0
  intro hc
  have hz := critical_curve_hasDerivAt_zero D₀.bottom_smooth hγ hγ0 hc
  rw [hfun] at hz
  have bad := hz.unique hn
  norm_num at bad

theorem top_band_regular (D₀ : OriginalMorseData U g f₀ f₁)
    {a b : ℝ} (data : RawCancelPair (U:=U) g a b)
    (x : U) (hx : f₁ x∈Icc a b) : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x := by
  let ψ := fun t : ℝ => data.F.flow t (top (U:Set P) x)
  have hbase (t : ℝ) : (ψ t).val.1∈U := by
    obtain ⟨y,hy⟩ := (data.F.ends (top (U:Set P) x) t).2.mpr ⟨x,rfl⟩
    change (data.F.flow t (top (U:Set P) x)).val.1∈U
    rw [←hy]
    exact y.property
  let γ : ℝ→U := fun t=>⟨(ψ t).val.1,hbase t⟩
  have hψ : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ ψ :=
    data.F.native_smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hγval : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Euclidean4) ∞ (Subtype.val ∘ γ) :=
    base_projection_smooth.comp hψ
  have hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Euclidean4) ∞ γ :=
    (ContMDiff.subtypeVal_comp_iff U γ).mp hγval
  have hγ0 : γ 0=x := by apply Subtype.ext; simp [γ,ψ,data.F.initial,top]
  have hlift (t : ℝ) : top (U:Set P) (γ t)=ψ t := by
    obtain ⟨y,hy⟩ := (data.F.ends (top (U:Set P) x) t).2.mpr ⟨x,rfl⟩
    apply Subtype.ext
    change ((ψ t).val.1,(1:unitInterval))=(ψ t).val
    change ((data.F.flow t (top (U:Set P) x)).val.1,1)=
      (data.F.flow t (top (U:Set P) x)).val
    rw [←hy]
    rfl
  have hfun : (fun t=>f₁ (γ t))=(fun t=>g (ψ t)) := by
    funext t
    rw [←original_top D₀ (γ t),hlift t]
  have hxg : g (top (U:Set P) x)∈Icc a b := by rw [original_top D₀ x]; exact hx
  have hr : dfV fiveModel g data.D.V (top (U:Set P) x)=-1 :=
    data.D.dfV_eq_neg_one_of_mem_unitRegion
      (NativeCancelPhysicalEnds.physical_end_mem_unitRegion data.D (Or.inr ⟨x,rfl⟩) hxg)
  have hn : HasDerivAt (fun t=>g (ψ t)) (-1) 0 := by
    simpa only [ψ,data.F.initial,hr] using
      data.F.hasDerivAt_f_flow (original_smooth_five D₀) (top (U:Set P) x) 0
  intro hc
  have hz := critical_curve_hasDerivAt_zero D₀.top_smooth hγ hγ0 hc
  rw [hfun] at hz
  have bad := hz.unique hn
  norm_num at bad

theorem nativeOriginalEndBandRegularTarget_holds :
    nativeOriginalEndBandRegularTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ a b data
  exact ⟨bottom_band_regular D₀ data,top_band_regular D₀ data⟩

end Poincare4D.NativeRelativeCriticalSwap.CancelledEndRegularity
