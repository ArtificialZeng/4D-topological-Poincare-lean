import ActualNativePairCutoff

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
  {f₀:P→ℝ} {f₁:U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
open CountableMorseSupplier ActualNativeCriticalValueShift

/-- A genuine LARGE original-native two-critical-point rearrangement. The
Sard twist, relative GP, actual complete flows, invariant cutoff and large
monotone height change are all produced internally; only the explicit old
chart scale conditions remain for the following original-window selector. -/
theorem exists_native_pair_large_swap
    (D₀:OriginalMorseData U g f₀ f₁)
    {D:GradientLikeStrip fiveModel g a b crit} (F:RelativeGradientFlow D)
    (hcrit:∀x,x∈crit↔g x∈Ioo a b∧IsCriticalPointAt nativeModel g x)
    (htan:NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint:∀p hp x,x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'→
      nativeModel.IsInteriorPoint x)
    {p q:CappedCylinder (U:Set P)} (hp:p∈crit) (hq:q∈crit) (hpq:p≠q)
    (hpair:∀x∈crit,x=p∨x=q)
    (hidx:morseIndex nativeModel g q<morseIndex nativeModel g p)
    {ε c:ℝ} (hε:0<ε)
    (hr₀p:(D.chart p hp).r₀^2<2*ε) (hr₀q:(D.chart q hq).r₀^2<2*ε)
    (hrmp:24*ε<D.rm p hp^2) (hrmq:4*ε<D.rm q hq^2)
    (hc:g p+8*ε<c) (hcq:c<g q-ε) :
    ∃ (g':CappedCylinder (U:Set P)→ℝ) (D':OriginalMorseData U g' f₀ f₁)
      (K:Set (CappedCylinder (U:Set P))),
      IsCompact K ∧ K⊆g ⁻¹' Ioo a b ∧ (∀x∈K,nativeModel.IsInteriorPoint x) ∧
      EqOn g' g Kᶜ ∧ ModifiedWithin g a b g' ∧
      (∀x,IsCriticalPointAt nativeModel g' x↔IsCriticalPointAt nativeModel g x) ∧
      (∀x,IsCriticalPointAt nativeModel g x→morseIndex nativeModel g' x=morseIndex nativeModel g x) ∧
      g' p=g p ∧ g' q<g p ∧ g' q∈Ioo a b ∧
      (∀x,IsCriticalPointAt nativeModel g x→x≠q→g' x=g x) ∧
      D'.neighborhood=D₀.neighborhood ∧
      D'.bottom_neighborhood=D₀.bottom_neighborhood\K ∧
      D'.top_neighborhood=D₀.top_neighborhood\K := by
  obtain ⟨Ds,μ,hμ,hμ01,hμV,hμ0,hμ1,hμB⟩ :=
    exists_native_pair_trajectory_cutoff D₀ F hcrit htan hint hp hq hpq hpair hidx
      hε hr₀p hr₀q hrmp hrmq hc hcq
  have hpa := (D.f_mem_Ioo p hp).1
  have hqb := (D.f_mem_Ioo q hq).2
  have hμp : ∀ᶠ x in 𝓝 p,μ x=0 := by
    filter_upwards [(Ds.isOpen_smallBall p hp).mem_nhds (Ds.p_mem_smallBall p hp)] with y hy
    exact hμ0 y hy
  have hμq : ∀ᶠ x in 𝓝 q,μ x=1 := by
    filter_upwards [(Ds.isOpen_smallBall q hq).mem_nhds (Ds.p_mem_smallBall q hq)] with y hy
    exact hμ1 y hy
  let a₃:ℝ := (a+g p)/2
  let b₃:ℝ := (g q+b)/2
  let y₀:ℝ := (a₃+g p)/2
  have h₃:a<a₃∧b₃<b := by dsimp [a₃,b₃];constructor <;> linarith
  have ha₃p:a₃<g p := by dsimp [a₃];linarith
  have hqb₃:g q<b₃ := by dsimp [b₃];linarith
  have hy₀a:a₃<y₀ := by dsimp [y₀];linarith
  have hy₀p:y₀<g p := by dsimp [y₀];linarith
  obtain ⟨ρ,hρ,hρ',_,hρid,hρmaps₃,hρq,hρtrans⟩ :=
    MonotoneShift.exists_monotoneShift (c₀:=a₃) (x₀:=g q) (y₀:=y₀) (c₁:=b₃)
      ⟨by linarith,hqb₃⟩ ⟨hy₀a,by linarith⟩
  have hρmaps:MapsTo ρ (Ioo a b) (Ioo a b) := by
    intro t ht
    by_cases ht':t∈Ioo a₃ b₃
    · exact ⟨h₃.1.trans (hρmaps₃ ht').1,(hρmaps₃ ht').2.trans h₃.2⟩
    · rw [hρid t ht'];exact ht
  let g':=Rearrange.rearranged g μ ρ
  have hshape:∀x,LocalShiftShape (I:=nativeModel) g g' (y₀-g q) x :=
    native_two_point_rearrangement_shape D₀ (D:=Ds) hcrit hpair hμ hμ01 hμV hμp hμq
      hρ hρ' hρid h₃ hρtrans
  have hg5:ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g := by
    have heq:g ∘ (modelChange U).symm=g := rfl
    simpa only [heq] using D₀.smooth.comp (modelChange U).symm.contMDiff
  have hg'5:ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g' :=
    Rearrange.contMDiff_rearranged hg5 hμ hρ hρid h₃
  have hg'n:ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g' := by
    have heq:g' ∘ modelChange U=g' := rfl
    simpa only [heq] using hg'5.comp (modelChange U).contMDiff
  let K:=tsupport (fun x=>g' x-g x)
  obtain ⟨hK,hKsub,hKi,heq⟩ := native_rearrangement_compact_interior_support D₀ hμB hρid h₃
  let D':OriginalMorseData U g' f₀ f₁ := originalMorseDataOfLocalShift D₀ hK hKi heq hg'n hshape
  have hgp:g' p=g p := by simp only [g',Rearrange.rearranged_apply,hμp.self_of_nhds,zero_mul,add_zero]
  have hgq:g' q=y₀ := by
    simp only [g',Rearrange.rearranged_apply,hμq.self_of_nhds,one_mul,add_sub_cancel,hρq]
  refine ⟨g',D',K,hK,?_,hKi,heq,Rearrange.modifiedWithin_rearranged hμ01 hρid h₃ hρmaps,
    fun x=>(hshape x).critical_iff D₀.smooth,fun x hx=>(hshape x).index_eq hx,
    hgp,by rw [hgq];exact hy₀p,?_,?_,rfl,rfl,rfl⟩
  · intro x hx;have h:=hKsub hx;exact ⟨h₃.1.trans_le h.1,h.2.trans_lt h₃.2⟩
  · rw [hgq];exact ⟨h₃.1.trans hy₀a,by linarith⟩
  · intro x hcx hxq
    by_cases hxg:g x∈Ioo a b
    · rcases hpair x ((hcrit x).mpr ⟨hxg,hcx⟩) with rfl|rfl
      · exact hgp
      · exact (hxq rfl).elim
    · exact Rearrange.rearranged_eq_of_notMem hρid (fun hx=>hxg ⟨h₃.1.trans hx.1,hx.2.trans h₃.2⟩)

end Poincare4D.NativeRelativeCriticalSwap
