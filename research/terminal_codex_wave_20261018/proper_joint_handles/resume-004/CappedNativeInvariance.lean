import CappedNativeLocalFlow
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Poincare4D.NativeFlow

section Invariance
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
  {v : (x:M)→TangentSpace I x}

private theorem integralCurveAt_eventually_mem
    (hv : ContMDiff I I.tangent 1 (fun x=>(⟨x,v x⟩ : TangentBundle I M)))
    {S:Set M}
    (hlocal:∀x∈S,∃δ:ℝ→M,δ 0=x ∧ IsMIntegralCurveAt δ v 0 ∧ ∀t,δ t∈S)
    {γ:ℝ→M} {t:ℝ} (hγ:IsMIntegralCurveAt γ v t) (hmem:γ t∈S) :
    ∀ᶠs in 𝓝 t,γ s∈S := by
  obtain ⟨δ,hδ0,hδ,hδS⟩ := hlocal _ hmem
  have hδt : IsMIntegralCurveAt (δ ∘ (· + -t)) v t := by
    simpa only [zero_sub,neg_neg] using hδ.comp_add (-t)
  have heq := integralCurveAt_eventuallyEq hv.contMDiffAt hγ hδt
    (by simpa only [comp_apply,add_neg_cancel] using hδ0.symm)
  filter_upwards [heq] with s hs
  rw [hs]
  exact hδS _

private theorem integralCurveOn_Ioo_mem
    (hv : ContMDiff I I.tangent 1 (fun x=>(⟨x,v x⟩ : TangentBundle I M)))
    {S:Set M} (hS:IsClosed S)
    (hlocal:∀x∈S,∃δ:ℝ→M,δ 0=x ∧ IsMIntegralCurveAt δ v 0 ∧ ∀t,δ t∈S)
    {γ:ℝ→M} {a b t₀:ℝ} (hγ:IsMIntegralCurveOn γ v (Ioo a b))
    (ht₀:t₀∈Ioo a b) (hmem:γ t₀∈S) : ∀t∈Ioo a b,γ t∈S := by
  let s := γ ⁻¹' S ∩ Ioo a b
  suffices hsub:Ioo a b⊆s from fun t ht=>(hsub ht).1
  apply isPreconnected_Ioo.subset_of_closure_inter_subset (s:=Ioo a b) (u:=s) _
    ⟨t₀,ht₀,hmem,ht₀⟩
  · dsimp only [s]
    rw [inter_comm,←Subtype.image_preimage_val,inter_comm,←Subtype.image_preimage_val,
      image_subset_image_iff Subtype.val_injective]
    intro t ht
    rw [mem_preimage,←closure_subtype] at ht
    exact (hS.preimage (continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn)).closure_subset ht
  · rw [isOpen_iff_mem_nhds]
    intro t ht
    have hn := Ioo_mem_nhds ht.2.1 ht.2.2
    exact (integralCurveAt_eventually_mem hv hlocal (hγ.isMIntegralCurveAt hn) ht.1).and hn
end Invariance

open ProperCobordism BoundaryCompatibleSeed
variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [ChartedSpace Euclidean4 P] in
private theorem bottom_eq_zero :
    range (bottom (U:Set P))={z:CappedCylinder (U:Set P)|z.val.2=0} := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩; rfl
  · intro h
    exact ⟨z.val.1,Subtype.ext (Prod.ext rfl h.symm)⟩

omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [ChartedSpace Euclidean4 P] in
private theorem top_eq_one :
    range (top (U:Set P))={z:CappedCylinder (U:Set P)|z.val.2=1} := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩; rfl
  · intro h
    have hp:z.val.1∈U := z.property.resolve_left (by rw [h]; exact lt_irrefl _)
    exact ⟨⟨z.val.1,hp⟩,Subtype.ext (Prod.ext rfl h.symm)⟩

/-- Every native integral curve preserves membership in each ORIGINAL end
throughout a connected open time interval, in both directions. -/
theorem capped_integralCurveOn_end_iff
    (V : (z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)))
    (htan:TangentToEnds U V)
    {γ:ℝ→CappedCylinder (U:Set P)} {a b s t:ℝ}
    (hγ:IsMIntegralCurveOn γ V (Ioo a b)) (hs:s∈Ioo a b) (ht:t∈Ioo a b) :
    (γ s∈range (bottom (U:Set P)) ↔ γ t∈range (bottom (U:Set P))) ∧
    (γ s∈range (top (U:Set P)) ↔ γ t∈range (top (U:Set P))) := by
  have hv1 := hV.of_le (by simp : (1:WithTop ℕ∞)≤∞)
  have hB : IsClosed (range (bottom (U:Set P))) := by
    rw [bottom_eq_zero]
    exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hT : IsClosed (range (top (U:Set P))) := by
    rw [top_eq_one]
    exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hlocalB : ∀x∈range (bottom (U:Set P)),∃δ:ℝ→CappedCylinder (U:Set P),
      δ 0=x ∧ IsMIntegralCurveAt δ V 0 ∧ ∀t,δ t∈range (bottom (U:Set P)) := by
    rintro _ ⟨p,rfl⟩
    exact exists_bottom_integralCurveAt U V hV htan p
  have hlocalT : ∀x∈range (top (U:Set P)),∃δ:ℝ→CappedCylinder (U:Set P),
      δ 0=x ∧ IsMIntegralCurveAt δ V 0 ∧ ∀t,δ t∈range (top (U:Set P)) := by
    rintro _ ⟨p,rfl⟩
    exact exists_top_integralCurveAt U V hV htan p
  exact ⟨⟨fun hx=>integralCurveOn_Ioo_mem hv1 hB hlocalB hγ hs hx t ht,
    fun hx=>integralCurveOn_Ioo_mem hv1 hB hlocalB hγ ht hx s hs⟩,
    ⟨fun hx=>integralCurveOn_Ioo_mem hv1 hT hlocalT hγ hs hx t ht,
    fun hx=>integralCurveOn_Ioo_mem hv1 hT hlocalT hγ ht hx s hs⟩⟩

/-- No native trajectory enters or leaves the interior by crossing either
original end. This is a consequence of actual end curves and uniqueness. -/
theorem capped_integralCurveOn_interior_iff
    (V : (z:CappedCylinder (U:Set P))→TangentSpace ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) z)
    (hV : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).tangent) ∞
      (fun z=>(⟨z,V z⟩ : TangentBundle ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) _)))
    (htan:TangentToEnds U V)
    {γ:ℝ→CappedCylinder (U:Set P)} {a b s t:ℝ}
    (hγ:IsMIntegralCurveOn γ V (Ioo a b)) (hs:s∈Ioo a b) (ht:t∈Ioo a b) :
    ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint (γ s) ↔
      ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint (γ t) := by
  let J := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  rw [J.isInteriorPoint_iff_not_isBoundaryPoint,J.isInteriorPoint_iff_not_isBoundaryPoint]
  have he:=capped_integralCurveOn_end_iff U V hV htan hγ hs ht
  have hb : J.IsBoundaryPoint (γ s) ↔ J.IsBoundaryPoint (γ t) := by
    change γ s∈J.boundary _ ↔ γ t∈J.boundary _
    rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4)]
    exact or_congr he.1 he.2
  exact not_congr hb
end Poincare4D.NativeFlow
