import ProductUniformLocalFlow

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Bundle Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Poincare4D.NativeSuspensionFlow
open ProperCobordism NativeFlow NativeComparisonTransport
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable (U:Opens P)

/-- Native uniqueness transfers the derived boundary invariance of the
local coordinate flow to every original product integral curve. -/
theorem product_integralCurveAt_eventually_boundary
    (Z:(z:CappedCylinder (U:Set P)×ℝ)→TangentSpace suspensionModel z)
    (hZ:ContMDiff suspensionModel suspensionModel.tangent ∞
      (fun z=>(⟨z,Z z⟩ : TangentBundle suspensionModel _)))
    (htan:∀z,z.1∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) →
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) z.1 (Z z).1 : ℝ)=0)
    {γ:ℝ→CappedCylinder (U:Set P)×ℝ} {t:ℝ}
    (hγ:IsMIntegralCurveAt γ Z t) (hp:suspensionModel.IsBoundaryPoint (γ t)) :
    ∀ᶠs in 𝓝 t,suspensionModel.IsBoundaryPoint (γ s) := by
  obtain ⟨O,hO,hpO,T,hT,Ψ,hi,hs,hd⟩ :=
    exists_product_boundary_joint_integralCurves U (γ t) hp Z hZ htan
  have h0 : (0:ℝ)∈Ioo (-T) T := ⟨by linarith,hT⟩
  have hδ : IsMIntegralCurveAt (Ψ (γ t)) Z 0 := by
    filter_upwards [Ioo_mem_nhds h0.1 h0.2] with s hs
    exact (hd (γ t) hpO s hs).1
  have hδt : IsMIntegralCurveAt (Ψ (γ t) ∘ (· + -t)) Z t := by
    simpa only [zero_sub,neg_neg] using hδ.comp_add (-t)
  have he := integralCurveAt_eventuallyEq
    (hZ.of_le (by simp : (1:WithTop ℕ∞)≤∞)).contMDiffAt hγ hδt
    (by simpa only [comp_apply,add_neg_cancel] using (hi (γ t) hpO).symm)
  have htime : ∀ᶠs in 𝓝 t,s + -t∈Ioo (-T) T :=
    (continuousAt_id.add continuousAt_const).eventually
      (by change Ioo (-T) T∈𝓝 (t + -t); simpa only [add_neg_cancel] using (Ioo_mem_nhds h0.1 h0.2))
  filter_upwards [he,htime] with s he hs
  rw [he]
  exact (hd (γ t) hpO (s + -t) hs).2 hp

omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [ChartedSpace Euclidean4 P] in
theorem product_bottom_iff_height (z:CappedCylinder (U:Set P)×ℝ) :
    z.1∈range (bottom (U:Set P)) ↔ (z.1.val.2:ℝ)=0 := by
  constructor
  · rintro ⟨x,hx⟩; rw [←hx]; rfl
  · intro h
    have hs:z.1.val.2=0 := Subtype.ext h
    exact ⟨z.1.val.1,Subtype.ext (Prod.ext rfl hs.symm)⟩

omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [ChartedSpace Euclidean4 P] in
theorem product_top_iff_height (z:CappedCylinder (U:Set P)×ℝ) :
    z.1∈range (top (U:Set P)) ↔ (z.1.val.2:ℝ)=1 := by
  constructor
  · rintro ⟨x,hx⟩; rw [←hx]; rfl
  · intro h
    have hs:z.1.val.2=1 := Subtype.ext h
    have hp:z.1.val.1∈U := z.1.property.resolve_left (by rw [hs]; exact lt_irrefl _)
    exact ⟨⟨z.1.val.1,hp⟩,Subtype.ext (Prod.ext rfl hs.symm)⟩

private theorem interval_mem_of_eventually_mem
    {X:Type*} [TopologicalSpace X] {γ:ℝ→X} {S:Set X} {a b t₀:ℝ}
    (hS:IsClosed S) (hc:ContinuousOn γ (Ioo a b))
    (hlocal:∀t∈Ioo a b,γ t∈S→∀ᶠs in 𝓝 t,γ s∈S)
    (ht₀:t₀∈Ioo a b) (hm:γ t₀∈S) : ∀t∈Ioo a b,γ t∈S := by
  let A := γ ⁻¹' S ∩ Ioo a b
  suffices hsub:Ioo a b⊆A from fun t ht=>(hsub ht).1
  apply isPreconnected_Ioo.subset_of_closure_inter_subset (s:=Ioo a b) (u:=A) _
    ⟨t₀,ht₀,hm,ht₀⟩
  · dsimp only [A]
    rw [inter_comm,←Subtype.image_preimage_val,inter_comm,←Subtype.image_preimage_val,
      image_subset_image_iff Subtype.val_injective]
    intro t ht
    rw [mem_preimage,←closure_subtype] at ht
    exact (hS.preimage (continuousOn_iff_continuous_domRestrict.mp hc)).closure_subset ht
  · rw [isOpen_iff_mem_nhds]
    intro t ht
    exact (hlocal t ht.2 ht.1).and (Ioo_mem_nhds ht.2.1 ht.2.2)

/-- Each original end is preserved separately, not just their union. The
boundary-preserving local flow and the two actual height values give local
end invariance; connected time intervals give both directions globally. -/
theorem product_integralCurveOn_end_iff
    (Z:(z:CappedCylinder (U:Set P)×ℝ)→TangentSpace suspensionModel z)
    (hZ:ContMDiff suspensionModel suspensionModel.tangent ∞
      (fun z=>(⟨z,Z z⟩ : TangentBundle suspensionModel _)))
    (htan:∀z,z.1∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) →
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) z.1 (Z z).1 : ℝ)=0)
    {γ:ℝ→CappedCylinder (U:Set P)×ℝ} {a b s t:ℝ}
    (hγ:IsMIntegralCurveOn γ Z (Ioo a b)) (hs:s∈Ioo a b) (ht:t∈Ioo a b) :
    ((γ s).1∈range (bottom (U:Set P)) ↔ (γ t).1∈range (bottom (U:Set P))) ∧
    ((γ s).1∈range (top (U:Set P)) ↔ (γ t).1∈range (top (U:Set P))) := by
  let H : CappedCylinder (U:Set P)×ℝ→ℝ := fun z=>(z.1.val.2:ℝ)
  have hH : Continuous H :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  have hboundary (z:CappedCylinder (U:Set P)×ℝ) :
      suspensionModel.IsBoundaryPoint z ↔ H z=0 ∨ H z=1 := by
    change z∈suspensionModel.boundary _ ↔ _
    rw [comparison_product_boundary U]
    simp only [mem_prod,mem_univ,and_true,mem_union,product_bottom_iff_height,product_top_iff_height]
    rfl
  have hlocal (v:ℝ) (hv:v∈Ioo a b) :
      (H (γ v)=0→∀ᶠu in 𝓝 v,H (γ u)=0) ∧
      (H (γ v)=1→∀ᶠu in 𝓝 v,H (γ u)=1) := by
    have hg := hγ.isMIntegralCurveAt (Ioo_mem_nhds hv.1 hv.2)
    have hc := hH.continuousAt.comp hg.continuousAt
    constructor
    · intro h0
      have hb := product_integralCurveAt_eventually_boundary U Z hZ htan hg
        ((hboundary _).mpr (Or.inl h0))
      have hl : ∀ᶠu in 𝓝 v,H (γ u)<1 := hc.eventually
        (isOpen_Iio.mem_nhds (show H (γ v)<1 by rw [h0]; norm_num))
      filter_upwards [hb,hl] with u hu hlu
      rcases (hboundary _).mp hu with hh | hh
      · exact hh
      · rw [hh] at hlu; exact (lt_irrefl _ hlu).elim
    · intro h1
      have hb := product_integralCurveAt_eventually_boundary U Z hZ htan hg
        ((hboundary _).mpr (Or.inr h1))
      have hl : ∀ᶠu in 𝓝 v,0<H (γ u) := hc.eventually
        (isOpen_Ioi.mem_nhds (show 0<H (γ v) by rw [h1]; norm_num))
      filter_upwards [hb,hl] with u hu hlu
      rcases (hboundary _).mp hu with hh | hh
      · rw [hh] at hlu; exact (lt_irrefl _ hlu).elim
      · exact hh
  have h0 (v:ℝ) (hv:v∈Ioo a b) (hh:H (γ v)=0) : ∀u∈Ioo a b,H (γ u)=0 :=
    interval_mem_of_eventually_mem (S:={z|H z=0})
    (isClosed_eq hH continuous_const) hγ.continuousOn (fun v hv=>(hlocal v hv).1) hv hh
  have h1 (v:ℝ) (hv:v∈Ioo a b) (hh:H (γ v)=1) : ∀u∈Ioo a b,H (γ u)=1 :=
    interval_mem_of_eventually_mem (S:={z|H z=1})
    (isClosed_eq hH continuous_const) hγ.continuousOn (fun v hv=>(hlocal v hv).2) hv hh
  simp only [product_bottom_iff_height,product_top_iff_height]
  exact ⟨⟨fun hh=>h0 s hs hh t ht,fun hh=>h0 t ht hh s hs⟩,
    ⟨fun hh=>h1 s hs hh t ht,fun hh=>h1 t ht hh s hs⟩⟩
end Poincare4D.NativeSuspensionFlow
