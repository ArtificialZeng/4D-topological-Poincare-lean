import ProductAmbientExtension
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric
open scoped Topology ContDiff
namespace Poincare4D.NativeSuspensionFlow

private theorem euclidean_eventually_eq
    (G:SuspensionHorizontal×ℝ→SuspensionHorizontal×ℝ) (hG:ContDiff ℝ 1 G)
    {γ δ:ℝ→SuspensionHorizontal×ℝ} {t₀:ℝ}
    (hγ:∀ᶠt in 𝓝 t₀,HasDerivAt γ (G (γ t)) t)
    (hδ:∀ᶠt in 𝓝 t₀,HasDerivAt δ (G (δ t)) t) (he:γ t₀=δ t₀) :
    γ =ᶠ[𝓝 t₀] δ := by
  obtain ⟨K,S,hS,hLip⟩:=hG.contDiffAt (x:=γ t₀) |>.exists_lipschitzOnWith
  have hcγ:ContinuousAt γ t₀ := (mem_of_mem_nhds hγ).continuousAt
  have hcδ:ContinuousAt δ t₀ := (mem_of_mem_nhds hδ).continuousAt
  exact ODE_solution_unique_of_eventually (v:=fun _=>G) (s:=fun _=>S)
    (.of_forall (fun _=>hLip)) (hγ.and (hcγ.eventually hS))
    (hδ.and (hcδ.eventually (he ▸ hS))) he

/-- Local hyperplane invariance comes from actual trace solutions and ODE
uniqueness; it is not a confinement assumption. -/
theorem ambient_curve_eventually_normal_zero
    (G:SuspensionHorizontal×ℝ→SuspensionHorizontal×ℝ) (hG:ContDiff ℝ 1 G)
    (hGn:∀q:SuspensionHorizontal×ℝ,q.2=0→(G q).2=0)
    {γ:ℝ→SuspensionHorizontal×ℝ} {t₀:ℝ}
    (hγ:∀ᶠt in 𝓝 t₀,HasDerivAt γ (G (γ t)) t) (hz:(γ t₀).2=0) :
    ∀ᶠt in 𝓝 t₀,(γ t).2=0 := by
  let H:SuspensionHorizontal→SuspensionHorizontal := fun x=>(G (x,0)).1
  have hH:ContDiff ℝ 1 H := (hG.comp (contDiff_id.prodMk contDiff_const)).fst
  obtain ⟨δ,hδ0,ε,hε,hδ⟩:=hH.contDiffAt (x:=(γ t₀).1)
    |>.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have hφ:∀ᶠt in 𝓝 t₀,HasDerivAt (fun s=>(δ s,(0:ℝ))) (G (δ t,0)) t := by
    filter_upwards [Ioo_mem_nhds (show t₀-ε<t₀ by linarith) (show t₀<t₀+ε by linarith)] with t ht
    exact ((hδ t ht).prodMk (hasDerivAt_const t (0:ℝ))).congr_deriv
      (Prod.ext rfl (hGn (δ t,0) rfl).symm)
  have he:γ t₀=(δ t₀,(0:ℝ)) := Prod.ext hδ0.symm hz
  filter_upwards [euclidean_eventually_eq G hG hγ hφ he] with t ht
  exact congrArg Prod.snd ht

theorem ambient_curve_normal_zero_on_interval
    (G:SuspensionHorizontal×ℝ→SuspensionHorizontal×ℝ) (hG:ContDiff ℝ 1 G)
    (hGn:∀q:SuspensionHorizontal×ℝ,q.2=0→(G q).2=0)
    {γ:ℝ→SuspensionHorizontal×ℝ} {a b t₀:ℝ}
    (hγ:∀t∈Ioo a b,HasDerivAt γ (G (γ t)) t)
    (ht₀:t₀∈Ioo a b) (hz:(γ t₀).2=0) : ∀t∈Ioo a b,(γ t).2=0 := by
  let s := {t:ℝ|(γ t).2=0}∩Ioo a b
  have hc:ContinuousOn γ (Ioo a b) := fun t ht=>(hγ t ht).continuousAt.continuousWithinAt
  suffices hsub:Ioo a b⊆s from fun t ht=>(hsub ht).1
  apply isPreconnected_Ioo.subset_of_closure_inter_subset (s:=Ioo a b) (u:=s) _
    ⟨t₀,ht₀,hz,ht₀⟩
  · dsimp only [s]
    rw [inter_comm,←Subtype.image_preimage_val,inter_comm,←Subtype.image_preimage_val,
      image_subset_image_iff Subtype.val_injective]
    intro t ht
    rw [mem_preimage,←closure_subtype] at ht
    exact (isClosed_eq ((continuousOn_iff_continuous_domRestrict.mp hc).snd)
      continuous_const).closure_subset ht
  · rw [isOpen_iff_mem_nhds]
    intro t ht
    have hn:=Ioo_mem_nhds ht.2.1 ht.2.2
    have hd:∀ᶠs in 𝓝 t,HasDerivAt γ (G (γ s)) s := by
      filter_upwards [hn] with s hs
      exact hγ s hs
    exact (ambient_curve_eventually_normal_zero G hG hGn hd ht.1).and hn

/-- A solution of the ACTUAL extended tangent field cannot cross either
side of the boundary hyperplane. Applied below to the produced local flow,
this proves confinement of every relative half-ball initial point. -/
theorem ambient_curve_stays_halfspace
    (G:SuspensionHorizontal×ℝ→SuspensionHorizontal×ℝ) (hG:ContDiff ℝ 1 G)
    (hGn:∀q:SuspensionHorizontal×ℝ,q.2=0→(G q).2=0)
    {γ:ℝ→SuspensionHorizontal×ℝ} {a b t₀:ℝ}
    (hγ:∀t∈Ioo a b,HasDerivAt γ (G (γ t)) t)
    (ht₀:t₀∈Ioo a b) (hz:0≤(γ t₀).2) : ∀t∈Ioo a b,0≤(γ t).2 := by
  intro t ht
  by_contra hn
  have hneg:(γ t).2<0 := lt_of_not_ge hn
  have hcγ:ContinuousOn γ (Ioo a b) := fun s hs=>(hγ s hs).continuousAt.continuousWithinAt
  have hc:ContinuousOn (fun s=>(γ s).2) (Ioo a b) :=
    continuous_snd.comp_continuousOn hcγ
  obtain ⟨u,hu,hu0⟩:=isPreconnected_Ioo.intermediate_value ht ht₀ hc ⟨hneg.le,hz⟩
  have he:=ambient_curve_normal_zero_on_interval G hG hGn hγ hu hu0 t ht
  exact (ne_of_lt hneg) he
end Poincare4D.NativeSuspensionFlow
