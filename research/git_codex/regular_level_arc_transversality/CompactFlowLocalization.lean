import SupportedRegularField
import ScalarRegularValues
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold Topology Filter
open scoped Manifold ContDiff
namespace Poincare4D.RegularLevelArcTransversality
open DifferentialGeometry.Analysis.ODE

variable {M:Type} [TopologicalSpace M]

/-- Uniform genuine localization: if a small-time image meets the original
level, the WHOLE small-time trajectory lies in the normalized-field region.
This is derived from compactness and joint continuity, never assumed safety. -/
theorem exists_uniform_level_flow_localization
    (Φ:M→ℝ→M)(hΦ:Continuous (fun p:ℝ×M=>Φ p.2 p.1))
    (hzero:∀x:M,Φ x 0=x)(f:M→ℝ)(hf:Continuous f)
    (γ:ℝ→M)(hγ:Continuous γ)(a:ℝ){O:Set M}(hO:IsOpen O)
    (hcross:∀t∈Icc (0:ℝ) 1,f (γ t)=a → γ t∈O) :
    ∃δ:ℝ,0<δ ∧ ∀s u:ℝ,|s|<δ → |u|<δ → ∀t∈Icc (0:ℝ) 1,
      f (Φ (γ t) s)=a → Φ (γ t) u∈O := by
  have hc₁ : Continuous (fun z:(ℝ×ℝ)×ℝ=>Φ (γ z.2) z.1.1) :=
    hΦ.comp (continuous_fst.fst.prodMk (hγ.comp continuous_snd))
  have hc₂ : Continuous (fun z:(ℝ×ℝ)×ℝ=>Φ (γ z.2) z.1.2) :=
    hΦ.comp (continuous_fst.snd.prodMk (hγ.comp continuous_snd))
  let S : Set ((ℝ×ℝ)×ℝ) := {z|f (Φ (γ z.2) z.1.1)≠a ∨ Φ (γ z.2) z.1.2∈O}
  have hS : IsOpen S :=
    (isClosed_eq (hf.comp hc₁) continuous_const).isOpen_compl.union (hO.preimage hc₂)
  have hbase (t:ℝ)(ht:t∈Icc (0:ℝ) 1) : ((0,0),t)∈S := by
    by_cases hft:f (γ t)=a
    · exact Or.inr (by simpa only [hzero] using hcross t ht hft)
    · exact Or.inl (by simpa only [hzero] using hft)
  have he : ∀ᶠq:ℝ×ℝ in 𝓝 (0,0),∀t∈Icc (0:ℝ) 1,(q,t)∈S :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (fun t ht=>hS.mem_nhds (hbase t ht))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ,hδ,?_⟩
  intro s u hs hu t ht hft
  have hp : (s,u)∈Metric.ball (0,0) δ := by
    simpa [Metric.mem_ball,dist_eq_norm,Prod.norm_def,Real.norm_eq_abs,max_lt_iff] using And.intro hs hu
  rcases hball hp t ht with hn|hg
  · exact (hn hft).elim
  · exact hg

variable [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ,Euclidean4) ∞ M]
local notation "I4" => 𝓘(ℝ,Euclidean4)
local notation "I1" => 𝓘(ℝ,ℝ)

/-- A genuine scalar height identity on a neighborhood of the actual source
parameter. All intervening trajectories are derived inside O by compactness. -/
theorem height_add_time_germ
    (Φ:M→ℝ→M)(hΦ:Continuous (fun p:ℝ×M=>Φ p.2 p.1))
    (hzero:∀x:M,Φ x 0=x)(f:M→ℝ)(hf:ContMDiff I4 I1 ∞ f)
    (V:(x:M)→TangentSpace I4 x)(hcurve:∀x:M,IsMIntegralCurve (Φ x) V)
    (γ:ℝ→M)(hγ:Continuous γ){O:Set M}(hO:IsOpen O)
    (hdf:∀x∈O,(mfderiv I4 I1 f x) (V x)=1)
    {δ t τ:ℝ}(hδ:0<δ)(hτ:|τ|<δ)
    (hinside:∀u∈Icc (-δ) δ,Φ (γ t) u∈O) :
    (fun r=>f (Φ (γ r) τ)) =ᶠ[𝓝 t] (fun r=>f (γ r)+τ) := by
  have hc : Continuous (fun z:ℝ×ℝ=>Φ (γ z.1) z.2) :=
    hΦ.comp (continuous_snd.prodMk (hγ.comp continuous_fst))
  have he : ∀ᶠr in 𝓝 t,∀u∈Icc (-δ) δ,Φ (γ r) u∈O :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (fun u hu=>(hO.preimage hc).mem_nhds (hinside u hu))
  filter_upwards [he] with r hr
  have hd (u:ℝ)(hu:u∈Ioo (-δ) δ) :
      HasDerivAt (fun v=>f (Φ (γ r) v)) 1 u := by
    have h := hasDerivAt_df_comp_integralCurve (I:=I4) f hf V (hcurve (γ r)) u
    change HasDerivAt (fun v=>f (Φ (γ r) v))
      ((mfderiv I4 I1 f (Φ (γ r) u)) (V (Φ (γ r) u))) u at h
    rw [hdf _ (hr u ⟨hu.1.le,hu.2.le⟩)] at h
    exact h
  have hg (u:ℝ) : HasDerivAt (fun v=>f (γ r)+v) 1 u := by
    exact (hasDerivAt_id u).const_add (f (γ r))
  have h0 : (0:ℝ)∈Ioo (-δ) δ := ⟨by linarith,hδ⟩
  have heq := isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (-δ) δ).isPreconnected
    (fun u hu=>(hd u hu).differentiableAt.differentiableWithinAt)
    (fun u _=>(hg u).differentiableAt.differentiableWithinAt)
    (fun u hu=>(hd u hu).deriv.trans (hg u).deriv.symm)
    h0 (by simp only [hzero,add_zero])
  exact heq (abs_lt.mp hτ)

/-- Actual compactly supported ambient perturbation of the SAME original
curve to be transverse to the SAME original regular height level. No field,
flow, perturbation or transversality certificate is a final input. -/
theorem exists_supported_regular_level_arc_transversality
    [T2Space M] [SigmaCompactSpace M]
    {f:M→ℝ}(hf:ContMDiff I4 I1 ∞ f)(a:ℝ)
    (ha:∀x:M,f x=a → mfderiv I4 I1 f x≠0)
    (γ:ℝ→M)(hγ:ContMDiff I1 I4 ∞ γ)
    (_hreg:∀t∈Icc (0:ℝ) 1,mfderiv I1 I4 γ t (1:ℝ)≠0)
    (_hinj:InjOn γ (Icc (0:ℝ) 1))
    {D:Set M}(hD:IsOpen D)(hγD:∀t∈Icc (0:ℝ) 1,γ t∈D)
    (h0:f (γ 0)≠a)(h1:f (γ 1)≠a) :
    ∃F:Diffeomorph I4 I4 M M ∞,∃K:Set M,IsCompact K ∧ K⊆D ∧
      (∀x∉K,F x=x) ∧ (∀x∉K,F.symm x=x) ∧
      F (γ 0)=γ 0 ∧ F (γ 1)=γ 1 ∧
      ∀t∈Icc (0:ℝ) 1,f (F (γ t))=a →
        deriv (fun s=>f (F (γ s))) t≠0 := by
  obtain ⟨O,hO,hcross,V,hV,hcompact,hsupp,hend0,hend1,hdf⟩ :=
    exists_arc_level_supported_field hf a ha γ hγ.continuous hD hγD h0 h1
  let hc := exists_globalIntegralCurve_of_compactSupport V hV hcompact
  let Φ : M→ℝ→M := curveAt V hc
  have hΦ : Continuous (fun p:ℝ×M=>Φ p.2 p.1) :=
    (contMDiff_globalFlow_joint_of_compactSupport V hV hcompact).continuous
  have hzero (x:M) : Φ x 0=x := curveAt_zero V hc x
  have hcurve (x:M) : IsMIntegralCurve (Φ x) V := curveAt_integralCurve V hc x
  obtain ⟨δ,hδ,hloc⟩ := exists_uniform_level_flow_localization
    Φ hΦ hzero f hf.continuous γ hγ.continuous a hO hcross
  have hscalar : ContDiff ℝ ∞ (fun t=>f (γ t)) := (hf.comp hγ).contDiff
  obtain ⟨b,hba,hb⟩ := exists_close_scalar_regular_value
    (hscalar.differentiable (by simp)) a (by positivity:0<δ/2)
  let τ : ℝ := a-b
  have hτ : |τ|<δ/2 := by simpa only [τ,abs_sub_comm] using hba
  have hτδ : |τ|<δ := hτ.trans (by linarith)
  obtain ⟨F,hF,hFinv⟩ := globalFlow_diffeomorph_of_complete V hV hc τ
  have hfixed (x:M)(hx:x∉tsupport V)(s:ℝ) : Φ x s=x :=
    curveAt_eq_self_of_not_mem_tsupport V hV hc hx s
  refine ⟨F,tsupport V,hcompact,hsupp,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (hF x).trans (hfixed x hx τ)
  · intro x hx
    exact (hFinv x).trans (hfixed x hx (-τ))
  · exact (hF (γ 0)).trans (hfixed (γ 0) hend0 τ)
  · exact (hF (γ 1)).trans (hfixed (γ 1) hend1 τ)
  · intro t ht hft
    have hft' : f (Φ (γ t) τ)=a := (congrArg f (hF (γ t))).symm.trans hft
    have hinside (u:ℝ)(hu:u∈Icc (-(δ/2)) (δ/2)) : Φ (γ t) u∈O := by
      have huδ : |u|<δ := (abs_le.mpr hu).trans_lt (by linarith)
      exact hloc τ u hτδ huδ t ht hft'
    have hgerm := height_add_time_germ Φ hΦ hzero f hf V hcurve γ hγ.continuous
      hO hdf (by positivity:0<δ/2) hτ hinside
    have hat : f (γ t)=b := by
      have hh := hgerm.eq_of_nhds
      rw [hft'] at hh
      dsimp only [τ] at hh
      linarith
    have hFcurve : (fun s=>f (F (γ s)))=(fun s=>f (Φ (γ s) τ)) :=
      funext (fun s=>congrArg f (hF (γ s)))
    rw [hFcurve,hgerm.deriv_eq,deriv_add_const]
    exact hb t hat

end Poincare4D.RegularLevelArcTransversality
