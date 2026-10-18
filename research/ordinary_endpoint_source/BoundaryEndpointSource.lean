import OrdinaryEndpointSource
import PlanarArcStrip

/-! Genuine source coordinates straighten an actual regular lifted boundary
curve. The global Euclidean parametrization is then constructed in this same
marked chart, not supplied as an endpoint hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CoreReembedding.BoundaryEndpointSource
open Set Filter Metric Topology Function CleanArcRealization
open ActualArcCassonTransport ActualArcDiskClearing OrdinaryEndpointSource
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N]
  [ChartedSpace H N] {I : ModelWithCorners ℝ Plane H}

private theorem real_fderiv_injective {F : ℝ → Plane}
    (h : IsDiffImmersionAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Plane) F 0) :
    Function.Injective (fderiv ℝ F 0) := by
  have hi := h.mfderiv_injective
  rw [mfderiv_eq_fderiv] at hi
  intro u v huv
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm.injective
  apply hi
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F 0)).symm
      (fderiv ℝ F 0 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm u))) =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F 0)).symm
      (fderiv ℝ F 0 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm v)))
  simp only [ContinuousLinearEquiv.apply_symm_apply,huv]

/-- A true regular lifted curve determines actual real-axis source
coordinates, inside any prescribed centered source chart. -/
theorem exists_axis_chart
    (c : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (γ : ℝ → N) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (hγimm : IsDiffImmersionAt 𝓘(ℝ,ℝ) I γ 0)
    (hγc : γ 0∈c.source) (hcγ : c (γ 0)=0) :
    ∃ b : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞,
      γ 0∈b.source ∧ b (γ 0)=0 ∧ b.source⊆c.source ∧
      (0 : Plane)∈b.target ∧
      (fun u : ℝ => b.symm (u : Plane))=ᶠ[𝓝 0] γ := by
  let O : Set Plane := {z | γ z.re∈c.source}
  have hO : IsOpen O := c.open_source.preimage (hγ.continuous.comp Complex.continuous_re)
  have h0O : (0 : Plane)∈O := by simpa [O] using hγc
  let F : Plane → FourSpace := fun z => (c (γ z.re),0)
  have hF : ContDiffOn ℝ ∞ F O := by
    have hγre : ContMDiff 𝓘(ℝ,Plane) I ∞ (fun z : Plane => γ z.re) :=
      hγ.comp Complex.reCLM.contDiff.contMDiff
    have hc : ContMDiffOn 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ (fun z : Plane => c (γ z.re)) O :=
      c.contMDiffOn.comp hγre.contMDiffOn (fun _ hz => hz)
    exact hc.contDiffOn.prodMk contDiffOn_const
  obtain ⟨δ,hδ,hδO,F₀,hF₀,hcomp,hlocal,hnear⟩ :=
    exists_smooth_germ_extension hO h0O hF
  let η : ℝ → Plane := fun u => (F₀ (u : Plane)).1
  have hη : ContDiff ℝ ∞ η := hF₀.fst.comp Complex.ofRealCLM.contDiff
  have hηnear : η=ᶠ[𝓝 0] (fun u => c (γ u)) := by
    have hh := hnear.comp_tendsto (Complex.continuous_ofReal.continuousAt (x := 0))
    filter_upwards [hh] with u hu
    exact congrArg Prod.fst hu
  have hη0 : η 0=0 := hηnear.self_of_nhds.trans hcγ
  have hrawimm : IsDiffImmersionAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Plane) (fun u => c (γ u)) 0 :=
    hγimm.comp_isLocalDiffeomorphAt_right (c.isLocalDiffeomorphAt _ _ _ hγc) (by simp)
  have hηimm := hrawimm.congr hηnear
  have hηderiv : deriv η 0≠0 := by
    intro he
    have hh := real_fderiv_injective hηimm (a₁ := 1) (a₂ := 0)
    have heq : (fderiv ℝ η 0) 1=(fderiv ℝ η 0) 0 := by
      simpa only [fderiv_apply_one_eq_deriv,map_zero] using he
    exact one_ne_zero (hh heq)
  obtain ⟨q,hq0,hq⟩ := isLocalDiffeomorphAt_strip_axis hη hηderiv
  have hqzero : (0 : Plane)∈q.source := by simpa only [Complex.ofReal_zero] using hq0
  have hq00 : q (0 : Plane)=0 := by
    exact (hq hqzero).symm.trans (by simpa [strip] using hη0)
  have hqt : (0 : Plane)∈q.target := hq00 ▸ q.map_source hqzero
  have hqi0 : q.symm (0 : Plane)=0 := by
    have hh := q.left_inv hqzero
    rw [hq00] at hh
    exact hh
  let b := c.trans q.symm
  have hγb : γ 0∈b.source := by
    refine ⟨hγc,?_⟩
    change c (γ 0)∈q.target
    rw [hcγ]
    exact hqt
  have hb0 : b (γ 0)=0 := by change q.symm (c (γ 0))=0; rw [hcγ,hqi0]
  refine ⟨b,hγb,hb0,(fun y hy => hy.1),hb0 ▸ b.map_source hγb,?_⟩
  have hγsrc : ∀ᶠ u : ℝ in 𝓝 0,γ u∈c.source :=
    hγ.continuous.continuousAt (c.open_source.mem_nhds hγc)
  have hqsrc : ∀ᶠ u : ℝ in 𝓝 0,(u : Plane)∈q.source :=
    Complex.continuous_ofReal.continuousAt (q.open_source.mem_nhds hqzero)
  filter_upwards [hηnear,hγsrc,hqsrc] with u hu hγu hqu
  change c.symm (q (u : Plane))=γ u
  rw [← hq hqu,strip_axis,hu]
  exact c.left_inv hγu

/-- The actual boundary lift supplies the real-axis marking of a true
source chart and of the genuine global smooth endpoint parametrization. -/
theorem exists_boundary_endpoint_source
    [I.Boundaryless] [IsManifold I ∞ N]
    (f : N → FourSpace) (hf : ContMDiff I 𝓘(ℝ,FourSpace) ∞ f)
    (himm : ∀ y,IsDiffImmersionAt I 𝓘(ℝ,FourSpace) f y)
    (γ : ℝ → N) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (hγimm : IsDiffImmersionAt 𝓘(ℝ,ℝ) I γ 0)
    (U : Set N) (hU : IsOpen U) (hγU : γ 0∈U) :
    ∃ a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞,
      γ 0∈a.source ∧ a (γ 0)=0 ∧ a.source⊆U ∧ (0 : Plane)∈a.target ∧
      (fun u : ℝ => a.symm (u : Plane))=ᶠ[𝓝 0] γ ∧
    ∃ f₁ : Plane → FourSpace,ContDiff ℝ ∞ f₁ ∧ HasCompactSupport f₁ ∧
      f₁ 0=f (γ 0) ∧ (∀ y∈a.source,f y=f₁ (a y)) ∧
      Function.Injective (fderiv ℝ f₁ 0) ∧
      (fun u : ℝ => f₁ (u : Plane))=ᶠ[𝓝 0] (fun u => f (γ u)) := by
  let c₀ := DifferentialGeometry.PartialDiffeomorph.extChartAt I ∞ (γ 0)
  have hγ₀ : γ 0∈c₀.source := mem_extChartAt_source (I := I) (γ 0)
  let c := restrictSourceOpen (centered c₀ (γ 0)) U hU
  have hγc : γ 0∈c.source := ⟨hγ₀,hγU⟩
  have hcγ : c (γ 0)=0 := centered_self c₀ (γ 0)
  obtain ⟨b,hγb,hb0,hbc,hbt,hbaxis⟩ := exists_axis_chart c γ hγ hγimm hγc hcγ
  obtain ⟨a,hγa,ha0,hab,haeq,haieq,hat,f₁,hf₁,hcomp,hf10,hformula,hreg⟩ :=
    exists_parametrization_in_given_chart b (γ 0) hγb hb0 f hf (himm (γ 0))
  have haaxis : (fun u : ℝ => a.symm (u : Plane))=ᶠ[𝓝 0] γ := by
    simpa only [haieq] using hbaxis
  refine ⟨a,hγa,ha0,(fun y hy => (hbc (hab hy)).2),hat,haaxis,
    f₁,hf₁,hcomp,hf10,hformula,hreg,?_⟩
  have hatnear : ∀ᶠ u : ℝ in 𝓝 0,(u : Plane)∈a.target :=
    Complex.continuous_ofReal.continuousAt (a.open_target.mem_nhds hat)
  filter_upwards [haaxis,hatnear] with u hu hut
  calc
    f₁ (u : Plane)=f₁ (a (a.symm (u : Plane))) := congrArg f₁ (a.right_inv hut).symm
    _=f (a.symm (u : Plane)) := (hformula _ (a.map_target hut)).symm
    _=f (γ u) := congrArg f hu

end Poincare4D.CoreReembedding.BoundaryEndpointSource
