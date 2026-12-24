import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuideTube5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_EndpointSchur5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Every transverse regular endpoint chart pulls back along the sheet-adapted
guide tube to a genuine Euclidean cap chart. Transversality to the vertical
sheet gives an invertible horizontal tangential block (not just full
regularity). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped Topology Manifold ContDiff BigOperators
open Set Metric Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
namespace Poincare4DModern.Outer

lemma step3_guideVertical_deriv (x : Euc4) :
    HasFDerivAt (fun v : Euc 2 => x+euc4IncR_A6 v) euc4IncR_A6 0 :=
  euc4IncR_A6.hasFDerivAt.const_add x

/-- Pull the actual endpoint framing back through the guide chart.
The local cap map remains injective on a positive ball, and transversality
to the guide sheet implies bijectivity of its horizontal derivative block. -/
theorem exists_step3_endpointChart_pullback
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {U : Set Euc4} (hU : IsOpen U)
    (E : Euc4 → M) (inv : M → Euc4)
    (hE : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E)
    (hV : IsOpen (E '' U))
    (hInv : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ inv (E '' U))
    (hEi : ∀ z ∈ U, inv (E z)=z)
    (hiE : ∀ y ∈ E '' U, E (inv y)=y)
    (hiU : ∀ y ∈ E '' U, inv y∈U)
    (x : Euc4) (hx : x∈U)
    (hEbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (E x) ∘ E) x))
    (F : Euc4 → M)
    (hF : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F)
    (hF0 : F 0=E x)
    (hFbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F 0) ∘ F) 0))
    (htr : IsManifoldTransverseAt 4
      (F ∘ euc4IncL_A6) (fun v : Euc 2 => E (x+euc4IncR_A6 v)) 0 0) :
    ∃ r>0,
      let H := inv ∘ F;
      ContDiffOn ℝ ∞ H (Metric.ball 0 r) ∧ H 0=x ∧
      Set.InjOn H (Metric.ball 0 r) ∧
      (∀ p∈Metric.ball 0 r, H p∈U ∧ E (H p)=F p) ∧
      Function.Bijective (fderiv ℝ H 0) ∧
      Function.Bijective (euc4PrjL_A6.comp ((fderiv ℝ H 0).comp euc4IncL_A6)) := by
  let H := inv ∘ F
  have hF0V : F 0∈E '' U := by rw [hF0]; exact ⟨x,hx,rfl⟩
  obtain ⟨r₀,hr₀,hr₀sub⟩ := Metric.isOpen_iff.mp (hV.preimage hF.continuous) 0 hF0V
  have hHcd : ContDiffOn ℝ ∞ H (Metric.ball 0 r₀) := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact hInv.comp hF.contMDiffOn hr₀sub
  have hH0 : H 0=x := by dsimp [H];rw [hF0,hEi x hx]
  have hHE : ∀ p∈Metric.ball (0:Euc4) r₀, H p∈U ∧ E (H p)=F p := by
    intro p hp
    exact ⟨hiU _ (hr₀sub hp),hiE _ (hr₀sub hp)⟩
  let e := chartAt Euc4 (E x)
  have heAt : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (E x) :=
    (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (x:=E x)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source _ _))
  have hEc : ContDiffAt ℝ ∞ (e ∘ E) x :=
    contMDiffAt_iff_contDiffAt.mp (heAt.comp x hE.contMDiffAt)
  have hFc : ContDiffAt ℝ ∞ (e ∘ F) 0 := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (show ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (F 0) by rwa [hF0]).comp 0 hF.contMDiffAt
  have hHa : ContDiffAt ℝ ∞ H 0 :=
    hHcd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
  let JE := fderiv ℝ (e ∘ E) x
  let JF := fderiv ℝ (e ∘ F) 0
  let JH := fderiv ℝ H 0
  have hJ : JE.comp JH = JF := by
    have hh : ((e ∘ E) ∘ H) =ᶠ[𝓝 (0:Euc4)] (e ∘ F) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀ : (0:Euc4)∈Metric.ball 0 r₀)] with p hp
      exact congrArg e (hHE p hp).2
    have hc := ((show DifferentiableAt ℝ (e ∘ E) (H 0) by rw [hH0]; exact hEc.differentiableAt (by simp)).hasFDerivAt.comp
      0 (hHa.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hH0,hh.fderiv_eq] at hc
    exact hc.symm
  have hJFbij : Function.Bijective JF := by dsimp [JF,e]; rwa [hF0] at hFbij
  have hJHbij : Function.Bijective JH := by
    constructor
    · intro u v heq
      apply hJFbij.1
      rw [← hJ]
      exact congrArg JE heq
    · intro u
      obtain ⟨v,hv⟩ := hJFbij.2 (JE u)
      rw [← hJ] at hv
      exact ⟨v,hEbij.1 hv⟩
  have hPsurj : Function.Surjective (euc4PrjL_A6.comp (JH.comp euc4IncL_A6)) := by
    let α : Euc 2 → M := F ∘ euc4IncL_A6
    let β : Euc 2 → M := fun v => E (x+euc4IncR_A6 v)
    have hα0 : α 0=E x := by simp [α,hF0]
    have hβ0 : β 0=E x := by simp [β]
    have hαfd : fderiv ℝ (e ∘ α) 0 = JF.comp euc4IncL_A6 := by
      have ha : HasFDerivAt (e ∘ F) JF (euc4IncL_A6 0) := by
        simp only [map_zero]; exact (hFc.differentiableAt (by simp)).hasFDerivAt
      exact (ha.comp 0 euc4IncL_A6.hasFDerivAt).fderiv
    have hβfd : fderiv ℝ (e ∘ β) 0 = JE.comp euc4IncR_A6 := by
      have hh : HasFDerivAt (e ∘ E) JE (x+euc4IncR_A6 0) := by
        simp only [map_zero,add_zero]; exact (hEc.differentiableAt (by simp)).hasFDerivAt
      exact (hh.comp 0 (step3_guideVertical_deriv x)).fderiv
    have hspan := htr (show α 0=β 0 by rw [hα0,hβ0])
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (α 0) ∘ α) 0).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (α 0) ∘ β) 0).toLinearMap = ⊤ at hspan
    rw [hα0] at hspan
    change LinearMap.range (fderiv ℝ (e ∘ α) 0).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ β) 0).toLinearMap = ⊤ at hspan
    rw [hαfd,hβfd,← hJ] at hspan
    intro y
    have hy : JE (euc4IncL_A6 y) ∈ LinearMap.range ((JE.comp JH).comp euc4IncL_A6).toLinearMap ⊔
        LinearMap.range (JE.comp euc4IncR_A6).toLinearMap := by rw [hspan]; trivial
    rcases Submodule.mem_sup.mp hy with ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,heq⟩
    change JE (JH (euc4IncL_A6 u))+JE (euc4IncR_A6 v)=JE (euc4IncL_A6 y) at heq
    rw [← map_add] at heq
    have hxy := congrArg euc4PrjL_A6 (hEbij.1 heq)
    refine ⟨u,?_⟩
    rw [map_add] at hxy
    have hR : euc4PrjL_A6 (euc4IncR_A6 v)=0 := by ext i;fin_cases i <;> rfl
    have hL : euc4PrjL_A6 (euc4IncL_A6 y)=y := by rw [euc4PrjL_A6_apply,euc4IncL_A6_apply,euc4ToEuc2Prod_euc2ProdToEuc4]
    simpa only [hR,hL,add_zero,ContinuousLinearMap.comp_apply] using hxy
  have hPbij : Function.Bijective (euc4PrjL_A6.comp (JH.comp euc4IncL_A6)) :=
    ⟨LinearMap.injective_iff_surjective.mpr hPsurj,hPsurj⟩
  let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective JH
    (LinearMap.ker_eq_bot.mpr hJHbij.1) (LinearMap.range_eq_top.mpr hJHbij.2)
  have hstrict : HasStrictFDerivAt H (L : Euc4 →L[ℝ] Euc4) 0 :=
    hHa.hasStrictFDerivAt_fderiv (by simp)
  let ph := hstrict.toOpenPartialHomeomorph H
  have h0ph : (0:Euc4)∈ph.source := hstrict.mem_toOpenPartialHomeomorph_source
  obtain ⟨r₁,hr₁,hr₁sub⟩ := Metric.isOpen_iff.mp ph.open_source _ h0ph
  let r := min r₀ r₁
  have hr : 0<r := lt_min hr₀ hr₁
  have hrsub : Metric.ball (0:Euc4) r ⊆ Metric.ball 0 r₀ := Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨r,hr,hHcd.mono hrsub,hH0,?_,fun p hp => hHE p (hrsub hp),hJHbij,hPbij⟩
  exact ph.injOn.mono ((Metric.ball_subset_ball (min_le_right _ _)).trans hr₁sub)

#print axioms exists_step3_endpointChart_pullback
end Poincare4DModern.Outer
