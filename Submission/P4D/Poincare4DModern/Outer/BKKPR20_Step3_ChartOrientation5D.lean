import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuideTube5D
import Submission.P4D.Poincare4DModern.DiffTop.MilnorCollarTwist5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact transverse-sign transport from one regular local chart, including
constancy of its orientation multiplier on a connected guide. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

section
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- Package a regular chart map on its open embedding domain, respecting
the inverse exactly there. -/
theorem exists_step3_maximalAtlas_of_regularChart {U : Set Euc4}
    (hU : IsOpen U) (E : Euc4 → M)
    (hsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E U)
    (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hinj : Set.InjOn E U) :
    ∃ e : OpenPartialHomeomorph M Euc4,
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ M ∧
      e.target=U ∧ e.source=E '' U ∧
      (∀ z ∈ U,e (E z)=z) ∧ (∀ z ∈ U,e.symm z=E z) := by
  obtain ⟨inv,hopen,hinv,hleft,hright,hmaps⟩ :=
    exists_smooth_inverse_of_injOn_immersion hU hsm hbij hinj
  let e : OpenPartialHomeomorph M Euc4 :=
    {toFun:=inv,invFun:=E,source:=E '' U,target:=U,
     map_source':=hmaps,map_target':=fun z hz => ⟨z,hz,rfl⟩,
     left_inv':=hright,right_inv':=hleft,
     open_source:=hopen,open_target:=hU,
     continuousOn_toFun:=hinv.continuousOn,continuousOn_invFun:=hsm.continuousOn}
  exact ⟨e,mem_maximalAtlas_of_contMDiffOn e hinv hsm,rfl,rfl,hleft,fun _ _ => rfl⟩

/-- Use the inverse of a smooth regular chart to compute the exact
transverse sign of two pushed-forward local surfaces. -/
theorem step3_manifoldTransverseSign_chart_pushforward
    (orient : SmoothOrientation4D M)
    {E : Euc4 → M} {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ M)
    {U : Set Euc4} (hU : IsOpen U) (hsrc : E '' U ⊆ e.source)
    (hinv : ∀ z ∈ U,e (E z)=z)
    (hE : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E U)
    {α β : Euc 2 → Euc4} {a b : Euc 2}
    (hα : ContDiffAt ℝ ∞ α a) (hβ : ContDiffAt ℝ ∞ β b)
    (hEq : α a=β b) (hp : α a∈U) :
    manifoldTransverseSign4D orient (E ∘ α) (E ∘ β) a b =
      orient.chartSign e (E (α a)) * transverseSign (rfl : 2+2=4) α β a b := by
  have hp' : β b∈U := hEq ▸ hp
  have hEa := (hE.contMDiffAt (hU.mem_nhds hp)).comp a hα.contMDiffAt
  have hEb := (hE.contMDiffAt (hU.mem_nhds hp')).comp b hβ.contMDiffAt
  rw [manifoldTransverseSign4D_eq_of_chart orient hEa hEb
    (congrArg E hEq) he (hsrc ⟨_,hp,rfl⟩)]
  congr 1
  have ha : (e ∘ (E ∘ α)) =ᶠ[𝓝 a] α := by
    filter_upwards [hα.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)] with x hx
    exact hinv (α x) hx
  have hb : (e ∘ (E ∘ β)) =ᶠ[𝓝 b] β := by
    filter_upwards [hβ.continuousAt.preimage_mem_nhds (hU.mem_nhds hp')] with x hx
    exact hinv (β x) hx
  unfold transverseSign transverseDiffMap
  rw [ha.fderiv_eq,hb.fderiv_eq]

/-- On a connected domain inside a regular chart the two pulled-back
transverse signs cannot acquire different orientation multipliers. In
particular a positive/negative crossing pair stays opposite. -/
theorem step3_oppositeTransverseSigns_chart_transport
    (orient : SmoothOrientation4D M)
    {U S : Set Euc4} (hU : IsOpen U)
    (hS : IsPreconnected S) (hSU : S ⊆ U)
    (E : Euc4 → M)
    (hsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E U)
    (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hinj : Set.InjOn E U)
    {α₀ α₁ β₀ β₁ : Euc 2 → Euc4} {a₀ a₁ b₀ b₁ : Euc 2}
    (ha₀ : ContDiffAt ℝ ∞ α₀ a₀) (ha₁ : ContDiffAt ℝ ∞ α₁ a₁)
    (hb₀ : ContDiffAt ℝ ∞ β₀ b₀) (hb₁ : ContDiffAt ℝ ∞ β₁ b₁)
    (hEq₀ : α₀ a₀=β₀ b₀) (hEq₁ : α₁ a₁=β₁ b₁)
    (hp₀ : α₀ a₀∈S) (hp₁ : α₁ a₁∈S)
    (hsign₀ : transverseSign (rfl : 2+2=4) α₀ β₀ a₀ b₀=1)
    (hsign₁ : transverseSign (rfl : 2+2=4) α₁ β₁ a₁ b₁=-1) :
    manifoldTransverseSign4D orient (E ∘ α₀) (E ∘ β₀) a₀ b₀ ≠ 0 ∧
    manifoldTransverseSign4D orient (E ∘ α₀) (E ∘ β₀) a₀ b₀ =
      - manifoldTransverseSign4D orient (E ∘ α₁) (E ∘ β₁) a₁ b₁ := by
  obtain ⟨e,he,htarget,hsource,heinv,_⟩ :=
    exists_step3_maximalAtlas_of_regularChart hU E hsm hbij hinj
  have hsub : E '' U⊆e.source := hsource.symm.subset
  have hcon : IsPreconnected (E '' S) := hS.image E (hsm.continuousOn.mono hSU)
  have hsc : E '' S⊆e.source := (Set.image_mono hSU).trans hsub
  have hcs := orient_chartSign_const_of_isPreconnected orient he hcon hsc
    (show E (α₀ a₀)∈E '' S from ⟨_,hp₀,rfl⟩)
    (show E (α₁ a₁)∈E '' S from ⟨_,hp₁,rfl⟩)
  rw [step3_manifoldTransverseSign_chart_pushforward orient he hU hsub heinv hsm ha₀ hb₀ hEq₀ (hSU hp₀),
    step3_manifoldTransverseSign_chart_pushforward orient he hU hsub heinv hsm ha₁ hb₁ hEq₁ (hSU hp₁),
    hsign₀,hsign₁,hcs]
  have hn := orient.chartSign_eq_pm_one e he (E (α₁ a₁)) (hsc ⟨_,hp₁,rfl⟩)
  rcases hn with hn|hn <;> simp [hn]

end
#print axioms exists_step3_maximalAtlas_of_regularChart
#print axioms step3_manifoldTransverseSign_chart_pushforward
#print axioms step3_oppositeTransverseSigns_chart_transport
end Poincare4DModern.Outer
