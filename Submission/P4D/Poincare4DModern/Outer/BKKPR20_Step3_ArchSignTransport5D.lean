import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_EndpointSignConstancy5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A6_EuclideanNeckPrimitives5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Transfer the oriented pair on a model arch to an arbitrary common
smooth parameter chart of the same actual attaching sheet. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

section
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- The derivative of a two-dimensional parameter transition is necessarily
regular wherever its factorization through another sheet represents a
regular embedded sheet. -/
theorem step3_sheetTransition_det_ne_zero
    {A F : Euc 2 → M} {T : Euc 2 → Euc 2} {x : Euc 2}
    (hA : ContMDiffAt (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ A (T x))
    (hT : DifferentiableAt ℝ T x)
    (hF : Injective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x))
    (heq : F=ᶠ[𝓝 x] A ∘ T) :
    LinearMap.det (fderiv ℝ T x).toLinearMap ≠ 0 := by
  have hpt : F x=A (T x) := heq.eq_of_nhds
  let e := chartAt Euc4 (F x)
  have he : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (A (T x)) :=
    (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (x:=F x)).contMDiffAt
      (e.open_source.mem_nhds (by rw [←hpt]; exact mem_chart_source _ _))
  have hAe : DifferentiableAt ℝ (e ∘ A) (T x) :=
    (contMDiffAt_iff_contDiffAt.mp (he.comp (T x) hA)).differentiableAt (by simp)
  have heq' : (e ∘ F)=ᶠ[𝓝 x] ((e ∘ A) ∘ T) := heq.mono (fun u hu => congrArg e hu)
  have hfd : fderiv ℝ (e ∘ F) x = (fderiv ℝ (e ∘ A) (T x)).comp (fderiv ℝ T x) := by
    rw [heq'.fderiv_eq,(hAe.hasFDerivAt.comp x hT.hasFDerivAt).fderiv]
  have hTi : Injective (fderiv ℝ T x).toLinearMap := by
    intro v w hv
    apply hF
    change fderiv ℝ (e ∘ F) x v = fderiv ℝ (e ∘ F) x w
    rw [hfd]
    exact congrArg (fderiv ℝ (e ∘ A) (T x)) hv
  exact fun hd => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd)
    (LinearMap.ker_eq_bot.mpr hTi)

/-- A common sheet reparametrization with regular derivative on a
connected set cannot turn an opposite crossing pair into equal signs. -/
theorem step3_oppositeSigns_sheetTransition
    (orient : SmoothOrientation4D M)
    {A F B₀ B₁ : Euc 2 → M} {T : Euc 2 → Euc 2}
    {U S : Set (Euc 2)} (hU : IsOpen U) (hS : IsPreconnected S) (hSU : S⊆U)
    (hT : ContDiffOn ℝ ∞ T U)
    (hA : ∀ x∈S, ContMDiffAt (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ A (T x))
    (hF : ∀ x∈S, Injective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x))
    (heq : ∀ x∈U, F x=A (T x))
    {x₀ x₁ y₀ y₁ : Euc 2} (hx₀ : x₀∈S) (hx₁ : x₁∈S)
    (h0 : manifoldTransverseSign4D orient A B₀ (T x₀) y₀ ≠ 0)
    (h1 : manifoldTransverseSign4D orient A B₀ (T x₀) y₀ =
      -manifoldTransverseSign4D orient A B₁ (T x₁) y₁) :
    manifoldTransverseSign4D orient F B₀ x₀ y₀ ≠ 0 ∧
    manifoldTransverseSign4D orient F B₀ x₀ y₀ =
      -manifoldTransverseSign4D orient F B₁ x₁ y₁ := by
  have hlocal : ∀ x∈S, F=ᶠ[𝓝 x] A ∘ T :=
    fun x hx => by
      filter_upwards [hU.mem_nhds (hSU hx)] with z hz
      exact heq z hz
  have hTd : ∀ x∈S, DifferentiableAt ℝ T x :=
    fun x hx => (hT.contDiffAt (hU.mem_nhds (hSU hx))).differentiableAt (by simp)
  have hreg : ∀ x∈S, LinearMap.det (fderiv ℝ T x).toLinearMap≠0 :=
    fun x hx => step3_sheetTransition_det_ne_zero (hA x hx) (hTd x hx) (hF x hx) (hlocal x hx)
  have hconst := step3_derivativeDet_same_sign_of_preconnected hU hS hSU hT hreg hx₀ hx₁
  have hs : ∀ (x : Euc 2), x∈S → ∀ (B : Euc 2 → M) (y : Euc 2),
      manifoldTransverseSign4D orient F B x y =
        (if 0 < LinearMap.det (fderiv ℝ T x).toLinearMap then 1 else -1) *
        manifoldTransverseSign4D orient A B (T x) y := by
    intro x hx B y
    have hpt := heq x (hSU hx)
    have hsame : manifoldTransverseSign4D orient F B x y =
        manifoldTransverseSign4D orient (A ∘ T) B x y := by
      dsimp only [manifoldTransverseSign4D,Function.comp_apply]
      rw [hpt]
      unfold transverseSign transverseDiffMap
      dsimp only
      have hh : (chartAt Euc4 (A (T x)) ∘ F) =ᶠ[𝓝 x]
          (chartAt Euc4 (A (T x)) ∘ (A ∘ T)) := by
        filter_upwards [hlocal x hx] with z hz
        exact congrArg (chartAt Euc4 (A (T x))) hz
      rw [hh.fderiv_eq]
    rw [hsame]
    apply manifoldTransverseSign4D_comp_diffeo_left orient
    · let e := chartAt Euc4 (A (T x))
      have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (A (T x)) :=
        (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (x:=A (T x))).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source _ _))
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp (T x) (hA x hx))).differentiableAt (by simp)
    · exact hTd x hx
    · exact hreg x hx
  rw [hs x₀ hx₀ B₀ y₀,hs x₁ hx₁ B₁ y₁,if_congr hconst rfl rfl]
  have hn : manifoldTransverseSign4D orient A B₁ (T x₁) y₁ ≠ 0 := by
    intro h; exact h0 (by rw [h1,h]; simp)
  split_ifs <;> simp [h1,hn]

end

#print axioms step3_sheetTransition_det_ne_zero
#print axioms step3_oppositeSigns_sheetTransition
end Poincare4DModern.Outer
