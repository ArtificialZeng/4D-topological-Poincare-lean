import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckRetainedCaps5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuideBoxClearance5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckFlatStripAssembly5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual Euclidean blend transported by an embedded guide tube.
The global map is smooth; all source and flat strip points map inside
the chosen guide chart, where it is injective and regular. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Metric Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
namespace Poincare4DModern.Outer
namespace NeckBlendData_A6

theorem exists_neckBlend_in_guide
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (D : NeckBlendData_A6) {U : Set Euc4}
    (E : Euc4→M) (hE : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E)
    (hEinj : Set.InjOn E U)
    (hEbij : ∀ z∈U, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    {ρ : ℝ} (hρ : 0<ρ) (hbox : step3GuideBox ρ ⊆ U) :
    ∃ d>0, ∀ δ, 0<δ → δ≤d →
      let ψ := E ∘ D.Φ_final δ;
      ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ ψ ∧
      Set.InjOn ψ D.B_cyl ∧
      (∀ z∈D.B_cyl, D.Φ_final δ z∈step3GuideBox ρ ∧
        Function.Bijective (fderiv ℝ (chartAt Euc4 (ψ z) ∘ ψ) z)) ∧
      (∀ z∈D.B_cyl, 1/2≤‖(euc4ToEuc2Prod z).1‖ →
        (euc4ToEuc2Prod (D.Φ_final δ z)).1≠0) := by
  obtain ⟨d,hd,hh⟩ := D.exists_concrete_blend_arbitrary_box hρ
  refine ⟨d,hd,fun δ hδ hδle => ?_⟩
  obtain ⟨hΦsm,_,_,hΦinj,hΦbij,hΦbox,hshaft⟩ := hh δ hδ hδle
  let ψ := E ∘ D.Φ_final δ
  have hΦU : ∀ z∈D.B_cyl, D.Φ_final δ z ∈ U := fun z hz => hbox (hΦbox z hz)
  refine ⟨hE.comp hΦsm.contMDiff,?_,?_,hshaft⟩
  · intro z hz w hw he
    exact hΦinj hz hw (hEinj (hΦU z hz) (hΦU w hw) he)
  · intro z hz
    refine ⟨hΦbox z hz,?_⟩
    let e := chartAt Euc4 (ψ z)
    have heAt : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (E (D.Φ_final δ z)) :=
      (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (x:=ψ z)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source _ _))
    have hEc : ContDiffAt ℝ ∞ (e ∘ E) (D.Φ_final δ z) :=
      contMDiffAt_iff_contDiffAt.mp (heAt.comp (D.Φ_final δ z) hE.contMDiffAt)
    have hfd := (hEc.differentiableAt (by simp)).hasFDerivAt.comp z
      ((hΦsm.differentiable (by simp) z).hasFDerivAt)
    change Function.Bijective (fderiv ℝ ((e ∘ E) ∘ D.Φ_final δ) z)
    rw [hfd.fderiv]
    exact (hEbij _ (hΦU z hz)).comp (hΦbij z hz)

/-- Exact transported strip formulas through the true endpoint chart; the
input lies within the fixed ball there, even for off-disc normals. -/
theorem exists_neckBlend_guide_flatStrips
    {M : Type} [MetricSpace M] (D : NeckBlendData_A6)
    (E F₀ F₁ : Euc4→M)
    (hF₀ : ∀ z∈Metric.ball (0:Euc4) D.r_H, E (D.H₀ z)=F₀ z)
    (hF₁ : ∀ z∈Metric.ball (0:Euc4) D.r_H, E (D.H₁ z)=F₁ z) :
    ∃ d>0, ∀ δ, 0<δ → δ≤d → ∀ ε, 0<ε → ε≤D.ε →
      (∀ (u v : Euc 2), ‖u‖≤5/2 → ‖v‖≤3/2 →
        E (D.Φ_final δ (neckFlatLower ε u v))=F₀ (euc2ProdToEuc4 (D.cap₀ δ u,(δ*ε)•v))) ∧
      (∀ (u v : Euc 2), ‖u‖≤5/2 → ‖v‖≤3/2 →
        E (D.Φ_final δ (neckFlatUpper ε u v))=
          F₁ (euc2ProdToEuc4 (D.cap₁ δ u,(δ*ε)•reflectV1Euc2CLE v))) := by
  obtain ⟨d,hd,hh⟩ := D.exists_concrete_flatStrips
  refine ⟨d,hd,fun δ hδ hδle ε hε hεle => ?_⟩
  obtain ⟨hlo,hhi⟩ := hh δ hδ hδle ε hε hεle
  constructor
  · intro u v hu hv
    obtain ⟨he,hb⟩ := hlo u v hu hv
    change E (D.Φ_final δ (euc2ProdToEuc4 (u,WithLp.toLp 2 ![ε*v 0,-1+ε*v 1])))=_
    rw [he]
    exact hF₀ _ (mem_ball_zero_iff.mpr (lt_of_le_of_lt hb (by linarith [D.hrH])))
  · intro u v hu hv
    obtain ⟨he,hb⟩ := hhi u v hu hv
    change E (D.Φ_final δ (euc2ProdToEuc4 (u,WithLp.toLp 2 ![ε*v 0,1-ε*v 1])))=_
    rw [he]
    exact hF₁ _ (mem_ball_zero_iff.mpr (lt_of_le_of_lt hb (by linarith [D.hrH])))

end NeckBlendData_A6

#print axioms NeckBlendData_A6.exists_neckBlend_in_guide
#print axioms NeckBlendData_A6.exists_neckBlend_guide_flatStrips
end Poincare4DModern.Outer
