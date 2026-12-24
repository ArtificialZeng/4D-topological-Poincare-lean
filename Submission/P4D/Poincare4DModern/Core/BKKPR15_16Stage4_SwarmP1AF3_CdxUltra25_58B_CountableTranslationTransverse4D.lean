import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.SardTransversality

set_option maxSynthPendingDepth 3

noncomputable section


/-!
One arbitrarily small translation makes every member of a countable
family transverse to the same shifted map. No uniform transversality
margin or disjointness of the domains is required.
-/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function MeasureTheory
open Poincare4DModern.DiffTop
open scoped ContDiff Classical

/-- Countable simultaneous complementary-dimensional translation
transversality. The exceptional values are the union of the critical
values of the difference maps; each is null by equal-dimensional Sard. -/
theorem cdxUltra25_exists_small_translation_transverse_family
    {m₁ m₂ n : ℕ} (h : m₁+m₂=n)
    {I : Type*} [Countable I]
    {U₁ : I → Set (Euc m₁)} {U₂ : Set (Euc m₂)}
    {f₁ : I → Euc m₁ → Euc n} {f₂ : Euc m₂ → Euc n}
    (hU₁ : ∀ i, IsOpen (U₁ i)) (hU₂ : IsOpen U₂)
    (hf₁ : ∀ i, DifferentiableOn ℝ (f₁ i) (U₁ i))
    (hf₂ : DifferentiableOn ℝ f₂ U₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Euc n, ‖v‖ < ε ∧
      ∀ i, ∀ x₁ ∈ U₁ i, ∀ x₂ ∈ U₂,
        IsTransverseAt (f₁ i) (fun x => f₂ x + v) x₁ x₂ := by
  let U (i : I) : Set (Euc n) := (prodEucEquiv h) '' (U₁ i ×ˢ U₂)
  let F (i : I) := diffMap h (f₁ i) f₂
  let Bad (i : I) : Set (Euc n) :=
    F i '' {z ∈ U i | LinearMap.det (fderiv ℝ (F i) z).toLinearMap = 0}
  have hU (i : I) : IsOpen (U i) :=
    (prodEucEquiv h).toHomeomorph.isOpenMap _ ((hU₁ i).prod hU₂)
  have hDiff (i : I) : DifferentiableOn ℝ (F i) (U i) := by
    intro z hz
    rcases hz with ⟨⟨x₁,x₂⟩,⟨hx₁,hx₂⟩,rfl⟩
    have hd₁ : DifferentiableAt ℝ (f₁ i) (projLeft h (prodEucEquiv h (x₁,x₂))) := by
      simpa using (hf₁ i).differentiableAt ((hU₁ i).mem_nhds hx₁)
    have hd₂ : DifferentiableAt ℝ f₂ (projRight h (prodEucEquiv h (x₁,x₂))) := by
      simpa using hf₂.differentiableAt (hU₂.mem_nhds hx₂)
    exact (hasFDerivAt_diffMap h hd₁ hd₂).differentiableAt.differentiableWithinAt
  have hBad0 (i : I) : volume (Bad i) = 0 :=
    volume_image_critical_eq_zero (hU i) (hDiff i)
  have hzero : volume (⋃ i : I, Bad i) = 0 := measure_iUnion_null hBad0
  have hball_ne : volume (Metric.ball (0 : Euc n) ε) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hε)
  have hnot : ¬ Metric.ball (0 : Euc n) ε ⊆ ⋃ i : I, Bad i :=
    fun hs => hball_ne (measure_mono_null hs hzero)
  obtain ⟨v,hv,hvbad⟩ := Set.not_subset.mp hnot
  refine ⟨v,by simpa [Metric.mem_ball,dist_zero_right] using hv,?_⟩
  intro i x₁ hx₁ x₂ hx₂ heq
  let z : Euc n := prodEucEquiv h (x₁,x₂)
  have hzU : z ∈ U i := ⟨(x₁,x₂),⟨hx₁,hx₂⟩,rfl⟩
  have hzF : F i z = v := by simp [F,diffMap,z,heq]
  have hdet : LinearMap.det (fderiv ℝ (F i) z).toLinearMap ≠ 0 :=
    fun h0 => hvbad (mem_iUnion.mpr ⟨i,z,⟨hzU,h0⟩,hzF⟩)
  have hd₁ : DifferentiableAt ℝ (f₁ i) (projLeft h z) := by
    simpa [z] using (hf₁ i).differentiableAt ((hU₁ i).mem_nhds hx₁)
  have hd₂ : DifferentiableAt ℝ f₂ (projRight h z) := by
    simpa [z] using hf₂.differentiableAt (hU₂.mem_nhds hx₂)
  have hspan := (fderiv_diffMap_det_ne_zero_iff h hd₁ hd₂).1 hdet
  have hadd : fderiv ℝ (fun x => f₂ x + v) x₂ = fderiv ℝ f₂ x₂ := fderiv_add_const v
  simpa [z,hadd] using hspan

#print axioms cdxUltra25_exists_small_translation_transverse_family

end Poincare4DModern.Core
