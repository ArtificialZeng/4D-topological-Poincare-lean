import DGPLevelWindow
import DGPFamilyUse
import I3CScalarRegular

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3C (ScalarParameter scalarPerturb affineParameter)
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

private theorem affine_bound (p : ScalarParameter) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |affineParameter p z| ≤ 3 * ‖p‖ := by
  have h₁ : |p.1| ≤ ‖p‖ := by rw [← Real.norm_eq_abs,Prod.norm_def]; exact le_max_left _ _
  have h₂ : |p.2.1| ≤ ‖p‖ := by
    rw [← Real.norm_eq_abs,Prod.norm_def]
    exact ((le_max_left ‖p.2.1‖ ‖p.2.2‖)).trans (le_max_right _ _)
  have h₃ : |p.2.2| ≤ ‖p‖ := by
    rw [← Real.norm_eq_abs,Prod.norm_def]
    exact ((le_max_right ‖p.2.1‖ ‖p.2.2‖)).trans (le_max_right _ _)
  have hre : |z.re * p.2.1| ≤ |p.2.1| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ((Complex.abs_re_le_norm _).trans hz)
  have him : |z.im * p.2.2| ≤ |p.2.2| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ((Complex.abs_im_le_norm _).trans hz)
  have h := abs_add_le (p.1+z.re*p.2.1) (z.im*p.2.2)
  unfold affineParameter
  linarith [abs_add_le p.1 (z.re*p.2.1)]

/-- Produce the full parameter family used for the supported scalar
regularization. The family has enough joint regularity for the compact
embedding comparison. -/
theorem supported_level_family {X : Set (W U)} (N : NeatFrontier U X)
    (f : ℂ → W U) (hf : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ f (closedBall 0 1))
    {V O : Set (W U)} (hVf : MapsTo f (ball 0 1) V) (hO : IsOpen O)
    {ε : ℝ} (hε : 0 < ε) (flow : W U × ℝ → W U)
    (hFlow : ContMDiffOn (nativeModel.prod 𝓘(ℝ)) nativeModel ∞ flow (O ×ˢ Ioo (-ε) ε))
    (hZero : ∀ w ∈ O, flow (w,0) = w)
    (hLevel : ∀ w ∈ O, ∀ t ∈ Ioo (-ε) ε, N.ρ (flow (w,t)) = N.ρ w + t)
    (hStay : MapsTo flow (O ×ˢ Ioo (-ε) ε) V)
    (χ : ℂ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχI : ∀ z, χ z ∈ Icc 0 1)
    (hSupp : tsupport χ ⊆ ball 0 1 ∩ f ⁻¹' O) :
    ∃ F : ScalarParameter × ℂ → W U,
      ContinuousOn F (ball 0 (ε/3) ×ˢ closedBall 0 1) ∧
      ContMDiffOn 𝓘(ℝ,ScalarParameter × ℂ) nativeModel ∞ F (ball 0 (ε/3) ×ˢ ball 0 1) ∧
      (∀ z, F (0,z) = f z) ∧ (∀ p z, z ∉ tsupport χ → F (p,z) = f z) ∧
      (∀ p ∈ ball (0 : ScalarParameter) (ε/3), ∀ z ∈ ball 0 1, F (p,z) ∈ V) ∧
      ∀ p ∈ ball (0 : ScalarParameter) (ε/3), ∀ z ∈ ball 0 1,
        N.ρ (F (p,z)) - N.c = scalarPerturb ((N.ρ ∘ f) - fun _ => N.c) χ p z := by
  classical
  let S := ball (0 : ℂ) 1 ∩ f ⁻¹' O
  have hBall : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hS : IsOpen S := (hf.continuousOn.mono hBall).isOpen_inter_preimage isOpen_ball hO
  let a (q : ScalarParameter × ℂ) := χ q.2 * affineParameter q.1 q.2
  have ha : ContDiff ℝ ∞ a := by
    exact (hχ.comp contDiff_snd).mul
      (((contDiff_fst.comp contDiff_fst).add
        ((Complex.reCLM.contDiff.comp contDiff_snd).mul
          (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)))).add
        ((Complex.imCLM.contDiff.comp contDiff_snd).mul
          (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))
  have haSmall (p : ScalarParameter) (hp : p ∈ ball 0 (ε/3)) (z : ℂ) (hz : z ∈ ball 0 1) :
      a (p,z) ∈ Ioo (-ε) ε := by
    apply abs_lt.mp
    change |χ z * affineParameter p z| < ε
    rw [abs_mul,abs_of_nonneg (hχI z).1]
    have h := affine_bound p (mem_ball_zero_iff.mp hz).le
    have h' := mul_le_of_le_one_left (abs_nonneg (affineParameter p z)) (hχI z).2
    have hp' := mem_ball_zero_iff.mp hp
    linarith
  let F (q : ScalarParameter × ℂ) := if q.2 ∈ S then flow (f q.2,a q) else f q.2
  have hFix (p : ScalarParameter) (z : ℂ) (hz : χ z = 0) : F (p,z) = f z := by
    by_cases h : z ∈ S
    · exact (ite_eq_left h).trans (by
        rw [show a (p,z) = 0 by simp [a,hz]]
        exact hZero _ h.2)
    · exact ite_eq_right h
  have hF0 (z : ℂ) : F (0,z) = f z := by
    by_cases h : z ∈ S
    · exact (ite_eq_left h).trans (by
        rw [show a (0,z) = 0 by simp [a,affineParameter]]
        exact hZero _ h.2)
    · exact ite_eq_right h
  let P₀ := ball (0 : ScalarParameter) (ε/3)
  have hsnd : ContMDiff 𝓘(ℝ,ScalarParameter × ℂ) 𝓘(ℝ,ℂ) ∞
      (Prod.snd : ScalarParameter × ℂ → ℂ) := contDiff_snd.contMDiff
  have hOn : ContMDiffOn 𝓘(ℝ,ScalarParameter × ℂ) nativeModel ∞ F (P₀ ×ˢ S) := by
    apply (hFlow.comp
      (((hf.mono hBall).comp hsnd.contMDiffOn (fun _ h => h.2.1)).prodMk
        ha.contMDiff.contMDiffOn)
      (fun q h => ⟨h.2.2,haSmall q.1 h.1 q.2 h.2.1⟩)).congr
    exact fun _ hp => ite_eq_left hp.2
  have hGerm (q : ScalarParameter × ℂ) (hq : q.2 ∉ S) : F =ᶠ[𝓝 q]
      f ∘ (Prod.snd : ScalarParameter × ℂ → ℂ) := by
    have ht : q.2 ∉ tsupport χ := fun hh => hq (hSupp hh)
    filter_upwards [(isClosed_closure.isOpen_compl.preimage continuous_snd).mem_nhds
      (show q ∈ (Prod.snd : ScalarParameter × ℂ → ℂ) ⁻¹' (tsupport χ)ᶜ from ht)] with w hw
    exact hFix w.1 w.2 (notMem_support.mp (fun e => hw (subset_closure e)))
  refine ⟨F,?_,?_,hF0,fun p z hz => hFix p z (notMem_support.mp (fun h => hz (subset_closure h))),?_,?_⟩
  · intro q hq
    by_cases h : q.2 ∈ S
    · exact ((hOn.continuousOn q ⟨hq.1,h⟩).continuousAt
        ((isOpen_ball.prod hS).mem_nhds ⟨hq.1,h⟩)).continuousWithinAt
    · have hRef : ContinuousWithinAt (f ∘ (Prod.snd : ScalarParameter × ℂ → ℂ))
          (P₀ ×ˢ closedBall 0 1) q :=
        (hf.continuousOn q.2 hq.2).comp continuous_snd.continuousWithinAt (fun _ h => h.2)
      exact hRef.congr_of_eventuallyEq_of_mem ((hGerm q h).filter_mono nhdsWithin_le_nhds) hq
  · intro q hq
    by_cases h : q.2 ∈ S
    · exact ((hOn q ⟨hq.1,h⟩).contMDiffAt
        ((isOpen_ball.prod hS).mem_nhds ⟨hq.1,h⟩)).contMDiffWithinAt
    · have hN : closedBall (0 : ℂ) 1 ∈ 𝓝 q.2 := mem_of_superset (isOpen_ball.mem_nhds hq.2) hBall
      exact (((hf q.2 (hBall hq.2)).contMDiffAt hN).comp q hsnd.contMDiffAt
        |>.congr_of_eventuallyEq (hGerm q h)).contMDiffWithinAt
  · intro p hp z hz
    by_cases h : z ∈ S
    · rw [show F (p,z) = flow (f z,a (p,z)) from ite_eq_left h]
      exact hStay ⟨h.2,haSmall p hp z hz⟩
    · rw [show F (p,z) = f z from ite_eq_right h]
      exact hVf hz
  · intro p hp z hz
    by_cases h : z ∈ S
    · rw [show F (p,z) = flow (f z,a (p,z)) from ite_eq_left h,hLevel _ h.2 _ (haSmall p hp z hz)]
      change N.ρ (f z) + a (p,z) - N.c = N.ρ (f z) - N.c + a (p,z)
      ring
    · have hz0 : χ z = 0 := notMem_support.mp (fun he => h (hSupp (subset_closure he)))
      rw [show F (p,z) = f z from ite_eq_right h]
      simp [scalarPerturb,hz0]

end Poincare4D.H1.Handle.DGP
