import I3CLevelMotion
import I3CScalarRegular

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

private theorem affineParameter_abs_le (p : ScalarParameter) {z : ℂ} (hz : ‖z‖ ≤ 1) :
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
  have h := abs_add_le (p.1 + z.re * p.2.1) (z.im * p.2.2)
  unfold affineParameter
  linarith [abs_add_le p.1 (z.re * p.2.1)]

/-- With a cutoff in an actual native level-flow window, the scalar
first-jet argument moves the smooth read through the frontier inside the
original band. The statement concerns the smooth read and its level
derivative, prior to controlling its embedding under the update. -/
theorem relative_levelRead_on_open_disk (R : OriginalRealization U) (m b : ℕ)
    {X : Set (W U)} (N : NeatFrontier U X) (f : ℂ → W U)
    (hf : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ f (ball 0 1))
    (hBand : MapsTo f (ball 0 1) (H1.band R m b))
    {O : Set (W U)} (hO : IsOpen O) {ε : ℝ} (hε : 0 < ε)
    (flow : W U × ℝ → W U)
    (hFlow : ContMDiffOn (nativeModel.prod 𝓘(ℝ)) nativeModel ∞ flow (O ×ˢ Ioo (-ε) ε))
    (hZero : ∀ w ∈ O, flow (w,0) = w)
    (hLevel : ∀ w ∈ O, ∀ t ∈ Ioo (-ε) ε, N.ρ (flow (w,t)) = N.ρ w + t)
    (hStay : MapsTo flow (O ×ˢ Ioo (-ε) ε) (H1.band R m b))
    (hSide : ∀ w ∈ O, ∀ t ∈ Ioo (-ε) ε, ∀ s : Side,
      flow (w,t) ∈ sideSet U s ↔ w ∈ sideSet U s)
    (χ : ℂ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχI : ∀ z, χ z ∈ Icc 0 1)
    (hSupp : tsupport χ ∩ ball 0 1 ⊆ f ⁻¹' O)
    (hFixed : ∀ z ∈ ball (0 : ℂ) 1, χ z = 0 → N.ρ (f z) = N.c →
      fderiv ℝ (N.ρ ∘ f) z ≠ 0) :
    ∃ g : ℂ → W U, ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ g (ball 0 1) ∧
      EqOn g f {z | χ z = 0} ∧ MapsTo g (ball 0 1) (H1.band R m b) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∀ s : Side, g z ∈ sideSet U s ↔ f z ∈ sideSet U s) ∧
      ∀ z ∈ ball (0 : ℂ) 1, N.ρ (g z) = N.c → fderiv ℝ (N.ρ ∘ g) z ≠ 0 := by
  classical
  let A : Set ℂ := ball 0 1
  let V := A ∩ f ⁻¹' O
  have hV : IsOpen V := hf.continuousOn.isOpen_inter_preimage isOpen_ball hO
  let u : ℂ → ℝ := (N.ρ ∘ f) - fun _ => N.c
  have hu : ContDiffOn ℝ 2 u A := by
    have h := contMDiffOn_iff_contDiffOn.mp (N.smooth.comp_contMDiffOn hf)
    exact (h.of_le (by simp)).sub contDiffOn_const
  have huD (z : ℂ) (hz : z ∈ A) : fderiv ℝ u z = fderiv ℝ (N.ρ ∘ f) z := by
    have h := contMDiffOn_iff_contDiffOn.mp (N.smooth.comp_contMDiffOn hf)
    have hzN := isOpen_ball.mem_nhds hz
    have hd := ((h z hz).contDiffAt hzN).differentiableAt (by simp)
    change fderiv ℝ ((N.ρ ∘ f) - fun _ => N.c) z = _
    rw [fderiv_sub hd (differentiableAt_const _),fderiv_fun_const]
    simp
  have hFixed' (z : ℂ) (hz : z ∈ A) (hc : χ z = 0) (h0 : u z = 0) :
      fderiv ℝ u z ≠ 0 := by
    rw [huD z hz]
    exact hFixed z hz hc (sub_eq_zero.mp h0)
  obtain ⟨p,hp,hreg⟩ := exists_small_scalar_regularPerturb (Ω := A) isOpen_ball hu
    (hχ.of_le (by simp)) (fun z => (hχI z).1) (show 0 < ε/3 by positivity) hFixed'
  let a (z : ℂ) := χ z * affineParameter p z
  have ha : ContDiff ℝ ∞ a := by
    apply hχ.mul
    exact (contDiff_const.add (Complex.reCLM.contDiff.mul contDiff_const)).add
      (Complex.imCLM.contDiff.mul contDiff_const)
  have haSmall (z : ℂ) (hz : z ∈ A) : a z ∈ Ioo (-ε) ε := by
    apply abs_lt.mp
    change |χ z * affineParameter p z| < ε
    rw [abs_mul,abs_of_nonneg (hχI z).1]
    have h := affineParameter_abs_le p (mem_ball_zero_iff.mp hz).le
    have h' := mul_le_of_le_one_left (abs_nonneg (affineParameter p z)) (hχI z).2
    linarith
  let g (z : ℂ) := if z ∈ V then flow (f z,a z) else f z
  have hgEval (z : ℂ) : g z = (if z ∈ V then flow (f z,a z) else f z) := rfl
  have hg₀ (z : ℂ) (hz : χ z = 0) : g z = f z := by
    by_cases hv : z ∈ V
    · rw [hgEval z,ite_eq_left hv]
      have he : a z = 0 := by simp [a,hz]
      rw [he,hZero _ hv.2]
    · exact ite_eq_right hv
  have hgOn : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ g A := by
    intro z hz
    by_cases hv : z ∈ V
    · have hgV : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ g V :=
        (hFlow.comp ((hf.mono inter_subset_left).prodMk ha.contMDiff.contMDiffOn)
          (fun w hw => ⟨hw.2,haSmall w hw.1⟩)).congr (fun w hw => ite_eq_left (show w ∈ V from hw))
      exact ((hgV _ hv).contMDiffAt (hV.mem_nhds hv)).contMDiffWithinAt
    · have hzS : z ∉ tsupport χ := fun h => hv ⟨hz,hSupp ⟨h,hz⟩⟩
      have he : g =ᶠ[𝓝 z] f := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzS] with w hw
        exact hg₀ w (notMem_support.mp (fun h => hw (subset_closure h)))
      exact ((hf z hz).contMDiffAt (isOpen_ball.mem_nhds hz)
        |>.congr_of_eventuallyEq he).contMDiffWithinAt
  refine ⟨g,hgOn,hg₀,?_,?_,?_⟩
  · intro z hz
    by_cases h : z ∈ V
    · rw [hgEval z,ite_eq_left h]
      exact hStay ⟨h.2,haSmall z hz⟩
    · rw [hgEval z,ite_eq_right h]
      exact hBand hz
  · intro z hz s
    by_cases h : z ∈ V
    · rw [hgEval z,ite_eq_left h]
      exact hSide _ h.2 _ (haSmall z hz) s
    · rw [hgEval z,ite_eq_right h]
  · have hVal (w : ℂ) (hw : w ∈ A) : N.ρ (g w) - N.c = scalarPerturb u χ p w := by
      by_cases hv : w ∈ V
      · rw [hgEval w,ite_eq_left hv,hLevel _ hv.2 _ (haSmall w hw)]
        unfold scalarPerturb
        change N.ρ (f w) + a w - N.c = N.ρ (f w) - N.c + a w
        ring
      · have h0 : χ w = 0 := notMem_support.mp
            (fun h => hv ⟨hw,hSupp ⟨subset_closure h,hw⟩⟩)
        rw [hg₀ w h0]
        simp [scalarPerturb,u,h0]
    intro z hz h0 hDeriv
    have hE : ((N.ρ ∘ g) - fun _ => N.c) =ᶠ[𝓝 z] scalarPerturb u χ p := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hVal w hw
    apply hreg z hz (by rw [← hVal z hz,h0,sub_self])
    have h := contMDiffOn_iff_contDiffOn.mp (N.smooth.comp_contMDiffOn hgOn)
    have hd := ((h z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    rw [← hE.fderiv_eq (𝕜 := ℝ),fderiv_sub hd (differentiableAt_const _),fderiv_fun_const]
    simpa using hDeriv

end Poincare4D.H1.Handle.I3C
