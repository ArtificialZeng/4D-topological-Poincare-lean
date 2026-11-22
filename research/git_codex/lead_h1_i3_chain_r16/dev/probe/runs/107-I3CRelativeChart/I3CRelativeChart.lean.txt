import I3CChartJet
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
set_option autoImplicit false
open Set Filter Function Metric
open scoped Topology ContDiff

namespace Poincare4D.H1.Handle.I3C

private def radialCutoff (r : ℝ) (z : ℂ) := Real.smoothTransition (r ^ 2 - Complex.normSq z)

private theorem radialCutoff_smooth (r : ℝ) : ContDiff ℝ ∞ (radialCutoff r) := by
  have h : ContDiff ℝ ∞ (fun z : ℂ => z.re * z.re + z.im * z.im) :=
    (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub h)

private theorem radialCutoff_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    radialCutoff r z = 0 ↔ r ≤ ‖z‖ := by
  unfold radialCutoff
  rw [Complex.normSq_eq_norm_sq]
  constructor
  · intro hz
    by_contra! hn
    have hp : 0 < r ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    exact (Real.smoothTransition.pos_of_pos hp).ne' hz
  · intro hz
    apply Real.smoothTransition.zero_of_nonpos
    nlinarith [norm_nonneg z]

private theorem chartPerturb_small (f : ℂ → FiveSpace) (r : ℝ) (p : TripleParameter)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    dist (chartPerturb f (radialCutoff r) p z) (f z) ≤ 3 * ‖p‖ := by
  let b := radialCutoff r z
  have h₀ : 0 ≤ b := Real.smoothTransition.nonneg _
  have h₁ : b ≤ 1 := Real.smoothTransition.le_one _
  have hp₁ : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hp₂' : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hp₂ : ‖p.2.1‖ ≤ ‖p‖ :=
    (show ‖p.2.1‖ ≤ ‖p.2‖ by rw [Prod.norm_def]; exact le_max_left _ _).trans hp₂'
  have hp₃ : ‖p.2.2‖ ≤ ‖p‖ :=
    (show ‖p.2.2‖ ≤ ‖p.2‖ by rw [Prod.norm_def]; exact le_max_right _ _).trans hp₂'
  have hc₁ : |b * z.re| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg h₀]
    have h := (Complex.abs_re_le_norm z).trans hz
    nlinarith [mul_nonneg h₀ (abs_nonneg z.re), mul_nonneg (sub_nonneg.mpr h₁) (abs_nonneg z.re)]
  have hc₂ : |b * z.im| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg h₀]
    have h := (Complex.abs_im_le_norm z).trans hz
    nlinarith [mul_nonneg h₀ (abs_nonneg z.im), mul_nonneg (sub_nonneg.mpr h₁) (abs_nonneg z.im)]
  rw [dist_eq_norm]
  have he : chartPerturb f (radialCutoff r) p z - f z =
      b • p.1 + (b * z.re) • p.2.1 + (b * z.im) • p.2.2 := by
    unfold chartPerturb
    change f z + b • p.1 + (b * z.re) • p.2.1 + (b * z.im) • p.2.2 - f z = _
    abel
  rw [he]
  calc
    _ ≤ ‖b • p.1 + (b * z.re) • p.2.1‖ + ‖(b * z.im) • p.2.2‖ := norm_add_le _ _
    _ ≤ (‖b • p.1‖ + ‖(b * z.re) • p.2.1‖) + ‖(b * z.im) • p.2.2‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ ≤ (‖p‖ + ‖p‖) + ‖p‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
      rw [abs_of_nonneg h₀]
      exact add_le_add
        (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans hp₁)
          ((mul_le_of_le_one_left (norm_nonneg _) hc₁).trans hp₂))
        ((mul_le_of_le_one_left (norm_nonneg _) hc₂).trans hp₃)
    _ = _ := by ring

/-- Relative general position in one 5-dimensional chart. Smooth approximation
fixes a closed collar first, and a single small triple then removes both
double points and rank defects on the complementary disk. -/
theorem relative_chart_embedding_of_local_disk_seed (f : ℂ → FiveSpace) (hf : Continuous f)
    {r R ε : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (hR : 1 < R) (hε : 0 < ε)
    (hSmooth : ContDiffOn ℝ ∞ f ({z | r < ‖z‖} ∩ ball 0 R))
    (hInj : InjOn f (closedBall 0 1 ∩ {z | r < ‖z‖}))
    (hRank : ∀ z ∈ closedBall 0 1 ∩ {z | r < ‖z‖}, Injective (fderiv ℝ f z)) :
    ∃ (r' : ℝ) (g : ℂ → FiveSpace), r < r' ∧ r' < 1 ∧ r' = (r + 1) / 2 ∧ ContDiff ℝ ∞ g ∧
      InjOn g (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, Injective (fderiv ℝ g z)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, dist (g z) (f z) < ε) ∧
      EqOn g f (closedBall 0 1 ∩ {z | r' ≤ ‖z‖}) := by
  let r' := (r + 1) / 2
  let a := (r + r') / 2
  have hrr : r < r' := by dsimp [r']; linarith
  have hr' : r' < 1 := by dsimp [r']; linarith
  have hra : r < a := by dsimp [a]; linarith
  have har : a < r' := by dsimp [a]; linarith
  have hrn : 0 ≤ r' := hr.trans hrr.le
  let R' := (1 + R) / 2
  have hR₁ : 1 < R' := by dsimp [R']; linarith
  have hR₂ : R' < R := by dsimp [R']; linarith
  let V : Set ℂ := {z | r < ‖z‖} ∩ ball 0 R
  let S : Set ℂ := {z | a ≤ ‖z‖} ∩ closedBall 0 R'
  have hU : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter isOpen_ball
  have hS : IsClosed S := (isClosed_le continuous_const continuous_norm).inter isClosed_closedBall
  have hN : V ∈ 𝓝ˢ S :=
    hU.mem_nhdsSet.mpr (fun _ hz => ⟨hra.trans_le hz.1,closedBall_subset_ball hR₂ hz.2⟩)
  obtain ⟨g,hg,hClose,hEq,_⟩ := hf.exists_contDiff_approx_and_eqOn ⊤
    (ε := fun _ => ε/2) continuous_const (fun _ => half_pos hε) hS hN hSmooth
  let b := radialCutoff r'
  have hSmallInj : InjOn g (closedBall (0 : ℂ) 1 ∩ {z | b z = 0}) := by
    intro x hx y hy he
    have hxr := (radialCutoff_eq_zero_iff hrn x).mp hx.2
    have hyr := (radialCutoff_eq_zero_iff hrn y).mp hy.2
    exact hInj ⟨hx.1,hrr.trans_le hxr⟩ ⟨hy.1,hrr.trans_le hyr⟩
      ((hEq ⟨har.le.trans hxr, closedBall_subset_closedBall hR₁.le hx.1⟩).symm.trans
        (he.trans (hEq ⟨har.le.trans hyr, closedBall_subset_closedBall hR₁.le hy.1⟩)))
  have hSmallRank (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1 ∩ {z | b z = 0}) :
      Injective (fderiv ℝ g z) := by
    have hzr := (radialCutoff_eq_zero_iff hrn z).mp hz.2
    have hO : IsOpen ({x : ℂ | a < ‖x‖} ∩ ball 0 R') :=
      (isOpen_lt continuous_const continuous_norm).inter isOpen_ball
    have he : g =ᶠ[𝓝 z] f := by
      have hzO : z ∈ {x : ℂ | a < ‖x‖} ∩ ball 0 R' :=
        ⟨har.trans_le hzr,closedBall_subset_ball hR₁ hz.1⟩
      filter_upwards [hO.mem_nhds hzO] with x hx
      exact hEq ⟨show a ≤ ‖x‖ from le_of_lt hx.1,ball_subset_closedBall hx.2⟩
    rw [he.fderiv_eq (𝕜 := ℝ)]
    exact hRank z ⟨hz.1,hrr.trans_le hzr⟩
  obtain ⟨p,hp,hpi,hpr⟩ := exists_small_chartPerturb_embedding hg (radialCutoff_smooth r')
    (fun _ => Real.smoothTransition.nonneg _) (closedBall 0 1) hSmallInj hSmallRank
    (show 0 < ε/6 by positivity)
  refine ⟨r',chartPerturb g b p,hrr,hr',rfl,chartPerturb_smooth hg (radialCutoff_smooth r') p,
    hpi,hpr,?_,?_⟩
  · intro z hz
    have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hA := chartPerturb_small g r' p hz'
    have hB := hClose z
    exact (dist_triangle _ (g z) _).trans_lt (by linarith)
  · intro z hz
    have hz' : r' ≤ ‖z‖ := hz.2
    exact (chartPerturb_of_zero ((radialCutoff_eq_zero_iff hrn z).mpr hz')).trans
      (hEq ⟨har.le.trans hz',closedBall_subset_closedBall hR₁.le hz.1⟩)


theorem relative_chart_embedding_of_disk_seed (f : ℂ → FiveSpace) (hf : Continuous f)
    {r ε : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (hε : 0 < ε)
    (hSmooth : ContDiffOn ℝ ∞ f {z | r < ‖z‖})
    (hInj : InjOn f (closedBall 0 1 ∩ {z | r < ‖z‖}))
    (hRank : ∀ z ∈ closedBall 0 1 ∩ {z | r < ‖z‖}, Injective (fderiv ℝ f z)) :
    ∃ (r' : ℝ) (g : ℂ → FiveSpace), r < r' ∧ r' < 1 ∧ ContDiff ℝ ∞ g ∧
      InjOn g (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, Injective (fderiv ℝ g z)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, dist (g z) (f z) < ε) ∧
      EqOn g f {z | r' ≤ ‖z‖} := by
  obtain ⟨r',g,hrr,hR,_,hg,hi,hd,hDist,hEq⟩ :=
    relative_chart_embedding_of_local_disk_seed f hf hr hr₁ (show 1 < (2 : ℝ) by norm_num)
      hε (hSmooth.mono inter_subset_left) hInj hRank
  let g' (z : ℂ) := if ‖z‖ < 1 then g z else f z
  have ha : r' < (r' + 1) / 2 := by linarith
  have hloc : ∀ z : ℂ, r' < ‖z‖ → g' =ᶠ[𝓝 z] f := by
    intro z hz
    have ho : IsOpen {x : ℂ | r' < ‖x‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [ho.mem_nhds hz] with w hw
    by_cases h : ‖w‖ < 1
    · exact (if_pos h).trans (hEq ⟨mem_closedBall_zero_iff.mpr h.le,hw.le⟩)
    · exact if_neg h
  have hl : ∀ z : ℂ, ‖z‖ < 1 → g' =ᶠ[𝓝 z] g := by
    intro z hz
    have ho : IsOpen {x : ℂ | ‖x‖ < 1} := isOpen_lt continuous_norm continuous_const
    filter_upwards [ho.mem_nhds hz] with w hw
    exact if_pos hw
  have he : EqOn g' g (closedBall (0 : ℂ) 1) := by
    intro z hz
    by_cases hz' : ‖z‖ < 1
    · exact if_pos hz'
    · exact (if_neg hz').trans (hEq ⟨hz,hR.le.trans (le_of_not_gt hz')⟩).symm
  refine ⟨r',g',hrr,hR,contDiff_iff_contDiffAt.mpr ?_,hi.congr he.symm,?_,?_,?_⟩
  · intro z
    by_cases hz : ‖z‖ < 1
    · exact hg.contDiffAt.congr_of_eventuallyEq (hl z hz)
    · have hz' := hR.trans_le (le_of_not_gt hz)
      have ho : IsOpen {x : ℂ | r < ‖x‖} := isOpen_lt continuous_const continuous_norm
      exact ((hSmooth z (hrr.trans hz')).contDiffAt (ho.mem_nhds (hrr.trans hz'))).congr_of_eventuallyEq
        (hloc z hz')
  · intro z hz
    by_cases hz' : ‖z‖ < 1
    · rw [(hl z hz').fderiv_eq (𝕜 := ℝ)]
      exact hd z hz
    · have ht := hR.trans_le (le_of_not_gt hz')
      rw [(hloc z ht).fderiv_eq (𝕜 := ℝ)]
      exact hRank z ⟨hz,hrr.trans ht⟩
  · intro z hz
    rw [he hz]
    exact hDist z hz
  · intro z hz
    by_cases hz' : ‖z‖ < 1
    · exact (if_pos hz').trans (hEq ⟨mem_closedBall_zero_iff.mpr hz'.le,hz⟩)
    · exact if_neg hz'

end Poincare4D.H1.Handle.I3C
