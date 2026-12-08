import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00E1A_StereoCharts4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_01A_StereoChartsAndCaps4D

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- A smooth change of radial variable which fixes the whole prescribed collar
on a neighborhood and confines every positive argument to the local chart. -/
theorem gpt30_collar_radius_compression :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Ioi 0) ∧ StrictMonoOn f (Ioi 0) ∧
      MapsTo f (Ioi 0) (Ioo 0 (1 + 1/8)) ∧ ∀ x ≤ 69/64, f x = x := by
  let w (x : ℝ) := Real.smoothTransition (64*x-69)
  let b (x : ℝ) := 71/64 + (1 - 1/(1+x))/128
  let f (x : ℝ) := (1-w x)*x + w x*b x
  have w0 (x : ℝ) : 0 ≤ w x := Real.smoothTransition.nonneg _
  have w1 (x : ℝ) : w x ≤ 1 := Real.smoothTransition.le_one _
  have wm : Monotone w := fun _ _ h => Real.smoothTransition.monotone (by linarith)
  have flat {x : ℝ} (hx : 70/64 ≤ x) : w x = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have bounds {x : ℝ} (h : 0 < x) : 71/64 < b x ∧ b x < 1 + 1/8 := by
    have hinv : 1/(1+x) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hpos : 0 < 1/(1+x) := by positivity
    dsimp [b]; constructor <;> linarith
  have bm {x y : ℝ} (hx : 0 < x) (hxy : x < y) : b x < b y := by
    have h := one_div_lt_one_div_of_lt (by linarith : 0 < 1+x) (by linarith : 1+x < 1+y)
    dsimp [b]; linarith
  have before {x : ℝ} (hx : 0 < x) (hlt : x < 70/64) : x ≤ b x := by
    linarith [(bounds hx).1]
  have upper {x : ℝ} (hx : 0 < x) : f x ≤ b x := by
    by_cases h : x < 70/64
    · dsimp only [f]; nlinarith only [mul_nonneg (sub_nonneg.mpr (w1 x))
          (sub_nonneg.mpr (before hx h))]
    · simp [f, flat (le_of_not_gt h)]
  have smoothW : ContDiff ℝ ∞ w :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have smoothB : ContDiffOn ℝ ∞ b (Ioi 0) := by
    apply contDiffOn_const.add
    apply ContDiffOn.div_const
    apply contDiffOn_const.sub
    exact contDiffOn_const.div (contDiffOn_const.add contDiffOn_id)
      (fun x hx => by have h : 0 < x := hx; linarith)
  refine ⟨f, ((contDiffOn_const.sub smoothW.contDiffOn).mul contDiffOn_id).add
    (smoothW.contDiffOn.mul smoothB), ?_, ?_, ?_⟩
  · intro x hx y _ hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hx'.trans hxy
    have hb := bm hx' hxy
    by_cases ht : y < 70/64
    · have hweighted : f x < (1-w x)*y + w x*b y := by
        by_cases hw : w x = 1
        · simpa [f, hw] using hb
        · dsimp only [f]
          nlinarith only [mul_pos (sub_pos.mpr (lt_of_le_of_ne (w1 x) hw)) (sub_pos.mpr hxy),
            mul_nonneg (w0 x) (sub_nonneg.mpr hb.le)]
      apply lt_of_lt_of_le hweighted
      dsimp only [f]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (wm hxy.le))
        (sub_nonneg.mpr (before hy' ht))]
    · simpa [f, flat (le_of_not_gt ht)] using (upper hx').trans_lt hb
  · intro x hx
    have hp : 0 < x := hx
    refine ⟨?_, (upper hp).trans_lt (bounds hp).2⟩
    by_cases h : x < 70/64
    · apply hp.trans_le
      dsimp only [f]; nlinarith only [mul_nonneg (w0 x) (sub_nonneg.mpr (before hp h))]
    · have : 0 < b x := by linarith [(bounds hp).1]
      simpa [f, flat (le_of_not_gt h)] using this
  · intro x hx
    have hw : w x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [f, hw]


/-- Exact local radial contract of `s31s_exists_tiny_stereo_puncture`. -/
def Gpt30LocalStereoPuncture : Prop :=
  ∀ {r_dom : ℝ} (_hr_dom : 0 < r_dom)
    {g : Euc 2 → Euc 2} (_hg_cd : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc 2) r_dom))
    (_hg_0 : g 0 = 0)
    (_hg_bij : Function.Bijective (fderiv ℝ g 0)),
    ∃ (flipY : Bool) (r_tiny δ_σ : ℝ) (r_rad : ℝ → ℝ) (σ_tiny : Euc 2 → Euc 3),
      0 < r_tiny ∧ 4 * r_tiny < r_dom ∧
      0 < δ_σ ∧ δ_σ ≤ 1 / 16 ∧
      ContDiffOn ℝ ∞ r_rad (Set.Ioi (0 : ℝ)) ∧
      StrictAntiOn r_rad (Set.Ioo (0 : ℝ) (1 + 1 / 8)) ∧
      (∀ ρ, 0 < ρ → ρ < 1 + 1 / 8 → 0 < r_rad ρ) ∧
      r_rad 1 = r_tiny ∧
      (∀ ρ, 7 / 8 ≤ ρ → ρ ≤ 1 + δ_σ → r_rad ρ < r_dom / 2) ∧
      (∀ ρ, 7 / 8 ≤ ρ → ρ ≤ 1 + δ_σ → deriv r_rad ρ < 0) ∧
      ContDiffOn ℝ ∞ σ_tiny (Metric.ball (0 : Euc 2) (1 + δ_σ)) ∧
      (∀ u, ‖u‖ < 1 + δ_σ → ‖σ_tiny u‖ = 1) ∧
      (∀ u, ‖u‖ < 1 + δ_σ → Function.Injective (fderiv ℝ σ_tiny u)) ∧
      Set.InjOn σ_tiny (Metric.closedBall (0 : Euc 2) (1 + δ_σ / 2)) ∧
      (∀ u, ‖u‖ ≤ 1 / 2 →
        σ_tiny u = s31sRotZ swarmZeroAngle (s31sInvStereoPlus ((4 : ℝ) • s31sReflY flipY u))) ∧
      (∀ u, 7 / 8 ≤ ‖u‖ → ‖u‖ < 1 + δ_σ →
        σ_tiny u = s31sRotZ swarmZeroAngle (s31sInvStereoMinus (g (r_rad ‖u‖ • (‖u‖⁻¹ • u))))) ∧
      (∀ p : Euc 3, ‖p‖ = 1 →
        (p ∈ σ_tiny '' Metric.closedBall (0 : Euc 2) 1 ↔
          p ∉ (fun v => s31sRotZ swarmZeroAngle (s31sInvStereoMinus (g v))) ''
            Metric.ball (0 : Euc 2) r_tiny))

/-- Exact global radial contract of `childBWire_exists_tiny_stereo_puncture`. -/
def Gpt30GlobalStereoPuncture : Prop :=
  ∀ {r_dom : ℝ} (_hr_dom : 0 < r_dom)
    {g : Euc 2 → Euc 2} (_hg_cd : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc 2) r_dom))
    (_hg_0 : g 0 = 0)
    (_hg_bij : Function.Bijective (fderiv ℝ g 0)),
    ∃ (flipY : Bool) (r_tiny δ_σ : ℝ) (r_rad : ℝ → ℝ) (σ_tiny : Euc 2 → Euc 3),
      0 < r_tiny ∧ 4 * r_tiny < r_dom ∧
      0 < δ_σ ∧ δ_σ ≤ 1 / 16 ∧
      ContDiffOn ℝ ∞ r_rad (Set.Ioi (0 : ℝ)) ∧
      StrictAntiOn r_rad (Set.Ioi (0 : ℝ)) ∧
      (∀ ρ, 0 < ρ → 0 < r_rad ρ) ∧
      r_rad 1 = r_tiny ∧
      (∀ ρ, 7 / 8 ≤ ρ → ρ ≤ 1 + δ_σ → r_rad ρ < r_dom / 2) ∧
      (∀ ρ, 7 / 8 ≤ ρ → ρ ≤ 1 + δ_σ → deriv r_rad ρ < 0) ∧
      ContDiffOn ℝ ∞ σ_tiny (Metric.ball (0 : Euc 2) (1 + δ_σ)) ∧
      (∀ u, ‖u‖ < 1 + δ_σ → ‖σ_tiny u‖ = 1) ∧
      (∀ u, ‖u‖ < 1 + δ_σ → Function.Injective (fderiv ℝ σ_tiny u)) ∧
      Set.InjOn σ_tiny (Metric.closedBall (0 : Euc 2) (1 + δ_σ / 2)) ∧
      (∀ u, ‖u‖ ≤ 1 / 2 →
        σ_tiny u = childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • childBWireReflY flipY u))) ∧
      (∀ u, 7 / 8 ≤ ‖u‖ → ‖u‖ < 1 + δ_σ →
        σ_tiny u = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g (r_rad ‖u‖ • (‖u‖⁻¹ • u))))) ∧
      (∀ p : Euc 3, ‖p‖ = 1 →
        (p ∈ σ_tiny '' Metric.closedBall (0 : Euc 2) 1 ↔
          p ∉ (fun v => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g v))) ''
            Metric.ball (0 : Euc 2) r_tiny)) ∧
      (∀ u, 1 / 2 ≤ ‖u‖ → ‖u‖ ≤ 1 →
        σ_tiny u ∉ (fun z => childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • childBWireReflY flipY z))) ''
          Metric.ball (0 : Euc 2) (1 / 2))

/-- Either author's proof supplies both frozen consumers. The local-to-global
direction leaves the actual spherical immersion and both of its marked charts
unchanged, extending only the auxiliary radial law outside the working collar. -/
theorem gpt30_stereo_puncture_contracts_equivalent :
    Gpt30LocalStereoPuncture ↔ Gpt30GlobalStereoPuncture := by
  constructor
  · intro supplied rDom hDom g hgd hg0 hgReg
    obtain ⟨flip, t, δ, radius, σ, ht, htR, hd, hd16, hrSmooth, hrAnti, hrPos,
      hr1, hrBound, hrDeriv, hSmooth, hNorm, hImm, hInj, hInner, hOuter, hRange⟩ :=
      supplied hDom hgd hg0 hgReg
    obtain ⟨f, hf, hMono, hMap, hFix⟩ := gpt30_collar_radius_compression
    have hEq {x : ℝ} (hx : x ≤ 1+δ) : f x = x := hFix x (by linarith)
    have hDeriv {x : ℝ} (hx : x ≤ 1+δ) : deriv (radius ∘ f) x = deriv radius x := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Iio_mem_nhds (show x < (69:ℝ)/64 by linarith)] with z hz
      exact congrArg radius (hFix z hz.le)
    refine ⟨flip,t,δ,radius ∘ f,σ,ht,htR,hd,hd16,
      hrSmooth.comp hf (fun _ hx => (hMap hx).1), ?_, ?_, ?_, ?_, ?_,
      hSmooth,hNorm,hImm,hInj,hInner,?_,hRange,?_⟩
    · intro x hx y hy hxy
      exact hrAnti (hMap hx) (hMap hy) (hMono hx hy hxy)
    · intro x hx
      exact hrPos _ (hMap hx).1 (hMap hx).2
    · simpa only [Function.comp_apply, hEq (show (1:ℝ) ≤ 1+δ by linarith)] using hr1
    · intro x hLo hHi
      simpa only [Function.comp_apply, hEq hHi] using hrBound x hLo hHi
    · intro x hLo hHi
      rw [hDeriv hHi]
      exact hrDeriv x hLo hHi
    · intro u hLo hHi
      simp only [Function.comp_apply, hEq hHi.le]
      exact hOuter u hLo hHi
    · intro u hu1 hu2
      rintro ⟨z, hz, hh⟩
      have hz' := mem_ball_zero_iff.mp hz
      have value : σ z = σ u := (hInner z hz'.le).trans hh
      have eq := hInj (mem_closedBall_zero_iff.mpr (by linarith : ‖z‖ ≤ 1+δ/2))
        (mem_closedBall_zero_iff.mpr (by linarith : ‖u‖ ≤ 1+δ/2)) value
      exact (not_lt_of_ge hu1) (eq ▸ hz')
  · intro supplied rDom hDom g hgd hg0 hgReg
    obtain ⟨flip,t,δ,radius,σ,ht,htR,hd,hd16,hrSmooth,hrAnti,hrPos,hr1,
      hrBound,hrDeriv,hSmooth,hNorm,hImm,hInj,hInner,hOuter,hRange,_⟩ :=
      supplied hDom hgd hg0 hgReg
    exact ⟨flip,t,δ,radius,σ,ht,htR,hd,hd16,hrSmooth,
      (fun _ hx _ hy hxy => hrAnti hx.1 hy.1 hxy), (fun x hx _ => hrPos x hx),
      hr1,hrBound,hrDeriv,hSmooth,hNorm,hImm,hInj,hInner,hOuter,hRange⟩

#print axioms gpt30_stereo_puncture_contracts_equivalent
end Poincare4DModern.Core
