import WholeUpperComparisonContract

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.EndLocalRounding
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

/-- Boundary Morse rounding with the actual LINEAR inward coordinate retained.
The radial cutoff uses rho²+2t, the squared positive-coordinate extension. -/
def endRounded {n k : ℕ} (hk : k≤n) (c ε r δ R₀ R₁ : ℝ)
    (z : MorseModel n × ℝ) : ℝ :=
  modelAttachedFunction hk c ε r δ z.1 + z.2 +
    (morseNormalForm hk c z.1+ε-modelAttachedFunction hk c ε r δ z.1)*
      Real.smoothTransition ((morseNorm n z.1^2+2*z.2-R₀^2)/(R₁^2-R₀^2))

def endFamily {n k : ℕ} (hk : k≤n) (c ε r δ R₀ R₁ s : ℝ)
    (z : MorseModel n × ℝ) : ℝ :=
  (1-s)*(endRounded hk c ε r δ R₀ R₁ z-c)+
    s*(morseNormalForm hk c z.1+z.2-c-ε)

theorem endFamily_boundary {n k : ℕ} (hk : k≤n) (c ε r δ R₀ R₁ s : ℝ)
    (y : MorseModel n) :
    endFamily hk c ε r δ R₀ R₁ s (y,0)=modelSublevelFamily hk c ε r δ R₀ R₁ s y := by
  simp [endFamily,endRounded,modelSublevelFamily,modelRoundedFunction]

theorem endFamily_one {n k : ℕ} (hk : k≤n) (c ε r δ R₀ R₁ : ℝ)
    (z : MorseModel n × ℝ) :
    endFamily hk c ε r δ R₀ R₁ 1 z=morseNormalForm hk c z.1+z.2-c-ε := by
  simp [endFamily]

theorem endFamily_outside {n k : ℕ} (hk : k≤n) (c ε r δ R₀ R₁ s : ℝ)
    (hR : R₀<R₁) (hR₀ : 0≤R₀) (z : MorseModel n × ℝ)
    (hz : R₁^2≤morseNorm n z.1^2+2*z.2) :
    endFamily hk c ε r δ R₀ R₁ s z=
      morseNormalForm hk c z.1+z.2-c+ε*(1-2*s) := by
  have hden : 0<R₁^2-R₀^2 := by nlinarith
  have harg : 1≤(morseNorm n z.1^2+2*z.2-R₀^2)/(R₁^2-R₀^2) :=
    (one_le_div hden).mpr (by linarith)
  simp only [endFamily,endRounded,Real.smoothTransition.one_of_one_le harg]
  ring

theorem endFamily_boundary_regular {n k : ℕ} (hk : k≤n)
    (c ε r δ R₀ R₁ τ : ℝ) (hε : 0<ε) (hδ : 0<δ) (hδr : δ<r^2)
    (hR : R₀<R₁) (hR₀ : 0≤R₀) (hbig : 2*(r^2+2*ε+δ)≤R₀^2)
    (hδR : 40*δ<R₁^2-R₀^2)
    (hthin : 2*τ<min (min ε (r^2/2)) ((r^2-δ)/2))
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (y : MorseModel n)
    (hy : |endFamily hk c ε r δ R₀ R₁ s (y,0)|≤2*τ) :
    fderiv ℝ (fun y : MorseModel n => endFamily hk c ε r δ R₀ R₁ s (y,0)) y≠0 := by
  have heq : (fun y : MorseModel n => endFamily hk c ε r δ R₀ R₁ s (y,0))=
      modelSublevelFamily hk c ε r δ R₀ R₁ s := by
    funext y
    exact endFamily_boundary hk c ε r δ R₀ R₁ s y
  rw [heq]
  exact modelSublevelFamily_notCritical_of_strip hk c ε r δ R₀ R₁ τ
    hε hδ hδr hR hR₀ hbig hδR hthin s hs y
    (by simpa only [endFamily_boundary] using hy)

theorem endFamily_hasDerivAt_time {n k : ℕ} (hk : k≤n)
    (c ε r δ R₀ R₁ s : ℝ) (y : MorseModel n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => endFamily hk c ε r δ R₀ R₁ s (y,t))
      (1+2*(1-s)*(morseNormalForm hk c y+ε-modelAttachedFunction hk c ε r δ y)*
        (deriv Real.smoothTransition ((morseNorm n y^2+2*t-R₀^2)/(R₁^2-R₀^2)) /
          (R₁^2-R₀^2))) t := by
  have harg : HasDerivAt (fun t : ℝ => (morseNorm n y^2+2*t-R₀^2)/(R₁^2-R₀^2))
      (2/(R₁^2-R₀^2)) t := by
    convert ((((hasDerivAt_id t).const_mul 2).const_add (morseNorm n y^2)).sub_const
      (R₀^2)).div_const (R₁^2-R₀^2) using 1
    · funext x; dsimp
    · ring
  have htr := ((Real.smoothTransition.contDiff (n:=(⊤:ℕ∞))).differentiable
    (by simp)).differentiableAt.hasDerivAt.comp t harg
  have hround := (((hasDerivAt_id t).const_add (modelAttachedFunction hk c ε r δ y)).add
    (htr.const_mul (morseNormalForm hk c y+ε-modelAttachedFunction hk c ε r δ y))).sub_const c
  have hnormal := (((hasDerivAt_id t).const_add (morseNormalForm hk c y)).sub_const c).sub_const ε
  convert (hround.const_smul (1-s)).add (hnormal.const_smul s) using 1
  · funext x; dsimp [endFamily,endRounded,Function.comp_def]
  · ring

theorem endFamily_time_coefficient_pos {n k : ℕ} (hk : k≤n)
    (c ε r δ R₀ R₁ s : ℝ) (hδ : 0<δ)
    (hδR : 40*δ<R₁^2-R₀^2) (hs : s∈Icc (0:ℝ) 1)
    (y : MorseModel n) (t : ℝ) :
    0 < 1+2*(1-s)*(morseNormalForm hk c y+ε-modelAttachedFunction hk c ε r δ y)*
        (deriv Real.smoothTransition ((morseNorm n y^2+2*t-R₀^2)/(R₁^2-R₀^2)) /
          (R₁^2-R₀^2)) := by
  let C := morseNormalForm hk c y+ε-modelAttachedFunction hk c ε r δ y
  let σ := deriv Real.smoothTransition ((morseNorm n y^2+2*t-R₀^2)/(R₁^2-R₀^2)) /
    (R₁^2-R₀^2)
  have hden : 0<R₁^2-R₀^2 := by nlinarith
  have hC : -(δ/2)≤C := by
    have hcap := smoothCap_ge_sub_two_mul_eps (ε:=ε) (r:=r) (δ:=δ)
      (t:=‖negPart hk y‖^2) hδ
    dsimp [C,modelAttachedFunction]
    rw [morseNormalForm_split hk c y]
    linarith
  have hσ : 0≤σ := div_nonneg (smoothTransition_deriv_nonneg _) hden.le
  have hσle : σ≤40/(R₁^2-R₀^2) :=
    div_le_div_of_nonneg_right (Real.smoothTransition_deriv_le_forty _) hden.le
  have h1s : 0≤1-s := by linarith [hs.2]
  have hbs : (1-s)*σ≤40/(R₁^2-R₀^2) :=
    ((mul_le_of_le_one_left hσ (by linarith [hs.1])).trans hσle)
  have hmul := mul_le_mul_of_nonneg_right hC
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) h1s) hσ)
  have hbδ := mul_le_mul_of_nonneg_left hbs hδ.le
  have hfrac : 40*δ/(R₁^2-R₀^2)<1 := (div_lt_one hden).mpr hδR
  have hfrac' : δ*(40/(R₁^2-R₀^2))<1 := by
    rw [←mul_div_assoc,mul_comm δ 40]
    exact hfrac
  change 0<1+2*(1-s)*C*σ
  nlinarith only [hmul,hbδ,hfrac']

theorem contDiff_endRounded {n k : ℕ} (hk : k≤n) (c ε r δ R₀ R₁ : ℝ) :
    ContDiff ℝ (⊤:ℕ∞) (endRounded hk c ε r δ R₀ R₁) := by
  have hρ : ContDiff ℝ (⊤:ℕ∞) (fun y : MorseModel n => morseNorm n y^2) := by
    convert (contDiff_posPart_normSq hk).add (contDiff_negPart_normSq hk) using 1
    funext y
    exact morseNorm_sq_split hk y
  have hA := (contDiff_modelAttachedFunction hk c ε r δ).comp
    (contDiff_fst : ContDiff ℝ (⊤:ℕ∞) (Prod.fst : MorseModel n × ℝ → MorseModel n))
  have hN := (contDiff_morseNormalForm hk c).comp
    (contDiff_fst : ContDiff ℝ (⊤:ℕ∞) (Prod.fst : MorseModel n × ℝ → MorseModel n))
  have harg : ContDiff ℝ (⊤:ℕ∞) (fun z : MorseModel n × ℝ =>
      (morseNorm n z.1^2+2*z.2-R₀^2)/(R₁^2-R₀^2)) := by
    exact (((hρ.comp contDiff_fst).add (contDiff_snd.const_smul (2:ℝ))).sub
      contDiff_const).div_const _
  exact (hA.add contDiff_snd).add
    (((hN.add contDiff_const).sub hA).mul (Real.smoothTransition.contDiff.comp harg))

theorem contDiff_endFamily {n k : ℕ} (hk : k≤n) (c ε r δ R₀ R₁ s : ℝ) :
    ContDiff ℝ (⊤:ℕ∞) (endFamily hk c ε r δ R₀ R₁ s) := by
  have hR := contDiff_endRounded hk c ε r δ R₀ R₁
  have hN := (contDiff_morseNormalForm hk c).comp
    (contDiff_fst : ContDiff ℝ (⊤:ℕ∞) (Prod.fst : MorseModel n × ℝ → MorseModel n))
  exact ((hR.sub contDiff_const).const_smul (1-s)).add
    ((((hN.add contDiff_snd).sub contDiff_const).sub contDiff_const).const_smul s)

theorem endFamily_ambient_regular {n k : ℕ} (hk : k≤n)
    (c ε r δ R₀ R₁ s : ℝ) (hδ : 0<δ)
    (hδR : 40*δ<R₁^2-R₀^2) (hs : s∈Icc (0:ℝ) 1)
    (z : MorseModel n × ℝ) :
    fderiv ℝ (endFamily hk c ε r δ R₀ R₁ s) z≠0 := by
  have htime := endFamily_hasDerivAt_time hk c ε r δ R₀ R₁ s z.1 z.2
  have hpos := endFamily_time_coefficient_pos hk c ε r δ R₀ R₁ s hδ hδR hs z.1 z.2
  have hd := (contDiff_endFamily hk c ε r δ R₀ R₁ s).differentiable (by simp)
  have hcomp := hd.differentiableAt.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  intro hzero
  have heq := htime.unique hcomp
  change _ = fderiv ℝ (endFamily hk c ε r δ R₀ R₁ s) z (0,1) at heq
  rw [hzero, zero_apply] at heq
  exact hpos.ne' heq

theorem contDiff_jointEndFamily {n k : ℕ} (hk : k≤n) (c ε r δ R₀ R₁ : ℝ) :
    ContDiff ℝ (⊤:ℕ∞) (fun z : ℝ × (MorseModel n × ℝ) =>
      endFamily hk c ε r δ R₀ R₁ z.1 z.2) := by
  have hR := (contDiff_endRounded hk c ε r δ R₀ R₁).comp
    (contDiff_snd : ContDiff ℝ (⊤:ℕ∞) (Prod.snd : ℝ × (MorseModel n × ℝ) → _))
  have hN := (contDiff_morseNormalForm hk c).comp
    (contDiff_fst.comp (contDiff_snd :
      ContDiff ℝ (⊤:ℕ∞) (Prod.snd : ℝ × (MorseModel n × ℝ) → _)))
  exact ((contDiff_const.sub contDiff_fst).mul (hR.sub contDiff_const)).add
    (contDiff_fst.mul (((hN.add (contDiff_snd.comp contDiff_snd)).sub contDiff_const).sub
      contDiff_const))

#print axioms endFamily_boundary_regular
#print axioms endFamily_hasDerivAt_time
#print axioms endFamily_ambient_regular
#print axioms contDiff_jointEndFamily
end Poincare4D.EndLocalRounding
