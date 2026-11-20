import I3CChartParameters
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
set_option autoImplicit false
open Set Filter Function Metric
open scoped ContDiff

namespace Poincare4D.H1.Handle.I3C

private def xCoeff (b : ℂ → ℝ) (x : ℂ) : ℝ := b x * x.re
private def yCoeff (b : ℂ → ℝ) (x : ℂ) : ℝ := b x * x.im

private theorem xCoeff_smooth {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (xCoeff b) := hb.mul Complex.reCLM.contDiff

private theorem yCoeff_smooth {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (yCoeff b) := hb.mul Complex.imCLM.contDiff

private theorem xCoeff_deriv {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) (x v : ℂ) :
    fderiv ℝ (xCoeff b) x v = b x * v.re + (fderiv ℝ b x v) * x.re := by
  have h := ((hb.differentiable (by simp) x).hasFDerivAt.mul
    (Complex.reCLM.hasFDerivAt (x := x))).fderiv
  change fderiv ℝ (b * ⇑Complex.reCLM) x v = _
  simpa [add_apply, smul_apply, smul_eq_mul, mul_comm] using (DFunLike.congr_fun h v)

private theorem yCoeff_deriv {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) (x v : ℂ) :
    fderiv ℝ (yCoeff b) x v = b x * v.im + (fderiv ℝ b x v) * x.im := by
  have h := ((hb.differentiable (by simp) x).hasFDerivAt.mul
    (Complex.imCLM.hasFDerivAt (x := x))).fderiv
  change fderiv ℝ (b * ⇑Complex.imCLM) x v = _
  simpa [add_apply, smul_apply, smul_eq_mul, mul_comm] using (DFunLike.congr_fun h v)

private theorem pair_coeff_ne {b : ℂ → ℝ} {x y : ℂ} (hn : x ≠ y)
    (h : b x ≠ 0 ∨ b y ≠ 0) :
    b x - b y ≠ 0 ∨ xCoeff b x - xCoeff b y ≠ 0 ∨
      yCoeff b x - yCoeff b y ≠ 0 := by
  by_contra! hz
  obtain ⟨h₀,h₁,h₂⟩ := hz
  have he : b x = b y := sub_eq_zero.mp h₀
  have hbx : b x ≠ 0 := h.elim id (fun hy hx => hy (he.symm.trans hx))
  apply hn
  apply Complex.ext
  · have h' := sub_eq_zero.mp h₁
    unfold xCoeff at h'
    rw [← he] at h'
    exact mul_left_cancel₀ hbx h'
  · have h' := sub_eq_zero.mp h₂
    unfold yCoeff at h'
    rw [← he] at h'
    exact mul_left_cancel₀ hbx h'

private theorem jet_coeff_ne {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b) {x v : ℂ}
    (hx : b x ≠ 0) (hv : v ≠ 0) :
    fderiv ℝ b x v ≠ 0 ∨ fderiv ℝ (xCoeff b) x v ≠ 0 ∨
      fderiv ℝ (yCoeff b) x v ≠ 0 := by
  by_contra! h
  obtain ⟨h₀,h₁,h₂⟩ := h
  rw [xCoeff_deriv hb, h₀, zero_mul, add_zero] at h₁
  rw [yCoeff_deriv hb, h₀, zero_mul, add_zero] at h₂
  apply hv
  apply Complex.ext
  · simpa using (mul_eq_zero.mp h₁).resolve_left hx
  · simpa using (mul_eq_zero.mp h₂).resolve_left hx

private theorem jet_smooth {f : ℂ → FiveSpace} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 1 (fun p : ℂ × ℂ => fderiv ℝ f p.1 p.2) :=
  ((hf.fderiv_right (m := 1) (by simp)).comp contDiff_fst).clm_apply contDiff_snd

private theorem scalar_jet_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 1 (fun p : ℂ × ℂ => fderiv ℝ f p.1 p.2) :=
  ((hf.fderiv_right (m := 1) (by simp)).comp contDiff_fst).clm_apply contDiff_snd

def chartPerturb (f : ℂ → FiveSpace) (b : ℂ → ℝ) (p : TripleParameter) (x : ℂ) : FiveSpace :=
  f x + b x • p.1 + xCoeff b x • p.2.1 + yCoeff b x • p.2.2

theorem chartPerturb_of_zero {f : ℂ → FiveSpace} {b : ℂ → ℝ} {p : TripleParameter} {x : ℂ}
    (h : b x = 0) : chartPerturb f b p x = f x := by
  simp [chartPerturb,xCoeff,yCoeff,h]

theorem chartPerturb_smooth {f : ℂ → FiveSpace} {b : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ContDiff ℝ ∞ b) (p : TripleParameter) : ContDiff ℝ ∞ (chartPerturb f b p) :=
  ((hf.add (hb.smul contDiff_const)).add ((xCoeff_smooth hb).smul contDiff_const)).add
    ((yCoeff_smooth hb).smul contDiff_const)

theorem chartPerturb_jet {f : ℂ → FiveSpace} {b : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ContDiff ℝ ∞ b) (p : TripleParameter) (x v : ℂ) :
    fderiv ℝ (chartPerturb f b p) x v = fderiv ℝ f x v + (fderiv ℝ b x v) • p.1 +
      (fderiv ℝ (xCoeff b) x v) • p.2.1 + (fderiv ℝ (yCoeff b) x v) • p.2.2 := by
  have hd := ((((hf.differentiable (by simp) x).hasFDerivAt.add
    ((hb.differentiable (by simp) x).hasFDerivAt.smul_const p.1)).add
    (((xCoeff_smooth hb).differentiable (by simp) x).hasFDerivAt.smul_const p.2.1)).add
    (((yCoeff_smooth hb).differentiable (by simp) x).hasFDerivAt.smul_const p.2.2)).fderiv
  exact DFunLike.congr_fun hd v

/-- One small relative perturbation excludes both doubled points and
rank defects. The fixed closed set may be an arbitrary zero locus of the bump. -/
theorem exists_small_chartPerturb_embedding {f : ℂ → FiveSpace} {b : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b) (hb₀ : ∀ x, 0 ≤ b x) (D : Set ℂ)
    (hInj : InjOn f (D ∩ {x | b x = 0}))
    (hRank : ∀ x ∈ D ∩ {x | b x = 0}, Injective (fderiv ℝ f x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : TripleParameter, ‖p‖ < ε ∧ InjOn (chartPerturb f b p) D ∧
      ∀ x ∈ D, Injective (fderiv ℝ (chartPerturb f b p) x) := by
  let coeff (g : ℂ → ℝ) (j : Bool) (x : ℂ × ℂ) : ℝ :=
    if j then fderiv ℝ g x.1 x.2 else g x.1 - g x.2
  let rhs (j : Bool) (x : ℂ × ℂ) : FiveSpace :=
    if j then -fderiv ℝ f x.1 x.2 else f x.2 - f x.1
  have hCoeff (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g) (j : Bool) : ContDiff ℝ 1 (coeff g j) := by
    cases j
    · exact ((hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp contDiff_fst).sub
        ((hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp contDiff_snd)
    · exact scalar_jet_smooth hg
  have hRhs (j : Bool) : ContDiff ℝ 1 (rhs j) := by
    cases j
    · exact ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp contDiff_snd).sub
        ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp contDiff_fst)
    · exact (jet_smooth hf).neg
  have hDim : Module.finrank ℝ (ℂ × ℂ) < 5 := by simp [Module.finrank_prod]
  obtain ⟨p,hp,hGood⟩ := exists_small_good_triple (coeff b) (coeff (xCoeff b)) (coeff (yCoeff b))
    rhs (hCoeff b hb) (hCoeff _ (xCoeff_smooth hb)) (hCoeff _ (yCoeff_smooth hb))
    hRhs hDim hε
  let F := chartPerturb f b p
  refine ⟨p,hp,?_,?_⟩
  · intro x hx y hy he
    by_contra hne
    by_cases hAct : b x ≠ 0 ∨ b y ≠ 0
    · have hNZ := pair_coeff_ne hne hAct
      apply hGood false (x,y) hNZ
      change (b x - b y) • p.1 + (xCoeff b x - xCoeff b y) • p.2.1 +
        (yCoeff b x - yCoeff b y) • p.2.2 = f y - f x
      calc
        _ = F x - F y + (f y - f x) := by
          dsimp [F,chartPerturb]
          simp only [sub_smul]
          abel
        _ = _ := by
          change F x = F y at he
          rw [he,sub_self,zero_add]
    · push Not at hAct
      have he' := (chartPerturb_of_zero (f := f) (p := p) hAct.1).symm.trans
        (he.trans (chartPerturb_of_zero hAct.2))
      exact hne (hInj ⟨hx,hAct.1⟩ ⟨hy,hAct.2⟩ he')
  · intro x hx
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hne
    by_cases hAct : b x = 0
    · have hm : IsLocalMin b x :=
        Filter.Eventually.of_forall (fun y => hAct.symm ▸ hb₀ y)
      have hd := chartPerturb_jet hf hb p x v
      rw [hm.fderiv_eq_zero, xCoeff_deriv hb, yCoeff_deriv hb, hAct] at hd
      simp [hm.fderiv_eq_zero] at hd
      exact hne (hRank x ⟨hx,hAct⟩ (by rw [map_zero, ← hd]; exact hv))
    · apply hGood true (x,v) (jet_coeff_ne hb hAct hne)
      change (fderiv ℝ b x v) • p.1 + (fderiv ℝ (xCoeff b) x v) • p.2.1 +
        (fderiv ℝ (yCoeff b) x v) • p.2.2 = -fderiv ℝ f x v
      have he := (chartPerturb_jet hf hb p x v).symm.trans hv
      apply eq_neg_of_add_eq_zero_left
      calc
        _ = fderiv ℝ f x v + (fderiv ℝ b x v) • p.1 +
          (fderiv ℝ (xCoeff b) x v) • p.2.1 + (fderiv ℝ (yCoeff b) x v) • p.2.2 := by abel
        _ = 0 := he

end Poincare4D.H1.Handle.I3C
