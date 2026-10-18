import WhitneyGeneralPosition

/-! The initial Whitney disk need not be immersed. This file constructs
arbitrarily small linear perturbations of an arbitrary smooth plane-to-four-
space map which are immersed everywhere. The two choices avoid images of
dimensions two and three, using the already proved equal-dimensional Sard
theorem. No injectivity of the original derivative is assumed.

The later relative construction must preserve the prescribed boundary germ;
the unrestricted perturbation alone is not an admissible Whitney disk. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.WhitneyImmersionApproximation
open Set Filter Metric Topology
open WhitneyGeneralPosition
open scoped ContDiff

theorem fderiv_not_injective_of_constant_direction
    {F : Ambient → Ambient} (hF : Differentiable ℝ F)
    (a : Ambient) (ha : a ≠ 0)
    (hconstant : ∀ (p : Ambient) (t : ℝ), F (p + t • a) = F p) (p : Ambient) :
    ¬ Function.Injective (fderiv ℝ F p) := by
  have hpath : HasDerivAt (fun t : ℝ => p + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add p
  have hd : HasDerivAt (fun t : ℝ => F (p + t • a)) (fderiv ℝ F p a) 0 :=
    (hF p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp)
  have heq : (fun t : ℝ => F (p + t • a)) = (fun _ => F p) := funext (hconstant p)
  rw [heq] at hd
  have hz : fderiv ℝ F p a = 0 := hd.unique (hasDerivAt_const (0 : ℝ) (F p))
  intro hinj
  exact ha (hinj (hz.trans (map_zero (fderiv ℝ F p)).symm))

/-- A smooth map with a fixed nonzero derivative kernel direction has dense
complement of its image. This uses the existing actual Sard proof. -/
theorem dense_compl_range_of_constant_direction
    {F : Ambient → Ambient} (hF : Differentiable ℝ F)
    (a : Ambient) (ha : a ≠ 0)
    (hconstant : ∀ (p : Ambient) (t : ℝ), F (p + t • a) = F p) :
    Dense (range F)ᶜ := by
  apply (dense_regular_values hF).mono
  intro v hv hmem
  obtain ⟨p, hp⟩ := hmem
  exact fderiv_not_injective_of_constant_direction hF a ha hconstant p (hv p hp).1

def affinePerturb (δ : ℂ → Ambient) (v w : Ambient) (z : ℂ) : Ambient :=
  δ z + z.re • v + z.im • w

theorem contDiff_affinePerturb {δ : ℂ → Ambient} (hδ : ContDiff ℝ ∞ δ)
    (v w : Ambient) : ContDiff ℝ ∞ (affinePerturb δ v w) :=
  (hδ.add (Complex.reCLM.contDiff.smul contDiff_const)).add
    (Complex.imCLM.contDiff.smul contDiff_const)

theorem fderiv_affinePerturb {δ : ℂ → Ambient} (hδ : ContDiff ℝ ∞ δ)
    (v w : Ambient) (z : ℂ) :
    fderiv ℝ (affinePerturb δ v w) z =
      fderiv ℝ δ z + Complex.reCLM.smulRight v + Complex.imCLM.smulRight w :=
  (((hδ.differentiable (by simp) z).hasFDerivAt.add
    (Complex.reCLM.hasFDerivAt.smul_const v)).add
    (Complex.imCLM.hasFDerivAt.smul_const w)).fderiv

/-- Arbitrarily small constant column corrections produce an actual immersion
on the entire plane, even when the original smooth map has critical points. -/
theorem exists_small_affine_immersion (δ : ℂ → Ambient) (hδ : ContDiff ℝ ∞ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v w : Ambient, ‖v‖ < ε ∧ ‖w‖ < ε ∧
      ∀ z, Function.Injective (fderiv ℝ (affinePerturb δ v w) z) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ δ) := hδ.fderiv_right (by simp)
  let F₁ : Ambient → Ambient := fun p => -(fderiv ℝ δ p.1) 1
  have hF₁ : ContDiff ℝ ∞ F₁ :=
    ((hD.comp contDiff_fst).clm_apply contDiff_const).neg
  have hdense₁ : Dense (range F₁)ᶜ :=
    dense_compl_range_of_constant_direction (hF₁.differentiable (by simp))
      (0,Complex.I) (by simp) (by intro p t; simp [F₁])
  obtain ⟨v,hv,hvsmall⟩ := hdense₁.exists_mem_open isOpen_ball
    (nonempty_ball.mpr hε : (ball (0 : Ambient) ε).Nonempty)
  have hfirst (z : ℂ) : fderiv ℝ δ z 1 + v ≠ 0 := by
    intro hz
    apply hv
    refine ⟨(z,0), ?_⟩
    change -(fderiv ℝ δ z) 1 = v
    exact (eq_neg_of_add_eq_zero_right hz).symm
  let F₂ : Ambient → Ambient := fun p =>
    p.2.re • (fderiv ℝ δ p.1 1 + v) - fderiv ℝ δ p.1 Complex.I
  have hF₂ : ContDiff ℝ ∞ F₂ :=
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul
      (((hD.comp contDiff_fst).clm_apply contDiff_const).add contDiff_const)).sub
      ((hD.comp contDiff_fst).clm_apply contDiff_const)
  have hdense₂ : Dense (range F₂)ᶜ :=
    dense_compl_range_of_constant_direction (hF₂.differentiable (by simp))
      (0,Complex.I) (by simp) (by intro p t; simp [F₂])
  obtain ⟨w,hw,hwsmall⟩ := hdense₂.exists_mem_open isOpen_ball
    (nonempty_ball.mpr hε : (ball (0 : Ambient) ε).Nonempty)
  have hpair (z : ℂ) : LinearIndependent ℝ
      (![fderiv ℝ δ z 1 + v,fderiv ℝ δ z Complex.I + w] : Fin 2 → Ambient) := by
    apply (LinearIndependent.pair_iff' (hfirst z)).mpr
    intro a ha
    apply hw
    refine ⟨(z,(a : ℂ)),?_⟩
    change a • (fderiv ℝ δ z 1 + v) - fderiv ℝ δ z Complex.I = w
    rw [ha]
    abel
  refine ⟨v,w,mem_ball_zero_iff.mp hvsmall,mem_ball_zero_iff.mp hwsmall,?_⟩
  intro z
  let L := fderiv ℝ (affinePerturb δ v w) z
  have hL : LinearIndependent ℝ (L ∘ Complex.basisOneI) := by
    convert hpair z using 1
    funext i
    fin_cases i <;> simp [L,fderiv_affinePerturb hδ,Complex.basisOneI]
  exact LinearMap.injective_of_linearIndependent Complex.basisOneI.span_eq hL

end Poincare4D.CoreReembedding.WhitneyImmersionApproximation
