import ConnectedFingerModel

/-! A global smooth coordinate change identifies the negative-time connected
finger with the literal standard core. No ambient isotopy or extension theorem
is assumed. Both maps and all normal parameters are explicit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ConnectedFingerStart
open Set Metric Topology KinkyPlumbing
open scoped ContDiff Manifold

def forward (a : ℝ) (p : Ambient) : Ambient :=
  (⟨p.1.re ^ 2 + p.2.re, p.1.im⟩,
   ⟨p.1.re * (p.1.re ^ 2 - 1) + p.2.im, p.1.re * (p.1.im ^ 2 + a)⟩)

def backward (a : ℝ) (p : Ambient) : Ambient :=
  let x := p.2.im / (p.1.im ^ 2 + a)
  (⟨x, p.1.im⟩, ⟨p.1.re - x ^ 2, p.2.re - x * (x ^ 2 - 1)⟩)

theorem denominator_pos {a : ℝ} (ha : 0 < a) (y : ℝ) : 0 < y ^ 2 + a :=
  add_pos_of_nonneg_of_pos (sq_nonneg y) ha

theorem backward_forward {a : ℝ} (ha : 0 < a) (p : Ambient) :
    backward a (forward a p) = p := by
  have hn : p.1.im ^ 2 + a ≠ 0 := ne_of_gt (denominator_pos ha p.1.im)
  apply Prod.ext <;> apply Complex.ext <;>
    simp [forward, backward, mul_div_cancel_right₀ _ hn]

theorem forward_backward {a : ℝ} (ha : 0 < a) (p : Ambient) :
    forward a (backward a p) = p := by
  have hn : p.1.im ^ 2 + a ≠ 0 := ne_of_gt (denominator_pos ha p.1.im)
  apply Prod.ext <;> apply Complex.ext <;>
    simp [forward, backward, div_mul_cancel₀ _ hn]

theorem contDiff_forward (a : ℝ) : ContDiff ℝ ∞ (forward a) := by
  have hx : ContDiff ℝ ∞ (fun p : Ambient => p.1.re) :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have hy : ContDiff ℝ ∞ (fun p : Ambient => p.1.im) :=
    Complex.imCLM.contDiff.comp contDiff_fst
  have hu : ContDiff ℝ ∞ (fun p : Ambient => p.2.re) :=
    Complex.reCLM.contDiff.comp contDiff_snd
  have hv : ContDiff ℝ ∞ (fun p : Ambient => p.2.im) :=
    Complex.imCLM.contDiff.comp contDiff_snd
  exact (Complex.equivRealProdCLM.symm.contDiff.comp
    (((hx.pow 2).add hu).prodMk hy)).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp
      (((hx.mul ((hx.pow 2).sub contDiff_const)).add hv).prodMk
        (hx.mul ((hy.pow 2).add contDiff_const))))

theorem contDiff_backward {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (backward a) := by
  have hy : ContDiff ℝ ∞ (fun p : Ambient => p.1.im) :=
    Complex.imCLM.contDiff.comp contDiff_fst
  have hX : ContDiff ℝ ∞ (fun p : Ambient => p.1.re) :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have hZ : ContDiff ℝ ∞ (fun p : Ambient => p.2.re) :=
    Complex.reCLM.contDiff.comp contDiff_snd
  have hW : ContDiff ℝ ∞ (fun p : Ambient => p.2.im) :=
    Complex.imCLM.contDiff.comp contDiff_snd
  have hx : ContDiff ℝ ∞ (fun p : Ambient => p.2.im / (p.1.im ^ 2 + a)) :=
    hW.div ((hy.pow 2).add contDiff_const)
      (fun p => ne_of_gt (denominator_pos ha p.1.im))
  exact (Complex.equivRealProdCLM.symm.contDiff.comp (hx.prodMk hy)).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp
      ((hX.sub (hx.pow 2)).prodMk (hZ.sub (hx.mul ((hx.pow 2).sub contDiff_const)))))

def neighborhood {a : ℝ} (ha : 0 < a) : Ambient ≃ₜ Ambient where
  toFun := forward a
  invFun := backward a
  left_inv := backward_forward ha
  right_inv := forward_backward ha
  continuous_toFun := (contDiff_forward a).continuous
  continuous_invFun := (contDiff_backward ha).continuous

theorem neighborhood_zero {a : ℝ} (ha : 0 < a) (z : Plane) :
    neighborhood ha (z, 0) = ConnectedFinger.map (-a) z := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [neighborhood, forward, ConnectedFinger.map, -Complex.ofReal_pow]

theorem straightening_initial {a : ℝ} (ha : 0 < a) (z : Plane) :
    (neighborhood ha).symm (ConnectedFinger.map (-a) z) = (z, 0) := by
  rw [← neighborhood_zero ha, Homeomorph.symm_apply_apply]

theorem contDiff_neighborhood {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (neighborhood ha) := contDiff_forward a

theorem contDiff_straightening {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (neighborhood ha).symm := contDiff_backward ha

def smoothNeighborhood {a : ℝ} (ha : 0 < a) : Ambient ≃ₘ[ℝ] Ambient where
  toEquiv := (neighborhood ha).toEquiv
  contMDiff_toFun := (contDiff_neighborhood ha).contMDiff
  contMDiff_invFun := (contDiff_straightening ha).contMDiff

/-- The actual inverse coordinate change preserves injective differentials. -/
theorem injective_fderiv_straightening {a : ℝ} (ha : 0 < a) (p : Ambient) :
    Function.Injective (fderiv ℝ (neighborhood ha).symm p) := by
  have hf := (contDiff_neighborhood ha).differentiable (by simp)
  have hg := (contDiff_straightening ha).differentiable (by simp)
  have hd := fderiv_comp p (hf ((neighborhood ha).symm p)) (hg p)
  have he : (neighborhood ha) ∘ (neighborhood ha).symm = id := by
    funext q
    exact (neighborhood ha).apply_symm_apply q
  rw [he, fderiv_id] at hd
  have hl : Function.LeftInverse (fderiv ℝ (neighborhood ha) ((neighborhood ha).symm p))
      (fderiv ℝ (neighborhood ha).symm p) := by
    intro v
    exact congrArg (fun L : Ambient →L[ℝ] Ambient => L v) hd.symm
  exact hl.injective

end Poincare4D.CoreReembedding.ConnectedFingerStart
