import A9XLeftBend4

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.A9X
open GlobalSelfPlumbing (normalRadius)
open Thm51Rows34.R2

private theorem circle_hasDeriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => (Circle.exp y : ℂ)) ((Circle.exp x : ℂ) * Complex.I) x := by
  simpa only [Circle.coe_exp,id,Function.comp_def,one_mul] using
    (((Complex.hasDerivAt_exp ((x : ℂ) * Complex.I)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).mul_const Complex.I)).comp_ofReal)

private theorem circle_smooth : ContDiff ℝ ∞ (fun y : ℝ => (Circle.exp y : ℂ)) := by
  simp only [Circle.coe_exp]
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

private theorem polar_detect {r θ : ℝ × ℝ → ℝ} {p v : ℝ × ℝ}
    (hR : DifferentiableAt ℝ r p) (hθ : DifferentiableAt ℝ θ p) (hr : 0 < r p)
    (hz : fderiv ℝ (fun x => r x • (Circle.exp (θ x) : ℂ)) p v = 0) :
    fderiv ℝ r p v = 0 ∧ fderiv ℝ θ p v = 0 := by
  let q := (Circle.exp (θ p) : ℂ)
  let R := fderiv ℝ r p v
  let B := fderiv ℝ θ p v
  have he := (circle_hasDeriv (θ p)).hasFDerivAt.comp p hθ.hasFDerivAt
  have hd : HasFDerivAt (fun x => r x • (Circle.exp (θ x) : ℂ)) _ p :=
    hR.hasFDerivAt.smul he
  rw [hd.fderiv] at hz
  change (r p) • (B • (q * Complex.I)) + R • q = 0 at hz
  have hm : ((R : ℂ) + ((r p * B : ℝ) : ℂ) * Complex.I) * q = 0 := by
    convert hz using 1
    simp only [Complex.real_smul,Complex.ofReal_mul]
    ring
  have hq : q ≠ 0 := Circle.coe_ne_zero _
  have hn := (mul_eq_zero.mp hm).resolve_right hq
  have h₁ := congrArg Complex.re hn
  have h₂ := congrArg Complex.im hn
  simp [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im] at h₁
  simp [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im] at h₂
  exact ⟨h₁,h₂.resolve_left hr.ne'⟩

/-- The rounded sheet through the left bend is smooth of rank two for every
strictly positive cylinder time below its attaching end. -/
theorem leftBend_terminal_regular (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => leftBendRaw 1 p.1 p.2) (u.val,s) ∧
      Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => leftBendRaw 1 p.1 p.2) (u.val,s)) := by
  let p := (u.val,s)
  let P : ℝ × ℝ → ℝ := fun q => bendPositive (bendWidth q.1) q.2
  let r₁ : ℝ × ℝ → ℝ := fun q => q.1 * normalRadius + (2-q.1)*(P q - q.2)
  let r₂ : ℝ × ℝ → ℝ := fun q => q.1 * normalRadius
  let θ : ℝ × ℝ → ℝ := fun q => Real.pi/2 + P q
  let F := fun q : ℝ × ℝ => (r₁ q • (Circle.exp (θ q) : ℂ),r₂ q • (Circle.exp (θ q) : ℂ))
  have hEq : (fun q : ℝ × ℝ => leftBendRaw 1 q.1 q.2) = F := by
    funext q
    simp [leftBendRaw,leftBendRadius,leftBendAngle,movingBendPositive,P,r₁,r₂,θ,F]
  have hB : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (bendWidth q.1,q.2)) := by
    unfold bendWidth
    fun_prop
  have hP : ContDiffAt ℝ ∞ P p := by
    have hc : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => bendPositive q.1 q.2)
        ((fun q : ℝ × ℝ => (bendWidth q.1,q.2)) p) :=
      bendPositive_smooth (bendWidth_pos ⟨hu₀,hu₁⟩)
    exact hc.comp p hB.contDiffAt
  have hθ : ContDiffAt ℝ ∞ θ p := contDiffAt_const.add hP
  have h₂ : ContDiffAt ℝ ∞ r₂ p := contDiffAt_fst.mul contDiffAt_const
  have h₁ : ContDiffAt ℝ ∞ r₁ p :=
    h₂.add ((contDiffAt_const.sub contDiffAt_fst).mul (hP.sub contDiffAt_snd))
  have hphase := circle_smooth.contDiffAt.comp p hθ
  have hr₁ : 0 < r₁ p := by
    have h := leftBend_lower_radius (1 : unitInterval) u s
    change u.val*(7/64) ≤ leftBendRadius 1 u.val s at h
    simpa [r₁,p,P,leftBendRadius,movingBendPositive] using
      ((mul_pos hu₀ (by norm_num : (0 : ℝ) < 7/64)).trans_le h)
  have hr₂ : 0 < r₂ p := mul_pos hu₀ (by norm_num [normalRadius])
  rw [hEq]
  refine ⟨(h₁.smul hphase).prodMk (h₂.smul hphase),?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let f₁ : ℝ × ℝ → ℂ := fun q => r₁ q • (Circle.exp (θ q) : ℂ)
  let f₂ : ℝ × ℝ → ℂ := fun q => r₂ q • (Circle.exp (θ q) : ℂ)
  have df₁ : HasFDerivAt f₁ (fderiv ℝ f₁ p) p :=
    ((h₁.smul hphase).differentiableAt (by simp)).hasFDerivAt
  have df₂ : HasFDerivAt f₂ (fderiv ℝ f₂ p) p :=
    ((h₂.smul hphase).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ F p v = 0 at hv
  rw [(show HasFDerivAt F _ p from df₁.prodMk df₂).fderiv] at hv
  have hit₁ : fderiv ℝ f₁ p v = 0 := congrArg Prod.fst hv
  have hit₂ : fderiv ℝ f₂ p v = 0 := congrArg Prod.snd hv
  obtain ⟨ht,ha⟩ := polar_detect (h₂.differentiableAt (by simp))
    (hθ.differentiableAt (by simp)) hr₂ hit₂
  obtain ⟨hS,_⟩ := polar_detect (h₁.differentiableAt (by simp))
    (hθ.differentiableAt (by simp)) hr₁ hit₁
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hA : HasFDerivAt (fun q : ℝ × ℝ => q.1) A p := A.hasFDerivAt
  have hB : HasFDerivAt (fun q : ℝ × ℝ => q.2) B p := B.hasFDerivAt
  have hdP := (hP.differentiableAt (by simp)).hasFDerivAt
  have hdθ : HasFDerivAt θ (fderiv ℝ P p) p := hdP.const_add _
  have hdr₂ : HasFDerivAt r₂ (normalRadius • A) p := hA.mul_const _
  rw [hdθ.fderiv] at ha
  rw [hdr₂.fderiv] at ht
  change normalRadius * v.1 = 0 at ht
  have hV₁ : v.1 = 0 := (mul_eq_zero.mp ht).resolve_left (by norm_num [normalRadius])
  have hrd := hdr₂.add ((hA.const_sub 2).mul (hdP.sub hB))
  have hrd' : HasFDerivAt r₁ _ p := hrd
  rw [hrd'.fderiv] at hS
  change normalRadius*v.1 + ((2-p.1)*(fderiv ℝ P p v - v.2) + (P p-p.2)*(-v.1)) = 0 at hS
  rw [hV₁,ha] at hS
  have hV₂ : v.2 = 0 := by
    have he : (2-p.1)*(-v.2) = 0 := by linarith
    exact neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by
      change 2-u.val ≠ 0
      linarith [u.property.2]))
  exact Prod.ext hV₁ hV₂

end Poincare4D.A9X
