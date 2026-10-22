import JunctionTarget

/-!
# CL-ACTUAL-SEAM-JUNCTION-ATLAS: exact junction formulas

Facts about the frozen junction definitions (`JunctionTarget.lean`), all from the original formulas.
- **Local polar data are the original local collar** (`patchCoord_jLocal`): the port patch coordinates of
  `jDisk (jLocal …)` are `crossParent`. At the right port this goes through `signedSwap`/`planeTwist`; the `2π` lift of
  the negative right port is invisible after `expI`.
- **Outside polar data are the original outside collar** (`jDisk_jOut`): `jDisk (jOut …)` is `parentCoord` at the
  lifted outside-arc parameter `x + 1` (`0 ≡ 1`) or `x` (`1/2`).
- **Face laws** (`jLocal_slice`, `jOut_slice`): on the junction slice `x = τ_j` both collars equal
  `jSlice j ζ = (⟨portRadius, normalRadius⟩, ⟨π/2 + s_j Re ζ / 2, Im ζ⟩)`. This uses the original port-face
  values `base_left`/`base_right`, `weight_gap`/`weight_neg_gap`, `gamma_zero`/`gamma_one` and
  `smoothstep 0 = 0`, `smoothstep 1 = 1`.
- **Smoothness at depth zero** (`cda_jLocal`, `cda_jOut`): the local collar formula is `C^∞` on the open set
  `goodL`, away from the kinks of its regularizations; the outside formula is `C^∞` on the phase window `goodB`.
  Both sets contain the whole junction slice (`slice_mem_goodL`, `slice_mem_goodB`).
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center)
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

theorem expI_add_two_pi (θ : ℝ) : expI (θ + 2 * Real.pi) = expI θ := by
  unfold expI; rw [Circle.exp_add_two_pi]

theorem expI_eq_of_sub (a b : ℝ) (k : ℤ) (h : a = b + k * (2 * Real.pi)) : expI a = expI b := by
  unfold expI; rw [Circle.exp_eq_exp.mpr ⟨k, h⟩]

theorem conj_smul_expI (r θ : ℝ) : (starRingEnd ℂ) (r • expI θ) = r • expI (-θ) := by
  unfold expI
  rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, Circle.coe_exp, Circle.coe_exp,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

theorem center_eq {n : ℕ} (k : Fin n) (j : Bool) :
    center ((k, j) : Label n) = FiniteKinkGeneratorTubes.blockCenter k + jShift j := by
  cases j <;> simp [FiniteKinkPorts.center, FiniteKinkPorts.centerReal, FiniteKinkGeneratorTubes.blockCenter, jShift]

/-- The junction lift of the outside-arc parameter: `x + 1` at `0 ≡ 1`, `x` at `1/2`. -/
def jLift (j : Bool) : ℂ × ℂ := ((if j then 0 else 1 : ℂ), 0)

/-- **Local polar data are the original local collar.** -/
theorem patchCoord_jLocal {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool) (q : ℂ × ℂ) :
    patchCoord sign (k, j) (jDisk (sign k) (center ((k, j) : Label n)) (jLocal (sign k) j q)) =
      crossParent (sign k) q := by
  have he := epsilon_sq (sign k)
  unfold crossParent
  rw [collarReal_eq]
  unfold patchCoord portMap jDisk jLocal cA cB cS collarAngle
  cases j
  · simp only [Bool.false_eq_true, ite_false, ContinuousLinearMap.id_apply, add_sub_cancel_left]
    refine Prod.ext rfl ?_
    change _ • expI _ = _ • expI _
    congr 2
    linear_combination (-(smoothWeight (-q.1.im) _ * q.2.im)) * he
  · simp only [ite_true, add_sub_cancel_left]
    change KinkyPlumbing.signedSwap (sign k) _ = _
    rw [KinkyPlumbing.signedSwap_apply]
    cases hs : sign k
    · simp only [KinkyPlumbing.planeTwist, Bool.false_eq_true, ite_false, ContinuousLinearEquiv.refl_apply]
      refine Prod.ext ?_ ?_
      · change _ • expI _ = _ • expI _
        congr 2
        simp [epsilon, phaseConstant]; ring
      · change _ • expI _ = _ • expI _
        congr 2
        simp [epsilon, phaseConstant]
    · simp only [KinkyPlumbing.planeTwist, ite_true, Complex.conjCLE_apply]
      refine Prod.ext ?_ ?_
      · change (starRingEnd ℂ) (_ • expI _) = _ • expI _
        rw [conj_smul_expI]
        congr 1
        apply expI_eq_of_sub _ _ (-1)
        simp [epsilon, phaseConstant]; ring
      · change (starRingEnd ℂ) (_ • expI _) = _ • expI _
        rw [conj_smul_expI]
        congr 1
        apply expI_eq_of_sub _ _ (-1)
        simp [epsilon, phaseConstant]; ring

theorem jOutT_lift (j : Bool) (q : ℂ × ℂ) : 2 - 2 * (q + jLift j).1.re = jOutT j q := by
  cases j
  · simp [jLift, jOutT]; ring
  · simp [jLift, jOutT]

/-- **Outside polar data are the original outside collar** (at the lifted outside-arc parameter). -/
theorem jDisk_jOut {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool) (q : ℂ × ℂ) :
    jDisk (sign k) (center ((k, j) : Label n)) (jOut (sign k) j q) = parentCoord sign k (q + jLift j) := by
  unfold jDisk jOut parentCoord
  refine Prod.ext ?_ ?_
  · change center ((k, j) : Label n) + _ • expI _ = _
    unfold expI
    rw [norm_smul_argAt, center_eq]
    rw [jOutT_lift]
    simp only [Prod.snd_add, add_zero, jLift]
    ring
  · rw [jOutT_lift]
    simp only [Prod.fst_add, Prod.snd_add, add_zero, Complex.add_im, jLift]
    have : (if j then (0 : ℂ) else 1).im = 0 := by cases j <;> simp
    rw [this, add_zero]
    change _ • expI _ = _
    unfold expI
    congr 3
    ring


/-- The common junction-slice value of both collars in port polar coordinates. -/
def jSlice (j : Bool) (ζ : ℂ) : ℂ × ℂ :=
  (⟨portRadius, normalRadius⟩, ⟨Real.pi / 2 + jSide j * ζ.re / 2, ζ.im⟩)

theorem gap_add : normalRadius + gap = portRadius := by unfold gap; ring

theorem expI_pi_div_two_add (a : ℝ) : expI (Real.pi / 2 + a) = Complex.I * expI a := by
  unfold expI
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp (Real.pi / 2)]
  congr 1
  rw [show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = Real.pi / 2 * Complex.I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

/-- **Face law of the local collar at the junction slice.** -/
theorem jLocal_slice (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < gap) :
    jLocal negative j ((jTau j : ℂ), ζ) = jSlice j ζ := by
  have hg := BoundaryPeriodicLocal.gap_pos
  unfold jLocal jSlice
  simp only [Complex.ofReal_im, Complex.ofReal_re, neg_zero, collarBase_zero, smoothWeight_zero,
    collarRadius1_zero, collarRadius2_zero, LocalPlumbingBoundary.firstRadius, LocalPlumbingBoundary.secondRadius]
  cases j
  · have h0 : (2 : ℝ) * jTau false = 0 := by simp [jTau]
    simp only [h0, AffineMap.lineMap_apply_zero, BoundaryPeriodicLocal.base_left negative _ hu,
      BoundaryPeriodicLocal.weight_gap, Bool.false_eq_true, ite_false, jSide]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
    · simp only [max_eq_left hg.le]; exact gap_add
    · simp only [max_eq_right (neg_nonpos.mpr hg.le), add_zero]
    · ring
    · rfl
  · have h1 : (2 : ℝ) * jTau true = 1 := by norm_num [jTau]
    simp only [h1, AffineMap.lineMap_apply_one, BoundaryPeriodicLocal.base_right negative _ hu,
      BoundaryPeriodicLocal.weight_neg_gap, ite_true, jSide]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
    · simp only [neg_neg, max_eq_left hg.le]; exact gap_add
    · simp only [max_eq_right (neg_nonpos.mpr hg.le)]; ring
    · cases negative <;> simp [epsilon, phaseConstant] <;> ring
    · rfl

theorem norm_portRadius_smul_expI (a : ℝ) : ‖portRadius • expI a‖ = portRadius := by
  rw [norm_smul, norm_expI, mul_one, Real.norm_of_nonneg (by norm_num [portRadius])]

/-- **Face law of the outside collar at the junction slice.** -/
theorem jz_slice (j : Bool) (ζ : ℂ) :
    BoundaryPeriodicOutside.gamma (jOutT j ((jTau j : ℂ), ζ)) ζ.re - jShift j =
      portRadius • expI (Real.pi / 2 + jSide j * ζ.re / 2) := by
    rw [expI_pi_div_two_add]
    cases j
    · simp only [jOutT, jTau, jShift, jSide, Bool.false_eq_true, ite_false, Complex.ofReal_zero, Complex.zero_re,
        mul_zero, BoundaryPeriodicOutside.gamma_zero, add_sub_cancel_left, BoundaryPeriodicOutside.direction, one_mul]
      rfl
    · simp only [jOutT, jTau, jShift, jSide, ite_true]
      have h1 : (2 : ℝ) - 2 * ((1 / 2 : ℝ) : ℂ).re = 1 := by simp; norm_num
      rw [h1, BoundaryPeriodicOutside.gamma_one, sub_neg_eq_add, neg_add_cancel_comm]
      congr 3
      ring

theorem jOut_slice (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1) :
    jOut negative j ((jTau j : ℂ), ζ) = jSlice j ζ := by
  have hz := jz_slice j ζ
  have hα : argAt (Real.pi / 2) (BoundaryPeriodicOutside.gamma (jOutT j ((jTau j : ℂ), ζ)) ζ.re - jShift j) =
      Real.pi / 2 + jSide j * ζ.re / 2 := by
    rw [hz]
    apply argAt_polar (by norm_num [portRadius])
    have hs : |jSide j| = 1 := by cases j <;> simp [jSide]
    rw [add_sub_cancel_left, abs_div, abs_mul, hs, one_mul, abs_two]
    linarith [Real.two_le_pi]
  unfold jOut jSlice
  rw [hα, hz, norm_portRadius_smul_expI]
  refine Prod.ext (Complex.ext rfl (by simp)) (Complex.ext rfl ?_)
  simp only [BoundaryPeriodicFamily.normalAngle]
  cases j
  · simp only [jOutT, jSide, jTau, Bool.false_eq_true, ite_false, Complex.ofReal_zero, Complex.zero_re, mul_zero,
      BoundaryPeriodicOutside.smoothstep]
    cases negative <;> simp [epsilon, phaseConstant] <;> ring
  · have h1 : (2 : ℝ) - 2 * ((jTau true : ℝ) : ℂ).re = 1 := by simp [jTau]; norm_num
    simp only [jOutT, jSide, ite_true, h1, BoundaryPeriodicOutside.smoothstep]
    cases negative <;> simp [epsilon, phaseConstant] <;> ring


/-! ### Smoothness near the junction slice -/

section smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E}

theorem cda_sqrt_sum' (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hx : g x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => Real.sqrt (g y ^ 2 + f y ^ 2)) x := by
  have h0 : 0 < g x ^ 2 := by rw [sq]; exact mul_self_pos.mpr hx
  exact ((hg.pow 2).add (hf.pow 2)).sqrt (by positivity)

theorem cda_smoothMax' (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hx : g x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => smoothMax (f y) (g y)) x := by
  unfold smoothMax
  exact (hg.add (cda_sqrt_sum' hf hg hx)).div_const 2

theorem cda_smoothGraph' (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (h1 : g x - Real.pi / 2 ≠ 0)
    (h3 : g x - 3 * Real.pi / 2 ≠ 0) : ContDiffAt ℝ ∞ (fun y => smoothGraph (f y) (g y)) x := by
  unfold smoothGraph
  exact ((contDiffAt_const.sub hg).add ((cda_smoothMax' hf (hg.sub contDiffAt_const) h1).const_smul (2 : ℝ))).sub
    ((cda_smoothMax' hf (hg.sub contDiffAt_const) h3).const_smul (2 : ℝ))

theorem cda_smoothWeight' (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (h1 : g x - gap / 2 ≠ 0)
    (h2 : g x + gap / 2 ≠ 0) : ContDiffAt ℝ ∞ (fun y => smoothWeight (f y) (g y)) x := by
  unfold smoothWeight
  exact contDiffAt_const.add (((cda_sqrt_sum' hf (hg.sub contDiffAt_const) h1).sub
    (cda_sqrt_sum' hf (hg.add contDiffAt_const) h2)).div_const _)

theorem cda_collarRadius1' (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hx : g x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => collarRadius1 (f y) (g y)) x := by
  unfold collarRadius1
  exact (contDiffAt_const.add ((hg.add (cda_sqrt_sum' hf hg hx)).div_const 2)).sub hf

theorem cda_collarRadius2' (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hx : g x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => collarRadius2 (f y) (g y)) x := by
  unfold collarRadius2
  exact (contDiffAt_const.add ((hg.neg.add (cda_sqrt_sum' hf hg hx)).div_const 2)).sub hf

end smooth

/-- The longitudinal parameter of the local collar. -/
def jS (negative : Bool) (q : ℂ × ℂ) : ℝ :=
  AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * q.1.re)

/-- The base data `(σ, θ₁)` of the local collar at depth `−Im x`. -/
def jBase (negative : Bool) (q : ℂ × ℂ) : ℝ × ℝ := collarBase negative (-q.1.im) (jS negative q, q.2.re)

theorem jS_eq (negative : Bool) (q : ℂ × ℂ) :
    jS negative q = leftParameter negative + 2 * q.1.re * (rightParameter negative - leftParameter negative) := by
  unfold jS; rw [lineMap_real]

theorem contDiff_jS (negative : Bool) : ContDiff ℝ ∞ (jS negative) := by
  have : jS negative = fun q : ℂ × ℂ =>
      leftParameter negative + 2 * q.1.re * (rightParameter negative - leftParameter negative) :=
    funext (jS_eq negative)
  rw [this]
  exact contDiff_const.add ((contDiff_const.mul contDiff_re_fst).mul contDiff_const)

theorem continuous_jBase (negative : Bool) : Continuous (jBase negative) := by
  have hs := (contDiff_jS negative).continuous
  have hu : Continuous (fun q : ℂ × ℂ => q.2.re) := Complex.continuous_re.comp continuous_snd
  have hd : Continuous (fun q : ℂ × ℂ => -q.1.im) := (Complex.continuous_im.comp continuous_fst).neg
  cases negative
  · change Continuous (fun q : ℂ × ℂ => (-jS false q, Real.pi / 2 + q.2.re / 2))
    fun_prop
  · change Continuous (fun q : ℂ × ℂ => ((smoothGraph (-q.1.im) (jS true q + q.2.re / 2) - jS true q + q.2.re / 2) / 2,
      (smoothGraph (-q.1.im) (jS true q + q.2.re / 2) + jS true q + 3 * q.2.re / 2) / 2))
    unfold smoothGraph smoothMax
    fun_prop

/-- Where the local collar formula is smooth: away from the kinks of its regularizations. -/
def goodL (negative : Bool) : Set (ℂ × ℂ) :=
  {q | (jBase negative q).1 ≠ 0 ∧ (jBase negative q).1 - gap / 2 ≠ 0 ∧ (jBase negative q).1 + gap / 2 ≠ 0 ∧
    jS negative q + q.2.re / 2 - Real.pi / 2 ≠ 0 ∧ jS negative q + q.2.re / 2 - 3 * Real.pi / 2 ≠ 0}

/-- Where the outside collar formula is smooth: inside the phase window. -/
def goodB (j : Bool) : Set (ℂ × ℂ) :=
  {q | (BoundaryPeriodicOutside.gamma (jOutT j q) q.2.re - jShift j) * (Circle.exp (-(Real.pi / 2)) : ℂ) ∈
    Complex.slitPlane}

theorem continuous_jOutT (j : Bool) : Continuous (jOutT j) := by
  cases j
  · change Continuous (fun q : ℂ × ℂ => -2 * q.1.re); fun_prop
  · change Continuous (fun q : ℂ × ℂ => 2 - 2 * q.1.re); fun_prop

theorem contDiff_jOutT (j : Bool) : ContDiff ℝ ∞ (jOutT j) := by
  cases j
  · change ContDiff ℝ ∞ (fun q : ℂ × ℂ => -2 * q.1.re); exact contDiff_const.mul contDiff_re_fst
  · change ContDiff ℝ ∞ (fun q : ℂ × ℂ => 2 - 2 * q.1.re); exact contDiff_const.sub (contDiff_const.mul contDiff_re_fst)

theorem continuous_gammaAt (j : Bool) :
    Continuous (fun q : ℂ × ℂ => BoundaryPeriodicOutside.gamma (jOutT j q) q.2.re - jShift j) :=
  (BoundaryPeriodicOutside.continuous_gamma.comp ((continuous_jOutT j).prodMk
    (Complex.continuous_re.comp continuous_snd))).sub continuous_const

theorem isOpen_goodL (negative : Bool) : IsOpen (goodL negative) := by
  have hσ : Continuous (fun q => (jBase negative q).1) := (continuous_jBase negative).fst
  have ht : Continuous (fun q : ℂ × ℂ => jS negative q + q.2.re / 2) :=
    (contDiff_jS negative).continuous.add ((Complex.continuous_re.comp continuous_snd).div_const 2)
  exact (isOpen_ne_fun hσ continuous_const).inter ((isOpen_ne_fun (hσ.sub continuous_const) continuous_const).inter
    ((isOpen_ne_fun (hσ.add continuous_const) continuous_const).inter
      ((isOpen_ne_fun (ht.sub continuous_const) continuous_const).inter
        (isOpen_ne_fun (ht.sub continuous_const) continuous_const))))

theorem isOpen_goodB (j : Bool) : IsOpen (goodB j) :=
  Complex.isOpen_slitPlane.preimage ((continuous_gammaAt j).mul continuous_const)


theorem cda_jBase (negative : Bool) {q : ℂ × ℂ} (hq : q ∈ goodL negative) : ContDiffAt ℝ ∞ (jBase negative) q := by
  have hs := (contDiff_jS negative).contDiffAt (x := q)
  have hu := contDiff_re_snd.contDiffAt (x := q)
  have hd : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => -q.1.im) q := contDiff_im_fst.contDiffAt.neg
  cases negative
  · change ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (-jS false q, Real.pi / 2 + q.2.re / 2)) q
    exact hs.neg.prodMk (contDiffAt_const.add (hu.div_const 2))
  · change ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ((smoothGraph (-q.1.im) (jS true q + q.2.re / 2) - jS true q + q.2.re / 2) / 2,
      (smoothGraph (-q.1.im) (jS true q + q.2.re / 2) + jS true q + 3 * q.2.re / 2) / 2)) q
    have hG := cda_smoothGraph' hd (hs.add (hu.div_const 2)) hq.2.2.2.1 hq.2.2.2.2
    exact (((hG.sub hs).add (hu.div_const 2)).div_const 2).prodMk
      (((hG.add hs).add ((hu.const_smul (3 : ℝ)).div_const 2)).div_const 2)

theorem jLocal_eq (negative j : Bool) : jLocal negative j = fun q =>
    if j then
      (⟨collarRadius2 (-q.1.im) (jBase negative q).1, collarRadius1 (-q.1.im) (jBase negative q).1⟩,
        ⟨-(jBase negative q).2 + epsilon negative * phaseConstant negative +
            epsilon negative * (1 - smoothWeight (-q.1.im) (jBase negative q).1) * q.2.im +
            (if negative then 2 * Real.pi else 0), q.2.im⟩)
    else
      (⟨collarRadius1 (-q.1.im) (jBase negative q).1, collarRadius2 (-q.1.im) (jBase negative q).1⟩,
        ⟨(jBase negative q).2 + epsilon negative * smoothWeight (-q.1.im) (jBase negative q).1 * q.2.im, q.2.im⟩) := rfl

/-- **The local collar formula is `C^∞` on `goodL`, including depth zero.** -/
theorem cda_jLocal (negative j : Bool) {q : ℂ × ℂ} (hq : q ∈ goodL negative) :
    ContDiffAt ℝ ∞ (jLocal negative j) q := by
  have hB := cda_jBase negative hq
  have hσ : ContDiffAt ℝ ∞ (fun q => (jBase negative q).1) q := hB.fst
  have hθ : ContDiffAt ℝ ∞ (fun q => (jBase negative q).2) q := hB.snd
  have hd : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => -q.1.im) q := contDiff_im_fst.contDiffAt.neg
  have hv := contDiff_im_snd.contDiffAt (x := q)
  have hW := cda_smoothWeight' hd hσ hq.2.1 hq.2.2.1
  have h1 := cda_collarRadius1' hd hσ hq.1
  have h2 := cda_collarRadius2' hd hσ hq.1
  rw [jLocal_eq]
  cases j
  · exact (cda_complexMk h1 h2).prodMk (cda_complexMk (hθ.add ((hW.const_smul (epsilon negative)).mul hv)) hv)
  · exact (cda_complexMk h2 h1).prodMk (cda_complexMk ((((hθ.neg.add contDiffAt_const).add
      (((contDiffAt_const.sub hW).const_smul (epsilon negative)).mul hv)).add contDiffAt_const)) hv)

theorem contDiff_gammaAt (j : Bool) :
    ContDiff ℝ ∞ (fun q : ℂ × ℂ => BoundaryPeriodicOutside.gamma (jOutT j q) q.2.re - jShift j) :=
  (BoundaryPeriodicOutside.contDiff_gamma.comp ((contDiff_jOutT j).prodMk contDiff_re_snd)).sub contDiff_const

theorem goodB_ne {j : Bool} {q : ℂ × ℂ} (hq : q ∈ goodB j) :
    BoundaryPeriodicOutside.gamma (jOutT j q) q.2.re - jShift j ≠ 0 :=
  fun h => Complex.slitPlane_ne_zero hq (by rw [h, zero_mul])

/-- **The outside collar formula is `C^∞` on `goodB`.** -/
theorem cda_jOut (negative j : Bool) {q : ℂ × ℂ} (hq : q ∈ goodB j) : ContDiffAt ℝ ∞ (jOut negative j) q := by
  have hz := (contDiff_gammaAt j).contDiffAt (x := q)
  have hn : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖BoundaryPeriodicOutside.gamma (jOutT j q) q.2.re - jShift j‖) q :=
    (contDiffAt_norm ℝ (goodB_ne hq)).comp q hz
  have ha : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => argAt (Real.pi / 2)
      (BoundaryPeriodicOutside.gamma (jOutT j q) q.2.re - jShift j)) q :=
    ContDiffAt.comp (g := argAt (Real.pi / 2))
      (f := fun q : ℂ × ℂ => BoundaryPeriodicOutside.gamma (jOutT j q) q.2.re - jShift j) q (cda_argAt _ hq) hz
  have hN : ContDiff ℝ ∞ (fun q : ℂ × ℂ => BoundaryPeriodicFamily.normalAngle negative (jOutT j q) q.2.re q.2.im) := by
    unfold BoundaryPeriodicFamily.normalAngle BoundaryPeriodicOutside.smoothstep
    have h1 := contDiff_jOutT j
    have h2 := contDiff_re_snd
    have h3 := contDiff_im_snd
    fun_prop
  exact (cda_complexMk hn (contDiffAt_const.add contDiff_im_fst.contDiffAt)).prodMk
    (cda_complexMk ha ((hN.contDiffAt.add (ha.const_smul (epsilon negative))).sub contDiffAt_const))


theorem jBase_slice (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < gap) :
    jBase negative ((jTau j : ℂ), ζ) = if j then (-gap, (if negative then 3 * Real.pi / 2 else Real.pi / 2) + ζ.re / 2)
      else (gap, Real.pi / 2 + ζ.re / 2) := by
  unfold jBase jS
  simp only [Complex.ofReal_im, neg_zero, collarBase_zero, Complex.ofReal_re]
  cases j
  · have h0 : (2 : ℝ) * jTau false = 0 := by simp [jTau]
    simp only [h0, AffineMap.lineMap_apply_zero, BoundaryPeriodicLocal.base_left negative _ hu, Bool.false_eq_true,
      ite_false]
  · have h1 : (2 : ℝ) * jTau true = 1 := by norm_num [jTau]
    simp only [h1, AffineMap.lineMap_apply_one, BoundaryPeriodicLocal.base_right negative _ hu, ite_true]

theorem jS_slice (negative j : Bool) (ζ : ℂ) :
    jS negative ((jTau j : ℂ), ζ) = if j then rightParameter negative else leftParameter negative := by
  unfold jS
  cases j
  · simp [jTau]
  · norm_num [jTau]

theorem slice_mem_goodL (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) : ((jTau j : ℂ), ζ) ∈ goodL negative := by
  have hg := gap_val
  have hu' : |ζ.re| < gap := by rw [hg]; linarith
  have hπ := Real.two_le_pi
  have hu2 := abs_lt.mp hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [jBase_slice negative j ζ hu', jS_slice]
  all_goals cases j <;> cases negative <;>
    simp [BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter, hg] <;> intro h <;> nlinarith

theorem slice_mem_goodB (j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1) : ((jTau j : ℂ), ζ) ∈ goodB j := by
  change (BoundaryPeriodicOutside.gamma (jOutT j ((jTau j : ℂ), ζ)) ζ.re - jShift j) *
    (Circle.exp (-(Real.pi / 2)) : ℂ) ∈ Complex.slitPlane
  rw [jz_slice]
  have hs : |jSide j| = 1 := by cases j <;> simp [jSide]
  have harg : |jSide j * ζ.re / 2| < Real.pi / 2 := by
    rw [abs_div, abs_mul, hs, one_mul, abs_two]; linarith [Real.two_le_pi]
  rw [Complex.mem_slitPlane_iff]
  left
  unfold expI
  rw [Complex.real_smul, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add,
    show Real.pi / 2 + jSide j * ζ.re / 2 + -(Real.pi / 2) = jSide j * ζ.re / 2 by ring, Complex.re_ofReal_mul,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  exact mul_pos (by norm_num [portRadius]) (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp harg).1],
    (abs_lt.mp harg).2⟩)

end Poincare4D.ThreeStageSmoothAtlas
