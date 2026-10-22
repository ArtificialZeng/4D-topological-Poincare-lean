import JunctionFormula

/-!
# CL-ACTUAL-SEAM-JUNCTION-ATLAS: the collar derivatives at the junction slice

At every junction-slice point `(τ_j, ζ)`, `|Re ζ| < 1/16`, the two original collars have CONSTANT derivatives in the
port polar coordinates `(⟨r, ρ⟩, ⟨α, θ'⟩)`, for the parameters `(Re x, Im x, Re ζ, Im ζ)`:
- local (`fderiv_jLocal_slice`): `mA Δ = (⟨−s_j·2(R−L)·Δ₁ + Δ₂, Δ₂⟩, ⟨s_j Δ₃/2, Δ₄⟩)`;
- outside (`fderiv_jOut_slice`): `mB Δ = (⟨−s_j·(3/2)·Δ₁, Δ₂⟩, ⟨s_j Δ₃/2, Δ₄⟩)`.
So the original concatenation has a genuine first-order jump, and it sits in the single radial row. Both the
longitudinal speed (`2(R−L)` versus `3/2`, with `2(R−L) = 1/2` or `2π + 1/2`) and the diagonal depth direction of
the regularized local collar (`∂r/∂Im x = 1`) differ.

Proof: each derivative is read along the four coordinate lines (`fderiv_apply_of_line`, `clm_decomp`).
- Along the slice (`Re ζ`, `Im ζ`) both collars equal `jSlice` (the face laws).
- Along `Re x` at depth zero the local collar is affine (`jLocal_tau_eq`: the original PL base and weight are on fixed
  branches near the port). The outside collar uses `∂ₜ gamma = ±3·(gamma ∓ 1)` at `t = 0, 1` (`gT_zero`, `gT_one`), the
  norm-square and `log` derivatives, and `smoothstep′ = 0` at both ends.
- Along `Im x` the local regularizations are stationary at depth zero (`hasDerivAt_sqrt_stat`); the radii move
  with derivative `1`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology Filter
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center)
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

/-! ### Derivatives from lines -/

theorem fderiv_apply_of_line {F : ℂ × ℂ → ℂ × ℂ} {p e v : ℂ × ℂ} (hF : DifferentiableAt ℝ F p)
    (h : HasDerivAt (fun t : ℝ => F (p + t • e)) v 0) : fderiv ℝ F p e = v := by
  have hl : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  have h2 := (by simpa using hF.hasFDerivAt : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • e)).comp_hasDerivAt
    (0 : ℝ) hl
  exact h2.unique h

theorem clm_decomp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℂ × ℂ →L[ℝ] E) (Δ : ℂ × ℂ) :
    L Δ = Δ.1.re • L ((1 : ℂ), (0 : ℂ)) + Δ.1.im • L (Complex.I, (0 : ℂ)) + Δ.2.re • L ((0 : ℂ), (1 : ℂ)) +
      Δ.2.im • L ((0 : ℂ), Complex.I) := by
  have hΔ : Δ = Δ.1.re • ((1 : ℂ), (0 : ℂ)) + Δ.1.im • (Complex.I, (0 : ℂ)) + Δ.2.re • ((0 : ℂ), (1 : ℂ)) +
      Δ.2.im • ((0 : ℂ), Complex.I) := by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
  conv_lhs => rw [hΔ]
  simp only [map_add, map_smul]

/-- Complex numbers from real coordinates along a line. -/
theorem hasDerivAt_mk {f g : ℝ → ℝ} {a b x : ℝ} (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) :
    HasDerivAt (fun t => (⟨f t, g t⟩ : ℂ)) ⟨a, b⟩ x := by
  have : (fun t => (⟨f t, g t⟩ : ℂ)) = fun t => (f t : ℂ) + (g t : ℂ) * Complex.I := by
    funext t; apply Complex.ext <;> simp
  rw [this]
  convert hf.ofReal_comp.add (hg.ofReal_comp.mul_const Complex.I) using 1
  apply Complex.ext <;> simp

/-! ### The model derivatives -/

/-- `R − L` of the local longitudinal parameter. -/
def jRL (negative : Bool) : ℝ := rightParameter negative - leftParameter negative

/-- The derivative of the local collar at the junction slice. -/
def mA (negative j : Bool) (Δ : ℂ × ℂ) : ℂ × ℂ :=
  (⟨-jSide j * (2 * jRL negative) * Δ.1.re + Δ.1.im, Δ.1.im⟩, ⟨jSide j * Δ.2.re / 2, Δ.2.im⟩)

/-- The derivative of the outside collar at the junction slice. -/
def mB (j : Bool) (Δ : ℂ × ℂ) : ℂ × ℂ :=
  (⟨-jSide j * (3 / 2) * Δ.1.re, Δ.1.im⟩, ⟨jSide j * Δ.2.re / 2, Δ.2.im⟩)

/-! ### Directions along the slice: from the face laws -/

theorem line_re (x : ℝ) (ζ : ℂ) (t : ℝ) : (((x : ℂ), ζ) + t • ((0 : ℂ), (1 : ℂ)) : ℂ × ℂ) = ((x : ℂ), ζ + (t : ℂ)) := by
  refine Prod.ext ?_ ?_ <;> simp

theorem line_im (x : ℝ) (ζ : ℂ) (t : ℝ) :
    (((x : ℂ), ζ) + t • ((0 : ℂ), Complex.I) : ℂ × ℂ) = ((x : ℂ), ζ + (t : ℂ) * Complex.I) := by
  refine Prod.ext ?_ ?_ <;> simp [Complex.real_smul]

theorem hasDerivAt_jSlice_re (j : Bool) (ζ : ℂ) :
    HasDerivAt (fun t : ℝ => jSlice j (ζ + (t : ℂ))) (((0 : ℂ), (⟨jSide j / 2, 0⟩ : ℂ)) : ℂ × ℂ) 0 := by
  unfold jSlice
  refine (hasDerivAt_const _ _).prodMk (hasDerivAt_mk ?_ ?_)
  · simp only [Complex.add_re, Complex.ofReal_re]
    have := ((hasDerivAt_id (0 : ℝ)).const_add ζ.re).const_mul (jSide j / 2)
    convert this.const_add (Real.pi / 2) using 1
    · funext t; simp; ring
    · simp
  · simp only [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hasDerivAt_const _ _

theorem hasDerivAt_jSlice_im (j : Bool) (ζ : ℂ) :
    HasDerivAt (fun t : ℝ => jSlice j (ζ + (t : ℂ) * Complex.I)) (((0 : ℂ), (⟨0, 1⟩ : ℂ)) : ℂ × ℂ) 0 := by
  unfold jSlice
  refine (hasDerivAt_const _ _).prodMk (hasDerivAt_mk ?_ ?_)
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero]
    exact hasDerivAt_const _ _
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    simpa using (hasDerivAt_id (0 : ℝ)).const_add ζ.im


theorem nhds_abs_lt {a c : ℝ} (h : |a| < c) : ∀ᶠ t : ℝ in 𝓝 0, |a + t| < c := by
  have hc : Continuous (fun t : ℝ => |a + t|) := by fun_prop
  exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using h)

theorem jLocal_line_re (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) :
    HasDerivAt (fun t : ℝ => jLocal negative j (((jTau j : ℂ), ζ) + t • ((0 : ℂ), (1 : ℂ))))
      (((0 : ℂ), (⟨jSide j / 2, 0⟩ : ℂ)) : ℂ × ℂ) 0 := by
  have hg : (1 / 16 : ℝ) < gap := by rw [gap_val]; norm_num
  refine (hasDerivAt_jSlice_re j ζ).congr_of_eventuallyEq ?_
  filter_upwards [nhds_abs_lt (hu.trans hg)] with t ht
  rw [line_re, jLocal_slice negative j _ (by simpa using ht)]

theorem jLocal_line_im (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) :
    HasDerivAt (fun t : ℝ => jLocal negative j (((jTau j : ℂ), ζ) + t • ((0 : ℂ), Complex.I)))
      (((0 : ℂ), (⟨0, 1⟩ : ℂ)) : ℂ × ℂ) 0 := by
  have hg : (1 / 16 : ℝ) < gap := by rw [gap_val]; norm_num
  refine (hasDerivAt_jSlice_im j ζ).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [line_im, jLocal_slice negative j _ (by simpa using hu.trans hg)]

theorem jOut_line_re (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) :
    HasDerivAt (fun t : ℝ => jOut negative j (((jTau j : ℂ), ζ) + t • ((0 : ℂ), (1 : ℂ))))
      (((0 : ℂ), (⟨jSide j / 2, 0⟩ : ℂ)) : ℂ × ℂ) 0 := by
  refine (hasDerivAt_jSlice_re j ζ).congr_of_eventuallyEq ?_
  filter_upwards [nhds_abs_lt (hu.trans (by norm_num : (1 / 16 : ℝ) < 1))] with t ht
  rw [line_re, jOut_slice negative j _ (by simpa using ht)]

theorem jOut_line_im (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) :
    HasDerivAt (fun t : ℝ => jOut negative j (((jTau j : ℂ), ζ) + t • ((0 : ℂ), Complex.I)))
      (((0 : ℂ), (⟨0, 1⟩ : ℂ)) : ℂ × ℂ) 0 := by
  refine (hasDerivAt_jSlice_im j ζ).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [line_im, jOut_slice negative j _ (by simpa using hu.trans (by norm_num : (1 / 16 : ℝ) < 1))]

/-! ### The depth direction -/

theorem line_depth (x : ℝ) (ζ : ℂ) (t : ℝ) :
    (((x : ℂ), ζ) + t • (Complex.I, (0 : ℂ)) : ℂ × ℂ) = ((⟨x, t⟩ : ℂ), ζ) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp

theorem jOut_line_depth (negative j : Bool) (ζ : ℂ) :
    HasDerivAt (fun t : ℝ => jOut negative j (((jTau j : ℂ), ζ) + t • (Complex.I, (0 : ℂ))))
      (((⟨0, 1⟩ : ℂ), (0 : ℂ)) : ℂ × ℂ) 0 := by
  have hT : ∀ t : ℝ, jOutT j ((⟨jTau j, t⟩ : ℂ), ζ) = jOutT j ((jTau j : ℂ), ζ) := by
    intro t; cases j <;> simp [jOutT]
  simp only [line_depth]
  unfold jOut
  simp only [hT]
  refine (hasDerivAt_mk (hasDerivAt_const _ _) ?_).prodMk (hasDerivAt_const _ _)
  simpa using (hasDerivAt_id (0 : ℝ)).const_add normalRadius

/-- A square root of a sum of squares whose first term is stationary. -/
theorem hasDerivAt_sqrt_stat {f : ℝ → ℝ} (hf : HasDerivAt f 0 0) (h0 : f 0 ≠ 0) :
    HasDerivAt (fun t => Real.sqrt (f t ^ 2 + (-t) ^ 2)) 0 0 := by
  have hin : HasDerivAt (fun t => f t ^ 2 + (-t) ^ 2) 0 0 := by
    have h1 := hf.mul hf
    have h2 := ((hasDerivAt_id (0 : ℝ)).neg).mul ((hasDerivAt_id (0 : ℝ)).neg)
    convert h1.add h2 using 1
    · funext t; simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, id]; ring
    · simp
  have hne : f 0 ^ 2 + (-(0 : ℝ)) ^ 2 ≠ 0 := by
    have : 0 < f 0 ^ 2 := by positivity
    simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact this.ne'
  convert hin.sqrt hne using 1
  simp


theorem jS_depth (negative : Bool) (x t : ℝ) (ζ : ℂ) : jS negative ((⟨x, t⟩ : ℂ), ζ) = jS negative ((x : ℂ), ζ) := by
  unfold jS; simp

theorem hasDerivAt_smoothGraph_depth {y : ℝ} (h1 : y - Real.pi / 2 ≠ 0) (h3 : y - 3 * Real.pi / 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => smoothGraph (-t) y) 0 0 := by
  have s1 := hasDerivAt_sqrt_stat (f := fun _ => y - Real.pi / 2) (hasDerivAt_const _ _) h1
  have s3 := hasDerivAt_sqrt_stat (f := fun _ => y - 3 * Real.pi / 2) (hasDerivAt_const _ _) h3
  unfold smoothGraph smoothMax
  convert ((hasDerivAt_const (0 : ℝ) (Real.pi - y)).add
    (((hasDerivAt_const (0 : ℝ) (y - Real.pi / 2)).add s1).div_const 2 |>.const_mul 2)).sub
    (((hasDerivAt_const (0 : ℝ) (y - 3 * Real.pi / 2)).add s3).div_const 2 |>.const_mul 2) using 1
  ring

theorem hasDerivAt_jBase_depth (negative : Bool) (x : ℝ) (ζ : ℂ)
    (h1 : jS negative ((x : ℂ), ζ) + ζ.re / 2 - Real.pi / 2 ≠ 0)
    (h3 : jS negative ((x : ℂ), ζ) + ζ.re / 2 - 3 * Real.pi / 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => jBase negative ((⟨x, t⟩ : ℂ), ζ)) ((0 : ℝ), (0 : ℝ)) 0 := by
  unfold jBase
  simp only [jS_depth]
  cases negative
  · exact hasDerivAt_const _ _
  · have hG := hasDerivAt_smoothGraph_depth h1 h3
    change HasDerivAt (fun t : ℝ => ((smoothGraph (-t) (jS true ((x : ℂ), ζ) + ζ.re / 2) - jS true ((x : ℂ), ζ) +
      ζ.re / 2) / 2, (smoothGraph (-t) (jS true ((x : ℂ), ζ) + ζ.re / 2) + jS true ((x : ℂ), ζ) +
        3 * ζ.re / 2) / 2)) _ 0
    refine HasDerivAt.prodMk ?_ ?_
    · convert ((hG.sub_const _).add_const _).div_const 2 using 1; simp
    · convert ((hG.add_const _).add_const _).div_const 2 using 1; simp

/-- **The depth derivative of the local collar at the slice.** -/
theorem jLocal_line_depth (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) :
    HasDerivAt (fun t : ℝ => jLocal negative j (((jTau j : ℂ), ζ) + t • (Complex.I, (0 : ℂ))))
      (((⟨1, 1⟩ : ℂ), (⟨0, 0⟩ : ℂ)) : ℂ × ℂ) 0 := by
  have hgood := slice_mem_goodL negative j ζ hu
  have hB := hasDerivAt_jBase_depth negative (jTau j) ζ hgood.2.2.2.1 hgood.2.2.2.2
  have hb0 : jBase negative ((⟨jTau j, 0⟩ : ℂ), ζ) = jBase negative ((jTau j : ℂ), ζ) := by
    congr 2
  have hσ : HasDerivAt (fun t : ℝ => (jBase negative ((⟨jTau j, t⟩ : ℂ), ζ)).1) 0 0 := hB.fst
  have hθ : HasDerivAt (fun t : ℝ => (jBase negative ((⟨jTau j, t⟩ : ℂ), ζ)).2) 0 0 := hB.snd
  have hσ0 : (jBase negative ((⟨jTau j, 0⟩ : ℂ), ζ)).1 ≠ 0 := by rw [hb0]; exact hgood.1
  have hσ1 : (jBase negative ((⟨jTau j, 0⟩ : ℂ), ζ)).1 - gap / 2 ≠ 0 := by rw [hb0]; exact hgood.2.1
  have hσ2 : (jBase negative ((⟨jTau j, 0⟩ : ℂ), ζ)).1 + gap / 2 ≠ 0 := by rw [hb0]; exact hgood.2.2.1
  have sq0 := hasDerivAt_sqrt_stat hσ hσ0
  have sq1 := hasDerivAt_sqrt_stat (hσ.sub_const (gap / 2)) hσ1
  have sq2 := hasDerivAt_sqrt_stat (hσ.add_const (gap / 2)) hσ2
  have hR1 : HasDerivAt (fun t : ℝ => collarRadius1 (-t) (jBase negative ((⟨jTau j, t⟩ : ℂ), ζ)).1) 1 0 := by
    unfold collarRadius1
    convert ((hσ.add sq0).div_const 2 |>.const_add normalRadius).sub (hasDerivAt_id (0 : ℝ)).neg using 1
    · funext t; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id, neg_sq]
    · ring
  have hR2 : HasDerivAt (fun t : ℝ => collarRadius2 (-t) (jBase negative ((⟨jTau j, t⟩ : ℂ), ζ)).1) 1 0 := by
    unfold collarRadius2
    convert ((hσ.neg.add sq0).div_const 2 |>.const_add normalRadius).sub (hasDerivAt_id (0 : ℝ)).neg using 1
    · funext t; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id, neg_sq]
    · ring
  have hW : HasDerivAt (fun t : ℝ => smoothWeight (-t) (jBase negative ((⟨jTau j, t⟩ : ℂ), ζ)).1) 0 0 := by
    unfold smoothWeight
    convert ((sq1.sub sq2).div_const (2 * gap)).const_add (1 / 2) using 1
    simp
  simp only [line_depth]
  rw [jLocal_eq]
  simp only
  cases j
  · simp only [Bool.false_eq_true, ite_false]
    refine (hasDerivAt_mk hR1 hR2).prodMk (hasDerivAt_mk ?_ (hasDerivAt_const _ _))
    convert hθ.add ((hW.const_mul (epsilon negative)).mul_const ζ.im) using 1
    ring
  · simp only [ite_true]
    refine (hasDerivAt_mk hR2 hR1).prodMk (hasDerivAt_mk ?_ (hasDerivAt_const _ _))
    convert (((hθ.neg.add_const _).add (((hW.const_sub 1).const_mul (epsilon negative)).mul_const ζ.im)).add_const
      _) using 1
    ring


/-! ### The longitudinal direction of the local collar: affine near the port -/

theorem line_tau (x : ℝ) (ζ : ℂ) (t : ℝ) :
    (((x : ℂ), ζ) + t • ((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) = ((((x + t : ℝ)) : ℂ), ζ) := by
  refine Prod.ext ?_ ?_ <;> simp

theorem jRL_pos (negative : Bool) : 0 < jRL negative := right_sub_left_pos negative

theorem jBase_tau (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) (t : ℝ) (ht : |2 * jRL negative * t| < gap / 2) :
    jBase negative ((((jTau j + t : ℝ)) : ℂ), ζ) =
      (jSide j * gap - 2 * jRL negative * t, (jBase negative ((jTau j : ℂ), ζ)).2) := by
  have hg := gap_val
  have hu' : |ζ.re| < gap := by rw [hg]; linarith
  rw [jBase_slice negative j ζ hu']
  have hπ := Real.two_le_pi
  have hu2 := abs_lt.mp hu
  have ht2 := abs_lt.mp ht
  unfold jBase jS jRL at *
  simp only [Complex.ofReal_im, neg_zero, collarBase_zero, Complex.ofReal_re, lineMap_real]
  cases j <;> cases negative
  · simp [BoundaryPeriodicLocal.baseHomeomorph, BoundaryPeriodicLocal.positiveBaseHomeomorph, jTau, jSide,
      BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter]
    ring
  · simp only [BoundaryPeriodicLocal.baseHomeomorph, ite_true]
    change BoundaryPeriodicLocal.negativeBaseMap _ = _
    simp only [BoundaryPeriodicLocal.negativeBaseMap, jTau, jSide, Bool.false_eq_true, ite_false,
      BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter, ite_true, one_mul]
    rw [BoundaryLocalFlowbox.graph_left (by
      have e : 2 * (0 + t) * (3 * Real.pi / 2 + gap - (Real.pi / 2 - gap)) =
          2 * (rightParameter true - leftParameter true) * t := by
        simp [BoundaryPeriodicLocal.rightParameter, BoundaryPeriodicLocal.leftParameter]; ring
      rw [hg] at e ht2 ⊢; linarith [ht2.2, hu2.2])]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  · simp [BoundaryPeriodicLocal.baseHomeomorph, BoundaryPeriodicLocal.positiveBaseHomeomorph, jTau, jSide,
      BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter]
    ring
  · simp only [BoundaryPeriodicLocal.baseHomeomorph, ite_true]
    change BoundaryPeriodicLocal.negativeBaseMap _ = _
    simp only [BoundaryPeriodicLocal.negativeBaseMap, jTau, jSide, ite_true,
      BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter]
    rw [BoundaryLocalFlowbox.graph_right (by
      have e : 2 * (1 / 2 + t) * (3 * Real.pi / 2 + gap - (Real.pi / 2 - gap)) =
          (3 * Real.pi / 2 + gap - (Real.pi / 2 - gap)) + 2 * (rightParameter true - leftParameter true) * t := by
        simp [BoundaryPeriodicLocal.rightParameter, BoundaryPeriodicLocal.leftParameter]; ring
      rw [hg] at e ht2 ⊢; linarith [ht2.1, hu2.1])]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring


theorem weight_of_ge {σ : ℝ} (h : gap / 2 ≤ σ) : BoundaryPeriodicLocal.weight σ = 0 := by
  have hg := BoundaryPeriodicLocal.gap_pos
  unfold BoundaryPeriodicLocal.weight
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le), min_eq_right zero_le_one]

theorem weight_of_le {σ : ℝ} (h : σ ≤ -(gap / 2)) : BoundaryPeriodicLocal.weight σ = 1 := by
  have hg := BoundaryPeriodicLocal.gap_pos
  unfold BoundaryPeriodicLocal.weight
  have h1 : 1 ≤ (gap / 2 - σ) / gap := by rw [le_div_iff₀ hg]; linarith
  rw [max_eq_right (by linarith), min_eq_left h1]

/-- **Along the junction line at depth zero the local collar is affine in `τ`.** -/
theorem jLocal_tau_eq (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) (t : ℝ)
    (ht : |2 * jRL negative * t| < gap / 2) :
    jLocal negative j ((((jTau j + t : ℝ)) : ℂ), ζ) =
      (⟨portRadius - jSide j * (2 * jRL negative) * t, normalRadius⟩, (jSlice j ζ).2) := by
  have hg := BoundaryPeriodicLocal.gap_pos
  have hu' : |ζ.re| < gap := by rw [gap_val]; linarith
  have ht2 := abs_lt.mp ht
  rw [jLocal_eq]
  simp only [Complex.ofReal_im, neg_zero, collarRadius1_zero, collarRadius2_zero, smoothWeight_zero,
    LocalPlumbingBoundary.firstRadius, LocalPlumbingBoundary.secondRadius]
  rw [jBase_tau negative j ζ hu t ht, jBase_slice negative j ζ hu']
  unfold jSlice
  cases j
  · simp only [jSide, Bool.false_eq_true, ite_false, one_mul]
    rw [weight_of_ge (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ rfl)
    · simp only; rw [← gap_add]; ring
    · simp
    · simp only; ring
  · simp only [jSide, ite_true]
    have hσ1 : 0 ≤ -(-1 * gap - 2 * jRL negative * t) := by linarith
    have hσ2 : -1 * gap - 2 * jRL negative * t ≤ 0 := by linarith
    rw [weight_of_le (by linarith), max_eq_left hσ1, max_eq_right hσ2]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ rfl)
    · simp only; rw [← gap_add]; ring
    · simp
    · cases negative <;> simp [epsilon, phaseConstant] <;> ring

theorem jLocal_line_tau (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) :
    HasDerivAt (fun t : ℝ => jLocal negative j (((jTau j : ℂ), ζ) + t • ((1 : ℂ), (0 : ℂ))))
      (((⟨-jSide j * (2 * jRL negative), 0⟩ : ℂ), (0 : ℂ)) : ℂ × ℂ) 0 := by
  have hc : 0 < gap / 2 := by have := BoundaryPeriodicLocal.gap_pos; linarith
  have hev : ∀ᶠ t : ℝ in 𝓝 0, |2 * jRL negative * t| < gap / 2 := by
    have hcont : Continuous (fun t : ℝ => |2 * jRL negative * t|) := by fun_prop
    exact hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hc)
  have hd : HasDerivAt (fun t : ℝ => (((⟨portRadius - jSide j * (2 * jRL negative) * t, normalRadius⟩ : ℂ),
      (jSlice j ζ).2) : ℂ × ℂ)) (((⟨-jSide j * (2 * jRL negative), 0⟩ : ℂ), (0 : ℂ)) : ℂ × ℂ) 0 := by
    refine (hasDerivAt_mk ?_ (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
    convert ((hasDerivAt_id (0 : ℝ)).const_mul (jSide j * (2 * jRL negative))).const_sub portRadius using 1
    · funext t; simp only [id]
    · ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hev] with t ht
  rw [line_tau, jLocal_tau_eq negative j ζ hu t ht]


/-! ### The longitudinal direction of the outside collar -/

theorem jOutT_tau (j : Bool) (ζ : ℂ) (t : ℝ) :
    jOutT j ((((jTau j + t : ℝ)) : ℂ), ζ) = (if j then 1 else 0) - 2 * t := by
  cases j
  · simp [jOutT, jTau]
  · simp [jOutT, jTau]; ring

theorem gT_zero (u : ℝ) : gT 0 u = (3 : ℝ) • (portRadius • BoundaryPeriodicOutside.direction u) := by
  apply Complex.ext
  · rw [Complex.smul_re, Complex.smul_re, BoundaryPeriodicOutside.direction_re]
    simp only [gT, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      dXt, portRadius]
    ring
  · rw [Complex.smul_im, Complex.smul_im, BoundaryPeriodicOutside.direction_im]
    simp only [gT, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      dYt, portRadius]
    ring

theorem gT_one (u : ℝ) : gT 1 u = (-3 : ℝ) • (portRadius • BoundaryPeriodicOutside.direction (-u)) := by
  have hs : Real.sin (-u / 2) = -Real.sin (u / 2) := by rw [neg_div, Real.sin_neg]
  have hc : Real.cos (-u / 2) = Real.cos (u / 2) := by rw [neg_div, Real.cos_neg]
  apply Complex.ext
  · rw [Complex.smul_re, Complex.smul_re, BoundaryPeriodicOutside.direction_re, hs]
    simp only [gT, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      dXt, portRadius]
    ring
  · rw [Complex.smul_im, Complex.smul_im, BoundaryPeriodicOutside.direction_im, hc]
    simp only [gT, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      dYt, portRadius]
    ring

theorem jz_tau_deriv (j : Bool) (ζ : ℂ) :
    HasDerivAt (fun t : ℝ => BoundaryPeriodicOutside.gamma (jOutT j ((((jTau j + t : ℝ)) : ℂ), ζ)) ζ.re - jShift j)
      ((-6 * jSide j : ℝ) • (BoundaryPeriodicOutside.gamma (jOutT j ((jTau j : ℂ), ζ)) ζ.re - jShift j)) 0 := by
  set T : ℝ → ℝ := fun t => (if j then (1 : ℝ) else 0) - 2 * t with hTdef
  have hT : HasDerivAt T (-2) 0 := by
    simpa [hTdef] using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub (if j then (1 : ℝ) else 0)
  have hg := (hasDerivAt_gamma_t (T 0) ζ.re).scomp (0 : ℝ) hT
  have hT0 : T 0 = if j then 1 else 0 := by simp [hTdef]
  have hfun : (fun t : ℝ => BoundaryPeriodicOutside.gamma (jOutT j ((((jTau j + t : ℝ)) : ℂ), ζ)) ζ.re - jShift j) =
      fun t => ((fun s => BoundaryPeriodicOutside.gamma s ζ.re) ∘ T) t - jShift j := by
    funext t; simp only [Function.comp_apply, hTdef, jOutT_tau]
  rw [hfun]
  have h0 : jOutT j ((jTau j : ℂ), ζ) = if j then 1 else 0 := by cases j <;> norm_num [jOutT, jTau]
  rw [h0]
  convert hg.sub_const (jShift j) using 1
  rw [hT0]
  cases j
  · simp only [Bool.false_eq_true, ite_false, gT_zero, BoundaryPeriodicOutside.gamma_zero, jShift, jSide,
      add_sub_cancel_left, smul_smul]
    norm_num
  · simp only [ite_true, gT_one, BoundaryPeriodicOutside.gamma_one, jShift, jSide, sub_neg_eq_add,
      neg_add_cancel_comm, smul_smul]
    norm_num


theorem jz_slice_norm (j : Bool) (ζ : ℂ) :
    ‖BoundaryPeriodicOutside.gamma (jOutT j ((jTau j : ℂ), ζ)) ζ.re - jShift j‖ = portRadius := by
  rw [jz_slice]; exact norm_portRadius_smul_expI _

theorem jOut_line_tau (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) :
    HasDerivAt (fun t : ℝ => jOut negative j (((jTau j : ℂ), ζ) + t • ((1 : ℂ), (0 : ℂ))))
      (((⟨-jSide j * (3 / 2), 0⟩ : ℂ), (0 : ℂ)) : ℂ × ℂ) 0 := by
  set z : ℝ → ℂ := fun t => BoundaryPeriodicOutside.gamma (jOutT j ((((jTau j + t : ℝ)) : ℂ), ζ)) ζ.re - jShift j
    with hz
  have hz0 : z 0 = BoundaryPeriodicOutside.gamma (jOutT j ((jTau j : ℂ), ζ)) ζ.re - jShift j := by simp [hz]
  have hd : HasDerivAt z ((-6 * jSide j : ℝ) • z 0) 0 := by rw [hz0]; exact jz_tau_deriv j ζ
  have hn0 : ‖z 0‖ = portRadius := by rw [hz0]; exact jz_slice_norm j ζ
  have hpR : (0 : ℝ) < portRadius := by norm_num [portRadius]
  -- the base radius
  have hr : HasDerivAt (fun t => ‖z t‖) (-jSide j * (3 / 2)) 0 := by
    have hsq := hd.norm_sq
    have hne : ‖z 0‖ ^ 2 ≠ 0 := by rw [hn0]; positivity
    have := hsq.sqrt hne
    convert this using 1
    · funext t; rw [Real.sqrt_sq (norm_nonneg _)]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), hn0]
      field_simp
      norm_num [portRadius]
      ring
  -- the base angle
  have hslit : z 0 * (Circle.exp (-(Real.pi / 2)) : ℂ) ∈ Complex.slitPlane := by
    rw [hz0]; exact slice_mem_goodB j ζ (by linarith [abs_nonneg ζ.re])
  have hz0ne : z 0 ≠ 0 := fun h => Complex.slitPlane_ne_zero hslit (by rw [h, zero_mul])
  have hlog := (hd.mul_const (Circle.exp (-(Real.pi / 2)) : ℂ)).clog_real hslit
  have hα : HasDerivAt (fun t => argAt (Real.pi / 2) (z t)) 0 0 := by
    have him := (Complex.imCLM.hasFDerivAt (x := Complex.log (z 0 * (Circle.exp (-(Real.pi / 2)) : ℂ)))).comp_hasDerivAt
      (0 : ℝ) hlog
    have hfun : (fun t => argAt (Real.pi / 2) (z t)) =
        fun t => Real.pi / 2 + (Complex.imCLM ∘ fun t => Complex.log (z t * (Circle.exp (-(Real.pi / 2)) : ℂ))) t := by
      funext t; unfold argAt; rw [Function.comp_apply, Complex.imCLM_apply, Complex.log_im]
    rw [hfun]
    convert him.const_add (Real.pi / 2) using 1
    have hc : (Circle.exp (-(Real.pi / 2)) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    rw [Complex.imCLM_apply, Complex.real_smul, mul_div_mul_right _ _ hc, mul_div_assoc, div_self hz0ne, mul_one]
    simp
  -- the normal phase
  set T : ℝ → ℝ := fun t => (if j then (1 : ℝ) else 0) - 2 * t with hTdef
  have hT : HasDerivAt T (-2) 0 := by
    simpa [hTdef] using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub (if j then (1 : ℝ) else 0)
  have hst := (BoundaryPeriodicOutside.hasDerivAt_smoothstep (T 0)).comp (0 : ℝ) hT
  have hhump : BoundaryPeriodicOutside.hump (T 0) = 0 := by
    cases j <;> simp [hTdef, BoundaryPeriodicOutside.hump]
  rw [hhump] at hst
  have hN : HasDerivAt (fun t => BoundaryPeriodicFamily.normalAngle negative (T t) ζ.re ζ.im) 0 0 := by
    unfold BoundaryPeriodicFamily.normalAngle
    convert ((((hst.const_mul 2).const_sub 1).const_mul (epsilon negative)).mul_const (ζ.re / 2) |>.const_sub
      (Real.pi / 2)).add_const ζ.im using 1
    · funext t; simp only [Function.comp_apply]; ring
    · ring
  have hTq : ∀ t : ℝ, jOutT j ((((jTau j + t : ℝ)) : ℂ), ζ) = T t := fun t => by simp only [hTdef, jOutT_tau]
  simp only [line_tau]
  unfold jOut
  simp only [Complex.ofReal_im, add_zero, hTq]
  have hz' : ∀ t : ℝ, BoundaryPeriodicOutside.gamma (T t) ζ.re - jShift j = z t := fun t => by
    simp only [hz, hTq]
  simp only [hz']
  refine (hasDerivAt_mk hr (hasDerivAt_const _ _)).prodMk (hasDerivAt_mk hα ?_)
  convert (hN.add (hα.const_mul (epsilon negative))).sub_const (phaseConstant negative) using 1
  ring


/-! ### The derivatives at the slice -/

/-- **The derivative of the local collar at every junction-slice point is the model `mA`.** -/
theorem fderiv_jLocal_slice (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) (Δ : ℂ × ℂ) :
    fderiv ℝ (jLocal negative j) ((jTau j : ℂ), ζ) Δ = mA negative j Δ := by
  have hD : DifferentiableAt ℝ (jLocal negative j) ((jTau j : ℂ), ζ) :=
    (cda_jLocal negative j (slice_mem_goodL negative j ζ hu)).differentiableAt (by simp)
  rw [clm_decomp, fderiv_apply_of_line hD (jLocal_line_tau negative j ζ hu),
    fderiv_apply_of_line hD (jLocal_line_depth negative j ζ hu), fderiv_apply_of_line hD (jLocal_line_re negative j ζ hu),
    fderiv_apply_of_line hD (jLocal_line_im negative j ζ hu)]
  unfold mA
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> ring

/-- **The derivative of the outside collar at every junction-slice point is the model `mB`.** -/
theorem fderiv_jOut_slice (negative j : Bool) (ζ : ℂ) (hu : |ζ.re| < 1 / 16) (Δ : ℂ × ℂ) :
    fderiv ℝ (jOut negative j) ((jTau j : ℂ), ζ) Δ = mB j Δ := by
  have hD : DifferentiableAt ℝ (jOut negative j) ((jTau j : ℂ), ζ) :=
    (cda_jOut negative j (slice_mem_goodB j ζ (by linarith [abs_nonneg ζ.re]))).differentiableAt (by simp)
  rw [clm_decomp, fderiv_apply_of_line hD (jOut_line_tau negative j ζ hu),
    fderiv_apply_of_line hD (jOut_line_depth negative j ζ), fderiv_apply_of_line hD (jOut_line_re negative j ζ hu),
    fderiv_apply_of_line hD (jOut_line_im negative j ζ hu)]
  unfold mB
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> ring

end Poincare4D.ThreeStageSmoothAtlas
