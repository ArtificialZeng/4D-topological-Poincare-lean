import Poincare4DModern.Outer.BKKPR20_Step3_CollarSpinTwistBuild5D

/-!
An explicit local Euclidean model for a single excess Whitney collar, with
closed smooth sphere parametrizations. The two original spheres are a flattened
round sphere and a much larger flattened round sphere with a parabolic shear.
This is a local collar test, not an example of Step 2 algebraic duals or of the
global geometric-dual system on Euclidean space.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

private def collarNvCut (R s : ℝ) : ℝ :=
  1 - Real.smoothTransition (4 * s / R^2 - 1)

private def collarNvSag (R s : ℝ) : ℝ :=
  R - Real.sqrt (R^2 - s * collarNvCut R s)

private lemma collarNvCut_bounds (R s : ℝ) :
    0 ≤ collarNvCut R s ∧ collarNvCut R s ≤ 1 := by
  unfold collarNvCut
  constructor <;> linarith [Real.smoothTransition.nonneg (4*s/R^2-1),
    Real.smoothTransition.le_one (4*s/R^2-1)]

private lemma collarNvCut_zero {R s : ℝ} (hR : 0 < R) (hs : R^2/2 ≤ s) :
    collarNvCut R s = 0 := by
  unfold collarNvCut
  rw [Real.smoothTransition.one_of_one_le (by
    have hh : 0 < R^2 := by positivity
    rw [le_sub_iff_add_le, le_div_iff₀ hh]
    nlinarith)]
  norm_num

private lemma collarNvRad_pos {R : ℝ} (hR : 0 < R) (s : ℝ) :
    0 < R^2 - s * collarNvCut R s := by
  have hcut := collarNvCut_bounds R s
  by_cases hs : R^2 / 2 ≤ s
  · rw [collarNvCut_zero hR hs, mul_zero, sub_zero]; positivity
  · by_cases hs0 : 0 ≤ s
    · have hle := mul_le_mul_of_nonneg_left hcut.2 hs0
      nlinarith [sq_pos_of_pos hR]
    · have hle := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs0) hcut.1
      nlinarith [sq_pos_of_pos hR]

private lemma collarNvSag_contDiff {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (collarNvSag R) := by
  have hc : ContDiff ℝ ∞ (collarNvCut R) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (4 : ℝ))).mul contDiff_id).div_const (R^2)).sub contDiff_const))
  exact contDiff_const.sub ((contDiff_const.sub (contDiff_id.mul hc)).sqrt
    fun s => (collarNvRad_pos hR s).ne')

private lemma collarNvSag_eq {R s : ℝ} (hR : 0 < R) (hs : s ≤ R^2/4) :
    collarNvSag R s = R - Real.sqrt (R^2-s) := by
  unfold collarNvSag collarNvCut
  rw [Real.smoothTransition.zero_of_nonpos (by
    have hh : 0 < R^2 := by positivity
    rw [sub_nonpos, div_le_iff₀ hh]
    nlinarith)]
  ring_nf

private lemma collarNvSag_bounds {R s : ℝ} (hR : 0 < R) (hs0 : 0 ≤ s) (hsR : s ≤ R^2) :
    0 ≤ collarNvSag R s ∧ collarNvSag R s ≤ R - Real.sqrt (R^2-s) := by
  have hc := collarNvCut_bounds R s
  have hmul := mul_le_mul_of_nonneg_left hc.2 hs0
  have hnn := mul_nonneg hs0 hc.1
  unfold collarNvSag
  constructor
  · have hq : Real.sqrt (R^2 - s * collarNvCut R s) ≤ Real.sqrt (R^2) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_sq hR.le] at hq
    linarith
  · have hq : Real.sqrt (R^2-s) ≤ Real.sqrt (R^2 - s * collarNvCut R s) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith

private def collarNvRaw (R : ℝ) (p : Euc 3 × Euc 2) : Euc 3 :=
  (R + p.2 0) • p.1

private def collarNvExt (R H c : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  let q := collarNvRaw R p
  WithLp.toLp 2 ![q 0, H + R + q 1 - collarNvSag R (q 0 ^ 2 + q 2 ^ 2) - c * q 0 ^ 2,
    q 2, p.2 1]

private lemma collarNvExt_contDiff {R : ℝ} (H c : ℝ) (hR : 0 < R) :
    ContDiff ℝ ∞ (collarNvExt R H c) := by
  have hq : ContDiff ℝ ∞ (collarNvRaw R) :=
    (contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)).smul contDiff_fst
  have hqcd (i : Fin 3) : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => collarNvRaw R p i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hq
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact hqcd 0
      · exact ((contDiff_const.add (hqcd 1)).sub
          ((collarNvSag_contDiff hR).comp (((hqcd 0).pow 2).add ((hqcd 2).pow 2)))).sub
          (contDiff_const.mul ((hqcd 0).pow 2))
      · exact hqcd 2
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd)

private lemma collarNvExt_inj {R H c : ℝ} (hR : 1 < R) (a b : SphereS2 × ClosedD2)
    (heq : collarNvExt R H c (a.1.1,a.2.1) = collarNvExt R H c (b.1.1,b.2.1)) : a = b := by
  let qa := collarNvRaw R (a.1.1,a.2.1)
  let qb := collarNvRaw R (b.1.1,b.2.1)
  have h0 : qa 0 = qb 0 := congrArg (fun z : Euc4 => z 0) heq
  have h2 : qa 2 = qb 2 := congrArg (fun z : Euc4 => z 2) heq
  have h3 : a.2.1 1 = b.2.1 1 := congrArg (fun z : Euc4 => z 3) heq
  have h1' : H+R+qa 1-collarNvSag R (qa 0^2+qa 2^2)-c*qa 0^2 =
      H+R+qb 1-collarNvSag R (qb 0^2+qb 2^2)-c*qb 0^2 :=
    congrArg (fun z : Euc4 => z 1) heq
  rw [h0,h2] at h1'
  have h1 : qa 1 = qb 1 := by linarith
  have hq : qa = qb := PiLp.ext fun i => by fin_cases i <;> assumption
  have ha0 : |a.2.1 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le a.2.1 (0 : Fin 2)).trans
      (mem_closedBall_zero_iff.mp a.2.2)
  have hb0 : |b.2.1 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le b.2.1 (0 : Fin 2)).trans
      (mem_closedBall_zero_iff.mp b.2.2)
  have ha : 0 < R+a.2.1 0 := by linarith [(abs_le.mp ha0).1]
  have hb : 0 < R+b.2.1 0 := by linarith [(abs_le.mp hb0).1]
  have ha_norm : ‖qa‖ = R+a.2.1 0 := by
    change ‖(R+a.2.1 0) • a.1.1‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mem_sphere_zero_iff_norm.mp a.1.2, mul_one]
  have hb_norm : ‖qb‖ = R+b.2.1 0 := by
    change ‖(R+b.2.1 0) • b.1.1‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb, mem_sphere_zero_iff_norm.mp b.1.2, mul_one]
  have hR_eq : R+a.2.1 0 = R+b.2.1 0 := ha_norm.symm.trans ((congrArg norm hq).trans hb_norm)
  have hv : a.2 = b.2 := Subtype.ext (PiLp.ext fun i => by
    fin_cases i
    · change a.2.1 0 = b.2.1 0; linarith
    · exact h3)
  have hw : a.1 = b.1 := by
    apply Subtype.ext
    change (R+a.2.1 0) • a.1.1 = (R+b.2.1 0) • b.1.1 at hq
    rw [hR_eq] at hq
    exact smul_right_injective (Euc 3) hb.ne' hq
  exact Prod.ext hw hv

private def collarNvSphere (R H c : ℝ) (hR : 1 < R) :
    AnnularCInfFramedSphere Euc4 ∅ where
  framing := ⟨fun p => collarNvExt R H c (p.1.1,p.2.1),
    (collarNvExt_contDiff H c (by linarith)).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))⟩
  disjoint_K := Set.disjoint_empty _
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun a _ b _ h => collarNvExt_inj hR a b h⟩
  extMap := collarNvExt R H c
  contMDiffOn_extMap := (collarNvExt_contDiff H c (by linarith)).contMDiff.contMDiffOn
  extMap_eq := fun _ _ => rfl

private lemma collarNvSphere_core_formula {R H c : ℝ} (hR : 1 < R) (w : SphereS2) :
    (collarNvSphere R H c hR).core w =
    WithLp.toLp 2 ![R*w.1 0,H+R+R*w.1 1-collarNvSag R ((R*w.1 0)^2+(R*w.1 2)^2)-c*(R*w.1 0)^2,
      R*w.1 2, (0 : ℝ)] := by
  change collarNvExt R H c (w.1,(0:Euc 2)) = _
  simp [collarNvExt,collarNvRaw,PiLp.smul_apply]

private lemma collarNvSphere_core_eq {R H c : ℝ} (hR : 1 < R) (x : Euc4) :
    x ∈ Set.range (collarNvSphere R H c hR).core ↔
      x 3 = 0 ∧
      x 0 ^ 2 + (x 1 - H - R + collarNvSag R (x 0 ^ 2 + x 2 ^ 2) + c * x 0 ^ 2)^2 +
        x 2 ^ 2 = R^2 := by
  have hRp : 0 < R := by linarith
  constructor
  · rintro ⟨w,rfl⟩
    have hw : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    rw [collarNvSphere_core_formula]
    change (0 : ℝ) = 0 ∧
      (R*w.1 0)^2 +
       (H+R+R*w.1 1-collarNvSag R ((R*w.1 0)^2+(R*w.1 2)^2)-c*(R*w.1 0)^2-H-R+
        collarNvSag R ((R*w.1 0)^2+(R*w.1 2)^2)+c*(R*w.1 0)^2)^2 +
       (R*w.1 2)^2 = R^2
    constructor
    · rfl
    · ring_nf
      linear_combination R^2 * hw
  · rintro ⟨hx3,hx⟩
    let u : Euc 3 := WithLp.toLp 2 ![x 0 / R,
      (x 1 - H - R + collarNvSag R (x 0 ^ 2+x 2 ^ 2)+c*x 0 ^ 2) / R,x 2 / R]
    have hu_norm : ‖u‖ = 1 := by
      have hs : ‖u‖^2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        change (x 0 / R)^2 +
          ((x 1-H-R+collarNvSag R (x 0^2+x 2^2)+c*x 0^2)/R)^2 +
          (x 2/R)^2 = 1
        field_simp
        simpa only [mul_comm c] using hx
      nlinarith [norm_nonneg u]
    let w : SphereS2 := ⟨u, mem_sphere_zero_iff_norm.mpr hu_norm⟩
    refine ⟨w, ?_⟩
    have h0 : R*u 0 = x 0 := by change R*(x 0/R)=_; field_simp
    have h2 : R*u 2 = x 2 := by change R*(x 2/R)=_; field_simp
    have h1 : R*u 1 = x 1-H-R+collarNvSag R (x 0^2+x 2^2)+c*x 0^2 := by
      change R*((x 1-H-R+collarNvSag R (x 0^2+x 2^2)+c*x 0^2)/R) = _
      field_simp
    rw [collarNvSphere_core_formula]
    apply PiLp.ext
    intro i
    fin_cases i
    · change R*u 0 = _; exact h0
    · change H+R+R*u 1-collarNvSag R ((R*u 0)^2+(R*u 2)^2)-c*(R*u 0)^2 = _
      rw [h0,h1,h2]; ring <;> rfl
    · change R*u 2 = _; exact h2
    · change (0:ℝ) = _; exact hx3.symm

private def collarNvSwap : Euc4 ≃ₜ Euc4 where
  toFun x := WithLp.toLp 2 ![x 0,x 1,x 3,x 2]
  invFun x := WithLp.toLp 2 ![x 0,x 1,x 3,x 2]
  left_inv x := PiLp.ext fun i => by fin_cases i <;> rfl
  right_inv x := PiLp.ext fun i => by fin_cases i <;> rfl
  continuous_toFun := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp
    (continuous_pi fun i => by fin_cases i <;> exact (PiLp.continuous_apply 2 _ _))
  continuous_invFun := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp
    (continuous_pi fun i => by fin_cases i <;> exact (PiLp.continuous_apply 2 _ _))

private lemma collarNvSwap_sm : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ collarNvSwap := by
  apply ContDiff.contMDiff
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)

/-- Actual closed annular belt sphere in the Euclidean collar example. -/
def collarNvBelt : AnnularCInfFramedSphere Euc4 ∅ :=
  (collarNvSphere 50 1 0 (by norm_num)).compDiffeo collarNvSwap collarNvSwap_sm

/-- Actual closed annular attaching sphere in the Euclidean collar example. -/
def collarNvAtt : AnnularCInfFramedSphere Euc4 ∅ :=
  collarNvSphere 10000 2 2 (by norm_num)

private lemma collarNvBelt_eq (x : Euc4) :
    x ∈ Set.range collarNvBelt.core ↔ x 2 = 0 ∧
      x 0^2 + (x 1-1-50+collarNvSag 50 (x 0^2+x 3^2))^2 + x 3^2 = (50:ℝ)^2 := by
  have he : x ∈ Set.range collarNvBelt.core ↔
      collarNvSwap.symm x ∈ Set.range (collarNvSphere 50 1 0 (by norm_num)).core := by
    constructor
    · rintro ⟨w,h⟩
      refine ⟨w, ?_⟩
      change collarNvSwap ((collarNvSphere 50 1 0 (by norm_num)).core w) = x at h
      simpa only [collarNvSwap.symm_apply_apply] using congrArg collarNvSwap.symm h
    · rintro ⟨w,h⟩
      refine ⟨w, ?_⟩
      change collarNvSwap ((collarNvSphere 50 1 0 (by norm_num)).core w) = x
      rw [h, collarNvSwap.apply_symm_apply]
  rw [he, collarNvSphere_core_eq]
  change _ ∧ (_ + (_ + 0 * _)^2 + _ = _) ↔ _
  simp only [zero_mul, add_zero]
  rfl

private lemma collarNvAtt_eq (x : Euc4) :
    x ∈ Set.range collarNvAtt.core ↔ x 3 = 0 ∧
      x 0^2 + (x 1-2-10000+collarNvSag 10000 (x 0^2+x 2^2)+2*x 0^2)^2 +
        x 2^2 = (10000:ℝ)^2 :=
  collarNvSphere_core_eq (by norm_num) x

private lemma collarNvThick_bounds {x : Euc4} (hx : x ∈ whitneyModelOuterThickOpen) :
    |x 0| ≤ 10 ∧ x 1 ≤ 12 ∧ x 2 ^ 2 + x 3 ^ 2 ≤ 4 := by
  rcases hx with ⟨⟨θ,v⟩,⟨_,hv⟩,rfl⟩
  have hv0 : |v 0| < 1 + 1/64 := lt_of_le_of_lt (le_max_left _ _) hv
  have hv23 : Real.sqrt (v 1 ^ 2+v 2 ^ 2) < 1+1/64 := lt_of_le_of_lt (le_max_right _ _) hv
  have hv23' := Real.sq_sqrt (show 0 ≤ v 1^2+v 2^2 by positivity)
  have hθsq : θ.1 0^2+θ.1 1^2=1 := by
    have h := congrArg (fun t : ℝ => t^2) (norm_eq_one_of_boundaryS1 θ)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs,sq_abs] using h
  have hθ0 : |θ.1 0| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (θ.1 1)]
  have hθ1 : |θ.1 1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (θ.1 0)]
  have hr0 : 0 < whitneyCollarRad θ (v 0) := whitneyCollarRad_pos (abs_lt.mp hv0).1.le
  have hr10 : whitneyCollarRad θ (v 0) ≤ 10 := by
    unfold whitneyCollarRad
    have hro := whitneyROut_bounds θ
    nlinarith [(abs_lt.mp hv0).2,
      mul_nonneg (sub_nonneg.mpr (show 1/8 ≤ whitneyROut θ by linarith [hro.1]))
        (sub_nonneg.mpr (abs_lt.mp hv0).2.le)]
  refine ⟨?_, ?_, ?_⟩
  · change |whitneyCollarRad θ (v 0)*θ.1 0| ≤ 10
    rw [abs_mul, abs_of_pos hr0]
    exact (mul_le_mul_of_nonneg_left hθ0 hr0.le).trans (by simpa using hr10)
  · change 3/2+whitneyCollarRad θ (v 0)*θ.1 1 ≤ 12
    have hm := mul_le_mul_of_nonneg_left (abs_le.mp hθ1).2 hr0.le
    linarith
  · change v 1^2+v 2^2 ≤ 4
    nlinarith [Real.sqrt_nonneg (v 1^2+v 2^2)]

private lemma collarNvBranches {R H c a b y : ℝ}
    (hR : 0 < R) (hsmall : a^2+b^2 ≤ R^2/4) :
    a^2+(y-H-R+collarNvSag R (a^2+b^2)+c*a^2)^2+b^2=R^2 ↔
      y=H-c*a^2 ∨ y=H-c*a^2+2*Real.sqrt (R^2-(a^2+b^2)) := by
  have hs : 0 ≤ R^2-(a^2+b^2) := by nlinarith
  have hr := Real.sq_sqrt hs
  rw [collarNvSag_eq hR hsmall]
  constructor
  · intro h
    have he : (y-H+c*a^2)*(y-H+c*a^2-2*Real.sqrt (R^2-(a^2+b^2)))=0 := by
      linear_combination h - hr
    rcases mul_eq_zero.mp he with h | h
    · left; linarith
    · right; linarith
  · rintro (rfl|rfl) <;> nlinarith [hr]

private lemma collarNvBelt_bounds {x : Euc4} (hx : x ∈ Set.range collarNvBelt.core) :
    x 0^2 ≤ 2500 ∧ 1 ≤ x 1 ∧ x 1 ≤ 101 := by
  obtain ⟨_,hh⟩ := (collarNvBelt_eq x).mp hx
  let s := x 0^2+x 3^2
  let q := x 1-1-50+collarNvSag 50 s
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hh' : q^2+s=2500 := by dsimp only [q,s]; nlinarith
  have hs : s ≤ 2500 := by nlinarith [sq_nonneg q]
  have hr := Real.sq_sqrt (show 0 ≤ 2500-s by linarith)
  have hq : |q| = Real.sqrt (2500-s) := by
    apply (sq_eq_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, hr]; linarith
  have hql : -Real.sqrt (2500-s) ≤ q ∧ q ≤ Real.sqrt (2500-s) :=
    abs_le.mp (le_of_eq hq)
  have hq50 : Real.sqrt (2500-s) ≤ 50 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [hr]; linarith
  have hb := collarNvSag_bounds (R:=50) (by norm_num) hs0 (by norm_num; exact hs)
  norm_num at hb
  refine ⟨by dsimp only [s] at hs; nlinarith [sq_nonneg (x 3)], ?_, ?_⟩
  · dsimp only [q] at hql; linarith [hb.2]
  · dsimp only [q] at hql; linarith [hb.1]

private lemma collarNvBelt_box_eq {x : Euc4} (hb : |x 0| ≤ 10 ∧ x 1 ≤ 12 ∧ x 2^2+x 3^2 ≤ 4) :
    x ∈ Set.range collarNvBelt.core ↔ x 1=1 ∧ x 2=0 := by
  have hs0 : x 0^2 ≤ 100 := by rw [← sq_abs]; nlinarith [hb.1, abs_nonneg (x 0)]
  have hs : x 0^2+x 3^2 ≤ (50:ℝ)^2/4 := by nlinarith [hb.2.2,sq_nonneg (x 2)]
  have hroot : 40 < Real.sqrt ((50:ℝ)^2-(x 0^2+x 3^2)) := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by linarith)]; norm_num at hs ⊢; linarith
  rw [collarNvBelt_eq]
  have he := collarNvBranches (R:=50) (H:=1) (c:=0) (a:=x 0) (b:=x 3) (y:=x 1) (by norm_num) hs
  simp only [zero_mul,add_zero,sub_zero] at he
  rw [he]
  constructor
  · rintro ⟨h2,h1|h1⟩
    · exact ⟨h1,h2⟩
    · linarith [hb.2.1]
  · rintro ⟨h1,h2⟩; exact ⟨h2,Or.inl h1⟩

private lemma collarNvAtt_box_eq {x : Euc4} (hb : |x 0| ≤ 10 ∧ x 1 ≤ 12 ∧ x 2^2+x 3^2 ≤ 4) :
    x ∈ Set.range collarNvAtt.core ↔ x 1=2-2*x 0^2 ∧ x 3=0 := by
  have hs0 : x 0^2 ≤ 100 := by rw [← sq_abs]; nlinarith [hb.1, abs_nonneg (x 0)]
  have hs : x 0^2+x 2^2 ≤ (10000:ℝ)^2/4 := by nlinarith [hb.2.2,sq_nonneg (x 3)]
  have hroot : 8000 < Real.sqrt ((10000:ℝ)^2-(x 0^2+x 2^2)) := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by linarith)]; norm_num at hs ⊢; linarith
  rw [collarNvAtt_eq, collarNvBranches (R:=10000) (H:=2) (c:=2) (a:=x 0) (b:=x 2)
    (y:=x 1) (by norm_num) hs]
  constructor
  · rintro ⟨h3,h1|h1⟩
    · exact ⟨h1,h3⟩
    · linarith [hb.2.1,hs0]
  · rintro ⟨h1,h3⟩; exact ⟨h3,Or.inl h1⟩

/-- The genuine Euclidean belt and attaching cores avoid the WHOLE standard
inner handle, including the center hole absent from the thick collar. -/
theorem collarNv_inner_disjoint :
    Disjoint (Set.range whitneyInnerParam) (Set.range collarNvBelt.core ∪ Set.range collarNvAtt.core) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨q,rfl⟩ h
  have hc (w : ClosedD2) (i : Fin 2) : |w.1 i| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w.1 i).trans (mem_closedBall_zero_iff.mp w.2)
  have hb : |whitneyInnerParam q 0| ≤ 10 ∧ whitneyInnerParam q 1 ≤ 12 ∧
      whitneyInnerParam q 2 ^ 2 + whitneyInnerParam q 3 ^ 2 ≤ 4 := by
    change |(1/8:ℝ)*q.1.1 0| ≤ 10 ∧ 3/2+(1/8:ℝ)*q.1.1 1 ≤ 12 ∧
      q.2.1 0 ^ 2+q.2.1 1 ^ 2 ≤ 4
    refine ⟨?_,?_,?_⟩
    · rw [abs_mul,show |(1/8:ℝ)|=1/8 by norm_num]; linarith [hc q.1 0]
    · linarith [(abs_le.mp (hc q.1 1)).2]
    · have h0 := hc q.2 0
      have h1 := hc q.2 1
      have h0' : q.2.1 0^2 ≤ 1 := by rw [← sq_abs]; nlinarith [h0,abs_nonneg (q.2.1 0)]
      have h1' : q.2.1 1^2 ≤ 1 := by rw [← sq_abs]; nlinarith [h1,abs_nonneg (q.2.1 1)]
      linarith
  rcases h with h|h
  · have he := ((collarNvBelt_box_eq hb).mp h).1
    change 3/2+(1/8:ℝ)*q.1.1 1 = 1 at he
    linarith [(abs_le.mp (hc q.1 1)).1]
  · have he := ((collarNvAtt_box_eq hb).mp h).1
    change 3/2+(1/8:ℝ)*q.1.1 1 = 2-2*((1/8:ℝ)*q.1.1 0)^2 at he
    have h0 : q.1.1 0 ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hc q.1 0,abs_nonneg (q.1.1 0)]
    nlinarith [h0,(abs_le.mp (hc q.1 1)).2]

/-- Every intersection in the whole Euclidean space, not just in the collar,
is one of the two local model crossings. -/
theorem collarNvCross_eq (x : Euc4) :
    x ∈ Set.range collarNvBelt.core ∩ Set.range collarNvAtt.core ↔
      x 0^2=1/2 ∧ x 1=1 ∧ x 2=0 ∧ x 3=0 := by
  constructor
  · intro h
    have hb := collarNvBelt_bounds h.1
    obtain ⟨hx2,hb'⟩ := (collarNvBelt_eq x).mp h.1
    obtain ⟨hx3,ha'⟩ := (collarNvAtt_eq x).mp h.2
    have ha_small : x 0^2+x 2^2 ≤ (10000:ℝ)^2/4 := by rw [hx2]; norm_num; linarith [hb.1]
    have ha_root : 8000 < Real.sqrt ((10000:ℝ)^2-(x 0^2+x 2^2)) := by
      apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by linarith)]; norm_num at ha_small ⊢; linarith
    have ha_branch := (collarNvBranches (R:=10000) (H:=2) (c:=2) (a:=x 0) (b:=x 2) (y:=x 1)
      (by norm_num) ha_small).mp ha'
    have ha1 : x 1=2-2*x 0^2 := by
      rcases ha_branch with h|h
      · exact h
      · linarith [hb.1,hb.2.2]
    have h0 : x 0^2 ≤ 1/2 := by linarith [hb.2.1]
    have hb_small : x 0^2+x 3^2 ≤ (50:ℝ)^2/4 := by rw [hx3]; norm_num; linarith
    have hb_root : 40 < Real.sqrt ((50:ℝ)^2-(x 0^2+x 3^2)) := by
      apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by linarith)]; norm_num at hb_small ⊢; linarith
    have hb_branch := (collarNvBranches (R:=50) (H:=1) (c:=0) (a:=x 0) (b:=x 3)
      (y:=x 1) (by norm_num) hb_small).mp (by simpa using hb')
    simp only [zero_mul,sub_zero] at hb_branch
    have hb1 : x 1=1 := by
      rcases hb_branch with h|h
      · exact h
      · linarith [ha1,sq_nonneg (x 0)]
    exact ⟨by linarith,hb1,hx2,hx3⟩
  · rintro ⟨h0,h1,h2,h3⟩
    constructor
    · apply (collarNvBelt_eq x).mpr
      refine ⟨h2, ?_⟩
      have hs : x 0^2+x 3^2 ≤ (50:ℝ)^2/4 := by rw [h0,h3]; norm_num
      have hb := (collarNvBranches (R:=50) (H:=1) (c:=0) (a:=x 0) (b:=x 3) (y:=x 1)
        (by norm_num) hs).mpr (Or.inl (by simpa using h1))
      simpa only [zero_mul,add_zero] using hb
    · refine (collarNvAtt_eq x).mpr ⟨h3,?_⟩
      have hs : x 0^2+x 2^2 ≤ (10000:ℝ)^2/4 := by rw [h0,h2]; norm_num
      exact (collarNvBranches (R:=10000) (H:=2) (c:=2) (a:=x 0) (b:=x 2) (y:=x 1)
        (by norm_num) hs).mpr (Or.inl (by linarith))

private lemma collarNvCross_mem_collar {x : Euc4}
    (h : x ∈ Set.range collarNvBelt.core ∩ Set.range collarNvAtt.core) :
    x ∈ whitneyModelOuterCollar := by
  obtain ⟨h0,h1,h2,h3⟩ := (collarNvCross_eq x).mp h
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [abs_le]; constructor <;> nlinarith
  · rw [h1]; norm_num
  · rw [h2,h3]; norm_num
  · rw [h0,h1]; norm_num

/-- Dummy zero control on the explicit bounded chart; the global proper-control
hypothesis is not involved in the local nonvacuity test. -/
def collarNvR : Euc4 → HalfLine := fun _ => 0

def collarNvDelta : ControlRadius := ControlRadius.const 1 (by norm_num)

def collarNvP : Unit → Euc4 := fun _ => WithLp.toLp 2 ![(0:ℝ),100,0,0]

/-- The local chart has both genuine crossings of the two closed spheres.
The marked point is deliberately outside the chart: this is not Step 2 data
and asserts no distinguished positive diagonal in the Euclidean model. -/
def collarNvSystem :
    SmoothOuterCollarSystem collarNvR collarNvDelta Unit Unit Unit
      (fun _ => collarNvBelt) (fun _ => collarNvAtt) (Equiv.refl Unit) collarNvP
      (fun _ => ()) (fun _ => ()) := by
  refine
    { φ := fun _ => id
      φ_sm := fun _ => contMDiff_id.contMDiffOn
      φ_open := fun _ => isOpen_whitneyModelOuterThickOpen.isOpenEmbedding_subtypeVal
      φ_bij := ?_
      φ_pw := ?_
      φ_lf := locallyFinite_of_finite _
      φ_small := ?_
      φ_disj_p := ?_
      φ_A_thick := ?_
      φ_B_thick := ?_
      φ_otherA_thick := ?_
      φ_otherB_thick := ?_
      excess_cover := ?_ }
  · intro k x hx
    simpa [chartAt_self_eq,fderiv_id] using (Function.bijective_id : Function.Bijective (id : Euc4 → Euc4))
  · intro k l hne; exact (hne (Subsingleton.elim _ _)).elim
  · intro k x hx y hy
    change dist (0:HalfLine) 0 < chainControlRadius collarNvDelta 4 (by omega) 0
    rw [dist_self]
    exact (chainControlRadius collarNvDelta 4 (by omega)).pos 0
  · intro k
    rw [Set.image_id]
    apply Set.disjoint_left.mpr
    rintro _ hm ⟨a,rfl⟩
    have hh := hm.1.2.1
    change |(100:ℝ)| ≤ 3 at hh
    norm_num at hh
  · intro k
    rw [Set.image_id, Set.image_id]
    ext x
    constructor
    · rintro ⟨hatt,hx⟩
      exact ⟨hx,(collarNvAtt_box_eq (collarNvThick_bounds hx)).mp hatt⟩
    · rintro ⟨hx,hEq⟩
      exact ⟨(collarNvAtt_box_eq (collarNvThick_bounds hx)).mpr hEq,hx⟩
  · intro k
    rw [Set.image_id, Set.image_id]
    ext x
    constructor
    · rintro ⟨hbelt,hx⟩
      exact ⟨hx,(collarNvBelt_box_eq (collarNvThick_bounds hx)).mp hbelt⟩
    · rintro ⟨hx,hEq⟩
      exact ⟨(collarNvBelt_box_eq (collarNvThick_bounds hx)).mpr hEq,hx⟩
  · intro k y hy; exact (hy (Subsingleton.elim _ _)).elim
  · intro k x hx; exact (hx (Subsingleton.elim _ _)).elim
  · intro i j m hm _
    exact ⟨(),Subsingleton.elim _ _,Subsingleton.elim _ _,⟨m,collarNvCross_mem_collar ⟨hm.2,hm.1⟩,rfl⟩⟩

/-- A one-member collar with genuinely nonempty, distinct crossing data. The
two mixed points are explicitly the local arch/flat model points. -/
theorem smoothOuterCollarSystem_euc4_nonvacuous :
    ∃ C : SmoothOuterCollarSystem collarNvR collarNvDelta Unit Unit Unit
      (fun _ => collarNvBelt) (fun _ => collarNvAtt) (Equiv.refl Unit) collarNvP
      (fun _ => ()) (fun _ => ()),
      ∃ x y : Euc4, x ≠ y ∧
        x ∈ Set.range collarNvBelt.core ∩ Set.range collarNvAtt.core ∧
        y ∈ Set.range collarNvBelt.core ∩ Set.range collarNvAtt.core ∧
        x ∈ C.φ () '' whitneyModelOuterCollar ∧ y ∈ C.φ () '' whitneyModelOuterCollar := by
  let a : ℝ := Real.sqrt (1/2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have ha2 : a^2=1/2 := Real.sq_sqrt (by norm_num)
  let x : Euc4 := WithLp.toLp 2 ![a,(1:ℝ),0,0]
  let y : Euc4 := WithLp.toLp 2 ![-a,(1:ℝ),0,0]
  have hx : x ∈ Set.range collarNvBelt.core ∩ Set.range collarNvAtt.core :=
    (collarNvCross_eq x).mpr ⟨ha2,rfl,rfl,rfl⟩
  have hy : y ∈ Set.range collarNvBelt.core ∩ Set.range collarNvAtt.core :=
    (collarNvCross_eq y).mpr ⟨by change (-a)^2=1/2; simpa using ha2,rfl,rfl,rfl⟩
  refine ⟨collarNvSystem,x,y,?_,hx,hy,⟨x,collarNvCross_mem_collar hx,rfl⟩,
    ⟨y,collarNvCross_mem_collar hy,rfl⟩⟩
  intro he
  have h : a=-a := congrArg (fun z : Euc4 => z 0) he
  linarith

#print axioms collarNvSystem
#print axioms smoothOuterCollarSystem_euc4_nonvacuous

end Poincare4DModern.Outer
