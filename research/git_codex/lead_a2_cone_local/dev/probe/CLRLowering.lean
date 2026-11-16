import CLRInverseBounds

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.CLR
open ThreeStageSmoothAtlas
open BoundaryPeriodicLocal (leftParameter rightParameter)

theorem negative_base_rows (d u z : ℝ) :
    z = (collarBase true d (u,z)).2+(collarBase true d (u,z)).1-
      smoothGraph d ((collarBase true d (u,z)).2-(collarBase true d (u,z)).1) ∧
    u = (collarBase true d (u,z)).2-(collarBase true d (u,z)).1-z/2 := by
  have he : (collarBase true d (u,z)).2-(collarBase true d (u,z)).1 = u+z/2 := by
    dsimp [collarBase]; ring
  rw [he]
  dsimp [collarBase]
  constructor <;> ring

theorem lowering_phase_bound {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PCA2.PieceParameters sign k) (j : Bool) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (he : jLocalR2 true j C.lam C.η q = jLocalR true j C.lam q') :
    |q.1.re-q'.1.re| ≤ 3*PCA2.cutGap C j q := by
  let A := PCA2.cutGap C j q
  let W := regDepth C.lam (-q.1.im) q.2
  let W' := regDepth C.lam (-q'.1.im) q'.2
  have hW0 : 0 ≤ W := pcj_regDepth_nonneg _ _ _
  have hW0' : 0 ≤ W' := pcj_regDepth_nonneg _ _ _
  let s := (PCA2.regBase true C.lam q).1
  let s' := (PCA2.regBase true C.lam q').1
  let β := (PCA2.regBase true C.lam q).2
  let β' := (PCA2.regBase true C.lam q').2
  let u := AffineMap.lineMap (leftParameter true) (rightParameter true) (2*q.1.re)
  let u' := AffineMap.lineMap (leftParameter true) (rightParameter true) (2*q'.1.re)
  have hA : 0 ≤ A := mul_nonneg (Real.smoothTransition.nonneg _) (PCA2.parent_regDepth_gap C q hq).1
  have hb := congrArg (fun y : ℂ × ℂ => y.1.re) he
  have hn := congrArg (fun y : ℂ × ℂ => y.1.im) he
  have hv := congrArg (fun y : ℂ × ℂ => y.2.im) he
  have hα := congrArg (fun y : ℂ × ℂ => y.2.re) he
  change (jLocalR true j C.lam q).1.re-A = (jLocalR true j C.lam q').1.re at hb
  change (jLocalR true j C.lam q).1.im = (jLocalR true j C.lam q').1.im at hn
  have hv' : q.2.im = q'.2.im := by
    cases j <;> simpa [jLocalR2,jLocalR] using hv
  have hD : |(-q.1.im)-(-q'.1.im)| ≤ 4*A/3 := by
    have hh := radial_depth_lowering (jLocalR true j C.lam q).1.re (jLocalR true j C.lam q).1.im A hA
    have hd : (collarRadialInv ((jLocalR true j C.lam q).1.re-A) (jLocalR true j C.lam q).1.im).2 = -q'.1.im := by
      rw [hb,hn]
      exact port_depth true j C.lam q'
    rw [hd,port_depth] at hh
    rwa [abs_sub_comm] at hh
  have hS : |s-s'| ≤ A := by
    have hh : jSide j*s' = jSide j*s-A := by
      rw [←local_gap true j C.lam q',←local_gap true j C.lam q]
      linarith only [hb,hn]
    rw [abs_le]
    cases j <;> simp only [jSide,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul] at hh <;>
      constructor <;> linarith
  have hβeq : β-β' = (smoothWeight W s-smoothWeight W' s')*q.2.im := by
    cases j <;> simp only [jLocalR2,jLocalR,Bool.false_eq_true,ite_false,ite_true,
      BoundaryPeriodicLocal.epsilon,BoundaryPeriodicLocal.phaseConstant,neg_one_mul,zero_add,mul_zero,add_zero] at hα
    all_goals
      rw [←hv'] at hα
      dsimp [β,β',s,s',W,W',PCA2.regBase]
      nlinarith only [hα]
  have hB : |β-β'| ≤ |s-s'|/2+|W-W'|/4 := by
    rw [hβeq,abs_mul]
    have hw := weight_joint_lip hW0 hW0' s s'
    have hvb : |q.2.im| ≤ 1/16 := (Complex.abs_im_le_norm _).trans (hq.1.2.1.le.trans C.small)
    calc
      _ ≤ (8*|s-s'|+4*|W-W'|)*(1/16) := mul_le_mul hw hvb (abs_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨hz,hu⟩ := negative_base_rows W u q.2.re
  obtain ⟨hz',hu'⟩ := negative_base_rows W' u' q'.2.re
  change q.2.re = β+s-smoothGraph W (β-s) at hz
  change q'.2.re = β'+s'-smoothGraph W' (β'-s') at hz'
  change u = β-s-q.2.re/2 at hu
  change u' = β'-s'-q'.2.re/2 at hu'
  have hZ : |q.2.re-q'.2.re| ≤ 4*|β-β'|+4*|s-s'|+|W-W'| := by
    have ht : |(β-s)-(β'-s')| ≤ |β-β'|+|s-s'| := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (β-β'),neg_le_abs (β-β'),
        le_abs_self (s-s'),neg_le_abs (s-s')]
    have hg := (graph_joint_lip hW0 hW0' (β-s) (β'-s')).trans
      (add_le_add (le_refl |W-W'|) (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3)))
    obtain ⟨hgl,hgu⟩ := abs_le.mp hg
    have hbl := neg_le_abs (β-β')
    have hbu := le_abs_self (β-β')
    have hsl := neg_le_abs (s-s')
    have hsu := le_abs_self (s-s')
    rw [abs_le]
    constructor <;> linarith
  have hW : |W-W'| ≤ |(-q.1.im)-(-q'.1.im)|+|q.2.re-q'.2.re|/4 :=
    depth_joint_lip C.profile _ _ _ _ hv'
  have hU : |u-u'| ≤ |β-β'|+|s-s'|+|q.2.re-q'.2.re|/2 := by
    rw [abs_le]
    constructor <;> linarith [neg_le_abs (β-β'),le_abs_self (β-β'),
      neg_le_abs (s-s'),le_abs_self (s-s'),neg_le_abs (q.2.re-q'.2.re),le_abs_self (q.2.re-q'.2.re)]
  have hbudget : |u-u'| ≤ 12*A := inverse_budget hA hD hS hB hZ hW hU
  let a := 2*(rightParameter true-leftParameter true)
  have ha : 4 ≤ a := by
    dsimp [a,leftParameter,rightParameter,BoundaryPeriodicLocal.gap,
      GlobalSelfPlumbing.normalRadius,GlobalSelfPlumbing.portRadius]
    linarith [Real.two_le_pi]
  have hdiff : u-u' = a*(q.1.re-q'.1.re) := by dsimp [u,u',a]; simp only [lineMap_real]; ring
  rw [hdiff,abs_mul,abs_of_nonneg (by linarith : 0 ≤ a)] at hbudget
  have hh := mul_le_mul_of_nonneg_right ha (abs_nonneg (q.1.re-q'.1.re))
  change |q.1.re-q'.1.re| ≤ 3*A
  linarith

end Poincare4D.ParentCollarLead.CLR
