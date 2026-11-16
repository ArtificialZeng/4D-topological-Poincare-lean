import CLRNegativeBase

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.CLR
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap leftParameter rightParameter)

theorem local_gap (negative j : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ) :
    (jLocalR negative j lam q).1.re-(jLocalR negative j lam q).1.im =
      jSide j*(PCA2.regBase negative lam q).1 := by
  cases j <;> simp [jLocalR,PCA2.regBase,jSide,collarRadius1,collarRadius2] <;> ring

theorem negative_cone_base_lower {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PCA2.PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hlo : 0 ≤ jSide j*(q.1.re-jTau j)) (hhi : jSide j*(q.1.re-jTau j) < T.coordinates.η)
    (hn : sign k = true) :
    gap-2*(rightParameter true-leftParameter true)*(jSide j*(q.1.re-jTau j))-
      regDepth T.coordinates.lam (-q.1.im) q.2/2 ≤ jSide j*(PCA2.regBase true T.coordinates.lam q).1 := by
  let u := AffineMap.lineMap (leftParameter true) (rightParameter true) (2*q.1.re)
  have hp : (collarBase true 0 (u,q.2.re)).2 = PCA2.phaseRef true j+q.2.re/2 := by
    simpa only [hn] using PCA2.base_zero_phase T j q hq hlo hhi
  have hs : jSide j*(collarBase true 0 (u,q.2.re)).1 =
      gap-2*(rightParameter true-leftParameter true)*(jSide j*(q.1.re-jTau j)) := by
    cases j <;> simp [collarBase,PCA2.phaseRef,jSide,jTau,u,lineMap_real,leftParameter,rightParameter] at hp ⊢ <;> nlinarith
  have hg := graph_lip (pcj_regDepth_nonneg T.coordinates.lam (-q.1.im) q.2)
    (by norm_num : (0:ℝ) ≤ 0) (u+q.2.re/2)
  rw [sub_zero,abs_of_nonneg (pcj_regDepth_nonneg _ _ _)] at hg
  have hf : |(PCA2.regBase true T.coordinates.lam q).1-(collarBase true 0 (u,q.2.re)).1| ≤
      regDepth T.coordinates.lam (-q.1.im) q.2/2 := by
    obtain ⟨hglo,hghi⟩ := abs_le.mp hg
    rw [abs_le]
    dsimp [PCA2.regBase,collarBase,u]
    constructor <;> linarith
  obtain ⟨hfl,hfu⟩ := abs_le.mp hf
  cases j <;> simp only [jSide,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul] at hs ⊢ <;> linarith

theorem negative_active_order {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PCA2.PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hlo : 0 ≤ jSide j*(q.1.re-jTau j)) (hhi : jSide j*(q.1.re-jTau j) < T.coordinates.η)
    (hd : 0 < regDepth T.coordinates.lam (-q.1.im) q.2)
    (hw : jWeightR j T.coordinates.lam q ≠ 0) (hn : sign k = true) :
    gap-T.coordinates.η/2 < (jPolarR2 true j T.coordinates.lam T.coordinates.η q).1.re-
      (jPolarR2 true j T.coordinates.lam T.coordinates.η q).1.im := by
  let X := jSide j*(q.1.re-jTau j)
  let W := regDepth T.coordinates.lam (-q.1.im) q.2
  let a := 2*(rightParameter true-leftParameter true)
  have hthin : X < 5*T.coordinates.η/128 := active_cone_thin T j q hq hd hw
  have hη : 0 < T.coordinates.η := T.coordinates.η_pos
  have he : T.coordinates.ε ≤ T.coordinates.η/16 := T.small.epsilon_bound
  have hW : W ≤ 5*T.coordinates.η/64 := by have hb := parent_depth_bound T.coordinates q hq; dsimp [W]; linarith
  have hA : PCA2.cutGap T.coordinates j q ≤ T.coordinates.η/16 := by
    have hh := PCA2.cutGap_le_edge T j q hq hlo hhi
    linarith
  have ha : a ≤ 9 := by dsimp [a,leftParameter,rightParameter,gap,normalRadius,portRadius]; linarith [Real.pi_le_four]
  have haX : a*X ≤ 9*X := mul_le_mul_of_nonneg_right ha hlo
  have hreg := negative_cone_base_lower T j q hq hlo hhi hn
  change gap-a*X-W/2 ≤ jSide j*(PCA2.regBase true T.coordinates.lam q).1 at hreg
  have hL : gap-T.coordinates.η/2 < (jLocalR2 true j T.coordinates.lam T.coordinates.η q).1.re-
      (jLocalR2 true j T.coordinates.lam T.coordinates.η q).1.im := by
    have hEq : (jLocalR2 true j T.coordinates.lam T.coordinates.η q).1.re-
        (jLocalR2 true j T.coordinates.lam T.coordinates.η q).1.im =
        jSide j*(PCA2.regBase true T.coordinates.lam q).1-PCA2.cutGap T.coordinates j q := by
      rw [←local_gap]
      dsimp [jLocalR2,PCA2.cutGap]
      ring
    rw [hEq]
    nlinarith only [hreg,haX,hthin,hW,hA,hη]
  have hηcap : T.coordinates.η ≤ 1/128 := T.small.eta_cap
  have hz : |q.2.re| ≤ 1/16 := (Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans T.coordinates.small)
  have hrad := outside_radius_lower true j q hlo (hhi.le.trans hηcap) hz
  have hO : gap-T.coordinates.η/2 < (jOut true j q).1.re-(jOut true j q).1.im := by
    have hi : q.1.im ≤ 0 := hq.2
    have heq : (jOut true j q).1.im = normalRadius+q.1.im := rfl
    rw [heq]
    have hg : gap = portRadius-normalRadius := rfl
    rw [hg]
    have hr : portRadius-4*X ≤ (jOut true j q).1.re := hrad
    have hb : portRadius-normalRadius-4*X ≤ (jOut true j q).1.re-(normalRadius+q.1.im) := by
      linarith only [hr,hi]
    calc
      _ < portRadius-normalRadius-4*X := by nlinarith only [hthin,hη]
      _ ≤ _ := hb
  have hcomb : (jPolarR2 true j T.coordinates.lam T.coordinates.η q).1.re-
      (jPolarR2 true j T.coordinates.lam T.coordinates.η q).1.im =
      (1-jWeightR j T.coordinates.lam q)*((jLocalR2 true j T.coordinates.lam T.coordinates.η q).1.re-
        (jLocalR2 true j T.coordinates.lam T.coordinates.η q).1.im)+
      jWeightR j T.coordinates.lam q*((jOut true j q).1.re-(jOut true j q).1.im) := by
    simp [jPolarR2]; ring
  rw [hcomb]
  obtain ⟨hw0,hw1⟩ := PCA2.jWeightR_bounds j T.coordinates.lam q
  have hwpos : 0 < jWeightR j T.coordinates.lam q := lt_of_le_of_ne hw0 (Ne.symm hw)
  have hh1 := mul_pos hwpos (sub_pos.mpr hO)
  have hh2 := mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hL.le)
  nlinarith

end Poincare4D.ParentCollarLead.CLR
