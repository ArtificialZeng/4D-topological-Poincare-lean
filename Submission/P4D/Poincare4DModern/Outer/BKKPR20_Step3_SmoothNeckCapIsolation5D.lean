import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A6_EuclideanNeckModel5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! ## Uniform cap isolation for an actual smooth neck blend

The estimate is on a fixed cap coordinate neighbourhood, independent of the
neck scale. Merely taking compactness after shrinking the cap would not give a
uniform clearance result. Here the horizontal projection controls the original
cap coordinate by O(δ); then the endpoint's first-order tangent plane and the
strictly monotone blend height rule out any intersection outside the exact
flat strip. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open scoped Topology Manifold ContDiff BigOperators
open Set Metric Filter Poincare4DModern.Core Poincare4DModern.DiffTop
namespace Poincare4DModern.Outer

/-- Signed endpoint height after subtracting the tangent plane slope. -/
def neckCapHeight (K : Euc 2 →L[ℝ] Euc 2) (e : ℝ) (y : Euc4) : ℝ :=
  y 3 - e - (K (euc4PrjL_A6 y)) 1

lemma neckCapHeight_lip (K : Euc 2 →L[ℝ] Euc 2) (e : ℝ) (x y : Euc4) :
    |neckCapHeight K e x - neckCapHeight K e y| ≤ (1+‖K‖)*‖x-y‖ := by
  have heq : neckCapHeight K e x - neckCapHeight K e y =
      (x-y) 3 - (K (euc4PrjL_A6 (x-y))) 1 := by
    unfold neckCapHeight
    rw [map_sub,map_sub]
    simp
    ring
  rw [heq]
  have h₁ : |(x-y) 3| ≤ ‖x-y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) (3:Fin 4)
  have h₂ : |(K (euc4PrjL_A6 (x-y))) 1| ≤ ‖K‖*‖x-y‖ := by
    calc
      _ ≤ ‖K (euc4PrjL_A6 (x-y))‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (K (euc4PrjL_A6 (x-y))) (1:Fin 2)
      _ ≤ ‖K‖*‖euc4PrjL_A6 (x-y)‖ := K.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_euc4PrjL_A6_le _) (norm_nonneg _)
  exact (abs_sub _ _).trans (by nlinarith)

/-- Taylor estimate on a cap: horizontal derivative P and height slope K. -/
lemma exists_neckCap_taylor
    (H : Euc4 → Euc4) (P : Euc 2 →L[ℝ] Euc 2) (K : Euc 2 →L[ℝ] Euc 2)
    {e r : ℝ} (hr : 0<r)
    (hHcd : ContDiffOn ℝ ∞ H (Metric.ball 0 r))
    (hH0 : H 0 = WithLp.toLp 2 ![(0:ℝ),0,0,e])
    (hJ : ∀ q : Euc 2, fderiv ℝ H 0 (euc4IncL_A6 q) =
      euc2ProdToEuc4 (P q,K (P q)))
    {η : ℝ} (hη : 0<η) :
    ∃ a > 0, a ≤ r ∧ ∀ q : Euc 2, ‖q‖<a →
      ‖euc4PrjL_A6 (H (euc4IncL_A6 q)) - P q‖ ≤ η*‖q‖ ∧
      |neckCapHeight K e (H (euc4IncL_A6 q))| ≤ (1+‖K‖)*η*‖q‖ := by
  let p : Euc 2 → Euc4 := fun q => H 0 + euc2ProdToEuc4 (P q,K (P q))
  have hd := ((hHcd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableAt
    (by simp)).hasFDerivAt
  obtain ⟨a,ha,ht⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.bound hη)
  refine ⟨min a r, lt_min ha hr, min_le_right _ _,fun q hq => ?_⟩
  have hqin : dist (euc4IncL_A6 q) 0 < a := by
    rw [dist_zero_right,norm_euc4IncL_A6_eq]
    exact hq.trans_le (min_le_left _ _)
  have he : ‖H (euc4IncL_A6 q)-p q‖ ≤ η*‖q‖ := by
    have htq := ht hqin
    rw [sub_zero,hJ,norm_euc4IncL_A6_eq] at htq
    simpa [p,sub_sub] using htq
  have hp₁ : euc4PrjL_A6 (p q)=P q := by
    unfold p
    rw [map_add,hH0]
    simp only [euc4PrjL_A6_apply,euc4ToEuc2Prod_euc2ProdToEuc4]
    ext i; fin_cases i <;> simp [euc4PrjL_A6_apply,euc4ToEuc2Prod]
  have hp₂ : neckCapHeight K e (p q)=0 := by
    unfold neckCapHeight
    rw [hp₁]
    simp [p,hH0,euc2ProdToEuc4]
  refine ⟨?_,?_⟩
  · rw [← hp₁,← map_sub]
    exact (norm_euc4PrjL_A6_le _).trans he
  · have hlip := neckCapHeight_lip K e (H (euc4IncL_A6 q)) (p q)
    rw [hp₂,sub_zero] at hlip
    exact hlip.trans (by nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0≤1+‖K‖)])

namespace NeckBlendData_A6

lemma exists_core_lin_bounds (D : NeckBlendData_A6) :
    ∃ B : ℝ, 1≤B ∧ ∀ δ>0, ∀ z∈D.B_cyl, z 2=0 →
      ‖euc4PrjL_A6 (D.Φ_lin δ z)‖≤δ*B ∧
      ‖D.K_x (z 3)‖≤B ∧
      |(D.Φ_lin δ z) 3-neckHeightReparam δ D.c₀ D.c₁ (z 3)|≤δ*B^2 := by
  obtain ⟨L,hL,hval,_⟩ := D.exists_lip_all
  let B := L+D.M_B+1
  have hM := D.M_B_pos
  refine ⟨B,by dsimp [B];linarith,fun δ hδ z hz hz2 => ?_⟩
  have hz3 : |z 3|≤2 := hz.2.2.trans (by linarith [D.ε_le])
  have hw : ‖(euc4ToEuc2Prod z).1‖≤21/8 := hz.1.trans (by norm_num)
  have hv := hval (z 3) (euc4ToEuc2Prod z).1 hz3 hw
  have hγ : ‖D.γB (z 3)‖≤D.M_B := by
    have hh := D.norm_γB_le (z 3)
    unfold M_B
    nlinarith [D.ε_le,norm_nonneg D.Bt₀,norm_nonneg D.Bt₁,norm_nonneg D.Bx₀,norm_nonneg D.Bx₁]
  have hX : ‖euc4PrjL_A6 (D.Φ_lin δ z)‖≤δ*B := by
    rw [euc4PrjL_A6_apply,D.Φ_lin_fst,neckSqW_A6_eq_self hw,hz2,zero_smul,add_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by dsimp [B];linarith [hv.2.1])) hδ.le
  have hK : ‖D.K_x (z 3)‖≤B := hv.2.2.1.trans (by dsimp [B];linarith)
  refine ⟨hX,hK,?_⟩
  rw [D.Φ_lin_coord3,hz2,mul_zero,mul_zero,add_zero,add_sub_cancel_right]
  change |(D.K_x (z 3) (euc4PrjL_A6 (D.Φ_lin δ z))) 1|≤δ*B^2
  calc
    _ ≤ ‖D.K_x (z 3) (euc4PrjL_A6 (D.Φ_lin δ z))‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (D.K_x (z 3) (euc4PrjL_A6 (D.Φ_lin δ z))) (1:Fin 2)
    _ ≤ ‖D.K_x (z 3)‖*‖euc4PrjL_A6 (D.Φ_lin δ z)‖ := (D.K_x (z 3)).le_opNorm _
    _ ≤ B*(δ*B) := mul_le_mul hK hX (norm_nonneg _) (by dsimp [B];linarith)
    _ = _ := by ring

/-- Independent of the neck scale, the height is bounded away from either
endpoint outside its constant tangent-plane region. -/
lemma height_gap_lower (D : NeckBlendData_A6) {δ : ℝ} (hδ : 0<δ)
    (hδsm : δ*(D.c₀+D.c₁)≤1/2) {t : ℝ} (ht : -1/4≤t) :
    Real.smoothTransition (1/4) ≤ neckHeightReparam δ D.c₀ D.c₁ t+1 := by
  have hm := (strictMono_neckHeightReparam hδ D.hc₀ D.hc₁ hδsm).monotone ht
  have hS := Real.smoothTransition.nonneg (1/4)
  have hS1 := Real.smoothTransition.le_one (1/4)
  have h₀ : 0≤δ*D.c₀ := mul_nonneg hδ.le D.hc₀.le
  have h₁ : 0≤δ*D.c₁ := mul_nonneg hδ.le D.hc₁.le
  have hf : 1 ≤ 2-(5/4:ℝ)*(δ*D.c₁) := by nlinarith
  have ha : 0≤(1-Real.smoothTransition (1/4))*(δ*D.c₀*3/4) := mul_nonneg (by linarith) (by positivity)
  have hb := mul_le_mul_of_nonneg_left hf hS
  unfold neckHeightReparam at hm ⊢
  rw [show (-1/4:ℝ)+1/2=1/4 by norm_num] at hm
  nlinarith

lemma height_gap_upper (D : NeckBlendData_A6) {δ : ℝ} (hδ : 0<δ)
    (hδsm : δ*(D.c₀+D.c₁)≤1/2) {t : ℝ} (ht : t≤1/4) :
    1-Real.smoothTransition (3/4) ≤ 1-neckHeightReparam δ D.c₀ D.c₁ t := by
  have hm := (strictMono_neckHeightReparam hδ D.hc₀ D.hc₁ hδsm).monotone ht
  have hS := Real.smoothTransition.nonneg (3/4)
  have hS1 := Real.smoothTransition.le_one (3/4)
  have h₀ : 0≤δ*D.c₀ := mul_nonneg hδ.le D.hc₀.le
  have h₁ : 0≤δ*D.c₁ := mul_nonneg hδ.le D.hc₁.le
  have hf : 1 ≤ 2-(5/4:ℝ)*(δ*D.c₀) := by nlinarith
  have ha : 0≤Real.smoothTransition (3/4)*(δ*D.c₁*3/4) := mul_nonneg hS (by positivity)
  have hb := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hS1)
  unfold neckHeightReparam at hm ⊢
  rw [show (1/4:ℝ)+1/2=3/4 by norm_num] at hm
  nlinarith


/-- If the blend core meets one of its original caps inside a fixed
coordinate ball, the collision must occur in the exact endpoint strip.
The cap radius (a) and scale cutoff may be made uniformly smaller. -/
theorem exists_core_collision_in_endpoint_strip (D : NeckBlendData_A6)
    (H : Euc4 → Euc4) (P : Euc 2 →L[ℝ] Euc 2) (K : Euc 2 →L[ℝ] Euc 2)
    {e : ℝ} (he : e=-1 ∨ e=1)
    (hH_cd : ContDiffOn ℝ ∞ H (Metric.ball 0 D.r_H))
    (hH0 : H 0 = WithLp.toLp 2 ![(0:ℝ),0,0,e])
    (hJ : ∀ q : Euc 2, fderiv ℝ H 0 (euc4IncL_A6 q) =
      euc2ProdToEuc4 (P q,K (P q)))
    (hP : Function.Bijective P)
    (hKe : ∀ t : ℝ, 1/4≤e*t → D.K_x t=K) :
    ∃ a>0, a≤D.r_H ∧ ∃ δ₀>0, ∀ δ>0, δ≤δ₀ →
      ∀ z∈D.B_cyl, z 2=0 → |z 3|≤1 → ∀ q : Euc 2, ‖q‖<a →
        D.Φ_final δ z=H (euc4IncL_A6 q) → |z 3-e|≤2*D.ε := by
  obtain ⟨B,hB,hbound⟩ := D.exists_core_lin_bounds
  let Pinv : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective P
    (LinearMap.ker_eq_bot.mpr hP.1) (LinearMap.range_eq_top.mpr hP.2)
  let C := ‖Pinv.symm.toContinuousLinearMap‖+1
  have hC : 0<C := by dsimp [C]; positivity
  have hPco (q : Euc 2) : ‖q‖≤C*‖P q‖ := by
    have h := Pinv.symm.toContinuousLinearMap.le_opNorm (P q)
    change ‖Pinv.symm (Pinv q)‖≤‖Pinv.symm.toContinuousLinearMap‖*‖P q‖ at h
    rw [Pinv.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [C];linarith [norm_nonneg Pinv.symm.toContinuousLinearMap]) (norm_nonneg _))
  let Q := 2*C*(B+1)
  have hQ : 0<Q := by dsimp [Q]; positivity
  let m := min D.c₀ D.c₁
  have hm : 0<m := lt_min D.hc₀ D.hc₁
  have hε := D.ε_pos
  let η := min 1 (D.ε*m/(4*(1+‖K‖)))
  have hη : 0<η := lt_min one_pos (by positivity)
  have hηle : η≤1 := min_le_left _ _
  have hηsmall : (1+‖K‖)*η≤D.ε*m/4 := by
    have h := min_le_right (1:ℝ) (D.ε*m/(4*(1+‖K‖)))
    rw [le_div_iff₀ (by positivity : 0<4*(1+‖K‖))] at h
    change η*(4*(1+‖K‖))≤D.ε*m at h
    linarith
  let κ := min (1/(2*C)) (D.ε*m/(4*(1+‖K‖)*Q))
  have hκ : 0<κ := lt_min (by positivity) (by positivity)
  have hκC : C*κ≤1/2 := by
    have h := min_le_left (1/(2*C)) (D.ε*m/(4*(1+‖K‖)*Q))
    rw [le_div_iff₀ (by positivity : 0<2*C)] at h
    change κ*(2*C)≤1 at h
    linarith
  have hκQ : (1+‖K‖)*κ*Q≤D.ε*m/4 := by
    have h := min_le_right (1/(2*C)) (D.ε*m/(4*(1+‖K‖)*Q))
    rw [le_div_iff₀ (by positivity : 0<4*(1+‖K‖)*Q)] at h
    change κ*(4*(1+‖K‖)*Q)≤D.ε*m at h
    linarith
  obtain ⟨a,ha,har,htaylor⟩ := exists_neckCap_taylor H P K D.hrH hH_cd hH0 hJ hκ
  obtain ⟨dE,hdE,hE⟩ := D.exists_Etot_small η hη
  let g := min (Real.smoothTransition (1/4)) (1-Real.smoothTransition (3/4))
  have hg : 0<g := lt_min (Real.smoothTransition.pos_of_pos (by norm_num))
    (sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one (by norm_num)))
  let M := D.ε*m+B^2+‖K‖*B+1
  have hM : 0<M := by dsimp [M]; positivity
  let d := min dE (min (1/(2*(D.c₀+D.c₁))) (g/(2*M)))
  have hd : 0<d := lt_min hdE (lt_min (by have := D.hc₀; have := D.hc₁; positivity) (by positivity))
  refine ⟨a,ha,har,d,hd,fun δ hδ hδle z hz hz₂ hz₃ q hq heq => ?_⟩
  have hδE : δ≤dE := hδle.trans (min_le_left _ _)
  have hδsm : δ*(D.c₀+D.c₁)≤1/2 := by
    have h := hδle.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by have := D.hc₀; have := D.hc₁; positivity : 0<2*(D.c₀+D.c₁))] at h
    linarith
  have hδg : δ*M≤g/2 := by
    have h := hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity : 0<2*M)] at h
    linarith
  have hEb := (hE δ hδ hδE z hz).1
  obtain ⟨hX,hK,hZ⟩ := hbound δ hδ z hz hz₂
  have hXf : ‖euc4PrjL_A6 (D.Φ_final δ z)‖≤δ*(B+1) := by
    rw [Φ_final,map_add]
    calc
      _ ≤ ‖euc4PrjL_A6 (D.Φ_lin δ z)‖+‖euc4PrjL_A6 (D.E_tot δ z)‖ := norm_add_le _ _
      _ ≤ δ*B+η*δ := add_le_add hX ((norm_euc4PrjL_A6_le _).trans hEb)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hηle hδ.le]
  have hqt := htaylor q hq
  have hPq : ‖P q‖≤δ*(B+1)+κ*‖q‖ := by
    rw [← heq] at hqt
    have hPqeq : P q = euc4PrjL_A6 (D.Φ_final δ z) -
        (euc4PrjL_A6 (D.Φ_final δ z)-P q) := by abel
    rw [hPqeq]
    exact (norm_sub_le _ _).trans (add_le_add hXf hqt.1)
  have hqsmall : ‖q‖≤Q*δ := by
    have h := (hPco q).trans (mul_le_mul_of_nonneg_left hPq hC.le)
    have h' := mul_le_mul_of_nonneg_right hκC (norm_nonneg q)
    dsimp [Q]
    nlinarith
  have hcap : |neckCapHeight K e (D.Φ_final δ z)|≤D.ε*m*δ/4 := by
    rw [heq]
    calc
      _ ≤ (1+‖K‖)*κ*‖q‖ := hqt.2
      _ ≤ (1+‖K‖)*κ*(Q*δ) := mul_le_mul_of_nonneg_left hqsmall (by positivity)
      _ = ((1+‖K‖)*κ*Q)*δ := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hκQ hδ.le]
  have herr : |neckCapHeight K e (D.Φ_lin δ z)-neckCapHeight K e (D.Φ_final δ z)|≤D.ε*m*δ/4 := by
    have h := neckCapHeight_lip K e (D.Φ_lin δ z) (D.Φ_final δ z)
    rw [Φ_final,sub_add_cancel_left,norm_neg] at h
    calc
      _ ≤ (1+‖K‖)*‖D.E_tot δ z‖ := h
      _ ≤ (1+‖K‖)*(η*δ) := mul_le_mul_of_nonneg_left hEb (by positivity)
      _ = ((1+‖K‖)*η)*δ := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hηsmall hδ.le]
  have hlin : |neckCapHeight K e (D.Φ_lin δ z)|≤D.ε*m*δ/2 := by
    calc
      _ = |(neckCapHeight K e (D.Φ_lin δ z)-neckCapHeight K e (D.Φ_final δ z))+
          neckCapHeight K e (D.Φ_final δ z)| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have hnear : 1/4≤e*z 3 := by
    by_contra! hnot
    have hgap : g≤|neckHeightReparam δ D.c₀ D.c₁ (z 3)-e| := by
      rcases he with rfl|rfl
      · have h := D.height_gap_lower hδ hδsm (show -1/4≤z 3 by linarith)
        have hg' : g≤Real.smoothTransition (1/4) := min_le_left _ _
        calc
          g ≤ neckHeightReparam δ D.c₀ D.c₁ (z 3)+1 := hg'.trans h
          _ ≤ _ := by rw [sub_neg_eq_add]; exact le_abs_self _
      · have h := D.height_gap_upper hδ hδsm (show z 3≤1/4 by linarith)
        have hg' : g≤1-Real.smoothTransition (3/4) := min_le_right _ _
        calc
          g ≤ 1-neckHeightReparam δ D.c₀ D.c₁ (z 3) := hg'.trans h
          _ ≤ _ := by
            rw [show 1-neckHeightReparam δ D.c₀ D.c₁ (z 3) = -(neckHeightReparam δ D.c₀ D.c₁ (z 3)-1) by ring]
            exact neg_le_abs _
    have hKX : |(K (euc4PrjL_A6 (D.Φ_lin δ z))) 1|≤‖K‖*(δ*B) := by
      calc
        _ ≤ ‖K (euc4PrjL_A6 (D.Φ_lin δ z))‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (K (euc4PrjL_A6 (D.Φ_lin δ z))) (1:Fin 2)
        _ ≤ ‖K‖*‖euc4PrjL_A6 (D.Φ_lin δ z)‖ := K.le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_left hX (norm_nonneg _)
    have hgap' : |neckHeightReparam δ D.c₀ D.c₁ (z 3)-e|≤δ*M := by
      have he' : neckHeightReparam δ D.c₀ D.c₁ (z 3)-e =
          (neckHeightReparam δ D.c₀ D.c₁ (z 3)-(D.Φ_lin δ z) 3)+
          neckCapHeight K e (D.Φ_lin δ z)+(K (euc4PrjL_A6 (D.Φ_lin δ z))) 1 := by
        unfold neckCapHeight; ring
      rw [he']
      have hZ' : |neckHeightReparam δ D.c₀ D.c₁ (z 3)-(D.Φ_lin δ z) 3|≤δ*B^2 := by
        rw [abs_sub_comm]; exact hZ
      calc
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := add_le_add (add_le_add hZ' hlin) hKX
        _ ≤ _ := by dsimp [M]; nlinarith [mul_nonneg hδ.le (mul_nonneg hε.le hm.le)]
    linarith
  have hplane : neckCapHeight K e (D.Φ_lin δ z)=neckHeightReparam δ D.c₀ D.c₁ (z 3)-e := by
    unfold neckCapHeight
    rw [D.Φ_lin_coord3,hKe (z 3) hnear,hz₂,mul_zero,mul_zero,add_zero,euc4PrjL_A6_apply]
    ring
  rw [hplane] at hlin
  have hlower := neckHeightReparam_diff_lower_all hδ D.hc₀ D.hc₁ hδsm (z 3) e
  have heheight : neckHeightReparam δ D.c₀ D.c₁ e=e := by
    rcases he with rfl|rfl
    · rw [neckHeightReparam_of_le δ D.c₀ D.c₁ (by norm_num)]; ring
    · rw [neckHeightReparam_of_ge δ D.c₀ D.c₁ (by norm_num)]; ring
  rw [heheight] at hlower
  change δ*m*|z 3-e|≤_ at hlower
  by_contra! hnot
  have hh := mul_lt_mul_of_pos_left hnot (mul_pos hδ hm)
  nlinarith [mul_pos (mul_pos hδ hm) hε]

/-- Actual lower endpoint collision isolation. -/
theorem exists_lower_core_collision_strip (D : NeckBlendData_A6) :
    ∃ a>0, a≤D.r_H ∧ ∃ δ₀>0, ∀ δ>0, δ≤δ₀ →
      ∀ z∈D.B_cyl, z 2=0 → |z 3|≤1 → ∀ q : Euc 2, ‖q‖<a →
        D.Φ_final δ z=D.H₀ (euc4IncL_A6 q) → |z 3+1|≤2*D.ε := by
  have hP : Function.Bijective D.P₀ := by
    rw [← D.hPpath_0 0 le_rfl]
    exact D.hPpath_bij 0
  have hJ (q : Euc 2) : fderiv ℝ D.H₀ 0 (euc4IncL_A6 q)=euc2ProdToEuc4 (D.P₀ q,D.K₀ (D.P₀ q)) := by
    rw [D.hJ₀,euc4IncL_A6_apply,euc4ToEuc2Prod_euc2ProdToEuc4]
    simp [euc2ProdToEuc4]
  have hK (t : ℝ) (ht : 1/4≤(-1:ℝ)*t) : D.K_x t=D.K₀ := by
    rw [K_x,neckBlendBeta_A6_eq_zero (by linarith),sub_zero,one_smul,zero_smul,add_zero]
  simpa only [sub_neg_eq_add] using D.exists_core_collision_in_endpoint_strip D.H₀ D.P₀ D.K₀
    (Or.inl rfl) D.hH₀_cd D.hH₀_0 hJ hP hK

/-- Actual upper endpoint collision isolation. -/
theorem exists_upper_core_collision_strip (D : NeckBlendData_A6) :
    ∃ a>0, a≤D.r_H ∧ ∃ δ₀>0, ∀ δ>0, δ≤δ₀ →
      ∀ z∈D.B_cyl, z 2=0 → |z 3|≤1 → ∀ q : Euc 2, ‖q‖<a →
        D.Φ_final δ z=D.H₁ (euc4IncL_A6 q) → |z 3-1|≤2*D.ε := by
  have hP : Function.Bijective D.P₁ := by
    rw [← D.hPpath_1 1 le_rfl]
    exact D.hPpath_bij 1
  have hJ (q : Euc 2) : fderiv ℝ D.H₁ 0 (euc4IncL_A6 q)=euc2ProdToEuc4 (D.P₁ q,D.K₁ (D.P₁ q)) := by
    rw [D.hJ₁,euc4IncL_A6_apply,euc4ToEuc2Prod_euc2ProdToEuc4]
    simp [euc2ProdToEuc4]
  have hK (t : ℝ) (ht : 1/4≤(1:ℝ)*t) : D.K_x t=D.K₁ := by
    rw [K_x,neckBlendBeta_A6_eq_one (by linarith),sub_self,zero_smul,one_smul,zero_add]
  exact D.exists_core_collision_in_endpoint_strip D.H₁ D.P₁ D.K₁
    (Or.inr rfl) D.hH₁_cd D.hH₁_0 hJ hP hK

end NeckBlendData_A6

#print axioms NeckBlendData_A6.exists_lower_core_collision_strip
#print axioms NeckBlendData_A6.exists_upper_core_collision_strip

end Poincare4DModern.Outer
