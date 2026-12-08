import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01A1_TaylorAndSpeed4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

/-! Explicit local quarter-turn in the straightened base coordinates.
The circle coordinate is unchanged; the longitudinal/radial tangent
rotates through a right angle. Both ends have exact linear collars.
This model has a tunably small range in a prescribed local chart. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

set_option maxHeartbeats 1400000 in
theorem cdx25B2_local_quarter_turn
    (x : Euc 2) {R_top L : ℝ} (hL : 0 < L) (hR : 1+4*L < R_top) :
    ∃ (δ b R_base : ℝ) (U : Set Euc4) (Φ : Euc4 → Euc4),
      0 < δ ∧ δ ≤ L/4 ∧ L/2 ≤ b ∧ b ≤ 3*L/2 ∧
      1 < R_base-δ ∧ R_base+δ < R_top ∧
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧
      ContDiffOn ℝ ∞ Φ U ∧ (∀ z ∈ U, Function.Bijective (fderiv ℝ Φ z)) ∧
      InjOn Φ cdx25B_annulus ∧
      (∀ s : ℝ, 1 ≤ s → s ≤ 9/8 → ∀ q : attachingRegion,
        Φ (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
          euc2ProdToEuc4 (x+δ • q.1.2.1,(R_top-4*L*(s-1)) • q.1.1.1)) ∧
      (∀ s : ℝ, 11/8 ≤ s → s ≤ 3/2 → ∀ q : attachingRegion,
        Φ (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
          euc2ProdToEuc4 (WithLp.toLp 2 ![x 0-b-4*L*(s-3/2),x 1+δ*q.1.2.1 1],
            (R_base-δ*q.1.2.1 0) • q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        1 < ‖(euc4ToEuc2Prod (Φ z)).2‖ ∧ ‖(euc4ToEuc2Prod (Φ z)).2‖ ≤ R_top ∧
        |(euc4ToEuc2Prod (Φ z)).1 0-x 0| ≤ 2*L ∧
        |(euc4ToEuc2Prod (Φ z)).1 1-x 1| ≤ δ) := by
  let θ : ℝ → ℝ := fun t => (Real.pi / 2) * Real.smoothTransition ((t-0)/L)
  let a : ℝ → ℝ := fun t => 0 + ∫ s in (0:ℝ)..t, Real.cos (θ s)
  let r : ℝ → ℝ := fun t => 0 + ∫ s in (0:ℝ)..t, Real.sin (θ s)
  obtain ⟨M,hM,hθcd,hacd,hrcd,_,hθbd,haD,hrD,hleft,hright,haend,hrend,hTube⟩ :=
    s31c_quarter_turn_2d 0 0 0 hL
  change (∀ t, 0 ≤ θ t ∧ θ t ≤ Real.pi/2) at hθbd
  change (∀ t, HasDerivAt a (Real.cos (θ t)) t) at haD
  change (∀ t, HasDerivAt r (Real.sin (θ t)) t) at hrD
  change (∀ t, t ≤ 0 → θ t = 0 ∧ a t = 0+(t-0) ∧ r t = 0) at hleft
  change (∀ t, 0+L ≤ t → θ t = Real.pi/2 ∧ a t = a (0+L) ∧ r t = r (0+L)+(t-(0+L))) at hright
  change 0 ≤ a (0+L) ∧ a (0+L) ≤ 0+L at haend
  change 0 ≤ r (0+L) ∧ r (0+L) ≤ 0+L at hrend
  simp only [zero_add,sub_zero] at hleft hright haend hrend
  let δ := min (L/4) (1/(4*M))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδL : δ ≤ L/4 := min_le_left _ _
  obtain ⟨hFcd,hFbij,hFinj,hFa⟩ := hTube hδ (show δ ≤ 1/(4*M) from min_le_right _ _)
  let Fq : Euc 2 → Euc 2 := fun p =>
    WithLp.toLp 2 ![a (p 0)-δ*p 1*Real.sin (θ (p 0)),r (p 0)+δ*p 1*Real.cos (θ (p 0))]
  change ContDiff ℝ ∞ Fq at hFcd
  change (∀ p : Euc 2, |p 1| ≤ 3/2 → Function.Bijective (fderiv ℝ Fq p)) at hFbij
  change InjOn Fq {p : Euc 2 | |p 1| ≤ 1} at hFinj
  change (∀ t u : ℝ, 0 < t → |u| ≤ 1 → 0 < a t-δ*u*Real.sin (θ t)) at hFa
  let τ : ℝ → ℝ := fun s => 4*L*(s-9/8)
  have hτcd : ContDiff ℝ ∞ τ := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hτD (s : ℝ) : HasDerivAt τ (4*L) s := by
    simpa only [τ,id_eq,mul_one] using (hasDerivAt_id s |>.sub_const (9/8)).const_mul (4*L)
  have hτpos (s : ℝ) : 0 < deriv τ s := by rw [(hτD s).deriv]; positivity
  have hτmono : StrictMono τ := fun p q hp => mul_lt_mul_of_pos_left (sub_lt_sub_right hp _) (by positivity)
  let R₀ := R_top-L/2
  let Ψ := SmoothEucDiffeo.refl 2
  let G : Euc 3 → Euc 3 := fun p =>
    let f := Fq (WithLp.toLp 2 ![τ (p 0),(-1:ℝ)*p 1])
    WithLp.toLp 2 ![x 0-f 1,x 1+δ*p 2,R₀-f 0]
  obtain ⟨hGcd,hGbij,hGinj⟩ :=
    childBAnn_turnStrip3D_regular Ψ Fq τ (x 0) (x 1) R₀ δ (-1)
      hδ (by norm_num) hFcd hFbij hFinj hτcd hτpos hτmono false
  have hGcd' : ContDiff ℝ ∞ G := hGcd
  have hGbij' (p : Euc 3) (hp : |p 1| < 3/2) : Function.Bijective (fderiv ℝ G p) :=
    hGbij p (by simpa only [neg_one_mul,abs_neg] using hp.le)
  have haMono : Monotone a := monotone_of_deriv_nonneg (fun t => (haD t).differentiableAt) fun t => by
    rw [(haD t).deriv]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hθbd t).1,Real.pi_pos],(hθbd t).2⟩
  have hrMono : Monotone r := monotone_of_deriv_nonneg (fun t => (hrD t).differentiableAt) fun t => by
    rw [(hrD t).deriv]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (hθbd t).1 (by linarith [(hθbd t).2,Real.pi_pos])
  let K3 : Set (Euc 3) := {p | 1 ≤ p 0 ∧ p 0 ≤ 3/2 ∧ (p 1)^2+(p 2)^2 ≤ 1}
  have hw (p : Euc 3) (hp : p ∈ K3) : |p 1| ≤ 1 ∧ |p 2| ≤ 1 := by
    have h : (p 1)^2+(p 2)^2 ≤ 1 := hp.2.2
    constructor
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p 2)]
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p 1)]
  have hbounds (p : Euc 3) (hp : p ∈ K3) :
      1 < (G p) 2 ∧ (G p) 2 ≤ R_top ∧ |(G p) 0-x 0| ≤ 2*L ∧ |(G p) 1-x 1| ≤ δ := by
    have hp0 : 1 ≤ p 0 := hp.1
    have hp1 : p 0 ≤ 3/2 := hp.2.1
    have htlo : -L/2 ≤ τ (p 0) := by
      dsimp [τ]; nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hp0)]
    have hthi : τ (p 0) ≤ 3*L/2 := by
      dsimp [τ]; nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hp1)]
    have hAlo := haMono htlo
    rw [(hleft (-L/2) (by linarith)).2.1] at hAlo
    have hAhi := haMono hthi
    rw [(hright (3*L/2) (by linarith)).2.1] at hAhi
    have hRlo := hrMono htlo
    rw [(hleft (-L/2) (by linarith)).2.2] at hRlo
    have hRhi := hrMono hthi
    rw [(hright (3*L/2) (by linarith)).2.2] at hRhi
    have hsmall (f : ℝ) (hf : |f| ≤ 1) : |δ*(-1*p 1)*f| ≤ δ := by
      rw [abs_mul,abs_mul,abs_of_pos hδ,neg_one_mul,abs_neg]
      have h₁ := mul_le_mul_of_nonneg_left (hw p hp).1 hδ.le
      have h₂ := mul_le_mul_of_nonneg_left hf (mul_nonneg hδ.le (abs_nonneg (p 1)))
      simpa using h₂.trans (by simpa using h₁)
    have hs := abs_le.mp (hsmall (Real.sin (θ (τ (p 0)))) (Real.abs_sin_le_one _))
    have hc := abs_le.mp (hsmall (Real.cos (θ (τ (p 0)))) (Real.abs_cos_le_one _))
    have hnow : (G p) 2 = R₀-(a (τ (p 0))-δ*(-1*p 1)*Real.sin (θ (τ (p 0)))) := rfl
    refine ⟨?_,?_,?_,?_⟩
    · rw [hnow]; dsimp [R₀]; linarith [haend.2,hAhi,hs.1]
    · rw [hnow]
      by_cases h : τ (p 0) ≤ 0
      · rw [(hleft _ h).1,(hleft _ h).2.1,Real.sin_zero,mul_zero,sub_zero]
        dsimp [R₀]; linarith
      · have hh := hFa (τ (p 0)) (-1*p 1) (lt_of_not_ge h) (by simpa using (hw p hp).1)
        dsimp [R₀]; linarith
    · change |x 0-(r (τ (p 0))+δ*(-1*p 1)*Real.cos (θ (τ (p 0))))-x 0| ≤ 2*L
      rw [abs_le]; constructor <;> linarith [hrend.2,hRlo,hRhi,hc.1,hc.2]
    · change |x 1+δ*p 2-x 1| ≤ δ
      rw [add_sub_cancel_left,abs_mul,abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (hw p hp).2
  let U3 : Set (Euc 3) := {p | |p 1| < 3/2 ∧ 0 < (G p) 2}
  have hU3 : IsOpen U3 :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs) continuous_const).inter
      (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hGcd'.continuous))
  have hSub3 : K3 ⊆ U3 := fun p hp => ⟨(hw p hp).1.trans_lt (by norm_num),by linarith [(hbounds p hp).1]⟩
  have hi3 : InjOn G K3 := fun p hp q hq he =>
    hGinj (by simpa using (hw p hp).1) (by simpa using (hw q hq).1) he
  obtain ⟨hU,hSub,hcd,hbij,hinj⟩ :=
    childBAnn_baseLift4D_regular (a := 1) (b := 3/2) zero_lt_one (by norm_num)
      hU3 hSub3 hGcd'.contDiffOn (fun p hp => hGbij' p hp.1) hi3 (fun _ hp => hp.2)
  let T : Euc4 → Euc 3 := fun z => WithLp.toLp 2
    ![‖(euc4ToEuc2Prod z).1‖,(euc4ToEuc2Prod z).2 0,(euc4ToEuc2Prod z).2 1]
  let Φ : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let g := G (T z)
    euc2ProdToEuc4 (WithLp.toLp 2 ![g 0,g 1],(g 2/‖u‖) • u)
  let U : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ T ⁻¹' U3
  let b := r L+L/2
  let R_base := R₀-a L
  have hb1 : L/2 ≤ b := by dsimp [b]; linarith [hrend.1]
  have hb2 : b ≤ 3*L/2 := by dsimp [b]; linarith [hrend.2]
  have hRb1 : 1 < R_base-δ := by dsimp [R_base,R₀]; linarith [haend.2]
  have hRb2 : R_base+δ < R_top := by dsimp [R_base,R₀]; linarith [haend.1]
  have hEval (s : ℝ) (hs : 0 < s) (q : attachingRegion) :
      Φ (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
        let g := G (WithLp.toLp 2 ![s,q.1.2.1 0,q.1.2.1 1])
        euc2ProdToEuc4 (WithLp.toLp 2 ![g 0,g 1],g 2 • q.1.1.1) := by
    have hn : ‖s • q.1.1.1‖ = s := by rw [norm_smul,Real.norm_of_nonneg hs.le,
      mem_sphere_zero_iff_norm.mp q.2,mul_one]
    unfold Φ T
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4,hn,smul_smul,div_mul_cancel₀ _ hs.ne']
  refine ⟨δ,b,R_base,U,Φ,hδ,hδL,hb1,hb2,hRb1,hRb2,hU,hSub,hcd,hbij,hinj,?_,?_,?_⟩
  · intro s hs hs' q
    rw [hEval s (by linarith) q]
    have ht : τ s ≤ 0 := by dsimp [τ]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    obtain ⟨hθ,ha,hr⟩ := hleft _ ht
    dsimp only [G,Fq]
    change euc2ProdToEuc4 (WithLp.toLp 2 ![x 0-(r (τ s)+δ*(-1*q.1.2.1 0)*Real.cos (θ (τ s))),
      x 1+δ*q.1.2.1 1],(R₀-(a (τ s)-δ*(-1*q.1.2.1 0)*Real.sin (θ (τ s)))) • q.1.1.1) = _
    rw [hθ,ha,hr,Real.cos_zero,Real.sin_zero,mul_zero,sub_zero,mul_one,zero_add]
    apply congrArg euc2ProdToEuc4
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp [PiLp.add_apply,PiLp.smul_apply]
    · apply congrArg (fun t : ℝ => t • q.1.1.1)
      dsimp [R₀,τ]; ring
  · intro s hs hs' q
    rw [hEval s (by linarith) q]
    have ht : L ≤ τ s := by
      dsimp [τ]; nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hs)]
    obtain ⟨hθ,ha,hr⟩ := hright _ ht
    dsimp only [G,Fq]
    change euc2ProdToEuc4 (WithLp.toLp 2 ![x 0-(r (τ s)+δ*(-1*q.1.2.1 0)*Real.cos (θ (τ s))),
      x 1+δ*q.1.2.1 1],(R₀-(a (τ s)-δ*(-1*q.1.2.1 0)*Real.sin (θ (τ s)))) • q.1.1.1) = _
    rw [hθ,ha,hr,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,add_zero,mul_one]
    apply congrArg euc2ProdToEuc4
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i
      · change x 0-(r L+(τ s-L)) = x 0-b-4*L*(s-3/2)
        dsimp [b,τ]; ring
      · rfl
    · apply congrArg (fun t : ℝ => t • q.1.1.1)
      dsimp [R_base]; ring
  · intro z hz
    have hTmem : T z ∈ K3 := by
      refine ⟨hz.1,hz.2.1,?_⟩
      have hsq := EuclideanSpace.norm_sq_eq (euc4ToEuc2Prod z).2
      rw [Fin.sum_univ_two] at hsq
      simp only [Real.norm_eq_abs,sq_abs] at hsq
      change ((euc4ToEuc2Prod z).2 0)^2+((euc4ToEuc2Prod z).2 1)^2 ≤ 1
      nlinarith [hz.2.2,norm_nonneg (euc4ToEuc2Prod z).2]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hbounds (T z) hTmem
    have hnorm : ‖(euc4ToEuc2Prod (Φ z)).2‖ = (G (T z)) 2 := by
      have hu : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
      unfold Φ
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul]
      rw [Real.norm_of_nonneg (div_nonneg (by linarith) hu.le),div_mul_cancel₀ _ hu.ne']
    rw [hnorm]
    refine ⟨h₁,h₂,?_,?_⟩
    · exact h₃
    · exact h₄

#print axioms cdx25B2_local_quarter_turn
end Poincare4DModern.Core
