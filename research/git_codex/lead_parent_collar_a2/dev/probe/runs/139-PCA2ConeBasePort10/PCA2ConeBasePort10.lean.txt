import PCA2LocalBasePort10
import PCA2GammaPort10

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (portRadius)

theorem localR2_base_port {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ) (hq : ParentCond T q) (hs : ConeCond T j q) :
    (jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η q).1.re ≤ portRadius ∧
    (0 < jSide j*(q.1.re-jTau j) → (jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η q).1.re < portRadius) := by
  let X := jSide j*(q.1.re-jTau j)
  let g := regDepth T.coordinates.lam (-q.1.im) q.2-(-q.1.im)
  have hb := localR_base_upper T j q hq hs
  have hg := parent_regDepth_gap T.coordinates q hq
  have hX0 : 0 ≤ X := hs.1
  have hx : |q.1.re-jTau j| = X := by
    cases j with
    | false => simpa only [X,jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,sub_zero] using (abs_of_nonneg hs.1)
    | true =>
      have hh : q.1.re-1/2 ≤ 0 := by have hh := hs.1; simp only [jSide,jTau,ite_true,neg_one_mul] at hh; linarith
      simpa only [X,jSide,jTau,ite_true,neg_one_mul] using (abs_of_nonpos hh)
  change (jLocalR (sign k) j T.coordinates.lam q).1.re-jCut T.coordinates.η (q.1.re-jTau j)*g ≤ portRadius ∧
    (0 < X → (jLocalR (sign k) j T.coordinates.lam q).1.re-jCut T.coordinates.η (q.1.re-jTau j)*g < portRadius)
  change (jLocalR (sign k) j T.coordinates.lam q).1.re ≤ portRadius-X/2+g/2 at hb
  change 0 ≤ g ∧ g ≤ T.coordinates.ε/4 at hg
  by_cases hi : X ≤ T.coordinates.η/2
  · have hc := jCut_inner T.coordinates.η_pos (show |q.1.re-jTau j| ≤ T.coordinates.η/2 by rw [hx]; exact hi)
    rw [hc]
    simp only [one_mul]
    have arith (b p x v : ℝ) (hb : b ≤ p-x/2+v/2) (hv : 0 ≤ v) :
        (0 ≤ x → b-v ≤ p) ∧ (0 < x → b-v < p) := by
      constructor <;> intro hx <;> linarith
    exact ⟨(arith _ _ _ _ hb hg.1).1 hX0,(arith _ _ _ _ hb hg.1).2⟩
  · have hc : 0 ≤ jCut T.coordinates.η (q.1.re-jTau j) := Real.smoothTransition.nonneg _
    have hm := mul_nonneg hc hg.1
    have he : T.coordinates.ε ≤ T.coordinates.η/16 := T.small.epsilon_bound
    have hxgt : T.coordinates.η/2 < X := lt_of_not_ge hi
    have h : (jLocalR (sign k) j T.coordinates.lam q).1.re-jCut T.coordinates.η (q.1.re-jTau j)*g < portRadius := by
      have arith (b p x v h e eta : ℝ) (hb : b ≤ p-x/2+v/2) (hv : v ≤ e/4)
          (he : e ≤ eta/16) (hh : 0 ≤ h) (hx : eta/2 < x) (heta : 0 < eta) : b-h < p := by linarith
      exact arith _ _ _ _ _ _ _ hb hg.2 he hm hxgt T.coordinates.η_pos
    exact ⟨h.le,fun _ => h⟩

theorem jOut_local_base_port {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ) (hq : ParentCond T q) (hs : ConeCond T j q) :
    (jOut (sign k) j q).1.re ≤ portRadius ∧
      (0 < jSide j*(q.1.re-jTau j) → (jOut (sign k) j q).1.re < portRadius) := by
  let X := jSide j*(q.1.re-jTau j)
  have hX : 0 ≤ X := hs.1
  have hX' : X < T.coordinates.η := hs.2
  have hη : T.coordinates.η ≤ 1/128 := T.small.eta_cap
  have hu : |q.2.re| ≤ 1/16 := (Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans T.coordinates.small)
  have hg := gamma_local_port (show 0 ≤ 2*X by linarith) (show 2*X ≤ 1/64 by linarith) hu
  have he : (jOut (sign k) j q).1.re = ‖BoundaryPeriodicOutside.gamma (-(2*X)) q.2.re-1‖ := by
    cases j with
    | false => simp [jOut,jOutT,jShift,X,jSide,jTau]
    | true =>
      have ht : 2-2*q.1.re = 1-(-(2*X)) := by dsimp [X,jSide,jTau]; ring
      simp only [jOut,jOutT,ite_true,jShift]
      rw [ht,BoundaryPeriodicOutside.gamma_reflect]
      have hh : -star (BoundaryPeriodicOutside.gamma (-(2*X)) q.2.re)-(-1) =
          -star (BoundaryPeriodicOutside.gamma (-(2*X)) q.2.re-1) := by simp; ring
      rw [hh,norm_neg,norm_star]
  rw [he]
  exact ⟨hg.1,fun hp => hg.2 (by change 0 < X at hp; linarith)⟩

theorem cone_base_port {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ) (hq : ParentCond T q) (hs : ConeCond T j q) :
    (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q).1.re ≤ portRadius ∧
    (0 < jSide j*(q.1.re-jTau j) → (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q).1.re < portRadius) := by
  obtain ⟨hl,hl'⟩ := localR2_base_port T j q hq hs
  obtain ⟨ho,ho'⟩ := jOut_local_base_port T j q hq hs
  obtain ⟨hw0,hw1⟩ := jWeightR_bounds j T.coordinates.lam q
  have hmL := mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hl)
  have hmO := mul_nonneg hw0 (sub_nonneg.mpr ho)
  have he : (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q).1.re =
      (1-jWeightR j T.coordinates.lam q)*(jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η q).1.re+
        jWeightR j T.coordinates.lam q*(jOut (sign k) j q).1.re := by simp [jPolarR2]; ring
  rw [he]
  constructor
  · nlinarith only [hmL,hmO]
  · intro hx
    by_cases hw : jWeightR j T.coordinates.lam q = 1
    · rw [hw]; simpa using ho' hx
    · have hwlt := lt_of_le_of_ne hw1 hw
      have hp := mul_pos (sub_pos.mpr hwlt) (sub_pos.mpr (hl' hx))
      nlinarith only [hp,hmO]

end Poincare4D.ParentCollarLead.PCA2
