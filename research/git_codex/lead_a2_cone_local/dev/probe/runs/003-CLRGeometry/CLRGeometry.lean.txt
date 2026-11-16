import PCA2CasesRemaining9
import PCJSmall4
import PCJJunctionSmall4

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas
namespace CLR

theorem weight_eq_zero (j : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ)
    (hW : 0 < regDepth lam (-q.1.im) q.2)
    (hX : regDepth lam (-q.1.im) q.2 ≤ 2 * (jSide j * (q.1.re-jTau j))) :
    jWeightR j lam q = 0 := by
  unfold jWeightR
  rw [if_pos hW, Real.smoothTransition.one_of_one_le]
  · ring
  · apply (le_div_iff₀ hW).mpr
    linarith

theorem parent_depth_bound {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PCA2.PieceParameters sign k) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε) :
    regDepth C.lam (-q.1.im) q.2 < 5 * C.ε / 4 := by
  have hg := PCA2.parent_regDepth_gap C q hq
  have hd := (neg_le_abs q.1.im).trans_lt hq.1.1
  linarith

theorem active_cone_thin {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PCA2.PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hd : 0 < regDepth T.coordinates.lam (-q.1.im) q.2)
    (hw : jWeightR j T.coordinates.lam q ≠ 0) :
    jSide j * (q.1.re-jTau j) < 5 * T.coordinates.η / 128 := by
  have hx : 2 * (jSide j * (q.1.re-jTau j)) < regDepth T.coordinates.lam (-q.1.im) q.2 := by
    by_contra h
    exact hw (weight_eq_zero j T.coordinates.lam q hd (le_of_not_gt h))
  have hb := parent_depth_bound T.coordinates q hq
  have he : T.coordinates.ε ≤ T.coordinates.η / 16 := T.small.epsilon_bound
  linarith

theorem local_polar_eq {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PCA2.PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hd : 0 < regDepth T.coordinates.lam (-q.1.im) q.2)
    (hlo : T.coordinates.η ≤ q.1.re) (hhi : q.1.re ≤ 1/2-T.coordinates.η) :
    jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q =
      jLocalR (sign k) j T.coordinates.lam q := by
  have hx : T.coordinates.η ≤ jSide j * (q.1.re-jTau j) := by
    cases j <;> simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,sub_zero] <;> linarith
  have hw : jWeightR j T.coordinates.lam q = 0 := by
    apply weight_eq_zero j T.coordinates.lam q hd
    have hb := parent_depth_bound T.coordinates q hq
    have he : T.coordinates.ε ≤ T.coordinates.η / 16 := T.small.epsilon_bound
    linarith [T.coordinates.η_pos]
  have ha : T.coordinates.η ≤ |q.1.re-jTau j| := by
    cases j <;> simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul] at hx
    · exact hx.trans (le_abs_self _)
    · exact hx.trans (neg_le_abs _)
  rw [jPolarR2, hw, zero_smul, add_zero]
  exact jLocalR2_far (sign k) j T.coordinates.lam T.coordinates.η_pos q ha

end CLR
end Poincare4D.ParentCollarLead
