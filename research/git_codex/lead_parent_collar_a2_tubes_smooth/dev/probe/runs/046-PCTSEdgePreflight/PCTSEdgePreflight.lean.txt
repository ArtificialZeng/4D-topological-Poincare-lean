import PCTSEndpoint
noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient)

theorem edge_outside_polar (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : Ambient)
    (hx : jSide j*(q.1.re-jTau j) ≤ 0) : jPolarR2 negative j lam η q = jOut negative j q :=
  jPolarR2_outside negative j lam η q hx

theorem edge_local_polar (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : Ambient)
    (hd : 0 < regDepth lam (-q.1.im) q.2)
    (hx : regDepth lam (-q.1.im) q.2/2 ≤ jSide j*(q.1.re-jTau j)) :
    jPolarR2 negative j lam η q = jLocalR2 negative j lam η q := by
  have hh : 1 ≤ 2*jSide j*(q.1.re-jTau j)/regDepth lam (-q.1.im) q.2 := by
    rw [le_div_iff₀ hd]; nlinarith
  simp only [jPolarR2,jWeightR,ite_eq_left hd,Real.smoothTransition.one_of_one_le hh,sub_self,zero_smul,add_zero]

theorem prepared_edge_fits {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) : T.coordinates.ε+T.coordinates.κ < T.coordinates.η/8 := by
  have hη := T.small.data.η_pos
  have hκ := (div_lt_iff₀ hη).mp T.small.kappa_bound
  have hε := T.small.epsilon_bound
  change T.small.data.ε+T.small.data.κ < T.small.data.η/8
  nlinarith

end PCTS
end Poincare4D.ParentCollarLead
