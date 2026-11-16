import SBA5R4LocalStrict
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem endpoint_weight_zero_nearby (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hz : q.1.im = 0)
    (hx : jSide j*(q.1.re-jTau j) = P.η₀) :
    ∀ᶠ r : Ambient in 𝓝 q, jWeightR j P.lam r = 0 := by
  let d := fun r : Ambient => regDepth P.lam (-r.1.im) r.2
  let s := fun r : Ambient => jSide j*(r.1.re-jTau j)
  have hd : Continuous d := by
    have hl := P.lam_profile.1.continuous
    unfold d regDepth
    fun_prop
  have hs : Continuous s := by unfold s; fun_prop
  have hdq : 0 < d q := parent_regular P hq
  have hlam : 0 < P.lam ‖q.2‖ := P.lam_profile.2.2.1 _ (hq.2.resolve_left (by simp [hz]))
  have hval : d q = P.lam ‖q.2‖ := by simp [d,regDepth,hz,Real.sqrt_sq hlam.le]
  have hcmp : d q < 2*s q := by
    change d q < 2*(jSide j*(q.1.re-jTau j))
    rw [hx,hval]
    linarith [P.lam_profile.2.2.2.2 ‖q.2‖,P.cone_fits,P.ε_pos,P.η₀_pos]
  have hnear : ∀ᶠ r : Ambient in 𝓝 q, 0 < d r ∧ d r < 2*s r :=
    ((isOpen_lt continuous_const hd).inter (isOpen_lt hd (continuous_const.mul hs))).mem_nhds ⟨hdq,hcmp⟩
  filter_upwards [hnear] with r hr
  have harg : 1 ≤ 2*jSide j*(r.1.re-jTau j)/d r := by
    rw [le_div_iff₀ hr.1]
    change 1*d r ≤ 2*jSide j*(r.1.re-jTau j)
    dsimp [s] at hr
    linarith
  simp only [jWeightR,show 0 < regDepth P.lam (-r.1.im) r.2 from hr.1,↓reduceIte]
  rw [Real.smoothTransition.one_of_one_le harg]
  norm_num

theorem endpoint_polar_single_formula (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hz : q.1.im = 0)
    (hx : jSide j*(q.1.re-jTau j) = P.η₀) :
    jPolarR2 (sign k) j P.lam P.η₀ =ᶠ[𝓝 q] jLocalR2 (sign k) j P.lam P.η₀ := by
  filter_upwards [endpoint_weight_zero_nearby P j q hq hz hx] with r hr
  simp [jPolarR2,hr]
end Poincare4D.SBA5.R4
