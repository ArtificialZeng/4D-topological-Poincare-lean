import PCTSSmoothOutAngles

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open BoundaryPeriodicLocal (epsilon phaseConstant)
open GlobalSelfPlumbing (normalRadius portRadius Ambient)

theorem theta_bound_of_alpha (negative : Bool) (y : Ambient)
    (ha : |y.2.re-Real.pi/2| < 1/4) (hv : |y.2.im| ≤ 1/16) :
    |jTheta negative y-Real.pi/2| < Real.pi/2 := by
  rw [abs_lt] at ha ⊢
  rw [abs_le] at hv
  cases negative <;> simp only [jTheta,epsilon,phaseConstant,Bool.false_eq_true,↓reduceIte]
  all_goals constructor <;> linarith [Real.two_le_pi]

/-- Full angular and radial admissibility for every negative used-cone point of the
produced preparation. The former jPolarOK assumption is now a conclusion. -/
theorem prepared_cone_OK {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : Ambient)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hn : q.1.im < 0) (hlo : 0 ≤ jSide j * (q.1.re-jTau j))
    (hhi : jSide j * (q.1.re-jTau j) < T.coordinates.η) :
    jPolarOK (sign k) (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q) := by
  have hcap : T.coordinates.η ≤ 1/128 := T.small.eta_cap
  have hD : 0 ≤ -q.1.im := neg_nonneg.mpr hq.2
  have hreg : regDepth T.coordinates.lam (-q.1.im) q.2 ≤ 1/128 := by
    have hd := (neg_le_abs q.1.im).trans_lt hq.1.1
    exact (regDepth_le_add T.coordinates.profile hD q.2).trans (by linarith [T.coordinates.fits])
  have hu : |q.2.re| ≤ 1/16 :=
    (Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans T.coordinates.small)
  have hv : |q.2.im| ≤ 1/16 :=
    (Complex.abs_im_le_norm _).trans (hq.1.2.1.le.trans T.coordinates.small)
  have hhi' : jSide j * (q.1.re-jTau j) ≤ 1/128 := hhi.le.trans hcap
  have ha := local_alpha_bound (sign k) j T.coordinates.lam q hreg hu hv hlo hhi'
  have ha' : |(jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η q).2.re-Real.pi/2| < Real.pi/2 :=
    ha.trans_le (by linarith [Real.two_le_pi])
  have ht : |jTheta (sign k) (jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η q)-Real.pi/2| < Real.pi/2 :=
    theta_bound_of_alpha (sign k) _ ha (by cases j <;> simpa [jLocalR2,jLocalR] using hv)
  obtain ⟨hoa,hot⟩ := outside_angle_bounds (sign k) j q hu hv hlo hhi'
  obtain ⟨hr,hr',_⟩ := cone_polar_bounds T.small T.small.eta_bound j q hq hlo hhi
  have hb := (cone_original_rows T.small T.small.eta_bound j q hq hlo hhi).1
  have hbase : normalRadius < (jLocalR (sign k) j T.coordinates.lam q).1.re := by
    change normalRadius < (jLocalR (sign k) j T.small.data.lam q).1.re
    rw [abs_lt] at hb
    norm_num [normalRadius,portRadius] at *
    linarith
  have hnorm := (cone_normal_bounds (sign k) j T.coordinates.lam T.coordinates.η q hD hbase).1
  have hpos : 0 < (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q).1.im := by
    have hdepth := prepared_depth_pos T q hq
    linarith
  obtain ⟨hw0,hw1⟩ := jWeightR_bounds j T.coordinates.lam q
  refine ⟨hr,hr',hpos,?_,?_⟩
  · have he : (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q).2.re =
        (1-jWeightR j T.coordinates.lam q)*(jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η q).2.re +
          jWeightR j T.coordinates.lam q*(jOut (sign k) j q).2.re := by
      simp [jPolarR2]
      ring
    rw [he]
    exact abs_comb_lt ha' hoa hw0 hw1
  · unfold jPolarR2
    rw [jTheta_comb]
    exact abs_comb_lt ht hot hw0 hw1

def coneNeg (j : Bool) (δ ε η τ₀ : ℝ) : Set Ambient :=
  negWindow δ ε τ₀ ∩ {q | 0 ≤ jSide j*(q.1.re-jTau j) ∧ jSide j*(q.1.re-jTau j) < η}

/-- Complete cone-piece discharge: no extra angular or coordinate assumptions.
This remains a restricted phase-piece conclusion, not the whole SmoothNegProduced. -/
theorem cone_phase_canonical_compat (hJ : junctionSmallTarget) {n : ℕ} (sign : Fin n → Bool)
    (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (τ₀ : ℝ) (j : Bool)
    (i : Option (FiniteKinkPorts.Label n)) :
    let T := chosenTube hJ sign k ε₀ hε₀
    let S := coneNeg j (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀
    compatOn (fun q : S => producedMap hJ sign k N ε₀ hε₀ q)
      (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) ∧
    compatOn (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign))
      (fun q : S => producedMap hJ sign k N ε₀ hε₀ q) := by
  let T := chosenTube hJ sign k ε₀ hε₀
  apply cone_canonical_compat T N j _ ?_ i
  intro q hq
  exact ⟨hq.1.1.1,hq.1.2,hq.2.1,hq.2.2,
    prepared_cone_OK T j q hq.1.1.1 hq.1.2 hq.2.1 hq.2.2⟩

end PCTS
end Poincare4D.ParentCollarLead
