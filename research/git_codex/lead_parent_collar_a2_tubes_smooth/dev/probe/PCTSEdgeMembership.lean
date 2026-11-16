import PCTSEdgePreflight

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient normalRadius portRadius)

/-- The compact geometry control also covers a phase displacement strictly below 2eta;
the original chosen scale is at most HALF the positive control radius. -/
theorem edge_control_rows {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : Ambient)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hx : |q.1.re-jTau j| < 2*T.coordinates.η) :
    |(jLocalR (sign k) j T.coordinates.lam q).1.re-portRadius| < 1/32 ∧
      |(jOut (sign k) j q).1.re-portRadius| < 1/32 := by
  have hD : 0 ≤ -q.1.im := neg_nonneg.mpr hq.2
  have hDε := (neg_le_abs q.1.im).trans_lt hq.1.1
  have hLam := profile_nonneg T.coordinates.profile ‖q.2‖
  have hLamBound := T.coordinates.profile.2.2.2.2 ‖q.2‖
  have hfits := prepared_edge_fits T
  have hκ : T.coordinates.κ < T.coordinates.η/16 := by
    have hh := (div_lt_iff₀ T.small.data.η_pos).mp T.small.kappa_bound
    change T.small.data.κ < T.small.data.η/16
    nlinarith
  have hp : ‖((-q.1.im,T.coordinates.lam ‖q.2‖,q.1.re-jTau j) : RadialParam)‖ < controlRadius (sign k) := by
    have hp' : ‖((-q.1.im,T.coordinates.lam ‖q.2‖,q.1.re-jTau j) : RadialParam)‖ < 2*T.coordinates.η := by
      simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff]
      refine ⟨?_,?_,hx⟩
      · rw [abs_of_nonneg hD]
        linarith [T.coordinates.ε_pos,T.coordinates.η_pos]
      · rw [abs_of_nonneg hLam]
        linarith [T.coordinates.η_pos]
    exact hp'.trans_le (by have hs := T.small.eta_bound; change 2*T.small.data.η ≤ controlRadius (sign k); linarith)
  have hζ := hq.1.2.1.le.trans T.coordinates.small
  have hh := controlRadius_spec (sign k) j _ q.2 hp hζ
  rw [localBaseParam_actual,outsideBaseParam_actual (sign k) j T.coordinates.lam q] at hh
  exact hh

theorem edge_original_rows {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : Ambient)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hx : |q.1.re-jTau j| < 2*T.coordinates.η) :
    |(jLocalR (sign k) j T.coordinates.lam q).1.re-portRadius| < 1/32 :=
  (edge_control_rows T j q hq hx).1

/-- Genuine canonical disk membership for the single redesigned formula on the
entire enlarged edge neighborhood (including its outside-of-box half). -/
theorem edge_disk_data {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : Ambient)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hn : q.1.im < 0) (hx : |q.1.re-jTau j| < 2*T.coordinates.η) :
    let y := jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η q
    0 < y.1.re ∧ 0 < y.1.im ∧
      jDisk (sign k) (FiniteKinkPorts.center (k,j)) y ∈ diskSource (k,j) := by
  let c := jLocalR (sign k) j T.coordinates.lam q
  let y := jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η q
  let D := -q.1.im
  have hD : 0 ≤ D := neg_nonneg.mpr hq.2
  have hb := edge_original_rows T j q hq hx
  change |c.1.re-portRadius| < 1/32 at hb
  obtain ⟨hbl,hbu⟩ := abs_lt.mp hb
  have hbase : normalRadius < c.1.re := by norm_num [normalRadius,portRadius] at *; linarith
  obtain ⟨hnlo,hnhi⟩ := local_normal_bounds (sign k) j T.coordinates.lam q hD hbase
  have hnpos : 0 < c.1.im := by
    have hh := prepared_depth_pos T q hq
    change normalRadius- -q.1.im ≤ c.1.im at hnlo
    linarith
  have hnlt : c.1.im < normalRadius :=
    hnhi.trans_lt (sub_lt_self normalRadius (half_pos (neg_pos.mpr hn)))
  have hdiff : 0 ≤ regDepth T.coordinates.lam D q.2-D := by
    have hh : D ≤ regDepth T.coordinates.lam D q.2 := by
      calc D = Real.sqrt (D^2) := (Real.sqrt_sq hD).symm
           _ ≤ Real.sqrt (D^2+T.coordinates.lam ‖q.2‖^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (T.coordinates.lam ‖q.2‖)])
    linarith
  have hdiffκ : regDepth T.coordinates.lam D q.2-D ≤ T.coordinates.κ := by
    linarith [regDepth_le_add T.coordinates.profile hD q.2]
  have hcut0 : 0 ≤ jCut T.coordinates.η (q.1.re-jTau j) := Real.smoothTransition.nonneg _
  have hcut1 : jCut T.coordinates.η (q.1.re-jTau j) ≤ 1 := Real.smoothTransition.le_one _
  have hcorr0 := mul_nonneg hcut0 hdiff
  have hcorrκ : jCut T.coordinates.η (q.1.re-jTau j)*(regDepth T.coordinates.lam D q.2-D) ≤ T.coordinates.κ :=
    (mul_le_mul_of_nonneg_right hcut1 hdiff).trans (by simpa using hdiffκ)
  have hκsmall : T.coordinates.κ < 1/32 := by
    have hh := (div_lt_iff₀ T.small.data.η_pos).mp T.small.kappa_bound
    have hs := T.small.eta_cap
    norm_num [etaCap] at hs
    change T.small.data.κ < 1/32
    nlinarith
  have hylo : 0 < y.1.re := by
    change 0 < c.1.re-jCut T.coordinates.η (q.1.re-jTau j)*(regDepth T.coordinates.lam D q.2-D)
    norm_num [portRadius] at hbl
    linarith
  have hyhi : y.1.re < 1/2 := by
    change c.1.re-jCut T.coordinates.η (q.1.re-jTau j)*(regDepth T.coordinates.lam D q.2-D) < 1/2
    norm_num [portRadius] at hbu
    linarith
  change 0 < (jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η q).1.re at hylo
  change (jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η q).1.re < 1/2 at hyhi
  refine ⟨hylo,hnpos,?_,?_⟩
  · simpa only [jDisk,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,norm_expI,
      mul_one,abs_of_pos hylo] using hyhi
  · have hypos : 0 < (jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η q).1.im := hnpos
    have hylt : (jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η q).1.im < normalRadius := hnlt
    simpa only [jDisk,norm_smul,Real.norm_eq_abs,norm_expI,mul_one,abs_of_pos hypos] using hylt

theorem edge_disk_mem {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : Ambient)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hn : q.1.im < 0) (hx : |q.1.re-jTau j| < 2*T.coordinates.η) :
    jDisk (sign k) (FiniteKinkPorts.center (k,j))
      (jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η q) ∈ diskSource (k,j) :=
  (edge_disk_data T j q hq hn hx).2.2

end PCTS
end Poincare4D.ParentCollarLead
