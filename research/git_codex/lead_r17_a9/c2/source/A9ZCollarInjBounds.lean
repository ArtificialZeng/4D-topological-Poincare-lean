import A9ZCollarRegular

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.style.haveILetI false
open Set Metric Topology Filter
open scoped ContDiff

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open ThreeStageSmoothAtlas (expI jSide jTau jOutT jLocal jOut jPolar jPolarC jDisk
  cdisk_interior_iff jPolarC_OK jPolarC_rho_lt jPolarC_rho_zero blockInterior
  outsideInclusion_interior_iff localInclusion_interior_iff)
open A9X

namespace CollarPortParams
variable {Q : LevelTree} {S : SmoothStage Q 2} {a : PortIndex Q 1} (P : CollarPortParams S a)

/-! ### Auxiliary geometric bounds separating `O`, `L`, `C_false`, and `C_true` -/

theorem gammaX_strictAntiOn :
    StrictAntiOn (fun t : ℝ => (BoundaryPeriodicOutside.gamma t 0).re) (Icc 0 1) := by
  have hfn : (fun t : ℝ => (BoundaryPeriodicOutside.gamma t 0).re) = fun t => 1 - 6 * t ^ 2 + 4 * t ^ 3 := by
    funext t; rw [BoundaryPeriodicOutside.gamma_core_re]; unfold BoundaryPeriodicOutside.smoothstep; ring
  rw [hfn]
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (by fun_prop) fun t ht => ?_
  rw [interior_Icc] at ht
  have hd : HasDerivAt (fun x : ℝ => 1 - 6 * x ^ 2 + 4 * x ^ 3) (-12 * t * (1 - t)) t :=
    ((((hasDerivAt_pow 2 t).const_mul 6).const_sub 1).add ((hasDerivAt_pow 3 t).const_mul 4)).congr_deriv (by ring)
  rw [hd.deriv]; nlinarith [ht.1, ht.2]

theorem jOut_re_bounds (j : Bool) {d τ : ℝ} (h0 : 0 ≤ jSide j * (τ - jTau j))
    (h1 : jSide j * (τ - jTau j) < P.η_cone) :
    portRadius - 2 * (jSide j * (τ - jTau j)) ≤ (jOut P.b j (⟨τ, -d⟩, 0)).1.re ∧
    (jOut P.b j (⟨τ, -d⟩, 0)).1.re < portRadius + P.η_cone / 4 := by
  set δ := jSide j * (τ - jTau j)
  have hδle : δ ≤ 1 / 256 := h1.le.trans P.η_cone_le
  have hT : jOutT j (⟨τ, -d⟩, 0) = if j then 1 + 2 * δ else -(2 * δ) := by
    cases j <;> simp [jOutT, δ, jSide, jTau] <;> ring
  set w : ℂ := BoundaryPeriodicOutside.gamma (jOutT j (⟨τ, -d⟩, 0)) 0 - (if j then (-1 : ℂ) else 1)
  have hRe : (jOut P.b j (⟨τ, -d⟩, 0)).1.re = ‖w‖ := by cases j <;> rfl
  have hw_re : |w.re| ≤ 25 * δ ^ 2 := by
    have hval : w.re = (if j then 24 * δ ^ 2 + 32 * δ ^ 3 else -(24 * δ ^ 2 + 32 * δ ^ 3)) := by
      dsimp [w]; rw [hT, BoundaryPeriodicOutside.gamma_core_re]
      unfold BoundaryPeriodicOutside.smoothstep; cases j <;> simp <;> ring
    rw [hval]; cases j <;> simp only [ite_true, Bool.false_eq_true, ite_false, abs_neg]
    · rw [abs_of_nonneg (by positivity)]; nlinarith
    · rw [abs_of_nonneg (by positivity)]; nlinarith
  have hw_im : w.im = portRadius * (1 - 6 * δ - 12 * δ ^ 2) := by
    dsimp [w]; rw [hT, BoundaryPeriodicOutside.gamma_core_im]; cases j <;> simp <;> ring
  have hw_im_lo : portRadius - 2 * δ ≤ w.im := by rw [hw_im]; norm_num [portRadius]; nlinarith
  have hw_im_hi : w.im ≤ portRadius := by rw [hw_im]; norm_num [portRadius]; nlinarith
  have hw_im_pos : 0 ≤ w.im := by norm_num [portRadius] at hw_im_lo; linarith
  rw [hRe]; refine ⟨hw_im_lo.trans (by rw [← abs_of_nonneg hw_im_pos]; exact Complex.abs_im_le_norm w), ?_⟩
  have hnorm_le : ‖w‖ ≤ |w.re| + |w.im| := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs w.re, sq_abs w.im, abs_nonneg w.re, abs_nonneg w.im]⟩
  rw [abs_of_nonneg hw_im_pos] at hnorm_le
  have hq : 25 * δ ^ 2 < P.η_cone / 4 := by nlinarith [h0, h1, hδle, P.η_cone_pos]
  exact lt_of_le_of_lt (hnorm_le.trans (add_le_add hw_re hw_im_hi)) (by rw [add_comm portRadius]; exact add_lt_add_left hq portRadius)

theorem jPolar_re_upper (j : Bool) {u τ : ℝ} (_hu0 : 0 < u) (hu1 : u < 1)
    (h0 : 0 ≤ jSide j * (τ - jTau j)) (h1 : jSide j * (τ - jTau j) < P.η_cone) :
    (jPolar P.b j (⟨τ, -collarDepthProf P.r P.D₀ u⟩, 0)).1.re < portRadius + P.η_cone / 4 := by
  obtain ⟨hd0, hd1⟩ := collarDepthProf_bounds P.r_pos P.D₀_pos P.D₀_le_r hu1.le
  have hτ_mem : τ ∈ Icc (0 : ℝ) (1 / 2) := by
    cases j <;> simp [jSide, jTau] at h0 h1 <;> constructor <;> linarith [P.η_cone_le]
  obtain ⟨_, _, hu1b, hu2b, _⟩ := collarRadii_local_bounds P.b hd0 (hd1.trans P.D₀_le_64) hτ_mem.1 hτ_mem.2
  have hloc_le : (jLocal P.b j (⟨τ, -collarDepthProf P.r P.D₀ u⟩, 0)).1.re ≤ portRadius := by
    rw [ThreeStageSmoothAtlas.jLocal_eq]
    have hjb : (ThreeStageSmoothAtlas.jBase P.b (⟨τ, -collarDepthProf P.r P.D₀ u⟩, 0)).1 =
        localSigma P.b (collarDepthProf P.r P.D₀ u) τ := by
      unfold ThreeStageSmoothAtlas.jBase localSigma ThreeStageSmoothAtlas.jS
      simp [ThreeStageSmoothAtlas.lineMap_real, localS]
    cases j <;> simp only [ite_true, Bool.false_eq_true, ite_false, neg_neg, hjb]
    · exact hu1b.trans (sub_le_self _ (by positivity))
    · exact hu2b.trans (sub_le_self _ (by positivity))
  have hout_lt := (P.jOut_re_bounds j (d := collarDepthProf P.r P.D₀ u) h0 h1).2
  set w := ThreeStageSmoothAtlas.jWeight j (⟨τ, -collarDepthProf P.r P.D₀ u⟩, 0)
  have hw0 : 0 ≤ w := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hw1 : w ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have hre : (jPolar P.b j (⟨τ, -collarDepthProf P.r P.D₀ u⟩, 0)).1.re =
      (1 - w) * (jLocal P.b j (⟨τ, -collarDepthProf P.r P.D₀ u⟩, 0)).1.re +
      w * (jOut P.b j (⟨τ, -collarDepthProf P.r P.D₀ u⟩, 0)).1.re := by unfold jPolar; simp [w]; ring
  rw [hre]
  have hη4 : 0 < P.η_cone / 4 := by linarith [P.η_cone_pos]
  rcases eq_or_lt_of_le hw0 with h0' | h0'
  · rw [← h0', sub_zero, one_mul, zero_mul, add_zero]; exact lt_of_le_of_lt hloc_le (lt_add_of_pos_right _ hη4)
  · have hsum := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hloc_le (sub_nonneg.mpr hw1)) (mul_lt_mul_of_pos_left hout_lt h0')
    have hbound : (1 - w) * portRadius + w * (portRadius + P.η_cone / 4) ≤ portRadius + P.η_cone / 4 := by
      rw [show (1 - w) * portRadius + w * (portRadius + P.η_cone / 4) = portRadius + w * (P.η_cone / 4) by ring]
      exact add_le_add_right (mul_le_of_le_one_left hη4.le hw1) _
    exact lt_of_lt_of_le hsum hbound

theorem jPolar_re_lower_tiny (j : Bool) {u τ : ℝ} (_hu0 : 0 < u) (hu1 : u < 1)
    (h0 : 0 ≤ jSide j * (τ - jTau j)) (h1 : jSide j * (τ - jTau j) ≤ P.D₀) :
    portRadius - 12 * P.D₀ ≤ (jPolar P.b j (⟨τ, -collarDepthProf P.r P.D₀ u⟩, 0)).1.re := by
  obtain ⟨hd0, hd1⟩ := collarDepthProf_bounds P.r_pos P.D₀_pos P.D₀_le_r hu1.le
  set d := collarDepthProf P.r P.D₀ u
  have h1' : jSide j * (τ - jTau j) < P.η_cone := lt_of_le_of_lt h1 (by linarith [P.D₀_le_cone, P.D₀_pos])
  have hout_lo : portRadius - 2 * P.D₀ ≤ (jOut P.b j (⟨τ, -d⟩, 0)).1.re :=
    le_trans (by linarith) (P.jOut_re_bounds j (d := d) h0 h1').1
  have hloc_lo : portRadius - 12 * P.D₀ ≤ (jLocal P.b j (⟨τ, -d⟩, 0)).1.re := by
    rw [ThreeStageSmoothAtlas.jLocal_eq]
    have hjb : (ThreeStageSmoothAtlas.jBase P.b (⟨τ, -d⟩, 0)).1 = localSigma P.b d τ := by
      unfold ThreeStageSmoothAtlas.jBase localSigma ThreeStageSmoothAtlas.jS
      simp [ThreeStageSmoothAtlas.lineMap_real, localS]
    have hQ : |localSigma P.b d τ| ≤ Real.sqrt (localSigma P.b d τ ^ 2 + d ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg d])
    have hπ := Real.pi_le_four; have hπ0 := Real.pi_pos
    have hσ_bnd : (j = false → 1 / 8 - 10 * P.D₀ ≤ localSigma P.b d τ) ∧
        (j = true → localSigma P.b d τ ≤ -(1 / 8 - 10 * P.D₀)) := by
      constructor <;> intro hj <;> subst hj
      · simp only [jSide, jTau, Bool.false_eq_true, ite_false, one_mul, sub_zero] at h0 h1
        cases P.b
        · rw [localSigma_false]; linarith [P.D₀_pos]
        · rw [localSigma_true, localS_true]
          have hs1 : Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * τ - Real.pi / 2 ≤ 0 := by nlinarith [P.D₀_le_small]
          have hs2 : Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * τ - 3 * Real.pi / 2 ≤ 0 := by linarith [Real.two_le_pi]
          have hq1 : -(Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * τ - Real.pi / 2) ≤
              Real.sqrt ((Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * τ - Real.pi / 2) ^ 2 + d ^ 2) := by
            rw [← abs_of_nonpos hs1, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg d])
          have hq2 : Real.sqrt ((Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * τ - 3 * Real.pi / 2) ^ 2 + d ^ 2) ≤
              -(Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * τ - 3 * Real.pi / 2) + d := by
            rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg d]
          nlinarith
      · simp only [jSide, jTau, ite_true] at h0 h1
        cases P.b
        · rw [localSigma_false]; linarith [P.D₀_pos]
        · rw [localSigma_true, localS_true]
          have hs1 : 0 ≤ Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * τ - Real.pi / 2 := by nlinarith [Real.two_le_pi, P.D₀_le_small]
          have hs2 : 0 ≤ Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * τ - 3 * Real.pi / 2 := by nlinarith [P.D₀_le_small, hπ]
          have hq1 : Real.sqrt ((Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * τ - Real.pi / 2) ^ 2 + d ^ 2) ≤
              (Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * τ - Real.pi / 2) + d := by
            rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg d]
          have hq2 : (Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * τ - 3 * Real.pi / 2) ≤
              Real.sqrt ((Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * τ - 3 * Real.pi / 2) ^ 2 + d ^ 2) :=
            Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg d))
          nlinarith
    cases j <;> simp only [ite_true, Bool.false_eq_true, ite_false, neg_neg, hjb]
    · unfold ThreeStageSmoothAtlas.collarRadius1
      have hge := hσ_bnd.1 rfl
      have : localSigma P.b d τ ≤ Real.sqrt (localSigma P.b d τ ^ 2 + d ^ 2) := (le_abs_self _).trans hQ
      norm_num [normalRadius, portRadius] at *; linarith
    · unfold ThreeStageSmoothAtlas.collarRadius2
      have hle := hσ_bnd.2 rfl
      have : -localSigma P.b d τ ≤ Real.sqrt (localSigma P.b d τ ^ 2 + d ^ 2) := (neg_le_abs _).trans hQ
      norm_num [normalRadius, portRadius] at *; linarith
  set w := ThreeStageSmoothAtlas.jWeight j (⟨τ, -d⟩, 0)
  have hw0 : 0 ≤ w := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hw1 : w ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have hre : (jPolar P.b j (⟨τ, -d⟩, 0)).1.re = (1 - w) * (jLocal P.b j (⟨τ, -d⟩, 0)).1.re + w * (jOut P.b j (⟨τ, -d⟩, 0)).1.re := by
    unfold jPolar; simp [w]; ring
  rw [hre]; nlinarith [P.D₀_pos]

theorem localArcR_upper_away (j : Bool) {u τ : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hτ1 : P.η_cone ≤ τ) (hτ2 : τ ≤ 1 / 2 - P.η_cone) :
    (if j then localArcR2 P.b P.r P.D₀ u τ else localArcR1 P.b P.r P.D₀ u τ) ≤ portRadius - P.η_cone / 2 := by
  obtain ⟨hd0, hd1⟩ := collarDepthProf_bounds P.r_pos P.D₀_pos P.D₀_le_r hu1.le
  set d := collarDepthProf P.r P.D₀ u
  have hs1 : s1Prof P.r P.D₀ u τ ≤ 1 := (s1Prof_bounds P.r_pos P.D₀_pos P.D₀_le_r hu0.le hu1.le).2
  have hs2 : s2Prof P.r P.D₀ u τ ≤ 1 := (s2Prof_bounds P.r_pos P.D₀_pos P.D₀_le_r hu0.le hu1.le).2
  have hQ : Real.sqrt (localSigma P.b d τ ^ 2 + d ^ 2) ≤ |localSigma P.b d τ| + d := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_abs (localSigma P.b d τ), abs_nonneg (localSigma P.b d τ)]
  have hτ0 : 0 ≤ τ := by linarith [P.η_cone_pos]
  have hτh : τ ≤ 1 / 2 := by linarith [P.η_cone_pos]
  have hr1_nn : 0 ≤ ThreeStageSmoothAtlas.collarRadius1 d (localSigma P.b d τ) := by
    linarith [P.D₀_lt_norm, hd1, (collarRadii_local_bounds P.b hd0 (hd1.trans P.D₀_le_64) hτ0 hτh).1]
  have hr2_nn : 0 ≤ ThreeStageSmoothAtlas.collarRadius2 d (localSigma P.b d τ) := by
    linarith [P.D₀_lt_norm, hd1, (collarRadii_local_bounds P.b hd0 (hd1.trans P.D₀_le_64) hτ0 hτh).2.1]
  have hσ_abs : localSigma P.b d τ ≤ 1 / 8 - P.η_cone / 2 ∧ -(1 / 8 - P.η_cone / 2) ≤ localSigma P.b d τ := by
    cases P.b
    · rw [localSigma_false]; exact ⟨by linarith, by linarith⟩
    · rw [localSigma_true, localS_true]
      have hπ := Real.two_le_pi
      set A := Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * τ - Real.pi / 2
      set B := Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * τ - 3 * Real.pi / 2
      have hA_lo : Real.sqrt (A ^ 2 + d ^ 2) ≤ |A| + d := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_abs A, abs_nonneg A]
      have hB_lo : |B| ≤ Real.sqrt (B ^ 2 + d ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg d])
      have hA_ge : |A| ≤ Real.sqrt (A ^ 2 + d ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg d])
      have hB_le : Real.sqrt (B ^ 2 + d ^ 2) ≤ |B| + d := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_abs B, abs_nonneg B]
      constructor
      · rcases le_total A 0 with ha | ha
        · rw [abs_of_nonpos ha] at hA_lo
          have hb : B ≤ 0 := by dsimp [A, B] at *; linarith
          rw [abs_of_nonpos hb] at hB_lo; dsimp [A, B] at *; nlinarith [P.D₀_le_cone]
        · rw [abs_of_nonneg ha] at hA_lo; have hb := neg_le_abs B; dsimp [A, B] at *; nlinarith [P.D₀_le_cone, P.η_cone_le]
      · rcases le_total B 0 with hb | hb
        · rw [abs_of_nonpos hb] at hB_le; have ha := le_abs_self A; dsimp [A, B] at *; nlinarith [P.D₀_le_cone, P.η_cone_le]
        · rw [abs_of_nonneg hb] at hB_le
          have ha : 0 ≤ A := by dsimp [A, B] at *; linarith
          rw [abs_of_nonneg ha] at hA_ge; dsimp [A, B] at *; nlinarith [P.D₀_le_cone]
  cases j <;> simp only [ite_true, Bool.false_eq_true, ite_false]
  · refine (mul_le_of_le_one_left hr1_nn hs1).trans ?_; unfold ThreeStageSmoothAtlas.collarRadius1
    rcases le_total (localSigma P.b d τ) 0 with h | h
    · rw [abs_of_nonpos h] at hQ; norm_num [normalRadius, portRadius]; linarith [P.η_cone_le]
    · rw [abs_of_nonneg h] at hQ; norm_num [normalRadius, portRadius]; linarith [hσ_abs.1]
  · refine (mul_le_of_le_one_left hr2_nn hs2).trans ?_; unfold ThreeStageSmoothAtlas.collarRadius2
    rcases le_total (localSigma P.b d τ) 0 with h | h
    · rw [abs_of_nonpos h] at hQ; norm_num [normalRadius, portRadius]; linarith [hσ_abs.2]
    · rw [abs_of_nonneg h] at hQ; norm_num [normalRadius, portRadius]; linarith [P.η_cone_le]

theorem collarCylRaw_interior_iff (u τ : unitInterval) (hu : 0 < u.val) :
    ∃ p : FiniteKinkPlumbing.Space (Q.sign 1 a.1),
      P.collarCylRaw 1 u τ = blockIn Q 2 1 one_le_two a.1 p ∧
      (p ∈ blockInterior (Q.sign 1 a.1) ↔ u.val < 1) := by
  unfold collarCylRaw
  have hcone : ∀ (j : Bool) (hτ : |τ.val - jTau j| < P.η_cone),
      ∃ p, P.conePiece j 1 u.val τ.val zero_le_one le_rfl u.2.1 u.2.2 hτ = blockIn Q 2 1 one_le_two a.1 p ∧
        (p ∈ blockInterior (Q.sign 1 a.1) ↔ u.val < 1) := fun j hτ => by
    refine ⟨_, rfl, ?_⟩; rw [cdisk_interior_iff]
    set q : ℂ × ℂ := (⟨τ.val, -P.dParam 1 u.val⟩, 0)
    have hsrc := P.jSrc_mem_of_cone j zero_le_one le_rfl u.2.2 hτ
    have hok := jPolarC_OK P.b j (P.hbox j) hsrc
    have hspos := P.sParam_pos zero_le_one le_rfl hu u.2.2
    have hnorm : ‖(jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
        (scaleNorm (P.sParam 1 u.val) (jPolarC P.b j q))).2‖ = P.sParam 1 u.val * (jPolarC P.b j q).1.im := by
      change ‖(P.sParam 1 u.val * (jPolarC P.b j q).1.im) • expI _‖ = _
      rw [norm_smul, ThreeStageSmoothAtlas.norm_expI, mul_one, Real.norm_of_nonneg (mul_nonneg hspos.le hok.2.2.1.le)]
    rw [hnorm]; constructor <;> intro h
    · by_contra hge; have hu1 : u.val = 1 := le_antisymm u.2.2 (not_lt.mp hge)
      have hs1 : P.sParam 1 u.val = 1 := by rw [hu1]; exact P.sParam_one
      have hd0 : P.dParam 1 u.val = 0 := by rw [hu1]; exact P.dParam_one
      have hρ := jPolarC_rho_zero P.b j (P.hbox j) hsrc (by simp [q, hd0])
      rw [hs1, one_mul, hρ] at h; exact lt_irrefl _ h
    · have hDp : 0 < P.dParam 1 u.val := by unfold dParam; rw [one_mul]; exact collarDepthProf_pos P.r_pos P.D₀_pos P.D₀_le_r h
      have hρ := jPolarC_rho_lt P.b j (P.hbox j) hsrc (by simp [q, hDp])
      exact lt_of_le_of_lt (mul_le_of_le_one_left hok.2.2.1.le (P.sParam_bounds zero_le_one le_rfl u.2.1 u.2.2).2) hρ
  split_ifs with h1 h2 h3
  · exact hcone false (by simp only [jTau, Bool.false_eq_true, ite_false, sub_zero, abs_of_nonneg τ.2.1]; linarith [P.η_cone_pos])
  · refine ⟨_, rfl, ?_⟩
    rw [localInclusion_interior_iff, ThreeStageSmoothAtlas.realization_symm]
    obtain ⟨hn1, hn2⟩ := localArcCoreMap_norms P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) u.2.1 u.2.2 τ.2.1 (by linarith [P.η_cone_pos])
    have heq : localArcScaled P.b (P.s1Param 1 u.val τ.val) (P.s2Param 1 u.val τ.val) (P.dParam 1 u.val) τ.val =
        localArcCoreMap P.b P.r P.D₀ (u.val, τ.val) := by unfold localArcCoreMap s1Param s2Param sParam dParam s1Prof s2Prof; simp
    have h1v : ((1 : unitInterval) : ℝ) = 1 := rfl
    dsimp only; rw [h1v, heq, hn1, hn2]; constructor <;> intro h
    · by_contra hge; have hu1 : u.val = 1 := le_antisymm u.2.2 (not_lt.mp hge)
      obtain ⟨_, _, h31, _⟩ := profU_bounds P.r_pos P.D₀_pos P.D₀_le_r
      have hs1 : s1Prof P.r P.D₀ u.val τ.val = 1 := by unfold s1Prof; rw [hu1, collarScaleProf_eq_one P.r_pos P.D₀_pos P.D₀_le_r h31.le]; ring
      have hs2 : s2Prof P.r P.D₀ u.val τ.val = 1 := by unfold s2Prof; rw [hu1, collarScaleProf_eq_one P.r_pos P.D₀_pos P.D₀_le_r h31.le]; ring
      have hd0 : collarDepthProf P.r P.D₀ u.val = 0 := hu1 ▸ collarDepthProf_one P.r P.D₀
      obtain ⟨hl1, hl2, _, _, _⟩ := collarRadii_local_bounds P.b le_rfl (by norm_num) τ.2.1 (by linarith [P.η_cone_pos])
      unfold localArcR1 localArcR2 at h; rw [hs1, hs2, hd0, one_mul, one_mul] at h
      rcases h with h1' | h2' <;> linarith
    · have hDp := collarDepthProf_pos P.r_pos P.D₀_pos P.D₀_le_r h
      obtain ⟨hd0, hd1⟩ := collarDepthProf_bounds P.r_pos P.D₀_pos P.D₀_le_r u.2.2
      obtain ⟨hl1, hl2, _, _, hmin⟩ := collarRadii_local_bounds P.b hd0 (hd1.trans P.D₀_le_64) τ.2.1 (by linarith [P.η_cone_pos])
      have hs1 := (s1Prof_bounds P.r_pos P.D₀_pos P.D₀_le_r (τ := τ.val) u.2.1 u.2.2).2
      have hs2 := (s2Prof_bounds P.r_pos P.D₀_pos P.D₀_le_r (τ := τ.val) u.2.1 u.2.2).2
      have hr1 : 0 ≤ ThreeStageSmoothAtlas.collarRadius1 (collarDepthProf P.r P.D₀ u.val) (localSigma P.b (collarDepthProf P.r P.D₀ u.val) τ.val) := by linarith [P.D₀_lt_norm, hd1]
      have hr2 : 0 ≤ ThreeStageSmoothAtlas.collarRadius2 (collarDepthProf P.r P.D₀ u.val) (localSigma P.b (collarDepthProf P.r P.D₀ u.val) τ.val) := by linarith [P.D₀_lt_norm, hd1]
      rcases hmin with hm | hm
      · exact Or.inl (lt_of_le_of_lt ((mul_le_of_le_one_left hr1 hs1).trans hm) (by linarith [hDp]))
      · exact Or.inr (lt_of_le_of_lt ((mul_le_of_le_one_left hr2 hs2).trans hm) (by linarith [hDp]))
  · exact hcone true (by simp only [jTau, ite_true]; rw [abs_lt]; constructor <;> linarith [P.η_cone_pos, h2, h3])
  · refine ⟨_, rfl, ?_⟩; rw [outsideInclusion_interior_iff]
    have ho := P.outsidePoint_coords zero_le_one le_rfl u.2.1 u.2.2 ⟨le_of_not_ge h3, τ.2.2⟩
    have hnorm1 : ‖(P.outsidePoint 1 u.val τ.val zero_le_one le_rfl u.2.1 u.2.2 ⟨le_of_not_ge h3, τ.2.2⟩).1.val‖ < outerRadius (Q.kinkCount 1 a.1) := by
      rw [ho.1]; exact outsideBase_norm_lt (a := a) ⟨le_of_not_ge h3, τ.2.2⟩
    have hsc : P.sParam 1 u.val * (normalRadius - P.dParam 1 u.val) = collarHeightProf P.r P.D₀ u.val := by unfold collarHeightProf sParam dParam; ring
    have hhh : 0 ≤ collarHeightProf P.r P.D₀ u.val := mul_nonneg (collarScaleProf_bounds P.r_pos P.D₀_pos P.D₀_le_r u.2.1 u.2.2).1
      (by linarith [(collarDepthProf_bounds P.r_pos P.D₀_pos P.D₀_le_r u.2.2).2, P.D₀_lt_norm])
    have hnorm2 : ‖(P.outsidePoint 1 u.val τ.val zero_le_one le_rfl u.2.1 u.2.2 ⟨le_of_not_ge h3, τ.2.2⟩).2.val‖ =
        collarHeightProf P.r P.D₀ u.val := by
      rw [ho.2, hsc, norm_smul, ThreeStageSmoothAtlas.norm_expI, mul_one, Real.norm_of_nonneg hhh]
    change ‖(P.outsidePoint 1 u.val τ.val zero_le_one le_rfl u.2.1 u.2.2 ⟨le_of_not_ge h3, τ.2.2⟩).1.val‖ < _ ∧
      ‖(P.outsidePoint 1 u.val τ.val zero_le_one le_rfl u.2.1 u.2.2 ⟨le_of_not_ge h3, τ.2.2⟩).2.val‖ < _ ↔ _
    rw [hnorm2]; constructor
    · intro h; by_contra hge; have hu1 : u.val = 1 := le_antisymm u.2.2 (not_lt.mp hge)
      have h2 := h.2; rw [hu1, collarHeightProf_one P.r_pos P.D₀_pos P.D₀_le_r] at h2; exact lt_irrefl _ h2
    · intro h; exact ⟨hnorm1, (collarHeightProf_bounds P.r_pos P.D₀_pos P.D₀_le_r P.D₀_lt_norm hu h).2⟩

end CollarPortParams
end Poincare4D.A9Y
