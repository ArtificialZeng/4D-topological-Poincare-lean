import A9ZCollarInjBounds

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
open ThreeStageSmoothAtlas (expI jSide jTau jPolar jPolarC jDisk cdisk_out cdisk_le
  cdisk_injective cdisk_in_ne_lower jPolarC_OK jPolarC_rho_lt jPolarC_of_neg jDisk_injOn cell_ne_lower)
open A9X

namespace CollarPortParams
variable {Q : LevelTree} {S : SmoothStage Q 2} {a : PortIndex Q 1} (P : CollarPortParams S a)

/-! ### Pairwise injectivity and disjointness between the four exterior regions -/

theorem collarCyl_cone_same (j : Bool) {u₁ u₂ : unitInterval} {t₁ t₂ : ℝ}
    (hu1 : u₁.val ∈ Ioo (0 : ℝ) 1) (hu2 : u₂.val ∈ Ioo (0 : ℝ) 1)
    (ht1 : |t₁ - jTau j| < P.η_cone) (ht2 : |t₂ - jTau j| < P.η_cone)
    (h : P.conePiece j 1 u₁.val t₁ zero_le_one le_rfl u₁.2.1 u₁.2.2 ht1 =
         P.conePiece j 1 u₂.val t₂ zero_le_one le_rfl u₂.2.1 u₂.2.2 ht2) :
    u₁ = u₂ ∧ t₁ = t₂ := by
  have h1 := cdisk_injective (Q.sign 1 a.1) (a.2, j) (SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1 h)
  have hD1 := collarDepthProf_pos P.r_pos P.D₀_pos P.D₀_le_r hu1.2
  have hD2 := collarDepthProf_pos P.r_pos P.D₀_pos P.D₀_le_r hu2.2
  have hsrc1 := P.jSrc_mem_of_cone j zero_le_one le_rfl u₁.2.2 ht1
  have hsrc2 := P.jSrc_mem_of_cone j zero_le_one le_rfl u₂.2.2 ht2
  have hok1 := jPolarOK_scaleNorm P.b (jPolarC_OK P.b j (P.hbox j) hsrc1) (P.sParam_pos zero_le_one le_rfl hu1.1 u₁.2.2)
  have hok2 := jPolarOK_scaleNorm P.b (jPolarC_OK P.b j (P.hbox j) hsrc2) (P.sParam_pos zero_le_one le_rfl hu2.1 u₂.2.2)
  have h2 := jDisk_injOn P.b _ hok1 hok2 (congrArg Subtype.val h1)
  have hs1 : P.sParam 1 u₁.val = collarScaleProf P.r P.D₀ u₁.val := by unfold sParam; ring
  have hs2 : P.sParam 1 u₂.val = collarScaleProf P.r P.D₀ u₂.val := by unfold sParam; ring
  have hd1 : P.dParam 1 u₁.val = collarDepthProf P.r P.D₀ u₁.val := by unfold dParam; ring
  have hd2 : P.dParam 1 u₂.val = collarDepthProf P.r P.D₀ u₂.val := by unfold dParam; ring
  rw [hs1, hs2, hd1, hd2, jPolarC_of_neg P.b j (by simp [hD1]), jPolarC_of_neg P.b j (by simp [hD2])] at h2
  obtain ⟨hu, ht⟩ := scaleNorm_jPolar_inj P.b j P.r_pos P.D₀_pos P.D₀_le_r P.D₀_lt_norm (P.hbox j) hu1 hu2
    ⟨by simpa [hd1] using hsrc1, by simp [hD1]⟩ ⟨by simpa [hd2] using hsrc2, by simp [hD2]⟩ h2
  exact ⟨Subtype.ext hu, ht⟩

theorem collarCyl_loc_same {u₁ u₂ τ₁ τ₂ : unitInterval}
    (hu1 : u₁.val ∈ Ioo (0 : ℝ) 1) (hu2 : u₂.val ∈ Ioo (0 : ℝ) 1)
    (h1 : τ₁.val ≤ 1 / 2) (h2 : τ₂.val ≤ 1 / 2)
    (h : P.localPiece 1 u₁.val τ₁.val zero_le_one le_rfl u₁.2.1 u₁.2.2 ⟨τ₁.2.1, h1⟩ =
         P.localPiece 1 u₂.val τ₂.val zero_le_one le_rfl u₂.2.1 u₂.2.2 ⟨τ₂.2.1, h2⟩) :
    u₁ = u₂ ∧ τ₁ = τ₂ := by
  have h3 := congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph P.b _).symm.injective
    ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion (Q.sign 1 a.1) a.2).injective
      (SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1 h)))
  have he1 : localArcScaled P.b (P.s1Param 1 u₁.val τ₁.val) (P.s2Param 1 u₁.val τ₁.val) (P.dParam 1 u₁.val) τ₁.val =
      localArcCoreMap P.b P.r P.D₀ (u₁.val, τ₁.val) := by unfold localArcCoreMap s1Param s2Param sParam dParam s1Prof s2Prof; simp
  have he2 : localArcScaled P.b (P.s1Param 1 u₂.val τ₂.val) (P.s2Param 1 u₂.val τ₂.val) (P.dParam 1 u₂.val) τ₂.val =
      localArcCoreMap P.b P.r P.D₀ (u₂.val, τ₂.val) := by unfold localArcCoreMap s1Param s2Param sParam dParam s1Prof s2Prof; simp
  dsimp only at h3; rw [he1, he2] at h3
  have hn1 := localArcCoreMap_norms P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) u₁.2.1 u₁.2.2 τ₁.2.1 h1
  have hn2 := localArcCoreMap_norms P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) u₂.2.1 u₂.2.2 τ₂.2.1 h2
  have hR : (localArcR1 P.b P.r P.D₀ u₁.val τ₁.val, localArcR2 P.b P.r P.D₀ u₁.val τ₁.val) =
      (localArcR1 P.b P.r P.D₀ u₂.val τ₂.val, localArcR2 P.b P.r P.D₀ u₂.val τ₂.val) :=
    Prod.ext (by rw [← hn1.1, h3, hn2.1]) (by rw [← hn1.2, h3, hn2.2])
  have hinj := localArcRadii_inj P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b)
    (x₁ := (u₁.val, τ₁.val)) (x₂ := (u₂.val, τ₂.val)) ⟨hu1, τ₁.2.1, h1⟩ ⟨hu2, τ₂.2.1, h2⟩ hR
  exact ⟨Subtype.ext (congrArg Prod.fst hinj), Subtype.ext (congrArg Prod.snd hinj)⟩

theorem collarCyl_out_same {u₁ u₂ τ₁ τ₂ : unitInterval}
    (hu1 : u₁.val ∈ Ioo (0 : ℝ) 1) (hu2 : u₂.val ∈ Ioo (0 : ℝ) 1)
    (h1 : 1 / 2 ≤ τ₁.val) (h2 : 1 / 2 ≤ τ₂.val)
    (h : P.outsidePiece 1 u₁.val τ₁.val zero_le_one le_rfl u₁.2.1 u₁.2.2 ⟨h1, τ₁.2.2⟩ =
         P.outsidePiece 1 u₂.val τ₂.val zero_le_one le_rfl u₂.2.1 u₂.2.2 ⟨h2, τ₂.2.2⟩) :
    u₁ = u₂ ∧ τ₁ = τ₂ := by
  have ho := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion (Q.sign 1 a.1)).injective
    (SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1 h)
  have c1 := P.outsidePoint_coords zero_le_one le_rfl u₁.2.1 u₁.2.2 ⟨h1, τ₁.2.2⟩
  have c2 := P.outsidePoint_coords zero_le_one le_rfl u₂.2.1 u₂.2.2 ⟨h2, τ₂.2.2⟩
  have he1 : (BoundaryPeriodicOutside.gamma (2 - 2 * τ₁.val) 0).re = (BoundaryPeriodicOutside.gamma (2 - 2 * τ₂.val) 0).re := by
    have := congrArg (fun o : FiniteKinkPorts.Outside _ => (o.1 : ℂ)) ho
    rw [c1.1, c2.1] at this; exact congrArg Complex.re (add_left_cancel this)
  have ht_eq := gammaX_strictAntiOn.injOn ⟨by linarith [τ₁.2.2], by linarith⟩ ⟨by linarith [τ₂.2.2], by linarith⟩ he1
  have hτeq : τ₁ = τ₂ := Subtype.ext (by linarith)
  have hnorm := congrArg (fun o : FiniteKinkPorts.Outside _ => ‖(o.2 : ℂ)‖) ho
  have hsc1 : P.sParam 1 u₁.val * (normalRadius - P.dParam 1 u₁.val) = collarHeightProf P.r P.D₀ u₁.val := by unfold collarHeightProf sParam dParam; ring
  have hsc2 : P.sParam 1 u₂.val * (normalRadius - P.dParam 1 u₂.val) = collarHeightProf P.r P.D₀ u₂.val := by unfold collarHeightProf sParam dParam; ring
  rw [c1.2, c2.2, hsc1, hsc2, norm_smul, norm_smul, ThreeStageSmoothAtlas.norm_expI, ThreeStageSmoothAtlas.norm_expI, mul_one, mul_one,
    Real.norm_of_nonneg (collarHeightProf_bounds P.r_pos P.D₀_pos P.D₀_le_r P.D₀_lt_norm hu1.1 hu1.2).1.le,
    Real.norm_of_nonneg (collarHeightProf_bounds P.r_pos P.D₀_pos P.D₀_le_r P.D₀_lt_norm hu2.1 hu2.2).1.le] at hnorm
  exact ⟨Subtype.ext ((collarHeightProf_strictMonoOn P.r_pos P.D₀_pos P.D₀_le_r P.D₀_lt_norm).injOn u₁.2 u₂.2 hnorm), hτeq⟩

theorem collarCyl_cone_diff {u_f u_t : unitInterval} {t_f t_t : ℝ}
    (_huf : u_f.val ∈ Ioo (0 : ℝ) 1) (hut : u_t.val ∈ Ioo (0 : ℝ) 1)
    (hf : |t_f - jTau false| < P.η_cone) (ht : |t_t - jTau true| < P.η_cone) :
    P.conePiece false 1 u_f.val t_f zero_le_one le_rfl u_f.2.1 u_f.2.2 hf ≠
    P.conePiece true 1 u_t.val t_t zero_le_one le_rfl u_t.2.1 u_t.2.2 ht := fun he => by
  have h1 := SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1 he
  set qF := jDisk P.b (center ((a.2, false) : Label (Q.kinkCount 1 a.1))) (scaleNorm (P.sParam 1 u_f.val) (jPolarC P.b false (⟨t_f, -P.dParam 1 u_f.val⟩, 0)))
  set qT := jDisk P.b (center ((a.2, true) : Label (Q.kinkCount 1 a.1))) (scaleNorm (P.sParam 1 u_t.val) (jPolarC P.b true (⟨t_t, -P.dParam 1 u_t.val⟩, 0)))
  have hmemF := P.cone_cReg_mem false zero_le_one le_rfl u_f.2.1 u_f.2.2 hf
  have hmemT := P.cone_cReg_mem true zero_le_one le_rfl u_t.2.1 u_t.2.2 ht
  rcases le_or_gt portRadius (dist qF.1 (center ((a.2, false) : Label (Q.kinkCount 1 a.1)))) with hdF | hdF
  · rw [cdisk_out _ _ _ hdF] at h1
    rcases le_or_gt portRadius (dist qT.1 (center ((a.2, true) : Label (Q.kinkCount 1 a.1)))) with hdT | hdT
    · rw [cdisk_out _ _ _ hdT] at h1
      have hqeq : qF.1 = qT.1 := congrArg (fun o : FiniteKinkPorts.Outside _ => (o.1 : ℂ))
        ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion (Q.sign 1 a.1)).injective h1)
      have hsep := FiniteKinkPorts.center_separation ((a.2, false) : Label (Q.kinkCount 1 a.1)) (a.2, true) (by simp)
      have htri := dist_triangle (center ((a.2, false) : Label (Q.kinkCount 1 a.1))) qF.1 (center ((a.2, true) : Label (Q.kinkCount 1 a.1)))
      have hFlt : dist (center ((a.2, false) : Label (Q.kinkCount 1 a.1))) qF.1 < 1 / 2 := by rw [dist_comm]; exact hmemF.2.1
      have hTlt : dist qF.1 (center ((a.2, true) : Label (Q.kinkCount 1 a.1))) < 1 / 2 := by rw [hqeq]; exact hmemT.2.1
      linarith
    · exact absurd h1.symm (cdisk_in_ne_lower _ _ _ hdT _)
  · rcases le_or_gt portRadius (dist qT.1 (center ((a.2, true) : Label (Q.kinkCount 1 a.1)))) with hdT | hdT
    · rw [cdisk_out _ (a.2, true) _ hdT] at h1; exact absurd h1 (cdisk_in_ne_lower _ _ _ hdF _)
    · rw [cdisk_le _ _ _ hdF.le, cdisk_le _ _ _ hdT.le] at h1
      have hp := congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph P.b _).symm.injective
        ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion (Q.sign 1 a.1) a.2).injective h1))
      have hnorm1 := congrArg (fun x : Ambient => ‖x.1‖) hp
      change ‖qF.1 - center ((a.2, false) : Label (Q.kinkCount 1 a.1))‖ = ‖KinkyPlumbing.planeTwist P.b qT.2‖ at hnorm1
      rw [← dist_eq_norm, KinkyPlumbing.norm_planeTwist] at hnorm1
      have hDt := collarDepthProf_pos P.r_pos P.D₀_pos P.D₀_le_r hut.2
      have hρ := jPolarC_rho_lt P.b true (P.hbox true) (P.jSrc_mem_of_cone true zero_le_one le_rfl u_t.2.2 ht) (by simp [dParam, hDt])
      have hok := jPolarC_OK P.b true (P.hbox true) (P.jSrc_mem_of_cone true zero_le_one le_rfl u_t.2.2 ht)
      have hsT := P.sParam_bounds zero_le_one le_rfl u_t.2.1 u_t.2.2
      have hqT2 : ‖qT.2‖ < normalRadius := by
        change ‖(P.sParam 1 u_t.val * (jPolarC P.b true _).1.im) • expI _‖ < normalRadius
        rw [norm_smul, ThreeStageSmoothAtlas.norm_expI, mul_one, Real.norm_of_nonneg (mul_nonneg hsT.1 hok.2.2.1.le)]
        exact lt_of_le_of_lt (mul_le_of_le_one_left hok.2.2.1.le hsT.2) hρ
      linarith [hmemF.1]

theorem collarCyl_loc_ne_out {u_l u_o t_l t_o : unitInterval} (hul : u_l.val ∈ Ioo (0 : ℝ) 1)
    (hl : t_l.val ≤ 1 / 2) (ho : 1 / 2 ≤ t_o.val) :
    P.localPiece 1 u_l.val t_l.val zero_le_one le_rfl u_l.2.1 u_l.2.2 ⟨t_l.2.1, hl⟩ ≠
    P.outsidePiece 1 u_o.val t_o.val zero_le_one le_rfl u_o.2.1 u_o.2.2 ⟨ho, t_o.2.2⟩ := fun he => by
  have h1 := SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1 he
  have hD := collarDepthProf_pos P.r_pos P.D₀_pos P.D₀_le_r hul.2
  obtain ⟨hd0, hd1⟩ := collarDepthProf_bounds P.r_pos P.D₀_pos P.D₀_le_r u_l.2.2
  obtain ⟨hl1, hl2, hu1b, hu2b, _⟩ := collarRadii_local_bounds P.b hd0 (hd1.trans P.D₀_le_64) t_l.2.1 hl
  obtain ⟨hn1, hn2⟩ := localArcCoreMap_norms P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) u_l.2.1 u_l.2.2 t_l.2.1 hl
  have he_loc : localArcScaled P.b (P.s1Param 1 u_l.val t_l.val) (P.s2Param 1 u_l.val t_l.val) (P.dParam 1 u_l.val) t_l.val =
      localArcCoreMap P.b P.r P.D₀ (u_l.val, t_l.val) := by unfold localArcCoreMap s1Param s2Param sParam dParam s1Prof s2Prof; simp
  exact cell_ne_lower (Q.sign 1 a.1) a.2 _
    (by rw [ThreeStageSmoothAtlas.realization_symm]; dsimp only; rw [he_loc, hn1]
        exact lt_of_le_of_lt ((mul_le_of_le_one_left (by linarith [P.D₀_lt_norm, hd1]) (s1Prof_bounds P.r_pos P.D₀_pos P.D₀_le_r u_l.2.1 u_l.2.2).2).trans hu1b) (by linarith [hD]))
    (by rw [ThreeStageSmoothAtlas.realization_symm]; dsimp only; rw [he_loc, hn2]
        exact lt_of_le_of_lt ((mul_le_of_le_one_left (by linarith [P.D₀_lt_norm, hd1]) (s2Prof_bounds P.r_pos P.D₀_pos P.D₀_le_r u_l.2.1 u_l.2.2).2).trans hu2b) (by linarith [hD]))
    _ h1

theorem collarCyl_cone_ne_away (j : Bool) {u_c u_x τ_c τ_x : unitInterval}
    (huc : u_c.val ∈ Ioo (0 : ℝ) 1) (hux : u_x.val ∈ Ioo (0 : ℝ) 1)
    (h0 : 0 ≤ jSide j * (τ_c.val - jTau j)) (h1 : jSide j * (τ_c.val - jTau j) ≤ P.D₀)
    (haway : (P.η_cone ≤ τ_x.val ∧ τ_x.val ≤ 1 / 2 - P.η_cone) ∨ (1 / 2 + P.η_cone ≤ τ_x.val ∧ τ_x.val ≤ 1 - P.η_cone)) :
    P.collarCylRaw 1 u_c τ_c ≠ P.collarCylRaw 1 u_x τ_x := fun he => by
  have hτc_cone : |τ_c.val - jTau j| < P.η_cone := by
    have : |jSide j * (τ_c.val - jTau j)| < P.η_cone := by rw [abs_of_nonneg h0]; linarith [P.D₀_le_cone, P.D₀_pos]
    rwa [abs_mul, show |jSide j| = 1 by cases j <;> simp [jSide], one_mul] at this
  have hc_eq : P.collarCylRaw 1 u_c τ_c = P.conePiece j 1 u_c.val τ_c.val zero_le_one le_rfl u_c.2.1 u_c.2.2 hτc_cone := by
    cases j
    · exact P.collarCylRaw_eq_cone_false 1 u_c τ_c (by simp [jTau, abs_of_nonneg τ_c.2.1] at hτc_cone; exact hτc_cone)
    · exact P.collarCylRaw_eq_cone_true 1 u_c τ_c (by simp [jTau, abs_lt] at hτc_cone; linarith) (by simp [jSide, jTau] at h0; linarith)
  rw [hc_eq] at he
  have hDc := collarDepthProf_pos P.r_pos P.D₀_pos P.D₀_le_r huc.2
  have hP_eq : jPolarC P.b j (⟨τ_c.val, -P.dParam 1 u_c.val⟩, 0) = jPolar P.b j (⟨τ_c.val, -collarDepthProf P.r P.D₀ u_c.val⟩, 0) := by
    rw [show P.dParam 1 u_c.val = collarDepthProf P.r P.D₀ u_c.val by unfold dParam; ring, jPolarC_of_neg P.b j (by simp [hDc])]
  have hdist_eq : dist (jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
      (scaleNorm (P.sParam 1 u_c.val) (jPolarC P.b j (⟨τ_c.val, -P.dParam 1 u_c.val⟩, 0)))).1
      (center ((a.2, j) : Label (Q.kinkCount 1 a.1))) = (jPolar P.b j (⟨τ_c.val, -collarDepthProf P.r P.D₀ u_c.val⟩, 0)).1.re := by
    have hok := jPolarC_OK P.b j (P.hbox j) (P.jSrc_mem_of_cone j zero_le_one le_rfl u_c.2.2 hτc_cone)
    rw [hP_eq] at hok ⊢
    have hr : 0 < (jPolar P.b j (⟨τ_c.val, -collarDepthProf P.r P.D₀ u_c.val⟩, 0)).1.re := lt_trans (by norm_num [normalRadius]) hok.1
    change dist (center ((a.2, j) : Label (Q.kinkCount 1 a.1)) +
      (jPolar P.b j (⟨τ_c.val, -collarDepthProf P.r P.D₀ u_c.val⟩, 0)).1.re • expI _) (center ((a.2, j) : Label (Q.kinkCount 1 a.1))) = _
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, ThreeStageSmoothAtlas.norm_expI, mul_one, Real.norm_of_nonneg hr.le]
  rcases haway with ⟨hL1, hL2⟩ | ⟨hO1, hO2⟩
  · rw [P.collarCylRaw_eq_local 1 u_x τ_x (by linarith [P.η_cone_pos]) (by linarith [P.η_cone_pos])] at he
    have h1' := SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1 he
    rcases le_or_gt portRadius (dist (jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
        (scaleNorm (P.sParam 1 u_c.val) (jPolarC P.b j (⟨τ_c.val, -P.dParam 1 u_c.val⟩, 0)))).1
        (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))) with hd | hd
    · rw [cdisk_out _ _ _ hd] at h1'
      have hDx := collarDepthProf_pos P.r_pos P.D₀_pos P.D₀_le_r hux.2
      obtain ⟨hd0, hd1⟩ := collarDepthProf_bounds P.r_pos P.D₀_pos P.D₀_le_r u_x.2.2
      obtain ⟨hl1, hl2, hu1b, hu2b, _⟩ := collarRadii_local_bounds P.b hd0 (hd1.trans P.D₀_le_64) τ_x.2.1 (by linarith [P.η_cone_pos])
      obtain ⟨hn1, hn2⟩ := localArcCoreMap_norms P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) u_x.2.1 u_x.2.2 τ_x.2.1 (by linarith [P.η_cone_pos])
      have he_loc : localArcScaled P.b (P.s1Param 1 u_x.val τ_x.val) (P.s2Param 1 u_x.val τ_x.val) (P.dParam 1 u_x.val) τ_x.val =
          localArcCoreMap P.b P.r P.D₀ (u_x.val, τ_x.val) := by unfold localArcCoreMap s1Param s2Param sParam dParam s1Prof s2Prof; simp
      have h1v : ((1 : unitInterval) : ℝ) = 1 := rfl
      exact cell_ne_lower (Q.sign 1 a.1) a.2 _
        (by rw [ThreeStageSmoothAtlas.realization_symm]; dsimp only; rw [h1v, he_loc, hn1]
            exact lt_of_le_of_lt ((mul_le_of_le_one_left (by linarith [P.D₀_lt_norm, hd1]) (s1Prof_bounds P.r_pos P.D₀_pos P.D₀_le_r u_x.2.1 u_x.2.2).2).trans hu1b) (by linarith [hDx]))
        (by rw [ThreeStageSmoothAtlas.realization_symm]; dsimp only; rw [h1v, he_loc, hn2]
            exact lt_of_le_of_lt ((mul_le_of_le_one_left (by linarith [P.D₀_lt_norm, hd1]) (s2Prof_bounds P.r_pos P.D₀_pos P.D₀_le_r u_x.2.1 u_x.2.2).2).trans hu2b) (by linarith [hDx]))
        _ h1'.symm
    · rw [cdisk_le _ _ _ hd.le] at h1'
      have hp := congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph P.b _).symm.injective
        ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion (Q.sign 1 a.1) a.2).injective h1'))
      have he_loc : localArcScaled P.b (P.s1Param 1 u_x.val τ_x.val) (P.s2Param 1 u_x.val τ_x.val) (P.dParam 1 u_x.val) τ_x.val =
          localArcCoreMap P.b P.r P.D₀ (u_x.val, τ_x.val) := by unfold localArcCoreMap s1Param s2Param sParam dParam s1Prof s2Prof; simp
      have h1v : ((1 : unitInterval) : ℝ) = 1 := rfl
      dsimp only at hp; rw [h1v, he_loc] at hp
      obtain ⟨hn1, hn2⟩ := localArcCoreMap_norms P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) u_x.2.1 u_x.2.2 τ_x.2.1 (by linarith [P.η_cone_pos])
      have hlo := P.jPolar_re_lower_tiny j huc.1 huc.2 h0 h1
      have hhi := P.localArcR_upper_away j hux.1 hux.2 hL1 hL2
      cases j <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hhi
      · have hnorm := congrArg (fun x : Ambient => ‖x.1‖) hp
        change ‖(jDisk P.b (center ((a.2, false) : Label (Q.kinkCount 1 a.1))) (scaleNorm (P.sParam 1 u_c.val) (jPolarC P.b false (⟨τ_c.val, -P.dParam 1 u_c.val⟩, 0)))).1 - center ((a.2, false) : Label (Q.kinkCount 1 a.1))‖ = ‖(localArcCoreMap P.b P.r P.D₀ (u_x.val, τ_x.val)).1‖ at hnorm
        rw [← dist_eq_norm, hdist_eq, hn1] at hnorm
        rw [hnorm] at hlo; have hle := hlo.trans hhi; linarith [hle, P.D₀_le_cone, P.η_cone_pos]
      · have hnorm := congrArg (fun x : Ambient => ‖x.2‖) hp
        change ‖KinkyPlumbing.planeTwist P.b ((jDisk P.b (center ((a.2, true) : Label (Q.kinkCount 1 a.1))) (scaleNorm (P.sParam 1 u_c.val) (jPolarC P.b true (⟨τ_c.val, -P.dParam 1 u_c.val⟩, 0)))).1 - center ((a.2, true) : Label (Q.kinkCount 1 a.1)))‖ = ‖(localArcCoreMap P.b P.r P.D₀ (u_x.val, τ_x.val)).2‖ at hnorm
        rw [KinkyPlumbing.norm_planeTwist, ← dist_eq_norm, hdist_eq, hn2] at hnorm
        rw [hnorm] at hlo; have hle := hlo.trans hhi; linarith [hle, P.D₀_le_cone, P.η_cone_pos]
  · rw [P.collarCylRaw_eq_outside 1 u_x τ_x (by linarith [P.η_cone_pos])] at he
    have h1' := SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1 he
    rcases le_or_gt portRadius (dist (jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
        (scaleNorm (P.sParam 1 u_c.val) (jPolarC P.b j (⟨τ_c.val, -P.dParam 1 u_c.val⟩, 0)))).1
        (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))) with hd | hd
    · rw [cdisk_out _ _ _ hd] at h1'
      let ox := P.outsidePoint 1 u_x.val τ_x.val zero_le_one le_rfl u_x.2.1 u_x.2.2 ⟨by linarith [P.η_cone_pos], τ_x.2.2⟩
      have ho : (jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
          (scaleNorm (P.sParam 1 u_c.val) (jPolarC P.b j (⟨τ_c.val, -P.dParam 1 u_c.val⟩, 0)))).1 = (ox.1 : ℂ) :=
        congrArg (fun o : FiniteKinkPorts.Outside _ => (o.1 : ℂ)) ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion (Q.sign 1 a.1)).injective h1')
      have hc : (ox.1 : ℂ) = FiniteKinkGeneratorTubes.blockCenter a.2 + BoundaryPeriodicOutside.gamma (2 - 2 * τ_x.val) 0 :=
        (P.outsidePoint_coords zero_le_one le_rfl u_x.2.1 u_x.2.2 ⟨by linarith [P.η_cone_pos], τ_x.2.2⟩).1
      have hup := P.jPolar_re_upper j huc.1 huc.2 h0 (lt_of_le_of_lt h1 (by linarith [P.D₀_le_cone, P.D₀_pos]))
      have him_c : (center ((a.2, j) : Label (Q.kinkCount 1 a.1))).im = 0 := by
        rw [← FiniteKinkGeneratorTubes.center_formula]; cases j <;> simp [FiniteKinkGeneratorTubes.blockCenter, GlobalSelfPlumbing.center]
      have him_b : (FiniteKinkGeneratorTubes.blockCenter a.2).im = 0 := by simp [FiniteKinkGeneratorTubes.blockCenter]
      have him_g : portRadius + P.η_cone / 2 ≤ (BoundaryPeriodicOutside.gamma (2 - 2 * τ_x.val) 0).im := by
        rw [BoundaryPeriodicOutside.gamma_core_im]; norm_num [portRadius]; nlinarith [P.η_cone_le, P.η_cone_pos]
      have hdist_lo : portRadius + P.η_cone / 2 ≤ dist (jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
          (scaleNorm (P.sParam 1 u_c.val) (jPolarC P.b j (⟨τ_c.val, -P.dParam 1 u_c.val⟩, 0)))).1
          (center ((a.2, j) : Label (Q.kinkCount 1 a.1))) := by
        have hle : |(ox.1 : ℂ).im - (center ((a.2, j) : Label (Q.kinkCount 1 a.1))).im| ≤
            dist (jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
              (scaleNorm (P.sParam 1 u_c.val) (jPolarC P.b j (⟨τ_c.val, -P.dParam 1 u_c.val⟩, 0)))).1
              (center ((a.2, j) : Label (Q.kinkCount 1 a.1))) := by
          rw [ho, dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
        rw [hc, Complex.add_im, him_b, zero_add, him_c, sub_zero,
          abs_of_nonneg (le_trans (by norm_num [portRadius]; linarith [P.η_cone_pos]) him_g)] at hle
        exact him_g.trans hle
      rw [hdist_eq] at hdist_lo; have hlt := lt_of_le_of_lt hdist_lo hup; linarith [hlt, P.η_cone_pos]
    · exact absurd h1' (cdisk_in_ne_lower _ _ _ hd _)

end CollarPortParams
end Poincare4D.A9Y
