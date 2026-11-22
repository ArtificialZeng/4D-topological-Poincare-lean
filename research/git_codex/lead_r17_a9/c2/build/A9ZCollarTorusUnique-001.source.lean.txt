import A9ZCollarInjective
import A9XContactCommonDet5
import A9XJoinAvoidTorus5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.style.haveILetI false
open Set Metric Topology Filter
open scoped ContDiff Manifold

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open SmoothStageLead (eArg)
open ThreeStageSmoothAtlas (expI jSide jTau jPolar jPolarC jDisk cdisk_out cdisk_le
  jPolarC_OK jPolarC_of_neg cell_ne_lower localInclusion_interior_iff)
open A9X

namespace CollarPortParams
variable {Q : LevelTree} {S : SmoothStage Q 2} {a : PortIndex Q 1} (P : CollarPortParams S a)

/-! ### Existence and global uniqueness of the torus–core meeting for BOTH kink signs -/

theorem torus_contact_params :
    ∃ (uStar τStar : ℝ),
      uStar ∈ Ioo (0 : ℝ) (7 / 8) ∧
      τStar ∈ Ioo (5 / 16 : ℝ) (1 / 2 - 1 / 256) ∧
      localArcR1 P.b P.r P.D₀ uStar τStar = Row34R3.witnessedRadius * normalRadius ∧
      localArcR2 P.b P.r P.D₀ uStar τStar = ThreeStageMeridian.faceRadius := by
  set Dmax := collarDepthProf P.r P.D₀ (profU2 P.r P.D₀)
  obtain ⟨hDlo, hDhi⟩ := collarDepthProf_max_bounds P.r_pos P.D₀_pos P.D₀_le_r
  have hDpos : 0 < Dmax := lt_of_lt_of_le P.D₀_pos hDlo
  have hDsmall : Dmax ≤ 1 / 2048 := hDhi.trans P.D₀_le_small
  let f : ℝ → ℝ := fun τ => ThreeStageSmoothAtlas.collarRadius2 Dmax (localSigma P.b Dmax τ)
  have hf_cont : Continuous f := by
    have hcA := (ThreeStageSmoothAtlas.continuous_cA P.b).comp
      ((continuous_id.prodMk (continuous_const (y := (0 : ℂ)))).prodMk (continuous_const (y := Dmax)))
    have hσ : Continuous (fun τ : ℝ => localSigma P.b Dmax τ) := by
      have : (fun τ : ℝ => localSigma P.b Dmax τ) = fun τ => (ThreeStageSmoothAtlas.cA P.b ((τ, 0), Dmax)).1 :=
        funext fun τ => localSigma_eq_cA P.b _ _
      rw [this]; exact continuous_fst.comp hcA
    unfold f ThreeStageSmoothAtlas.collarRadius2
    exact (continuous_const.add ((hσ.neg.add ((hσ.pow 2).add continuous_const).sqrt).div_const 2)).sub continuous_const
  have hface : ThreeStageMeridian.faceRadius = 3 / 16 := by
    norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius]
  have hlo_lt : f (5 / 16) < 3 / 16 := by
    dsimp [f]; unfold ThreeStageSmoothAtlas.collarRadius2
    have hσ : -(1 / 32 : ℝ) - Dmax ≤ localSigma P.b Dmax (5 / 16) := by
      cases P.b
      · rw [localSigma_false]; linarith
      · rw [localSigma_true, localS_true]
        set A := Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * (5 / 16) - Real.pi / 2
        set B := Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * (5 / 16) - 3 * Real.pi / 2
        have hA0 : 0 ≤ A := by dsimp [A]; linarith [Real.two_le_pi]
        have hB0 : B ≤ 0 := by dsimp [B]; linarith [Real.two_le_pi]
        have hq1 : A ≤ Real.sqrt (A ^ 2 + Dmax ^ 2) :=
          Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg Dmax))
        have hq2 : Real.sqrt (B ^ 2 + Dmax ^ 2) ≤ -B + Dmax := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg Dmax]
        dsimp [A, B] at hq1 hq2; linarith
    have hQ : Real.sqrt (localSigma P.b Dmax (5 / 16) ^ 2 + Dmax ^ 2) ≤ |localSigma P.b Dmax (5 / 16)| + Dmax := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_abs (localSigma P.b Dmax (5 / 16)), abs_nonneg (localSigma P.b Dmax (5 / 16))]
    norm_num [normalRadius]
    rcases le_total (localSigma P.b Dmax (5 / 16)) 0 with h | h
    · rw [abs_of_nonpos h] at hQ; linarith
    · rw [abs_of_nonneg h] at hQ; linarith
  have hhi_gt : 3 / 16 < f (1 / 2 - 1 / 256) := by
    dsimp [f]; unfold ThreeStageSmoothAtlas.collarRadius2
    have hσ : localSigma P.b Dmax (1 / 2 - 1 / 256) ≤ -(23 / 256) + Dmax / 2 := by
      cases P.b
      · rw [localSigma_false]; linarith
      · rw [localSigma_true, localS_true]
        set A := Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * (1 / 2 - 1 / 256) - Real.pi / 2
        set B := Real.pi / 2 - 1 / 8 + (2 * Real.pi + 1 / 2) * (1 / 2 - 1 / 256) - 3 * Real.pi / 2
        have hA0 : 0 ≤ A := by dsimp [A]; linarith [Real.two_le_pi]
        have hB0 : 0 ≤ B := by dsimp [B]; linarith [Real.pi_le_four]
        have hq1 : Real.sqrt (A ^ 2 + Dmax ^ 2) ≤ A + Dmax := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg Dmax]
        have hq2 : B ≤ Real.sqrt (B ^ 2 + Dmax ^ 2) :=
          Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg Dmax))
        dsimp [A, B] at hq1 hq2 ⊢; linarith [Real.pi_le_four]
    have hQ : -localSigma P.b Dmax (1 / 2 - 1 / 256) ≤ Real.sqrt (localSigma P.b Dmax (1 / 2 - 1 / 256) ^ 2 + Dmax ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg Dmax])
    norm_num [normalRadius]; linarith
  obtain ⟨τStar, hτIcc, hfτ⟩ := intermediate_value_Icc (by norm_num : (5 / 16 : ℝ) ≤ 1 / 2 - 1 / 256)
    hf_cont.continuousOn ⟨hlo_lt.le, hhi_gt.le⟩
  have hτIoo : τStar ∈ Ioo (5 / 16 : ℝ) (1 / 2 - 1 / 256) :=
    ⟨lt_of_le_of_ne hτIcc.1 fun h => by rw [← h] at hfτ; linarith,
     lt_of_le_of_ne hτIcc.2 fun h => by rw [h] at hfτ; linarith⟩
  set r1Star := ThreeStageSmoothAtlas.collarRadius1 Dmax (localSigma P.b Dmax τStar)
  have hr1_lo : 255 / 2048 ≤ r1Star := by
    have hτs0 : 0 ≤ τStar := by linarith [hτIcc.1]
    have hτsh : τStar ≤ 1 / 2 := by linarith [hτIcc.2]
    have h1 := (collarRadii_local_bounds P.b hDpos.le (hDsmall.trans (by norm_num)) hτs0 hτsh).1
    norm_num [normalRadius] at h1; linarith
  have hr1_pos : 0 < r1Star := by linarith
  obtain ⟨h2l, h23, h31, _⟩ := profU_bounds P.r_pos P.D₀_pos P.D₀_le_r
  set uStar := profU3 P.r P.D₀ * (3 / 32) / r1Star
  have hu_pos : 0 < uStar := div_pos (mul_pos (by linarith) (by norm_num)) hr1_pos
  have hu_lt : uStar < 7 / 8 := by dsimp [uStar]; rw [div_lt_iff₀ hr1_pos]; nlinarith
  have hDu : collarDepthProf P.r P.D₀ uStar = Dmax :=
    collarDepthProf_const_of_le P.r_pos P.D₀_pos P.D₀_le_r (hu_lt.le.trans h2l.le)
  have hSu : collarScaleProf P.r P.D₀ uStar = uStar / profU3 P.r P.D₀ :=
    collarScaleProf_eq_of_le P.r_pos P.D₀_pos P.D₀_le_r hu_lt.le
  have hS1 : s1Prof P.r P.D₀ uStar τStar = uStar / profU3 P.r P.D₀ := by
    unfold s1Prof; rw [chi1_eq_zero (by linarith [hτIcc.1]), hSu]; ring
  have hS2 : s2Prof P.r P.D₀ uStar τStar = 1 := by unfold s2Prof; rw [chi2_eq_one hτIcc.1]; ring
  refine ⟨uStar, τStar, ⟨hu_pos, hu_lt⟩, hτIoo, ?_, ?_⟩
  · unfold localArcR1; rw [hS1, hDu]
    have hval : uStar / profU3 P.r P.D₀ * r1Star = 3 / 32 := by
      dsimp [uStar]; field_simp [hr1_pos.ne', (show profU3 P.r P.D₀ ≠ 0 by linarith)]
    rw [hval]; norm_num [Row34R3.witnessedRadius, normalRadius]
  · unfold localArcR2; rw [hS2, one_mul, hDu, hface]; exact hfτ

theorem collarCore_torus_unique {p₁ p₂ : S1 × S1} {z₁ z₂ : Plane}
    (h₁ : joinedTorus a p₁ = P.collarCore z₁) (h₂ : joinedTorus a p₂ = P.collarCore z₂) :
    p₁ = p₂ ∧ z₁ = z₂ := by
  have hloc_read : ∀ {p : S1 × S1} {z : Plane}, joinedTorus a p = P.collarCore z →
      ∃ (u τ : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) (1 / 2)),
        u = P.r / ‖z‖ ∧ τ = Int.fract (seamPhaseLift 0 z) ∧ P.r < ‖z‖ ∧
        localArcCoreMap P.b P.r P.D₀ (u, τ) =
          ((Row34R3.witnessedRadius * normalRadius) • (p.1 : ℂ), ThreeStageMeridian.faceRadius • (p.2 : ℂ)) := by
    intro p z hmeet
    obtain ⟨v, hv, hv1, hv2⟩ := inwardTorus_raw_read a Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds p
    have hv_eq : v.val = ((Row34R3.witnessedRadius * normalRadius) • (p.1 : ℂ), ThreeStageMeridian.faceRadius • (p.2 : ℂ)) := by
      have h1 := inwardTorus_raw_coordinates a Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds p
      have hstrict : unscaleGenerator v.val ∈ strictStrip := unscaleGenerator_strict v.val
        (by rw [hv1]; norm_num [Row34R3.witnessedRadius, normalRadius])
        (by rw [hv2]; norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius])
        (norm_pos_iff.mp (by rw [hv1]; norm_num [Row34R3.witnessedRadius, normalRadius]))
        (norm_pos_iff.mp (by rw [hv2]; norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius]))
      rw [hv, rawCoreStage_strict a v hstrict, coreRawRead_native, stripScaling_unscaleGenerator] at h1; exact h1
    have hgt : P.r < ‖z‖ := by
      rcases lt_trichotomy ‖z‖ P.r with hlt | heq | hgt
      · exfalso
        obtain ⟨q, hq⟩ := joinedCore_diskInterior_read_child a z hlt
        have hz_eq : (P.collarCore z).val = (joinedCore a z).val :=
          (P.collarCore_disk ⟨z, mem_closedBall_zero_iff.mpr hlt.le⟩).trans (joinTrack_disk a 1 ⟨z, mem_closedBall_zero_iff.mpr hlt.le⟩).symm
        have he := hq.symm.trans (hz_eq.symm.trans ((congrArg Subtype.val hmeet.symm).trans hv))
        have hn := SmoothStageLead.nodeBlock_eq_of_interior Q q.property (congrArg Subtype.val he)
        exact (by decide : (2 : ℕ) ≠ 1) (congrArg (fun t : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockSum Q => t.1.1) hn)
      · exfalso
        let uz : unitInterval := ⟨P.r / ‖z‖, div_nonneg P.r_pos.le (heq.symm ▸ P.r_pos.le), (div_le_one (heq.symm ▸ P.r_pos)).mpr heq.ge⟩
        let τz : unitInterval := ⟨Int.fract (seamPhaseLift 0 z), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
        obtain ⟨pz, hpz, hpz_int⟩ := P.collarCylRaw_interior_iff uz τz (div_pos P.r_pos (heq.symm ▸ P.r_pos))
        have hpeq : pz = FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2 ((BlockSpineConstruction.localCoordinates P.b).symm v) :=
          SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1
            (hpz.symm.trans ((P.collarCore_eq_cylRaw_fract 0 heq.ge).symm.trans ((congrArg Subtype.val hmeet.symm).trans hv)))
        have hv_int : FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2 ((BlockSpineConstruction.localCoordinates P.b).symm v) ∈
            ThreeStageSmoothAtlas.blockInterior (Q.sign 1 a.1) := by
          rw [localInclusion_interior_iff]
          change ‖(KinkyPlumbing.closedRealization P.b (by norm_num : normalRadius ≤ portRadius)
            ((KinkyPlumbing.closedPlumbingHomeomorph P.b (by norm_num : normalRadius ≤ portRadius)).symm v)).1‖ < normalRadius ∨ _
          rw [ThreeStageSmoothAtlas.realization_symm, hv1]; left; norm_num [Row34R3.witnessedRadius, normalRadius]
        have h1 : uz.val < 1 := hpz_int.mp (hpeq.symm ▸ hv_int)
        change P.r / ‖z‖ < 1 at h1; rw [heq, div_self P.r_pos.ne'] at h1; exact lt_irrefl 1 h1
      · exact hgt
    set u := P.r / ‖z‖; set τ := Int.fract (seamPhaseLift 0 z)
    have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨div_pos P.r_pos (P.r_pos.trans hgt), (div_lt_one (P.r_pos.trans hgt)).mpr hgt⟩
    have hτ0 : 0 ≤ τ := Int.fract_nonneg _; have hτ1 : τ < 1 := Int.fract_lt_one _
    let uI : unitInterval := ⟨u, hu.1.le, hu.2.le⟩; let τI : unitInterval := ⟨τ, hτ0, hτ1.le⟩
    have hcyl : P.collarCylRaw 1 uI τI = rawCoreStage a v :=
      (P.collarCore_eq_cylRaw_fract 0 hgt.le).symm.trans ((congrArg Subtype.val hmeet.symm).trans hv)
    have hv_lt1 : ‖(KinkyPlumbing.closedRealization P.b (by norm_num : normalRadius ≤ portRadius) ((BlockSpineConstruction.localCoordinates P.b).symm v)).1‖ < portRadius := by
      change ‖(KinkyPlumbing.closedRealization P.b _ ((KinkyPlumbing.closedPlumbingHomeomorph P.b _).symm v)).1‖ < portRadius
      rw [ThreeStageSmoothAtlas.realization_symm, hv1]; norm_num [Row34R3.witnessedRadius, normalRadius, portRadius]
    have hv_lt2 : ‖(KinkyPlumbing.closedRealization P.b (by norm_num : normalRadius ≤ portRadius) ((BlockSpineConstruction.localCoordinates P.b).symm v)).2‖ < portRadius := by
      change ‖(KinkyPlumbing.closedRealization P.b _ ((KinkyPlumbing.closedPlumbingHomeomorph P.b _).symm v)).2‖ < portRadius
      rw [ThreeStageSmoothAtlas.realization_symm, hv2]; norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius]
    have hnot_out : ¬ 1 / 2 ≤ τ := fun hge => by
      rw [P.collarCylRaw_eq_outside 1 uI τI hge] at hcyl
      exact cell_ne_lower (Q.sign 1 a.1) a.2 _ hv_lt1 hv_lt2 _ (SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1 hcyl).symm
    have hnot_cone : ∀ j : Bool, ¬ jSide j * (τ - jTau j) ≤ P.D₀ := fun j hle => by
      have h0 : 0 ≤ jSide j * (τ - jTau j) := by cases j <;> simp [jSide, jTau] <;> linarith [not_le.mp hnot_out]
      have hτc : |τ - jTau j| < P.η_cone := by
        have : |jSide j * (τ - jTau j)| < P.η_cone := by rw [abs_of_nonneg h0]; linarith [P.D₀_le_cone, P.D₀_pos]
        rwa [abs_mul, show |jSide j| = 1 by cases j <;> simp [jSide], one_mul] at this
      have hceq : P.collarCylRaw 1 uI τI = P.conePiece j 1 u τ zero_le_one le_rfl hu.1.le hu.2.le hτc := by
        cases j
        · exact P.collarCylRaw_eq_cone_false 1 uI τI (by simp [jTau, abs_of_nonneg hτ0] at hτc; exact hτc)
        · exact P.collarCylRaw_eq_cone_true 1 uI τI (by simp [jTau, abs_lt] at hτc; linarith) (not_le.mp hnot_out).le
      rw [hceq] at hcyl
      have h1 := SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1 hcyl
      have hDu := collarDepthProf_pos P.r_pos P.D₀_pos P.D₀_le_r hu.2
      have hdist_ge : 7 / 32 ≤ dist (jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
          (scaleNorm (P.sParam 1 u) (jPolarC P.b j (⟨τ, -P.dParam 1 u⟩, 0)))).1
          (center ((a.2, j) : Label (Q.kinkCount 1 a.1))) := by
        have hlo := P.jPolar_re_lower_tiny j hu.1 hu.2 h0 hle
        have hok := jPolarC_OK P.b j (P.hbox j) (P.jSrc_mem_of_cone j zero_le_one le_rfl hu.2.le hτc)
        have hPeq : jPolarC P.b j (⟨τ, -P.dParam 1 u⟩, 0) = jPolar P.b j (⟨τ, -collarDepthProf P.r P.D₀ u⟩, 0) := by
          rw [show P.dParam 1 u = collarDepthProf P.r P.D₀ u by unfold dParam; ring, jPolarC_of_neg P.b j (by simp [hDu])]
        rw [hPeq] at hok ⊢
        have hr : 0 < (jPolar P.b j (⟨τ, -collarDepthProf P.r P.D₀ u⟩, 0)).1.re := lt_trans (by norm_num [normalRadius]) hok.1
        change 7 / 32 ≤ dist (center ((a.2, j) : Label (Q.kinkCount 1 a.1)) +
          (jPolar P.b j (⟨τ, -collarDepthProf P.r P.D₀ u⟩, 0)).1.re • expI _) (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, ThreeStageSmoothAtlas.norm_expI, mul_one, Real.norm_of_nonneg hr.le]
        norm_num [portRadius] at hlo; linarith [P.D₀_le_small]
      rcases le_or_gt portRadius (dist (jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
          (scaleNorm (P.sParam 1 u) (jPolarC P.b j (⟨τ, -P.dParam 1 u⟩, 0)))).1
          (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))) with hd | hd
      · rw [cdisk_out _ _ _ hd] at h1
        exact cell_ne_lower (Q.sign 1 a.1) a.2 _ hv_lt1 hv_lt2 _ h1.symm
      · rw [cdisk_le _ _ _ hd.le] at h1
        have hp := congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph P.b _).symm.injective
          ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion (Q.sign 1 a.1) a.2).injective h1))
        dsimp only at hp
        cases j
        · have hn := congrArg (fun x : Ambient => ‖x.1‖) hp
          change ‖(jDisk P.b (center ((a.2, false) : Label (Q.kinkCount 1 a.1))) (scaleNorm (P.sParam 1 u) (jPolarC P.b false (⟨τ, -P.dParam 1 u⟩, 0)))).1 - center ((a.2, false) : Label (Q.kinkCount 1 a.1))‖ = ‖v.val.1‖ at hn
          rw [← dist_eq_norm, hv1] at hn; norm_num [Row34R3.witnessedRadius, normalRadius] at hn; linarith
        · have hn := congrArg (fun x : Ambient => ‖x.2‖) hp
          change ‖KinkyPlumbing.planeTwist P.b ((jDisk P.b (center ((a.2, true) : Label (Q.kinkCount 1 a.1))) (scaleNorm (P.sParam 1 u) (jPolarC P.b true (⟨τ, -P.dParam 1 u⟩, 0)))).1 - center ((a.2, true) : Label (Q.kinkCount 1 a.1)))‖ = ‖v.val.2‖ at hn
          rw [KinkyPlumbing.norm_planeTwist, ← dist_eq_norm, hv2] at hn; norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius] at hn; linarith
    have hτL : P.D₀ < τ := by have := hnot_cone false; simp [jSide, jTau] at this; exact this
    have hτR : τ < 1 / 2 - P.D₀ := by have := hnot_cone true; simp [jSide, jTau] at this; linarith
    have hloc_eq : P.collarCylRaw 1 uI τI = P.localPiece 1 u τ zero_le_one le_rfl hu.1.le hu.2.le ⟨hτ0, (not_le.mp hnot_out).le⟩ := by
      rcases lt_or_ge τ (P.η_cone / 2) with h1 | h1
      · rw [P.collarCylRaw_eq_cone_false 1 uI τI (by linarith [P.η_cone_pos])]
        exact P.conePiece_eq_localPiece false zero_le_one le_rfl hu.1.le hu.2.le ⟨hτ0, (not_le.mp hnot_out).le⟩ _
          (by simp only [jSide, jTau, Bool.false_eq_true, ite_false, one_mul, sub_zero]; linarith [P.D₀_pos])
          (by simp only [jSide, jTau, Bool.false_eq_true, ite_false, one_mul, sub_zero]; linarith [(P.dParam_bounds zero_le_one le_rfl hu.2.le).2])
      · rcases le_or_gt τ (1 / 2 - P.η_cone / 2) with h2 | h2
        · exact P.collarCylRaw_eq_local 1 uI τI h1 h2
        · rw [P.collarCylRaw_eq_cone_true 1 uI τI (by linarith [P.η_cone_pos]) (not_le.mp hnot_out).le]
          exact P.conePiece_eq_localPiece true zero_le_one le_rfl hu.1.le hu.2.le ⟨hτ0, (not_le.mp hnot_out).le⟩ _
            (by simp only [jSide, jTau, ite_true]; linarith [P.D₀_pos])
            (by simp only [jSide, jTau, ite_true]; linarith [(P.dParam_bounds zero_le_one le_rfl hu.2.le).2])
    rw [hloc_eq] at hcyl
    have hloc_val : localArcScaled P.b (P.s1Param 1 u τ) (P.s2Param 1 u τ) (P.dParam 1 u) τ = v.val :=
      congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph P.b _).symm.injective
        ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion (Q.sign 1 a.1) a.2).injective (SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1 hcyl)))
    have hcm : localArcScaled P.b (P.s1Param 1 u τ) (P.s2Param 1 u τ) (P.dParam 1 u) τ = localArcCoreMap P.b P.r P.D₀ (u, τ) := by
      unfold localArcCoreMap s1Param s2Param sParam dParam s1Prof s2Prof; simp
    exact ⟨u, τ, hu, ⟨hτ0, (not_le.mp hnot_out).le⟩, rfl, rfl, hgt, hcm.symm.trans (hloc_val.trans hv_eq)⟩
  obtain ⟨u₁, τ₁, hu1, hτ1, hu1e, hτ1e, hg1, hcm1⟩ := hloc_read h₁
  obtain ⟨u₂, τ₂, hu2, hτ2, hu2e, hτ2e, hg2, hcm2⟩ := hloc_read h₂
  have hn1 := localArcCoreMap_norms P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) hu1.1.le hu1.2.le hτ1.1 hτ1.2
  have hn2 := localArcCoreMap_norms P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) hu2.1.le hu2.2.le hτ2.1 hτ2.2
  have hR_val : ∀ (p : S1 × S1),
      ‖((Row34R3.witnessedRadius * normalRadius) • (p.1 : ℂ))‖ = Row34R3.witnessedRadius * normalRadius ∧
      ‖(ThreeStageMeridian.faceRadius • (p.2 : ℂ))‖ = ThreeStageMeridian.faceRadius := fun p => by
    constructor
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num [Row34R3.witnessedRadius, normalRadius]), mem_sphere_zero_iff_norm.mp p.1.property, mul_one]
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius]), mem_sphere_zero_iff_norm.mp p.2.property, mul_one]
  have hReq : (localArcR1 P.b P.r P.D₀ u₁ τ₁, localArcR2 P.b P.r P.D₀ u₁ τ₁) =
      (localArcR1 P.b P.r P.D₀ u₂ τ₂, localArcR2 P.b P.r P.D₀ u₂ τ₂) := by
    refine Prod.ext ?_ ?_
    · calc localArcR1 P.b P.r P.D₀ u₁ τ₁ = ‖(localArcCoreMap P.b P.r P.D₀ (u₁, τ₁)).1‖ := hn1.1.symm
        _ = Row34R3.witnessedRadius * normalRadius := by rw [hcm1]; exact (hR_val p₁).1
        _ = ‖(localArcCoreMap P.b P.r P.D₀ (u₂, τ₂)).1‖ := by rw [hcm2]; exact (hR_val p₂).1.symm
        _ = localArcR1 P.b P.r P.D₀ u₂ τ₂ := hn2.1
    · calc localArcR2 P.b P.r P.D₀ u₁ τ₁ = ‖(localArcCoreMap P.b P.r P.D₀ (u₁, τ₁)).2‖ := hn1.2.symm
        _ = ThreeStageMeridian.faceRadius := by rw [hcm1]; exact (hR_val p₁).2
        _ = ‖(localArcCoreMap P.b P.r P.D₀ (u₂, τ₂)).2‖ := by rw [hcm2]; exact (hR_val p₂).2.symm
        _ = localArcR2 P.b P.r P.D₀ u₂ τ₂ := hn2.2
  have hpair := localArcRadii_inj P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b)
    (x₁ := (u₁, τ₁)) (x₂ := (u₂, τ₂)) ⟨hu1, hτ1⟩ ⟨hu2, hτ2⟩ hReq
  have hu_eq : u₁ = u₂ := congrArg Prod.fst hpair; have hτ_eq : τ₁ = τ₂ := congrArg Prod.snd hpair
  have hz_eq : z₁ = z₂ := by
    have hnorm : ‖z₁‖ = ‖z₂‖ := by
      have h1 : P.r / ‖z₁‖ = P.r / ‖z₂‖ := hu1e.symm.trans (hu_eq.trans hu2e)
      have hnx := (P.r_pos.trans hg1).ne'; have hny := (P.r_pos.trans hg2).ne'
      field_simp [P.r_pos.ne', hnx, hny] at h1; exact h1.symm
    have heArg : ∀ z : Plane, eArg (Int.fract (seamPhaseLift 0 z)) = eArg (seamPhaseLift 0 z) := fun z => by
      unfold eArg; rw [show 2 * Real.pi * Int.fract (seamPhaseLift 0 z) =
        2 * Real.pi * seamPhaseLift 0 z + (-(⌊seamPhaseLift 0 z⌋ : ℤ) : ℤ) * (2 * Real.pi) by rw [Int.fract]; push_cast; ring,
        Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    calc z₁ = ‖z₁‖ • eArg (seamPhaseLift 0 z₁) := (seamPhaseLift_reconstruct 0 z₁).symm
      _ = ‖z₂‖ • eArg τ₁ := by rw [hnorm, ← heArg, hτ1e]
      _ = ‖z₂‖ • eArg τ₂ := by rw [hτ_eq]
      _ = ‖z₂‖ • eArg (seamPhaseLift 0 z₂) := by rw [hτ2e, heArg]
      _ = z₂ := seamPhaseLift_reconstruct 0 z₂
  refine ⟨?_, hz_eq⟩
  have hvp : ((Row34R3.witnessedRadius * normalRadius) • (p₁.1 : ℂ), ThreeStageMeridian.faceRadius • (p₁.2 : ℂ)) =
      ((Row34R3.witnessedRadius * normalRadius) • (p₂.1 : ℂ), ThreeStageMeridian.faceRadius • (p₂.2 : ℂ)) := by
    rw [← hcm1, hu_eq, hτ_eq, hcm2]
  exact Prod.ext (Subtype.ext (smul_right_injective ℂ (by norm_num [Row34R3.witnessedRadius, normalRadius] : Row34R3.witnessedRadius * normalRadius ≠ 0) (congrArg Prod.fst hvp)))
    (Subtype.ext (smul_right_injective ℂ (by norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius] : ThreeStageMeridian.faceRadius ≠ 0) (congrArg Prod.snd hvp)))

end CollarPortParams
end Poincare4D.A9Y
