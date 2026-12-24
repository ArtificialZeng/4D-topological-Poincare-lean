import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_01B_SlabSepGlobalPlan4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_17_BumpedLongitudeEntry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Sub2.5 Concrete Case-A `ChildA` Gluing — Module 02A1: `θ`-Angle Proximity & Vertical `τ`-Slab Shell Exclusion
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A1_ThetaProxAndShellSep4D`)

Establishes:
1. Elementary MVT `sin`-separation bound `|a - b| ≤ 2 * |sin a - sin b|` on `[-1/4, 1/4]`.
2. Compactness collar radius `sub25ChildAGlue_exists_theta_prox_radius` giving simultaneous
   fixed-band membership (`|torusThickInvV (tr.H q) 1| < 1/4`) and `θ`-angle proximity
   `|(torusThickInvTheta (tr.H q)) 1 + sin ((1/8) * (snd q) 0)| < η_θ` near `‖fst q‖ = 1`.
3. `sub25ChildAGlue_verticalSlab_clear_shell`: every point of the vertical `τ`-slab in `G.C y_opp`
   outside the own raw shell clears EVERY wide shell `cdxUltra25_widePlanTEnd W.old p' sgn'`
   (both `p' = p` and `p' ≠ p`, on both same and foreign Stage-1 tori!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

lemma sub25ChildAGlue_abs_sub_le_two_abs_sin_sub {a b : ℝ}
    (ha : |a| ≤ 1 / 4) (hb : |b| ≤ 1 / 4) :
    |a - b| ≤ 2 * |Real.sin a - Real.sin b| := by
  have hcos_ge : ∀ c : ℝ, |c| ≤ 1 / 4 → (1 / 2 : ℝ) ≤ Real.cos c := fun c hc => by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hlt : |c| ≤ Real.pi / 3 := by linarith
    have hmem1 : |c| ∈ Set.Icc (0 : ℝ) Real.pi := ⟨abs_nonneg c, by linarith⟩
    have hmem2 : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
    have hanti := Real.strictAntiOn_cos.antitoneOn hmem1 hmem2 hlt
    rw [Real.cos_abs, Real.cos_pi_div_three] at hanti
    exact hanti
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, ⟨hca, hcb⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope Real.sin Real.cos hab
        (fun x _ => Real.continuous_sin.continuousWithinAt)
        (fun x _ => Real.hasDerivAt_sin x)
    have hc : |c| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp hb).2]⟩
    have hcc := hcos_ge c hc
    have hpos : 0 < b - a := by linarith
    have heq : Real.sin b - Real.sin a = Real.cos c * (b - a) := ((eq_div_iff hpos.ne').mp hslope).symm
    have hs_nn : 0 ≤ Real.sin b - Real.sin a := by rw [heq]; positivity
    rw [abs_sub_comm a b, abs_sub_comm (Real.sin a) (Real.sin b), abs_of_pos hpos, abs_of_nonneg hs_nn, heq]
    nlinarith
  · simp
  · obtain ⟨c, ⟨hcb, hca⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope Real.sin Real.cos hba
        (fun x _ => Real.continuous_sin.continuousWithinAt)
        (fun x _ => Real.hasDerivAt_sin x)
    have hc : |c| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [(abs_le.mp hb).1], by linarith [(abs_le.mp ha).2]⟩
    have hcc := hcos_ge c hc
    have hpos : 0 < a - b := by linarith
    have heq : Real.sin a - Real.sin b = Real.cos c * (a - b) := ((eq_div_iff hpos.ne').mp hslope).symm
    have hs_nn : 0 ≤ Real.sin a - Real.sin b := by rw [heq]; positivity
    rw [abs_of_pos hpos, abs_of_nonneg hs_nn, heq]
    nlinarith

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- For a B-side collar transition `tr`, choose `r_θ ∈ [r_lo, 1)` such that every `q` with
`r_θ < ‖fst q‖ ≤ 1, ‖snd q‖ ≤ 1` lies in `tr.W_col`, stays in the fixed twist band
`|torusThickInvV (tr.H q) 1| < 1/4`, and satisfies `|(torusThickInvTheta (tr.H q)) 1 + sin((1/8) * (snd q) 0)| < η_θ`. -/
theorem sub25ChildAGlue_exists_theta_prox_radius
    {T : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} (tr : S2BCollarTransition T V_inj C true)
    {r_lo η_θ : ℝ} (hr0 : 1 / 2 ≤ r_lo) (hr1 : r_lo < 1) (hη0 : 0 < η_θ) :
    ∃ r_θ : ℝ, r_lo ≤ r_θ ∧ r_θ < 1 ∧
      ∀ q : Euc4, r_θ < ‖euc4FstCLM q‖ → ‖euc4FstCLM q‖ ≤ 1 → ‖euc4SndCLM q‖ ≤ 1 →
        q ∈ tr.W_col ∧
        |torusThickInvV (tr.H q) 1| < 1 / 4 ∧
        |(torusThickInvTheta (tr.H q)) 1 + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| < η_θ := by
  let fV : Euc4 → ℝ := fun q => |torusThickInvV (tr.H q) 1|
  let fθ : Euc4 → ℝ := fun q => |(torusThickInvTheta (tr.H q)) 1 + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)|
  have hV_cd : ContDiffOn ℝ ∞ (fun q => torusThickInvV (tr.H q)) tr.W_col :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp
      tr.hH_cd (fun q hq => tr.hV_sub_dom (tr.hH_mapsTo hq))
  have hΘ_cd : ContDiffOn ℝ ∞ (fun q => torusThickInvTheta (tr.H q)) tr.W_col :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).comp
      tr.hH_cd (fun q hq => tr.hV_sub_dom (tr.hH_mapsTo hq))
  have hfV : ContinuousOn fV tr.W_col :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hV_cd.continuousOn).abs
  have hfθ : ContinuousOn fθ tr.W_col :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hΘ_cd.continuousOn).add
      (Real.continuous_sin.comp (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous))).continuousOn).abs
  let U : Set Euc4 := (tr.W_col ∩ fV ⁻¹' Set.Iio (1 / 4)) ∩ fθ ⁻¹' Set.Iio η_θ
  have hUo : IsOpen U :=
    (hfθ.mono inter_subset_left).isOpen_inter_preimage
      (hfV.isOpen_inter_preimage tr.hW_open isOpen_Iio) isOpen_Iio
  have hSub : s2bAttachingCompact ⊆ U := by
    intro q hq
    have hq' : ‖euc4FstCLM q‖ = 1 ∧ ‖euc4SndCLM q‖ ≤ 1 := hq
    let p : attachingRegion :=
      ⟨(⟨euc4FstCLM q, mem_closedBall_zero_iff.mpr hq'.1.le⟩,
        ⟨euc4SndCLM q, mem_closedBall_zero_iff.mpr hq'.2⟩),
        mem_sphere_zero_iff_norm.mpr hq'.1⟩
    have hqp : handleToEuc4 p.1 = q := euc2ProdToEuc4_euc4ToEuc2Prod q
    have hHp : tr.H q = torusBasisBMap p := by rw [← hqp, tr.hH_att p]; rfl
    refine ⟨⟨tr.hAtt_sub hq, ?_⟩, ?_⟩
    · change |torusThickInvV (tr.H q) 1| < 1 / 4
      rw [hHp]; exact (cdxUltra25_basisB_normal_small p).trans_lt (by norm_num)
    · change |(torusThickInvTheta (tr.H q)) 1 + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| < η_θ
      rw [hHp]
      have hΘ_eq : torusThickInvTheta (torusBasisBMap p) =
          rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 := by
        unfold torusBasisBMap
        exact (torusThickInv_leftInverse
          (by rw [norm_rotAngle2D, norm_torusAntiE0])
          (mem_sphere_zero_iff_norm.mp p.2)
          (by rw [norm_rotAngle2D, norm_torusAntiE0])).1
      rw [hΘ_eq, rotAngle2D_torusAntiE0]
      change |(-Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)) + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| < η_θ
      simpa using hη0
  obtain ⟨d, hd0, hd_sub⟩ := s2bAttachingCompact_isCompact.exists_thickening_subset_open hUo hSub
  let r_θ : ℝ := max r_lo (1 - d / 2)
  refine ⟨r_θ, le_max_left _ _, max_lt hr1 (by linarith), fun q hq0 hq1 hq2 => ?_⟩
  let u := euc4FstCLM q
  let v := euc4SndCLM q
  have hu0 : 0 < ‖u‖ := lt_trans (lt_of_lt_of_le (by norm_num) (hr0.trans (le_max_left _ _))) hq0
  let q1 := euc2ProdToEuc4 (‖u‖⁻¹ • u, v)
  have hq1_att : q1 ∈ s2bAttachingCompact := by
    change ‖(euc4ToEuc2Prod q1).1‖ = 1 ∧ ‖(euc4ToEuc2Prod q1).2‖ ≤ 1
    dsimp only [q1]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le),
      inv_mul_cancel₀ hu0.ne']
    exact ⟨rfl, hq2⟩
  have hqU : q ∈ U := by
    apply hd_sub
    refine Metric.mem_thickening_iff.mpr ⟨q1, hq1_att, ?_⟩
    rw [dist_eq_norm, ← euc2ProdToEuc4_euc4ToEuc2Prod q]
    have hdist := norm_euc2ProdToEuc4_sub_le u v (‖u‖⁻¹ • u) v
    have hn : ‖u - ‖u‖⁻¹ • u‖ = 1 - ‖u‖ := by
      rw [show u - ‖u‖⁻¹ • u = (1 - ‖u‖⁻¹) • u by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hu0).mpr hq1)),
        neg_sub, sub_mul, inv_mul_cancel₀ hu0.ne', one_mul]
    rw [hn, sub_self, norm_zero, add_zero] at hdist
    have hgt : 1 - d / 2 < ‖u‖ := (le_max_right r_lo (1 - d / 2)).trans_lt hq0
    exact hdist.trans_lt (by linarith)
  exact ⟨hqU.1.1, hqU.1.2, hqU.2⟩

variable {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Vertical `τ`-Slab Wide-Shell Exclusion (`sub25ChildAGlue_verticalSlab_clear_shell`)**:
In the fixed band and `θ`-proximity collar of `G.C y_opp`, any point `q` inside `p`'s vertical
`τ`-slab `|(snd q) 0 - 8 * τ_star p| < τ_min y` outside `p`'s own raw shell misses EVERY wide
shell `cdxUltra25_widePlanTEnd W.old p' sgn' '' swarmFullThickTorus4D`! -/
theorem sub25ChildAGlue_verticalSlab_clear_shell
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
    (hSlab : Sub25ChildAGlueSlabSepProps W.old)
    (hCaseA : ∀ q : S2BPuncIdx Sel, (Sel.partner q.1 q.2).1.2.1.isRight = false)
    (hEps_tau : ∀ q : S2BPuncIdx Sel, W.old.ε_s q < sub25ChildAGlue_tauMin Sel (Sel.partner q.1 q.2).1 / 2)
    (hWideV : ∀ (q : S2BPuncIdx Sel) (sgn : Bool),
      cdxUltra25_widePinchedA (W.old.τ_star q) (W.old.φ_star q) (W.old.s_star q)
        (W.old.ε_s q) (W.old.ε_t0 q) (W.old.ε_t1 q) sgn '' swarmFullThickTorus4D ⊆
        V.V_inj (s2bParBranchTorusIdx (Sel.partner q.1 q.2).1))
    (p : S2BPuncIdx Sel) (sgn_p : Bool)
    (tr : S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.1)
      (V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1))
      (G.C (s2bOppBranch (Sel.partner p.1 p.2).1)) true)
    (q : Euc4) (hq_W : q ∈ tr.W_col)
    (hq_fb : |torusThickInvV (tr.H q) 1| ≤ 1 / 4)
    (hq_θ : |(torusThickInvTheta (tr.H q)) 1 + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| <
      sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 32)
    (hq_snd : ‖euc4SndCLM q‖ < 15 / 16)
    (hq_slab : |(euc4SndCLM q) 0 - 8 * W.old.τ_star p| < sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1)
    (hq_notOwn : tr.H q ∉
      s2bShellPinched false (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
        (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) sgn_p '' swarmFullThickTorus4D)
    (p' : S2BPuncIdx Sel) (sgn' : Bool) (hOwn : p' = p → sgn' = sgn_p) :
    (G.C (s2bOppBranch (Sel.partner p.1 p.2).1)).disc.extMap q ∉
      cdxUltra25_widePlanTEnd W.old p' sgn' '' swarmFullThickTorus4D := by
  let y := (Sel.partner p.1 p.2).1
  let y' := (Sel.partner p'.1 p'.2).1
  let t_y := s2bParBranchTorusIdx y
  let t' := s2bParBranchTorusIdx y'
  rintro ⟨u, hu, hEq⟩
  have hGH : (G.C (s2bOppBranch y)).disc.extMap q = (S1.t t_y.1).torusMap t_y.2.1 (tr.H q) :=
    (tr.hGH q hq_W).symm
  rw [hGH] at hEq
  let v' : Euc4 := cdxUltra25_widePinchedA (W.old.τ_star p') (W.old.φ_star p') (W.old.s_star p')
    (W.old.ε_s p') (W.old.ε_t0 p') (W.old.ε_t1 p') sgn' u
  have hv'_V : v' ∈ V.V_inj t' := hWideV p' sgn' ⟨u, hu, rfl⟩
  have htr_V : tr.H q ∈ V.V_inj t_y := tr.hV_sub_inj (tr.hH_mapsTo hq_W)
  by_cases ht : t' = t_y
  · have hv'_Vy : v' ∈ V.V_inj t_y := ht ▸ hv'_V
    have hEq_tor : (S1.t t_y.1).torusMap t_y.2.1 v' = (S1.t t_y.1).torusMap t_y.2.1 (tr.H q) := by
      have hcongr : ∀ a b : SwarmV5.SwarmStage1ParPunctureIdx S1, a = b →
          (S1.t a.1).torusMap a.2.1 v' = (S1.t b.1).torusMap b.2.1 v' := fun _ _ h => by subst h; rfl
      exact (hcongr t' t_y ht).symm.trans hEq
    have hEq_z : tr.H q = v' := (V.hVinj_inj t_y hv'_Vy htr_V hEq_tor).symm
    have hInWide : tr.H q ∈
        cdxUltra25_widePinchedA (W.old.τ_star p') (W.old.φ_star p') (W.old.s_star p')
          (W.old.ε_s p') (W.old.ε_t0 p') (W.old.ε_t1 p') sgn' '' swarmFullThickTorus4D :=
      ⟨u, hu, hEq_z.symm⟩
    have hInOld : tr.H q ∈
        s2bShellPinched false (W.old.τ_star p') (W.old.φ_star p') (W.old.s_star p')
          (W.old.ε_s p') (W.old.ε_t0 p') (W.old.ε_t1 p') sgn' '' swarmFullThickTorus4D :=
      ((cdx25p1_bumped_image_mem_iff_of_fixedBand _ _ _ _ _ _ _ _ _ hq_fb).2).mp hInWide
    by_cases hp' : p' = p
    · subst hp'
      rw [hOwn rfl] at hInOld
      exact hq_notOwn hInOld
    · have hy_eq : y' = y := by
        have h1 := s2b_eq_branchOfTor_of_torusIdx (y := y') (t := t_y) ht
        have h2 := s2b_eq_branchOfTor_of_torusIdx (y := y) (t := t_y) rfl
        rw [hCaseA p'] at h1; rw [hCaseA p] at h2
        exact h1.trans h2.symm
      rw [s2bShellPinched_image_fullThick] at hInOld
      obtain ⟨w, hw, hwEq⟩ := hInOld
      have hw_open := s2b_fullThick_sub_openDom hw
      set ang' : ℝ := W.old.τ_star p' + W.old.ε_t1 p' * (tgReflY2D (!sgn') (torusThickInvV w)) 1
      have hΘ_tr : torusThickInvTheta (tr.H q) = rotAngle2D ang' torusAntiE0 := by
        rw [← hwEq]
        unfold s2bShellMid
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hvb := s2b_shellMid_v_bounds (W.old.hp_params p') sgn' hw_open
        set r' := 1 + W.old.ε_s p' + W.old.ε_t0 p' * (tgReflY2D (!sgn') (torusThickInvV w)) 0
        have hr'_pos : 0 < r' := by linarith [hvb.1]
        have hv_norm : ‖r' • rotAngle2D (W.old.s_star p') (torusThickInvPhi w)‖ = r' := by
          rw [norm_smul, Real.norm_of_nonneg hr'_pos.le, norm_rotAngle2D,
            (s2b_torusThickInv_unit hw_open.1).2, mul_one]
        have hv0 : |(r' • rotAngle2D (W.old.s_star p') (torusThickInvPhi w)) 0| < 2 := by
          have h1 := PiLp.norm_apply_le (r' • rotAngle2D (W.old.s_star p') (torusThickInvPhi w)) (0 : Fin 2)
          rw [Real.norm_eq_abs, hv_norm] at h1; linarith [hvb.2.2.1]
        have hv1 : |(r' • rotAngle2D (W.old.s_star p') (torusThickInvPhi w)) 1| < 2 := by
          have h1 := PiLp.norm_apply_le (r' • rotAngle2D (W.old.s_star p') (torusThickInvPhi w)) (1 : Fin 2)
          rw [Real.norm_eq_abs, hv_norm] at h1; linarith [hvb.2.2.1]
        exact (torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
          (by rw [norm_rotAngle2D, norm_neg, (s2b_torusThickInv_unit hw_open.1).1]) hv0 hv1).1
      rw [hΘ_tr, rotAngle2D_torusAntiE0] at hq_θ
      change |(-Real.sin ang') + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| < sub25ChildAGlue_tauMin Sel y / 32 at hq_θ
      rw [show -Real.sin ang' + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0) =
          Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0) - Real.sin ang' by ring] at hq_θ
      have ha_bd : |(1 / 8 : ℝ) * (euc4SndCLM q) 0| ≤ 1 / 4 := by
        have h0 : |(euc4SndCLM q) 0| ≤ 15 / 16 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM q) 0).trans hq_snd.le)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
      have hw1_le : |(tgReflY2D (!sgn') (torusThickInvV w)) 1| ≤ 1 := by
        have : |(tgReflY2D (!sgn') (torusThickInvV w)) 1| = |(torusThickInvV w) 1| := by
          cases sgn' <;> simp [tgReflY2D]
        rw [this]; exact (s2b_fullThick_v_le_one hw).2
      have hb_bd : |ang'| ≤ 1 / 4 := by
        have hhp := W.old.hp_params p'
        have h1 := abs_add_le (W.old.τ_star p') (W.old.ε_t1 p' * (tgReflY2D (!sgn') (torusThickInvV w)) 1)
        rw [abs_mul, abs_of_pos hhp.hεt1_pos] at h1
        have hτ' := hSlab.hτ_tight p'
        have hε1 : W.old.ε_t1 p' ≤ 1 / 1024 := by linarith [hhp.hεt1_le, hhp.hεs_le]
        nlinarith [h1, hτ', hε1, hw1_le, hhp.hεt1_pos]
      have hmvt := sub25ChildAGlue_abs_sub_le_two_abs_sin_sub ha_bd hb_bd
      have hang_lt : |(1 / 8 : ℝ) * (euc4SndCLM q) 0 - ang'| < sub25ChildAGlue_tauMin Sel y / 16 := by
        linarith only [hmvt, hq_θ]
      have hεt1'_lt : 8 * W.old.ε_t1 p' < sub25ChildAGlue_tauMin Sel y / 4 := by
        have hhp := W.old.hp_params p'
        have h1 : W.old.ε_s p' < sub25ChildAGlue_tauMin Sel y / 2 := by
          have h : W.old.ε_s p' < sub25ChildAGlue_tauMin Sel y' / 2 := hEps_tau p'
          rwa [hy_eq] at h
        linarith only [hhp.hεt1_le, h1]
      have hdiff_p' : |(euc4SndCLM q) 0 - 8 * W.old.τ_star p'| < (3 / 4 : ℝ) * sub25ChildAGlue_tauMin Sel y := by
        have h8 : |(euc4SndCLM q) 0 - 8 * ang'| < sub25ChildAGlue_tauMin Sel y / 2 := by
          have heq : (euc4SndCLM q) 0 - 8 * ang' = 8 * ((1 / 8 : ℝ) * (euc4SndCLM q) 0 - ang') := by ring
          rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hang_lt]
        have htri : |(euc4SndCLM q) 0 - 8 * W.old.τ_star p'| ≤
            |(euc4SndCLM q) 0 - 8 * ang'| + |8 * ang' - 8 * W.old.τ_star p'| := by
          have := abs_add_le ((euc4SndCLM q) 0 - 8 * ang') (8 * ang' - 8 * W.old.τ_star p')
          rwa [sub_add_sub_cancel] at this
        have hpart2 : |8 * ang' - 8 * W.old.τ_star p'| ≤ 8 * W.old.ε_t1 p' := by
          have heq : 8 * ang' - 8 * W.old.τ_star p' =
              (8 * W.old.ε_t1 p') * (tgReflY2D (!sgn') (torusThickInvV w)) 1 := by
            dsimp only [ang']; ring
          rw [heq, abs_mul, abs_of_pos (by have := (W.old.hp_params p').hεt1_pos; positivity)]
          nlinarith only [hw1_le, (W.old.hp_params p').hεt1_pos]
        linarith only [htri, h8, hpart2, hεt1'_lt]
      have hsep := hSlab.hτ_sep p p' hy_eq.symm (Ne.symm hp')
      have htri8 : |8 * W.old.τ_star p - 8 * W.old.τ_star p'| ≤
          |(euc4SndCLM q) 0 - 8 * W.old.τ_star p| + |(euc4SndCLM q) 0 - 8 * W.old.τ_star p'| := by
        have := abs_add_le (8 * W.old.τ_star p - (euc4SndCLM q) 0) ((euc4SndCLM q) 0 - 8 * W.old.τ_star p')
        rw [sub_add_sub_cancel, abs_sub_comm (8 * W.old.τ_star p) ((euc4SndCLM q) 0)] at this
        exact this
      have h8sep : 4 * sub25ChildAGlue_tauMin Sel y < |8 * W.old.τ_star p - 8 * W.old.τ_star p'| := by
        rw [show 8 * W.old.τ_star p - 8 * W.old.τ_star p' = 8 * (W.old.τ_star p - W.old.τ_star p') by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith only [hsep]
      linarith only [htri8, h8sep, hq_slab, hdiff_p', (sub25ChildAGlue_tauMin_bounds Sel y).1]
  · have h1 : (S1.t t'.1).torusMap t'.2.1 v' ∈ V.U_tor t' := V.hVinj_Utor t' ⟨v', hv'_V, rfl⟩
    have h2 : (S1.t t_y.1).torusMap t_y.2.1 (tr.H q) ∈ V.U_tor t_y := V.hVinj_Utor t_y ⟨tr.H q, htr_V, rfl⟩
    rw [← hEq] at h2
    exact Set.disjoint_left.mp (V.hUtor_pw ht) h1 h2

#print axioms Poincare4DModern.Core.sub25ChildAGlue_abs_sub_le_two_abs_sin_sub
#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_theta_prox_radius
#print axioms Poincare4DModern.Core.sub25ChildAGlue_verticalSlab_clear_shell

end Poincare4DModern.Core
