import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2B_PartnerPreAndGlobalShells4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Refine the concrete global shell plan by an arbitrary positive,
torus-indexed normal-expansion ceiling. Preserve all original Plan fields and
expose the stronger tilt and radial separation already chosen by the finite
halving construction. The additional tight angular bounds, already present inside the construction,
are now also exported for the actual selected longitude cap entry. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 3000000 in
theorem cdxUltra25_exists_globalShellPlan_small_tight
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    {ρ_B : Qv.Q.S.κ → ℝ} (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (a : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (ha : ∀ t, 0 < a t) :
    ∃ Plan : S2BGlobalShellPlan (stage4TwoRoundEta_v4 η_fill) Qv hLift S1 sep G Sel V ρ_B,
      (∀ p, Plan.ε_s p < a (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) ∧
      (∀ p, |Plan.τ_star p| + (5/4 : ℝ)*Plan.ε_t1 p ≤ 1/16) ∧
      (∀ p q, p ≠ q →
        s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = s2bParBranchTorusIdx (Sel.partner q.1 q.2).1 →
        Plan.ε_t0 p + Plan.ε_t0 q < |Plan.ε_s p - Plan.ε_s q|) ∧
      (∀ p, 0 < Plan.τ_star p ∧ |Plan.τ_star p| ≤ 1/32 ∧
        |Plan.φ_star p| ≤ 1/64 ∧ |Plan.s_star p| ≤ 1/64) := by
  classical
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let TorIdx := SwarmV5.SwarmStage1ParPunctureIdx S1
  -- Stage A.0: Collar transitions `tr y` for every branch `y : Idx`.
  have htr_ex (y : Idx) := s2b_exists_parBranch_collarTransition G V y
  let tr : ∀ y : Idx, S2BCollarTransition ((S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1)
      (V.V_inj (s2bParBranchTorusIdx y)) (G.C y) y.2.1.isRight :=
    fun y => Classical.choice (htr_ex y)
  -- Stage A.1: Per-cap enumeration of incoming punctures `InPunc y` and 2D multi-ray strips `H_y`.
  let inPuncFin (y : Idx) : Finset (S2BPuncIdx Sel) := (s2b_inPunc_finite Sel y).toFinset
  let mY (y : Idx) : ℕ := (inPuncFin y).card
  let eY (y : Idx) : Fin (mY y) ≃ {p : S2BPuncIdx Sel // (Sel.partner p.1 p.2).1 = y} :=
    ((inPuncFin y).equivFin.symm).trans
      (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset (s2b_inPunc_finite Sel y))
  let ptsY (y : Idx) : Finset ClosedD2 :=
    Sel.P y ∪ (inPuncFin y).image fun p => (Sel.partner p.1 p.2).2
  let maxNormY (y : Idx) : ℝ :=
    if hne : (ptsY y).Nonempty then (ptsY y).sup' hne (fun u => ‖(u : Euc 2)‖) else 0
  have hmaxNorm_lt (y : Idx) : maxNormY y < G.r_col y := by
    dsimp only [maxNormY]
    split_ifs with hne
    · rw [Finset.sup'_lt_iff]; intro u hu
      rcases Finset.mem_union.mp hu with huP | huV
      · exact Sel.P_lt_rcol y u huP
      · rcases Finset.mem_image.mp huV with ⟨p, hp, rfl⟩
        have hpy : (Sel.partner p.1 p.2).1 = y := (s2b_inPunc_finite Sel y).mem_toFinset.mp hp
        have hlt := Sel.partner_lt_rcol p.1 p.2; rwa [hpy] at hlt
    · linarith only [(G.hr_col y).1]
  have hnorm_le_max (y : Idx) {u : ClosedD2} (hu : u ∈ ptsY y) : ‖(u : Euc 2)‖ ≤ maxNormY y := by
    dsimp only [maxNormY]
    have hne : (ptsY y).Nonempty := ⟨u, hu⟩
    rw [dite_eq_left hne]; exact Finset.le_sup' (fun w : ClosedD2 => ‖(w : Euc 2)‖) hu
  let r_lo (y : Idx) : ℝ := (max (1 / 2) (maxNormY y) + 1) / 2
  let r_1 (y : Idx) : ℝ := (r_lo y + 1) / 2
  have hmax_lt1 (y : Idx) : max (1 / 2) (maxNormY y) < 1 :=
    max_lt (by norm_num) ((hmaxNorm_lt y).trans (G.hr_col y).2)
  have hrlo_ge (y : Idx) : 1 / 2 ≤ r_lo y := by
    dsimp only [r_lo]; linarith only [le_max_left (1 / 2 : ℝ) (maxNormY y), hmax_lt1 y]
  have hrlo_gt_max (y : Idx) : maxNormY y < r_lo y := by
    dsimp only [r_lo]; linarith only [le_max_right (1 / 2 : ℝ) (maxNormY y), hmax_lt1 y]
  have hrlo_lt1 (y : Idx) : r_lo y < 1 := by
    dsimp only [r_lo]; linarith only [hmax_lt1 y]
  have hrlo_lt_r1 (y : Idx) : r_lo y < r_1 y := by
    dsimp only [r_1]; linarith only [hrlo_lt1 y]
  have hr1_lt1 (y : Idx) : r_1 y < 1 := by
    dsimp only [r_1]; linarith only [hrlo_lt1 y]
  have hP_lt_rlo (y : Idx) : ∀ u ∈ Sel.P y, ‖(u : Euc 2)‖ < r_lo y := fun u hu =>
    (hnorm_le_max y (Finset.mem_union_left _ hu)).trans_lt (hrlo_gt_max y)
  have hPart_lt_rlo (p : S2BPuncIdx Sel) :
      ‖((Sel.partner p.1 p.2).2 : Euc 2)‖ < r_lo (Sel.partner p.1 p.2).1 := by
    set y := (Sel.partner p.1 p.2).1
    have hp_in : p ∈ inPuncFin y := (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
    exact (hnorm_le_max y (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp_in, rfl⟩))).trans_lt
      (hrlo_gt_max y)
  let τ_min (y : Idx) : ℝ := 1 / (64 * ((mY y : ℝ) + 1))
  have hτmin (y : Idx) : 0 < τ_min y ∧ τ_min y ≤ 1 / 64 := by
    have hm_ge : (1 : ℝ) ≤ (mY y : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (mY y)]
    refine ⟨by dsimp only [τ_min]; positivity, ?_⟩
    dsimp only [τ_min]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]; linarith only [hm_ge]
  let τ_fin (y : Idx) (i : Fin (mY y)) : ℝ := ((i.1 : ℝ) + 1) / (64 * ((mY y : ℝ) + 1))
  have hτfin_inj (y : Idx) : Function.Injective (τ_fin y) := fun i j hEq => by
    have hden : (64 * ((mY y : ℝ) + 1)) ≠ 0 := by positivity
    have h1 : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := (div_left_inj' hden).mp hEq
    have h2 : (i.1 : ℝ) = (j.1 : ℝ) := by linarith only [h1]
    exact Fin.ext (Nat.cast_injective h2)
  have hτfin_mem (y : Idx) (i : Fin (mY y)) : τ_fin y i ∈ Set.Ioc (0 : ℝ) (1 / 64) := by
    have hden : (0 : ℝ) < 64 * ((mY y : ℝ) + 1) := by positivity
    have hi_le : (i.1 : ℝ) + 1 ≤ (mY y : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right i.2.le 1
    refine ⟨by dsimp only [τ_fin]; positivity, ?_⟩
    dsimp only [τ_fin]; rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 64)]; linarith only [hi_le]
  have hτfin_ge (y : Idx) (i : Fin (mY y)) : τ_min y ≤ τ_fin y i := by
    have hden : (0 : ℝ) < 64 * ((mY y : ℝ) + 1) := by positivity
    have hi_ge : (1 : ℝ) ≤ (i.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
    exact div_le_div_of_nonneg_right hi_ge hden.le
  let Z_y (y : Idx) : Set (Euc 2) := Subtype.val '' (Sel.P y : Set ClosedD2)
  have hStrip_ex (y : Idx) := s2b_exists_multi_ray_strips_2d
    (hrlo_ge y) (hrlo_lt_r1 y) (hr1_lt1 y)
    (v := fun i : Fin (mY y) => ((Sel.partner (eY y i).1.1 (eY y i).1.2).2 : Euc 2))
    (fun i j hEq => (eY y).injective (Subtype.ext (s2b_partner_snd_inj Sel
      (Prod.ext ((eY y i).2.trans (eY y j).2.symm) (Subtype.ext hEq)))))
    (fun i => by
      rw [mem_ball_zero_iff]
      have hlt := hPart_lt_rlo (eY y i).1; rwa [(eY y i).2] at hlt)
    ((Sel.P y).finite_toSet.image Subtype.val)
    (fun z ⟨u, hu, hzu⟩ => by rw [← hzu, mem_ball_zero_iff]; exact hP_lt_rlo y u hu)
    (fun i ⟨u, hu, huEq⟩ => by
      have hnot := Sel.partner_not_P (eY y i).1.1 (eY y i).1.2
      rw [(eY y i).2] at hnot
      exact hnot (Subtype.ext huEq ▸ hu))
    (τ_fin y) (hτfin_inj y) (hτfin_mem y)
  choose H_y ε_strip hH_cd hHinv_cd hH_out hH_lt hH_ray_fin hεstrip0 hεstrip_le hRay_pw_fin hRay_off_fin
    using hStrip_ex
  -- Map each puncture `p` to its `Fin (mY y_p)` index `idxY p`.
  let idxY (p : S2BPuncIdx Sel) : Fin (mY (Sel.partner p.1 p.2).1) :=
    (eY (Sel.partner p.1 p.2).1).symm ⟨p, rfl⟩
  have hidxY_eq (p : S2BPuncIdx Sel) : (eY (Sel.partner p.1 p.2).1 (idxY p)).1 = p :=
    congrArg Subtype.val ((eY (Sel.partner p.1 p.2).1).apply_symm_apply ⟨p, rfl⟩)
  let τ_p (p : S2BPuncIdx Sel) : ℝ := τ_fin (Sel.partner p.1 p.2).1 (idxY p)
  have hτp_mem (p : S2BPuncIdx Sel) : τ_p p ∈ Set.Ioc (0 : ℝ) (1 / 64) := hτfin_mem _ _
  have hτp_ge (p : S2BPuncIdx Sel) : τ_min (Sel.partner p.1 p.2).1 ≤ τ_p p := hτfin_ge _ _
  have hH_ray (p : S2BPuncIdx Sel) :
      H_y (Sel.partner p.1 p.2).1 ((r_lo (Sel.partner p.1 p.2).1 / 2) • rotAngle2D (τ_p p) torusAntiE0) =
        (Sel.partner p.1 p.2).2.1 := by
    dsimp only [τ_p]
    have h1 := hH_ray_fin (Sel.partner p.1 p.2).1 (idxY p)
    dsimp only at h1
    rw [h1, hidxY_eq p]
  have hτ_eq_any {p : S2BPuncIdx Sel} {y : Idx} (hy : (Sel.partner p.1 p.2).1 = y) :
      τ_p p = τ_fin y ((eY y).symm ⟨p, hy⟩) := by
    subst hy; rfl
  have hRay_pw : ∀ p₁ p₂ : S2BPuncIdx Sel,
      (Sel.partner p₁.1 p₁.2).1 = (Sel.partner p₂.1 p₂.2).1 → p₁ ≠ p₂ →
      let y := (Sel.partner p₁.1 p₁.2).1
      ∀ s₁ s₂ : Euc 2, -ε_strip y ≤ s₁ 0 → |s₁ 1| ≤ ε_strip y →
        -ε_strip y ≤ s₂ 0 → |s₂ 1| ≤ ε_strip y →
        s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p₁) torusAntiE0) s₁ ≠
        s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p₂) torusAntiE0) s₂ := by
    intro p₁ p₂ hy hne
    set y := (Sel.partner p₁.1 p₁.2).1
    let i₁ : Fin (mY y) := (eY y).symm ⟨p₁, rfl⟩
    let i₂ : Fin (mY y) := (eY y).symm ⟨p₂, hy.symm⟩
    have hi_ne : i₁ ≠ i₂ := fun h => hne (by
      have h' := congrArg (fun k => (eY y k).1) h
      simpa [i₁, i₂] using h')
    rw [hτ_eq_any rfl, hτ_eq_any hy.symm]
    exact hRay_pw_fin y i₁ i₂ hi_ne
  have hRay_off_P : ∀ p (s : Euc 2),
      let y := (Sel.partner p.1 p.2).1;
      -(ε_strip y) ≤ s 0 → |s 1| ≤ ε_strip y →
      H_y y (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) s) ∉
        (Subtype.val '' (Sel.P y : Set ClosedD2)) := fun p s hs0 hs1 =>
    hRay_off_fin (Sel.partner p.1 p.2).1 (idxY p) s hs0 hs1
  -- Stage A.2: Uniform strip charts `(R_Ψ p, ε_Ψ p)` via `s2b_exists_cap_uniform_strip_params`.
  have hθp_n (p : S2BPuncIdx Sel) : ‖rotAngle2D (τ_p p) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hUnif_ex (p : S2BPuncIdx Sel) :=
    s2b_exists_cap_uniform_strip_params (G.C (Sel.partner p.1 p.2).1)
      (by linarith only [hrlo_ge (Sel.partner p.1 p.2).1] : 0 < r_lo (Sel.partner p.1 p.2).1 / 2)
      (by linarith only [hrlo_ge (Sel.partner p.1 p.2).1, hrlo_lt_r1 (Sel.partner p.1 p.2).1] :
        r_lo (Sel.partner p.1 p.2).1 / 2 < r_1 (Sel.partner p.1 p.2).1)
      (hr1_lt1 (Sel.partner p.1 p.2).1) (hεstrip0 (Sel.partner p.1 p.2).1)
      (hεstrip_le (Sel.partner p.1 p.2).1) (hθp_n p)
      (H_y (Sel.partner p.1 p.2).1) (hH_cd (Sel.partner p.1 p.2).1)
      (hHinv_cd (Sel.partner p.1 p.2).1) (hH_out (Sel.partner p.1 p.2).1)
      (hH_lt (Sel.partner p.1 p.2).1)
      (fun x₁ x₂ hx₁ hx₂ hEq => by
        set y := (Sel.partner p.1 p.2).1
        have hnotP : ∀ x : ClosedD2,
            (x.1 ∈ H_y y '' (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) ''
              {s : Euc 2 | s 0 ∈ Set.Icc (-(ε_strip y)) (1 - r_lo y / 2) ∧ |s 1| ≤ ε_strip y}) ∨
              r_1 y ≤ ‖x.1‖) → x ∉ Sel.P y := by
          intro x hx hmem
          rcases hx with ⟨_, ⟨s, hs, rfl⟩, hxEq⟩ | hr1x
          · exact hRay_off_P p s hs.1.1 hs.2 ⟨x, hmem, hxEq.symm⟩
          · linarith only [hP_lt_rlo y x hmem, hrlo_lt_r1 y, hr1x]
        by_contra hne
        exact Sel.self_inj_off_P y x₁ x₂ (hnotP x₁ hx₁) (hnotP x₂ hx₂) hne hEq)
  choose R_Ψ ε_Ψ hRΨ0 hRΨ1 hεΨ0 hεΨ_le _hΨ_cd hUnif_hit using hUnif_ex
  -- Stage A.3: Pre-`r_hit` start transition `(r_Hs p, H_start p)` via `s2b_exists_start_transition_4d`.
  have hStart_ex (p : S2BPuncIdx Sel) :=
    let y := (Sel.partner p.1 p.2).1
    let Φ_p : Euc 2 ≃ₜ Euc 2 := (s2bRayAff (r_lo y / 2) (hθp_n p)).trans (H_y y)
    let hmid_gt : r_1 y < (r_1 y + 1) / 2 := by linarith only [hr1_lt1 y]
    let hmid_lt : (r_1 y + 1) / 2 < 1 := by linarith only [hr1_lt1 y]
    let hU0 := hUnif_hit p hmid_gt hmid_lt
    s2b_exists_start_transition_4d (G.C p.1) (G.C y) (Sel.partner_hit p.1 p.2)
      ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact Sel.partner_hit p.1 p.2)).mp
        (Sel.partner_transv p.1 p.2))
      Φ_p ((hH_cd y).comp (contDiff_s2bRayAffFun _ _))
      ((contDiff_s2bRayAffInv _ _).comp (hHinv_cd y))
      (by
        change H_y y (s2bRayAffFun (r_lo y / 2) (rotAngle2D (τ_p p) torusAntiE0) 0) = _
        have h0 : (0 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), 0] := by ext i; fin_cases i <;> simp
        rw [h0, s2bRayAffFun_axis, add_zero]; exact hH_ray p)
      hU0.1
      (by
        refine ⟨by rw [map_zero, norm_zero]; exact hRΨ0 p, ⟨?_, ?_⟩, ?_⟩
        · rw [map_zero]; change -(ε_Ψ p) < 0; linarith only [hεΨ0 p]
        · rw [map_zero]; change (0 : ℝ) < ((r_1 y + 1) / 2 - r_lo y / 2) + ε_Ψ p
          linarith only [hrlo_ge y, hrlo_lt_r1 y, hmid_gt, hεΨ0 p]
        · rw [map_zero]; simp [hεΨ0 p])
      hU0.2.1 hU0.2.2
  choose r_Hs H_start hrHs0 hHs_cd_raw hHs0 hHs_bij hAs_bij hHs_axis_raw hHs_lift_raw using hStart_ex
  -- Stage A.4: Pre-`r_hit` collar hit builder via `s2b_exists_collar_hit` (`S2B_04A5`).
  have hHit_ex (p : S2BPuncIdx Sel) :=
    let y := (Sel.partner p.1 p.2).1
    s2b_exists_collar_hit (tr y)
      (by rw [abs_of_pos (hτp_mem p).1]; linarith only [(hτp_mem p).2] : |τ_p p| < 1 / 32)
      (lt_min (lt_min (hRΨ0 p) (hεΨ0 p)) (by linarith only [hr1_lt1 y] : 0 < (1 - r_1 y) / 2))
      (by linarith only [(hτmin y).1] : 0 < τ_min y / 4)
      (by linarith only [hrlo_ge y, hrlo_lt_r1 y, hr1_lt1 y] : 1 / 2 ≤ (r_1 y + 1) / 2)
      (by linarith only [hr1_lt1 y] : (r_1 y + 1) / 2 < 1)
  choose r_H_hit r_col_hit hrHh0 hrHh_le hrlo_rcol hrcol_lt1 hRay_W_col hHitBuilder using hHit_ex
  let r_H (p : S2BPuncIdx Sel) : ℝ := min (min (r_Hs p) (r_H_hit p)) ((1 - ‖(p.2.1 : Euc 2)‖) / 2)
  have hrH0 (p : S2BPuncIdx Sel) : 0 < r_H p :=
    lt_min (lt_min (hrHs0 p) (hrHh0 p)) (by
      have h1 : ‖(p.2.1 : Euc 2)‖ < 1 := (Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2
      linarith only [h1])
  have hrH_le (p : S2BPuncIdx Sel) : r_H p ≤ 1 / 4 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (hrHh_le p)
  have hrH_in (p : S2BPuncIdx Sel) : ‖(p.2.1 : Euc 2)‖ + r_H p / 2 < 1 := by
    have h1 : ‖(p.2.1 : Euc 2)‖ < 1 := (Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2
    have h2 : r_H p ≤ (1 - ‖(p.2.1 : Euc 2)‖) / 2 := min_le_right _ _
    linarith only [h1, h2]
  -- Stage B.1: Per-puncture far-shell & opposite-cap core thresholds (`S2B_04B1B`).
  have hFar_ex (p : S2BPuncIdx Sel) :=
    s2b_cap_core_disj_shell_far (V.hVinj_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1))
      (tr (Sel.partner p.1 p.2).1) (hrH0 p)
  choose r_far_p δ_far_p _hrf_ge hrf_lt1 hδfar0 hFar_spec using hFar_ex
  have hOpp_ex_y (y : Idx) :
      ∃ r_opp : ℝ, 1 / 2 ≤ r_opp ∧ r_opp < 1 ∧
        ∀ (u : ClosedD2), r_opp ≤ ‖(u : Euc 2)‖ →
          ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}, S2BShellParams τ φ s ε_s ε_t0 ε_t1 → ∀ (sgn : Bool),
            τ_min y / 2 ≤ τ → ε_t1 ≤ (τ_min y / 2) / 4 →
            (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D ⊆
              V.V_inj (s2bParBranchTorusIdx y)) →
            (G.C (s2bOppBranch y)).disc.core u ∉
              (S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1 ''
                (s2bShellPinched y.2.1.isRight τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) := by
    rcases y with ⟨k, ⟨j | j, h⟩⟩
    · exact s2b_opp_cap_core_disj_shell (V.hVinj_inj _) (tr ⟨k, ⟨.inr j, h⟩⟩)
        (by linarith only [(hτmin ⟨k, ⟨.inl j, h⟩⟩).1]) (by linarith only [(hτmin ⟨k, ⟨.inl j, h⟩⟩).2])
    · exact s2b_opp_cap_core_disj_shell (V.hVinj_inj _) (tr ⟨k, ⟨.inl j, h⟩⟩)
        (by linarith only [(hτmin ⟨k, ⟨.inr j, h⟩⟩).1]) (by linarith only [(hτmin ⟨k, ⟨.inr j, h⟩⟩).2])
  have hOpp_ex (p : S2BPuncIdx Sel) := hOpp_ex_y (Sel.partner p.1 p.2).1
  choose r_opp_p _hro_ge hro_lt1 hOpp_spec using hOpp_ex
  -- Per-cap `r_W y ∈ [1/2, 1)` so `r_W y ≤ ‖u‖ → (u, 0) ∈ (tr y).W_col`, then `r_far_cap y` & `r_opp_cap y` (`< 1`).
  have hrW_ex (y : Idx) : ∃ r_W : ℝ, 1 / 2 ≤ r_W ∧ r_W < 1 ∧
      ∀ u : ClosedD2, r_W ≤ ‖(u : Euc 2)‖ → euc2ProdToEuc4 (u.1, 0) ∈ (tr y).W_col := by
    obtain ⟨δ, hδ0, hδ⟩ := s2bAttachingCompact_isCompact.exists_thickening_subset_open (tr y).hW_open (tr y).hAtt_sub
    refine ⟨max (1 / 2) (1 - δ / 2), le_max_left _ _, max_lt (by norm_num) (by linarith only [hδ0]), fun u hu => ?_⟩
    have hu_pos : 0 < ‖(u : Euc 2)‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hu)
    have hu_le1 : ‖(u : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    let θ : Euc 2 := ‖(u : Euc 2)‖⁻¹ • (u : Euc 2)
    have hθ : ‖θ‖ = 1 := by
      dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    apply hδ
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (θ, 0),
      ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hθ],
       by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : euc2ProdToEuc4 (u.1, 0) - euc2ProdToEuc4 (θ, 0) = euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0) := by
      have hu_eq : (u : Euc 2) - θ = (‖(u : Euc 2)‖ - 1) • θ := by
        dsimp only [θ]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      rw [← hu_eq]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0)‖ ^ 2 = (1 - ‖(u : Euc 2)‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [euc2ProdToEuc4, mkEuc4, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ] at this
        simpa [Real.norm_eq_abs] using this.symm
      nlinarith only [h1]
    have hnm : ‖euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0)‖ = 1 - ‖(u : Euc 2)‖ := by
      nlinarith only [hsq, hu_le1, norm_nonneg (euc2ProdToEuc4 ((‖(u : Euc 2)‖ - 1) • θ, 0))]
    rw [hnm]; linarith only [(le_max_right _ _).trans hu, hδ0]
  choose r_W _hrW_ge hrW_lt1 hrW_mem using hrW_ex
  let r_far_cap (y : Idx) : ℝ :=
    if hne : (inPuncFin y).Nonempty then max (r_W y) ((inPuncFin y).sup' hne r_far_p) else r_W y
  have hrfar_lt (y : Idx) : r_far_cap y < 1 := by
    dsimp only [r_far_cap]; split_ifs with hne
    · exact max_lt (hrW_lt1 y) ((Finset.sup'_lt_iff hne).mpr fun p _ => hrf_lt1 p)
    · exact hrW_lt1 y
  have hrfar_W (y : Idx) (u : ClosedD2) (hu : r_far_cap y ≤ ‖(u : Euc 2)‖) :
      euc2ProdToEuc4 (u.1, 0) ∈ (tr y).W_col := by
    refine hrW_mem y u (le_trans ?_ hu)
    dsimp only [r_far_cap]; split_ifs with hne
    · exact le_max_left _ _
    · exact le_rfl
  have hrfar_le (p : S2BPuncIdx Sel) : r_far_p p ≤ r_far_cap (Sel.partner p.1 p.2).1 := by
    set y := (Sel.partner p.1 p.2).1
    have hp : p ∈ inPuncFin y := (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
    dsimp only [r_far_cap]; rw [dite_eq_left ⟨p, hp⟩]
    exact le_trans (Finset.le_sup' r_far_p hp) (le_max_right _ _)
  let r_opp_cap (y : Idx) : ℝ :=
    if hne : (inPuncFin (s2bOppBranch y)).Nonempty then
      max (1 / 2) ((inPuncFin (s2bOppBranch y)).sup' hne r_opp_p)
    else 1 / 2
  have hropp_lt (y : Idx) : r_opp_cap y < 1 := by
    dsimp only [r_opp_cap]; split_ifs with hne
    · exact max_lt (by norm_num) ((Finset.sup'_lt_iff hne).mpr fun p _ => hro_lt1 p)
    · norm_num
  have hropp_le (p : S2BPuncIdx Sel) : r_opp_p p ≤ r_opp_cap (s2bOppBranch (Sel.partner p.1 p.2).1) := by
    set y := (Sel.partner p.1 p.2).1
    have hopp2 : s2bOppBranch (s2bOppBranch y) = y := by rcases y with ⟨k, ⟨j | j, h⟩⟩ <;> rfl
    have hp : p ∈ inPuncFin (s2bOppBranch (s2bOppBranch y)) := by
      rw [hopp2]; exact (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
    dsimp only [r_opp_cap]; rw [dite_eq_left ⟨p, hp⟩]
    exact le_trans (Finset.le_sup' r_opp_p hp) (le_max_right _ _)
  -- Stage B.2: Per-torus shell obstacle thresholds (`s2b_stage1Shell_threshold` on `UG := V.V_inj t`)
  -- and opposite-cap collar pullback thresholds (`s2b_collar_pullback_into_open`).
  have hTh_ex (t : TorIdx) (isB : Bool) :=
    s2b_stage1Shell_threshold P.continuous_r (R_target := stage4TwoRoundEta_v4 η_fill)
      (V.hVinj_open t)
      (((S1.t t.1).htor_cd t.2.1).mono (V.hVinj_dom t))
      (fun z hz => (S1.t t.1).htor_bij t.2.1 z (V.hVinj_dom t hz))
      (V.hMod_Vinj t) ((V.hVinj_inj t).mono (V.hMod_Vinj t)) isB
      (s2b_isClosed_shellObs Qv hLift hFull S1 sep G hρB_cl r_far_cap r_opp_cap t isB)
      (s2b_torusAway_disj_shellObs Qv hLift hCorner_pw hCr_sub S1 hClear sep G hρB_disj hrfar_lt hropp_lt t isB)
      ((V.hUtor_small t).mono ((Set.image_mono (by exact fun _ hz => hz.1)).trans (V.hUtor_sub t)))
  choose ε_th V_th hεth0 _hεth64 _hVth_open _hMod_Vth hVth_sub _hVth_inj hTh_spec using hTh_ex
  have hColOpp_ex (t : TorIdx) (isB : Bool) :
      let y_opp := s2bBranchOfTor sep.hG_eq t (!isB)
      ∃ δ_col : ℝ, 0 < δ_col ∧ δ_col < 1 / 2 ∧
        ∀ {θ w_in : Euc 2} {δ_v : ℝ}, ‖θ‖ = 1 → ‖w_in‖ ≤ 1 → 0 < δ_v → δ_v < δ_col →
          let q := s2bCollarOutPt (!isB) θ w_in δ_v
          q ∈ (tr y_opp).V_col ∧
          max (G.r_col y_opp) (3 / 4) < ‖euc4FstCLM ((tr y_opp).H_inv q)‖ ∧
          ‖euc4FstCLM ((tr y_opp).H_inv q)‖ < 1 ∧
          ‖euc4FstCLM ((tr y_opp).H_inv q) - θ‖ < 1 / 16 ∧
          ‖euc4SndCLM ((tr y_opp).H_inv q) - w_in‖ < 1 / 16 := by
    intro y_opp
    have hlo0 : 0 < max (G.r_col y_opp) (3 / 4) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hlo1 : max (G.r_col y_opp) (3 / 4) < 1 := max_lt (G.hr_col y_opp).2 (by norm_num)
    have hisB_eq : y_opp.2.1.isRight = !isB := s2bBranchOfTor_isRight sep.hG_eq t (!isB)
    obtain ⟨δ, hδ0, hδ1, hspec⟩ := s2b_collar_pullback_into_open (tr y_opp) hlo0 hlo1 (by norm_num : (0 : ℝ) < 1 / 16)
    exact ⟨δ, hδ0, hδ1, fun hθ hw hdv0 hdv1 => by simpa only [hisB_eq] using hspec hθ hw hdv0 hdv1⟩
  choose δ_col_opp hδcol_opp_spec using hColOpp_ex
  -- Stage C: Per-torus sequential halving over finite `InTor t`.
  let inTorFin (t : TorIdx) : Finset (S2BPuncIdx Sel) := (s2b_inTor_finite Sel t).toFinset
  let nT (t : TorIdx) : ℕ := (inTorFin t).card
  let eT (t : TorIdx) : Fin (nT t) ≃ {p : S2BPuncIdx Sel // s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t} :=
    ((inTorFin t).equivFin.symm).trans
      (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset (s2b_inTor_finite Sel t))
  let ε_base (t : TorIdx) : ℝ :=
    min (min (ε_th t false) (ε_th t true))
      (min (min ((δ_col_opp t false) / 2) ((δ_col_opp t true) / 2))
        (if hne : (inTorFin t).Nonempty then (inTorFin t).inf' hne δ_far_p else 1))
  have hεbase0 (t : TorIdx) : 0 < ε_base t := by
    refine lt_min (lt_min (hεth0 t false) (hεth0 t true))
      (lt_min (lt_min (half_pos (hδcol_opp_spec t false).1) (half_pos (hδcol_opp_spec t true).1)) ?_)
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun p _ => hδfar0 p
    · norm_num
  -- Pack per-puncture shell tuple type `ShellTuple` & named predicate `PSpec`
  let ShellTuple := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
  let PSpec (p : S2BPuncIdx Sel) (ε_max : ℝ) (a : ShellTuple) : Prop :=
    let y := (Sel.partner p.1 p.2).1
    let r_hit := a.1; let τ_s := a.2.1; let φ_s := a.2.2.1; let s_s := a.2.2.2.1
    let ε_s := a.2.2.2.2.1; let δ_t := a.2.2.2.2.2
    r_col_hit p < r_hit ∧ r_hit < 1 ∧ 0 < ε_s ∧ ε_s < ε_max ∧ ε_s ≤ 1 / 64 ∧
    |τ_s - τ_p p| < τ_min y / 4 ∧ |τ_s| ≤ 1 / 32 ∧
    |φ_s| < min (τ_min y / 4) ε_max ∧ |φ_s| ≤ 1 / 64 ∧
    |s_s| < min (τ_min y / 4) ε_max ∧ |s_s| ≤ 1 / 64 ∧
    0 < δ_t ∧ δ_t ≤ ε_s / 16 ∧
    ∀ {ε_t0 ε_t1 : ℝ}, 0 < ε_t0 → ε_t0 ≤ ε_t1 → ε_t1 < δ_t → ∀ sgn : Bool,
      let S := s2bShellPinched y.2.1.isRight τ_s φ_s s_s ε_s ε_t0 ε_t1 sgn
      S2BShellParams τ_s φ_s s_s ε_s ε_t0 ε_t1 ∧
      S (torusChordMap 0) = (tr y).H (euc2ProdToEuc4 (r_hit • rotAngle2D (τ_p p) torusAntiE0, 0)) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) (r_H_hit p),
        S (torusChordMap w) ∈ (tr y).V_col ∧
        ‖(tr y).H_inv (S (torusChordMap w)) - euc2ProdToEuc4 (r_hit • rotAngle2D (τ_p p) torusAntiE0, 0)‖ <
          min (min (R_Ψ p) (ε_Ψ p)) ((1 - r_1 y) / 2)) ∧
      Function.Bijective (euc4SndCLM.comp ((fderiv ℝ ((tr y).H_inv ∘ S ∘ torusChordMap) 0).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      (∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H_hit p →
        euc4SndCLM ((tr y).H_inv (S (torusChordMap (euc2ProdToEuc4 (u, 0))))) ≠ 0) ∧
      (∀ r ∈ Set.Icc (r_col_hit p) r_hit,
        (tr y).H (euc2ProdToEuc4 (r • rotAngle2D (τ_p p) torusAntiE0, 0)) ∉
          S '' (swarmFullThickTorus4D ∩
            {z : Euc4 | (r_H_hit p / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
              ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}))
  have hTorChoice (t : TorIdx) :=
    s2b_fin_seq_halving (nT t) (α := fun _ => ShellTuple)
      (val := fun _ a => a.2.2.2.2.1)
      (P := fun i ε_max a => PSpec (eT t i).1 ε_max a)
      (min (a t) (ε_base t)) (lt_min (ha t) (hεbase0 t)) (fun i ε_max hεm => by
        obtain ⟨rh, τs, φs, ss, εs, δt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
          hHitBuilder (eT t i).1 ε_max hεm
        exact ⟨(rh, τs, φs, ss, εs, δt), ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, h3, h4⟩)
  choose fTor bTor hbTor hfTor hSepTor using hTorChoice
  -- Read off per-puncture shell parameters via `idxT p`.
  let idxT (p : S2BPuncIdx Sel) : Fin (nT (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) :=
    (eT (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)).symm ⟨p, rfl⟩
  have hidxT_eq (p : S2BPuncIdx Sel) :
      (eT (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)).1 = p :=
    congrArg Subtype.val ((eT _).apply_symm_apply ⟨p, rfl⟩)
  let tup (p : S2BPuncIdx Sel) : ShellTuple :=
    fTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)
  let bnd (p : S2BPuncIdx Sel) : ℝ :=
    bTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)
  let r_hit (p : S2BPuncIdx Sel) : ℝ := (tup p).1
  let τ_star (p : S2BPuncIdx Sel) : ℝ := (tup p).2.1
  let φ_star (p : S2BPuncIdx Sel) : ℝ := (tup p).2.2.1
  let s_star (p : S2BPuncIdx Sel) : ℝ := (tup p).2.2.2.1
  let ε_s (p : S2BPuncIdx Sel) : ℝ := (tup p).2.2.2.2.1
  let δ_t (p : S2BPuncIdx Sel) : ℝ := (tup p).2.2.2.2.2
  let ε_t0 (p : S2BPuncIdx Sel) : ℝ :=
    min (δ_t p / 2) (min (ε_s p / 8) (τ_min (Sel.partner p.1 p.2).1 / 8))
  let ε_t1 (p : S2BPuncIdx Sel) : ℝ := ε_t0 p
  -- Extract raw specification for any puncture `p`.
  have hPspec (p : S2BPuncIdx Sel) : PSpec p (bnd p) (tup p) := by
    have h := (hfTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)).1
    rwa [hidxT_eq p] at h
  have hεb_le (p : S2BPuncIdx Sel) : bnd p ≤ ε_base (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    ((hbTor _ _).2).trans (min_le_right _ _)
  have hεceiling (p : S2BPuncIdx Sel) : ε_s p < a (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hPspec p).2.2.2.1.trans_le (((hbTor _ _).2).trans (min_le_left _ _))
  have hεt0_pos (p : S2BPuncIdx Sel) : 0 < ε_t0 p :=
    lt_min (half_pos (hPspec p).2.2.2.2.2.2.2.2.2.2.2.1)
      (lt_min (by linarith only [(hPspec p).2.2.1]) (by linarith only [(hτmin (Sel.partner p.1 p.2).1).1]))
  have hεt0_lt_δt (p : S2BPuncIdx Sel) : ε_t0 p < δ_t p :=
    (min_le_left _ _).trans_lt (half_lt_self (hPspec p).2.2.2.2.2.2.2.2.2.2.2.1)
  have hPbuild (p : S2BPuncIdx Sel) (sgn : Bool) :=
    (hPspec p).2.2.2.2.2.2.2.2.2.2.2.2.2 (hεt0_pos p) le_rfl (hεt0_lt_δt p) sgn
  have hεs_lt_th (p : S2BPuncIdx Sel) :
      ε_s p < ε_th (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (Sel.partner p.1 p.2).1.2.1.isRight := by
    have hlt : ε_s p < ε_base (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
      (hPspec p).2.2.2.1.trans_le (hεb_le p)
    cases (Sel.partner p.1 p.2).1.2.1.isRight
    · exact hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · exact hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hTh_p (p : S2BPuncIdx Sel) (sgn : Bool) :=
    hTh_spec (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (Sel.partner p.1 p.2).1.2.1.isRight
      (hPbuild p sgn).1 sgn (hεs_lt_th p)
  have hbnd_le_far (p : S2BPuncIdx Sel) : bnd p ≤ δ_far_p p := by
    set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have hp_in : p ∈ inTorFin t := (s2b_inTor_finite Sel t).mem_toFinset.mpr rfl
    refine (hεb_le p).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ?_))
    rw [dite_eq_left ⟨p, hp_in⟩]; exact Finset.inf'_le δ_far_p hp_in
  have hS_sub_Vinj (p : S2BPuncIdx Sel) (sgn : Bool) :
      s2bShellPinched (Sel.partner p.1 p.2).1.2.1.isRight (τ_star p) (φ_star p) (s_star p)
        (ε_s p) (ε_t0 p) (ε_t1 p) sgn '' swarmFullThickTorus4D ⊆
        V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hTh_p p sgn).2.2.1.trans (hVth_sub _ _)
  -- Per-torus inner radius margin `ε_min_tor t > 0`.
  let ε_min_tor (t : TorIdx) : ℝ :=
    if hne : (inTorFin t).Nonempty then (inTorFin t).inf' hne (fun p => ε_s p - ε_t0 p) else 1 / 64
  have hεmin_pos (t : TorIdx) : 0 < ε_min_tor t := by
    dsimp only [ε_min_tor]; split_ifs with hne
    · rw [Finset.lt_inf'_iff hne]; intro p _
      have h1 : ε_t0 p ≤ ε_s p / 8 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [(hPspec p).2.2.1, h1]
    · norm_num
  have hεmin_le (p : S2BPuncIdx Sel) :
      ε_min_tor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) ≤ ε_s p - ε_t0 p := by
    set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have hp : p ∈ inTorFin t := (s2b_inTor_finite Sel t).mem_toFinset.mpr rfl
    dsimp only [ε_min_tor]; rw [dite_eq_left ⟨p, hp⟩]
    exact Finset.inf'_le (fun q => ε_s q - ε_t0 q) hp
  have hRadial : ∀ p₁ p₂ : S2BPuncIdx Sel, p₁ ≠ p₂ →
      s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1 =
        s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1 →
        ε_t0 p₁ + ε_t0 p₂ < |ε_s p₁ - ε_s p₂| := by
    intro p₁ p₂ hne ht
    set t₁ := s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1
    set t₂ := s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1
    let i₁ : Fin (nT t₁) := (eT t₁).symm ⟨p₁, rfl⟩
    let i₂ : Fin (nT t₁) := (eT t₁).symm ⟨p₂, ht.symm⟩
    have hi_ne : i₁ ≠ i₂ := fun h => hne (by
      have h' := congrArg (fun k => (eT t₁ k).1) h
      simpa [i₁, i₂] using h')
    have hε_sep : ε_t0 p₁ + ε_t0 p₂ < |ε_s p₁ - ε_s p₂| := by
      have h1_le : ε_t0 p₁ ≤ ε_s p₁ / 8 := (min_le_right _ _).trans (min_le_left _ _)
      have h2_le : ε_t0 p₂ ≤ ε_s p₂ / 8 := (min_le_right _ _).trans (min_le_left _ _)
      have hεs_of : ∀ {p : S2BPuncIdx Sel} {t : TorIdx}
          (h : s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t),
          ε_s p = (fTor t ((eT t).symm ⟨p, h⟩)).2.2.2.2.1 := by
        rintro p t rfl; rfl
      have hεs1 : ε_s p₁ = (fTor t₁ i₁).2.2.2.2.1 := hεs_of rfl
      have hεs2 : ε_s p₂ = (fTor t₁ i₂).2.2.2.2.1 := hεs_of ht.symm
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · have hs := hSepTor t₁ i₁ i₂ hlt
        rw [← hεs1, ← hεs2] at hs
        have hdiff : ε_s p₁ / 2 < ε_s p₁ - ε_s p₂ := by linarith only [hs]
        have habs : ε_s p₁ - ε_s p₂ ≤ |ε_s p₁ - ε_s p₂| := le_abs_self _
        linarith only [h1_le, h2_le, hs, hdiff, habs, (hPspec p₁).2.2.1, (hPspec p₂).2.2.1]
      · have hs := hSepTor t₁ i₂ i₁ hgt
        rw [← hεs1, ← hεs2] at hs
        have hdiff : ε_s p₂ / 2 < ε_s p₂ - ε_s p₁ := by linarith only [hs]
        have habs : ε_s p₂ - ε_s p₁ ≤ |ε_s p₁ - ε_s p₂| := by rw [abs_sub_comm]; exact le_abs_self _
        linarith only [h1_le, h2_le, hs, hdiff, habs, (hPspec p₁).2.2.1, (hPspec p₂).2.2.1]
    exact hε_sep
  refine ⟨{
    tr := tr, r_lo := r_lo, r_1 := r_1, hr_lo_ge := hrlo_ge, hr_lo_r1 := hrlo_lt_r1, hr_1_lt1 := hr1_lt1,
    hP_lt_rlo := hP_lt_rlo, hPart_lt_rlo := hPart_lt_rlo, H_y := H_y, ε_strip := ε_strip, τ_min := τ_min,
    hH_cd := hH_cd, hHinv_cd := hHinv_cd, hH_out := hH_out, hH_lt := hH_lt,
    hεstrip := fun y => ⟨hεstrip0 y, hεstrip_le y⟩, hτmin := hτmin,
    τ_p := τ_p, hτp_mem := hτp_mem, hτp_ge := hτp_ge, hH_ray := hH_ray, hRay_pw := hRay_pw, hRay_off_P := hRay_off_P,
    R_Ψ := R_Ψ, ε_Ψ := ε_Ψ, hRΨ := fun p => ⟨hRΨ0 p, hRΨ1 p⟩, hεΨ := fun p => ⟨hεΨ0 p, hεΨ_le p⟩,
    r_H := r_H, H_start := H_start, hrH := fun p => ⟨hrH0 p, hrH_le p⟩, hrH_in := hrH_in,
    hHs_cd := fun p => (hHs_cd_raw p).mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))),
    hHs0 := hHs0, hHs_bij := hHs_bij, hAs_bij := hAs_bij,
    hHs_axis := fun p u hu0 hu => hHs_axis_raw p u hu0 (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
    r_col_hit := r_col_hit, r_hit := r_hit, τ_star := τ_star, φ_star := φ_star, s_star := s_star,
    ε_s := ε_s, ε_t0 := ε_t0, ε_t1 := ε_t1, hp_params := fun p => (hPbuild p false).1,
    hr1_rcol := fun p => lt_trans (by linarith only [hr1_lt1 (Sel.partner p.1 p.2).1]) (hrlo_rcol p),
    hrcol_rhit := fun p => (hPspec p).1, hrhit_lt1 := fun p => (hPspec p).2.1,
    hUΨ_open := fun p => (hUnif_hit p (lt_trans (by linarith only [hr1_lt1 (Sel.partner p.1 p.2).1])
      ((hrlo_rcol p).trans (hPspec p).1)) (hPspec p).2.1).1,
    hΨ_bij := fun p => (hUnif_hit p (lt_trans (by linarith only [hr1_lt1 (Sel.partner p.1 p.2).1])
      ((hrlo_rcol p).trans (hPspec p).1)) (hPspec p).2.1).2.1,
    hΨ_inj := fun p => (hUnif_hit p (lt_trans (by linarith only [hr1_lt1 (Sel.partner p.1 p.2).1])
      ((hrlo_rcol p).trans (hPspec p).1)) (hPspec p).2.1).2.2,
    hHs_lift := fun p w hw => by
      obtain ⟨hU0, hEq⟩ := hHs_lift_raw p w (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw)
      have hmid_lt_hit : (r_1 (Sel.partner p.1 p.2).1 + 1) / 2 < r_hit p :=
        (hrlo_rcol p).trans (hPspec p).1
      exact ⟨⟨hU0.1, ⟨hU0.2.1.1, by linarith only [hU0.2.1.2, hmid_lt_hit]⟩, hU0.2.2⟩, hEq⟩,
    hRay_hit_W := fun p => hRay_W_col p (r_hit p) ⟨(hPspec p).1.le, (hPspec p).2.1.le⟩,
    hS_dom_V := fun p sgn =>
      ⟨_, (hTh_p p sgn).1, (hTh_p p sgn).2.1, inter_subset_left,
        fun _ ⟨z, hz, hzeq⟩ => hzeq ▸ hVth_sub _ _ hz.2⟩,
    hS_hit := fun p sgn => (hPbuild p sgn).2.1,
    hS_ball_V := fun p sgn w hw => by
      obtain ⟨hV, hd⟩ := (hPbuild p sgn).2.2.1 w (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw)
      have hgap : (1 - r_1 (Sel.partner p.1 p.2).1) / 2 ≤ r_col_hit p - r_1 (Sel.partner p.1 p.2).1 := by
        linarith only [hrlo_rcol p]
      exact ⟨hV, hd.trans_le (min_le_min le_rfl hgap)⟩,
    hAe_bij := fun p sgn => (hPbuild p sgn).2.2.2.1,
    hHe_axis := fun p sgn u hu0 hu =>
      (hPbuild p sgn).2.2.2.2.1 u hu0 (hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
    hCore_disj_far := fun p sgn => by
      set y := (Sel.partner p.1 p.2).1
      set t := s2bParBranchTorusIdx y
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ hmem
      by_cases hu : r_far_p p ≤ ‖(u : Euc 2)‖
      · exact hFar_spec p u hu (hPbuild p sgn).1 sgn
          ((hPspec p).2.2.2.2.2.2.2.1.trans_le ((min_le_right _ _).trans (hbnd_le_far p)))
          ((hPspec p).2.2.2.2.2.2.2.2.2.1.trans_le ((min_le_right _ _).trans (hbnd_le_far p)))
          ((hPspec p).2.2.2.1.trans_le (hbnd_le_far p))
          (hS_sub_Vinj p sgn) hmem
      · push Not at hu
        rcases hmem with ⟨_, ⟨z, ⟨hz_full, _⟩, rfl⟩, hEq⟩
        have hObs := (hTh_p p sgn).2.2.2.2.2.2.2.1
        have hy_self : y = s2bBranchOfTor sep.hG_eq t y.2.1.isRight := s2b_eq_branchOfTor_of_torusIdx rfl
        refine Set.disjoint_left.mp hObs ⟨z, hz_full, hEq⟩ ?_
        refine Or.inr (mem_iUnion.mpr ⟨y, ?_⟩)
        rw [ite_eq_left hy_self]
        exact ⟨u, hu.le.trans (hrfar_le p), rfl⟩,
    r_far_cap := r_far_cap, r_opp_cap := r_opp_cap, hr_far_lt := hrfar_lt, hr_far_W := hrfar_W,
    hr_opp_lt := hropp_lt,
    hShell_disj_ownMod := fun p sgn => (hTh_p p sgn).2.2.2.2.2.2.1,
    hShell_disj_obs := fun p sgn => (hTh_p p sgn).2.2.2.2.2.2.2.1,
    hShell_disj_otherCap := fun p sgn x hxy => by
      set y := (Sel.partner p.1 p.2).1
      set t := s2bParBranchTorusIdx y
      have hObs := (hTh_p p sgn).2.2.2.2.2.2.2.1
      have hy_self : y = s2bBranchOfTor sep.hG_eq t y.2.1.isRight := s2b_eq_branchOfTor_of_torusIdx rfl
      have hy_opp : s2bOppBranch y = s2bBranchOfTor sep.hG_eq t (!y.2.1.isRight) := by
        conv_lhs => rw [hy_self]
        exact s2bOppBranch_branchOfTor sep.hG_eq t y.2.1.isRight
      rw [Set.disjoint_left]
      rintro _ hSh ⟨u, rfl⟩
      by_cases hxopp : x = s2bOppBranch y
      · subst hxopp
        by_cases hu : r_opp_p p ≤ ‖(u : Euc 2)‖
        · have hτ_ge : τ_min y / 2 ≤ τ_star p := by
            have h1 := (abs_lt.mp (hPspec p).2.2.2.2.2.1).1
            linarith only [h1, hτp_ge p, (hτmin y).1]
          have hεt1_le : ε_t1 p ≤ (τ_min y / 2) / 4 := by
            have h1 : ε_t1 p ≤ τ_min y / 8 := (min_le_right _ _).trans (min_le_right _ _)
            linarith only [h1]
          have hmem : (G.C (s2bOppBranch y)).disc.core u ∈
              (S1.t t.1).torusMap t.2.1 '' (s2bShellPinched y.2.1.isRight (τ_star p) (φ_star p)
                (s_star p) (ε_s p) (ε_t0 p) (ε_t1 p) sgn '' swarmFullThickTorus4D) := by
            simpa only [Set.image_comp] using hSh
          exact hOpp_spec p u hu (hPbuild p sgn).1 sgn hτ_ge hεt1_le (hS_sub_Vinj p sgn) hmem
        · push Not at hu
          refine Set.disjoint_left.mp hObs hSh (Or.inr (mem_iUnion.mpr ⟨s2bOppBranch y, ?_⟩))
          rw [ite_eq_right (by rw [← hy_self]; exact hxy), ite_eq_left hy_opp]
          exact ⟨u, hu.le.trans (hropp_le p), rfl⟩
      · refine Set.disjoint_left.mp hObs hSh (Or.inr (mem_iUnion.mpr ⟨x, ?_⟩))
        rw [ite_eq_right (by rwa [← hy_self]), ite_eq_right (by rwa [← hy_opp])]
        exact ⟨u, rfl⟩,
    hShell_pw := fun p₁ p₂ hne sgn₁ sgn₂ => by
      set t₁ := s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1
      set t₂ := s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1
      by_cases ht : t₁ = t₂
      · -- Same Stage-1 torus `t₁ = t₂`: separated by sequential halving + `s2bShellMid_disj_of_eps_sep`!
        have hε_sep := hRadial p₁ p₂ hne ht
        have hMid_disj := s2bShellMid_disj_of_eps_sep
          (Sel.partner p₁.1 p₁.2).1.2.1.isRight (Sel.partner p₂.1 p₂.2).1.2.1.isRight
          (hPbuild p₁ sgn₁).1 (hPbuild p₂ sgn₂).1 sgn₁ sgn₂ hε_sep
        rw [← s2bShellPinched_image_fullThick, ← s2bShellPinched_image_fullThick] at hMid_disj
        have hInj_eq : ∀ {t a : TorIdx} (h : a = t) {z₁ z₂ : Euc4},
            z₁ ∈ V.V_inj t → z₂ ∈ V.V_inj a →
            (S1.t a.1).torusMap a.2.1 z₂ = (S1.t t.1).torusMap t.2.1 z₁ → z₂ = z₁ := by
          intro t a h z₁ z₂ hz₁ hz₂ heq; subst h; exact V.hVinj_inj a hz₂ hz₁ heq
        rw [Set.disjoint_left]
        rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
        have hSz := hInj_eq ht.symm (hS_sub_Vinj p₁ sgn₁ ⟨z₁, hz₁, rfl⟩)
          (hS_sub_Vinj p₂ sgn₂ ⟨z₂, hz₂, rfl⟩) hEq
        exact Set.disjoint_left.mp hMid_disj ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hSz⟩
      · -- Distinct Stage-1 tori `t₁ ≠ t₂`: separated by `V.hUtor_pw`!
        have hSub1 : ((S1.t t₁.1).torusMap t₁.2.1 ∘
            s2bShellPinched (Sel.partner p₁.1 p₁.2).1.2.1.isRight
              (τ_star p₁) (φ_star p₁) (s_star p₁) (ε_s p₁) (ε_t0 p₁) (ε_t1 p₁) sgn₁) ''
            swarmFullThickTorus4D ⊆ V.U_tor t₁ := by
          rw [Set.image_comp]; exact (Set.image_mono (hS_sub_Vinj p₁ sgn₁)).trans (V.hVinj_Utor t₁)
        have hSub2 : ((S1.t t₂.1).torusMap t₂.2.1 ∘
            s2bShellPinched (Sel.partner p₂.1 p₂.2).1.2.1.isRight
              (τ_star p₂) (φ_star p₂) (s_star p₂) (ε_s p₂) (ε_t0 p₂) (ε_t1 p₂) sgn₂) ''
            swarmFullThickTorus4D ⊆ V.U_tor t₂ := by
          rw [Set.image_comp]; exact (Set.image_mono (hS_sub_Vinj p₂ sgn₂)).trans (V.hVinj_Utor t₂)
        exact (V.hUtor_pw ht).mono hSub1 hSub2,
    hShell_small := fun p sgn => (hTh_p p sgn).2.2.2.2.2.2.2.2,
    ε_min_tor := ε_min_tor, hεmin_pos := hεmin_pos, hεmin_le := hεmin_le,
    δ_col_opp := δ_col_opp, hδcol_opp := hδcol_opp_spec,
    hShell_col_opp := fun p => by
      have hlt : ε_s p < ε_base (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
        (hPspec p).2.2.2.1.trans_le (hεb_le p)
      have h1 : ε_t0 p ≤ ε_s p / 8 := (min_le_right _ _).trans (min_le_left _ _)
      have hcol : ε_s p < δ_col_opp (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
          (Sel.partner p.1 p.2).1.2.1.isRight / 2 := by
        cases (Sel.partner p.1 p.2).1.2.1.isRight
        · exact hlt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
        · exact hlt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      linarith only [h1, hcol, (hPspec p).2.2.1] }, ?_, ?_, ?_, ?_⟩
  · exact hεceiling
  · intro p
    have hτ := (hPspec p).2.2.2.2.2.2.1
    have hp := (hPbuild p false).1
    linarith [hp.hεt1_le, hp.hεs_le]
  · exact hRadial
  · intro p
    have hdist := (hPspec p).2.2.2.2.2.1
    have hl := (abs_lt.mp hdist).1
    have hpos : 0 < τ_star p := by
      change -(τ_min (Sel.partner p.1 p.2).1 / 4) < τ_star p - τ_p p at hl
      linarith only [hl, hτp_ge p, (hτmin (Sel.partner p.1 p.2).1).1]
    exact ⟨hpos, (hPspec p).2.2.2.2.2.2.1,
      (hPspec p).2.2.2.2.2.2.2.2.1, (hPspec p).2.2.2.2.2.2.2.2.2.2.1⟩

#print axioms cdxUltra25_exists_globalShellPlan_small_tight
end Poincare4DModern.Core
